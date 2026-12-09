"""Price a batch of issued payment proofs. Times are seconds, sizes are bytes."""

import argparse
import csv
from dataclasses import dataclass
import hashlib
import math
from pathlib import Path
from statistics import median
from time import perf_counter


HERE = Path(__file__).resolve().parent
PROFILES = ("narrow", "v2", "wide", "v2q")


def ceildiv(n, d):
    return (n + d - 1) // d


def read_csv(filename, directory=HERE):
    with (directory / filename).open() as src:
        return list(csv.DictReader(src))


def kernel(timings, profile, work, count):
    rows = [r for r in timings if r["profile"] == profile and r["workload"] == work
            and int(r["count"]) == count and int(r["run"]) > 1]
    prove = median(sum(float(r[k]) for k in ("witness_ms", "commit_ms", "prove_ms")) for r in rows)
    return dict(prove=prove / 1000, verify=median(float(r["verify_ms"]) for r in rows) / 1000,
                commit=median(float(r["commit_ms"]) for r in rows) / 1000,
                binary=int(rows[0]["binary_cells"] or 0), odd=int(rows[0]["odd_cells"] or 0),
                encoded=int(rows[0]["binary_encoded_bytes"] or 0),
                odd_encoded=int(rows[0].get("odd_encoded_bytes", 0)),
                binary_queries=int(rows[0].get("binary_queries", 0)))


@dataclass
class Wire:
    size: int = 0
    nodes: int = 0
    leaves: int = 0
    encoded: int = 0
    stages: int = 0


def multiproof_siblings(n, q):
    """Expected sibling digests for q uniform distinct leaves of a full binary tree."""
    total = math.comb(n, q)
    siblings = 0
    width = 1
    while width < n:
        # An empty subtree contributes its root exactly when its sibling is hit.
        siblings += (n // width) * (math.comb(n - width, q) - math.comb(n - 2 * width, q))
        width *= 2
    return ceildiv(siblings, total)  # Round the expected count up once per tree.


def switch_stages(cells, inverse_rate=8, terminal_cells=64):
    """Yield (message width, encoded length, tree height) at each 16-row switch."""
    while cells > terminal_cells:
        k = ceildiv(cells, 16)
        height = (inverse_rate * k - 1).bit_length()
        yield k, 1 << height, height
        cells = k


def folding_wire(cells, width, digest, queries, inverse_rate=8, multiproof=False,
                 terminal_cells=64, stage_queries=None, *, omit_terminal_coordinate=False):
    """One unmasked stream with 16 rows per code switch."""
    wire = Wire()
    for k, n, height in switch_stages(cells, inverse_rate, terminal_cells):
        opened = min(n, queries) if stage_queries is None else stage_queries(k, n)
        siblings = multiproof_siblings(n, opened) if multiproof else opened * height
        # Charge full fields on the wire and the chosen path representation.
        # Budget two OOD answers per row and 4 degree-two sumcheck rounds.
        wire.size += digest + (2 * 16 + 4 * 3) * width
        sent = 15 if omit_terminal_coordinate and k <= terminal_cells else 16
        wire.size += opened * sent * width + siblings * digest
        wire.encoded += n * 16 * width
        wire.nodes += (siblings + opened - 1) if multiproof else opened * height
        wire.leaves += opened
        wire.stages += 1
        cells = k
    wire.size += cells * width
    return wire


def packet_binding(input_bytes, batch, field_bytes):
    """Frame each packet, pad the final word, and serialize one count per bit."""
    words = ceildiv(input_bytes + 8 * batch, field_bytes)
    bits = 8 * field_bytes * words
    count_bytes = 4 if bits < 2**32 else 8
    if bits >= 2**64 - 2**32 + 1:
        raise ValueError("a population count could wrap in the Goldilocks field")
    return words, bits, 8 * field_bytes * count_bytes


def bound_packet_wire(cells, width, digest, queries, allowance, count_bytes, shared,
                      terminal_cells=64, inverse_rate=8, stage_queries=None, *, omit_terminal_coordinate=False):
    """Both tables include the framed bits. Disclose the entire last 16-row child."""
    size = allowance + count_bytes
    for count in cells:
        size += folding_wire(count, width, digest, queries, inverse_rate, shared,
                             terminal_cells, stage_queries, omit_terminal_coordinate=omit_terminal_coordinate).size
        stages = list(switch_stages(count, inverse_rate, terminal_cells))
        terminal = stages[-1][0] if stages else count
        size += (-terminal % 16) * width
    return size


def path_hash_seconds(profile, leaves, nodes):
    """Representative full-width leaf and two-child hashes, including Python overhead."""
    wide = profile in ("wide", "v2q")
    hash_fn = hashlib.sha384 if wide else hashlib.sha256
    sibling = hash_fn(b"sibling").digest()
    leaf = bytes(16 * (32 if wide else 16))
    samples = []
    for _ in range(5):
        start = perf_counter()
        value = sibling
        for _ in range(leaves):
            value = hash_fn(value[:1] + leaf).digest()
        for _ in range(nodes):
            value = hash_fn(value + sibling).digest()
        samples.append(perf_counter() - start)
    return median(samples)


def estimate(timings, trace, batch, endpoint, sha384, wiring, extra, rs_cost=1,
             *, inverse_rate=8, disagreement=0.4, multiproof=False, signature="outer",
             odd_scalar_cost=1):
    profile = trace["profile"]
    if signature not in ("outer", "inner", "both"):
        raise ValueError("unknown signature placement")
    signed = signature != "outer"
    outer_auth = signature != "inner"
    if extra and not outer_auth:
        raise ValueError("the measured inner signature covers a fixed 32-byte ID")
    wide = profile in ("wide", "v2q")
    width, digest = (32, 48) if wide else (16, 32)
    v2 = profile in ("v2", "v2q")
    t = {k: int(v) for k, v in trace.items() if k not in ("profile", "digest")}
    leaf = kernel(timings, profile, "signed" if signed else "sha", 150)
    sha = kernel(timings, profile, "sha", 512)
    keccak = kernel(timings, profile, "keccak", 128)
    field = kernel(timings, profile, "products", 131072)
    auth = kernel(timings, profile, "auth", 1)
    h = t["sha256"] + sha384 * t["sha384"]
    k = t["keccak"] + ceildiv(extra, 136)
    m = sum(t[key] for key in ("mul128", "mac128", "mul256", "mac256"))
    io = t["rs_in"] + t["rs_out"]
    residual = m - t["rs_ops"]
    literal = residual + rs_cost * t["rs_ops"]
    # One full interpolation per call site for the batch. Leaving an
    # expensive-to-project site literal always remains a valid option.
    projected = min(literal, residual + endpoint * io + rs_cost * t["rs_ops"] / batch)
    fixed = h * sha["prove"] / 512 + k * keccak["prove"] / 128
    if outer_auth:
        fixed += auth["prove"]

    odd_literal = odd_projected = odd_cells = odd_unit = 0
    if signed:
        odd_field = kernel(timings, profile, "odd-products", 131072)
        odd_unit = odd_field["prove"] / 131072
        # Base-field twiddles and extension products occupy separate counters.
        # The projected transform has full-width inputs, even at a base-only site.
        base_residual = t["odd_base"] - t["odd_rs_base"]
        odd_io = t["odd_rs_in"] + t["odd_rs_out"]
        odd_non_rs = t["odd_ext"] + odd_scalar_cost * base_residual
        odd_literal = odd_non_rs + rs_cost * odd_scalar_cost * t["odd_rs_base"]
        odd_projected = min(odd_literal, odd_non_rs + endpoint * odd_io +
                            rs_cost * odd_scalar_cost * t["odd_rs_full_base"] / batch)
        odd_cells = 3 * (t["odd_ext"] + base_residual) + odd_io

    def seconds(products, odd_products):
        return leaf["verify"] + wiring * (fixed + products * field["prove"] / 131072 +
                                           odd_products * odd_unit)

    # This layout materializes the projected relation at all batch sizes.
    # Inputs and outputs of the shared map already occur among the endpoints.
    binary = math.ceil(3 * residual + io + h * sha["binary"] / 512 +
                       k * keccak["binary"] / 128 + (auth["binary"] if outer_auth else 0))
    odd = odd_cells + (auth["odd"] if outer_auth else 0)
    queries = math.ceil(((251 if wide else 123) + 8) / -math.log2(1 - disagreement))
    streams = [folding_wire(batch * size, width, digest, queries, inverse_rate, multiproof)
               for size in (binary, odd)]
    # Illustrative allowance for all front-end claims, independent of PCS paths.
    allowance = (128 if wide else 64) * 1024
    byte_count = sum(s.size for s in streams) + allowance
    encoded = sum(s.encoded for s in streams)
    # Effective bytes/s of a measured GH commitment, used for a traffic scenario.
    bandwidth = field["encoded"] / field["commit"]
    odd_bandwidth = odd_field["odd_encoded"] / odd_field["commit"] if signed else bandwidth
    traffic_s = streams[0].encoded / bandwidth + streams[1].encoded / odd_bandwidth
    # Binary, full-width arithmetic column payload at the 150-block rate and
    # query count. k is an optimistic maximum under the 16-bit domain cap.
    rate = 14 if v2 else 12
    k_max = 65535 // (rate + 1) if v2 else 65536 // (rate + 2)
    binary_queries = leaf["binary_queries"] if signed else t["columns"]
    payload = ceildiv(batch * (3 * residual + io), k_max - binary_queries)
    payload *= binary_queries * width
    return dict(batch=batch, profile=profile, literal_s=seconds(literal, odd_literal),
                specialized_s=seconds(projected, odd_projected), odd_products=odd_projected,
                effective_products=projected, flat_columns=payload, proposal_bytes=byte_count,
                nodes=sum(s.nodes for s in streams), leaves=sum(s.leaves for s in streams),
                encoded_bytes=encoded, traffic_s=traffic_s, stages=sum(s.stages for s in streams),
                input_bytes=batch * (t["proof_bytes"] + (2420 if outer_auth else 0)), queries=queries,
                binary_cells=binary, odd_cells=odd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--batch", nargs="+", type=int, default=[64, 256, 1024])
    parser.add_argument("--profile", nargs="+", choices=PROFILES, default=PROFILES)
    parser.add_argument("--seed", choices=(41, 42, 43), type=int, default=41)
    parser.add_argument("--endpoint", type=float, default=1, help="product equivalents per RS endpoint")
    parser.add_argument("--rs-cost", type=float, default=1, help="product equivalents per literal RS field call")
    parser.add_argument("--signature", choices=("outer", "inner", "both"), default="outer",
                        help="where each account authorization is checked")
    parser.add_argument("--odd-scalar-cost", type=float, default=1,
                        help="odd extension-product equivalents per base-field multiply")
    parser.add_argument("--sha384", type=float, default=2.5, help="cost in SHA-256 block equivalents")
    parser.add_argument("--wiring", type=float, default=1.25, help="multiplier on proof kernels")
    parser.add_argument("--signed-extra-bytes", type=int, default=0,
                        help="additional message bytes for an outer ML-DSA check")
    parser.add_argument("--time-paths", action="store_true", help="time the modeled Merkle hash counts")
    parser.add_argument("--multiproof", action="store_true", help="share siblings within each outer tree")
    parser.add_argument("--inverse-rate", type=int, default=8, help="minimum encoded length / message length")
    parser.add_argument("--disagreement", type=float, default=0.4, help="assumed bad-column fraction for the size scenario")
    parser.add_argument("--data", type=Path, default=HERE, help="directory with timings.csv and traces.csv")
    args = parser.parse_args()
    if (min(args.batch) < 1 or min(args.endpoint, args.sha384, args.wiring) <= 0
            or args.rs_cost < 0 or args.odd_scalar_cost < 0 or args.signed_extra_bytes < 0
            or args.inverse_rate < 2 or not 0 < args.disagreement < 1):
        parser.error("expected positive sizes and costs, nonnegative RS cost and extra bytes, "
                     "an inverse rate of at least 2, and disagreement strictly between 0 and 1")
    if args.signature == "inner" and args.signed_extra_bytes:
        parser.error("the measured inner signature covers a fixed 32-byte ID")
    timings = read_csv("timings.csv", args.data)
    if args.signature == "outer":
        traces = read_csv("traces.csv", args.data)
    else:
        timings += read_csv("signed-timings.csv", args.data)
        traces = read_csv("signed-traces.csv", args.data)
    print("profile batch literal_s/tx special_s/tx special_core_s flat_col_MiB "
          "compact_MiB path_nodes leaves stages encoded_GiB traffic_s input_MiB queries with_commit_s/tx" +
          (" path_hash_ms" if args.time_paths else ""))
    for profile in args.profile:
        trace = next(r for r in traces if r["profile"] == profile and int(r["seed"]) == args.seed)
        for n in args.batch:
            e = estimate(timings, trace, n, args.endpoint, args.sha384, args.wiring,
                         args.signed_extra_bytes, args.rs_cost, inverse_rate=args.inverse_rate,
                         disagreement=args.disagreement, multiproof=args.multiproof,
                         signature=args.signature, odd_scalar_cost=args.odd_scalar_cost)
            print(profile, n, f"{e['literal_s']:.3f}", f"{e['specialized_s']:.3f}",
                  f"{n * e['specialized_s']:.1f}", f"{e['flat_columns']/2**20:.2f}",
                  f"{e['proposal_bytes']/2**20:.2f}", e["nodes"], e["leaves"], e["stages"],
                  f"{e['encoded_bytes']/2**30:.2f}", f"{e['traffic_s']:.1f}",
                  f"{e['input_bytes']/2**20:.2f}", e["queries"],
                  f"{e['specialized_s'] + e['traffic_s'] / n:.2f}",
                  *([f"{1000 * path_hash_seconds(profile, e['leaves'], e['nodes']):.2f}"]
                    if args.time_paths else []))


if __name__ == "__main__":
    main()
