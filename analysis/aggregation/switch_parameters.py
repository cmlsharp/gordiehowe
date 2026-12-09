"""Audit the signed 256-wallet code-switch scenarios from the stored runs."""

import argparse
from fractions import Fraction
from math import log2

from estimate import (HERE, bound_packet_wire, ceildiv, estimate, folding_wire,
                      packet_binding, read_csv, switch_stages)


def radius_queries(k, n, reference_queries):
    """Least q whose exact miss probability is at most (3/5)^reference_queries."""
    # This also leaves the extra column required by the C++ schedule check.
    radius = (n - k) // 2 - 1
    if radius < 0:
        raise ValueError("the grid cannot correct one column")
    good = n - radius - 1
    miss, total = 5**reference_queries, 3**reference_queries
    for q in range(1, n + 1):
        miss *= good - q + 1
        total *= n - q + 1
        if miss <= total:
            return q
    raise AssertionError("sampling the full grid must detect a disagreement")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("narrow", "v2", "wide", "v2q"), default="v2")
    parser.add_argument("--hash-layout", choices=("packed", "bit-dag"), default="packed",
                        help="use measured GH hash gates or individually allocated Boolean gates")
    parser.add_argument("--terminal-sweep", action="store_true",
                        help="compare stopping depths in the non-private outer proof")
    parser.add_argument("--rate-sweep", action="store_true",
                        help="price public 16-row RS rates with exact distinct-query budgets")
    parser.add_argument("--public-run-layout", action="store_true",
                        help="charge the measured public V2 run controls and all u64 packet lengths")
    parser.add_argument("--public-zero-runs", action="store_true",
                        help="disclose two SHA chaining states and verify the signed V2 GKR zero blocks publicly")
    parser.add_argument("--omit-terminal-coordinate", action="store_true",
                        help="send fifteen field elements at final switch queries")
    args = parser.parse_args()
    if args.public_run_layout and args.profile != "v2":
        parser.error("the run-control measurement uses the signed V2 ROM wallet format")
    if args.public_zero_runs and args.profile != "v2":
        parser.error("the measured zero-block schedules use the signed V2 ROM wallet")
    wide = args.profile in ("wide", "v2q")
    if wide and args.hash_layout == "bit-dag":
        parser.error("the bit-DAG counter implements SHA-256 and Keccak-f[1600]; wide wallets also use SHA-384")
    digest_bytes, allowance = (48, 128 * 1024) if wide else (32, 64 * 1024)
    original_bytes = 32 if wide else 16
    timings = read_csv("timings.csv", HERE) + read_csv("signed-timings.csv", HERE)
    trace = next(row for row in read_csv("signed-traces.csv", HERE)
                 if row["profile"] == args.profile and row["seed"] == "41")
    batch = 256
    checkpoint_bytes = 64 * batch if args.public_zero_runs else 0
    public_bytes = checkpoint_bytes
    if args.public_run_layout:
        layout = next(row for row in read_csv("issued-packet-layout.csv", HERE)
                      if row["case"] == "headers_only" and int(row["lanes"]) == batch)
        controls = int(layout["control_bytes"]) + int(layout["length_bytes"])
        public_bytes += controls
        print("charged public run controls and lengths (bytes)", controls)
    if args.public_zero_runs:
        public_blocks = 4266 + 1061
        trace = {**trace, "sha256": str(int(trace["sha256"]) - public_blocks)}
        print("public SHA-256 blocks per wallet", public_blocks, "block checkpoint bytes", checkpoint_bytes)
    model = estimate(timings, trace, batch, 1, 2.5, 1.25, 0, signature="inner")
    if args.hash_layout == "bit-dag":
        from hash_dag_costs import keccak_profile, sha256_profile
        # The local Option Cell type also allocates a sentinel at each call.
        sha_cells = 1 + sum(sha256_profile().values())
        keccak_cells = 1 + sum(keccak_profile().values())
        products = sum(int(trace[key]) for key in ("mul128", "mac128", "mul256", "mac256"))
        other = 3 * (products - int(trace["rs_ops"])) + int(trace["rs_in"]) + int(trace["rs_out"])
        model["binary_cells"] = other + int(trace["sha256"]) * sha_cells + int(trace["keccak"]) * keccak_cells
        print("allocated cells per SHA-256 compression and Keccak permutation", sha_cells, keccak_cells)
    if args.public_zero_runs:
        # Charge both 256-bit boundaries of each of the two chains.
        model["binary_cells"] += 4 * 256
    cells = [batch * model[key] for key in ("binary_cells", "odd_cells")]
    print("stream stage k n e unique_gap roots first_fold_loss_bits")
    domains = []
    for stream, count in zip(("binary", "odd"), cells):
        for stage, (k, n, _) in enumerate(switch_stages(count)):
            e = 2 * n // 5
            gap = n - k - 2 * (e + 1)
            # With nonnegative gap, SwitchRadius.sixteen_row_lower_bound applies.
            roots = e + 1 if gap >= 0 else 0
            domains.append(n)
            print(stream, stage, k, n, e, gap, roots,
                  f"{log2(roots):.3f}" if roots else "n/a")
    print("\nfield_bytes plain_bytes plain_ratio expected_multiproof_bytes expected_ratio")
    for width in (original_bytes, 2 * original_bytes):
        sizes = [checkpoint_bytes + allowance + sum(folding_wire(c, width, digest_bytes, model["queries"],
                                              multiproof=shared, omit_terminal_coordinate=args.omit_terminal_coordinate).size
                                        for c in cells)
                 for shared in (False, True)]
        print(width, sizes[0], f"{model['input_bytes'] / sizes[0]:.2f}",
              sizes[1], f"{model['input_bytes'] / sizes[1]:.2f}")
    # Each of four scalar folds has at most 8N, 4N, 2N, N exceptions.
    total_n = sum(domains)
    print("\nfar-to-near union numerator over both streams:", 15 * total_n)
    for bits in (8 * original_bytes, 16 * original_bytes):
        bound = Fraction(15 * total_n, 2**bits)
        print(f"uniform field of size 2^{bits}: at most 2^({log2(bound):.3f})"
              " for these fold events")
    field_bits = 16 * original_bytes - 1  # also covers the proposed odd extension
    words, bits, count_bytes = packet_binding(model["input_bytes"], batch, 2 * original_bytes)
    bound_cells = [count + bits for count in cells]
    bound_domains = [n for count in bound_cells for _, n, _ in switch_stages(count)]
    print("\nfull packet-bit copies in each field, including ordered u64le lengths")
    print("framed words", words, "bits per copy", bits, "count bytes", count_bytes)
    print("separate_bytes separate_ratio expected_shared_bytes expected_shared_ratio")
    sizes = [public_bytes + bound_packet_wire(bound_cells, 2 * original_bytes, digest_bytes,
                               model["queries"], allowance, count_bytes, shared,
                               omit_terminal_coordinate=args.omit_terminal_coordinate)
             for shared in (False, True)]
    print(sizes[0], f"{model['input_bytes'] / sizes[0]:.2f}",
          sizes[1], f"{model['input_bytes'] / sizes[1]:.2f}")
    if args.terminal_sweep:
        print("\nterminal_cap binary_stages odd_stages expected_shared_bytes ratio")
        for cap in (16, 64, 256, 1024, 4096, 16384, 65536):
            depth = [len(list(switch_stages(c, terminal_cells=cap))) for c in bound_cells]
            assert all(depth)
            size = public_bytes + bound_packet_wire(bound_cells, 2 * original_bytes, digest_bytes,
                                     model["queries"], allowance, count_bytes, True, cap,
                                     omit_terminal_coordinate=args.omit_terminal_coordinate)
            print(cap, *depth, size, f"{model['input_bytes'] / size:.2f}")
    if args.rate_sweep:
        print("\nrate_denominator min_queries max_queries expected_shared_bytes ratio encoded_TiB fold_error_log2")
        def queries(k, n):
            return radius_queries(k, n, model["queries"])
        for rate in (2, 4, 8, 16, 32, 64):
            binary, odd = (list(switch_stages(c, rate, 4096)) for c in bound_cells)
            # The implemented odd-field grid uses base Goldilocks roots of unity.
            if any(n > 2**32 for _, n, _ in odd):
                continue
            stages = binary + odd
            opened = [queries(k, n) for k, n, _ in stages]
            size = public_bytes + bound_packet_wire(bound_cells, 2 * original_bytes, digest_bytes,
                                      model["queries"], allowance, count_bytes, True, 4096, rate, queries,
                                      omit_terminal_coordinate=args.omit_terminal_coordinate)
            points = sum(n for _, n, _ in stages)
            traffic = points * 16 * (2 * original_bytes)
            print(rate, min(opened), max(opened), size, f"{model['input_bytes'] / size:.2f}",
                  f"{traffic / 2**40:.2f}", f"{log2(15 * points) - field_bits:.2f}")
    print("framed layouts (n/k/terminal rounding charged)")
    for stream, count in zip(("binary", "odd"), bound_cells):
        stages = list(switch_stages(count))
        print(stream, "stages", len(stages), "first k,n", stages[0][:2],
              "final fields", 16 * ceildiv(stages[-1][0], 16))
    stage_count = len(bound_domains)
    total_n = sum(bound_domains)
    print("framed stages", stage_count, "far-to-near numerator", 15 * total_n)
    print("encoded bytes across both streams", sum(bound_domains) * 16 * (2 * original_bytes))
    print("fixed unequal packet tapes: log2 probability at most",
          f"{log2(words - 1) - 16 * original_bytes:.3f}")
    query_bound = Fraction(3, 5) ** model["queries"]
    algebraic_bound = Fraction(15 * total_n + 9 * stage_count, 2**field_bits)
    print(f"ideal-decider union bound at |K| >= 2^{field_bits}: "
          f"2^({log2(algebraic_bound + stage_count * query_bound):.3f})")


if __name__ == "__main__":
    main()
