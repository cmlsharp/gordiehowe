# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""Conditional RAM and wire budgets for the packed signed V2 verifier.

Use --wallets for the executable two-field aggregate. Without it, the
model includes the still hypothetical private early verifier and Keccak.
"""

import argparse
import csv
import sys
from dataclasses import dataclass
from functools import lru_cache

from estimate import ceildiv, multiproof_siblings, packet_binding, read_csv
from hash_dag_costs import keccak_profile, sha256_profile
from switch_parameters import radius_queries

LIMIT = 256_000_000_000
RESERVE = 8_000_000_000
WIDTH = DIGEST = 32
TERMINAL = 4096
MAX_WORDS = 1 << 34


def power_of_two(n):
    if n <= 0:
        raise ValueError("expected a positive dimension")
    return 1 << (n - 1).bit_length()


def with_reserve(raw):
    return RESERVE + ceildiv(5 * raw, 4)


@dataclass(frozen=True)
class Layout:
    lanes: int
    input_bytes: int
    controls: int
    packet_bits: int
    counts_bytes: int
    bits: int
    binary_native: int
    odd_native: int

    @property
    def binary_words(self):
        # Each GF(2^128) element has four GF(2^32) coordinates.
        return power_of_two(ceildiv(self.bits, 32) + 4 * self.binary_native + 1)

    @property
    def odd_words(self):
        # Use two Goldilocks coordinates even for the base-only products.
        return power_of_two(self.packet_bits + 2 * self.odd_native + 1)


@lru_cache
def layout():
    lanes = 256
    t = next(row for row in read_csv("signed-traces.csv")
             if row["profile"] == "v2" and row["seed"] == "41")
    t = {k: int(v) for k, v in t.items() if k not in ("profile", "digest")}
    headers = next(row for row in read_csv("issued-packet-layout.csv")
                   if row["case"] == "headers_only" and int(row["lanes"]) == lanes)
    controls = int(headers["control_bytes"]) + int(headers["length_bytes"])
    original = lanes * t["proof_bytes"]
    _, packet_bits, counts_bytes = packet_binding(original, lanes, WIDTH)
    # Same hash DAG, two public SHA checkpoints and RS projection as
    # switch_parameters.py --hash-layout bit-dag --public-zero-runs.
    hashes = ((t["sha256"] - 4266 - 1061) * (1 + sum(sha256_profile().values()))
              + t["keccak"] * (1 + sum(keccak_profile().values())) + 4 * 256)
    if t["mul256"] or t["mac256"]:
        raise ValueError("this layout assumes 128-bit V2 wallet arithmetic")
    binary = 3 * (t["mul128"] + t["mac128"] - t["rs_ops"]) + t["rs_in"] + t["rs_out"]
    odd = 3 * (t["odd_base"] - t["odd_rs_base"] + t["odd_ext"]) + t["odd_rs_in"] + t["odd_rs_out"]
    return Layout(lanes, original, controls, packet_bits, counts_bytes, lanes * hashes + packet_bits,
                  lanes * binary, lanes * odd)


def max_siblings(n, q):
    """At depth d at most min(2^d, q) ancestors contain a query."""
    if not 1 <= q <= n or power_of_two(n) != n:
        raise ValueError("invalid sampled tree")
    return 2 + sum(min(1 << d, q) for d in range(1, n.bit_length()-1)) - q


@dataclass(frozen=True)
class Stage:
    rows: int
    k: int
    n: int
    width: int
    final: bool = False

    @property
    def queries(self):
        return radius_queries(self.k, self.n, 178)

    @property
    def encoded(self):
        return self.n * self.rows * self.width

    @property
    def tree(self):
        return 2 * self.n * DIGEST

    def wire(self, worst=False):
        # One root per tree, two coefficients per sumcheck round. Charge
        # the terminal tape only in the last stage that actually opens.
        q = self.queries
        siblings = max_siblings(self.n, q) if worst else multiproof_siblings(self.n, q)
        terminal = ceildiv(self.k, 16) * 16 * WIDTH if self.final else 0
        return (DIGEST + 2 * (self.rows.bit_length()-1) * WIDTH + terminal
                + q * (self.rows - int(self.final)) * self.width + siblings * DIGEST)


def stages(words, binary):
    """The C++ word schedules for binary and Goldilocks sources."""
    rows, rate, width = (128, 8, 4) if binary else (32, 4, 8)
    if words < rows * 16 or words > MAX_WORDS or power_of_two(words) != words:
        raise ValueError("unsupported packed tape size")
    k = words // rows
    if rate * k > 2**32:
        raise ValueError("first grid exceeds the subfield")
    yield Stage(rows, k, rate*k, width)
    rate = 4
    while True:
        k = ceildiv(k, 16)
        yield Stage(16, k, max(16, rate * power_of_two(k)), WIDTH, k <= TERMINAL)
        if k <= TERMINAL:
            break
        rate = 8


def opening_wire(words, binary=True, worst=False):
    # The API receives the external root and target. Odd base membership
    # uses two measurements. Binary additionally opens 32 twisted forms.
    forms = 34 if binary else 2
    return forms * WIDTH + sum(s.wire(worst) for s in stages(words, binary)) - DIGEST


def h_proof_wire(wallets, worst=False):
    """Single packed H group, excluding the wallet prefix and length."""
    lanes = power_of_two(wallets * 34)
    lane_sumcheck = 3 * (lanes.bit_length() - 1)
    wire_sumchecks = 2 * 21 * 2
    line = 21
    return (DIGEST + WIDTH * (lane_sumcheck + wire_sumchecks + line)
            + opening_wire(lanes * 2**15, worst=worst))


def h_peak(wallets, group):
    if not 0 < group <= wallets:
        raise ValueError("invalid group size")
    lanes = power_of_two(group * 34)
    opening = with_reserve(binary_opening_peak(lanes * 2**15))
    return opening + 4_000_000_000 + wallets * 1_000_000 + lanes * 4096


def wire_parts(plan, worst=False):
    # The original code-switch scenarios budget two extra OOD values per
    # row and three coefficients per round. Retain the difference from
    # the implemented two-coefficient switch as a separate reserve.
    grids = list(stages(plan.binary_words, True)) + list(stages(plan.odd_words, False))
    bits = [(plan.bits + plan.binary_native + 1).bit_length(),
            (plan.packet_bits + plan.odd_native + 1).bit_length()]
    return {
        "binary opening plus root": DIGEST + opening_wire(plan.binary_words, True, worst),
        "odd opening plus root": DIGEST + opening_wire(plan.odd_words, False, worst),
        "two GKR reductions": sum((4*b + 4) * WIDTH for b in bits),
        "controls and lengths": plan.controls,
        "public SHA checkpoints": 64 * plan.lanes,
        "cross-field counts": plan.counts_bytes,
        "switch reserve": WIDTH * sum(2*s.rows + s.rows.bit_length()-1 for s in grids),
        "additional front-end reserve": 64 * 1024,
    }


def binary_opening_peak(words):
    # Same admission estimate as PackedBitOpening::projected_bytes.
    first, child, *_ = stages(words, True)
    return 2 * words * 4 + 2*first.k + 64*first.k + child.encoded + child.tree


def wallet_plan(wallets, early=False):
    """Worst-case preflight for the executable two-field V2 packet."""
    count = 2966 if early else 2609
    if not 0 < wallets <= (1 << 28) // (count * 130):
        raise ValueError("unsupported wallet count for the Goldilocks source")
    rows = power_of_two(ceildiv(wallets*5632, 3) if early else wallets*4096)
    binary = rows * (8192 if early else 2048)
    odd = power_of_two(wallets * count * 130)
    ports = 3840 if early else 1024
    # Match PackedWalletBlock::projected_bytes. The binary tape stays
    # live throughout the odd proof. Only one reduction runs at a time.
    raw = max(4 * binary + odd * 256,
              4 * binary + rows * (32 * ports + 128),
              binary_opening_peak(binary))
    peak = 4_000_000_000 + (16 if early else 8) * 1_000_000 * wallets + with_reserve(raw)
    if peak > LIMIT:
        raise ValueError(f"projected peak {peak} exceeds the 256 GB limit")
    return dict(lanes=wallets, projected_prover_bytes=peak, budget_bytes=LIMIT,
                retained_bytes=12+(11984 if early else 15696)*wallets, max_rows=rows,
                max_binary_words=binary, odd_words=odd)


def wallet_wire(wallets, sha_blocks=None, worst=False, early=False):
    """Count the complete issued packet, excluding the public statements."""
    plan = wallet_plan(wallets, early)
    bits = 18 if early else 16
    rows = (plan["max_rows"] if sha_blocks is None else
            power_of_two(ceildiv(sha_blocks, 3) if early else sha_blocks))
    if rows > plan["max_rows"]:
        raise ValueError("too many SHA blocks")
    odd = plan["odd_words"]
    # Two product coefficients per round plus the terminal pair. The SHA
    # reduction has three coefficients per row bit, two wire sumchecks
    # on bits+1 variables each and bits+1 samples on their common line.
    return dict(retained_bytes=plan["retained_bytes"], roots_and_counts=64+1024,
                odd_bytes=32*(2*(odd.bit_length()-1)+2) + opening_wire(odd, False, worst),
                binary_bytes=32*(3*(rows.bit_length()-1)+5*(bits+1))
                + opening_wire(rows*(1 << (bits-5)), True, worst))


def memory_phases(plan):
    """Simultaneously live allocations in bytes, before headroom.

    Generate and open one field at a time. The binary root is computed
    first, with the binary trace replayed from issued packets after the
    odd proof. The two roots still precede every protocol challenge.
    """
    b, bc, *_ = stages(plan.binary_words, True)
    a, ac, *_ = stages(plan.odd_words, False)
    bt, at = 4 * plan.binary_words, 8 * plan.odd_words
    # Stream templates and weights. Cap each of two partially folded
    # hand tables at 2^29 entries. Use a bounded window before that.
    gkr = 2 * 2**29 * WIDTH + 2**32
    # One worker for the prime-field FFT. Includes kernel, products,
    # factorials, twiddles, work, nodes and inverse derivatives.
    odd_fft = 8 * (6*a.n + 8*a.k)
    stored_odd = at + a.encoded + a.tree
    # Retain the child tree and the two endpoint arrays. A further
    # eight full-width arrays bound the source barycentric scratch.
    def continuation(s, c):
        # At most 16 simultaneous row transforms. Account for the
        # smaller next tree before releasing its parent, even on the
        # terminal step. Source-query interpolation runs separately.
        fft = 32 * (16*4 + 8) * c.k
        odd_scratch = 8 * ((16+12)*c.n + 8*c.k)
        return (c.encoded + c.tree + ceildiv(c.encoded + c.tree, 8)
                + 4 * s.k * WIDTH + max(fft, odd_scratch))

    return {
        "binary commitment": 2*bt + 2*b.k,
        "binary GKR": bt + gkr,
        "binary opening replay": binary_opening_peak(plan.binary_words),
        "binary interpolation": bt + bc.encoded + bc.tree + 10*b.k*WIDTH,
        "binary recursive tail": bt + continuation(b, bc),
        "odd commitment": stored_odd + odd_fft,
        "odd GKR": stored_odd + gkr,
        "odd source opening": stored_odd + ac.encoded + ac.tree + 10*a.k*WIDTH + odd_fft,
        "odd recursive tail": at + continuation(a, ac),
    }


def report(plan):
    memory = memory_phases(plan)
    peak = with_reserve(max(memory.values()))
    if peak > LIMIT:
        raise ValueError(f"projected peak {peak} exceeds the 256 GB limit")
    return memory, wire_parts(plan), wire_parts(plan, worst=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--csv", action="store_true", help="emit per-stage projections")
    parser.add_argument("--wallets", type=int, help="model the executable --packed-wallet mode")
    parser.add_argument("--rounds", action="store_true", help="include the early GKR messages")
    args = parser.parse_args()
    if args.rounds and args.wallets is None:
        parser.error("--rounds requires --wallets")
    if args.wallets is not None:
        if args.csv:
            parser.error("--csv is for the conditional hidden verifier")
        try:
            plan = wallet_plan(args.wallets, args.rounds)
        except ValueError as error:
            parser.error(str(error))
        print("Executable packed wallet", plan)
        for worst in (False, True):
            parts = wallet_wire(args.wallets, worst=worst, early=args.rounds)
            print("Maximum paths" if worst else "Expected", sum(parts.values()), parts)
        return
    plan = layout()
    memory, expected, worst = report(plan)
    if args.csv:
        writer = csv.writer(sys.stdout, lineterminator="\n")
        writer.writerow(("branch", "stage", "rows", "k", "n", "entry_bytes", "queries",
                         "encoded_bytes", "tree_bytes", "expected_wire_bytes", "max_wire_bytes"))
        for binary, count in [(True, plan.binary_words), (False, plan.odd_words)]:
            for i, s in enumerate(stages(count, binary)):
                writer.writerow(("binary" if binary else "odd", i, s.rows, s.k, s.n, s.width,
                                 s.queries, s.encoded, s.tree, s.wire(), s.wire(True)))
        return
    print(plan)
    print("Padded word counts", plan.binary_words, plan.odd_words)
    print("Phase, raw bytes, bytes with headroom")
    for name, raw in memory.items():
        print(name, raw, with_reserve(raw))
    print("Projection, expected bytes, maximum path bytes included")
    for name, size in expected.items():
        print(name, size, worst[name])
    for label, totals in [("expected", expected), ("max paths", worst)]:
        print(label, sum(totals.values()), f"{plan.input_bytes/sum(totals.values()):.2f}x")
    print("Conditional peak bytes", with_reserve(max(memory.values())))


if __name__ == "__main__":
    main()
