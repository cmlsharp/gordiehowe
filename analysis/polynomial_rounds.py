#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""The round errors of the polynomial opening test of one domain, as exact rationals.

A domain's PQ_PARAMS record (lib/bench/bench_hook.h) gives its tableau and the test's
parameters: ligero.N, k, t, s (the batching degree), A (the cutoff), systems (the bound on the
systems of capacity at least the cutoff), ldt_reps (the batching round's repetitions) and
second_batch. With q the field's order and pf = 1 when the tableau has subfield rows, the rounds
are (lib/gordiehowe/compiler/ligero_choice.h's choose_polynomial):

  without the second batching
    batching    (C(N, k + 2s + 1) / q^(s + 1) + systems / q)^ldt_reps
    constraint  1 / q
    column      (C(A - 1, t) + pf C(k - 1 + s, t)) / C(N, t)
  with the second batching (one repetition, systems = 0)
    batching    C(N, k + 2s + 1) / q^(s + 1)
    constraint  2 / q          (beta, alphal and alphaq in one verifier message)
    column      (C(A - 1, t) + pf C(k - 1 + s, t)) / C(N, t),  A = max(2k + s, k + 2s + 1)

rounds() returns them; check() also verifies the conditions on the cutoff and the record's own
bits. second_batch_parameters() solves the second batching's rule for a tableau, as
choose_polynomial does (the least s, the cutoff, the least t).

Usage: python3 analysis/polynomial_rounds.py N k s A t SYSTEMS REPS Q PF SECOND
       (Q the field's order as an expression, e.g. 2**128; PF and SECOND 0 or 1)
"""
import math
import sys
from fractions import Fraction


def rounds(N, k, s, A, t, systems, reps, q, pf, second):
    """dict(batching, constraint, column) of Fractions."""
    mu = Fraction(math.comb(N, k + 2 * s + 1), q ** (s + 1))
    column = Fraction(math.comb(A - 1, t) + (math.comb(k - 1 + s, t) if pf else 0),
                      math.comb(N, t))
    if second:
        if reps != 1 or systems != 0:
            raise ValueError("the second batching has one repetition and no bound on the systems")
        return {"batching": mu, "constraint": Fraction(2, q), "column": column}
    return {"batching": (mu + Fraction(systems, q)) ** reps, "constraint": Fraction(1, q),
            "column": column}


def log2_fraction(x):
    """log2 of a positive Fraction of any size."""
    def lg(n):
        sh = max(0, n.bit_length() - 1000)
        return math.log2(n >> sh) + sh
    return lg(x.numerator) - lg(x.denominator)


def meets(x, half):
    """x <= 2^-(half/2), exactly."""
    return x * x * (1 << half) <= 1


def check(N, k, s, A, t, systems, reps, q, pf, second, half, products=False):
    """The rounds, after checking the conditions the analysis reads: the cutoff's floor, the
    Johnson condition and the systems' bound without the second batching, the cutoff's value
    with it, t below the row dimension (the operand rows' with products), and every round within
    2^-(half/2)."""
    if A < max(2 * k + s, k + 2 * s + 1) or A > N:
        raise ValueError("cutoff outside [max(2k + s, k + 2s + 1), N]")
    if second:
        if A != max(2 * k + s, k + 2 * s + 1):
            raise ValueError("the second batching's cutoff is max(2k + s, k + 2s + 1)")
    else:
        l = k + 2 * s - 1
        if A * A <= N * l:
            raise ValueError("cutoff below the Johnson cutoff")
        if systems != N * (A - l) // (A * A - N * l):
            raise ValueError("systems is not the Johnson bound at the cutoff")
    if t >= ((k + 1) // 2 if products else k):
        raise ValueError("t too large for the rows' blinding")
    r = rounds(N, k, s, A, t, systems, reps, q, pf, second)
    for name, x in r.items():
        if not meets(x, half):
            raise ValueError(f"the {name} round misses the target")
    return r


def second_batch_parameters(N, k, q, half, pf, products=False):
    """(s, A, t) of the second batching's rule at the target 2^-(half/2), or None."""
    if not meets(Fraction(2, q), half):
        return None
    s = 0
    while not meets(Fraction(math.comb(N, k + 2 * s + 1), q ** (s + 1)), half):
        s += 1
        if k + 2 * s + 1 > N:
            return None
    A = max(2 * k + s, k + 2 * s + 1)
    if A > N:
        return None
    for t in range(1, ((k + 1) // 2 if products else k)):
        x = Fraction(math.comb(A - 1, t) + (math.comb(k - 1 + s, t) if pf else 0),
                     math.comb(N, t))
        if meets(x, half):
            return s, A, t
    return None


def main(argv):
    if len(argv) != 11:
        raise SystemExit(__doc__)
    N, k, s, A, t, systems, reps = (int(x) for x in argv[1:8])
    q = int(eval(argv[8], {"__builtins__": {}}))
    pf, second = int(argv[9]) != 0, int(argv[10]) != 0
    for name, x in rounds(N, k, s, A, t, systems, reps, q, pf, second).items():
        print(f"{name}: 2^{log2_fraction(x):.3f}")


if __name__ == "__main__":
    main(sys.argv)
