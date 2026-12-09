"""Audit the signed 256-wallet code-switch scenarios from the stored runs."""

import argparse
from fractions import Fraction
from math import log2

from estimate import HERE, estimate, folding_wire, read_csv, switch_stages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profile", choices=("narrow", "v2", "wide", "v2q"), default="v2")
    args = parser.parse_args()
    wide = args.profile in ("wide", "v2q")
    digest_bytes, allowance = (48, 128 * 1024) if wide else (32, 64 * 1024)
    original_bytes = 32 if wide else 16
    timings = read_csv("timings.csv", HERE) + read_csv("signed-timings.csv", HERE)
    trace = next(row for row in read_csv("signed-traces.csv", HERE)
                 if row["profile"] == args.profile and row["seed"] == "41")
    batch = 256
    model = estimate(timings, trace, batch, 1, 2.5, 1.25, 0, signature="inner")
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
        sizes = [allowance + sum(folding_wire(c, width, digest_bytes, model["queries"],
                                              multiproof=shared).size for c in cells)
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
    stage_count = len(domains)
    query_bound = Fraction(3, 5) ** model["queries"]
    algebraic_bound = Fraction(15 * total_n + 9 * stage_count, 2**field_bits)
    print(f"ideal-decider union bound at |K| >= 2^{field_bits}: "
          f"2^({log2(algebraic_bound + stage_count * query_bound):.3f})")


if __name__ == "__main__":
    main()
