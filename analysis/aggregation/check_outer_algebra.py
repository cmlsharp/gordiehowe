"""Arithmetic verifier for the V2 signed-column circuit and its two code switches."""

import operator
from dataclasses import dataclass
from itertools import zip_longest

from check_signed_private_leaf_rows import require
from check_signed_private_program import CORNER
from check_switch_terminal import (GOLD, binary_evaluations, binary_inverse, binary_mul,
                                   odd_evaluations, odd_inverse, odd_mul, values)


class Field:
    def __init__(self, binary):
        self.binary = binary
        if binary:
            self.zero, self.one, self.eta = 0, 1, 2
            self.add = self.sub = operator.xor
            self.mul, self.inverse = binary_mul, binary_inverse
        else:
            self.zero, self.one, self.eta = (0, 0, 0, 0), (1, 0, 0, 0), (2, 0, 0, 0)
            self.add = lambda a, b: tuple((x+y) % GOLD for x, y in zip(a, b))
            self.sub = lambda a, b: tuple((x-y) % GOLD for x, y in zip(a, b))
            self.mul, self.inverse = odd_mul, odd_inverse

    def decode(self, raw):
        return values(raw, self.binary)

    def eq(self, point):
        """Multilinear equality weights by increasing index, with point[0] at bit zero."""
        weights = [self.one]
        for r in point:
            upper = [self.mul(x, r) for x in weights]
            weights = [self.sub(x, y) for x, y in zip(weights, upper)] + upper
        return weights

    def dot(self, a, b):
        total = self.zero
        for x, y in zip_longest(a, b):
            require(x is not None and y is not None, "linear form dimension mismatch")
            total = self.add(total, self.mul(x, y))
        return total


def gkr_reduction(f, rounds):
    # Interpolate at 0, 1 and eta using H(1) = claim - H(0).
    # The zero-pad wire goes through the same recurrence with endpoints 1,1.
    claim = pad = f.zero
    inv_eta = f.inverse(f.eta)
    inv_diff = f.inverse(f.sub(f.one, f.eta))
    inv_prod = f.inverse(f.mul(f.eta, f.sub(f.eta, f.one)))
    for h0, h_eta, r in rounds:
        rm1, rm_eta = f.sub(r, f.one), f.sub(r, f.eta)
        l0 = f.mul(f.mul(rm1, rm_eta), inv_eta)
        l1 = f.mul(f.mul(r, rm_eta), inv_diff)
        l2 = f.mul(f.mul(r, rm1), inv_prod)
        weights = (l0, l1, l2)
        claim = f.dot(weights, (h0, f.sub(claim, h0), h_eta))
        pad = f.dot(weights, (f.one, f.sub(pad, f.one), f.one))
    return claim, pad


def wiring_value(f, plan, gate, left, right):
    """Evaluate the pinned sparse polynomial, including the implicit pad and bit rows."""
    total = f.zero
    one_bytes = (1).to_bytes(32, "little")
    for row, l, r, raw in CORNER.iter_unpack(plan.corners):
        require(row < plan.equations and max(l, r) <= plan.cells, "source corner out of bounds")
        term = f.mul(left[l], right[r])
        if raw != one_bytes:
            c, = f.decode(raw)
            require(c != f.zero and (f.binary or max(c) < GOLD), "invalid source coefficient")
            term = f.mul(term, c)
        total = f.add(total, f.mul(gate[row], term))
    total = f.add(total, f.mul(gate[plan.equations], f.mul(left[1+plan.pad], right[0])))
    for i, cell in enumerate(plan.locations):
        s = cell + 1
        term = f.mul(left[s], f.sub(right[s], right[0]))
        total = f.add(total, f.mul(gate[plan.equations+1+i], term))
    return total


def fingerprint_claim(f, plan, fingerprint, counts, u, vector):
    """Target and evaluation of the weighted cross-field bit-count rows."""
    if f.binary:
        parity = sum((c & 1) << i for i, c in enumerate(counts))
        target = f.mul(u[0], parity)
    else:
        require(len(counts) == len(u), "wrong number of odd count weights")
        target = tuple(sum(c * v[j] for c, v in zip(counts, u)) % GOLD
                       for j in range(4))
    result = f.zero
    power = 1
    for start in range(0, plan.bits, 256):
        weight = power
        for cell in plan.locations[start:start+256]:
            if f.binary:
                coefficient = f.mul(u[0], weight)
            else:
                coefficient = f.zero
                digits = weight
                while digits:
                    low = digits & -digits
                    coefficient = f.add(coefficient, u[low.bit_length()-1])
                    digits ^= low
            result = f.add(result, f.mul(coefficient, vector[cell]))
            weight = binary_mul(weight, 2)
        power = binary_mul(power, fingerprint)
    return target, result


@dataclass
class SwitchStage:
    k: int
    n: int
    rounds: list
    positions: list
    folded: list
    batch: list
    packed: bool = False


def switch_target(f, target, stages):
    for stage in stages:
        for h0, h2, r in stage.rounds:
            # H(0) = h0, [X^2]H = h2 and H(0)+H(1) = target.
            h1 = f.sub(f.sub(target, f.add(h0, h0)), h2)
            target = f.add(h0, f.mul(r, f.add(h1, f.mul(r, h2))))
        if stage.batch:
            target = f.add(f.mul(stage.batch[0], target), f.dot(stage.batch[1:], stage.folded))
    return target


def switch_pullback(f, stages, child):
    """Evaluate the first-stage linear forms against the disclosed final child.

    Work backwards. The adjoint of each fold expands each coordinate
    by its row equality weights. The dot product with any newly introduced RS
    row is an ordinary evaluation of the current child on the parent grid.
    """
    vector = child
    extra = f.zero
    for stage in reversed(stages):
        message = vector[:stage.k]
        if stage.batch:
            bits = (16 if stage.n <= 65536 else 32) if stage.packed else 0
            evaluations = (binary_evaluations(message, stage.positions, bits) if f.binary else
                           odd_evaluations(message, stage.n, stage.positions))
            extra = f.add(extra, f.dot(stage.batch[1:], evaluations))
            message = [f.mul(stage.batch[0], x) for x in message]
        row = f.eq([r for _, _, r in reversed(stage.rounds)])
        if stage.packed:
            vector = [f.mul(x, weight) for weight in row for x in message]
        else:
            vector = [f.mul(x, weight) for x in message for weight in row]
    return vector, extra


def verify_algebra(f, plan, fingerprint, counts, gate_point, gate_mix, gkr, terminal,
                   alpha, factors, u, stages, child):
    """Check the zero-claim GKR reduction, reconciliation, and final switch inner product."""
    claim, pad = gkr_reduction(f, gkr)
    gate = [f.mul(f.add(f.one, gate_mix[0]), g) for g in f.eq(gate_point)]
    left = f.eq([r for _, _, r in gkr[::2]])
    right = f.eq([r for _, _, r in gkr[1::2]])
    wiring = wiring_value(f, plan, gate, left, right)
    vector, extra = switch_pullback(f, stages, child)

    def input_weight(i):
        return f.add(left[i], f.mul(alpha, right[i]))

    wl, wr = terminal
    # The first affine claim joins the left and right GKR inputs. Slot zero
    # is the public unit, and the padding cell has its own coefficient.
    initial_target = f.sub(f.add(wl, f.mul(alpha, wr)), input_weight(0))
    input_value = f.dot((input_weight(i+1) for i in range(plan.cells)), vector)
    input_value = f.sub(input_value, f.mul(f.add(f.one, alpha), vector[plan.pad]))
    p0, p1 = factors
    # The other four terminal rows share the same physical pad cell. The
    # remaining weights batch the shared-bit fingerprint with those rows.
    targets = [initial_target, f.sub(f.mul(wiring, f.mul(wl, wr)), claim), p0, p1, f.mul(p0, p1)]
    pad_error = f.sub(pad, f.mul(wiring, f.add(f.one, f.add(wl, wr))))
    pad_cell = vector[plan.pad]
    source_values = [input_value, f.mul(pad_error, pad_cell), pad_cell, pad_cell, pad_cell]
    count_target, count_value = fingerprint_claim(f, plan, fingerprint, counts, u[5:], vector)
    target = switch_target(f, f.add(f.dot(u[:5], targets), count_target), stages)
    actual = f.add(extra, f.add(f.dot(u[:5], source_values), count_value))
    require(target == actual, "GKR, reconciliation or accumulated switch equation failed")
