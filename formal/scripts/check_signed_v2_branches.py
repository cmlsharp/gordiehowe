#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Audit the native seed-41 nested branch trace against physical proof messages."""

from __future__ import annotations

import hashlib
from pathlib import Path


FIX = Path(__file__).resolve().parents[2] / "analysis" / "fixtures"
NAME = "signed-v2-seed41"
R = lambda x: (0, x)
C = (3, 32)
F = (1, 1)
A = lambda n: (2, n)


def events(data: bytes) -> list[tuple[int, int, bytes]]:
    out = []
    pos = 0
    while pos < len(data):
        tag = data[pos]
        pos += 1
        assert tag in (0, 1, 2, 3)
        if tag == 1:
            count, size = 1, 16
        else:
            count = int.from_bytes(data[pos : pos + 8], "little")
            pos += 8
            size = count * 16 if tag == 2 else count
        assert pos + size <= len(data)
        out.append((tag, count, data[pos : pos + size]))
        pos += size
    return out


def label(domain: int, branch: int, field: bytes) -> bytes:
    return (
        b"gordiehowe.branch"
        + domain.to_bytes(8, "little")
        + branch.to_bytes(8, "little")
        + field
    )


def wire(event: tuple[int, int, bytes]) -> bytes:
    tag, count, body = event
    return bytes([tag]) + (b"" if tag == 1 else count.to_bytes(8, "little")) + body


def batch_shape(domain: int) -> list[tuple[int, int]]:
    if domain == 0:
        return [C, A(3)] + [x for _ in range(12) for x in (C, A(2))] + [
            C, F, C, A(1), C
        ]
    return [C, A(15)] + [x for _ in range(18) for x in (C, A(2))] + [
        C, F, C, A(3), C, R(26), A(2)
    ] + [x for _ in range(3) for x in (C, A(2))] + [C]


def gkr_shape(groups: list[int], terms: int) -> list[tuple[int, int]]:
    return [F, R(terms)] + [
        x for rounds in groups for x in ([y for _ in range(rounds) for y in (C, A(2))] + [C, F])
    ] + [C, A(2), C]


def main() -> None:
    proof = (FIX / f"{NAME}.proof").read_bytes()
    main_trace = (FIX / f"{NAME}.main-transcript").read_bytes()
    phase_end = 25479
    a_groups = [4, 5, 6, 7, 7, 8, 9, 12, 12, 13, 14, 15, 16, 17, 17, 16]
    h_groups = [3, 5, 5, 6, 7, 8, 9, 12, 13, 14, 14, 14, 14, 15, 20]
    for domain, start, batch_count, gkr_count, terms, groups, field in [
        (0, 1328, 29, 374, 273137, a_groups, b"Goldilocks^2"),
        (1, 59112, 63, 335, 67996, h_groups, b"GF(2^128)"),
    ]:
        prefix = main_trace[:phase_end] + b"\x00" + (33 + len(field)).to_bytes(8, "little") + label(domain, 0, field)
        domain_trace = (FIX / f"{NAME}.branch.1.{domain}.0").read_bytes()
        domain_events = events(domain_trace)
        assert domain_events[0][2] == label(domain, 0, field)
        nested_digests = []
        for branch, shape, messages in [
            (0, batch_shape(domain), proof[start : start + 16 * batch_count]),
            (1, gkr_shape(groups, terms),
             proof[start + 16 * batch_count + 32 : start + 16 * (batch_count + gkr_count) + 32]),
        ]:
            stream = (FIX / f"{NAME}.branch.2.{domain}.{branch}").read_bytes()
            parsed = events(stream)
            assert parsed[0][2] == label(domain, branch, field)
            assert [(tag, count) for tag, count, _ in parsed[1:]] == shape
            if branch == 1:
                assert parsed[1][2] == b"\x00" * 16
                assert parsed[2][2] == b"\x00" * terms
                fields = b"".join(body for tag, _, body in parsed[3:] if tag in (1, 2))
            else:
                fields = b"".join(body for tag, _, body in parsed[1:] if tag in (1, 2))
                if domain == 1:
                    assert next(body for tag, _, body in parsed if tag == 0 and body.startswith(b"gordiehowe.batch.bit-phase")) == b"gordiehowe.batch.bit-phase"
            assert fields == messages
            nested_digests.append(hashlib.sha256(prefix + stream).digest())
        for i, digest in enumerate(nested_digests):
            assert domain_events[i + 1][2][-32:] == digest
        joined = b"".join(map(wire, domain_events[:3]))
        root_label = b"relative-pack/linear-batch/v1\x00"
        if domain == 0:
            before_gamma = (
                joined + b"\x00" + len(root_label).to_bytes(8, "little") + root_label
                + wire(domain_events[4])
                + b"\x02" + (2).to_bytes(8, "little")
                + proof[start + 6480 : start + 6512]
            )
            assert domain_trace.startswith(before_gamma)
            assert len(before_gamma) == sum(len(wire(e)) for e in domain_events[:6])
        else:
            stage_label = b"gordiehowe.stage:GF(p^1) < GF(p^16) chain"
            frob_label = b"gordiehowe.frobenius"
            before_gamma = joined
            before_gamma += b"\x00" + len(stage_label).to_bytes(8, "little") + stage_label
            before_gamma += wire(domain_events[4]) + b"\x02" + (16).to_bytes(8, "little")
            before_gamma += proof[start + 6400 : start + 6656]
            before_gamma += b"\x00" + len(root_label).to_bytes(8, "little") + root_label
            before_gamma += wire(domain_events[7]) + b"\x02" + (8).to_bytes(8, "little")
            before_gamma += proof[start + 6672 : start + 6800]
            before_gamma += b"\x00" + len(frob_label).to_bytes(8, "little") + frob_label
            before_gamma += wire(domain_events[10]) + b"\x01" + proof[start + 6656 : start + 6672]
            assert domain_trace.startswith(before_gamma)
            assert len(before_gamma) == sum(len(wire(e)) for e in domain_events[:12])
        main_join = events(main_trace[phase_end:])
        assert main_join[domain][2][-32:] == hashlib.sha256(main_trace[:phase_end] + domain_trace).digest()
    assert hashlib.sha256(main_trace).digest() == proof[-32:]
    print("signed V2 branches: native shapes, proof messages, nested joins, and seal match")


if __name__ == "__main__":
    main()
