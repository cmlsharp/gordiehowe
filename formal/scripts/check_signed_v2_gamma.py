#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Replay the native signed V2 branches from the physical seed-41 proof.

This fast differential companion to the Lean wire model checks every typed
branch byte against the native verifier trace, then checks the two complete
pre-gamma transcript hashes against the pinned seed-41 native keys. An
optional fresh native verifier log can be checked against the same fixture.
"""

from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

FIX = Path(__file__).resolve().parents[2] / "analysis" / "fixtures"
NAME = "signed-v2-seed41"
PROOF_SHA256 = "726c025abd9e43616c2cfbf8df59a06df91e8dbedc58738003e49cedebde4d4d"
GAMMA_KEYS = (
    "62a45b0c5182a5fda4918ad913562ef01e98a287cad87d23b8417dfca33acc32",
    "46dd0109ee9c1bf6d56695bfd77bc2e89e6d92333aff1f1c071407103010b43e",
)
H_BIT_EQ_SHA256 = "402e7dcb97e85620df4e682edbd8d532c4107388719dd8d086addde491fdc5f0"
MASK = (1 << 64) - 1
ROT = ((0, 36, 3, 41, 18), (1, 44, 10, 45, 2), (62, 6, 43, 15, 61),
       (28, 55, 25, 21, 56), (27, 20, 39, 8, 14))
RC = (0x1, 0x8082, 0x800000000000808A, 0x8000000080008000,
      0x808B, 0x80000001, 0x8000000080008081, 0x8000000000008009,
      0x8A, 0x88, 0x80008009, 0x8000000A, 0x8000808B,
      0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
      0x8000000000008002, 0x8000000000000080, 0x800A,
      0x800000008000000A, 0x8000000080008081, 0x8000000000008080,
      0x80000001, 0x8000000080008008)


def keccak_f(a: list[int]) -> None:
    for rc in RC:
        c = [a[x + 5*y] ^ a[x + 5*(y+1)] ^ a[x + 5*(y+2)] ^
             a[x + 5*(y+3)] ^ a[x + 5*(y+4)] for x in range(5) for y in [0]]
        for x in range(5):
            d = c[(x-1) % 5] ^ ((c[(x+1) % 5] << 1) | (c[(x+1) % 5] >> 63)) & MASK
            for y in range(5):
                a[x + 5*y] ^= d
        b = [0] * 25
        for x in range(5):
            for y in range(5):
                v, n = a[x + 5*y], ROT[x][y]
                b[y + 5*((2*x+3*y) % 5)] = ((v << n) | (v >> (64-n))) & MASK if n else v
        for x in range(5):
            for y in range(5):
                a[x + 5*y] = b[x + 5*y] ^ ((~b[(x+1) % 5 + 5*y]) & b[(x+2) % 5 + 5*y])
        a[0] ^= rc


def fs_xof(key: bytes, seed: bytes, length: int = 32) -> bytes:
    label = b"Longfellow-FS-XOF-v1"
    header = bytes((1, 136, 1, 0, 1, 8*len(label))) + label
    payload = header.ljust(136, b"\0") + key + seed
    payload += b"\x04"
    payload = payload.ljust(((len(payload) // 136) + 1) * 136, b"\0")
    payload = payload[:-1] + bytes((payload[-1] | 0x80,))
    a = [0] * 25
    for start in range(0, len(payload), 136):
        block = payload[start:start+136]
        for i in range(17):
            a[i] ^= int.from_bytes(block[8*i:8*i+8], "little")
        keccak_f(a)
    out = bytearray()
    while len(out) < length:
        out.extend(b"".join(x.to_bytes(8, "little") for x in a[:17]))
        if len(out) < length:
            keccak_f(a)
    return bytes(out[:length])


def gf128_mul(x: int, y: int) -> int:
    out = 0
    for _ in range(128):
        if y & 1:
            out ^= x
        y >>= 1
        x = (x << 1) ^ (0x87 if x >> 127 else 0)
        x &= (1 << 128) - 1
    return out


def bit_eq(rho: list[bytes]) -> bytes:
    assert len(rho) == 4
    point = [int.from_bytes(x, "little") for x in rho]
    values = []
    for b in range(16):
        v = 1
        for j in range(4):
            v = gf128_mul(v, point[j] if b & (1 << j) else 1 ^ point[j])
        values.append(v.to_bytes(16, "little"))
    return b"".join(values)


def bstr(x: bytes) -> bytes:
    return b"\0" + len(x).to_bytes(8, "little") + x


def arr(n: int, x: bytes) -> bytes:
    assert len(x) == 16*n
    return b"\x02" + n.to_bytes(8, "little") + x


def close(p: bytes, seed: bytes) -> bytes:
    return b"\x03" + (32).to_bytes(8, "little") + fs_xof(hashlib.sha256(p).digest(), seed)


def branch_payload(d: int, b: int, name: bytes) -> bytes:
    return b"gordiehowe.branch" + d.to_bytes(8, "little") + b.to_bytes(8, "little") + name


def join_payload(d: int, b: int, digest: bytes) -> bytes:
    return b"gordiehowe.join" + d.to_bytes(8, "little") + b.to_bytes(8, "little") + digest


def replay(p: bytes, seed: bytes, data: bytes, events: list[tuple[str, int | bytes]],
           bit_rho: list[bytes] | None = None) -> bytes:
    offset = 0
    in_bit_phase = False
    for kind, value in events:
        if kind == "close":
            if in_bit_phase and bit_rho is not None:
                bit_rho.append(fs_xof(hashlib.sha256(p).digest(), seed)[:16])
            p += close(p, seed)
        elif kind == "zero":
            p += b"\x01" + bytes(16)
        elif kind == "zero_bytes":
            p += bstr(bytes(value))
        elif kind == "label":
            p += bstr(value)
            if value == b"gordiehowe.batch.bit-phase":
                in_bit_phase = True
        elif kind == "field":
            p += b"\x01" + data[offset:offset+16]
            offset += 16
        elif kind == "array":
            n = value
            p += arr(n, data[offset:offset+16*n])
            offset += 16*n
        else:
            raise AssertionError(kind)
    assert offset == len(data)
    return p


def events(d: int, b: int) -> list[tuple[str, int | bytes]]:
    c = ("close", 0)
    f = ("field", 0)
    a = lambda n: ("array", n)
    if b == 0 and d == 0:
        return [c, a(3)] + [x for _ in range(12) for x in (c, a(2))] + [c, f, c, a(1), c]
    if b == 0:
        return ([c, a(15)] + [x for _ in range(18) for x in (c, a(2))] +
                [c, f, c, a(3), c, ("label", b"gordiehowe.batch.bit-phase"), a(2)] +
                [x for _ in range(3) for x in (c, a(2))] + [c])
    groups = ([4,5,6,7,7,8,9,12,12,13,14,15,16,17,17,16] if d == 0 else
              [3,5,5,6,7,8,9,12,13,14,14,14,14,15,20])
    return ([("zero", 0), ("zero_bytes", 273137 if d == 0 else 67996)] +
            [x for n in groups for x in ([y for _ in range(n) for y in (c, a(2))] + [c, f])] +
            [c, a(2), c])


def main() -> None:
    assert fs_xof(bytes.fromhex("6d343ca6c0f2ed7fb7bdbe0539c7aa2f38486c2480114f6b95865b92de070b1b"),
                  bytes(range(160, 192))) == bytes.fromhex(
                      "f4151b4d0b0994acc6570f163f4234d46a4ba9e477320ce14f215e6b7ef77eaf")
    proof = (FIX / f"{NAME}.proof").read_bytes()
    assert hashlib.sha256(proof).hexdigest() == PROOF_SHA256
    main_at_fork = (FIX / f"{NAME}.main-transcript").read_bytes()[:25479]
    main_keys = (FIX / f"{NAME}.main-keys").read_bytes()
    assert len(main_at_fork) == 25479 and hashlib.sha256(main_at_fork).digest() == main_keys[-32:]
    seed = proof[:32]
    domains = [proof[1328:59112], proof[59112:126796]]
    if len(sys.argv) > 1:
        native_log = Path(sys.argv[1]).read_text()
        proof_digest = re.search(r"GH_PROOF_DIGEST ([0-9a-f]{64}) bytes=(\d+)", native_log)
        assert proof_digest is not None
        assert proof_digest.group(1) == PROOF_SHA256
        assert int(proof_digest.group(2)) == len(proof)
        native_keys = re.findall(r"GH_GAMMA_KEY field_bytes=16 ngamma=(29|53) open=0 ([0-9a-f]{64})", native_log)
        assert [int(n) for n, _ in native_keys] == [29, 53, 29, 53]
        assert native_keys[:2] == native_keys[2:]
        assert tuple(key for _, key in native_keys[:2]) == GAMMA_KEYS
        assert "PQ_RESULT" in native_log and native_log.strip().split("PQ_RESULT")[-1].splitlines()[0].strip().endswith(" 1")
    if len(sys.argv) > 2:
        stage_log = Path(sys.argv[2]).read_text()
        assert stage_log.count("GH_STAGE_META order=352 touching=336 first=15 d=16") == 2
        assert stage_log.count("GH_STAGE_PRODUCT touching_index=335 order_index=351 extra_index=335") == 2
        assert hashlib.sha256(proof).hexdigest() in stage_log
        assert stage_log.strip().split("PQ_RESULT")[-1].splitlines()[0].strip().endswith(" 1")
    for d, domain in enumerate(domains):
        name = b"Goldilocks^2" if d == 0 else b"GF(2^128)"
        batch_count, gkr_count = ((29, 374) if d == 0 else (63, 335))
        spans = [domain[:16*batch_count], domain[16*batch_count+32:16*(batch_count+gkr_count)+32]]
        branch = []
        for b in (0, 1):
            prefix = main_at_fork + bstr(branch_payload(d, 0, name)) + bstr(branch_payload(d, b, name))
            bit_rho: list[bytes] = []
            child = replay(prefix, seed, spans[b], events(d, b), bit_rho)
            assert len(bit_rho) == (4 if d == 1 and b == 0 else 0)
            if d == 1 and b == 0:
                eq_bytes = bit_eq(bit_rho)
                assert hashlib.sha256(eq_bytes).hexdigest() == H_BIT_EQ_SHA256
                if len(sys.argv) > 3:
                    assert eq_bytes == Path(sys.argv[3]).read_bytes()
            trace = (FIX / f"{NAME}.branch.2.{d}.{b}").read_bytes()
            suffix = child[len(main_at_fork) + len(bstr(branch_payload(d, 0, name))):]
            if suffix != trace:
                first = next((i for i, (a, z) in enumerate(zip(suffix, trace)) if a != z), min(len(suffix), len(trace)))
                raise AssertionError(f"domain {d} child {b} transcript bytes: lengths {len(suffix)}/{len(trace)}, first mismatch {first}, {suffix[first:first+16].hex()}/{trace[first:first+16].hex()}")
            if b == 0:
                tampered = bytes((spans[b][0] ^ 1,)) + spans[b][1:]
                assert replay(prefix, seed, tampered, events(d, b)) != child
            branch.append(hashlib.sha256(child).digest())
        suffix = bstr(branch_payload(d, 0, name))
        suffix += b"".join(bstr(join_payload(d, b, branch[b])) for b in (0, 1))
        if d == 0:
            label = b"relative-pack/linear-batch/v1\0"
            suffix += bstr(label)
            suffix += close(main_at_fork + suffix, seed) + arr(2, domain[6480:6512])
        else:
            for label, payload in ((b"gordiehowe.stage:GF(p^1) < GF(p^16) chain", arr(16, domain[6400:6656])),
                                   (b"relative-pack/linear-batch/v1\0", arr(8, domain[6672:6800])),
                                   (b"gordiehowe.frobenius", b"\x01" + domain[6656:6672])):
                suffix += bstr(label)
                suffix += close(main_at_fork + suffix, seed) + payload
        key = hashlib.sha256(main_at_fork + suffix).hexdigest()
        assert key == GAMMA_KEYS[d], f"domain {d} gamma key"
        root_label = bstr(b"relative-pack/linear-batch/v1\0")
        assert root_label in suffix
        assert hashlib.sha256(main_at_fork + suffix.replace(
            root_label, bstr(b"relative-pack/linear-batch/v1"), 1)).hexdigest() != key
        if d == 1:
            stage_label = bstr(b"gordiehowe.stage:GF(p^1) < GF(p^16) chain")
            assert stage_label in suffix
            assert hashlib.sha256(main_at_fork + suffix.replace(stage_label, b"", 1)).hexdigest() != key
        print(f"{name.decode()}: two full native branch traces and pre-gamma key match; {key}")


if __name__ == "__main__":
    main()
