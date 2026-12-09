#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Check the signed A affine IR export and optional fresh native capture."""

from __future__ import annotations

import argparse
import gzip
import hashlib
import re
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / (
    "GordieHoweCerts/Applications/SignedPayment/AAffineData/affine-ops.bin.gz"
)
RAW_SHA = "89fcd9fc347ea04d69855b4b4f37c7cac1ae7b82f796e82bc09c6a37db94dd6e"
PROOF_SHA = "726c025abd9e43616c2cfbf8df59a06df91e8dbedc58738003e49cedebde4d4d"
FAMILIES = [("mac.A", 128, 7), ("signature.relation", 1024, 12),
            ("range.norm.z.top", 1024, 7)]
SOURCE_NAMES = {
    561: "mac.carry", 557: "mac.target_bits", 560: "msg(mac.quotient)",
    36: "norm.z.offset", 562: "signature.relation.shift",
    581: "range.norm.z.top",
}
P = 2**64 - 2**32 + 1


class Reader:
    def __init__(self, raw: bytes):
        self.raw = raw
        self.at = 0

    def take(self, n: int) -> bytes:
        result = self.raw[self.at:self.at+n]
        assert len(result) == n, "truncated affine IR"
        self.at += n
        return result

    def u(self) -> int:
        return int.from_bytes(self.take(8), "little")

    def text(self) -> str:
        return self.take(self.u()).decode()

    def op(self) -> tuple[str, int, int, bytes, list[int]]:
        name, rows, cols = self.text(), self.u(), self.u()
        params = self.take(self.u())
        return name, rows, cols, params, [self.u() for _ in range(self.u())]

    def term(self) -> tuple[int, int, int, int, int, list]:
        scale = int.from_bytes(self.take(16), "little")
        node, kind, at, count = [self.u() for _ in range(4)]
        ops = [self.op() for _ in range(self.u())]
        if kind == 3:
            self.take(16 * count)
        return scale, node, kind, at, count, ops


def inspect(raw: bytes) -> list[tuple[str, int, list]]:
    assert len(raw) == 113198
    assert hashlib.sha256(raw).hexdigest() == RAW_SHA
    r = Reader(raw)
    assert r.u() == len(FAMILIES)
    rows = []
    for name, count, nterms in FAMILIES:
        actual_name, actual_count, actual_nterms = r.text(), r.u(), r.u()
        assert (actual_name, actual_count, actual_nterms) == (name, count, nterms)
        rows.append((name, count, [r.term() for _ in range(nterms)]))
    assert r.at == len(raw), "surplus affine IR bytes"
    assert [op[0] for t in rows[0][2] for op in t[5]] == [
        "gather", "mac_conv", "gather", "mac_conv"]
    assert [op[0] for t in rows[1][2] for op in t[5]] == [
        "gather", "poly_broadcast", "gather", "poly_broadcast",
        "poly_mat_vec", "poly_mat_vec", "poly_mat_vec"]
    assert not any(t[5] for t in rows[2][2])
    assert sum(n for _, n, _ in rows) == 2176
    mac = rows[0][2]
    assert [t[:5] for t in mac] == [
        (26210, 561, 2, 0, 128), (P-26210, 614, 0, 24069, 128),
        (P-1, 37, 0, 1536, 6144), (P-1, 32, 0, 1024, 512),
        (1, 557, 1, 0, 128), (P-1, 552, 0, 8704, 128),
        (2, 560, 1, 0, 128)]
    # The two gathers concatenate the 6,144 and 512 cells into 52 x 128.
    for term, left in [(mac[2], True), (mac[3], False)]:
        gather, conv = term[5]
        g = [int.from_bytes(gather[3][i:i+8], "little")
             for i in range(0, len(gather[3]), 8)]
        assert g[:2] == [term[4], 6656]
        assert g[2:] == ((list(range(6144)) + [6144]*512) if left else
                         ([512]*6144 + list(range(512))))
        assert conv[0:3] == ("mac_conv", 128, 6656)
        assert conv[3] == (128).to_bytes(8, "little") + (52).to_bytes(8, "little")
        assert conv[4] == [554]
    sig = rows[1][2]
    assert [t[:5] for t in sig] == [
        (1, 571, 0, 8832, 1024), (256, 572, 0, 9856, 1024),
        (65536, 573, 0, 10880, 1024),
        (8192, 32, 0, 1024, 512), (P-16384, 32, 0, 1024, 512),
        (P-1, 576, 0, 11904, 1024), (P-645, 577, 0, 12928, 1024),
        (1, 36, 1, 0, 1024), (P-1, 562, 1, 0, 1024),
        (P-8380417, 597, 0, 20096, 1024),
        (P-5405368965, 598, 0, 21120, 1024),
        (P-3486462982425, 599, 0, 22144, 1024)]
    for term, parity in [(sig[3], 0), (sig[4], 1)]:
        gather, broadcast = term[5]
        g = [int.from_bytes(gather[3][i:i+8], "little")
             for i in range(0, len(gather[3]), 8)]
        assert g == [512, 256] + list(range(parity, 512, 2))
        assert broadcast[:3] == ("poly_broadcast", 1024, 256)
        assert broadcast[4] == [28]
    assert [t[5][0][4] for t in sig[5:8]] == [[27]]*3
    assert [t[:5] for t in rows[2][2]] == [
        (1, 581, 1, 0, 1024), (P-1, 576, 0, 11904, 1024),
        (P-645, 577, 0, 12928, 1024), (1, 36, 1, 0, 1024),
        (P-1, 36, 1, 0, 1024), (P-1, 579, 0, 13952, 1024),
        (P-645, 580, 0, 14976, 1024)]
    return rows


def check_log(path: Path, rows: list[tuple[str, int, list]]) -> None:
    log = path.read_text()
    assert f"GH_PROOF_DIGEST {PROOF_SHA} bytes=126828" in log
    for name, count, terms in rows:
        assert re.search(rf"GH_[AH]_AFFINE name={re.escape(name)} "
                         rf"row0=\d+ n={count} terms={len(terms)}", log)
    source = re.findall(r"GH_[AH]_AFFINE_TERM src=(\d+) id=(\d+) name=(\S+) "
                        r"at=(\d+) in_n=(\d+) chain=(\d+) konst=(\d+)", log)
    assert len(source) == 26, f"expected 26 affine source terms, got {len(source)}"
    # The description encodes kCell positions through TreeLayout::legacy_coord:
    # its root-owned 420 cells and four prefix cells precede this A child.
    expected = [(str(t[2]), str(t[1]),
                 str(t[3] + (424 if t[2] == 0 else 0)), str(t[4]),
                 str(len(t[5]))) for _, _, terms in rows for t in terms]
    actual = [(src, node, at, count, chain) for src, node, _, at, count, chain, _
              in source[:26]]
    assert actual == expected, "native source metadata differs from the IR"
    for src, node, name, *_ in source[:26]:
        assert name == ("<cell>" if src == "0" else SOURCE_NAMES[int(node)]), (
            f"unexpected source name for node {node}: {name}")
    print("signed A affine source names:")
    for src, node, name, at, count, chain, _ in source[:26]:
        print(f"  id={node} {name}: kind={src} at={at} n={count} ops={chain}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--native", type=Path, help="fresh GH_DUMP_A_AFFINE raw export")
    ap.add_argument("--log", type=Path, help="corresponding native benchmark log")
    args = ap.parse_args()
    raw = gzip.decompress(DATA.read_bytes())
    rows = inspect(raw)
    if args.native:
        assert args.native.read_bytes() == raw, "fresh A affine IR differs"
    if args.log:
        check_log(args.log, rows)
    print("signed V2 A affine IR: 2,176 source rows, 26 compiled terms match")


if __name__ == "__main__":
    main()
