#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Check the signed A Boolean batch's native operand map and L routing."""

import argparse
import hashlib
from pathlib import Path

PROOF_SHA = "726c025abd9e43616c2cfbf8df59a06df91e8dbedc58738003e49cedebde4d4d"
KERNEL_SHA = "424e19f14579894f7c467d829252e2bfd52c34f2b8a5cebbbd449ba3d40c8969"
WORD_AT_SHA = "2fd2f34c0896ef252e84959bbb1cd1ffd9adb0d7c8e2d41cb04b7589b7708747"
P = 2**64 - 2**32 + 1


class Reader:
    def __init__(self, data: bytes):
        self.data, self.pos = data, 0

    def take(self, n: int) -> bytes:
        b = self.data[self.pos:self.pos+n]
        assert len(b) == n, "truncated batch map"
        self.pos += n
        return b

    def u(self) -> int:
        return int.from_bytes(self.take(8), "little")

    def text(self) -> str:
        return self.take(self.u()).decode()

    def elt(self) -> tuple[int, int]:
        a, b = self.u(), self.u()
        assert a < P and b < P, "noncanonical Goldilocks extension element"
        return a, b


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kernel", type=Path, required=True)
    ap.add_argument("--word-at", type=Path, required=True)
    ap.add_argument("--log", type=Path, required=True)
    a = ap.parse_args()
    k, w = a.kernel.read_bytes(), a.word_at.read_bytes()
    assert hashlib.sha256(k).hexdigest() == KERNEL_SHA
    assert hashlib.sha256(w).hexdigest() == WORD_AT_SHA
    assert f"GH_PROOF_DIGEST {PROOF_SHA} bytes=126828" in a.log.read_text()
    r = Reader(k)
    assert (r.text(), r.u(), r.text(), r.u(), r.u()) == (
        "field-skip", 1, "boolean", 1, 2)
    assert (r.elt(), [r.u() for _ in range(r.u())]) == ((1, 0), [0, 0])
    assert (r.elt(), [r.u() for _ in range(r.u())]) == ((P-1, 0), [0])
    assert r.text() == "boolean"
    params = Reader(r.take(r.u()))
    assert (params.u(), params.u(), params.u()) == (8704, 8704, 1)
    for t in range(8704):
        assert (params.elt(), params.u(), params.u(), params.elt()) == (
            (0, 0), 1, t, (1, 0)), f"operand {t} differs from identity"
    assert params.pos == len(params.data), "surplus operand-map bytes"
    assert (r.u(), r.u()) == (4, 1), "skip width / word degree"
    assert r.text() == "selector-free/v1"
    assert r.pos == len(k), "surplus kernel bytes"
    assert len(w) == 8*8704
    assert all(int.from_bytes(w[8*t:8*t+8], "little") == 424+t
               for t in range(8704)), "nonconsecutive logical A word routing"
    print("signed A batch map: 8,704 identity columns, logical L424..9127")


if __name__ == "__main__":
    main()
