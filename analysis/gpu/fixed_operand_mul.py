#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""GF(2^256) products with one operand fixed, on the GPU.

A measurement for docs/gpu-prover.md, not part of the backend. A sumcheck
fold multiplies every element by the round's challenge r, and x -> r*x is
GF(2)-linear, so 32 byte-indexed tables of 256 entries (8 words each, built
on the host from r * x^i) turn a product into 32 lookups and XORs. Checks
the kernel against a bit-serial reference and prints its rate. Needs the mlx
and numpy packages (the venv of docs/gpu-prover.md).
"""
import time
import mlx.core as mx
import numpy as np

LOW = 0x425
MASK = (1 << 256) - 1
def gf_mul(a, b):
    r = 0
    for i in range(255, -1, -1):
        r <<= 1
        if r >> 256: r = (r & MASK) ^ LOW
        if (b >> i) & 1: r ^= a
    return r
def xtime(v):
    v <<= 1
    return (v & MASK) ^ LOW if v >> 256 else v

def tables(r):
    # T[p][v] = r * (v << 8p); built from r * x^i.
    powers = [r]
    for _ in range(255): powers.append(xtime(powers[-1]))
    T = np.zeros((32, 256, 8), dtype=np.uint32)
    for p in range(32):
        row = [0] * 256
        for v in range(1, 256):
            low = v & -v
            row[v] = row[v ^ low] ^ powers[8 * p + low.bit_length() - 1]
            T[p, v] = np.frombuffer(row[v].to_bytes(32, "little"), dtype=np.uint32)
    return T

src = """
  uint i = thread_position_in_grid.x;
  uint acc[8];
  for (int t = 0; t < 8; ++t) acc[t] = 0u;
  uint xr[8];
  for (int t = 0; t < 8; ++t) xr[t] = x[8u * i + t];
  for (uint rep = 0u; rep < REPS; ++rep) {
    for (int t = 0; t < 8; ++t) acc[t] = 0u;
    for (uint p = 0u; p < 32u; ++p) {
      uint v = (xr[p >> 2] >> (8u * (p & 3u))) & 0xffu;
      uint base = (p * 256u + v) * 8u;
      for (int t = 0; t < 8; ++t) acc[t] ^= tab[base + t];
    }
    for (int t = 0; t < 8; ++t) xr[t] = acc[t];
  }
  for (int t = 0; t < 8; ++t) out[8u * i + t] = xr[t];
"""
rng = np.random.default_rng(3)
r = int.from_bytes(rng.bytes(32), "little")
T = tables(r)
n = 1 << 20
x = rng.integers(0, 1 << 32, size=8 * n, dtype=np.uint32)
for reps in (1, 16):
    k = mx.fast.metal_kernel(name=f"fixedmul{reps}", input_names=["x", "tab"], output_names=["out"],
                             source=src.replace("REPS", f"{reps}u"))
    args = dict(inputs=[mx.array(x), mx.array(T.reshape(-1))], grid=(n, 1, 1), threadgroup=(256, 1, 1),
                output_shapes=[(8 * n,)], output_dtypes=[mx.uint32])
    o = k(**args); mx.eval(o)
    best = 1e9
    for _ in range(5):
        t0 = time.perf_counter(); o = k(**args); mx.eval(o); best = min(best, time.perf_counter() - t0)
    got = np.array(o[0])
    for i in (0, 1, 777, n - 1):
        want = int.from_bytes(x[8*i:8*i+8].tobytes(), "little")
        for _ in range(reps): want = gf_mul(want, r)
        assert int.from_bytes(got[8*i:8*i+8].tobytes(), "little") == want, i
    print(f"fixed-operand GF(2^256), {reps} products per element: {n*reps/best/1e6:.0f} M products/s ({best*1e3:.2f} ms)")
