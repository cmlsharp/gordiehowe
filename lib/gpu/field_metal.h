// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// Metal Shading Language source of the field kernels (gpu_backend_mlx.cc).
//
// Goldilocks, p = 2^64 - 2^32 + 1: an element is one canonical 64-bit
// residue, the memory of Fp64G::Elt (algebra/fp_goldilocks.h). A product is
// the exact 128-bit product of two residues from four 32 x 32 partial
// products, folded with 2^64 = 2^32 - 1 and 2^96 = -1 (mod p), then one
// conditional subtraction; sums and differences take one. Every kernel
// reads and writes canonical residues, so its output is the CPU's bytes.
//
// Binary fields: GF(2^128) = GF(2)[x]/(x^128 + x^7 + x^2 + x + 1) and
// GF(2^256) = GF(2)[x]/(x^256 + x^10 + x^5 + x^2 + 1), an element being its
// coefficients in little-endian 32-bit limbs, the memory of GF2_128::Elt and
// GF2_256::Elt. The device has no carry-less multiplier: a limb product is
// sixteen integer products of operands with three zero bits between their
// bits (so no carry crosses a gap), and a field product is the schoolbook
// product of limbs reduced by the low polynomial. The product kernels exist
// for the differential tests and the throughput record; on Apple silicon
// one CPU core's PMULL is as fast as the whole device (docs/gpu-prover.md),
// so no prover dispatches binary-field arithmetic to it.

#ifndef PRIVACY_PROOFS_ZK_LIB_GPU_FIELD_METAL_H_
#define PRIVACY_PROOFS_ZK_LIB_GPU_FIELD_METAL_H_

#include <string>

namespace proofs::gpu::metal {

inline std::string field_header() {
  return R"MSL(
// ---- Goldilocks ----
#define GL_P 0xffffffff00000001ul
#define GL_EPS 0xfffffffful

inline ulong gl_add(ulong a, ulong b) {
  ulong s = a + b;
  if (s < a || s >= GL_P) s -= GL_P;
  return s;
}
inline ulong gl_sub(ulong a, ulong b) {
  ulong d = a - b;
  if (a < b) d += GL_P;
  return d;
}
// lo + 2^64 hi mod p, canonical, for any 128-bit value.
inline ulong gl_reduce128(ulong lo, ulong hi) {
  ulong hh = hi >> 32, hl = hi & GL_EPS;
  ulong t0 = lo - hh;
  if (lo < hh) t0 -= GL_EPS;
  ulong t1 = hl * GL_EPS;
  ulong r = t0 + t1;
  if (r < t1) r += GL_EPS;
  if (r >= GL_P) r -= GL_P;
  return r;
}
inline ulong gl_mul(ulong a, ulong b) {
  ulong a0 = a & GL_EPS, a1 = a >> 32, b0 = b & GL_EPS, b1 = b >> 32;
  ulong p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
  ulong mid = p01 + p10;
  ulong midc = (mid < p01) ? (1ul << 32) : 0ul;
  ulong lo = p00 + (mid << 32);
  ulong c = (lo < p00) ? 1ul : 0ul;
  ulong hi = p11 + (mid >> 32) + midc + c;
  return gl_reduce128(lo, hi);
}

// ---- binary fields ----
// The carry-less product of two 32-bit polynomials.
inline ulong gh_clmul32(uint x, uint y) {
  uint x0 = x & 0x11111111u, x1 = x & 0x22222222u;
  uint x2 = x & 0x44444444u, x3 = x & 0x88888888u;
  uint y0 = y & 0x11111111u, y1 = y & 0x22222222u;
  uint y2 = y & 0x44444444u, y3 = y & 0x88888888u;
  ulong z0 = ((ulong)x0 * y0) ^ ((ulong)x1 * y3) ^ ((ulong)x2 * y2) ^ ((ulong)x3 * y1);
  ulong z1 = ((ulong)x0 * y1) ^ ((ulong)x1 * y0) ^ ((ulong)x2 * y3) ^ ((ulong)x3 * y2);
  ulong z2 = ((ulong)x0 * y2) ^ ((ulong)x1 * y1) ^ ((ulong)x2 * y0) ^ ((ulong)x3 * y3);
  ulong z3 = ((ulong)x0 * y3) ^ ((ulong)x1 * y2) ^ ((ulong)x2 * y1) ^ ((ulong)x3 * y0);
  return (z0 & 0x1111111111111111ul) | (z1 & 0x2222222222222222ul) |
         (z2 & 0x4444444444444444ul) | (z3 & 0x8888888888888888ul);
}
)MSL";
}

// Elementwise products, for the differential tests and the throughput
// record: out[i] = a[i] * b[i].
inline std::string goldilocks_mul_source() {
  return R"MSL(
  uint i = thread_position_in_grid.x;
  out[i] = gl_mul(a[i], b[i]);
)MSL";
}

// LIMBS is 4 (GF(2^128), low polynomial 0x87) or 8 (GF(2^256), 0x425).
inline std::string binary_mul_source(int limbs) {
  std::string s = R"MSL(
  uint i = thread_position_in_grid.x;
  uint x[LIMBS], y[LIMBS], p[2 * LIMBS];
  for (int t = 0; t < LIMBS; ++t) { x[t] = a[LIMBS * i + t]; y[t] = b[LIMBS * i + t]; }
  for (int t = 0; t < 2 * LIMBS; ++t) p[t] = 0u;
  for (int s = 0; s < LIMBS; ++s)
    for (int t = 0; t < LIMBS; ++t) {
      ulong z = gh_clmul32(x[s], y[t]);
      p[s + t] ^= (uint)z;
      p[s + t + 1] ^= (uint)(z >> 32);
    }
  // x^(32 LIMBS) = LOW(x): fold the high limbs down, highest first.
  for (int t = 2 * LIMBS - 1; t >= LIMBS; --t) {
    ulong z = gh_clmul32(p[t], LOWu);
    p[t - LIMBS] ^= (uint)z;
    p[t - LIMBS + 1] ^= (uint)(z >> 32);
  }
  for (int t = 0; t < LIMBS; ++t) out[LIMBS * i + t] = p[t];
)MSL";
  auto replace_all = [&](const std::string& from, const std::string& to) {
    for (size_t pos = 0; (pos = s.find(from, pos)) != std::string::npos;
         pos += to.size())
      s.replace(pos, from.size(), to);
  };
  replace_all("LIMBS", limbs == 4 ? "4" : "8");
  replace_all("LOW", limbs == 4 ? "0x87" : "0x425");
  return s;
}

// ---- the subgroup Reed-Solomon row extension ----
// (algebra/subgroup_reed_solomon.h; gpu_backend.h, extend_rows)
//
// A lane is one base-field coordinate of one row. The kernels pass arrays
// of lanes x N residues from stage to stage.

// Gathers the lanes from the row-major input: in[(r * n + t) * comps + c],
// r < rows, t < n, into out[(r * comps + c) * N + t]. With n = N - 1 the
// last residue of a lane is the one that makes the degree less than N - 1:
// y[N-1] = -(1 / x_{N-1}) sum_{t < N-1} y[t] x_t over the transform's points
// x_t (pts), computed by the lane's first thread group below (the fill
// kernel) and read here.
// prm = {n, N, comps, has_fill}.
inline std::string gather_source() {
  return R"MSL(
  uint id = thread_position_in_grid.x;
  uint n = prm[0], N = prm[1], comps = prm[2];
  uint lane = id / N, t = id - lane * N;
  uint r = lane / comps, c = lane - r * comps;
  ulong v;
  if (t < n) v = a[(r * n + t) * comps + c];
  else v = fill[lane];
  out[id] = v;
)MSL";
}

// One thread per lane: fill[lane] = -(sum_{t < n} y[t] pts[t]) * last_inv.
// prm = {n, comps}; lastinv = {1 / x_{N-1}}.
inline std::string fill_source() {
  return R"MSL(
  uint lane = thread_position_in_grid.x;
  uint n = prm[0], comps = prm[1];
  uint r = lane / comps, c = lane - r * comps;
  ulong s = 0ul;
  for (uint t = 0u; t < n; ++t)
    s = gl_add(s, gl_mul(a[(r * n + t) * comps + c], pts[t]));
  out[lane] = gl_mul(gl_sub(0ul, s), lastinv[0]);
)MSL";
}

// One radix-2 stage over every lane: butterfly b of a lane pairs positions
// i0 = block * 2 half + j and i0 + half, with the twiddle w[j * tstep].
// mode 0 (bit-reversed input to natural output): v' = v w; (u + v', u - v').
// mode 1 (natural input to bit-reversed output): (u + v, (u - v) w).
// prm = {log2 N, log2 half, tstep, mode}.
inline std::string stage_source() {
  return R"MSL(
  uint id = thread_position_in_grid.x;
  uint logn = prm[0], logh = prm[1], tstep = prm[2], mode = prm[3];
  uint hn = 1u << (logn - 1u);
  uint lane = id >> (logn - 1u), b = id & (hn - 1u);
  uint hsz = 1u << logh;
  uint block = b >> logh, j = b & (hsz - 1u);
  uint i0 = (lane << logn) + (block << (logh + 1u)) + j, i1 = i0 + hsz;
  ulong u = a[i0], v = a[i1], tw = w[j * tstep];
  if (mode == 0u) {
    v = gl_mul(v, tw);
    out[i0] = gl_add(u, v);
    out[i1] = gl_sub(u, v);
  } else {
    out[i0] = gl_add(u, v);
    out[i1] = gl_mul(gl_sub(u, v), tw);
  }
)MSL";
}

// Two radix-2 stages in one pass, on groups of four positions
// i0 + {0, q, 2q, 3q}: the stages of half-sizes q then 2q in mode 0, and
// 2q then q in mode 1, with the same results as two stage kernels.
// prm = {log2 N, log2 q, tstep of the half-size-q stage, mode}.
inline std::string stage4_source() {
  return R"MSL(
  uint id = thread_position_in_grid.x;
  uint logn = prm[0], logq = prm[1], tq = prm[2], mode = prm[3];
  uint qn = 1u << (logn - 2u);
  uint lane = id >> (logn - 2u), b = id & (qn - 1u);
  uint q = 1u << logq;
  uint block = b >> logq, j = b & (q - 1u);
  uint i0 = (lane << logn) + (block << (logq + 2u)) + j;
  ulong x0 = a[i0], x1 = a[i0 + q], x2 = a[i0 + 2u * q], x3 = a[i0 + 3u * q];
  // The stage of half-size 2q has twiddle step tq / 2: positions j and j + q.
  uint t2 = tq >> 1;
  ulong wq = w[j * tq], w2a = w[j * t2], w2b = w[(j + q) * t2];
  if (mode == 0u) {
    ulong v1 = gl_mul(x1, wq), v3 = gl_mul(x3, wq);
    ulong y0 = gl_add(x0, v1), y1 = gl_sub(x0, v1);
    ulong y2 = gl_add(x2, v3), y3 = gl_sub(x2, v3);
    ulong z2 = gl_mul(y2, w2a), z3 = gl_mul(y3, w2b);
    out[i0] = gl_add(y0, z2);
    out[i0 + 2u * q] = gl_sub(y0, z2);
    out[i0 + q] = gl_add(y1, z3);
    out[i0 + 3u * q] = gl_sub(y1, z3);
  } else {
    ulong y0 = gl_add(x0, x2), y2 = gl_mul(gl_sub(x0, x2), w2a);
    ulong y1 = gl_add(x1, x3), y3 = gl_mul(gl_sub(x1, x3), w2b);
    out[i0] = gl_add(y0, y1);
    out[i0 + q] = gl_mul(gl_sub(y0, y1), wq);
    out[i0 + 2u * q] = gl_add(y2, y3);
    out[i0 + 3u * q] = gl_mul(gl_sub(y2, y3), wq);
  }
)MSL";
}

// The coefficients of every lane times each coset's twist (which carries
// the 1 / N of the inverse transform): out[(lane * nk + k) * N + i] =
// a[lane * N + i] * twist[k * N + i], k < nk.
// prm = {log2 N, nk}.
inline std::string twist_source() {
  return R"MSL(
  uint id = thread_position_in_grid.x;
  uint logn = prm[0], nk = prm[1];
  uint i = id & ((1u << logn) - 1u);
  uint lk = id >> logn;
  uint lane = lk / nk, k = lk - lane * nk;
  out[id] = gl_mul(a[(lane << logn) + i], twist[(k << logn) + i]);
)MSL";
}

// The extension in the caller's layout: element e of row r's extension,
// e < ext (the positions [N, N + ext) of the codeword), coordinate c, at
// out[(r * ext + e) * comps + c], from the transformed cosets
// a[((r * comps + c) * nk + k) * N + t] with e = k * N + t.
// prm = {log2 N, nk, comps, ext}.
inline std::string scatter_source() {
  return R"MSL(
  uint id = thread_position_in_grid.x;
  uint logn = prm[0], nk = prm[1], comps = prm[2], ext = prm[3];
  uint c = id % comps;
  uint re = id / comps;
  uint r = re / ext, e = re - r * ext;
  uint k = e >> logn, t = e & ((1u << logn) - 1u);
  out[id] = a[((((r * comps + c) * nk) + k) << logn) + t];
)MSL";
}

}  // namespace proofs::gpu::metal

#endif  // PRIVACY_PROOFS_ZK_LIB_GPU_FIELD_METAL_H_
