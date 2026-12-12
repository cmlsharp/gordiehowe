// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// Source of the device kernels (gpu_backend.h), written once in a small
// C dialect that three compilers accept:
//
//   Metal   the Metal Shading Language, through MLX's metal_kernel
//           (gpu_backend_mlx.cc on Apple silicon);
//   CUDA    CUDA C++, through MLX's cuda_kernel (the same file built
//           against a CUDA build of MLX);
//   Host    C++ on the CPU, one call per device thread (kernel_emit.cc
//           writes it, kernel_host_test.cc runs the backend's pipelines
//           over it): the kernels' logic is tested on any host, with the
//           CUDA dialect's spelling.
//
// A kernel is the body of a function whose arguments are its input arrays
// (read-only) and its one output array, named as in its KernelSpec. The
// dialect: u32 and u64 for the 32- and 64-bit unsigned types, GH_U64(c) for
// a 64-bit literal, GH_FN before a helper function, GH_REF(T) for a
// reference parameter to a thread-local T, GH_TID for the calling thread's
// index in the flat grid, and GH_ENTER as a body's first statement (it
// returns at once on a thread past the grid, which a CUDA launch rounds up
// to whole blocks; such a body has a last input lim = {grid size}).
// Everything else is the common subset of C++ and the Metal Shading
// Language: integer arithmetic, shifts, fixed-size local arrays and loops.
//
// The kernels use integers only, so each one's output is exact and is the
// same bytes under every compiler.

#ifndef PRIVACY_PROOFS_ZK_LIB_GPU_KERNEL_SOURCE_H_
#define PRIVACY_PROOFS_ZK_LIB_GPU_KERNEL_SOURCE_H_

#include <cstdint>
#include <cstdio>
#include <string>
#include <vector>

namespace proofs::gpu::kernels {

enum class Dialect { kMetal, kCuda, kHost };
enum class Ty { kU32, kU64 };

inline void replace_all(std::string& s, const std::string& from,
                        const std::string& to) {
  for (size_t pos = 0; (pos = s.find(from, pos)) != std::string::npos;
       pos += to.size())
    s.replace(pos, from.size(), to);
}

// The definitions that open every kernel's header.
inline std::string prelude(Dialect d) {
  switch (d) {
    case Dialect::kMetal:
      return "typedef uint u32;\ntypedef ulong u64;\n"
             "#define GH_U64(c) c##ul\n#define GH_FN inline\n"
             "#define GH_REF(T) thread T&\n";
    case Dialect::kCuda:
      return "typedef unsigned int u32;\ntypedef unsigned long long u64;\n"
             "#define GH_U64(c) c##ull\n#define GH_FN __device__ inline\n"
             "#define GH_REF(T) T&\n";
    case Dialect::kHost:
      return "typedef unsigned int u32;\ntypedef unsigned long long u64;\n"
             "#define GH_U64(c) c##ull\n#define GH_FN static inline\n"
             "#define GH_REF(T) T&\n";
  }
  return "";
}

// A body with the dialect's thread index and entry guard written in. (MLX
// declares Metal's thread_position_in_grid only when the body names it, so
// these two are substituted in the text and are not macros.)
inline std::string body_for(Dialect d, std::string body) {
  switch (d) {
    case Dialect::kMetal:
      replace_all(body, "GH_ENTER", "");
      replace_all(body, "GH_TID", "thread_position_in_grid.x");
      break;
    case Dialect::kCuda:
      replace_all(body, "GH_ENTER",
                  "if (GH_TID >= lim[0]) return;");
      replace_all(body, "GH_TID",
                  "((u32)cooperative_groups::this_grid().thread_rank())");
      break;
    case Dialect::kHost:
      replace_all(body, "GH_ENTER", "if (GH_TID >= lim[0]) return;");
      replace_all(body, "GH_TID", "gh_thread_rank");
      break;
  }
  return body;
}
// Whether a kernel of this dialect takes the trailing lim input.
inline bool has_limit(Dialect d) { return d != Dialect::kMetal; }

inline constexpr uint32_t kSha256K[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1,
    0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
    0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147,
    0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
    0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
    0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2};

inline constexpr uint64_t kSha512K[80] = {
    0x428a2f98d728ae22ull, 0x7137449123ef65cdull, 0xb5c0fbcfec4d3b2full,
    0xe9b5dba58189dbbcull, 0x3956c25bf348b538ull, 0x59f111f1b605d019ull,
    0x923f82a4af194f9bull, 0xab1c5ed5da6d8118ull, 0xd807aa98a3030242ull,
    0x12835b0145706fbeull, 0x243185be4ee4b28cull, 0x550c7dc3d5ffb4e2ull,
    0x72be5d74f27b896full, 0x80deb1fe3b1696b1ull, 0x9bdc06a725c71235ull,
    0xc19bf174cf692694ull, 0xe49b69c19ef14ad2ull, 0xefbe4786384f25e3ull,
    0x0fc19dc68b8cd5b5ull, 0x240ca1cc77ac9c65ull, 0x2de92c6f592b0275ull,
    0x4a7484aa6ea6e483ull, 0x5cb0a9dcbd41fbd4ull, 0x76f988da831153b5ull,
    0x983e5152ee66dfabull, 0xa831c66d2db43210ull, 0xb00327c898fb213full,
    0xbf597fc7beef0ee4ull, 0xc6e00bf33da88fc2ull, 0xd5a79147930aa725ull,
    0x06ca6351e003826full, 0x142929670a0e6e70ull, 0x27b70a8546d22ffcull,
    0x2e1b21385c26c926ull, 0x4d2c6dfc5ac42aedull, 0x53380d139d95b3dfull,
    0x650a73548baf63deull, 0x766a0abb3c77b2a8ull, 0x81c2c92e47edaee6ull,
    0x92722c851482353bull, 0xa2bfe8a14cf10364ull, 0xa81a664bbc423001ull,
    0xc24b8b70d0f89791ull, 0xc76c51a30654be30ull, 0xd192e819d6ef5218ull,
    0xd69906245565a910ull, 0xf40e35855771202aull, 0x106aa07032bbd1b8ull,
    0x19a4c116b8d2d0c8ull, 0x1e376c085141ab53ull, 0x2748774cdf8eeb99ull,
    0x34b0bcb5e19b48a8ull, 0x391c0cb3c5c95a63ull, 0x4ed8aa4ae3418acbull,
    0x5b9cca4f7763e373ull, 0x682e6ff3d6b2b8a3ull, 0x748f82ee5defb2fcull,
    0x78a5636f43172f60ull, 0x84c87814a1f0ab72ull, 0x8cc702081a6439ecull,
    0x90befffa23631e28ull, 0xa4506cebde82bde9ull, 0xbef9a3f7b2c67915ull,
    0xc67178f2e372532bull, 0xca273eceea26619cull, 0xd186b8c721c0c207ull,
    0xeada7dd6cde0eb1eull, 0xf57d4f7fee6ed178ull, 0x06f067aa72176fbaull,
    0x0a637dc5a2c898a6ull, 0x113f9804bef90daeull, 0x1b710b35131c471bull,
    0x28db77f523047d84ull, 0x32caab7b40c72493ull, 0x3c9ebe0a15c9bebcull,
    0x431d67c49c100d4cull, 0x4cc5d4becb3e42b6ull, 0x597f299cfc657e2aull,
    0x5fcb6fab3ad6faecull, 0x6c44198c4a475817ull};

// ---- SHA-2 ----
//
// Digests travel between kernels as the hash's state words (SHA-256: eight
// 32-bit words; SHA-384: six 64-bit words, each as its high then its low
// 32-bit half), whose big-endian bytes are the digest. The host swaps bytes
// at the boundary. One hash context per device thread, a byte-stream writer
// that accepts big-endian words with 1 to 4 leading valid bytes, and the
// padding; the rounds are unrolled and index the schedule with constants.
inline std::string sha2_header() {
  std::string s = R"SRC(
GH_FN u32 gh_bswap32(u32 x) {
  return (x << 24) | ((x & 0xff00u) << 8) | ((x >> 8) & 0xff00u) | (x >> 24);
}
GH_FN u32 gh_rotr32(u32 x, u32 n) { return (x >> n) | (x << (32u - n)); }
GH_FN u64 gh_rotr64(u64 x, u32 n) { return (x >> n) | (x << (64u - n)); }

struct GhSha256 {
  u32 s[8];
  u32 w[16];
  u32 wi;     // words of the open block
  u64 acc;    // pending bytes, from bit 63 down
  u32 nbits;  // their count in bits: 0, 8, 16 or 24
};
#define GH_S0(x) (gh_rotr32(x, 2u) ^ gh_rotr32(x, 13u) ^ gh_rotr32(x, 22u))
#define GH_S1(x) (gh_rotr32(x, 6u) ^ gh_rotr32(x, 11u) ^ gh_rotr32(x, 25u))
#define GH_s0(x) (gh_rotr32(x, 7u) ^ gh_rotr32(x, 18u) ^ ((x) >> 3))
#define GH_s1(x) (gh_rotr32(x, 17u) ^ gh_rotr32(x, 19u) ^ ((x) >> 10))
#define GH_CH(e, f, g) (((e) & (f)) ^ (~(e) & (g)))
#define GH_MAJ(a, b, c) (((a) & (b)) ^ ((a) & (c)) ^ ((b) & (c)))
#define GH_RND(a, b, c, d, e, f, g, h, k, x) { \
  u32 t1 = h + GH_S1(e) + GH_CH(e, f, g) + k + (x); \
  u32 t2 = GH_S0(a) + GH_MAJ(a, b, c); \
  d += t1; h = t1 + t2; }
#define GH_EXP(i, i1, i9, i14) \
  (w##i += GH_s1(w##i14) + w##i9 + GH_s0(w##i1))

GH_FN void gh_sha256_init(GH_REF(GhSha256) c) {
  c.s[0] = 0x6a09e667u; c.s[1] = 0xbb67ae85u; c.s[2] = 0x3c6ef372u;
  c.s[3] = 0xa54ff53au; c.s[4] = 0x510e527fu; c.s[5] = 0x9b05688cu;
  c.s[6] = 0x1f83d9abu; c.s[7] = 0x5be0cd19u;
  c.wi = 0u; c.acc = 0; c.nbits = 0u;
}

GH_FN void gh_sha256_compress(GH_REF(GhSha256) c) {
  u32 a = c.s[0], b = c.s[1], cc = c.s[2], d = c.s[3];
  u32 e = c.s[4], f = c.s[5], g = c.s[6], h = c.s[7];
)SRC";
  char buf[200];
  for (int i = 0; i < 16; ++i) {
    std::snprintf(buf, sizeof(buf), "  u32 w%d = c.w[%d];\n", i, i);
    s += buf;
  }
  static const char* const v[8] = {"a", "b", "cc", "d", "e", "f", "g", "h"};
  for (int t = 0; t < 64; ++t) {
    const int i = t & 15;
    char x[64];
    if (t < 16) {
      std::snprintf(x, sizeof(x), "w%d", i);
    } else {
      std::snprintf(x, sizeof(x), "GH_EXP(%d, %d, %d, %d)", i, (i + 1) & 15,
                    (i + 9) & 15, (i + 14) & 15);
    }
    const int r = (64 - t) & 7;  // rotation of the working variables
    std::snprintf(buf, sizeof(buf),
                  "  GH_RND(%s, %s, %s, %s, %s, %s, %s, %s, 0x%08xu, %s)\n",
                  v[r & 7], v[(r + 1) & 7], v[(r + 2) & 7], v[(r + 3) & 7],
                  v[(r + 4) & 7], v[(r + 5) & 7], v[(r + 6) & 7],
                  v[(r + 7) & 7], kSha256K[t], x);
    s += buf;
  }
  s += R"SRC(
  c.s[0] += a; c.s[1] += b; c.s[2] += cc; c.s[3] += d;
  c.s[4] += e; c.s[5] += f; c.s[6] += g; c.s[7] += h;
}

GH_FN void gh_sha256_word(GH_REF(GhSha256) c, u32 x) {
  c.w[c.wi] = x;
  c.wi += 1u;
  if (c.wi == 16u) { gh_sha256_compress(c); c.wi = 0u; }
}
// Appends the NBYTES leading bytes of the big-endian word X, whose other
// bytes are zero.
GH_FN void gh_sha256_push(GH_REF(GhSha256) c, u32 x, u32 nbytes) {
  c.acc |= ((u64)x) << (32u - c.nbits);
  c.nbits += 8u * nbytes;
  if (c.nbits >= 32u) {
    gh_sha256_word(c, (u32)(c.acc >> 32));
    c.acc <<= 32;
    c.nbits -= 32u;
  }
}
GH_FN void gh_sha256_finish(GH_REF(GhSha256) c, u64 total_bytes) {
  gh_sha256_push(c, 0x80000000u, 1u);
  if (c.nbits != 0u) gh_sha256_push(c, 0u, (32u - c.nbits) >> 3);
  while (c.wi != 14u) gh_sha256_word(c, 0u);
  u64 bits = total_bytes * 8;
  gh_sha256_word(c, (u32)(bits >> 32));
  gh_sha256_word(c, (u32)bits);
}

// SHA-384: the SHA-512 compression on 64-bit words.
struct GhSha384 {
  u64 s[8];
  u64 w[16];
  u32 wi;     // 64-bit words of the open block
  u32 odd;    // whether hi holds the open word's first 32 bits
  u32 hi;
  u64 acc;
  u32 nbits;
};
#define GH_L0(x) (gh_rotr64(x, 28u) ^ gh_rotr64(x, 34u) ^ gh_rotr64(x, 39u))
#define GH_L1(x) (gh_rotr64(x, 14u) ^ gh_rotr64(x, 18u) ^ gh_rotr64(x, 41u))
#define GH_l0(x) (gh_rotr64(x, 1u) ^ gh_rotr64(x, 8u) ^ ((x) >> 7))
#define GH_l1(x) (gh_rotr64(x, 19u) ^ gh_rotr64(x, 61u) ^ ((x) >> 6))
#define GH_RNDL(a, b, c, d, e, f, g, h, k, x) { \
  u64 t1 = h + GH_L1(e) + GH_CH(e, f, g) + k + (x); \
  u64 t2 = GH_L0(a) + GH_MAJ(a, b, c); \
  d += t1; h = t1 + t2; }
#define GH_EXPL(i, i1, i9, i14) \
  (w##i += GH_l1(w##i14) + w##i9 + GH_l0(w##i1))

GH_FN void gh_sha384_init(GH_REF(GhSha384) c) {
  c.s[0] = GH_U64(0xcbbb9d5dc1059ed8); c.s[1] = GH_U64(0x629a292a367cd507);
  c.s[2] = GH_U64(0x9159015a3070dd17); c.s[3] = GH_U64(0x152fecd8f70e5939);
  c.s[4] = GH_U64(0x67332667ffc00b31); c.s[5] = GH_U64(0x8eb44a8768581511);
  c.s[6] = GH_U64(0xdb0c2e0d64f98fa7); c.s[7] = GH_U64(0x47b5481dbefa4fa4);
  c.wi = 0u; c.odd = 0u; c.hi = 0u; c.acc = 0; c.nbits = 0u;
}

GH_FN void gh_sha384_compress(GH_REF(GhSha384) c) {
  u64 a = c.s[0], b = c.s[1], cc = c.s[2], d = c.s[3];
  u64 e = c.s[4], f = c.s[5], g = c.s[6], h = c.s[7];
)SRC";
  for (int i = 0; i < 16; ++i) {
    std::snprintf(buf, sizeof(buf), "  u64 w%d = c.w[%d];\n", i, i);
    s += buf;
  }
  for (int t = 0; t < 80; ++t) {
    const int i = t & 15;
    char x[64];
    if (t < 16) {
      std::snprintf(x, sizeof(x), "w%d", i);
    } else {
      std::snprintf(x, sizeof(x), "GH_EXPL(%d, %d, %d, %d)", i, (i + 1) & 15,
                    (i + 9) & 15, (i + 14) & 15);
    }
    const int r = (80 - t) & 7;
    std::snprintf(
        buf, sizeof(buf),
        "  GH_RNDL(%s, %s, %s, %s, %s, %s, %s, %s, GH_U64(0x%016llx), %s)\n",
        v[r & 7], v[(r + 1) & 7], v[(r + 2) & 7], v[(r + 3) & 7],
        v[(r + 4) & 7], v[(r + 5) & 7], v[(r + 6) & 7], v[(r + 7) & 7],
        static_cast<unsigned long long>(kSha512K[t]), x);
    s += buf;
  }
  s += R"SRC(
  c.s[0] += a; c.s[1] += b; c.s[2] += cc; c.s[3] += d;
  c.s[4] += e; c.s[5] += f; c.s[6] += g; c.s[7] += h;
}

// Appends one big-endian 32-bit word of the stream.
GH_FN void gh_sha384_word(GH_REF(GhSha384) c, u32 x) {
  if (c.odd == 0u) { c.hi = x; c.odd = 1u; return; }
  c.w[c.wi] = (((u64)c.hi) << 32) | (u64)x;
  c.odd = 0u;
  c.wi += 1u;
  if (c.wi == 16u) { gh_sha384_compress(c); c.wi = 0u; }
}
GH_FN void gh_sha384_push(GH_REF(GhSha384) c, u32 x, u32 nbytes) {
  c.acc |= ((u64)x) << (32u - c.nbits);
  c.nbits += 8u * nbytes;
  if (c.nbits >= 32u) {
    gh_sha384_word(c, (u32)(c.acc >> 32));
    c.acc <<= 32;
    c.nbits -= 32u;
  }
}
GH_FN void gh_sha384_finish(GH_REF(GhSha384) c, u64 total_bytes) {
  gh_sha384_push(c, 0x80000000u, 1u);
  if (c.nbits != 0u) gh_sha384_push(c, 0u, (32u - c.nbits) >> 3);
  // The 128-bit length occupies the block's last two words; its high word
  // is zero for any message the device can hold.
  while (!(c.wi == 14u && c.odd == 0u)) gh_sha384_word(c, 0u);
  u64 bits = total_bytes * 8;
  gh_sha384_word(c, 0u);
  gh_sha384_word(c, 0u);
  gh_sha384_word(c, (u32)(bits >> 32));
  gh_sha384_word(c, (u32)bits);
}
)SRC";
  return s;
}

// The leaf kernel. Inputs: tab, the table's words; pre, each leaf's prefix
// as PW big-endian stream words (zero-padded); prm = {nrow, elt_words,
// row_stride, col_stride, prefix_len, PW, data_bytes}. Leaf j hashes its
// prefix's prefix_len bytes, then the first data_bytes bytes of column j's
// words in row order (nrow * elt_words * 4 for a whole column; fewer when
// the last word is partial, the message path).
inline std::string leaf_body(bool sha384) {
  std::string s = R"SRC(
  GH_ENTER
  u32 j = GH_TID;
  u32 nrow = prm[0], L = prm[1], rs = prm[2], cs = prm[3];
  u32 plen = prm[4], pw = prm[5], dbytes = prm[6];
  CTX c;
  FN_init(c);
  u32 full = plen >> 2, rem = plen & 3u;
  for (u32 t = 0u; t < full; ++t) FN_push(c, pre[j * pw + t], 4u);
  if (rem != 0u) FN_push(c, pre[j * pw + full], rem);
  u32 left = dbytes;
  u32 base0 = j * cs;
  for (u32 i = 0u; i < nrow; ++i) {
    u32 base = i * rs + base0;
    for (u32 l = 0u; l < L; ++l) {
      if (left >= 4u) {
        FN_push(c, gh_bswap32(tab[base + l]), 4u);
        left -= 4u;
      } else if (left != 0u) {
        FN_push(c, gh_bswap32(tab[base + l]) & (0xffffffffu << (32u - 8u * left)), left);
        left = 0u;
      }
    }
  }
  FN_finish(c, (u64)plen + (u64)dbytes);
)SRC";
  s += sha384 ? R"SRC(
  for (u32 t = 0u; t < 6u; ++t) {
    out[12u * j + 2u * t] = (u32)(c.s[t] >> 32);
    out[12u * j + 2u * t + 1u] = (u32)c.s[t];
  }
)SRC"
              : "  for (u32 t = 0u; t < 8u; ++t) out[8u * j + t] = c.s[t];\n";
  replace_all(s, "FN", sha384 ? "gh_sha384" : "gh_sha256");
  replace_all(s, "CTX", sha384 ? "GhSha384" : "GhSha256");
  return s;
}

// The inner-node kernel: parent i hashes 0x02 || child 2i || child 2i+1 of
// the level below. Inputs a and b hold digests as state words; prm =
// {a_off, split, b_off}: child c is a[a_off + c] when c < split and
// b[b_off + c - split] otherwise, so that the level whose children straddle
// the previous level's output and the leaves needs no concatenation.
inline std::string node_body(bool sha384) {
  if (!sha384) {
    return R"SRC(
  GH_ENTER
  u32 i = GH_TID;
  u32 a_off = prm[0], split = prm[1], b_off = prm[2];
  u32 ch[16];
  for (u32 side = 0u; side < 2u; ++side) {
    u32 cidx = 2u * i + side;
    if (cidx < split) {
      u32 p = 8u * (a_off + cidx);
      for (u32 t = 0u; t < 8u; ++t) ch[8u * side + t] = a[p + t];
    } else {
      u32 p = 8u * (b_off + cidx - split);
      for (u32 t = 0u; t < 8u; ++t) ch[8u * side + t] = b[p + t];
    }
  }
  GhSha256 c;
  gh_sha256_init(c);
  // 65 bytes: the tag, then 64 digest bytes shifted by one.
  gh_sha256_word(c, 0x02000000u | (ch[0] >> 8));
  for (u32 t = 1u; t < 16u; ++t)
    gh_sha256_word(c, (ch[t - 1u] << 24) | (ch[t] >> 8));
  gh_sha256_word(c, (ch[15] << 24) | 0x00800000u);
  for (u32 t = 1u; t < 15u; ++t) gh_sha256_word(c, 0u);
  gh_sha256_word(c, 520u);
  for (u32 t = 0u; t < 8u; ++t) out[8u * i + t] = c.s[t];
)SRC";
  }
  return R"SRC(
  GH_ENTER
  u32 i = GH_TID;
  u32 a_off = prm[0], split = prm[1], b_off = prm[2];
  u32 ch[24];
  for (u32 side = 0u; side < 2u; ++side) {
    u32 cidx = 2u * i + side;
    if (cidx < split) {
      u32 p = 12u * (a_off + cidx);
      for (u32 t = 0u; t < 12u; ++t) ch[12u * side + t] = a[p + t];
    } else {
      u32 p = 12u * (b_off + cidx - split);
      for (u32 t = 0u; t < 12u; ++t) ch[12u * side + t] = b[p + t];
    }
  }
  GhSha384 c;
  gh_sha384_init(c);
  // 97 bytes in one block: the tag, 96 digest bytes, 0x80, the length.
  gh_sha384_word(c, 0x02000000u | (ch[0] >> 8));
  for (u32 t = 1u; t < 24u; ++t)
    gh_sha384_word(c, (ch[t - 1u] << 24) | (ch[t] >> 8));
  gh_sha384_word(c, (ch[23] << 24) | 0x00800000u);
  for (u32 t = 25u; t < 31u; ++t) gh_sha384_word(c, 0u);
  gh_sha384_word(c, 776u);
  for (u32 t = 0u; t < 6u; ++t) {
    out[12u * i + 2u * t] = (u32)(c.s[t] >> 32);
    out[12u * i + 2u * t + 1u] = (u32)c.s[t];
  }
)SRC";
}

// ---- fields ----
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
// GF2_256::Elt. Neither Metal nor CUDA has a carry-less multiplier: a limb
// product is sixteen integer products of operands with three zero bits
// between their bits (no carry crosses a gap), and a field product is the
// schoolbook product of limbs reduced by the low polynomial.
inline std::string field_header() {
  return R"SRC(
#define GL_P GH_U64(0xffffffff00000001)
#define GL_EPS GH_U64(0xffffffff)

GH_FN u64 gl_add(u64 a, u64 b) {
  u64 s = a + b;
  if (s < a || s >= GL_P) s -= GL_P;
  return s;
}
GH_FN u64 gl_sub(u64 a, u64 b) {
  u64 d = a - b;
  if (a < b) d += GL_P;
  return d;
}
// lo + 2^64 hi mod p, canonical, for any 128-bit value.
GH_FN u64 gl_reduce128(u64 lo, u64 hi) {
  u64 hh = hi >> 32, hl = hi & GL_EPS;
  u64 t0 = lo - hh;
  if (lo < hh) t0 -= GL_EPS;
  u64 t1 = hl * GL_EPS;
  u64 r = t0 + t1;
  if (r < t1) r += GL_EPS;
  if (r >= GL_P) r -= GL_P;
  return r;
}
GH_FN u64 gl_mul(u64 a, u64 b) {
  u64 a0 = a & GL_EPS, a1 = a >> 32, b0 = b & GL_EPS, b1 = b >> 32;
  u64 p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
  u64 mid = p01 + p10;
  u64 midc = (mid < p01) ? (GH_U64(1) << 32) : 0;
  u64 lo = p00 + (mid << 32);
  u64 c = (lo < p00) ? 1 : 0;
  u64 hi = p11 + (mid >> 32) + midc + c;
  return gl_reduce128(lo, hi);
}

// The carry-less product of two 32-bit polynomials.
GH_FN u64 gh_clmul32(u32 x, u32 y) {
  u32 x0 = x & 0x11111111u, x1 = x & 0x22222222u;
  u32 x2 = x & 0x44444444u, x3 = x & 0x88888888u;
  u32 y0 = y & 0x11111111u, y1 = y & 0x22222222u;
  u32 y2 = y & 0x44444444u, y3 = y & 0x88888888u;
  u64 z0 = ((u64)x0 * y0) ^ ((u64)x1 * y3) ^ ((u64)x2 * y2) ^ ((u64)x3 * y1);
  u64 z1 = ((u64)x0 * y1) ^ ((u64)x1 * y0) ^ ((u64)x2 * y3) ^ ((u64)x3 * y2);
  u64 z2 = ((u64)x0 * y2) ^ ((u64)x1 * y1) ^ ((u64)x2 * y0) ^ ((u64)x3 * y3);
  u64 z3 = ((u64)x0 * y3) ^ ((u64)x1 * y2) ^ ((u64)x2 * y1) ^ ((u64)x3 * y0);
  return (z0 & GH_U64(0x1111111111111111)) | (z1 & GH_U64(0x2222222222222222)) |
         (z2 & GH_U64(0x4444444444444444)) | (z3 & GH_U64(0x8888888888888888));
}

// F_{p^2} = F_p[x] / (x^2 - 7), an element (re, im) as in Fp64G2.
struct Gl2 { u64 re; u64 im; };
GH_FN Gl2 gl2_add(Gl2 a, Gl2 b) {
  Gl2 r; r.re = gl_add(a.re, b.re); r.im = gl_add(a.im, b.im); return r;
}
GH_FN Gl2 gl2_sub(Gl2 a, Gl2 b) {
  Gl2 r; r.re = gl_sub(a.re, b.re); r.im = gl_sub(a.im, b.im); return r;
}
GH_FN Gl2 gl2_mul(Gl2 a, Gl2 b) {
  Gl2 r;
  r.re = gl_add(gl_mul(a.re, b.re), gl_mul(7, gl_mul(a.im, b.im)));
  r.im = gl_add(gl_mul(a.re, b.im), gl_mul(a.im, b.re));
  return r;
}

// Binary-field elements of 4 or 8 limbs in one type; a GF(2^128) element
// leaves the upper limbs unused.
struct GhBin { u32 v[8]; };
// x * y in GF(2^(32 limbs)), low the field's low polynomial.
GH_FN GhBin gh_bin_mul(GhBin x, GhBin y, u32 limbs, u32 low) {
  u32 p[16];
  for (u32 t = 0u; t < 2u * limbs; ++t) p[t] = 0u;
  for (u32 s = 0u; s < limbs; ++s)
    for (u32 t = 0u; t < limbs; ++t) {
      u64 z = gh_clmul32(x.v[s], y.v[t]);
      p[s + t] ^= (u32)z;
      p[s + t + 1u] ^= (u32)(z >> 32);
    }
  // x^(32 limbs) = low(x): fold the high limbs down, highest first.
  for (u32 t = 2u * limbs - 1u; t >= limbs; --t) {
    u64 z = gh_clmul32(p[t], low);
    p[t - limbs] ^= (u32)z;
    p[t - limbs + 1u] ^= (u32)(z >> 32);
  }
  GhBin r;
  for (u32 t = 0u; t < limbs; ++t) r.v[t] = p[t];
  return r;
}
)SRC";
}

// Elementwise products, for the differential tests and the throughput
// record: out[i] = a[i] * b[i]^reps (reps products in the kernel, so that a
// throughput measurement is not one of memory traffic). prm = {reps}.
inline std::string goldilocks_mul_body() {
  return R"SRC(
  GH_ENTER
  u32 i = GH_TID;
  u64 x = a[i], y = b[i];
  for (u32 r = 0u; r < prm[0]; ++r) x = gl_mul(x, y);
  out[i] = x;
)SRC";
}
// prm = {limbs, low polynomial, reps}.
inline std::string binary_mul_body() {
  return R"SRC(
  GH_ENTER
  u32 i = GH_TID;
  u32 limbs = prm[0];
  GhBin x, y;
  for (u32 t = 0u; t < limbs; ++t) { x.v[t] = a[limbs * i + t]; y.v[t] = b[limbs * i + t]; }
  for (u32 r = 0u; r < prm[2]; ++r) x = gh_bin_mul(x, y, limbs, prm[1]);
  for (u32 t = 0u; t < limbs; ++t) out[limbs * i + t] = x.v[t];
)SRC";
}

// ---- the Goldilocks subgroup Reed-Solomon row extension ----
// (algebra/subgroup_reed_solomon.h; gpu_backend.h, extend_rows)
//
// A lane is one base-field coordinate of one row. The kernels pass arrays
// of lanes x N residues from stage to stage.

// One thread per lane: with n = N - 1 values, the residue at position
// N - 1 that makes the degree less than N - 1,
// fill[lane] = -(sum_{t < n} y[t] pts[t]) / x_{N-1}, over the transform's
// points x_t. Input a is row-major: a[(r * n + t) * comps + c].
// prm = {n, comps}; lastinv = {1 / x_{N-1}}.
inline std::string fill_body() {
  return R"SRC(
  GH_ENTER
  u32 lane = GH_TID;
  u32 n = prm[0], comps = prm[1];
  u32 r = lane / comps, c = lane - r * comps;
  u64 s = 0;
  for (u32 t = 0u; t < n; ++t)
    s = gl_add(s, gl_mul(a[(r * n + t) * comps + c], pts[t]));
  out[lane] = gl_mul(gl_sub(0, s), lastinv[0]);
)SRC";
}

// Gathers the lanes: out[(r * comps + c) * N + t] = a[(r * n + t) * comps
// + c] for t < n, and the lane's fill at t = n = N - 1.
// prm = {n, N, comps}.
inline std::string gather_body() {
  return R"SRC(
  GH_ENTER
  u32 id = GH_TID;
  u32 n = prm[0], N = prm[1], comps = prm[2];
  u32 lane = id / N, t = id - lane * N;
  u32 r = lane / comps, c = lane - r * comps;
  u64 v;
  if (t < n) v = a[(r * n + t) * comps + c];
  else v = fill[lane];
  out[id] = v;
)SRC";
}

// One radix-2 stage over every lane: butterfly b of a lane pairs positions
// i0 = block * 2 h + j and i0 + h, with the twiddle w[j * tstep].
// mode 0 (bit-reversed input to natural output): v' = v w; (u + v', u - v').
// mode 1 (natural input to bit-reversed output): (u + v, (u - v) w).
// prm = {log2 N, log2 h, tstep, mode}.
inline std::string stage_body() {
  return R"SRC(
  GH_ENTER
  u32 id = GH_TID;
  u32 logn = prm[0], logh = prm[1], tstep = prm[2], mode = prm[3];
  u32 hn = 1u << (logn - 1u);
  u32 lane = id >> (logn - 1u), b = id & (hn - 1u);
  u32 hsz = 1u << logh;
  u32 block = b >> logh, j = b & (hsz - 1u);
  u32 i0 = (lane << logn) + (block << (logh + 1u)) + j, i1 = i0 + hsz;
  u64 u = a[i0], v = a[i1], tw = w[j * tstep];
  if (mode == 0u) {
    v = gl_mul(v, tw);
    out[i0] = gl_add(u, v);
    out[i1] = gl_sub(u, v);
  } else {
    out[i0] = gl_add(u, v);
    out[i1] = gl_mul(gl_sub(u, v), tw);
  }
)SRC";
}

// Two radix-2 stages in one pass, on groups of four positions
// i0 + {0, q, 2q, 3q}: the stages of half-sizes q then 2q in mode 0, and
// 2q then q in mode 1, with the same results as two stage kernels.
// prm = {log2 N, log2 q, tstep of the half-size-q stage, mode}.
inline std::string stage4_body() {
  return R"SRC(
  GH_ENTER
  u32 id = GH_TID;
  u32 logn = prm[0], logq = prm[1], tq = prm[2], mode = prm[3];
  u32 qn = 1u << (logn - 2u);
  u32 lane = id >> (logn - 2u), b = id & (qn - 1u);
  u32 q = 1u << logq;
  u32 block = b >> logq, j = b & (q - 1u);
  u32 i0 = (lane << logn) + (block << (logq + 2u)) + j;
  u64 x0 = a[i0], x1 = a[i0 + q], x2 = a[i0 + 2u * q], x3 = a[i0 + 3u * q];
  // The stage of half-size 2q has twiddle step tq / 2: positions j, j + q.
  u32 t2 = tq >> 1;
  u64 wq = w[j * tq], w2a = w[j * t2], w2b = w[(j + q) * t2];
  if (mode == 0u) {
    u64 v1 = gl_mul(x1, wq), v3 = gl_mul(x3, wq);
    u64 y0 = gl_add(x0, v1), y1 = gl_sub(x0, v1);
    u64 y2 = gl_add(x2, v3), y3 = gl_sub(x2, v3);
    u64 z2 = gl_mul(y2, w2a), z3 = gl_mul(y3, w2b);
    out[i0] = gl_add(y0, z2);
    out[i0 + 2u * q] = gl_sub(y0, z2);
    out[i0 + q] = gl_add(y1, z3);
    out[i0 + 3u * q] = gl_sub(y1, z3);
  } else {
    u64 y0 = gl_add(x0, x2), y2 = gl_mul(gl_sub(x0, x2), w2a);
    u64 y1 = gl_add(x1, x3), y3 = gl_mul(gl_sub(x1, x3), w2b);
    out[i0] = gl_add(y0, y1);
    out[i0 + q] = gl_mul(gl_sub(y0, y1), wq);
    out[i0 + 2u * q] = gl_add(y2, y3);
    out[i0 + 3u * q] = gl_mul(gl_sub(y2, y3), wq);
  }
)SRC";
}

// The coefficients of every lane times each coset's twist (which carries
// the 1 / N of the inverse transform): out[(lane * nk + k) * N + i] =
// a[lane * N + i] * twist[k * N + i], k < nk.
// prm = {log2 N, nk}.
inline std::string twist_body() {
  return R"SRC(
  GH_ENTER
  u32 id = GH_TID;
  u32 logn = prm[0], nk = prm[1];
  u32 i = id & ((1u << logn) - 1u);
  u32 lk = id >> logn;
  u32 lane = lk / nk, k = lk - lane * nk;
  out[id] = gl_mul(a[(lane << logn) + i], twist[(k << logn) + i]);
)SRC";
}

// The extension in the caller's layout: element e of row r's extension,
// e < ext (the positions [N, N + ext) of the codeword), coordinate c, at
// out[(r * ext + e) * comps + c], from the transformed cosets
// a[((r * comps + c) * nk + k) * N + t] with e = k * N + t.
// prm = {log2 N, nk, comps, ext}.
inline std::string scatter_body() {
  return R"SRC(
  GH_ENTER
  u32 id = GH_TID;
  u32 logn = prm[0], nk = prm[1], comps = prm[2], ext = prm[3];
  u32 c = id % comps;
  u32 re = id / comps;
  u32 r = re / ext, e = re - r * ext;
  u32 k = e >> logn, t = e & ((1u << logn) - 1u);
  out[id] = a[((((r * comps + c) * nk) + k) << logn) + t];
)SRC";
}

// ---- the additive (LCH14) transform's coset stages, binary fields ----
// (gf2k/lch14.h; gpu_backend.h, binary_extend_rows)
//
// Lays every row's coefficients over its cosets: out element
// (r * nc + k) * F + i = a element r * F + i, for the nc cosets k of F =
// 2^l positions each; an element is LIMBS words. prm = {limbs, l, nc}.
inline std::string bin_spread_body() {
  return R"SRC(
  GH_ENTER
  u32 id = GH_TID;
  u32 limbs = prm[0], l = prm[1], nc = prm[2];
  u32 i = id & ((1u << l) - 1u);
  u32 rk = id >> l;
  u32 r = rk / nc;
  u32 src = ((r << l) + i) * limbs, dst = id * limbs;
  for (u32 t = 0u; t < limbs; ++t) out[dst + t] = a[src + t];
)SRC";
}

// Stage i of the forward transform (LCH14::FFT) on every coset of every
// row: the butterfly at positions p and p + 2^i of a coset whose first
// position in the codeword is base = (first + k) * 2^l,
//   B[p] += tw * B[p + s];  B[p + s] += B[p],
// with the twiddle of the block's first position x, the sum of
// what[i * bits + j] over the set bits j of x (LCH14::twiddle; what is the
// table of normalized subspace-polynomial values, BITS columns per row).
// prm = {limbs, low, l, i, nc, first, bits}.
inline std::string bin_stage_body() {
  return R"SRC(
  GH_ENTER
  u32 id = GH_TID;
  u32 limbs = prm[0], low = prm[1], l = prm[2], i = prm[3];
  u32 nc = prm[4], first = prm[5], bits = prm[6];
  u32 hn = 1u << (l - 1u);
  u32 rk = id >> (l - 1u), b = id & (hn - 1u);
  u32 k = rk % nc;
  u32 s = 1u << i;
  u32 blk = b >> i, v = b & (s - 1u);
  u32 p = (blk << (i + 1u)) + v;
  // The block's first position in the codeword.
  u64 x = (((u64)(first + k)) << l) + (u64)(blk << (i + 1u));
  GhBin tw;
  for (u32 t = 0u; t < 8u; ++t) tw.v[t] = 0u;
  for (u32 j = i + 1u; j < bits; ++j) {
    if (((x >> j) & 1) != 0) {
      u32 q = (i * bits + j) * limbs;
      for (u32 t = 0u; t < limbs; ++t) tw.v[t] ^= what[q + t];
    }
  }
  u32 i0 = ((rk << l) + p) * limbs, i1 = i0 + s * limbs;
  GhBin lo, hi;
  for (u32 t = 0u; t < limbs; ++t) { lo.v[t] = a[i0 + t]; hi.v[t] = a[i1 + t]; }
  GhBin m = gh_bin_mul(tw, hi, limbs, low);
  for (u32 t = 0u; t < limbs; ++t) {
    u32 y0 = lo.v[t] ^ m.v[t];
    out[i0 + t] = y0;
    out[i1 + t] = hi.v[t] ^ y0;
  }
)SRC";
}

// ---- sumcheck rounds over Goldilocks^2 ----
// (gpu_sumcheck.h) The product sumcheck of two multilinear tables a and b
// of F_{p^2} elements, a[2 e] = re, a[2 e + 1] = im, the round's variable
// being the index's low bit.

// Thread t sums C pairs: for the pairs p in [t C, min((t + 1) C, total)),
//   s0 += a[2p] b[2p],   s2 += (a[2p+1] - a[2p]) (b[2p+1] - b[2p]),
// the round polynomial's value at 0 and its leading coefficient, into
// out[4 t ..] = {s0.re, s0.im, s2.re, s2.im}. The host adds the threads'
// partial sums, which are exact, so any grouping gives the same residues.
// prm = {C, total}.
inline std::string gl2_round_body() {
  return R"SRC(
  GH_ENTER
  u32 t = GH_TID;
  u32 C = prm[0], total = prm[1];
  u32 lo = t * C, hi = lo + C;
  if (hi > total) hi = total;
  Gl2 s0, s2;
  s0.re = 0; s0.im = 0; s2.re = 0; s2.im = 0;
  for (u32 p = lo; p < hi; ++p) {
    Gl2 a0, a1, b0, b1;
    a0.re = a[4u * p]; a0.im = a[4u * p + 1u];
    a1.re = a[4u * p + 2u]; a1.im = a[4u * p + 3u];
    b0.re = b[4u * p]; b0.im = b[4u * p + 1u];
    b1.re = b[4u * p + 2u]; b1.im = b[4u * p + 3u];
    s0 = gl2_add(s0, gl2_mul(a0, b0));
    s2 = gl2_add(s2, gl2_mul(gl2_sub(a1, a0), gl2_sub(b1, b0)));
  }
  out[4u * t] = s0.re; out[4u * t + 1u] = s0.im;
  out[4u * t + 2u] = s2.re; out[4u * t + 3u] = s2.im;
)SRC";
}

// Binds the low variable at r = {re, im}: element i of the output is
// a[2i] + r (a[2i+1] - a[2i]).
inline std::string gl2_fold_body() {
  return R"SRC(
  GH_ENTER
  u32 i = GH_TID;
  Gl2 lo, hi, c;
  lo.re = a[4u * i]; lo.im = a[4u * i + 1u];
  hi.re = a[4u * i + 2u]; hi.im = a[4u * i + 3u];
  c.re = r[0]; c.im = r[1];
  Gl2 v = gl2_add(lo, gl2_mul(c, gl2_sub(hi, lo)));
  out[2u * i] = v.re; out[2u * i + 1u] = v.im;
)SRC";
}

// ---- the registry ----
enum Kernel {
  kSha256Leaf, kSha256Node, kSha384Leaf, kSha384Node,
  kGlMul, kBinMul,
  kGlFill, kGlGather, kGlStage, kGlStage4, kGlTwist, kGlScatter,
  kBinSpread, kBinStage,
  kGl2Round, kGl2Fold,
  kKernelCount
};

struct Param {
  const char* name;
  Ty ty;
};
struct KernelSpec {
  const char* name;
  std::vector<Param> inputs;  // without the dialect's lim
  Ty output;                  // the one output, named out
  bool field;                 // field_header (true) or sha2_header
  std::string body;           // in the neutral dialect
};

inline std::vector<KernelSpec> kernel_specs() {
  const Ty W = Ty::kU32, Q = Ty::kU64;
  std::vector<KernelSpec> k(kKernelCount);
  const std::vector<Param> leaf = {{"tab", W}, {"pre", W}, {"prm", W}};
  const std::vector<Param> node = {{"a", W}, {"b", W}, {"prm", W}};
  k[kSha256Leaf] = {"gh_sha256_leaf", leaf, W, false, leaf_body(false)};
  k[kSha256Node] = {"gh_sha256_node", node, W, false, node_body(false)};
  k[kSha384Leaf] = {"gh_sha384_leaf", leaf, W, false, leaf_body(true)};
  k[kSha384Node] = {"gh_sha384_node", node, W, false, node_body(true)};
  k[kGlMul] = {"gh_gl_mul", {{"a", Q}, {"b", Q}, {"prm", W}}, Q, true,
               goldilocks_mul_body()};
  k[kBinMul] = {"gh_bin_mul", {{"a", W}, {"b", W}, {"prm", W}}, W, true,
                binary_mul_body()};
  k[kGlFill] = {"gh_gl_fill",
                {{"a", Q}, {"pts", Q}, {"lastinv", Q}, {"prm", W}}, Q, true,
                fill_body()};
  k[kGlGather] = {"gh_gl_gather", {{"a", Q}, {"fill", Q}, {"prm", W}}, Q,
                  true, gather_body()};
  k[kGlStage] = {"gh_gl_stage", {{"a", Q}, {"w", Q}, {"prm", W}}, Q, true,
                 stage_body()};
  k[kGlStage4] = {"gh_gl_stage4", {{"a", Q}, {"w", Q}, {"prm", W}}, Q, true,
                  stage4_body()};
  k[kGlTwist] = {"gh_gl_twist", {{"a", Q}, {"twist", Q}, {"prm", W}}, Q,
                 true, twist_body()};
  k[kGlScatter] = {"gh_gl_scatter", {{"a", Q}, {"prm", W}}, Q, true,
                   scatter_body()};
  k[kBinSpread] = {"gh_bin_spread", {{"a", W}, {"prm", W}}, W, true,
                   bin_spread_body()};
  k[kBinStage] = {"gh_bin_stage", {{"a", W}, {"what", W}, {"prm", W}}, W,
                  true, bin_stage_body()};
  k[kGl2Round] = {"gh_gl2_round", {{"a", Q}, {"b", Q}, {"prm", W}}, Q, true,
                  gl2_round_body()};
  k[kGl2Fold] = {"gh_gl2_fold", {{"a", Q}, {"r", Q}}, Q, true,
                 gl2_fold_body()};
  return k;
}

}  // namespace proofs::gpu::kernels

#endif  // PRIVACY_PROOFS_ZK_LIB_GPU_KERNEL_SOURCE_H_
