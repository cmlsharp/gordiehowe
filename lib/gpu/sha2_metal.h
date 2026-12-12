// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// Metal Shading Language source of the SHA-2 kernels (gpu_backend_mlx.cc):
// SHA-256 and SHA-384 over fixed-layout messages, one device thread per
// message. The sources are strings handed to MLX's custom-kernel API, which
// compiles them at first use; no offline Metal compiler is needed.
//
// Digests travel between kernels as the hash's state words (SHA-256: eight
// 32-bit words; SHA-384: six 64-bit words, each as its high then its low
// 32-bit half), whose big-endian bytes are the digest. The host swaps bytes
// at the boundary.

#ifndef PRIVACY_PROOFS_ZK_LIB_GPU_SHA2_METAL_H_
#define PRIVACY_PROOFS_ZK_LIB_GPU_SHA2_METAL_H_

#include <cstdint>
#include <cstdio>
#include <string>

namespace proofs::gpu::metal {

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

// The helpers shared by every hash kernel: one hash context per device
// thread, a byte-stream writer that accepts big-endian words with 1 to 4
// leading valid bytes, and the padding. W is the hash's word (uint or
// ulong), unrolled rounds index the schedule with constants.
inline std::string sha2_header() {
  std::string s = R"MSL(
inline uint gh_bswap32(uint x) {
  return (x << 24) | ((x & 0xff00u) << 8) | ((x >> 8) & 0xff00u) | (x >> 24);
}
inline uint gh_rotr32(uint x, uint n) { return (x >> n) | (x << (32u - n)); }
inline ulong gh_rotr64(ulong x, uint n) { return (x >> n) | (x << (64u - n)); }

// ---- SHA-256 ----
struct GhSha256 {
  uint s[8];
  uint w[16];
  uint wi;     // words of the open block
  ulong acc;   // pending bytes, from bit 63 down
  uint nbits;  // their count in bits: 0, 8, 16 or 24
};
#define GH_S0(x) (gh_rotr32(x, 2u) ^ gh_rotr32(x, 13u) ^ gh_rotr32(x, 22u))
#define GH_S1(x) (gh_rotr32(x, 6u) ^ gh_rotr32(x, 11u) ^ gh_rotr32(x, 25u))
#define GH_s0(x) (gh_rotr32(x, 7u) ^ gh_rotr32(x, 18u) ^ ((x) >> 3))
#define GH_s1(x) (gh_rotr32(x, 17u) ^ gh_rotr32(x, 19u) ^ ((x) >> 10))
#define GH_CH(e, f, g) (((e) & (f)) ^ (~(e) & (g)))
#define GH_MAJ(a, b, c) (((a) & (b)) ^ ((a) & (c)) ^ ((b) & (c)))
#define GH_RND(a, b, c, d, e, f, g, h, k, x) { \
  uint t1 = h + GH_S1(e) + GH_CH(e, f, g) + k + (x); \
  uint t2 = GH_S0(a) + GH_MAJ(a, b, c); \
  d += t1; h = t1 + t2; }
#define GH_EXP(i, i1, i9, i14) \
  (w##i += GH_s1(w##i14) + w##i9 + GH_s0(w##i1))

inline void gh_sha256_init(thread GhSha256& c) {
  c.s[0] = 0x6a09e667u; c.s[1] = 0xbb67ae85u; c.s[2] = 0x3c6ef372u;
  c.s[3] = 0xa54ff53au; c.s[4] = 0x510e527fu; c.s[5] = 0x9b05688cu;
  c.s[6] = 0x1f83d9abu; c.s[7] = 0x5be0cd19u;
  c.wi = 0u; c.acc = 0ul; c.nbits = 0u;
}

inline void gh_sha256_compress(thread GhSha256& c) {
  uint a = c.s[0], b = c.s[1], cc = c.s[2], d = c.s[3];
  uint e = c.s[4], f = c.s[5], g = c.s[6], h = c.s[7];
)MSL";
  char buf[160];
  for (int i = 0; i < 16; ++i) {
    std::snprintf(buf, sizeof(buf), "  uint w%d = c.w[%d];\n", i, i);
    s += buf;
  }
  static const char* const v[8] = {"a", "b", "cc", "d", "e", "f", "g", "h"};
  for (int t = 0; t < 64; ++t) {
    const int i = t & 15;
    std::string x;
    if (t < 16) {
      std::snprintf(buf, sizeof(buf), "w%d", i);
    } else {
      std::snprintf(buf, sizeof(buf), "GH_EXP(%d, %d, %d, %d)", i,
                    (i + 1) & 15, (i + 9) & 15, (i + 14) & 15);
    }
    x = buf;
    const int r = (64 - t) & 7;  // rotation of the working variables
    std::snprintf(buf, sizeof(buf),
                  "  GH_RND(%s, %s, %s, %s, %s, %s, %s, %s, 0x%08xu, %s)\n",
                  v[r & 7], v[(r + 1) & 7], v[(r + 2) & 7], v[(r + 3) & 7],
                  v[(r + 4) & 7], v[(r + 5) & 7], v[(r + 6) & 7],
                  v[(r + 7) & 7], kSha256K[t], x.c_str());
    s += buf;
  }
  s += R"MSL(
  c.s[0] += a; c.s[1] += b; c.s[2] += cc; c.s[3] += d;
  c.s[4] += e; c.s[5] += f; c.s[6] += g; c.s[7] += h;
}

inline void gh_sha256_word(thread GhSha256& c, uint x) {
  c.w[c.wi] = x;
  c.wi += 1u;
  if (c.wi == 16u) { gh_sha256_compress(c); c.wi = 0u; }
}
// Appends the NBYTES leading bytes of the big-endian word X, whose other
// bytes are zero.
inline void gh_sha256_push(thread GhSha256& c, uint x, uint nbytes) {
  c.acc |= ((ulong)x) << (32u - c.nbits);
  c.nbits += 8u * nbytes;
  if (c.nbits >= 32u) {
    gh_sha256_word(c, (uint)(c.acc >> 32));
    c.acc <<= 32;
    c.nbits -= 32u;
  }
}
inline void gh_sha256_finish(thread GhSha256& c, ulong total_bytes) {
  gh_sha256_push(c, 0x80000000u, 1u);
  if (c.nbits != 0u) gh_sha256_push(c, 0u, (32u - c.nbits) >> 3);
  while (c.wi != 14u) gh_sha256_word(c, 0u);
  ulong bits = total_bytes * 8ul;
  gh_sha256_word(c, (uint)(bits >> 32));
  gh_sha256_word(c, (uint)bits);
}

// ---- SHA-384 (the SHA-512 compression, 64-bit words) ----
struct GhSha384 {
  ulong s[8];
  ulong w[16];
  uint wi;     // 64-bit words of the open block
  uint odd;    // whether hi holds the open word's first 32 bits
  uint hi;
  ulong acc;
  uint nbits;
};
#define GH_L0(x) (gh_rotr64(x, 28u) ^ gh_rotr64(x, 34u) ^ gh_rotr64(x, 39u))
#define GH_L1(x) (gh_rotr64(x, 14u) ^ gh_rotr64(x, 18u) ^ gh_rotr64(x, 41u))
#define GH_l0(x) (gh_rotr64(x, 1u) ^ gh_rotr64(x, 8u) ^ ((x) >> 7))
#define GH_l1(x) (gh_rotr64(x, 19u) ^ gh_rotr64(x, 61u) ^ ((x) >> 6))
#define GH_RNDL(a, b, c, d, e, f, g, h, k, x) { \
  ulong t1 = h + GH_L1(e) + GH_CH(e, f, g) + k + (x); \
  ulong t2 = GH_L0(a) + GH_MAJ(a, b, c); \
  d += t1; h = t1 + t2; }
#define GH_EXPL(i, i1, i9, i14) \
  (w##i += GH_l1(w##i14) + w##i9 + GH_l0(w##i1))

inline void gh_sha384_init(thread GhSha384& c) {
  c.s[0] = 0xcbbb9d5dc1059ed8ul; c.s[1] = 0x629a292a367cd507ul;
  c.s[2] = 0x9159015a3070dd17ul; c.s[3] = 0x152fecd8f70e5939ul;
  c.s[4] = 0x67332667ffc00b31ul; c.s[5] = 0x8eb44a8768581511ul;
  c.s[6] = 0xdb0c2e0d64f98fa7ul; c.s[7] = 0x47b5481dbefa4fa4ul;
  c.wi = 0u; c.odd = 0u; c.hi = 0u; c.acc = 0ul; c.nbits = 0u;
}

inline void gh_sha384_compress(thread GhSha384& c) {
  ulong a = c.s[0], b = c.s[1], cc = c.s[2], d = c.s[3];
  ulong e = c.s[4], f = c.s[5], g = c.s[6], h = c.s[7];
)MSL";
  for (int i = 0; i < 16; ++i) {
    std::snprintf(buf, sizeof(buf), "  ulong w%d = c.w[%d];\n", i, i);
    s += buf;
  }
  for (int t = 0; t < 80; ++t) {
    const int i = t & 15;
    std::string x;
    if (t < 16) {
      std::snprintf(buf, sizeof(buf), "w%d", i);
    } else {
      std::snprintf(buf, sizeof(buf), "GH_EXPL(%d, %d, %d, %d)", i,
                    (i + 1) & 15, (i + 9) & 15, (i + 14) & 15);
    }
    x = buf;
    const int r = (80 - t) & 7;
    std::snprintf(buf, sizeof(buf),
                  "  GH_RNDL(%s, %s, %s, %s, %s, %s, %s, %s, 0x%016llxul, %s)\n",
                  v[r & 7], v[(r + 1) & 7], v[(r + 2) & 7], v[(r + 3) & 7],
                  v[(r + 4) & 7], v[(r + 5) & 7], v[(r + 6) & 7],
                  v[(r + 7) & 7],
                  static_cast<unsigned long long>(kSha512K[t]), x.c_str());
    s += buf;
  }
  s += R"MSL(
  c.s[0] += a; c.s[1] += b; c.s[2] += cc; c.s[3] += d;
  c.s[4] += e; c.s[5] += f; c.s[6] += g; c.s[7] += h;
}

// Appends one big-endian 32-bit word of the stream.
inline void gh_sha384_word(thread GhSha384& c, uint x) {
  if (c.odd == 0u) { c.hi = x; c.odd = 1u; return; }
  c.w[c.wi] = (((ulong)c.hi) << 32) | (ulong)x;
  c.odd = 0u;
  c.wi += 1u;
  if (c.wi == 16u) { gh_sha384_compress(c); c.wi = 0u; }
}
inline void gh_sha384_push(thread GhSha384& c, uint x, uint nbytes) {
  c.acc |= ((ulong)x) << (32u - c.nbits);
  c.nbits += 8u * nbytes;
  if (c.nbits >= 32u) {
    gh_sha384_word(c, (uint)(c.acc >> 32));
    c.acc <<= 32;
    c.nbits -= 32u;
  }
}
inline void gh_sha384_finish(thread GhSha384& c, ulong total_bytes) {
  gh_sha384_push(c, 0x80000000u, 1u);
  if (c.nbits != 0u) gh_sha384_push(c, 0u, (32u - c.nbits) >> 3);
  // The 128-bit length occupies the block's last two words; its high word
  // is zero for any message the device can hold.
  while (!(c.wi == 14u && c.odd == 0u)) gh_sha384_word(c, 0u);
  ulong bits = total_bytes * 8ul;
  gh_sha384_word(c, 0u);
  gh_sha384_word(c, 0u);
  gh_sha384_word(c, (uint)(bits >> 32));
  gh_sha384_word(c, (uint)bits);
}
)MSL";
  return s;
}

// The leaf kernel's body, for the context type CTX (GhSha256 or GhSha384)
// and its NS state words out (8 or 12 32-bit words).
//
// Inputs: tab, the table's words; pre, each leaf's prefix as PW big-endian
// stream words (zero-padded); prm = {nrow, elt_words, row_stride,
// col_stride, prefix_len, PW, data_bytes}. Leaf j hashes its prefix's
// prefix_len bytes, then the first data_bytes bytes of column j's words in
// row order (data_bytes is nrow * elt_words * 4 for a whole column; less
// when the last word is partial, the generic message path).
inline std::string leaf_source(bool sha384) {
  const std::string fn = sha384 ? "gh_sha384" : "gh_sha256";
  std::string s = R"MSL(
  uint j = thread_position_in_grid.x;
  uint nrow = prm[0], L = prm[1], rs = prm[2], cs = prm[3];
  uint plen = prm[4], pw = prm[5], dbytes = prm[6];
  CTX c;
  FN_init(c);
  uint full = plen >> 2, rem = plen & 3u;
  for (uint t = 0u; t < full; ++t) FN_push(c, pre[j * pw + t], 4u);
  if (rem != 0u) FN_push(c, pre[j * pw + full], rem);
  uint left = dbytes;
  uint base0 = j * cs;
  for (uint i = 0u; i < nrow; ++i) {
    uint base = i * rs + base0;
    for (uint l = 0u; l < L; ++l) {
      uint x = gh_bswap32(tab[base + l]);
      if (left >= 4u) {
        FN_push(c, x, 4u);
        left -= 4u;
      } else if (left != 0u) {
        FN_push(c, x & (0xffffffffu << (32u - 8u * left)), left);
        left = 0u;
      }
    }
  }
  FN_finish(c, (ulong)plen + (ulong)dbytes);
)MSL";
  if (sha384) {
    s += R"MSL(
  for (uint t = 0u; t < 6u; ++t) {
    out[12u * j + 2u * t] = (uint)(c.s[t] >> 32);
    out[12u * j + 2u * t + 1u] = (uint)c.s[t];
  }
)MSL";
  } else {
    s += "  for (uint t = 0u; t < 8u; ++t) out[8u * j + t] = c.s[t];\n";
  }
  auto replace_all = [&](const std::string& from, const std::string& to) {
    for (size_t pos = 0; (pos = s.find(from, pos)) != std::string::npos;
         pos += to.size())
      s.replace(pos, from.size(), to);
  };
  replace_all("FN", fn);
  replace_all("CTX", sha384 ? "GhSha384" : "GhSha256");
  return s;
}

// The inner-node kernel's body: parent i hashes 0x02 || child 2i ||
// child 2i+1 of the level below. Inputs a and b hold digests as state
// words; prm = {a_off, split, b_off}: child c is a[a_off + c] when
// c < split and b[b_off + c - split] otherwise, so that the level whose
// children straddle the previous level's output and the leaves needs no
// concatenation.
inline std::string node_source(bool sha384) {
  if (!sha384) {
    return R"MSL(
  uint i = thread_position_in_grid.x;
  uint a_off = prm[0], split = prm[1], b_off = prm[2];
  uint ch[16];
  for (uint side = 0u; side < 2u; ++side) {
    uint cidx = 2u * i + side;
    if (cidx < split) {
      uint p = 8u * (a_off + cidx);
      for (uint t = 0u; t < 8u; ++t) ch[8u * side + t] = a[p + t];
    } else {
      uint p = 8u * (b_off + cidx - split);
      for (uint t = 0u; t < 8u; ++t) ch[8u * side + t] = b[p + t];
    }
  }
  GhSha256 c;
  gh_sha256_init(c);
  // 65 bytes: the tag, then 64 digest bytes shifted by one.
  c.w[0] = 0x02000000u | (ch[0] >> 8);
  for (uint t = 1u; t < 16u; ++t) c.w[t] = (ch[t - 1u] << 24) | (ch[t] >> 8);
  gh_sha256_compress(c);
  c.w[0] = (ch[15] << 24) | 0x00800000u;
  for (uint t = 1u; t < 15u; ++t) c.w[t] = 0u;
  c.w[15] = 520u;
  gh_sha256_compress(c);
  for (uint t = 0u; t < 8u; ++t) out[8u * i + t] = c.s[t];
)MSL";
  }
  return R"MSL(
  uint i = thread_position_in_grid.x;
  uint a_off = prm[0], split = prm[1], b_off = prm[2];
  uint ch[24];
  for (uint side = 0u; side < 2u; ++side) {
    uint cidx = 2u * i + side;
    if (cidx < split) {
      uint p = 12u * (a_off + cidx);
      for (uint t = 0u; t < 12u; ++t) ch[12u * side + t] = a[p + t];
    } else {
      uint p = 12u * (b_off + cidx - split);
      for (uint t = 0u; t < 12u; ++t) ch[12u * side + t] = b[p + t];
    }
  }
  GhSha384 c;
  gh_sha384_init(c);
  // 97 bytes in one block: the tag, 96 digest bytes, 0x80, the length.
  gh_sha384_word(c, 0x02000000u | (ch[0] >> 8));
  for (uint t = 1u; t < 24u; ++t)
    gh_sha384_word(c, (ch[t - 1u] << 24) | (ch[t] >> 8));
  gh_sha384_word(c, (ch[23] << 24) | 0x00800000u);
  for (uint t = 25u; t < 31u; ++t) gh_sha384_word(c, 0u);
  gh_sha384_word(c, 776u);
  for (uint t = 0u; t < 6u; ++t) {
    out[12u * i + 2u * t] = (uint)(c.s[t] >> 32);
    out[12u * i + 2u * t + 1u] = (uint)c.s[t];
  }
)MSL";
}

}  // namespace proofs::gpu::metal

#endif  // PRIVACY_PROOFS_ZK_LIB_GPU_SHA2_METAL_H_
