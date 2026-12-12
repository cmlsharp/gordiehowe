// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: SD-in-the-Head 3 (SDitH v3, NIST additional signatures round
// 3) on the host: the category-1 parameter sets and a re-implementation of
// the reference verifier (Reference_Implementation/cat1_*/src,
// sdith_verify), free of the proof system's headers. The reference, not the
// specification, fixes every byte order and layout here; where the two
// differ (the proof of work's input, the commitment hashes' layout, the
// order of the line coordinates) the reference wins.
//
// Verification of sig = salt || path || leaf commitments || corr || cchk_u
// || in_pub || alpha_2..alpha_d || h_piop || ctr under pk = seed || y on a
// message msg, with lambda = 128, N = 2^kappa leaves per repetition, tau
// repetitions, K = GF(2)[X] / (X^128 + X^7 + X^2 + X + 1), a 16-byte string
// the element whose bit i is the coefficient of X^i:
//
//  1. Proof of work. SHAKE variant: SHAKE128(h_piop || ctr) gives delta0
//     (tau kappa bits) and then pow_w bits that must be zero. Cipher
//     variant: SHAKE128(5 || h_piop) gives p0, p1, k0, k1; with the top bit
//     of each p set, the low bit of k0 cleared and of k1 set, and the low
//     four bytes of each p replaced by ctr, the low pow_w - 1 bits of
//     AES(k0, p0) + AES(k1, p1) must be zero, and delta0 = SHAKE128(6 ||
//     h_piop || ctr || c0 || c1). delta0 must be nonzero.
//  2. Hidden leaves. Chunk e of delta0 (kappa bits) is the index pos_e of
//     repetition e's hidden leaf, node tau N + pos_e tau + e of a binary
//     tree in heap order with tau N leaves. The sibling nodes are the nodes
//     off the hidden paths whose parent is on one; there must be at most
//     topen of them, the path holds their seeds by decreasing node index,
//     and the rest of the path must be zero.
//  3. Tree. Node n off the hidden paths with a parent off them has the seed
//     AES(seed of the parent, msalt | n), msalt the salt with its low 24
//     bits replaced by the tweak and its top bits by the variant's prefix.
//     A leaf n off the paths has the commitment AES(seed, msalt | 2 n) ||
//     AES(seed, msalt | 2 n + 1) and the line randomness r = AES-CTR(seed,
//     vsalt | e 2^16 + j), 9 blocks; a hidden leaf's commitment is the
//     signature's.
//  4. h_com = H(1 || salt || H(1 || commitments of repetition 0) || ..),
//     h_aux = H(2 || h_com || corr), M = SHAKE128(h_aux), 144 x 1000 bits.
//  5. Lines. With gray(i) = i xor (i >> 1), coordinate p of the line of
//     repetition e at the hidden point is the kappa bits
//       q_e[p] = sum_{l != pos_e} r_{e,l}[p] (gray(l) + gray(pos_e))
//                + corr_e[p] gray(pos_e)       (corr_0 = 0),
//     and Q[p] in K has q_e[p] at bits e kappa ... . delta1 has
//     gray(pos_e) there, and delta2 = 1 / delta1.
//  6. Consistency: v_i = Q[i] + sum_c M[i][c] Q[144 + c] + cchk_u[i]
//     delta1, h_lines = H(3 || h_aux || cchk_u || v || in_pub).
//  7. PIOP: the challenges SHAKE128(h_lines) = gamma (4) || gamma' (56);
//     the controls c[i] = Q[144 + i] delta2 + in_pub[i]; the mask Z = z_0 +
//     z_1 delta1 + z_2 delta1^2 with z_t = sum_j X^j Q[760 + 128 t + j]; the
//     mux trees over a[j] = sum_b gamma_b H_b[j] (H_b[j] limb b of column j
//     of H = [I | H'], H' the AES-CTR stream of pk's seed) and the unitary
//     checks give res.
//  8. alpha_1 = delta2 (alpha_2 + delta2 (alpha_3 + delta2 alpha_4)) + Z
//     delta2^3 + res delta1, and h_piop must equal H(4 || pk || h_lines ||
//     alpha_1 .. alpha_4 || msg).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_SDITH_HOST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_SDITH_HOST_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <stdexcept>
#include <vector>

#include "gordiehowe/examples/sigpop/host.h"

namespace proofs::gordiehowe::examples::sdith {

using sigpop::ByteVec;

// A category-1 parameter set: the syndrome-decoding instance and the mux
// arities are common, the proof-system parameters are the set's.
struct Params {
  const char *name;
  unsigned kappa, tau, topen, pow_w;
  bool cipher_pow;

  static constexpr size_t kSeed = 16;       // lambda / 8
  static constexpr size_t kHash = 32;       // 2 lambda / 8
  static constexpr size_t kW = 56;          // chunks of the solution
  static constexpr size_t kN = 10360;       // code length
  static constexpr size_t kCodim = 432;     // n - k
  static constexpr size_t kNpw = 185;       // n / w
  static constexpr size_t kLimbs = 4;       // ceil(codim / lambda)
  static constexpr size_t kDepth = 4;
  static constexpr std::array<unsigned, 4> kArity{4, 4, 4, 3};
  static constexpr size_t kMuxInputs = 11;  // sum of arity - 1
  static constexpr size_t kInputs = kW * kMuxInputs;  // 616 witness bits
  static constexpr size_t kCchk = 144;      // lambda + 16
  static constexpr size_t kCz = 384;        // (degree - 1) lambda
  static constexpr size_t kL = kCchk + kInputs + kCz;  // 1144 line coords
  static constexpr size_t kLBytes = kL / 8;
  static constexpr size_t kVoleBlocks = (kL + 127) / 128;  // 9
  static constexpr size_t kPkBytes = kSeed + kCodim / 8;

  size_t per_rep() const { return size_t{1} << kappa; }  // N
  size_t leaves() const { return size_t{tau} << kappa; }
  size_t delta_bits() const { return size_t{tau} * kappa; }
  // The signature's fields, in order.
  size_t path_at() const { return kSeed; }
  size_t cmt_at() const { return path_at() + topen * kSeed; }
  size_t corr_at() const { return cmt_at() + tau * kHash; }
  size_t cchk_at() const { return corr_at() + (tau - 1) * kLBytes; }
  size_t in_at() const { return cchk_at() + kCchk / 8; }
  size_t cz_at() const { return in_at() + kInputs / 8; }
  size_t hpiop_at() const { return cz_at() + 3 * kSeed; }
  size_t ctr_at() const { return hpiop_at() + kHash; }
  size_t sig_bytes() const { return ctr_at() + 4; }
};

inline constexpr Params kCat1Fast{"sdith-cat1-fast", 7, 18, 107, 4, false};
inline constexpr Params kCat1FastCipher{"sdith-cat1-fast-cipherpow", 7, 17, 101,
                                        11, true};
inline constexpr Params kCat1Short{"sdith-cat1-short", 11, 11, 109, 9, false};
inline constexpr Params kCat1ShortCipher{"sdith-cat1-short-cipherpow", 11, 11,
                                         109, 9, true};

namespace host {

using Block = sigpop::aes::Block;

// An element of K: bit i of (lo, hi) is the coefficient of X^i.
struct G {
  uint64_t lo = 0, hi = 0;
  constexpr G operator^(G o) const { return {lo ^ o.lo, hi ^ o.hi}; }
  constexpr G &operator^=(G o) {
    lo ^= o.lo;
    hi ^= o.hi;
    return *this;
  }
  constexpr bool operator==(const G &o) const = default;
  constexpr bool bit(unsigned i) const {
    return ((i < 64 ? lo >> i : hi >> (i - 64)) & 1) != 0;
  }
  constexpr bool zero() const { return lo == 0 && hi == 0; }
};
inline constexpr G kOne{1, 0};
// X^i, i < 128.
constexpr G monomial(unsigned i) {
  return i < 64 ? G{uint64_t{1} << i, 0} : G{0, uint64_t{1} << (i - 64)};
}
constexpr G mul_x(G a) {
  const uint64_t top = a.hi >> 63;
  return {(a.lo << 1) ^ (top * 0x87), (a.hi << 1) | (a.lo >> 63)};
}
constexpr G mul(G a, G b) {
  G r;
  for (unsigned i = 0; i < 128; ++i) {
    if (b.bit(i)) r ^= a;
    a = mul_x(a);
  }
  return r;
}
// 1 / a for a != 0: a^(2^128 - 2).
constexpr G inverse(G a) {
  G r = kOne, s = mul(a, a);
  for (unsigned i = 1; i < 128; ++i) {
    r = mul(r, s);
    s = mul(s, s);
  }
  return r;
}
inline G load(const uint8_t *p) {
  G g;
  for (unsigned i = 0; i < 8; ++i) {
    g.lo |= uint64_t{p[i]} << (8 * i);
    g.hi |= uint64_t{p[8 + i]} << (8 * i);
  }
  return g;
}
inline void store(uint8_t *p, G g) {
  for (unsigned i = 0; i < 8; ++i) {
    p[i] = uint8_t(g.lo >> (8 * i));
    p[8 + i] = uint8_t(g.hi >> (8 * i));
  }
}

inline bool get_bit(const uint8_t *p, size_t i) {
  return ((p[i / 8] >> (i % 8)) & 1) != 0;
}
constexpr unsigned gray(unsigned i) { return i ^ (i >> 1); }

// The salt as the tree's (TREE) or the line randomness's plaintext base:
// its low 24 bits cleared for the tweak and its top bits set to the
// variant's prefix (1 and 0 with the SHAKE proof of work, 01 and 00 with
// the cipher one).
inline Block masked_salt(const Params &p, const uint8_t *salt, bool tree) {
  Block b;
  std::memcpy(b.data(), salt, 16);
  b[0] = b[1] = b[2] = 0;
  if (p.cipher_pow) {
    b[15] = uint8_t((b[15] & 0x3f) | (tree ? 0x40 : 0));
  } else {
    b[15] = uint8_t((b[15] & 0x7f) | (tree ? 0x80 : 0));
  }
  return b;
}
// BASE with the 24-bit TWEAK in its low bytes.
inline Block tweaked(Block base, uint32_t tweak) {
  base[0] = uint8_t(tweak);
  base[1] = uint8_t(tweak >> 8);
  base[2] = uint8_t(tweak >> 16);
  return base;
}

// The hidden leaves' indices pos_e and the proof of work's values.
struct Challenge {
  std::vector<unsigned> pos;  // tau
  ByteVec delta0;             // the XOF's output that holds them
  // The cipher variant: SHAKE128(5 || h_piop) with its fixed bits set and
  // the counter in place (p0, p1, k0, k1), and the two ciphertexts.
  ByteVec keys;
  Block c0{}, c1{};
};
// Step 1; false when the proof of work fails or delta0 is zero.
inline bool open_challenge(const Params &p, const uint8_t *hpiop,
                           const uint8_t *ctr, Challenge *out) {
  const size_t db = p.delta_bits();
  Challenge ch;
  if (p.cipher_pow) {
    ByteVec in{5};
    in.insert(in.end(), hpiop, hpiop + Params::kHash);
    ch.keys = sigpop::shake128(in, 64);
    ch.keys[15] |= 0x80;
    ch.keys[31] |= 0x80;
    ch.keys[32] &= 0xfe;
    ch.keys[48] |= 0x01;
    for (unsigned i = 0; i < 4; ++i) ch.keys[i] = ch.keys[16 + i] = ctr[i];
    Block blk[4];
    for (unsigned i = 0; i < 4; ++i)
      std::memcpy(blk[i].data(), &ch.keys[16 * i], 16);
    ch.c0 = sigpop::aes::encrypt(sigpop::aes::expand(blk[2]), blk[0]);
    ch.c1 = sigpop::aes::encrypt(sigpop::aes::expand(blk[3]), blk[1]);
    for (unsigned i = 0; i + 1 < p.pow_w; ++i)
      if (get_bit(ch.c0.data(), i) != get_bit(ch.c1.data(), i)) return false;
    in[0] = 6;
    in.insert(in.end(), ctr, ctr + 4);
    in.insert(in.end(), ch.c0.begin(), ch.c0.end());
    in.insert(in.end(), ch.c1.begin(), ch.c1.end());
    ch.delta0 = sigpop::shake128(in, (db + 7) / 8);
  } else {
    ByteVec in(hpiop, hpiop + Params::kHash);
    in.insert(in.end(), ctr, ctr + 4);
    ch.delta0 = sigpop::shake128(in, (db + p.pow_w + 7) / 8);
    for (unsigned i = 0; i < p.pow_w; ++i)
      if (get_bit(ch.delta0.data(), db + i)) return false;
  }
  bool any = false;
  for (unsigned e = 0; e < p.tau; ++e) {
    unsigned v = 0;
    for (unsigned k = 0; k < p.kappa; ++k)
      v |= unsigned(get_bit(ch.delta0.data(), e * p.kappa + k)) << k;
    ch.pos.push_back(v);
    any = any || v != 0;
  }
  if (!any) return false;
  *out = std::move(ch);
  return true;
}

// The nodes on the hidden paths (MARK, by node index 1 .. 2 tau N - 1) and
// the sibling nodes by decreasing index.
struct Opening {
  std::vector<uint8_t> mark;
  std::vector<uint32_t> siblings;
};
inline Opening opening(const Params &p, const std::vector<unsigned> &pos) {
  const size_t leaves = p.leaves();
  Opening o;
  o.mark.assign(2 * leaves, 0);
  for (unsigned e = 0; e < p.tau; ++e)
    for (size_t n = leaves + size_t{pos[e]} * p.tau + e; n >= 1; n >>= 1)
      o.mark[n] = 1;
  for (size_t n = 2 * leaves - 1; n >= 2; --n)
    if (!o.mark[n] && o.mark[n >> 1]) o.siblings.push_back(uint32_t(n));
  return o;
}

// Column j of H = [I | H'] as limbs: H_b[j] in K holds rows 128 b .. of the
// column. H' is AES-128 in counter mode under the key's seed, four blocks
// per column (the counter little-endian in the block's low 8 bytes), the
// last cut to the codimension.
inline std::vector<std::array<G, Params::kLimbs>> h_limbs(const uint8_t *pk) {
  std::vector<std::array<G, Params::kLimbs>> out(Params::kN);
  for (size_t j = 0; j < Params::kCodim; ++j) out[j][j / 128] = monomial(j % 128);
  Block key;
  std::memcpy(key.data(), pk, 16);
  const auto rk = sigpop::aes::expand(key);
  const size_t tail = Params::kCodim % 128;
  for (size_t r = 0; r + Params::kCodim < Params::kN; ++r)
    for (size_t b = 0; b < Params::kLimbs; ++b) {
      Block ctr{};
      const uint64_t v = uint64_t{r} * Params::kLimbs + b;
      for (unsigned i = 0; i < 8; ++i) ctr[i] = uint8_t(v >> (8 * i));
      G g = load(sigpop::aes::encrypt(rk, ctr).data());
      if (b + 1 == Params::kLimbs && tail != 0) {
        if (tail < 64) {
          g.lo &= (uint64_t{1} << tail) - 1;
          g.hi = 0;
        } else if (tail > 64) {
          g.hi &= (uint64_t{1} << (tail - 64)) - 1;
        } else {
          g.hi = 0;
        }
      }
      out[Params::kCodim + r][b] = g;
    }
  return out;
}
// The syndrome y as limbs.
inline std::array<G, Params::kLimbs> y_limbs(const uint8_t *pk) {
  uint8_t full[16 * Params::kLimbs] = {0};
  std::memcpy(full, pk + Params::kSeed, Params::kCodim / 8);
  std::array<G, Params::kLimbs> out;
  for (size_t b = 0; b < Params::kLimbs; ++b) out[b] = load(full + 16 * b);
  return out;
}

// The shape of a chunk's mux tree: layer d reads in[d] values and writes
// in[d + 1], its last mux of last[d] inputs.
struct MuxShape {
  std::array<size_t, Params::kDepth + 1> in;
  std::array<size_t, Params::kDepth> last;
};
constexpr MuxShape mux_shape() {
  MuxShape s{};
  s.in[0] = Params::kNpw;
  for (size_t d = 0; d < Params::kDepth; ++d) {
    const size_t a = Params::kArity[d];
    s.in[d + 1] = (s.in[d] + a - 1) / a;
    s.last[d] = s.in[d] - (s.in[d + 1] - 1) * a;
  }
  return s;
}

// What verification computes, for the relation's witness and for tests.
struct Trace {
  Challenge challenge;
  Opening open;
  // Node n's seed (n < 2 tau N), and for a leaf n its commitment's halves
  // at 2 n and 2 n + 1. A node on a hidden path holds an arbitrary value.
  std::vector<Block> node;
  ByteVec hcom, haux, hlines;
  G delta1, delta2;
  std::vector<G> q;      // L line coordinates
  std::vector<G> v;      // the consistency check's values
  std::vector<G> gamma;  // 4 + 56 challenges
  G res, alpha1;
};

// Steps 1 to 3 on the signature alone: the challenge, the opening and the
// tree's nodes, into T. False when the signature's length, the proof of
// work, the opening's size or the path's padding is wrong.
inline bool open_tree(const Params &p, const ByteVec &sig, Trace *out) {
  using P = Params;
  if (sig.size() != p.sig_bytes()) return false;
  if (p.delta_bits() > 128) throw std::invalid_argument("sdith: tau kappa");
  const size_t leaves = p.leaves();
  const uint8_t *salt = sig.data();
  const uint8_t *path = &sig[p.path_at()], *cmt = &sig[p.cmt_at()];
  Trace t;

  // 1, 2.
  if (!open_challenge(p, &sig[p.hpiop_at()], &sig[p.ctr_at()], &t.challenge))
    return false;
  t.open = opening(p, t.challenge.pos);
  const size_t topen = t.open.siblings.size();
  if (topen > p.topen) return false;
  for (size_t i = topen * P::kSeed; i < p.topen * P::kSeed; ++i)
    if (path[i] != 0) return false;

  // 3. Hidden nodes keep the value a zero root expands to, as in the
  // reference.
  const Block msalt = masked_salt(p, salt, true);
  t.node.assign(4 * leaves, Block{});
  std::vector<uint8_t> given(2 * leaves, 0);
  for (size_t k = 0; k < topen; ++k) {
    const uint32_t n = t.open.siblings[k];
    std::memcpy(t.node[n].data(), path + P::kSeed * k, P::kSeed);
    given[n] = 1;
  }
  for (size_t n = 1; n < 2 * leaves; ++n) {
    const auto rk = sigpop::aes::expand(t.node[n]);
    for (size_t b = 0; b < 2; ++b) {
      const size_t c = 2 * n + b;
      if (c < 2 * leaves && given[c]) continue;
      t.node[c] = sigpop::aes::encrypt(rk, tweaked(msalt, uint32_t(c)));
    }
  }
  // The hidden leaves' commitments, by increasing node index.
  size_t k = 0;
  for (size_t n = leaves; n < 2 * leaves; ++n)
    if (t.open.mark[n]) {
      std::memcpy(t.node[2 * n].data(), cmt + P::kHash * k, 16);
      std::memcpy(t.node[2 * n + 1].data(), cmt + P::kHash * k + 16, 16);
      ++k;
    }
  *out = std::move(t);
  return true;
}

// The line randomness of the leaf with the seed SEED in repetition E: the
// first kVoleBlocks blocks of AES-CTR from the tweaked salt.
inline std::array<uint8_t, 16 * Params::kVoleBlocks> vole_stream(
    const Block &vsalt, const Block &seed, size_t e) {
  std::array<uint8_t, 16 * Params::kVoleBlocks> r;
  const auto rk = sigpop::aes::expand(seed);
  for (size_t j = 0; j < Params::kVoleBlocks; ++j) {
    const Block c =
        sigpop::aes::encrypt(rk, tweaked(vsalt, uint32_t(e << 16 | j)));
    std::memcpy(r.data() + 16 * j, c.data(), 16);
  }
  return r;
}

// SDitH verification of SIG on MSG under PK (steps 1 to 8).
inline bool verify(const Params &p, const ByteVec &pk, const ByteVec &msg,
                   const ByteVec &sig, Trace *trace = nullptr) {
  using P = Params;
  if (pk.size() != P::kPkBytes) return false;
  Trace t;
  if (!open_tree(p, sig, &t)) return false;
  const size_t leaves = p.leaves(), N = p.per_rep(), tau = p.tau;
  const uint8_t *salt = sig.data();
  const uint8_t *corr = &sig[p.corr_at()], *cchk = &sig[p.cchk_at()];
  const uint8_t *in_pub = &sig[p.in_at()], *cz = &sig[p.cz_at()];
  const uint8_t *hpiop = &sig[p.hpiop_at()];
  const std::vector<unsigned> &pos = t.challenge.pos;
  const Block vsalt = masked_salt(p, salt, false);

  // 4, 5. The lines by the reference's cascade: with S the running sum of
  // the correction and the opened leaves' randomness, row loc(l) of
  // repetition e gains S after leaf l, and the rows of gray(pos_e) gain the
  // final S.
  using Row = std::array<uint64_t, (P::kL + 63) / 64>;
  std::vector<Row> rows(tau * p.kappa, Row{}), sum(tau, Row{});
  for (size_t e = 1; e < tau; ++e)
    for (size_t i = 0; i < P::kL; ++i)
      if (get_bit(corr + (e - 1) * P::kLBytes, i))
        sum[e][i / 64] |= uint64_t{1} << (i % 64);
  ByteVec sub;  // the repetitions' commitment hashes
  {
    std::vector<ByteVec> coms(tau, ByteVec{1});
    for (size_t l = 0; l < N; ++l) {
      const unsigned loc =
          l + 1 < N ? unsigned(__builtin_ctzll(l + 1)) : p.kappa - 1;
      for (size_t e = 0; e < tau; ++e) {
        const size_t n = leaves + l * tau + e;
        coms[e].insert(coms[e].end(), t.node[2 * n].begin(),
                       t.node[2 * n].end());
        coms[e].insert(coms[e].end(), t.node[2 * n + 1].begin(),
                       t.node[2 * n + 1].end());
        if (l != pos[e]) {
          const auto r = vole_stream(vsalt, t.node[n], e);
          for (size_t i = 0; i < P::kL; ++i)
            if (get_bit(r.data(), i)) sum[e][i / 64] ^= uint64_t{1} << (i % 64);
        }
        Row &row = rows[e * p.kappa + loc];
        for (size_t w = 0; w < row.size(); ++w) row[w] ^= sum[e][w];
      }
    }
    for (size_t e = 0; e < tau; ++e) {
      const ByteVec h = sigpop::shake128(coms[e], P::kHash);
      sub.insert(sub.end(), h.begin(), h.end());
    }
  }
  for (size_t e = 0; e < tau; ++e)
    for (unsigned j = 0; j < p.kappa; ++j)
      if ((gray(pos[e]) >> j) & 1) {
        Row &row = rows[e * p.kappa + j];
        for (size_t w = 0; w < row.size(); ++w) row[w] ^= sum[e][w];
      }
  t.q.assign(P::kL, G{});
  for (size_t r = 0; r < rows.size(); ++r)
    for (size_t i = 0; i < P::kL; ++i)
      if ((rows[r][i / 64] >> (i % 64)) & 1) t.q[i] ^= monomial(unsigned(r));
  for (size_t e = 0; e < tau; ++e)
    for (unsigned j = 0; j < p.kappa; ++j)
      if ((gray(pos[e]) >> j) & 1) t.delta1 ^= monomial(e * p.kappa + j);
  t.delta2 = inverse(t.delta1);

  {
    ByteVec in{1};
    in.insert(in.end(), salt, salt + P::kSeed);
    in.insert(in.end(), sub.begin(), sub.end());
    t.hcom = sigpop::shake128(in, P::kHash);
    in.assign(1, 2);
    in.insert(in.end(), t.hcom.begin(), t.hcom.end());
    in.insert(in.end(), corr, corr + (tau - 1) * P::kLBytes);
    t.haux = sigpop::shake128(in, P::kHash);
  }

  // 6.
  const size_t cols = P::kL - P::kCchk;
  const ByteVec matrix = sigpop::shake128(t.haux, P::kCchk * ((cols + 7) / 8));
  t.v.assign(P::kCchk, G{});
  {
    ByteVec in{3};
    in.insert(in.end(), t.haux.begin(), t.haux.end());
    in.insert(in.end(), cchk, cchk + P::kCchk / 8);
    for (size_t i = 0; i < P::kCchk; ++i) {
      G v = t.q[i];
      const uint8_t *row = &matrix[i * ((cols + 7) / 8)];
      for (size_t c = 0; c < cols; ++c)
        if (get_bit(row, c)) v ^= t.q[P::kCchk + c];
      if (get_bit(cchk, i)) v ^= t.delta1;
      t.v[i] = v;
      uint8_t b[16];
      store(b, v);
      in.insert(in.end(), b, b + 16);
    }
    in.insert(in.end(), in_pub, in_pub + P::kInputs / 8);
    t.hlines = sigpop::shake128(in, P::kHash);
  }

  // 7.
  const ByteVec chall = sigpop::shake128(t.hlines, 16 * (P::kLimbs + P::kW));
  for (size_t i = 0; i < P::kLimbs + P::kW; ++i)
    t.gamma.push_back(load(&chall[16 * i]));
  std::vector<G> ctrl(P::kInputs);
  for (size_t i = 0; i < P::kInputs; ++i) {
    ctrl[i] = mul(t.q[P::kCchk + i], t.delta2);
    if (get_bit(in_pub, i)) ctrl[i] ^= kOne;
  }
  G z[3];
  for (size_t k = 0; k < 3; ++k)
    for (unsigned j = 0; j < 128; ++j)
      z[k] ^= mul(monomial(j), t.q[P::kCchk + P::kInputs + 128 * k + j]);
  const auto hl = h_limbs(pk.data());
  const auto yl = y_limbs(pk.data());
  G res;
  for (size_t b = 0; b < P::kLimbs; ++b) res ^= mul(yl[b], t.gamma[b]);
  const MuxShape shape = mux_shape();
  for (size_t i = 0; i < P::kW; ++i) {
    std::vector<G> a(P::kNpw);
    for (size_t j = 0; j < P::kNpw; ++j)
      for (size_t b = 0; b < P::kLimbs; ++b)
        a[j] ^= mul(hl[i * P::kNpw + j][b], t.gamma[b]);
    const G *c = &ctrl[i * P::kMuxInputs];
    G coeff = t.gamma[P::kLimbs + i];
    for (size_t d = 0; d < P::kDepth; ++d) {
      const unsigned ar = P::kArity[d];
      // The unitary check of the layer's ar - 1 controls: coeff ((sum_i c_i
      // X^i) (sum_{i < ar - 2} c_i X^((ar - 1) i)) + sum_{i < ar - 2} c_i
      // X^(ar i)), coeff the chunk's challenge times X^(32 d).
      G s1, s2, s3;
      for (unsigned k = 0; k + 1 < ar; ++k) s1 ^= mul(c[k], monomial(k));
      for (unsigned k = 0; k + 2 < ar; ++k) {
        s2 ^= mul(c[k], monomial((ar - 1) * k));
        s3 ^= mul(c[k], monomial(ar * k));
      }
      res ^= mul(coeff, mul(s1, s2) ^ s3);
      coeff = mul(coeff, monomial(32));
      // The layer: out_j = sum_t ctrl_t a[ar j + t], ctrl_0 = 1 + the sum
      // of the controls in use, ctrl_t = c_{t-1}.
      std::vector<G> out(shape.in[d + 1]);
      for (size_t j = 0; j < out.size(); ++j) {
        const size_t width = j + 1 < out.size() ? ar : shape.last[d];
        G first = kOne;
        for (size_t k = 1; k < width; ++k) {
          first ^= c[k - 1];
          out[j] ^= mul(c[k - 1], a[ar * j + k]);
        }
        out[j] ^= mul(first, a[ar * j]);
      }
      a = std::move(out);
      c += ar - 1;
    }
    res ^= a[0];
  }
  t.res = res;

  // 8.
  G partial = load(cz + 32);
  partial = mul(partial, t.delta2) ^ load(cz + 16);
  partial = mul(partial, t.delta2) ^ load(cz);
  partial = mul(partial, t.delta2);
  const G zz = z[0] ^ mul(t.delta1, z[1] ^ mul(t.delta1, z[2]));
  const G d2cube = mul(t.delta2, mul(t.delta2, t.delta2));
  t.alpha1 = partial ^ mul(zz, d2cube) ^ mul(res, t.delta1);
  ByteVec in{4};
  in.insert(in.end(), pk.begin(), pk.end());
  in.insert(in.end(), t.hlines.begin(), t.hlines.end());
  uint8_t a1[16];
  store(a1, t.alpha1);
  in.insert(in.end(), a1, a1 + 16);
  in.insert(in.end(), cz, cz + 48);
  in.insert(in.end(), msg.begin(), msg.end());
  const ByteVec h = sigpop::shake128(in, P::kHash);
  const bool ok = std::equal(h.begin(), h.end(), hpiop);
  if (trace) *trace = std::move(t);
  return ok;
}

}  // namespace host

}  // namespace proofs::gordiehowe::examples::sdith

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_SDITH_HOST_H_
