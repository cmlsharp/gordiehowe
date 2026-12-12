// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: knowledge of the plaintext of an HQC-KEM ciphertext
// (specification v5.1; hqc_host.h's encaps), in two domains.
//
// The statement is an encapsulation key ek and a ciphertext c = (u, v,
// salt), with or without the shared key K. The witness is the message m
// that the ciphertext encapsulates. The relation is deterministic
// encapsulation: with (K, theta) = G(H(ek) || m || salt) and r2, e, r1
// sampled from SHAKE256(theta),
//
//   u = r1 + h r2,   v = Encode(m) + Truncate(s r2 + e)
//
// in F_2[X] / (X^n - 1). Decapsulation accepts exactly the ciphertexts
// that re-encrypt, so this is knowledge of the plaintext, and of K, of a
// ciphertext that decapsulates. It does not show knowledge of the
// decapsulation key, and it places no decoder in the proof.
//
// Domain H, binary: G (SHA3-512, one permutation; H(ek) is a public
// computation) and the stream SHAKE256(theta). The prover commits the dense
// vectors r1, r2, e, the quotients Q_u, Q_v of the two products by X^n - 1
// and the bits t that truncation drops, n bits each or fewer. Three
// challenges, drawn after these are committed, test polynomial identities
// over F_2[X] at a point of the field:
//
//   at rho_u:  r1 + h r2 + u + Q_u (X^n + 1) = 0
//   at rho_v:  s r2 + e + v + Encode(m) + X^(n1 n2) t + Q_v (X^n + 1) = 0
//   at rho_p:  x(rho) = sum_t rho^(pos_x[t])  for x in {r2, e, r1}
//
// h, s, u, v are public, so the first two are affine in the committed
// bits. Encode(m)(rho) is the sum over the Reed-Solomon code word's bits
// c[i][b], which are F_2-linear in m, of public weights: the Reed-Muller
// code repeats a 128-bit word that is linear in each symbol. The third
// states that a dense vector is the indicator of its support, with
// rho^pos computed from the position's bits as a product of 1 +
// bit_k (rho^(2^k) + 1). Each identity is between polynomials of degree
// below 2 n, so a false one survives its challenge with probability below
// 2 n / |F|. The three challenges share a round, whose error is the sum,
// about 5.9 n / |F| for HQC-1: the domain's largest round error, and the
// reason its target is 2^-111 at the 128-bit field (h_profile).
//
// Domain A, a Goldilocks extension: the sampler. The stream's bits cross
// to A, where each 32-bit value R gives q = (R (n - i)) >> 32 through
// R (n - i) = 2^32 q + rem with q below 2^16 and rem below 2^32 (so q is
// the quotient and q < n - i), the candidate l_i = i + q, the flag
// found_i = [the product over j > i of (l_i - pos_j) is zero] by an
// inverse, and pos_i = i when found_i and l_i otherwise. The positions'
// bits cross back to H.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_HQC_HQC_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_HQC_HQC_H_

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/hqc/hqc_host.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::hqc {

using sigpop::Message;

// The proof at the parameter set P of the proof system for the HQC
// parameters SET. Message::kPublic states the shared key K; kHidden keeps
// it private. In the sigpop harness's terms the "public key" is ek ||
// ciphertext, the "message" K and the "signature" m.
template <class P>
struct Pop {
  using Env = HashArithEnv<P, typename P::EmulatedField>;
  using HF = typename P::HashField;
  using AF = typename Env::AF;
  using HE = typename HF::Elt;
  using AE = typename AF::Elt;
  using Sys = typename Env::Sys;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<HF, Bit>;
  using Val = Expr<HF, Field>;

  Params set;
  Message mode;
  Env env;
  Sys sys;
  Ref<HF, Bytes, Public> stmt;
  Ref<HF, Bit, Public> key;  // kPublic
  Ref<HF, Bit, Committed> m, r1, r2, e, qu, qv, trunc;

  // The powers rho^0 .. rho^(count-1), [count], from the squares SQ
  // (sq[k] = rho^(2^k)), built so that the expression's degree in rho is
  // count - 1: a doubling chain for the largest power of two, and the rest
  // recursively, shifted by it.
  static Val powers(const Domain<HF> &h, const std::vector<Val> &sq,
                    size_t count) {
    Val p = h.constant(std::vector<HE>{h.field().one()}, Shape{1});
    size_t have = 1, k = 0;
    while (2 * have <= count) {
      p = p.concat(p * sq[k]);
      have *= 2;
      ++k;
    }
    if (have == count) return p;
    return p.concat(powers(h, sq, count - have) * sq[k]);
  }

  // The per-round target of domain H, in half bits. The three challenges
  // are drawn in one round, whose error is the sum of the identities'
  // degrees over |F|: 2 (2 n - 1) for the two products and 2^B - 1 for the
  // supports (B the bits of a position). The target is the largest half-bit
  // value that error meets, and never above the parameter set's own for the
  // proofs of possession: 2^-111 for HQC-1 at a 128-bit field, 2^-239 at a
  // 256-bit one.
  static auto h_profile(const Env &env, const Params &p) {
    size_t bits = 0;
    while ((size_t{1} << bits) < p.n) ++bits;
    const uint64_t numerator = 2 * (2 * p.n - 1) + (uint64_t{1} << bits) - 1;
    // ceil(2 log2(numerator)): the least h with 2^h >= numerator^2.
    unsigned twice_log = 0;
    while ((static_cast<unsigned __int128>(1) << twice_log) <
           static_cast<unsigned __int128>(numerator) * numerator)
      ++twice_log;
    param_sets::DomainRounds r = P::kFormat.lattice_emulated.hash;
    const uint16_t own =
        r.target_half != 0 ? r.target_half : P::kTargets.ligero_half;
    r.target_half = std::min<uint16_t>(own, uint16_t(2 * HF::kBits - twice_log));
    return domain_profile<P>(env.hf, env.rsh, r);
  }

  Pop(const Params &params, Message message, size_t)
      : set(params),
        mode(message),
        sys(std::string("gh-hqc-") + params.name + "-" +
            (message == Message::kPublic ? "key-public" : "key-hidden") +
            "-v1") {
    using namespace lib::keccak;
    const HF *ph = &env.hf;
    const AF *pa = &env.af;
    const HF &hf = env.hf;
    const AF &af = env.af;
    const Params p = set;
    const size_t n = p.n, nn = p.n1n2(), ell = n - nn, w = p.w, W = 3 * w;
    size_t B = 0;  // bits of a position
    while ((size_t{1} << B) < n) ++B;
    auto &h = sys.domain(h_profile(env, p), "H");
    auto &A = sys.domain(domain_profile<P>(env.af, env.rsa.factory(),
                                           P::kFormat.lattice_emulated.odd),
                         "A");

    // ------------------------------------------------- the statement (H)
    stmt = h.pub_bytes("statement", p.statement_bytes());
    // Bits [OFFSET, OFFSET + COUNT) of the statement's bytes from byte
    // FIRST, as a public Bit value; a malformed statement is refused.
    auto stmt_bits = [&](const std::string &name, size_t first, size_t count) {
      return h
          .pub(Bit{}, name, count, depends_on(stmt),
               computes("hqc-statement-bits", {first, count}),
               [ph, p, first, count](const std::vector<uint8_t> &sb) {
                 if (!host::padded(p, sb.data() + kSeedBytes) ||
                     !host::padded(p, sb.data() + p.ek_bytes()))
                   throw StatementRefused("hqc: nonzero padding bits");
                 std::vector<HE> out(count);
                 for (size_t i = 0; i < count; ++i)
                   out[i] = (sb[first + (i >> 3)] >> (i & 7)) & 1 ? ph->one()
                                                                  : ph->zero();
                 return out;
               })
          .cache();
    };
    const auto s_pub = stmt_bits("ek.s", kSeedBytes, n);
    const auto u_pub = stmt_bits("ct.u", p.ek_bytes(), n);
    const auto v_pub = stmt_bits("ct.v", p.ek_bytes() + p.n_bytes(), nn);
    const auto salt_pub = stmt_bits(
        "ct.salt", p.ek_bytes() + p.n_bytes() + p.v_bytes(), 8 * kSaltBytes);
    const auto h_pub =
        h.pub(Bit{}, "ek.h", n, depends_on(stmt), computes("hqc-h", {n}),
              [ph, p](const std::vector<uint8_t> &sb) {
                const sigpop::ByteVec hv = host::h_vector(p, sb.data());
                std::vector<HE> out(p.n);
                for (size_t i = 0; i < p.n; ++i)
                  out[i] = host::bit(hv, i) ? ph->one() : ph->zero();
                return out;
              })
            .cache();
    const auto hek =
        h.pub(Bit{}, "ek.hash", 256, depends_on(stmt), computes("hqc-hash-ek"),
              [ph, p](const std::vector<uint8_t> &sb) {
                return sigpop::byte_bits(
                    *ph, host::hash_ek(sigpop::ByteVec(
                             sb.begin(), sb.begin() + p.ek_bytes())));
              })
            .cache();

    // -------------------------------------------------- hashes (H)
    m = h.priv(Bit{}, "m", 8 * p.k);
    const auto keccak = keccak_batch(h, "keccak");
    const auto g = sponge(
        keccak, "g", SpongeSpec{72, 0x06},
        sponge_input(hek, m, salt_pub, constant_bytes({0})), 64, "sha3_512");
    const Bits gbits = Bits(g.out);
    if (mode == Message::kPublic) {
      key = h.pub(Bit{}, "key", 8 * kKeyBytes);
      assert_zero(gbits.slice(0, 8 * kKeyBytes) + Bits(key), "key");
    }
    const auto stream = shake256(
        keccak, "stream",
        sponge_input(Bits(gbits.slice(8 * kKeyBytes, 512))), p.stream_bytes());

    // -------------------------------------------------- the sampler (A)
    const auto rb = stream.out.to(A, "rand");  // Bit [96 w]
    const Expr<AF> rand32 =
        Expr<AF>(Expr<AF, Bit>(rb).reshape({W, 32}).from_digits(2));  // [W]
    auto aconst = [&](const std::vector<uint64_t> &v, Shape s) {
      std::vector<AE> c(v.size());
      for (size_t i = 0; i < v.size(); ++i) c[i] = af.of_scalar(v[i]);
      return A.constant(c, std::move(s));
    };
    std::vector<uint64_t> span(W), index(W);
    for (size_t t = 0; t < W; ++t) {
      index[t] = t % w;
      span[t] = n - index[t];
    }
    // The stream's 32-bit values, by vector, as integers.
    const auto word = [pa](const std::vector<AE> &bits, size_t t) {
      uint64_t r = 0;
      for (unsigned k = 0; k < 32; ++k)
        r |= uint64_t(bits[32 * t + k] == pa->one()) << k;
      return r;
    };
    // The positions of every vector: the sampler on the host.
    const auto positions = [p, word, w, W](const std::vector<AE> &bits,
                                           std::vector<uint64_t> *cand) {
      std::vector<uint64_t> pos(W);
      for (size_t vq = 0; vq < 3; ++vq) {
        for (size_t i = 0; i < w; ++i)
          pos[vq * w + i] = i + ((word(bits, vq * w + i) * (p.n - i)) >> 32);
        if (cand)
          for (size_t i = 0; i < w; ++i) (*cand)[vq * w + i] = pos[vq * w + i];
        for (size_t i = w - 1; i-- > 0;) {
          bool found = false;
          for (size_t j = i + 1; j < w; ++j)
            found = found || pos[vq * w + j] == pos[vq * w + i];
          if (found) pos[vq * w + i] = i;
        }
      }
      return pos;
    };
    const auto quot = A.priv(
        Subfield{}, "sample.quotient", Shape{W}, depends_on(rb),
        [pa, p, word, w, W](const std::vector<AE> &bits) {
          std::vector<AE> out(W);
          for (size_t t = 0; t < W; ++t)
            out[t] = pa->of_scalar((word(bits, t) * (p.n - t % w)) >> 32);
          return out;
        });
    const auto rem = A.priv(
        Subfield{}, "sample.remainder", Shape{W}, depends_on(rb),
        [pa, p, word, w, W](const std::vector<AE> &bits) {
          std::vector<AE> out(W);
          for (size_t t = 0; t < W; ++t)
            out[t] = pa->of_scalar((word(bits, t) * (p.n - t % w)) &
                                   0xffffffffull);
          return out;
        });
    assert_zero(rand32 * aconst(span, Shape{W}) -
                    Expr<AF>(quot) *
                        aconst(std::vector<uint64_t>(W, uint64_t{1} << 32),
                               Shape{W}) -
                    Expr<AF>(rem),
                "sample.product")
        .pin(Placement::kCircuit);
    assert_range(quot, Bound(1) << 16, "sample.quotient.range");
    assert_range(rem, Bound(1) << 32, "sample.remainder.range");
    const Expr<AF> cand = Expr<AF>(quot) + aconst(index, Shape{W});  // l

    const auto pos = A.priv(
        Subfield{}, "sample.pos", Shape{W}, depends_on(rb),
        [pa, positions, W](const std::vector<AE> &bits) {
          const auto ps = positions(bits, nullptr);
          std::vector<AE> out(W);
          for (size_t t = 0; t < W; ++t) out[t] = pa->of_scalar(ps[t]);
          return out;
        });
    // Whether a later position equals the candidate: D_i, the product over
    // j > i of l_i - pos_j, is zero exactly then (the factors are integers
    // of absolute value below 2^16, so one is zero modulo p only when it is
    // zero). found_i = [D_i = 0] by an inverse of D_i where it is not zero.
    std::vector<size_t> row_of(W * w), col_of(W * w);
    std::vector<uint64_t> later(W * w), earlier(W * w);
    for (size_t t = 0; t < W; ++t)
      for (size_t j = 0; j < w; ++j) {
        row_of[t * w + j] = t;
        col_of[t * w + j] = (t / w) * w + j;
        later[t * w + j] = j > t % w;
        earlier[t * w + j] = !(j > t % w);
      }
    // The factor l_i - pos_j for j > i, and 1 elsewhere.
    const Expr<AF> factors =
        (cand.reindex(row_of) - Expr<AF>(pos).reindex(col_of)) *
            aconst(later, Shape{W * w}) +
        aconst(earlier, Shape{W * w});
    const Expr<AF> clash = factors.reshape({W, w}).prod(1);  // D, [W]
    // D on the host, with its flag or its inverse.
    const auto clash_host = [pa, positions, w, W](const std::vector<AE> &bits,
                                                  bool want_inverse) {
      const AF &f = *pa;
      std::vector<uint64_t> cd(W);
      const auto ps = positions(bits, &cd);
      std::vector<AE> out(W);
      for (size_t t = 0; t < W; ++t) {
        AE d = f.one();
        for (size_t j = t % w + 1; j < w; ++j)
          f.mul(d, f.subf(f.of_scalar(cd[t]),
                          f.of_scalar(ps[(t / w) * w + j])));
        const bool zero = d == f.zero();
        if (want_inverse) {
          if (!zero) f.invert(d);
          out[t] = d;
        } else {
          out[t] = zero ? f.one() : f.zero();
        }
      }
      return out;
    };
    const auto found = A.priv(Bit{}, "sample.found", Shape{W}, depends_on(rb),
                              [clash_host](const std::vector<AE> &bits) {
                                return clash_host(bits, false);
                              });
    const auto inv = A.priv(Subfield{}, "sample.inverse", Shape{W},
                            depends_on(rb),
                            [clash_host](const std::vector<AE> &bits) {
                              return clash_host(bits, true);
                            });
    const Expr<AF> ff = Expr<AF>(found);
    assert_zero(clash * Expr<AF>(inv) -
                    (aconst(std::vector<uint64_t>(W, 1), Shape{W}) - ff),
                "sample.found.inv");
    assert_zero(clash * ff, "sample.found.zero");
    assert_zero(Expr<AF>(pos) - cand - ff * (aconst(index, Shape{W}) - cand),
                "sample.pos.def");
    const auto pb = A.priv(
        Bit{}, "sample.pos.bits", Shape{W, B}, depends_on(rb),
        [pa, positions, W, B](const std::vector<AE> &bits) {
          const auto ps = positions(bits, nullptr);
          std::vector<AE> out(W * B);
          for (size_t t = 0; t < W; ++t)
            for (size_t k = 0; k < B; ++k)
              out[t * B + k] = (ps[t] >> k) & 1 ? pa->one() : pa->zero();
          return out;
        });
    assert_zero(Expr<AF>(pos) - Expr<AF>(pb.from_digits(2)),
                "sample.pos.bits.def")
        .pin(Placement::kCircuit);
    const auto pb_h = pb.to(h, "pos.bits");  // Bit [W B] in H

    // ------------------------------------------ the dense vectors (H)
    r2 = h.priv(Bit{}, "r2", n);
    e = h.priv(Bit{}, "e", n);
    r1 = h.priv(Bit{}, "r1", n);
    qu = h.priv(Bit{}, "quotient.u", n);
    qv = h.priv(Bit{}, "quotient.v", n);
    trunc = h.priv(Bit{}, "truncated", ell);

    // The Reed-Solomon code word, bit by bit: linear in m over F_2.
    const size_t cb = 8 * p.n1, mb = 8 * p.k;
    std::vector<HE> rs_matrix(cb * mb, hf.zero());
    for (size_t j = 0; j < mb; ++j) {
      sigpop::ByteVec unit(p.k, 0);
      unit[j >> 3] = uint8_t(1u << (j & 7));
      const sigpop::ByteVec cw = host::rs_encode(p, unit);
      for (size_t i = 0; i < cb; ++i)
        if (host::bit(cw, i)) rs_matrix[i * mb + j] = hf.one();
    }
    const auto rs = h.priv(
        Bit{}, "rs.codeword", Shape{cb}, depends_on(m),
        [ph, p](const std::vector<HE> &mbits) {
          sigpop::ByteVec msg(p.k, 0);
          for (size_t i = 0; i < 8 * p.k; ++i)
            if (mbits[i] == ph->one()) msg[i >> 3] |= uint8_t(1u << (i & 7));
          return sigpop::byte_bits(*ph, host::rs_encode(p, msg));
        });
    std::vector<size_t> m_rep(cb * mb);
    for (size_t i = 0; i < m_rep.size(); ++i) m_rep[i] = i % mb;
    assert_zero(Val(rs) -
                    (Val(m).reindex(m_rep) *
                     h.constant(rs_matrix, Shape{cb * mb}))
                        .reshape({cb, mb})
                        .sum(1),
                "rs.codeword.def")
        .pin(Placement::kCircuit);

    // --------------------------------------------- the identities (H)
    const HE one = hf.one();
    auto challenge_powers = [&](const std::string &name, size_t top,
                                std::vector<Val> &sq) {
      const auto rho = h.challenge(name);
      sq.clear();
      sq.push_back(Val(rho));
      while ((size_t{1} << sq.size()) <= top)
        sq.push_back(sq.back() * sq.back());
      return powers(h, sq, top);
    };
    auto ones_h = [&](size_t count) {
      return h.constant(std::vector<HE>(count, one), Shape{count});
    };
    // rho^n from the squares.
    auto power_n = [&](const std::vector<Val> &sq) {
      Val out = h.constant(std::vector<HE>{one}, Shape{1});
      for (size_t k = 0; k < sq.size(); ++k)
        if ((n >> k) & 1) out = out * sq[k];
      return out;
    };
    // u: r1 + h r2 + u + Q_u (X^n + 1) = 0.
    {
      std::vector<Val> sq;
      const Val pw = challenge_powers("rho.u", n, sq);
      const Val xn1 = power_n(sq) + ones_h(1);
      const Val h_rho = (Val(h_pub) * pw).sum();
      const Val u_rho = (Val(u_pub) * pw).sum();
      assert_zero((Val(r1) * pw).sum() + h_rho * (Val(r2) * pw).sum() + u_rho +
                      xn1 * (Val(qu) * pw).sum(),
                  "identity.u");
    }
    // v: s r2 + e + v + Encode(m) + X^(n1 n2) t + Q_v (X^n + 1) = 0.
    {
      std::vector<Val> sq;
      const Val pw = challenge_powers("rho.v", n, sq);
      const Val xn1 = power_n(sq) + ones_h(1);
      const Val s_rho = (Val(s_pub) * pw).sum();
      const Val v_rho = (Val(v_pub) * pw.slice(0, nn)).sum();
      // Encode(m)(rho) = sum_{i,b} c[i][b] rho^(i n2) rep(rho) rm_b(rho):
      // rm_b the Reed-Muller word of the byte 1 << b, rep the sum of
      // rho^(128 c) over the copies.
      const size_t mult = p.n2 / 128;
      std::vector<HE> rm_bits(8 * 128, hf.zero());
      for (unsigned b = 0; b < 8; ++b) {
        uint8_t wd[16];
        host::rm_encode(uint8_t(1u << b), wd);
        for (size_t x = 0; x < 128; ++x)
          if ((wd[x >> 3] >> (x & 7)) & 1) rm_bits[b * 128 + x] = one;
      }
      std::vector<size_t> low(8 * 128);
      for (size_t i = 0; i < low.size(); ++i) low[i] = i % 128;
      const Val rm = (h.constant(rm_bits, Shape{8 * 128}) * pw.reindex(low))
                         .reshape({8, 128})
                         .sum(1);  // [8]
      std::vector<size_t> copies(mult), starts(p.n1 * 8), which(p.n1 * 8);
      for (size_t c = 0; c < mult; ++c) copies[c] = 128 * c;
      for (size_t i = 0; i < p.n1; ++i)
        for (size_t b = 0; b < 8; ++b) {
          starts[i * 8 + b] = i * p.n2;
          which[i * 8 + b] = b;
        }
      const Val rep = pw.reindex(copies).sum();  // [1]
      const Val weights = pw.reindex(starts) * rm.reindex(which) * rep;  // [cb]
      assert_zero(s_rho * (Val(r2) * pw).sum() + (Val(e) * pw).sum() + v_rho +
                      (Val(rs) * weights).sum() +
                      (Val(trunc) * pw.slice(nn, n)).sum() +
                      xn1 * (Val(qv) * pw).sum(),
                  "identity.v");
    }
    // The supports: x(rho) = sum_t rho^pos[t], rho^pos the product over k
    // of 1 + bit_k (rho^(2^k) + 1).
    {
      std::vector<Val> sq;
      const Val pw = challenge_powers("rho.p", n, sq);
      const Bits pbits = Bits(pb_h).reshape({W, B});
      Val prod = ones_h(W);
      for (size_t k = 0; k < B; ++k) {
        std::vector<size_t> rep_k(W, 0);
        const Val step = (sq[k] + ones_h(1)).reindex(rep_k);  // [W]
        prod = prod * (ones_h(W) + Val(pbits.slice(k, k + 1, 1).flat()) * step);
      }
      const Val sums = prod.reshape({3, w}).sum(1);  // r2, e, r1
      const Val lhs = (Val(r2) * pw).sum().concat((Val(e) * pw).sum())
                          .concat((Val(r1) * pw).sum());
      assert_zero(lhs - sums, "identity.support");
    }
  }

  Assignment statement(const sigpop::ByteVec &st,
                       const sigpop::ByteVec &k) const {
    Assignment a;
    a.set(stmt, st);
    if (mode == Message::kPublic) {
      if (k.size() != kKeyBytes)
        throw std::runtime_error("hqc: the shared key's length");
      a.set(key, sigpop::byte_bits(env.hf, k));
    }
    return a;
  }
  // The witness for the statement ST: PLAINTEXT is the message m, and K the
  // shared key the prover expects; a plaintext that does not encapsulate to
  // it is refused.
  Assignment witness_for(const sigpop::ByteVec &st, const sigpop::ByteVec &k,
                         const sigpop::ByteVec &plaintext) const {
    const Params &p = set;
    if (st.size() != p.statement_bytes() || plaintext.size() != p.k)
      throw std::runtime_error("hqc: statement or plaintext size");
    const sigpop::ByteVec ek(st.begin(), st.begin() + p.ek_bytes());
    const sigpop::ByteVec salt(st.end() - kSaltBytes, st.end());
    host::Trace t;
    try {
      t = host::encaps(p, ek, plaintext, salt);
    } catch (const std::invalid_argument &x) {
      throw std::runtime_error(x.what());
    }
    if (t.key != k)
      throw std::runtime_error("hqc: the plaintext gives another shared key");
    const HF &f = env.hf;
    auto bits = [&](const sigpop::ByteVec &v, size_t first, size_t count) {
      std::vector<HE> out(count);
      for (size_t i = 0; i < count; ++i)
        out[i] = host::bit(v, first + i) ? f.one() : f.zero();
      return out;
    };
    Assignment a;
    a.set(m, sigpop::byte_bits(f, plaintext));
    a.set(r2, bits(t.r2, 0, p.n));
    a.set(e, bits(t.e, 0, p.n));
    a.set(r1, bits(t.r1, 0, p.n));
    a.set(qu, bits(t.q_u, 0, p.n));
    a.set(qv, bits(t.q_v, 0, p.n));
    a.set(trunc, bits(t.w, p.n1n2(), p.n - p.n1n2()));
    return a;
  }
};

}  // namespace proofs::gordiehowe::examples::hqc

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_HQC_HQC_H_
