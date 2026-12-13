// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: possession of a FAEST v3 signature (round-3 specification,
// Figure 8.3; the verifier of faest_host.h), in one binary domain H.
//
// Everything in the signature is private, the last challenge chall_3 and
// so the hidden indices Delta_i included, and the system's shape does not
// depend on them. The system replays the verifier:
//
// The ciphers. AES-128 runs bit-sliced on committed bits
// (sigpop/aes_lanes.h): every S-box is a circuit of 34 AND gates whose
// products are committed bits of the Keccak batch, a key per lane, in
// groups of 256 keys (the internal nodes, then the leaves), each key's
// schedule and its blocks on the same lanes. The cipher's outputs are AES
// of whatever bits it reads, so no hypothesis on the keys is needed. The
// tree, the commitments and ConvertToVOLE are predicates on bits in that
// batch, of degree at most 2. (The first version ran the ciphers on
// GF(2^16) cells, aes_keys.h, which is kept as the measured alternative.)
//
// The tree. Every node key k_a, a < 2 L - 1, is 128 committed bits, and so
// is a mark bit S_a. The marks of the leaves are one-hot per vector at
// BAVC.PosInTree(i, Delta_i) (a product of the index's bit comparisons),
// and S_a = S_{2a+1} | S_{2a+2} above them. The PRG runs at every internal
// node and
//
//   (1 + S_a) ((k_{2a+1}, k_{2a+2}) + PRG(k_a, iv, a)) = 0
//
// bit by bit: below an unmarked node the keys are the PRG's, and the
// children of a marked node are free. The free keys of unmarked children are the nodes
// that decom_I opens; the reference reads them in a fixed order and
// rejects when it needs more than T_open (unused slots must be zero). The
// opened nodes are the unmarked children of marked nodes, one for each
// internal node whose two children's marks differ, so the system counts
// those nodes and bounds the count by T_open; the byte layout of decom_I is
// not modelled, since any free key can be written into its slot.
//
// The leaves. Every leaf runs its PRG calls (the commitment's and the seed
// expansion's) under its key; the value hashed into h_i is a committed
// byte string that equals the leaf's commitment when the leaf is unmarked
// and the signature's com_i when it is marked. FAEST-EM's commitment is
// the PRG's output and its seed the key. FAEST's seed is the PRG's first
// block, under which a second cipher expands it, and its commitment is the
// leaf hash sd u + x_1 in GF(2^384) for the private u = H0(iv): the system
// commits sd, x_1 and the quotient of the reduction as bits and checks the
// polynomial identity over GF(2) at a challenge drawn after the commitment
// (leaf_hash), the system's only challenge and only value of a later
// phase.
//
// ConvertToVOLE. With r_j the expansion of leaf j of vector i (at the
// hidden leaf, of a free key), the verifier's column b of vector i is the
// sum of the r_j with bit b of j different from bit b of Delta_i:
//
//   q_{i,b} = O_{i,b} + delta_{i,b} U_i,
//
// O_{i,b} the sum over the j with bit b set and U_i the sum over all j.
// The hidden leaf's r is in U_i, and in O_{i,b} exactly when delta_{i,b} =
// 1, so it cancels. The expansions are committed bits (cipher outputs have
// complements, which only the bit batch reads), O and U are committed sums
// of them, and the corrected columns are committed bits with q + O + delta
// (U + c_i) = 0.
//
// The rest is the verifier's arithmetic in GF(2^128), embedded in the
// domain's field (faest_field.h): the CRT lift of the rows and of Delta,
// the masks' shares (H5 of each gate's label), the VOLE hash, D, the
// QuickSilver constraints of the one-way function and the ZK hash, each
// Horner chain a committed vector with one equality per step. The four
// hashes of the Fiat-Shamir chain and H1, H4, H5 run in the Keccak batch.
// The recomputed chall_3 equals the committed one, and its top w_grind
// bits are zero.
//
// With a public message mu = H2_0(pk || msg) is a public computation; with
// a hidden message of private length (at most MAX bytes) it is a sponge
// call on the buffer pk || msg || 08, whose last byte the system checks.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_FAEST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_FAEST_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/faest/faest_field.h"
#include "gordiehowe/examples/faest/faest_host.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/aes_lanes.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/arith.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/message.h"
#include "gordiehowe/lib/table.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::faest {

using sigpop::Message;

// The proof of possession at the parameter set P of the proof system, for
// the FAEST parameters SET, with the message public (exactly MSG_BYTES
// bytes) or hidden (at most MSG_BYTES bytes).
template <class P>
struct Pop {
  using F = typename P::HashField;
  using E = typename F::Elt;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<F, Bit>;
  using Val = Expr<F, Field>;
  using BitRef = Ref<F, Bit, Committed>;
  using FieldRef = Ref<F, Field, Committed>;
  using Gf = host::Gf;

  Params set;
  Message mode;
  size_t msg_bytes;
  size_t open_bound;  // T_open, or a test's smaller bound
  HashEnv<P> env;
  sigpop::Embedding<F> k256;
  Lift<F> lift;
  Sys sys;

  // The leaves: tree leaf a is position leaf_j[a] of vector leaf_i[a].
  std::vector<unsigned> leaf_i, leaf_j;
  // The PRG's tweaks, in the order of the upper-word sums.
  std::vector<uint32_t> tweaks;
  size_t counters = 0;     // the lower-word sums: counters 0 .. counters-1
  size_t exp_blocks = 0;   // the seed expansion's blocks
  size_t buffer_bytes = 0;  // hidden messages: the sponge's buffer
  size_t count_bits = 0;

  Ref<F, Bytes, Public> pk;
  Ref<F, Bytes, Public> msg;  // public messages
  BitRef x, flags;            // hidden messages
  BitRef delta, c, cmult, utilde, dw, a, coms, ivpre, ctr;  // the signature
  BitRef nk;                  // the node keys, [2 L - 1, 128]
  BitRef mark, count;
  BitRef quotient;            // FAEST: the leaf hashes' quotients, [L, 127]
  BitRef hin;                 // the hashed leaf commitments, [L, bytes, 8]
  BitRef qb;                  // Q's columns, [n_delta, bytes, 8]
  BitRef label, gamma;
  FieldRef horner_vole, horner_zk;
  BitRef dbits, a0;

  // The tweak indices: node a's expansion, vector i's leaf commitments and
  // vector i's seed expansion.
  size_t tweak_node(size_t node) const { return node; }
  size_t tweak_com(size_t i) const { return set.L() - 1 + i; }
  size_t tweak_exp(size_t i) const { return set.L() - 1 + set.tau + i; }

  // The lifted values of N elements of GF(2^128) given as 128 N bits.
  Val elements(const Bits &bits, size_t n) const {
    return bits.reshape({n, 128}).from_digits(lift.root);
  }
  E lifted(const Gf &v) const { return lift(env.hf, v); }
  std::vector<E> lifted(const std::vector<Gf> &v) const {
    std::vector<E> out;
    for (const Gf &g : v) out.push_back(lifted(g));
    return out;
  }

  // The verifier's side of the QuickSilver constraints (host::Owf on
  // expressions): a committed bit is its key in the embedded GF(2^128), and
  // D holds the powers of Delta.
  struct Zk {
    const Pop &pop;
    Domain<F> &h;
    std::array<Val, 8> d;  // d[j] = Delta^j, j >= 1
    std::array<std::vector<E>, 8> conj;  // conjugate j's coefficients
    std::array<E, 9> zeta;
    E alpha;

    Zk(const Pop &p, Domain<F> &dom, const std::array<Val, 8> &dp)
        : pop(p), h(dom), d(dp) {
      const F &f = pop.env.hf;
      // Conjugate j of a byte: ByteCombine of SquareBits^j of its bits.
      std::array<uint8_t, 8> m{};
      for (unsigned i = 0; i < 8; ++i) m[i] = uint8_t(1u << i);  // rows
      for (unsigned j = 0; j < 8; ++j) {
        conj[j].assign(8, f.zero());
        for (unsigned i = 0; i < 8; ++i) {
          Gf g;
          for (unsigned k = 0; k < 8; ++k)
            if ((m[k] >> i) & 1) g = g + host::kAlphaPow[k];
          conj[j][i] = pop.lifted(g);
        }
        std::array<uint8_t, 8> next{};
        for (unsigned k = 0; k < 8; ++k)
          for (unsigned q = 0; q < 8; ++q)
            if ((host::kSquare[k] >> q) & 1) next[k] ^= m[q];
        m = next;
      }
      for (unsigned i = 0; i < 9; ++i)
        zeta[i] = pop.lifted(host::byte_combine(host::kChi[i]));
      alpha = pop.lifted(host::kAlpha);
    }
    // Conjugate J of each byte of the bits' keys B ([n, 8]): [n].
    Val conjugate(const Val &b, unsigned j) const {
      return (b * h.constant(conj[j], Shape{8})).sum(1);
    }
    // ZK.SBoxEval: the S-boxes' outputs at degree 7 from the inputs' bits
    // ([16, 8]).
    Val sbox(const Val &bits) const {
      std::array<Val, 8> c;
      for (unsigned j = 0; j < 8; ++j) c[j] = conjugate(bits, j);
      Val p1[4], f1[4], p2[2], f2[2];
      for (unsigned i = 0; i < 4; ++i) {
        p1[i] = c[2 * i] * c[2 * i + 1];
        f1[i] = zeta[2 * i] * c[2 * i + 1] + zeta[2 * i + 1] * c[2 * i];
      }
      for (unsigned i = 0; i < 2; ++i) {
        p2[i] = p1[2 * i] * p1[2 * i + 1];
        f2[i] = f1[2 * i] * p1[2 * i + 1] + f1[2 * i + 1] * p1[2 * i];
      }
      return f2[0] * p2[1] + f2[1] * p2[0] + zeta[8] * d[7];
    }
    // ZK.InverseAffine on the bytes' bits X ([n, 8]).
    Val inverse_affine(const Val &x) const {
      const F &f = pop.env.hf;
      std::vector<E> c(8, f.zero());
      c[0] = c[2] = f.one();
      return x.rotate(1, 1) + x.rotate(3, 1) + x.rotate(6, 1) +
             h.constant(c, Shape{8}) * d[1];
    }
    // ZK.InverseSBoxEval: the S-boxes' inputs at degree 7 from the outputs'
    // bits ([16, 8]).
    Val inverse_sbox(const Val &bits) const {
      const Val s = inverse_affine(bits);
      Val lo = conjugate(s, 1) * conjugate(s, 2);
      Val mid = conjugate(s, 3) * conjugate(s, 4);
      Val hi = conjugate(s, 5) * conjugate(s, 6);
      return (lo * mid) * (hi * conjugate(s, 7));
    }
    // FAEST.KeyExpCstrnts for AES-128: the round keys' bits' keys ([11,
    // 128]) from the witness's first 448 keys W, and the 80 constraints of
    // the schedule's S-boxes.
    std::pair<Val, Val> key_expansion(const Val &w) const {
      const F &f = pop.env.hf;
      // Each round-key bit is a sum of witness bits: a word that follows a
      // SubWord is committed, the others are w_j = w_{j-4} + w_{j-1}.
      std::vector<std::vector<size_t>> terms(11 * 128);
      for (size_t i = 0; i < 128; ++i) terms[i] = {i};
      for (size_t j = 4; j < 44; ++j)
        for (size_t i = 0; i < 32; ++i) {
          auto &out = terms[32 * j + i];
          if (j % 4 == 0) {
            out = {128 + 32 * (j / 4 - 1) + i};
            continue;
          }
          const auto &x = terms[32 * (j - 4) + i], &y = terms[32 * (j - 1) + i];
          std::set_symmetric_difference(x.begin(), x.end(), y.begin(), y.end(),
                                        std::back_inserter(out));
        }
      size_t width = 0;
      for (const auto &t : terms) width = std::max(width, t.size());
      std::vector<size_t> idx(terms.size() * width, 448);
      for (size_t k = 0; k < terms.size(); ++k)
        std::copy(terms[k].begin(), terms[k].end(), idx.begin() + k * width);
      const Val wide = w.concat(h.constant(std::vector<E>{f.zero()}, Shape{1}));
      const Val k = wide.reindex(idx).reshape({11 * 128, width}).sum(1);
      // KeyExpBkwd: S-box j's output is its committed byte less the key
      // byte and the round constant that the schedule added.
      std::vector<size_t> kin(320), kout(320);
      std::vector<E> rc(320, f.zero());
      uint8_t rcon = 1;
      for (size_t j = 0; j < 40; ++j) {
        for (size_t i = 0; i < 8; ++i) {
          kin[8 * j + i] = 128 * (j / 4) + 8 * (j % 4) + i;
          kout[8 * j + i] = 128 * (j / 4) + 96 + 8 * ((j % 4 + 1) % 4) + i;
          if (j % 4 == 0 && ((rcon >> i) & 1)) rc[8 * j + i] = f.one();
        }
        if (j % 4 == 3) rcon = sigpop::aes::xtime(rcon);
      }
      const Val flat = inverse_affine(w.slice(128, 448).reshape({40, 8}) +
                                      k.reindex(kin).reshape({40, 8}) +
                                      h.constant(rc, Shape{40, 8}) * d[1]);
      const Val kb = k.reindex(kout).reshape({40, 8});
      const Val kh = conjugate(kb, 0), wh = conjugate(flat, 0);
      const Val one = (conjugate(kb, 1) * wh + d[1] * kh) * d[5];
      const Val two = (kh * conjugate(flat, 1) + d[1] * wh) * d[5];
      return {k.reshape({11, 128}),
              one.reshape({40, 1}).concat(two.reshape({40, 1}), 1).reshape({80})};
    }
    // The 80 constraints of one encryption, from the keys of the bits of
    // its input IN ([128]), its output OUT ([128]), its witness W ([512])
    // and the round keys RK ([11, 128]).
    Val encryption(const Val &in, const Val &out, const Val &w,
                   const Val &rk) const {
      std::vector<size_t> rows, inv_rows;
      for (unsigned col = 0; col < 4; ++col)
        for (unsigned r = 0; r < 4; ++r) {
          rows.push_back(4 * ((col + r) % 4) + r);
          inv_rows.push_back(4 * ((col + 4 - r) % 4) + r);
        }
      // BitwiseMixColumns's multiplication by alpha on a byte's bits: b_0 =
      // a_7, b_1 = a_0 + a_7, b_2 = a_1, b_3 = a_2 + a_7, b_4 = a_3 + a_7,
      // b_5 = a_4, b_6 = a_5, b_7 = a_6.
      const std::vector<size_t> shift{7, 0, 1, 2, 3, 4, 5, 6};
      const std::vector<size_t> carry{8, 7, 8, 7, 7, 8, 8, 8};  // 8: none
      Val state = in + rk.at(0, 0);
      Val all;
      for (unsigned r = 0; r < kRounds / 2; ++r) {
        const Val p = sbox(state.reshape({16, 8})).reindex(rows).reshape({4, 4});
        const Val mixed = alpha * (p + p.rotate(-1, 1)) + p.rotate(-1, 1) +
                          p.rotate(-2, 1) + p.rotate(-3, 1);
        // AddRoundKeyBytes: the key's bytes combined, at degree 7.
        const Val fwd =
            mixed.reshape({16}) +
            conjugate(rk.at(0, 2 * r + 1).reshape({16, 8}), 0) * d[6];
        const Val tilde = r == kRounds / 2 - 1
                              ? Val(out + rk.at(0, kRounds))
                              : Val(w.slice(128 * r, 128 * (r + 1)));
        const Val back = inverse_sbox(
            tilde.reshape({16, 8}).reindex(inv_rows, 0));
        const Val z = back + fwd;
        all = r == 0 ? z : Val(all.concat(z));
        if (r == kRounds / 2 - 1) break;
        const Val ab = tilde.reshape({4, 4, 8});  // column, row, bit
        const Val wide = ab.concat(
            h.constant(std::vector<E>(16, pop.env.hf.zero()), Shape{4, 4, 1}),
            2);
        const Val bb = ab.reindex(shift, 2) + wide.reindex(carry, 2);
        const Val sum = ab.sum(1).reshape({4, 1, 8});
        const Val next = ab + sum + bb + bb.rotate(-1, 1);
        state = next.reshape({128}) + rk.at(0, 2 * r + 2);
      }
      return all;
    }
  };

  // FAEST.LeafHash at every unmarked leaf: with sd || x_1 the four blocks
  // under the leaf's key (BUF, committed bits, [L, 512]), u = H0(iv) and h
  // the hashed commitment,
  //
  //   sd(X) u(X) + x_1(X) + h(X) = q(X) (X^384 + X^12 + X^3 + X^2 + 1)
  //
  // over GF(2), for a committed quotient q of 127 bits: h has 384 bits, so
  // the identity says h = sd u + x_1 in GF(2^384). The identity has degree
  // at most 510 and is checked at a challenge rho drawn after every value
  // in it is committed: a leaf whose identity fails passes for at most 510
  // values of rho. The coefficients are powers of rho, public values. The
  // compiler may draw rho a second time to meet its round target (the
  // amplifier).
  void leaf_hash(Domain<F> &h, const lib::keccak::SpongeBatch<F> &keccak,
                 const Bits &iv, const Bits &mk_leaf, const Bits &buf) {
    using namespace lib::keccak;
    const size_t L = set.L();
    const auto uh =
        shake128(keccak, "uhash", sponge_input(iv, constant_bytes({0})), 48);
    quotient = h.priv(Bit{}, "leaf.quotient", Shape{L, 127});
    const Val sdb = Val(buf.slice(0, 128, 1)), xb = Val(buf.slice(128, 512, 1));
    const Val qb = Val(Bits(quotient));
    const Val hb = Val(Bits(hin).reshape({L, 384})), ub = Val(Bits(uh.out));
    const Val open = Val(~mk_leaf);
    const Scope sc = sys.root();
    Domain<F> *const dom = &h;
    const auto copy = [sc, dom, sdb, xb, qb, hb, ub, open](
                          const std::string &nm) {
      Domain<F> &h = *dom;
      const auto rho = sc[h].challenge(nm + ".rho");
      sc.note("charge", "faest.leaf_hash", ChallengeCharge{rho, Bound(510)});
      lib::table::GammaPowers<F> powers(h, rho);
      const Val pw = powers.range(511);
      const Val sd = (sdb * pw.slice(0, 128)).sum(1);
      const Val x1 = (xb * pw.slice(0, 384)).sum(1);
      const Val u = (ub * pw.slice(0, 384)).sum();
      const Val cm = (hb * pw.slice(0, 384)).sum(1);
      const Val q = (qb * pw.slice(0, 127)).sum(1);
      const Val modulus =
          pw.reindex(std::vector<size_t>{384, 12, 3, 2, 0}).sum();
      assert_zero(open * (sd * u + x1 + cm + q * modulus), sc.name(nm));
      return rho.id;
    };
    const size_t first = h.predicates().size();
    const size_t id = copy("leaf.hash");
    sys.amplifier(sc.scoped("leaf.hash"), {id},
                  {h.index, first, h.predicates().size()},
                  [copy](unsigned c) {
                    return std::vector<size_t>{
                        copy("leaf.hash#" + std::to_string(c))};
                  });
  }

  Pop(const Params &params, Message message, size_t bytes,
      size_t max_opened = 0)
      : set(params),
        mode(message),
        msg_bytes(bytes),
        open_bound(max_opened == 0 ? params.t_open : max_opened),
        k256(env.hf, sigpop::kGF256),
        lift(env.hf),
        sys(std::string("gh-sigpop-") + params.name + "-" +
            sigpop::message_name(message) + "-v1") {
    using namespace lib::keccak;
    const F &f = env.hf;
    const F *pf = &f;
    const Params p = set;
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    const size_t tau = p.tau, L = p.L(), nd = p.n_delta(), ell = p.ell();
    const size_t nb = p.ell_hat_bytes(), cb = p.com_bytes();
    const E root8 = k256.root;
    const Placement circuit = Placement::kCircuit;
    auto zeros = [&](Shape s) {
      return Val(h.constant(std::vector<E>(s.size(), f.zero()), s));
    };
    auto scalar = [&](const E &v) {
      return Val(h.constant(std::vector<E>{v}, Shape{1}));
    };
    // The byte values of bits [..., 8].
    auto bytes_of = [&](const Bits &b) { return Val(b.from_digits(root8)); };

    leaf_i.resize(L);
    leaf_j.resize(L);
    for (unsigned i = 0; i < tau; ++i)
      for (unsigned j = 0; j < p.leaves(i); ++j) {
        const size_t at = p.pos_in_tree(i, j) - (L - 1);
        leaf_i[at] = i;
        leaf_j[at] = j;
      }
    for (uint32_t n = 0; n + 1 < L; ++n) tweaks.push_back(n);
    for (uint32_t i = 0; i < tau; ++i) tweaks.push_back(uint32_t(L - 1 + i));
    for (uint32_t i = 0; i < tau; ++i) tweaks.push_back(0x80000000u + i);
    exp_blocks = (nb + 15) / 16;
    counters = std::max<size_t>(exp_blocks, 4);

    // ---------------------------------------------------- the statement
    pk = h.pub_bytes("pk", p.pk_bytes());
    const auto pkb = h.pub(Bit{}, "pk.bits", 8 * p.pk_bytes(), depends_on(pk),
                           computes("bits", {p.pk_bytes()}),
                           [pf](const std::vector<uint8_t> &kb) {
                             return sigpop::byte_bits(*pf, kb);
                           });
    // FAEST-EM's round keys are the expansion of the key's first half.
    Ref<F, Bit, Public> rkb;
    if (p.em)
      rkb = h.pub(Bit{}, "pk.round_keys", Shape{11, 128}, depends_on(pk),
                  computes("aes128-expand", {16}),
                  [pf](const std::vector<uint8_t> &kb) {
                    Block key;
                    std::copy(kb.begin(), kb.begin() + 16, key.begin());
                    sigpop::ByteVec all;
                    for (const Block &b : sigpop::aes::expand(key))
                      all.insert(all.end(), b.begin(), b.end());
                    return sigpop::byte_bits(*pf, all);
                  });

    // ---------------------------------------------------- the signature
    static_assert(kGates % 8 == 0, "c_mult's rows have no padding bits");
    delta = h.priv(Bit{}, "sig.chall3", nd);
    c = h.priv(Bit{}, "sig.c", Shape{tau - 1, ell});
    cmult = h.priv(Bit{}, "sig.cmult", Shape{kMasks, kGates});
    utilde = h.priv(Bit{}, "sig.utilde", Shape{4, 128});
    dw = h.priv(Bit{}, "sig.d", ell);
    a = h.priv(Bit{}, "sig.a", Shape{kDzk - 1, 128});
    coms = h.priv(Bit{}, "sig.com", Shape{tau, cb, 8});
    ivpre = h.priv(Bit{}, "sig.ivpre", 128);
    ctr = h.priv(Bit{}, "sig.ctr", 32);
    const Bits dl = Bits(delta);

    // ------------------------------------------------------- mu and iv
    const auto keccak = keccak_batch(h, "keccak");
    Bits mu;
    if (mode == Message::kPublic) {
      msg = h.pub_bytes("msg", msg_bytes);
      mu = h.pub(Bit{}, "mu", 256, depends_on(pk, msg),
                 computes("faest-mu", {32}),
                 [pf](const std::vector<uint8_t> &kb,
                      const std::vector<uint8_t> &mb) {
                   sigpop::ByteVec m = kb;
                   m.insert(m.end(), mb.begin(), mb.end());
                   return sigpop::byte_bits(*pf, host::hash(std::move(m), 8, 32));
                 });
    } else {
      // The buffer pk || msg || 08 of private length 33 + |msg|, then the
      // sponge's padding.
      const size_t rate = kShake128.rate, head = p.pk_bytes();
      const size_t longest = head + msg_bytes + 1;
      buffer_bytes = rate * (longest / rate + 1);
      x = h.priv(Bit{}, "msg", 8 * (buffer_bytes - head));
      flags = h.priv(Bit{}, "msg.in_message", buffer_bytes);
      mu = sponge_varlen(keccak, "mu", kShake128,
                         sponge_input(Bits(pkb), x), flags, 32, head + 1,
                         longest);
      // The last byte of the hashed string is the domain byte 08: the flags
      // f_i = [i < length] are monotone, so f_i + f_{i+1} marks it.
      const size_t n = buffer_bytes - head;
      const Bits fl = Bits(flags);
      const Bits last = fl.slice(head, buffer_bytes - 1) +
                        fl.slice(head + 1, buffer_bytes);
      const Val body = bytes_of(Bits(x).reshape({n, 8})).slice(0, n - 1);
      assert_zero(Val(last) * (body + scalar(k256.embed[8])), "mu.domain")
          .pin(circuit);
    }
    const auto ivh = shake128(keccak, "iv",
                              sponge_input(ivpre, mu, constant_bytes({4})), 16);
    const Bits iv = Bits(ivh.out);

    // ------------------------------------------------ the PRG's inputs
    // Counter j's lower word iv_0 + j and tweak t's upper word iv_3 + t,
    // modulo 2^32, as committed sums.
    auto words = [&](const std::vector<uint32_t> &v) {
      std::vector<uint64_t> bits;
      for (uint32_t w : v)
        for (unsigned t = 0; t < 32; ++t) bits.push_back((w >> t) & 1);
      return Bits(h.constant(Bit{}, bits, Shape{v.size(), 32}));
    };
    auto repeat = [&](const Bits &w, size_t n) {
      std::vector<size_t> idx(n * w.size());
      for (size_t i = 0; i < idx.size(); ++i) idx[i] = i % w.size();
      return Bits(w.reindex(idx).reshape({n, w.size()}));
    };
    std::vector<uint32_t> ctrs;
    for (uint32_t j = 0; j < counters; ++j) ctrs.push_back(j);
    const auto lo = lib::arith::add(repeat(iv.slice(0, 32), counters),
                                    words(ctrs), "prg.counter");
    const auto hi = lib::arith::add(repeat(iv.slice(96, 128), tweaks.size()),
                                    words(tweaks), "prg.tweak");
    // The bits a block reads: bytes 4..11 of iv, the counters' lower words
    // and the tweaks' upper words.
    const Bits pool =
        iv.slice(32, 96).concat(Bits(lo).flat()).concat(Bits(hi).flat());

    // The ciphers run bit-sliced (sigpop/aes_lanes.h), a key per lane: a
    // value in lanes is Bit [bytes, 8, K] with lane k on the last axis.
    using Lanes = sigpop::AesLanes<F>;
    // Bits FIRST .. FIRST + 8 BYTES - 1 of row ROW[k] of X (rows of STRIDE
    // bits) in lane k.
    auto in_lanes = [](const Bits &x, size_t stride,
                       const std::vector<size_t> &row, size_t first,
                       size_t bytes) {
      const size_t K = row.size();
      std::vector<size_t> idx(8 * bytes * K);
      for (size_t q = 0; q < 8 * bytes; ++q)
        for (size_t k = 0; k < K; ++k)
          idx[q * K + k] = row[k] * stride + first + q;
      return Bits(x.flat().reindex(idx).reshape({bytes, 8, K}));
    };
    // The PRG's input block COUNTER of tweak TWEAK[k] (an index into
    // tweaks) in lane k.
    auto plain = [&](const std::vector<size_t> &tweak, size_t counter) {
      const size_t K = tweak.size();
      std::vector<size_t> idx(128 * K);
      for (size_t q = 0; q < 128; ++q)
        for (size_t k = 0; k < K; ++k)
          idx[q * K + k] = q < 32   ? 64 + 32 * counter + q
                           : q < 96 ? q - 32
                                    : 64 + 32 * counters + 32 * tweak[k] +
                                          (q - 96);
      return Bits(pool.reindex(idx).reshape({16, 8, K}));
    };
    // The bit of row ROW[k] of the bits X in every one of BYTES bytes' bits
    // of lane k.
    auto spread = [](const Bits &x, const std::vector<size_t> &row,
                     size_t bytes) {
      const size_t K = row.size();
      std::vector<size_t> idx(8 * bytes * K);
      for (size_t q = 0; q < 8 * bytes; ++q)
        for (size_t k = 0; k < K; ++k) idx[q * K + k] = row[k];
      return Bits(x.flat().reindex(idx).reshape({bytes, 8, K}));
    };
    // The lanes of the groups of N keys: group g holds the keys kGroup g
    // .. , its width a multiple of 64 whose lanes past the last key repeat
    // it.
    constexpr size_t kGroup = 256;
    auto groups = [&](size_t n) {
      std::vector<std::vector<size_t>> out;
      for (size_t at = 0; at < n; at += kGroup) {
        const size_t width = 64 * ((std::min(kGroup, n - at) + 63) / 64);
        out.emplace_back(width);
        for (size_t k = 0; k < width; ++k)
          out.back()[k] = std::min(at + k, n - 1);
      }
      return out;
    };

    // ---------------------------------------------------------- marks
    mark = h.priv(Bit{}, "tree.mark", 2 * L - 1);
    const Bits mk = Bits(mark);
    const Bits mk_leaf = mk.slice(L - 1, 2 * L - 1);
    {
      // Leaf a of vector i at position j: every bit of j equals Delta_i's
      // (a vector of fewer bits than d_0 pads with ones).
      const size_t d0 = p.d0();
      std::vector<size_t> idx(L * d0, nd);
      std::vector<uint64_t> flip(L * d0, 1);
      for (size_t at = 0; at < L; ++at)
        for (unsigned b = 0; b < p.depth(leaf_i[at]); ++b) {
          idx[at * d0 + b] = p.start(leaf_i[at]) + b;
          flip[at * d0 + b] = 1 ^ ((leaf_j[at] >> b) & 1);
        }
      const Bits wide = dl.concat(h.constant(Bit{}, std::vector<uint64_t>{0}));
      const Bits eq = wide.reindex(idx).reshape({L, d0}) +
                      h.constant(Bit{}, flip, Shape{L, d0});
      assert_zero(mk_leaf + eq.all(1), "tree.mark.leaves");
      std::vector<size_t> left(L - 1), right(L - 1);
      for (size_t n = 0; n + 1 < L; ++n) {
        left[n] = 2 * n + 1;
        right[n] = 2 * n + 2;
      }
      const Bits ml = mk.reindex(left), mr = mk.reindex(right);
      assert_zero(mk.slice(0, L - 1) + ml + mr + (ml & mr), "tree.mark.nodes");
      // The opened nodes: one per internal node whose children's marks
      // differ. With g of multiplicative order above 2^(w+1), the product of
      // g^[differ] is g^count, which equals g^n for a committed w-bit n only
      // when n is the count; n is at most T_open.
      while ((size_t{1} << count_bits) < L) ++count_bits;
      const E g = lib::arith::sum_generator(
          f, static_cast<unsigned __int128>(1) << (count_bits + 1));
      count = h.priv(Bit{}, "tree.opened", count_bits);
      std::vector<E> gp(count_bits);
      gp[0] = g;
      for (size_t i = 1; i < count_bits; ++i) gp[i] = f.mulf(gp[i - 1], gp[i - 1]);
      const Bits differ = ml + mr;
      assert_zero(Val(differ.mux(h.constant(std::vector<E>(L - 1, g),
                                            Shape{L - 1}),
                                 f.one()))
                          .prod() -
                      Val(Bits(count).mux(h.constant(gp, Shape{count_bits}),
                                          f.one()))
                          .prod(),
                  "tree.opened.count")
          .pin(circuit);
      assert_true(lib::arith::below_constant(
                      count, std::vector<uint64_t>{open_bound + 1}),
                  "tree.opened.bound");
    }

    // ------------------------------------------------------- the tree
    nk = h.priv(Bit{}, "tree.key", Shape{2 * L - 1, 128});
    const Bits keys = Bits(nk);
    {
      size_t g = 0;
      for (const auto &node : groups(L - 1)) {
        const std::string nm = "tree.g" + std::to_string(g++);
        const size_t K = node.size();
        const auto rk = Lanes::schedule(h, nm, in_lanes(keys, 128, node, 0, 16));
        std::vector<size_t> tw(K), left(K), right(K);
        for (size_t k = 0; k < K; ++k) {
          tw[k] = tweak_node(node[k]);
          left[k] = 2 * node[k] + 1;
          right[k] = 2 * node[k] + 2;
        }
        const Bits out =
            Lanes::encrypt(h, nm + ".b0", rk, plain(tw, 0))
                .concat(Lanes::encrypt(h, nm + ".b1", rk, plain(tw, 1)), 0);
        // Node n's children are nodes 2 n + 1 and 2 n + 2.
        const Bits kids = in_lanes(keys, 128, left, 0, 16)
                              .concat(in_lanes(keys, 128, right, 0, 16), 0);
        assert_zero(Bits(~spread(mk, node, 32)) & (kids + out),
                    nm + ".expand");
      }
    }

    // ----------------------------------------------------- the leaves
    // Per leaf: the commitment hashed (the leaf's own when unmarked, the
    // signature's com_i when marked) and the seed expansion's bytes, which
    // are committed (ConvertToVOLE sums them). FAEST-EM's leaf key runs the
    // commitment's two blocks and the expansion. FAEST's runs four blocks,
    // the seed and the leaf hash's x_1, which are committed; the seed keys
    // a second cipher for the expansion.
    hin = h.priv(Bit{}, "leaf.com", Shape{L, cb, 8});
    std::vector<Bits> streams;  // per group, [nb, 8, K]
    std::vector<Bits> bufs;     // FAEST, per group: sd || x_1, [64, 8, K]
    const auto leaf_groups = groups(L);
    {
      size_t g = 0;
      for (const auto &at : leaf_groups) {
        const std::string nm = "leaf.g" + std::to_string(g++);
        const size_t K = at.size();
        std::vector<size_t> node(K), of(K), tc(K), tx(K);
        for (size_t k = 0; k < K; ++k) {
          node[k] = L - 1 + at[k];
          of[k] = leaf_i[at[k]];
          tc[k] = tweak_com(of[k]);
          tx[k] = tweak_exp(of[k]);
        }
        auto blocks = [&](const std::string &name,
                          const std::array<Bits, 11> &rk,
                          const std::vector<size_t> &tw, size_t count) {
          Bits out;
          for (size_t j = 0; j < count; ++j) {
            const Bits ct = Lanes::encrypt(h, name + std::to_string(j), rk,
                                           plain(tw, j));
            out = j == 0 ? ct : Bits(out.concat(ct, 0));
          }
          return out;
        };
        const auto rk = Lanes::schedule(h, nm, in_lanes(keys, 128, node, 0, 16));
        const Bits own = blocks(nm + ".c", rk, tc, p.em ? 2 : 4);
        const Bits hl = in_lanes(Bits(hin), 8 * cb, at, 0, cb);
        const Bits ml = spread(mk, node, cb);
        assert_zero(ml & (hl + in_lanes(Bits(coms), 8 * cb, of, 0, cb)),
                    nm + ".com.hidden");
        Bits stream;
        if (p.em) {
          assert_zero(Bits(~ml) & (hl + own), nm + ".com.own");
          stream = blocks(nm + ".x", rk, tx, exp_blocks);
        } else {
          const Bits buf = Bits(h.priv(nm + ".buf", own, Placement::kBatch));
          bufs.push_back(buf);
          const auto rks =
              Lanes::schedule(h, nm + ".seed", Bits(buf.slice(0, 16, 0)));
          stream = blocks(nm + ".seed.x", rks, tx, exp_blocks);
        }
        streams.push_back(Bits(h.priv(nm + ".stream",
                                      Bits(stream.slice(0, nb, 0)),
                                      Placement::kBatch)));
      }
    }
    // Rows of 8 BYTES bits per leaf from the groups' lanes X.
    auto by_leaf = [&](const std::vector<Bits> &x, size_t bytes) {
      Bits flat;
      std::vector<size_t> start;
      size_t total = 0;
      for (size_t g = 0; g < x.size(); ++g) {
        start.push_back(total);
        total += x[g].size();
        flat = g == 0 ? Bits(x[g].flat()) : Bits(flat.concat(x[g].flat()));
      }
      std::vector<size_t> idx(L * 8 * bytes);
      for (size_t a = 0; a < L; ++a) {
        const size_t g = a / kGroup, K = leaf_groups[g].size();
        for (size_t q = 0; q < 8 * bytes; ++q)
          idx[a * 8 * bytes + q] = start[g] + q * K + a % kGroup;
      }
      return Bits(flat.reindex(idx).reshape({L, 8 * bytes}));
    };
    if (!p.em) leaf_hash(h, keccak, iv, mk_leaf, by_leaf(bufs, 64));
    // h_i = H1(com_{i,0} || ...), h_com = H1(h_0 || ...).
    Bits hs;
    for (unsigned i = 0; i < tau; ++i) {
      std::vector<size_t> order;
      for (unsigned j = 0; j < p.leaves(i); ++j)
        order.push_back(p.pos_in_tree(i, j) - (L - 1));
      const auto hi_call = shake128(
          keccak, "h1." + std::to_string(i),
          sponge_input(Bits(hin).reindex(order, 0), constant_bytes({1})), 32);
      hs = i == 0 ? Bits(hi_call.out) : Bits(hs.concat(Bits(hi_call.out)));
    }
    const auto hcom =
        shake128(keccak, "hcom", sponge_input(hs, constant_bytes({1})), 32);

    // ------------------------------------------------- ConvertToVOLE
    // r, [L, 8 nb]: the seed expansion's bits of each leaf. A column's
    // sums O (the leaves with the bit set) and U (all leaves) are committed
    // bits, linear in r: the double complement keeps the predicate in the
    // bit batch (an affine form would go to affine rows, a row per bit).
    const Bits r = by_leaf(streams, nb);
    auto linear = [&](const std::string &name, const Bits &x) {
      return Bits(h.priv(name, Bits(~Bits(~x)), Placement::kBatch));
    };
    // The corrections' bits by vector, zero for vector 0 and past ell.
    const Bits corr =
        Bits(h.constant(Bit{}, std::vector<uint64_t>(ell, 0), Shape{1, ell}))
            .concat(Bits(c), 0)
            .concat(h.constant(Bit{},
                               std::vector<uint64_t>(tau * (8 * nb - ell), 0),
                               Shape{tau, 8 * nb - ell}),
                    1);
    qb = h.priv(Bit{}, "vole.q", Shape{nd, nb, 8});
    for (unsigned group = 0; group < 2; ++group) {
      const unsigned first = group == 0 ? 0 : p.tau1();
      const unsigned last = group == 0 ? p.tau1() : tau;
      if (first == last) continue;
      const size_t nv = last - first, d = p.depth(first), N = p.leaves(first);
      const std::string tag = std::to_string(group);
      std::vector<size_t> odd, every, of, vec, col, dcol;
      for (unsigned i = first; i < last; ++i) {
        for (unsigned b = 0; b < d; ++b) {
          for (unsigned j = 0; j < N; ++j)
            if ((j >> b) & 1) odd.push_back(p.pos_in_tree(i, j) - (L - 1));
          of.push_back(i - first);
          vec.push_back(i);
          col.push_back(p.start(i) + b);
          for (size_t q = 0; q < 8 * nb; ++q) dcol.push_back(p.start(i) + b);
        }
        for (unsigned j = 0; j < N; ++j)
          every.push_back(p.pos_in_tree(i, j) - (L - 1));
      }
      const Bits o = linear(
          "vole.o" + tag,
          Bits(r.reindex(odd, 0).reshape({nv * d, N / 2, 8 * nb}).sum(1)));
      const Bits u = linear(
          "vole.u" + tag,
          Bits(r.reindex(every, 0).reshape({nv, N, 8 * nb}).sum(1)));
      assert_zero(Bits(qb).reshape({nd, 8 * nb}).reindex(col, 0) + o +
                      (dl.reindex(dcol).reshape({nv * d, 8 * nb}) &
                       (u.reindex(of, 0) + corr.reindex(vec, 0))),
                  "vole.columns" + tag);
    }
    const Bits qbits = Bits(qb).reshape({nd, 8 * nb});

    // The embedded columns of W_crt, and Delta and its powers.
    std::vector<E> wcrt(nd);
    for (unsigned col = 0; col < nd; ++col) {
      uint8_t unit[16] = {0};
      host::xor_bit(unit, col, true);
      wcrt[col] = lifted(host::table_apply(p.w_crt, kWCrtWords, unit, nd));
    }
    std::array<Val, 8> dp;
    dp[1] = Val(h.priv("delta.1",
                       (Val(dl) * h.constant(wcrt, Shape{nd})).sum(), circuit));
    for (unsigned j = 2; j < 8; ++j)
      dp[j] = Val(h.priv("delta." + std::to_string(j), dp[j - 1] * dp[1]));
    // The witness rows Q[0..ell), lifted.
    const auto rows =
        h.priv("vole.rows",
               (Val(qbits.slice(0, ell, 1)) * h.constant(wcrt, Shape{nd, 1}))
                   .sum(0),
               circuit);

    // ------------------------------------------------ the CRT masks
    // The gates: gamma_e = <G[e], Delta'>, the label L'_e is the sum of
    // the columns of G[e] on the first lambda rows, and H5 gives a bit per
    // mask.
    label = h.priv(Bit{}, "gate.label", Shape{kGates, 16, 8});
    gamma = h.priv(Bit{}, "gate.gamma", kGates);
    Bits he;  // [kGates, 16]
    {
      size_t weight = 0;
      for (unsigned e = 0; e < kGates; ++e) {
        size_t wt = 0;
        for (unsigned col = 0; col < nd; ++col)
          wt += host::table_bit(p.g, kGWords, e, col);
        weight = std::max(weight, wt);
      }
      std::vector<size_t> idx(kGates * weight, nd);
      for (unsigned e = 0; e < kGates; ++e) {
        size_t at = 0;
        for (unsigned col = 0; col < nd; ++col)
          if (host::table_bit(p.g, kGWords, e, col)) idx[e * weight + at++] = col;
      }
      const auto head =
          h.priv("vole.head", bytes_of(Bits(qb).slice(0, 16, 1)), circuit);
      const Val wide = Val(head).concat(zeros(Shape{1, 16}), 0);
      assert_zero(bytes_of(Bits(label)) -
                      wide.reindex(idx, 0).reshape({kGates, weight, 16}).sum(1),
                  "gate.labels")
          .pin(circuit);
      const Bits dwide = dl.concat(h.constant(Bit{}, std::vector<uint64_t>{0}));
      assert_zero(Bits(gamma) + dwide.reindex(idx).reshape({kGates, weight}).sum(1),
                  "gate.gammas")
          .pin(circuit);
      for (unsigned e = 0; e < kGates; ++e) {
        const auto call = shake128(
            keccak, "h5." + std::to_string(e),
            sponge_input(iv,
                         constant_bytes({uint8_t(e), uint8_t(e >> 8), 0, 0}),
                         Bits(label).at(0, e), constant_bytes({5})),
            2);
        he = e == 0 ? Bits(call.out) : Bits(he.concat(Bits(call.out)));
      }
      he = he.reshape({kGates, 16});
    }
    // q-bar_m = W_tree (the mask rows' residues) + W_gate (the gates'
    // shares h_e[m] + gamma_e c_mult[m, e]).
    FieldRef qbar;
    {
      std::vector<size_t> idx;
      std::vector<E> coef;
      for (unsigned m = 0; m < kMasks; ++m)
        for (unsigned i = 0; i < tau; ++i) {
          const unsigned deg = p.depth(i);
          for (unsigned t = 0; t < deg; ++t)
            for (unsigned b = 0; b < deg; ++b) {
              idx.push_back((p.start(i) + b) * 8 * nb + ell + m * p.d0() + t);
              if (m != 0) continue;
              // x^(t + b) mod M_i, placed at vector i's residue bits.
              uint32_t acc = uint32_t{1} << (t + b);
              for (unsigned q = 2 * deg; q-- > deg;)
                if ((acc >> q) & 1) acc ^= uint32_t(p.moduli[i]) << (q - deg);
              uint8_t res[16] = {0};
              for (unsigned q = 0; q < deg; ++q)
                host::xor_bit(res, p.start(i) + q, ((acc >> q) & 1) != 0);
              coef.push_back(
                  lifted(host::table_apply(p.w_tree, kWTreeWords, res, nd)));
            }
        }
      const size_t terms = coef.size();
      std::vector<E> wg(kGates);
      for (unsigned e = 0; e < kGates; ++e) {
        uint8_t unit[(kGates + 7) / 8] = {0};
        host::xor_bit(unit, e, true);
        wg[e] = lifted(host::table_apply(p.w_gate, kWGateWords, unit, kGates));
      }
      std::vector<size_t> hidx;  // he[e][m] as [m][e]
      for (unsigned m = 0; m < kMasks; ++m)
        for (unsigned e = 0; e < kGates; ++e) hidx.push_back(16 * e + m);
      const Bits share = he.reindex(hidx).reshape({kMasks, kGates}) +
                         (Bits(cmult) & Bits(gamma).reshape({1, kGates}));
      qbar = h.priv(
          "mask.share",
          (Val(Bits(qb).flat().reindex(idx)).reshape({kMasks, terms}) *
           h.constant(coef, Shape{terms}))
                  .sum(1) +
              (Val(share) * h.constant(wg, Shape{kGates})).sum(1),
          circuit);
    }
    const Val qm = Val(qbar);

    // ------------------------------------- chall_1, VOLEHash, D, chall_2
    const auto chall1 = shake128(
        keccak, "chall1",
        sponge_input(mu, hcom.out, c, cmult, ivpre, constant_bytes({9})), 136);
    const Bits c1 = Bits(chall1.out);
    const Val vr = Val(h.priv("vole.r", elements(c1.slice(0, 512), 4), circuit));
    const Val vs = Val(h.priv(
        "vole.s",
        elements(c1.slice(512, 1024), 4)
            .concat(c1.slice(1024, 1088).reshape({1, 64}).from_digits(lift.root)),
        circuit));
    const Val vu = Val(h.priv("vole.utilde", elements(Bits(utilde), 4), circuit));
    const size_t lp = ell + kDzk - 1;
    const Val x0 = Val(rows).concat(qm.slice(0, kDzk - 1));
    horner_vole = h.priv(Field{}, "vole.horner", Shape{5, lp});
    const Val hv = Val(horner_vole);
    assert_zero(hv.slice(0, 1, 1) - x0.slice(0, 1).reshape({1, 1}),
                "vole.horner.first");
    assert_zero(hv.slice(1, lp, 1) - hv.slice(0, lp - 1, 1) * vs.reshape({5, 1}) -
                    x0.slice(1, lp).reshape({1, lp - 1}),
                "vole.horner.step");
    const Val y = hv.slice(lp - 1, lp, 1).reshape({5});
    dbits = h.priv(Bit{}, "vole.d", Shape{4, 128});
    assert_zero(elements(Bits(dbits), 4) - vr * y.slice(0, 1) - y.slice(1, 5) -
                    qm.slice(kDzk - 1, kMasks) - vu * dp[1],
                "vole.d.value")
        .pin(circuit);
    const auto chall2 = shake128(
        keccak, "chall2",
        sponge_input(chall1.out, utilde, dbits, dw, constant_bytes({10})), 56);
    const Bits c2 = Bits(chall2.out);

    // -------------------------------------------------- QuickSilver
    const Val wk = Val(h.priv("zk.witness", Val(rows) + Val(Bits(dw)) * dp[1]));
    const Zk zk(*this, h, dp);
    Val cons = wk * (wk + dp[1]) * dp[5];
    cons = cons.concat((wk.slice(0, 1) * wk.slice(1, 2)) * dp[5]);
    if (p.em) {
      // The key is public and the block is the witness: E(x, k) + k = y.
      const Val rk = Val(Bits(rkb)) * dp[1];
      const Val in = wk.slice(0, 128);
      const Val out = in + Val(Bits(pkb).slice(128, 256)) * dp[1];
      cons = cons.concat(
          zk.encryption(in, out, wk.slice(p.l_ke(), p.l_ke() + 512), rk));
    } else {
      const auto ke = zk.key_expansion(wk.slice(0, p.l_ke()));
      cons = cons.concat(ke.second);
      cons = cons.concat(zk.encryption(
          Val(Bits(pkb).slice(0, 128)) * dp[1],
          Val(Bits(pkb).slice(128, 256)) * dp[1],
          wk.slice(p.l_ke(), p.l_ke() + 512), ke.first));
    }
    const size_t nc = p.constraints();
    const auto cv_ref = h.priv("zk.constraints", cons, circuit);
    const Val cz = Val(cv_ref);
    const Val zr = Val(h.priv("zk.r", elements(c2.slice(0, 256), 2), circuit));
    const Val zs = Val(h.priv(
        "zk.s",
        elements(c2.slice(256, 384), 1)
            .concat(c2.slice(384, 448).reshape({1, 64}).from_digits(lift.root)),
        circuit));
    const Val za = Val(h.priv("zk.a", elements(Bits(a), kDzk - 1), circuit));
    horner_zk = h.priv(Field{}, "zk.horner", Shape{2, nc});
    const Val hz = Val(horner_zk);
    assert_zero(hz.slice(0, 1, 1) - cz.slice(0, 1).reshape({1, 1}),
                "zk.horner.first");
    assert_zero(hz.slice(1, nc, 1) - hz.slice(0, nc - 1, 1) * zs.reshape({2, 1}) -
                    cz.slice(1, nc).reshape({1, nc - 1}),
                "zk.horner.step");
    Val a0v = (zr * hz.slice(nc - 1, nc, 1).reshape({2})).sum() + qm.slice(0, 1);
    for (unsigned j = 1; j < kDzk - 1; ++j)
      a0v = a0v + qm.slice(j, j + 1) * dp[j];
    for (unsigned j = 1; j < kDzk; ++j)
      a0v = a0v + za.slice(j - 1, j) * dp[j];
    a0 = h.priv(Bit{}, "zk.a0", 128);
    assert_zero(elements(Bits(a0), 1) - a0v, "zk.a0.value").pin(circuit);

    // ------------------------------------------------------ chall_3
    const auto chall3 = shake128(
        keccak, "chall3",
        sponge_input(chall2.out, a0, a, ctr, constant_bytes({11})), 16);
    const Bits c3 = Bits(chall3.out);
    assert_zero(c3.slice(0, nd) + dl, "chall3.indices");
    assert_zero(c3.slice(nd, 128), "chall3.grinding");
  }

  Assignment statement(const sigpop::ByteVec &key,
                       const sigpop::ByteVec &message) const {
    Assignment st;
    st.set(pk, key);
    if (mode == Message::kPublic) {
      if (message.size() != msg_bytes)
        throw std::runtime_error("faest: the public message's length");
      st.set(msg, message);
    }
    return st;
  }

  // The witness of the signature SIG on MESSAGE under KEY. A signature that
  // the verifier refuses for its form (its length, nonzero grinding bits,
  // more than T_open opened nodes or a nonzero unused node slot) has no
  // witness.
  Assignment witness_for(const sigpop::ByteVec &key,
                         const sigpop::ByteVec &message,
                         const sigpop::ByteVec &sig) const {
    return witness_of(host::trace(set, key, message, sig), message, sig);
  }
  // The witness from the verifier's trace T on (MESSAGE, SIG): the
  // signature's parts and every value of T that the system commits (a test
  // changes T first).
  Assignment witness_of(const host::Trace &t, const sigpop::ByteVec &message,
                        const sigpop::ByteVec &sig) const {
    const F &f = env.hf;
    const Params &p = set;
    const size_t tau = p.tau, L = p.L(), nd = p.n_delta(), ell = p.ell();
    if (mode == Message::kHidden && message.size() > msg_bytes)
      throw std::runtime_error("faest: a hidden message of at most MAX bytes");
    if (t.verdict != host::Trace::kAccept &&
        t.verdict != host::Trace::kChallenge)
      throw std::runtime_error("faest: the signature's form");
    Assignment w;
    auto bits = [&](const uint8_t *from, size_t n) {
      std::vector<E> out(n);
      for (size_t i = 0; i < n; ++i)
        out[i] = host::get_bit(from, i) ? f.one() : f.zero();
      return out;
    };
    auto integer_bits = [&](uint64_t v, size_t n) {
      std::vector<E> out(n);
      for (size_t i = 0; i < n; ++i) out[i] = (v >> i) & 1 ? f.one() : f.zero();
      return out;
    };
    const uint8_t *s = sig.data();
    w.set(delta, bits(s + p.off_chall3(), nd));
    w.set(c, bits(s, (tau - 1) * ell));
    w.set(cmult, bits(s + p.off_cmult(), kMasks * kGates));
    w.set(utilde, bits(s + p.off_utilde(), 512));
    w.set(dw, bits(s + p.off_d(), ell));
    w.set(a, bits(s + p.off_a(), 128 * (kDzk - 1)));
    w.set(coms, bits(s + p.off_com(), 8 * tau * p.com_bytes()));
    w.set(ivpre, bits(s + p.off_ivpre(), 128));
    w.set(ctr, bits(s + p.off_ctr(), 32));
    if (mode == Message::kHidden) {
      // msg || 08, the sponge's padding at the string's end (1f, and 80 on
      // the last byte of that block), zeros after it.
      const size_t rate = lib::keccak::kShake128.rate, head = p.pk_bytes();
      const size_t len = head + message.size() + 1;
      sigpop::ByteVec buf(buffer_bytes, 0);
      std::copy(message.begin(), message.end(), buf.begin() + head);
      buf[len - 1] = 8;
      buf[len] ^= 0x1f;
      buf[rate * (len / rate + 1) - 1] ^= 0x80;
      w.set(x, bits(buf.data() + head, 8 * (buffer_bytes - head)));
      w.set(flags, lib::message::length_flags(f, buffer_bytes, len));
    }
    {
      sigpop::ByteVec all;
      for (const Block &k : t.key) all.insert(all.end(), k.begin(), k.end());
      w.set(nk, bits(all.data(), 8 * all.size()));
    }
    if (!p.em) {
      std::vector<E> qv;
      for (size_t at = 0; at < L; ++at) {
        const auto one = bits(t.quotient[at].data(), 127);
        qv.insert(qv.end(), one.begin(), one.end());
      }
      w.set(quotient, qv);
    }
    {
      std::vector<E> m(2 * L - 1);
      for (size_t n = 0; n < m.size(); ++n)
        m[n] = t.mark[n] ? f.one() : f.zero();
      w.set(mark, m);
      w.set(count, integer_bits(t.opened, count_bits));
    }
    {
      sigpop::ByteVec all;
      for (const auto &cm : t.com) all.insert(all.end(), cm.begin(), cm.end());
      w.set(hin, bits(all.data(), 8 * all.size()));
      all.clear();
      for (const auto &col : t.q) all.insert(all.end(), col.begin(), col.end());
      w.set(qb, bits(all.data(), 8 * all.size()));
      all.clear();
      for (const auto &lb : t.label) all.insert(all.end(), lb.begin(), lb.end());
      w.set(label, bits(all.data(), 8 * all.size()));
      std::vector<E> g(kGates);
      for (size_t e = 0; e < kGates; ++e)
        g[e] = t.gamma[e] ? f.one() : f.zero();
      w.set(gamma, g);
    }
    // VOLEHash's Horner chains: row j is the evaluation at s_j.
    {
      const size_t lp = ell + kDzk - 1;
      std::vector<Gf> x0 = t.rows;
      for (unsigned m = 0; m + 1 < kDzk; ++m) x0.push_back(t.qbar[m]);
      std::vector<E> hv(5 * lp);
      for (unsigned j = 0; j < 5; ++j) {
        uint8_t pad[16] = {0};
        std::copy(&t.chall1[64 + 16 * j], &t.chall1[64 + 16 * j] + (j < 4 ? 16 : 8),
                  pad);
        const Gf sj = host::gf_load(pad);
        Gf acc = x0[0];
        hv[j * lp] = lifted(acc);
        for (size_t i = 1; i < lp; ++i) {
          acc = acc * sj + x0[i];
          hv[j * lp + i] = lifted(acc);
        }
      }
      w.set(horner_vole, hv);
      sigpop::ByteVec db(64);
      for (unsigned i = 0; i < 4; ++i) host::gf_store(&db[16 * i], t.d[i]);
      w.set(dbits, bits(db.data(), 512));
    }
    // ZKHash's Horner chains at s and t.
    {
      const size_t nc = p.constraints();
      std::vector<E> hz(2 * nc);
      for (unsigned j = 0; j < 2; ++j) {
        uint8_t pad[16] = {0};
        std::copy(&t.chall2[32 + 16 * j], &t.chall2[32 + 16 * j] + (j == 0 ? 16 : 8),
                  pad);
        const Gf sj = host::gf_load(pad);
        Gf acc = t.constraint[0];
        hz[j * nc] = lifted(acc);
        for (size_t i = 1; i < nc; ++i) {
          acc = acc * sj + t.constraint[i];
          hz[j * nc + i] = lifted(acc);
        }
      }
      w.set(horner_zk, hz);
      uint8_t ab[16];
      host::gf_store(ab, t.a0);
      w.set(a0, bits(ab, 128));
    }
    return w;
  }
};

}  // namespace proofs::gordiehowe::examples::faest

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FAEST_FAEST_H_
