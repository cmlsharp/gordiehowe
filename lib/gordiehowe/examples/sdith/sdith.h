// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: a proof of possession of an SD-in-the-Head 3 signature
// (SDitH v3, category 1): knowledge of a signature that the reference
// verifier accepts (sdith_host.h, whose header lists verification's steps
// 1 to 8 and the names used here), for a public message or for a hidden
// one of at most MAX bytes.
//
// The statement is the public key (and the public message). The whole
// signature is private, and so is everything it determines: the hidden
// leaves, the sibling path's layout, the tree. One binary domain H holds
// the relation. Its shape does not depend on the witness: every node of
// the tree is expanded and every leaf's randomness is derived, and
// committed mark bits select what the signature fixes.
//
// Layout. N = 2^kappa and tau repetitions; the tree has tau N leaves, node
// n's children are 2 n and 2 n + 1, leaf l of repetition e is node tau N +
// l tau + e. AES runs in aes_lanes.h's bit-sliced form on groups of N keys:
// tree group g holds the nodes N g .. N g + N - 1 (node 0 is a dummy) and
// leaf group e holds repetition e's leaves by l.
//
// Witness (committed bits): the salt, once per key of a group (sig.salt,
// all N copies equal); h_piop, the counter, alpha_2..4, in_pub, cchk_u and
// the corrections; every node's seed (tree.<g>.key, leaf.<e>.key) with a
// free companion (.free); every leaf's commitment (leaf.<e>.cmt). The
// sibling path's bytes are not a value of their own: its seeds are the
// seeds of the nodes it names, and witness() refuses a signature whose
// padding is not zero.
//
// Relation, with the gadget each step uses:
//
//  a. Proof of work. SHAKE variant (Keccak batch): delta0 = SHAKE128(h_piop
//     || ctr), its pow_w bits past tau kappa zero (affine rows). Cipher
//     variant: SHAKE128(5 || h_piop) gives the plaintexts and keys, with
//     their fixed bits and the counter set by an index map (pow.key,
//     pow.block); AES under the two keys (aes_lanes.h) gives pow.ct, whose
//     two blocks agree on their low pow_w - 1 bits (affine rows); delta0 =
//     SHAKE128(6 || h_piop || ctr || pow.ct).
//  b. Marks (bit batch). ml[e][l] = [l = pos_e] is built from delta0's
//     chunks as products of one-hot vectors of halves of the chunk
//     (mark.hot.*): by induction each product is the one-hot vector of its
//     bits, so ml is exactly one-hot per repetition. mk[n] for the inner
//     nodes is advice with mk[n] = mk[2n] OR mk[2n+1] (mark.or; a leaf's
//     mark is its ml) and mk[0] = 1, hence mk[n] = 1 exactly for the nodes
//     on a hidden path (and the dummy).
//  c. Opening size (bit batch). The marked nodes form a tree with tau
//     leaves; with I marked inner nodes it has I + tau - 1 edges, and each
//     marked inner node has two children, so the sibling nodes number 2 I -
//     (I + tau - 1) = I - tau + 1. The verifier's bound "at most topen
//     siblings" is I <= topen + tau - 1. mark.count is a binary counter:
//     row p holds the number of marked nodes among 1..p in W bits (2^W
//     exceeds the node count, so it never wraps), each step an increment by
//     mk[p] whose carries are products (mark.count.low, mark.count.carry);
//     the last row is at most topen + tau - 1: subtracting it from that
//     constant leaves no borrow (mark.borrow*, mark.bound).
//  d. Tree (bit batch). For every node n of a group, AES under the seed of
//     n of the two blocks msalt | 2 n + b (aes_lanes.h) gives tree.<g>.out.
//     The seed of node c = 2 n + b is tied to it by
//       key_c + out + mk[n] (free_c + out) = 0     (tree.<g>.seed),
//     which says key_c = out when the parent n is off the hidden paths and
//     leaves key_c free (= free_c, itself free) when n is marked: the
//     children of a marked node are either marked or sibling nodes, whose
//     seeds the signature supplies. The same holds for the leaves' seeds
//     (leaf.<e>.seed). An unmarked node's seed is therefore the expansion of
//     its nearest ancestor with a marked parent, as in the reference.
//  e. Leaves (bit batch). Under leaf (e, l)'s seed: the commitment blocks
//     msalt | 2 n + b and the nine blocks vsalt | e 2^16 + j. leaf.<e>.com =
//     out + ml (cmt + out): the AES commitment for an opened leaf, the free
//     cmt (the signature's) for the hidden one. leaf.<e>.vole is the
//     stream r_{e,l}, laid out by leaf, and leaf.<e>.fold its sums over l:
//     base_e[j][p] = sum_{l : gray(l)_j = 1} r_{e,l}[p] and acc_e[p] = sum_l
//     r_{e,l}[p], predicates of degree 1.
//  f. Hashes (Keccak batch): h_com, h_aux, the matrix M, h_lines, the
//     challenges, h_piop, each on the committed bits it reads.
//  g. Lines (GKR circuit). With D_e in K holding gray(pos_e) at bits e
//     kappa.. (affine in delta0) and delta1 = sum_e D_e,
//       Q[p] = sum_{e,j} xi^(e kappa + j) base_e[j][p]
//              + sum_e D_e (acc_e[p] + corr_e[p]).
//     This is the reference's sum over the opened leaves: leaf l of
//     repetition e enters with the coefficient xi^(e kappa) (gray(l) +
//     gray(pos_e)), which is zero for the hidden leaf, so the value its
//     (unconstrained) seed expands to drops out. delta2 is advice with
//     delta1 delta2 = 1, which also states delta0 != 0 (gray is a bijection
//     of each chunk).
//  h. Consistency check, PIOP and alpha_1 (GKR circuit), as steps 6 to 8
//     of sdith_host.h, on committed field elements: v (its bits committed
//     and tied to it, for the hash), the controls, the products c gamma_b
//     that make the first mux layer linear in the public H, the mux
//     layers' nodes, the unitary checks, res and alpha_1.
//  i. h_piop: the hash of step 8 equals the committed h_piop (affine rows).
//
// K's elements are elements of F through FieldIso (field_iso.h); a value
// that is hashed is committed as bits b with value = sum_i b_i xi^i, which
// has one solution.
//
// Soundness of the reduction to the reference verifier. Given an accepting
// witness, define the signature: the salt, h_piop, ctr and the fields
// committed as such; the path = the seeds of the sibling nodes (unmarked
// with a marked parent) by decreasing index, zero padded, which fits by
// (c); the hidden leaves' commitments = leaf.<e>.cmt at the marked leaves.
// By (a) the reference derives the same delta0 and accepts the proof of
// work; by (b), (c) the same hidden leaves and an opening within the
// bound; by (d), (e) the same seeds, commitments and line randomness for
// every node and leaf off the hidden paths; by (f) to (i) the same hashes,
// lines, checks and the final comparison. So the reference accepts it.
// Completeness: witness() builds the values above from an accepted
// signature (host::open_tree).
//
// LITE (testing only): only the first LITE tree groups and leaf groups run
// AES; the other groups' outputs are free witnesses that the host fills
// in. A system with LITE below tau proves nothing about those groups and
// is not a proof of possession.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_SDITH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_SDITH_H_

#include <array>
#include <bit>
#include <cstring>
#include <functional>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/sigpop/aes_lanes.h"
#include "gordiehowe/examples/sdith/field_iso.h"
#include "gordiehowe/examples/sdith/sdith_host.h"
#include "gordiehowe/examples/sigpop/aes.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/message.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::sdith {

using sigpop::AesLanes;
using sigpop::sbox_circuit_matches_aes;

using sigpop::Message;

template <class P>
struct Pop {
  using F = typename P::HashField;
  using E = typename F::Elt;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<F, Bit>;
  using Val = Expr<F, Field>;
  using BRef = Ref<F, Bit, Committed>;
  using A = AesLanes<F>;
  using Par = Params;

  // The bytes of step 8's hash input in front of the message.
  static constexpr size_t kHead = 1 + Par::kPkBytes + Par::kHash + 4 * 16;

  Params set;
  Message mode;
  size_t msg_bytes;
  size_t lite;
  HashEnv<P> env;
  FieldIso<F> iso;
  size_t part = 0, buffer = 0;  // hidden messages
  Sys sys;
  Ref<F, Bit, Public> pk, msg;
  BRef sb, hpiop, ctr, cz, in_pub, cchk, corr;
  std::vector<BRef> kt, ft, kl, fl, fc;
  std::vector<BRef> tree_out, leaf_com, leaf_vole;  // free under LITE
  BRef x, flags;  // hidden messages

  // The constant byte of a block's plaintext above the salt's kept bits.
  uint8_t prefix(bool tree) const {
    return set.cipher_pow ? (tree ? 0x40 : 0) : (tree ? 0x80 : 0);
  }
  // The first salt bit the plaintexts do not keep.
  size_t salt_end() const { return set.cipher_pow ? 126 : 127; }

  Pop(const Params &params, Message message, size_t bytes,
      size_t lite_groups = SIZE_MAX)
      : set(params),
        mode(message),
        msg_bytes(bytes),
        lite(std::min<size_t>(lite_groups, params.tau)),
        iso(env.hf),
        sys(std::string("gh-sigpop-") + params.name + "-" +
            sigpop::message_name(message) +
            (lite < params.tau ? "-lite" + std::to_string(lite) : "") + "-v1") {
    using namespace lib::keccak;
    const F &f = env.hf;
    const F *pf = &f;
    const Params p = set;
    const FieldIso<F> *pi = &iso;
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    const size_t N = p.per_rep(), tau = p.tau, kappa = p.kappa;
    const size_t Lf = p.leaves(), db = p.delta_bits();
    const size_t L = Par::kL;
    if (N % 64 != 0) fail("sdith: fewer than 64 leaves per repetition");
    const Placement gkr = Placement::kCircuit;
    const Placement bat = Placement::kBatch;

    auto zeros = [&](size_t n) {
      return A::constant(h, std::vector<uint8_t>(n, 0), Shape{n});
    };
    auto ones = [&](size_t n) {
      return A::constant(h, std::vector<uint8_t>(n, 1), Shape{n});
    };
    auto cst = [&](std::vector<E> v) {
      const size_t n = v.size();
      return h.constant(std::move(v), Shape{n});
    };
    const E zero_e = f.zero();
    // X for a predicate of degree 1 that joins the bit-sliced batch: the
    // compiler sends an expression with an affine form to affine rows (one
    // row per coordinate), and a double complement has none while it is
    // the same bits.
    auto lanes = [](const Bits &x) { return Bits(~Bits(~x)); };

    // ------------------------------------------------------ the witness --
    pk = h.pub(Bit{}, "pk", 8 * Par::kPkBytes);
    sb = h.priv(Bit{}, "sig.salt", Shape{16, 8, N});
    hpiop = h.priv(Bit{}, "sig.hpiop", 8 * Par::kHash);
    ctr = h.priv(Bit{}, "sig.ctr", 32);
    cz = h.priv(Bit{}, "sig.alpha", Shape{3, 128});
    in_pub = h.priv(Bit{}, "sig.inputs", Par::kInputs);
    cchk = h.priv(Bit{}, "sig.cchk", Par::kCchk);
    corr = h.priv(Bit{}, "sig.corr", Shape{tau - 1, L});
    // The N copies of the salt are equal: each equals its cyclic neighbour.
    assert_zero(lanes(Bits(sb) + Bits(sb).rotate(1, 2)), "sig.salt.copies")
        .pin(bat);
    const Bits planes = Bits(sb).reshape({128, N});
    const Bits salt = planes.slice(0, 1, 1).reshape({128});
    // The salt's kept bits per key, zero elsewhere: [16, 8, N].
    Bits kept;
    {
      std::vector<size_t> idx(128);
      for (size_t i = 0; i < 128; ++i) idx[i] = i >= 24 && i < salt_end() ? i : 128;
      kept = planes.concat(zeros(N).reshape({1, N}), 0)
                 .reindex(idx, 0)
                 .reshape({16, 8, N});
    }

    // ------------------------------------------------- a. proof of work --
    const auto keccak = keccak_batch(h, "keccak");
    BRef pow_out;  // the XOF output whose first tau kappa bits are delta0
    if (!p.cipher_pow) {
      pow_out = shake128(keccak, "pow", sponge_input(hpiop, ctr),
                         (db + p.pow_w + 7) / 8)
                    .out;
      assert_zero(Bits(pow_out).slice(db, db + p.pow_w), "pow.zero");
    } else {
      // p0 || p1 || k0 || k1 = SHAKE128(5 || h_piop); the two encryptions
      // are keys 0 and 1 of one lane of AesLanes (the other 62 keys are
      // zero and unread).
      const auto seed =
          shake128(keccak, "pow.seed",
                   sponge_input(constant_bytes({5}), hpiop), 64);
      const Bits src =
          Bits(seed.out).concat(Bits(ctr)).concat(zeros(1)).concat(ones(1));
      const size_t kZero = 544, kOne = 545, K = 64;
      std::vector<size_t> ik(128 * K, kZero), ip(128 * K, kZero);
      for (size_t i = 0; i < 128; ++i)
        for (size_t j = 0; j < 2; ++j) {
          // The key: its low bit 0 for k0 and 1 for k1.
          ik[i * K + j] = i == 0 ? (j == 0 ? kZero : kOne) : 256 + 128 * j + i;
          // The plaintext: the counter, then p_j, then a set top bit.
          ip[i * K + j] = i < 32 ? 512 + i : i == 127 ? kOne : 128 * j + i;
        }
      const Bits key = h.priv("pow.key", lanes(src.reindex(ik)), bat);
      const Bits ptx = h.priv("pow.block", lanes(src.reindex(ip)), bat);
      const auto rk = A::schedule(h, "pow", key.reshape({16, 8, K}));
      const Bits ct = A::encrypt(h, "pow.b", rk, ptx.reshape({16, 8, K}));
      std::vector<size_t> ic(256);
      for (size_t j = 0; j < 2; ++j)
        for (size_t i = 0; i < 128; ++i) ic[j * 128 + i] = i * K + j;
      const BRef cc = h.priv("pow.ct", lanes(ct.flat().reindex(ic)), bat);
      assert_zero(Bits(cc).slice(0, p.pow_w - 1) +
                      Bits(cc).slice(128, 128 + p.pow_w - 1),
                  "pow.zero");
      pow_out = shake128(keccak, "pow",
                         sponge_input(constant_bytes({6}), hpiop, ctr, cc),
                         (db + 7) / 8)
                    .out;
    }
    const Bits d = Bits(pow_out).slice(0, db).reshape({tau, kappa});

    // ----------------------------------------------------------- b. marks --
    // The one-hot vector of bits LO .. LO + M - 1 of every chunk: [tau, 2^M].
    std::function<Bits(size_t, size_t)> onehot = [&](size_t lo,
                                                     size_t m) -> Bits {
      if (m == 1) {
        const Bits b = d.slice(lo, lo + 1, 1);
        return Bits(~b).concat(b, 1);
      }
      const size_t m1 = m / 2, m2 = m - m1;
      const Bits a = onehot(lo, m1), c = onehot(lo + m1, m2);
      std::vector<size_t> ia(tau << m), ic(tau << m);
      for (size_t e = 0; e < tau; ++e)
        for (size_t j = 0; j < (size_t{1} << m); ++j) {
          ia[(e << m) + j] = (e << m1) + (j & ((size_t{1} << m1) - 1));
          ic[(e << m) + j] = (e << m2) + (j >> m1);
        }
      const Bits r =
          h.priv("mark.hot." + std::to_string(lo) + "." + std::to_string(m),
                 a.flat().reindex(ia) & c.flat().reindex(ic));
      return r.reshape({tau, size_t{1} << m});
    };
    const Bits ml = onehot(0, kappa);  // [tau, N]

    auto positions = [p](const F &f, const std::vector<E> &bits) {
      std::vector<unsigned> pos(p.tau, 0);
      for (size_t e = 0; e < p.tau; ++e)
        for (size_t k = 0; k < p.kappa; ++k)
          if (bits[e * p.kappa + k] == f.one()) pos[e] |= 1u << k;
      return pos;
    };
    const BRef mk = h.priv(Bit{}, "mark.nodes", Shape{Lf}, depends_on(pow_out),
                           [pf, p, positions, Lf](const std::vector<E> &bits) {
                             const auto o = host::opening(p, positions(*pf, bits));
                             std::vector<E> out(Lf, pf->zero());
                             out[0] = pf->one();
                             for (size_t n = 1; n < Lf; ++n)
                               if (o.mark[n]) out[n] = pf->one();
                             return out;
                           });
    assert_zero(Bits(mk).slice(0, 1) + ones(1), "mark.dummy");
    {
      // Node c's mark for c < 2 tau N: mk, then the leaves'.
      const Bits all = Bits(mk).concat(ml.flat());
      std::vector<size_t> ia(Lf - 1), ib(Lf - 1);
      auto at = [&](size_t c) {
        if (c < Lf) return c;
        const size_t q = c - Lf;
        return Lf + (q % tau) * N + q / tau;
      };
      for (size_t n = 1; n < Lf; ++n) {
        ia[n - 1] = at(2 * n);
        ib[n - 1] = at(2 * n + 1);
      }
      const Bits a = all.reindex(ia), b = all.reindex(ib);
      assert_zero(Bits(mk).slice(1, Lf) + a + b + (a & b), "mark.or");
    }

    // ---------------------------------------------------- c. opening size --
    {
      const size_t W = size_t(std::bit_width(Lf));
      const BRef cnt =
          h.priv(Bit{}, "mark.count", Shape{W, Lf}, depends_on(pow_out),
                 [pf, p, positions, Lf, W](const std::vector<E> &bits) {
                   const auto o = host::opening(p, positions(*pf, bits));
                   std::vector<E> out(W * Lf, pf->zero());
                   size_t c = 0;
                   for (size_t n = 1; n < Lf; ++n) {
                     c += o.mark[n];
                     for (size_t k = 0; k < W; ++k)
                       if ((c >> k) & 1) out[k * Lf + n] = pf->one();
                   }
                   return out;
                 });
      // prev[k][n] = cnt[k][n - 1], and 0 at n = 0; the marks from node 1.
      std::vector<size_t> ip(W * Lf), im(Lf);
      for (size_t k = 0; k < W; ++k)
        for (size_t n = 0; n < Lf; ++n)
          ip[k * Lf + n] = n == 0 ? W * Lf : k * Lf + n - 1;
      for (size_t n = 0; n < Lf; ++n) im[n] = n == 0 ? Lf : n;
      const Bits c = Bits(cnt);
      const Bits prev =
          c.flat().concat(zeros(1)).reindex(ip).reshape({W, Lf});
      const Bits step = Bits(mk).concat(zeros(1)).reindex(im);
      assert_zero(lanes(c.slice(0, 1, 0).reshape({Lf}) +
                      prev.slice(0, 1, 0).reshape({Lf}) + step),
                  "mark.count.low")
          .pin(bat);
      assert_zero(c.slice(1, W, 0) + prev.slice(1, W, 0) +
                      (prev.slice(0, W - 1, 0) &
                       (c.slice(0, W - 1, 0) + prev.slice(0, W - 1, 0))),
                  "mark.count.carry");
      std::vector<size_t> last(W);
      for (size_t k = 0; k < W; ++k) last[k] = k * Lf + Lf - 1;
      const BRef total = h.priv("mark.total", Bits(c.flat().reindex(last)));
      // total <= B = topen + tau - 1: the subtraction B - total leaves no
      // borrow. With b_0 = 0, the borrow out of bit k is total_k AND b_k
      // where B's bit is 1 and total_k OR b_k where it is 0; each is
      // committed, so the comparison stays of degree 2.
      const size_t bound = p.topen + tau - 1;
      if (bound >> W) fail("sdith: the opening bound exceeds the counter");
      Bits borrow;
      bool none = true;  // no borrow so far, whatever the witness
      for (size_t k = 0; k < W; ++k) {
        const Bits vk = Bits(total).slice(k, k + 1);
        if ((bound >> k) & 1) {
          if (!none)
            borrow = h.priv("mark.borrow" + std::to_string(k), vk & borrow);
        } else if (none) {
          borrow = vk;
          none = false;
        } else {
          borrow = h.priv("mark.borrow" + std::to_string(k),
                          vk + borrow + (vk & borrow));
        }
      }
      if (!none) assert_zero(borrow, "mark.bound");
    }

    // ------------------------------------------------------------ d. tree --
    auto block_const = [&](bool tree, std::function<uint32_t(size_t)> tweak) {
      const uint8_t top = prefix(tree);
      return A::constant(h,
                         A::key_last(16, N,
                                     [&](size_t k, size_t a) {
                                       const uint32_t t = tweak(k);
                                       return a < 3 ? uint8_t(t >> (8 * a))
                                                    : a == 15 ? top : uint8_t(0);
                                     }),
                         Shape{16, 8, N});
    };
    Bits outs;  // every tree group's outputs, [2, 16, 8, N] each, flat
    for (size_t g = 0; g < tau; ++g) {
      const std::string nm = "tree." + std::to_string(g);
      kt.push_back(h.priv(Bit{}, nm + ".key", Shape{16, 8, N}));
      ft.push_back(h.priv(Bit{}, nm + ".free", Shape{16, 8, N}));
      Bits out;
      if (g < lite) {
        const auto rk = A::schedule(h, nm, Bits(kt[g]));
        Bits both;
        for (size_t b = 0; b < 2; ++b) {
          const Bits ct = A::encrypt(
              h, nm + ".b" + std::to_string(b), rk,
              Bits(kept + block_const(true, [&](size_t k) {
                     return uint32_t(2 * (N * g + k) + b);
                   })));
          both = b == 0 ? ct : Bits(both.concat(ct, 0));
        }
        out = h.priv(nm + ".out", both, bat);
      } else {
        tree_out.push_back(h.priv(Bit{}, nm + ".out", Shape{32, 8, N}));
        out = tree_out.back();
      }
      outs = g == 0 ? Bits(out.flat()) : Bits(outs.concat(out.flat()));
    }
    // The seed link of the keys KEY and FREE ([16, 8, N]) whose key k is
    // node NODE(k).
    auto seed_link = [&](const std::string &name, const BRef &key,
                         const BRef &free, std::function<size_t(size_t)> node) {
      std::vector<size_t> ic(128 * N), im(128 * N);
      for (size_t i = 0; i < 128; ++i)
        for (size_t k = 0; k < N; ++k) {
          const size_t n = node(k), par = n >> 1;
          ic[i * N + k] =
              (par / N) * 256 * N + ((n & 1) * 128 + i) * N + par % N;
          im[i * N + k] = par;
        }
      const Bits out = outs.reindex(ic), m = Bits(mk).reindex(im);
      assert_zero(Bits(key).flat() + out + (m & (Bits(free).flat() + out)),
                  name);
    };
    for (size_t g = 0; g < tau; ++g)
      seed_link("tree." + std::to_string(g) + ".seed", kt[g], ft[g],
                [&](size_t k) { return N * g + k; });

    // ---------------------------------------------------------- e. leaves --
    std::vector<Bits> folds;  // [kappa + 1, 1152] per repetition
    Bits subs;                // the repetitions' commitment hashes
    const size_t VB = Par::kVoleBlocks, R = 128 * VB;
    for (size_t e = 0; e < tau; ++e) {
      const std::string nm = "leaf." + std::to_string(e);
      auto node = [&](size_t l) { return Lf + l * tau + e; };
      kl.push_back(h.priv(Bit{}, nm + ".key", Shape{16, 8, N}));
      fl.push_back(h.priv(Bit{}, nm + ".free", Shape{16, 8, N}));
      seed_link(nm + ".seed", kl[e], fl[e], node);
      Bits com, vole;
      if (e < lite) {
        const auto rk = A::schedule(h, nm, Bits(kl[e]));
        Bits cmt, stream;
        for (size_t b = 0; b < 2 + VB; ++b) {
          const Bits ct = A::encrypt(
              h, nm + ".b" + std::to_string(b), rk,
              Bits(kept +
                   (b < 2 ? block_const(true,
                                        [&](size_t l) {
                                          return uint32_t(2 * node(l) + b);
                                        })
                          : block_const(false, [&](size_t) {
                              return uint32_t(e << 16 | (b - 2));
                            }))));
          if (b < 2)
            cmt = b == 0 ? ct : Bits(cmt.concat(ct, 0));
          else
            stream = b == 2 ? ct : Bits(stream.concat(ct, 0));
        }
        // By leaf: [N, 256] and [N, R].
        std::vector<size_t> tc(N * 256), tm(N * 256), tv(N * R);
        for (size_t l = 0; l < N; ++l) {
          for (size_t q = 0; q < 256; ++q) {
            tc[l * 256 + q] = q * N + l;
            tm[l * 256 + q] = e * N + l;
          }
          for (size_t q = 0; q < R; ++q) tv[l * R + q] = q * N + l;
        }
        fc.push_back(h.priv(Bit{}, nm + ".cmt", Shape{N * 256}));
        const Bits ct = cmt.flat().reindex(tc);
        com = h.priv(nm + ".com",
                     ct + (ml.flat().reindex(tm) & (Bits(fc.back()) + ct)));
        vole = h.priv(nm + ".vole", Bits(stream.flat().reindex(tv)), bat);
      } else {
        leaf_com.push_back(h.priv(Bit{}, nm + ".com", Shape{N * 256}));
        leaf_vole.push_back(h.priv(Bit{}, nm + ".vole", Shape{N * R}));
        com = leaf_com.back();
        vole = leaf_vole.back();
      }
      {
        const Bits r2 = vole.reshape({N, R});
        Bits rows;
        for (size_t j = 0; j <= kappa; ++j) {
          std::vector<size_t> sel;
          for (size_t l = 0; l < N; ++l)
            if (j == kappa || ((host::gray(unsigned(l)) >> j) & 1))
              sel.push_back(l);
          const Bits row = Bits(r2.reindex(sel, 0).sum(0)).reshape({1, R});
          rows = j == 0 ? row : Bits(rows.concat(row, 0));
        }
        folds.push_back(h.priv(nm + ".fold", lanes(rows), bat));
      }
      const auto he = shake128(keccak, "com." + std::to_string(e),
                               sponge_input(constant_bytes({1}), com),
                               Par::kHash);
      subs = e == 0 ? Bits(he.out) : Bits(subs.concat(Bits(he.out)));
    }

    // ---------------------------------------------------------- f. hashes --
    const auto hcom = shake128(keccak, "hcom",
                               sponge_input(constant_bytes({1}), salt, subs),
                               Par::kHash);
    const auto haux =
        shake128(keccak, "haux",
                 sponge_input(constant_bytes({2}), hcom.out, Bits(corr).flat()),
                 Par::kHash);
    const size_t cols = L - Par::kCchk;
    const auto matrix = shake128(keccak, "cchk.matrix", sponge_input(haux.out),
                                 Par::kCchk * (cols / 8));

    // ----------------------------------------------------------- g. lines --
    // xi^i tiled: coordinate t is xi^(EXP(t)).
    auto powers = [&](size_t n, std::function<size_t(size_t)> exp) {
      std::vector<E> v(n);
      for (size_t t = 0; t < n; ++t) v[t] = iso.pow[exp(t)];
      return cst(std::move(v));
    };
    auto repeat = [&](const Val &x, size_t at, size_t n) {
      return Val(x.flat().reindex(std::vector<size_t>(n, at)));
    };
    Val delta_e;  // [tau]
    {
      std::vector<E> coef(db);
      for (size_t e = 0; e < tau; ++e)
        for (size_t j = 0; j < kappa; ++j) {
          coef[e * kappa + j] = iso.pow[e * kappa + j];
          if (j >= 1) f.add(coef[e * kappa + j], iso.pow[e * kappa + j - 1]);
        }
      delta_e = h.priv("delta1",
                       (Val(d).flat() * cst(coef)).reshape({tau, kappa}).sum(1),
                       gkr);
    }
    const Val delta1 = Val(delta_e.reshape({1, tau}).sum(1));  // [1]
    const auto d2ref =
        h.priv(Field{}, "delta2", Shape{1}, depends_on(pow_out),
               [pf, pi, p, positions](const std::vector<E> &bits) {
                 host::G g;
                 const auto pos = positions(*pf, bits);
                 for (size_t e = 0; e < p.tau; ++e)
                   for (unsigned j = 0; j < p.kappa; ++j)
                     if ((host::gray(pos[e]) >> j) & 1)
                       g ^= host::monomial(unsigned(e * p.kappa + j));
                 const E v = pi->embed(*pf, g);
                 return std::vector<E>{v == pf->zero() ? v : pf->invertf(v)};
               });
    const Val delta2 = Val(d2ref);
    assert_zero(delta1 * delta2 - cst({f.one()}), "delta.inverse").pin(gkr);

    Val q;  // [L]
    {
      Val sum;
      for (size_t e = 0; e < tau; ++e) {
        const Bits fold = folds[e].reshape({kappa + 1, R});
        const Val base =
            Val((Val(fold.slice(0, kappa, 0).slice(0, L, 1)).flat() *
                 powers(kappa * L,
                        [&](size_t t) { return e * kappa + t / L; }))
                    .reshape({kappa, L})
                    .sum(0));
        Bits u = fold.slice(kappa, kappa + 1, 0).reshape({R}).slice(0, L);
        if (e > 0) u = Bits(u + Bits(corr).slice(e - 1, e, 0).reshape({L}));
        const Val term = Val(base + repeat(delta_e, e, L) * Val(u));
        sum = e == 0 ? term : Val(sum + term);
      }
      q = h.priv("lines", sum, gkr);
    }

    // ----------------------------------------------- h. consistency check --
    const size_t C = Par::kCchk;
    std::vector<size_t> rep(C * cols);
    for (size_t t = 0; t < rep.size(); ++t) rep[t] = C + t % cols;
    const auto vref = h.priv(
        "cchk.v",
        q.slice(0, C) +
            (Val(Bits(matrix.out)).flat() * q.reindex(rep))
                .reshape({C, cols})
                .sum(1) +
            Val(Bits(cchk)) * repeat(delta1, 0, C),
        gkr);
    // The bits of committed elements of K, for a hash: [|x|, 128].
    auto bits_of = [&](const std::string &name,
                       const Ref<F, Field, Committed> &x, size_t n) {
      const BRef b =
          h.priv(Bit{}, name, Shape{n, 128}, depends_on(x),
                 [pf, pi](const std::vector<E> &vals) {
                   std::vector<E> out;
                   out.reserve(128 * vals.size());
                   for (const E &val : vals) {
                     const host::G g = pi->bits(*pf, val);
                     for (unsigned i = 0; i < 128; ++i)
                       out.push_back(g.bit(i) ? pf->one() : pf->zero());
                   }
                   return out;
                 });
      assert_zero(Val(x) - Bits(b).from_digits(iso.xi), name + ".value")
          .pin(gkr);
      return b;
    };
    const BRef vbits = bits_of("cchk.bits", vref, C);
    const auto hlines =
        shake128(keccak, "hlines",
                 sponge_input(constant_bytes({3}), haux.out, cchk,
                              Bits(vbits).flat(), in_pub),
                 Par::kHash);
    const size_t G = Par::kLimbs, Wn = Par::kW;
    const auto chall = shake128(keccak, "challenge", sponge_input(hlines.out),
                                16 * (G + Wn));
    const Val gamma = h.priv(
        "gamma", Bits(chall.out).reshape({G + Wn, 128}).from_digits(iso.xi),
        gkr);

    // ------------------------------------------------------------- PIOP --
    const size_t MI = Par::kMuxInputs, NI = Par::kInputs;
    const Val ctrl = h.priv(
        "mux.ctrl",
        q.slice(C, C + NI) * repeat(delta2, 0, NI) + Val(Bits(in_pub)), gkr);
    const auto hpub =
        h.pub(Field{}, "pk.h", Shape{Par::kN * G}, depends_on(pk),
              computes("sdith-h-limbs", {Par::kN, Par::kCodim}),
              [pf, pi](const std::vector<E> &bits) {
                const sigpop::ByteVec key = sigpop::bits_bytes(*pf, bits);
                const auto limbs = host::h_limbs(key.data());
                std::vector<E> out;
                out.reserve(limbs.size() * Par::kLimbs);
                for (const auto &col : limbs)
                  for (const host::G &g : col) out.push_back(pi->embed(*pf, g));
                return out;
              })
            .cache();
    const auto ypub =
        h.pub(Field{}, "pk.y", Shape{G}, depends_on(pk),
              computes("sdith-y-limbs", {Par::kCodim}),
              [pf, pi](const std::vector<E> &bits) {
                const sigpop::ByteVec key = sigpop::bits_bytes(*pf, bits);
                std::vector<E> out;
                for (const host::G &g : host::y_limbs(key.data()))
                  out.push_back(pi->embed(*pf, g));
                return out;
              })
            .cache();
    const host::MuxShape shape = host::mux_shape();
    // The first layer, linear in H: with cg[i][k][b] = c[i][k] gamma_b,
    //   node[i][j] = sum_b gamma_b H_b[col] + sum_{k, b} cg[i][k - 1][b]
    //                (H_b[col + k] + H_b[col]),  col = 185 i + 4 j.
    const size_t a0 = Par::kArity[0];
    Val cg;
    {
      std::vector<size_t> ic(Wn * (a0 - 1) * G), ig(ic.size());
      for (size_t i = 0; i < Wn; ++i)
        for (size_t k = 0; k + 1 < a0; ++k)
          for (size_t b = 0; b < G; ++b) {
            ic[(i * (a0 - 1) + k) * G + b] = i * MI + k;
            ig[(i * (a0 - 1) + k) * G + b] = b;
          }
      cg = h.priv("mux.cg", ctrl.reindex(ic) * gamma.reindex(ig), gkr);
    }
    Val nodes;
    {
      const size_t n1 = shape.in[1], slots = a0 * G;
      const size_t zl = G + Wn * (a0 - 1) * G, zh = Par::kN * G;
      std::vector<size_t> il(Wn * n1 * slots, zl), i1(il.size(), zh),
          i2(il.size(), zh);
      for (size_t i = 0; i < Wn; ++i)
        for (size_t j = 0; j < n1; ++j) {
          const size_t col = Par::kNpw * i + a0 * j;
          const size_t w = j + 1 < n1 ? a0 : shape.last[0];
          const size_t row = (i * n1 + j) * slots;
          for (size_t b = 0; b < G; ++b) {
            il[row + b] = b;
            i1[row + b] = col * G + b;
            for (size_t k = 1; k < w; ++k) {
              il[row + k * G + b] = G + (i * (a0 - 1) + k - 1) * G + b;
              i1[row + k * G + b] = (col + k) * G + b;
              i2[row + k * G + b] = col * G + b;
            }
          }
        }
      const Val left = Val(gamma.slice(0, G).concat(cg).concat(cst({zero_e})));
      const Val hz = Val(Val(hpub).concat(cst({zero_e})));
      nodes = h.priv("mux.l0",
                     (left.reindex(il) * (hz.reindex(i1) + hz.reindex(i2)))
                         .reshape({Wn * n1, slots})
                         .sum(1),
                     gkr);
    }
    // The other layers: out = in[ar j] + sum_k c_{k-1} (in[ar j + k] +
    // in[ar j]).
    const Val cz0 = Val(ctrl.concat(cst({zero_e})));
    size_t off = a0 - 1;
    for (size_t dd = 1; dd < Par::kDepth; ++dd) {
      const size_t ar = Par::kArity[dd], nin = shape.in[dd],
                   nout = shape.in[dd + 1];
      const size_t zn = Wn * nin;
      std::vector<size_t> b0(Wn * nout), ic(Wn * nout * (ar - 1), NI),
          ik(ic.size(), zn), i0(ic.size(), zn);
      for (size_t i = 0; i < Wn; ++i)
        for (size_t j = 0; j < nout; ++j) {
          const size_t w = j + 1 < nout ? ar : shape.last[dd];
          b0[i * nout + j] = i * nin + ar * j;
          for (size_t k = 1; k < w; ++k) {
            const size_t t = (i * nout + j) * (ar - 1) + k - 1;
            ic[t] = i * MI + off + k - 1;
            ik[t] = i * nin + ar * j + k;
            i0[t] = i * nin + ar * j;
          }
        }
      const Val nz = Val(nodes.concat(cst({zero_e})));
      nodes = h.priv("mux.l" + std::to_string(dd),
                     nz.reindex(b0) +
                         (cz0.reindex(ic) * (nz.reindex(ik) + nz.reindex(i0)))
                             .reshape({Wn * nout, ar - 1})
                             .sum(1),
                     gkr);
      off += ar - 1;
    }
    // res = <gamma, y> + sum_i root_i + sum_{i, d} gamma'_i xi^(32 d) U_{i,d}.
    Val res = Val((gamma.slice(0, G) * Val(ypub)).reshape({1, G}).sum(1)) +
              nodes.reshape({1, Wn}).sum(1);
    off = 0;
    for (size_t dd = 0; dd < Par::kDepth; ++dd) {
      const size_t ar = Par::kArity[dd];
      std::vector<size_t> ic(Wn * (ar - 1));
      for (size_t i = 0; i < Wn; ++i)
        for (size_t k = 0; k + 1 < ar; ++k)
          ic[i * (ar - 1) + k] = i * MI + off + k;
      const Val c = Val(ctrl.reindex(ic)).reshape({Wn, ar - 1});
      const Val low = Val(c.slice(0, ar - 2, 1)).flat();
      const Val s1 = Val((c.flat() * powers(Wn * (ar - 1), [&](size_t t) {
                           return t % (ar - 1);
                         }))
                             .reshape({Wn, ar - 1})
                             .sum(1));
      const Val s2 = Val((low * powers(Wn * (ar - 2), [&](size_t t) {
                           return (ar - 1) * (t % (ar - 2));
                         }))
                             .reshape({Wn, ar - 2})
                             .sum(1));
      const Val s3 = Val((low * powers(Wn * (ar - 2), [&](size_t t) {
                           return ar * (t % (ar - 2));
                         }))
                             .reshape({Wn, ar - 2})
                             .sum(1));
      const Val u =
          h.priv("mux.unitary" + std::to_string(dd), s1 * s2 + s3, gkr);
      res = Val(res + (gamma.slice(G, G + Wn) * u *
                       powers(Wn, [&](size_t) { return 32 * dd; }))
                          .reshape({1, Wn})
                          .sum(1));
      off += ar - 1;
    }
    const Val resv = h.priv("res", res, gkr);

    // alpha_1 = delta2 (alpha_2 + z_2) + delta2^2 (alpha_3 + z_1) + delta2^3
    // (alpha_4 + z_0) + res delta1.
    const Val alpha = Val(Bits(cz).from_digits(iso.xi));  // alpha_2, 3, 4
    const Val z = Val((q.slice(C + NI, L) *
                       powers(3 * 128, [](size_t t) { return t % 128; }))
                          .reshape({3, 128})
                          .sum(1));
    const Val e2 = h.priv("delta2.square", delta2 * delta2, gkr);
    const Val e3 = h.priv("delta2.cube", e2 * delta2, gkr);
    const auto a1 = h.priv(
        "alpha1",
        delta2 * (alpha.slice(0, 1) + z.slice(2, 3)) +
            e2 * (alpha.slice(1, 2) + z.slice(1, 2)) +
            e3 * (alpha.slice(2, 3) + z.slice(0, 1)) + resv * delta1,
        gkr);
    const BRef a1bits = bits_of("alpha1.bits", a1, 1);

    // ---------------------------------------------------------- i. h_piop --
    Bits hp;
    if (mode == Message::kPublic) {
      msg = h.pub(Bit{}, "msg", 8 * msg_bytes);
      hp = msg_bytes == 0
               ? Bits(shake128(keccak, "hpiop",
                               sponge_input(constant_bytes({4}), pk, hlines.out,
                                            Bits(a1bits).flat(),
                                            Bits(cz).flat()),
                               Par::kHash)
                          .out)
               : Bits(shake128(keccak, "hpiop",
                               sponge_input(constant_bytes({4}), pk, hlines.out,
                                            Bits(a1bits).flat(),
                                            Bits(cz).flat(), msg),
                               Par::kHash)
                          .out);
    } else {
      const size_t rate = kShake128.rate;
      buffer = rate * ((kHead + msg_bytes) / rate + 1);
      part = buffer - kHead;
      x = h.priv(Bit{}, "msg", 8 * part);
      flags = h.priv(Bit{}, "msg.in_message", buffer);
      hp = sponge_varlen(keccak, "hpiop", kShake128,
                         sponge_input(constant_bytes({4}), pk, hlines.out,
                                      Bits(a1bits).flat(), Bits(cz).flat(), x),
                         flags, Par::kHash, kHead, kHead + msg_bytes);
    }
    assert_zero(hp + Bits(hpiop), "hpiop.equal");
  }

  Assignment statement(const sigpop::ByteVec &key,
                       const sigpop::ByteVec &message) const {
    if (key.size() != Par::kPkBytes)
      throw std::runtime_error("sdith: the public key's length");
    Assignment st;
    st.set(pk, sigpop::byte_bits(env.hf, key));
    if (mode == Message::kPublic) {
      if (message.size() != msg_bytes)
        throw std::runtime_error("sdith: the public message's length");
      st.set(msg, sigpop::byte_bits(env.hf, message));
    }
    return st;
  }

  Assignment witness(const sigpop::ByteVec &message,
                     const sigpop::ByteVec &sig) const {
    const F &f = env.hf;
    const Params &p = set;
    host::Trace t;
    // The proof of work, the opening's size and the path's padding are
    // also the relation's or realized by construction (the header).
    if (!host::open_tree(p, sig, &t))
      throw std::runtime_error("sdith: the signature's opening is not valid");
    const size_t N = p.per_rep(), tau = p.tau, Lf = p.leaves();
    auto elts = [&](const std::vector<uint8_t> &bits) {
      std::vector<E> out(bits.size());
      for (size_t i = 0; i < bits.size(); ++i)
        out[i] = bits[i] ? f.one() : f.zero();
      return out;
    };
    auto field = [&](size_t at, size_t n) {
      return sigpop::byte_bits(
          f, sigpop::ByteVec(sig.begin() + at, sig.begin() + at + n));
    };
    Assignment w;
    w.set(sb, elts(A::key_last(16, N,
                               [&](size_t, size_t a) { return sig[a]; })));
    w.set(hpiop, field(p.hpiop_at(), Par::kHash));
    w.set(ctr, field(p.ctr_at(), 4));
    w.set(cz, field(p.cz_at(), 48));
    w.set(in_pub, field(p.in_at(), Par::kInputs / 8));
    w.set(cchk, field(p.cchk_at(), Par::kCchk / 8));
    w.set(corr, field(p.corr_at(), (tau - 1) * Par::kLBytes));
    const host::Block msalt = host::masked_salt(p, sig.data(), true);
    const host::Block vsalt = host::masked_salt(p, sig.data(), false);
    for (size_t g = 0; g < tau; ++g) {
      const auto seeds = elts(A::key_last(
          16, N, [&](size_t k, size_t a) { return t.node[N * g + k][a]; }));
      w.set(kt[g], seeds);
      w.set(ft[g], seeds);
      if (g >= lite) {
        // [2, 16, 8, N]: block b of node n is AES(seed_n, msalt | 2 n + b).
        std::vector<host::Block> out(2 * N);
        for (size_t k = 0; k < N; ++k) {
          const size_t n = N * g + k;
          const auto rk = sigpop::aes::expand(t.node[n]);
          for (size_t b = 0; b < 2; ++b)
            out[b * N + k] = sigpop::aes::encrypt(
                rk, host::tweaked(msalt, uint32_t(2 * n + b)));
        }
        w.set(tree_out[g - lite],
              elts(A::key_last(32, N, [&](size_t k, size_t a) {
                return out[(a / 16) * N + k][a % 16];
              })));
      }
    }
    for (size_t e = 0; e < tau; ++e) {
      auto node = [&](size_t l) { return Lf + l * tau + e; };
      const auto seeds = elts(A::key_last(
          16, N, [&](size_t l, size_t a) { return t.node[node(l)][a]; }));
      w.set(kl[e], seeds);
      w.set(fl[e], seeds);
      sigpop::ByteVec cmt;
      for (size_t l = 0; l < N; ++l)
        for (size_t b = 0; b < 2; ++b)
          cmt.insert(cmt.end(), t.node[2 * node(l) + b].begin(),
                     t.node[2 * node(l) + b].end());
      if (e < lite) {
        w.set(fc[e], sigpop::byte_bits(f, cmt));
      } else {
        w.set(leaf_com[e - lite], sigpop::byte_bits(f, cmt));
        sigpop::ByteVec stream;
        for (size_t l = 0; l < N; ++l) {
          const auto r = host::vole_stream(vsalt, t.node[node(l)], e);
          stream.insert(stream.end(), r.begin(), r.end());
        }
        w.set(leaf_vole[e - lite], sigpop::byte_bits(f, stream));
      }
    }
    if (mode == Message::kHidden) {
      if (message.size() > msg_bytes)
        throw std::runtime_error("sdith: a hidden message of at most MAX "
                                 "bytes");
      // The message, SHAKE's suffix at its end and 0x80 at the end of that
      // block, zeros.
      const size_t rate = lib::keccak::kShake128.rate;
      const size_t at = kHead + message.size();
      sigpop::ByteVec b(part, 0);
      std::copy(message.begin(), message.end(), b.begin());
      b[at - kHead] ^= lib::keccak::kShake128.suffix;
      b[rate * (at / rate + 1) - 1 - kHead] ^= 0x80;
      w.set(x, sigpop::byte_bits(f, b));
      w.set(flags, lib::message::length_flags(f, buffer, at));
    }
    return w;
  }
};

}  // namespace proofs::gordiehowe::examples::sdith

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SDITH_SDITH_H_
