// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: possession of an MQOM v3 signature (specification 3.0,
// Algorithm 4; the verifier of mqom_host.h, whose header states the
// algorithm and the notation used here), in one binary domain H, for the
// correlated-tree sets over GF(16) with K = GF(256).
//
// The whole signature is private, the opening challenge i* included, so
// the shape of the system does not depend on it. With R = tau repetitions,
// N leaves, and the nodes of a tree addressed by heap index (root 1, the
// leaves N .. 2 N - 1), the witness is
//
//   sig_id, salt, nonce                       the signature's head;
//   node[e][k], 2 <= k < 2 N                  every node of every tree;
//   ls_com[e][i], Delta_e, alpha1_e           the leaves' commitments and
//                                             the chunk's two vectors;
//
// all committed as bits. The path's seeds and the hidden leaf's commitment
// of the signature are among the nodes and the commitments; which ones is
// what the marks below say.
//
// Bits and elements. The ciphers run bit-sliced on committed bits
// (sigpop/aes_lanes.h): every S-box is a circuit of 32 AND gates whose
// products are committed bits of the Keccak batch, with the blocks on the
// lane axis and each key's schedule on lanes of its own. The tree, the
// commitments and the expansions are therefore predicates on bits in that
// batch, of degree at most 2. K = GF(256) is the AES field, so a byte is
// the element of K with the same bits, and sigpop::Embedding sends K into
// the domain's field F: steps 5 and 7 read committed bits as elements of
// K, and an element of GF(16) is lifted to K by the F_2-linear map of
// mqom_host.h's lift, applied to bits. (The first version ran the ciphers
// on GF(2^16) cells, aes_cells.h, which is kept as the measured
// alternative.)
//
// The relation, in the order of the verifier's steps:
//
//  1, 2. The grinding material is SHAKE128(05 || sig_id) in the Keccak
//     batch; the two ciphertexts c0, c1 under its keys (two bits of each
//     replaced by constants) are committed as bits; the first w - 1 bits of
//     c0 + c1 are zero; the challenge bytes are SHAKE128(06 || sig_id ||
//     nonce || c0 || c1), and bit j of i*_e is output bit 16 e + j.
//
//  3. Marks. mark[e][k] = [node k is on the path from the root to leaf N +
//     i*_e], a bit. For the two nodes of depth 1 it is an affine function
//     of the top bit of i*_e; below, the right child's
//     mark is committed with mark[2 q + 1] = mark[q] b for the bit b of
//     i*_e of that depth, and the left child's is mark[q] + mark[2 q + 1].
//     So the marks are the path's indicator, one node per depth.
//     Tree. For every node q of depth 1 .. log N - 1, with D = Enc(T(2, e
//     + 64 depth), node[q]) + psi(node[q]) (the cipher is computed for
//     every q, whatever its mark),
//       (1 + mark[q]) (node[2 q] + D) = 0,
//       (1 + mark[q]) (node[2 q + 1] + node[2 q] + node[q]) = 0,
//     byte by byte: the children of a node off the path are derived from
//     it.
//
//  4. Commitments. (1 + mark[N + i]) (ls_com[i] + SeedCommit(node[N + i]))
//     = 0: the commitment of every leaf but the hidden one is the leaf's.
//     Expansions. exp_i = SeedExpand(node[N + i]) for every leaf, the
//     hidden one included.
//
//  5. Evaluations. r = omega_{i*} is linear in the bits of i*. The first n
//     / 2 bytes of the expansions are summed into log N + 1 buckets,
//       D_t = sum over the leaves i whose omega_i has bit t,  D_S = sum
//       over all leaves,
//     committed as bits (the expansions' cipher blocks are committed first,
//     so that a bucket is a sum of at most N committed bits). Since
//     omega_i = sum_t [bit t of omega_i] xi^t and lift is additive,
//       vx = sum_t xi^t lift(D_t) + r lift(D_S + Delta),
//       vu = sum_i omega_i ubar_i + r sum_i ubar_i
//     are the verifier's sums with the hidden leaf added, whose term is (r
//     + omega_{i*}) exp_{i*} = 0 whatever the witness holds there; vu comes
//     from the same buckets of the u part, read as elements of K. vx and
//     vu are committed elements of F.
//
//  6. com1_e = SHAKE128(07 || e || salt || ls_com || Delta_e) in the batch.
//
//  7. Gamma_e = SHAKE128(08 || com1_e). The products of all pairs of (vx,
//     r) are committed; vz is the image of the pairs under a public matrix
//     of the key (row i holds A_i's triangle, b_i against the products r
//     vx_j, and y_i against r^2; a cached public computation), an affine
//     predicate; and alpha0_e, committed as bits, satisfies
//       alpha0 = vu + Gamma vz + r alpha1
//     as elements of K in F.
//
//  8. Hash_4(Hash_2(pk || com1 || Hash_1(alphas)) || Hash_3(msg)) = sig_id,
//     the three outer calls in the batch. With a public message Hash_3 is
//     a public computation; with a hidden message of private length (0 to
//     MAX bytes) it is a sponge call of private length whose buffer starts
//     with the public byte 03.
//
// No predicate reads a verifier challenge: every equation above is exact.
//
// Soundness. From a satisfying witness take the signature sig_id || salt
// || nonce || chunks with path_e the siblings of the marked nodes,
// out_ls_com_e = ls_com[e][i*_e], and the witness's Delta_e and alpha1_e.
// The verifier's steps 1 and 2 compute the same i*. By induction on the
// depth, the verifier's node k equals node[e][k] for every k off the path:
// a node off the path with its parent on it is a sibling, so it is the
// signature's; with its parent off the path it is derived from the
// parent, by the tree predicates on this side and by step 3 on the
// verifier's. So the opened leaves agree, hence their commitments and
// expansions, com1, the evaluations (the hidden leaf does not contribute)
// and alpha0. The witness's values on the path constrain nothing: the root
// is not a variable, and the path's nodes are read only by predicates
// multiplied by 1 + mark = 0 and by the cancelled term of step 5. The
// bit-sliced ciphers need no hypothesis on their inputs: their outputs are
// AES of whatever bits they read. Completeness: the prover sets the path's
// nodes to zero, as the reference does for the hidden leaf.
//
// The verifier accepts exactly the signatures of the set's length that
// pass steps 1 and 8, and every byte string parses, so the relation is the
// reference verifier's acceptance set; the hidden message adds the bound
// MAX on its length.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MQOM_MQOM_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MQOM_MQOM_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/ct.h"
#include "gordiehowe/examples/mqom/aes_cells.h"
#include "gordiehowe/examples/mqom/mqom_host.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/aes.h"
#include "gordiehowe/examples/sigpop/aes_lanes.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/lib/message.h"
#include "gordiehowe/ops/operators.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::mqom {

using sigpop::Message;

// X of N coordinates with each repeated WIDTH times along a new trailing
// axis: [N, WIDTH], flat.
template <class F, class T>
auto spread(const Expr<F, T>& x, size_t width) {
  const size_t n = x.size();
  std::vector<size_t> idx(n * width);
  for (size_t i = 0; i < idx.size(); ++i) idx[i] = i / width;
  return x.flat().reindex(idx);
}

// The proof of possession at the parameter set P of the proof system, for
// the MQOM parameters SET, with the message public (exactly MSG_BYTES
// bytes) or hidden (at most MSG_BYTES bytes). REPS, when below tau, builds
// a PARTIAL system for measurements: steps 1 to 7 on the first REPS
// repetitions and no step 8. It is not a proof of possession.
template <class P>
struct Pop {
  using F = typename P::HashField;
  using E = typename F::Elt;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<F, Bit>;
  using Val = Expr<F, Field>;

  Params set;
  Message mode;
  size_t msg_bytes;
  size_t reps;
  HashEnv<P> env;
  sigpop::Embedding<F> k256;
  size_t msg_part = 0;  // hidden messages: the buffer's bytes after 03
  Sys sys;
  Ref<F, Bytes, Public> pk;
  Ref<F, Bytes, Public> msg;  // public messages
  Ref<F, Bit, Committed> sig_id, salt, nonce;
  Ref<F, Bit, Committed> nodes, ls_com, delta, alpha1;
  Ref<F, Bit, Committed> x, flags;  // hidden messages

  static constexpr size_t kRate = lib::keccak::kShake128.rate;

  Pop(const Params& params, Message message, size_t bytes, size_t repetitions)
      : set(params),
        mode(message),
        msg_bytes(bytes),
        reps(repetitions),
        k256(env.hf, sigpop::kGF256),
        sys(std::string("gh-sigpop-") + params.name + "-" +
            sigpop::message_name(message) +
            (repetitions == params.tau
                 ? std::string()
                 : "-partial" + std::to_string(repetitions)) +
            "-v1") {
    using namespace lib::keccak;
    if (reps == 0 || reps > set.tau) fail("mqom: the repetitions");
    const F& f = env.hf;
    const F* pf = &f;
    const Params p = set;
    const sigpop::Embedding<F> emb = k256;
    auto& h = sys.domain(sigpop::hash_profile<P>(env), "H");
    const size_t R = reps, N = p.leaves(), L = p.log_n, n = p.n;
    const size_t mh = p.mhat(), eta = p.eta(), X = p.exp_blocks();
    const size_t sb = kSeedBytes, seed = 8 * kSeedBytes, xb = p.x_bytes();
    auto bytes_of = [&](std::vector<uint8_t> b) {
      return constant_input(h, constant_bytes(std::move(b)));
    };
    // The constant bytes B as elements of K, of shape SHAPE.
    auto elements = [&](const std::vector<uint8_t>& b, Shape shape) {
      std::vector<E> v(b.size());
      for (size_t i = 0; i < b.size(); ++i) v[i] = k256.embed[b[i]];
      return Val(h.constant(v, std::move(shape)));
    };

    pk = h.pub_bytes("pk", p.pk_bytes());
    sig_id = h.priv(Bit{}, "sig.id", 8 * kDigestBytes);
    salt = h.priv(Bit{}, "sig.salt", seed);
    nonce = h.priv(Bit{}, "sig.nonce", 8 * kNonceBytes);
    nodes = h.priv(Bit{}, "sig.nodes", Shape{R, 2 * N - 2, seed});
    ls_com = h.priv(Bit{}, "sig.ls_com", Shape{R, N, 2 * seed});
    delta = h.priv(Bit{}, "sig.delta", Shape{R, 8 * p.delta_bytes()});
    alpha1 = h.priv(Bit{}, "sig.alpha1", Shape{R, 8 * eta});

    const auto keccak = keccak_batch(h, "keccak");

    // Bit-sliced AES (sigpop/aes_lanes.h) with the blocks on the lane axis.
    using Lanes = sigpop::AesLanes<F>;
    // The blocks X ([B, 128]) as [16, 8, K]: K the next multiple of 64, the
    // lanes past B copies of the last block.
    auto to_lanes = [](const Bits& x, size_t B) {
      const size_t K = 64 * ((B + 63) / 64);
      std::vector<size_t> idx(128 * K);
      for (size_t q = 0; q < 128; ++q)
        for (size_t k = 0; k < K; ++k)
          idx[q * K + k] = std::min(k, B - 1) * 128 + q;
      return Bits(x.flat().reindex(idx).reshape({16, 8, K}));
    };
    // The first B lanes of X ([16, 8, K]) as blocks, [B, 128].
    auto from_lanes = [](const Bits& x, size_t B) {
      const size_t K = x.dims().at(2);
      std::vector<size_t> idx(B * 128);
      for (size_t i = 0; i < B; ++i)
        for (size_t q = 0; q < 128; ++q) idx[i * 128 + q] = q * K + i;
      return Bits(x.flat().reindex(idx).reshape({B, 128}));
    };
    // The committed bits NAME equal to the GF(2)-linear expression X of
    // committed bits, in the bit batch: the double complement keeps the
    // predicate out of the affine rows, which cost a row per bit.
    auto linear = [&](const std::string& name, const Bits& x) {
      return Bits(h.priv(name, Bits(~Bits(~x)), Placement::kBatch));
    };

    // AES-128 of BLOCKS under the indexed KEYS. Pad the tree at its
    // head so heap index q occupies lane bit q % 64. From level six
    // onwards, each key then covers whole lanes. Commit one copy of each
    // distinct lane of a round key, tied to the schedule in the bit batch.
    // Every use in the cipher is now an aligned, whole-lane read.
    auto aes = [&](const std::string& name, const Bits& keys, size_t Q,
                   const Bits& blocks, const std::vector<size_t>& key_of) {
      const size_t B = key_of.size(), K = 64 * ((B + 63) / 64), pad = K - B;
      const auto rk = Lanes::schedule(h, name + ".key", to_lanes(keys, Q));
      using Lane = std::array<size_t, 64>;
      std::map<Lane, size_t> lanes;
      std::vector<size_t> gather, use, rows;
      for (size_t l = 0; l < K; l += 64) {
        Lane lane;
        for (size_t j = 0; j < 64; ++j) {
          const size_t row = l + j < pad ? 0 : l + j - pad;
          rows.push_back(row);
          lane[j] = key_of[row];
        }
        auto [it, fresh] = lanes.emplace(lane, gather.size());
        if (fresh) gather.insert(gather.end(), lane.begin(), lane.end());
        for (size_t j = 0; j < 64; ++j) use.push_back(it->second + j);
      }
      std::array<Bits, 11> rkb;
      for (size_t i = 0; i < rkb.size(); ++i) {
        const Bits x = linear(name + ".lane" + std::to_string(i),
                              Bits(rk[i].reindex(gather, 2)));
        rkb[i] = Bits(x.reindex(use, 2));
      }
      const Bits in = to_lanes(Bits(blocks.reindex(rows, 0)), K);
      return Bits(from_lanes(Lanes::encrypt(h, name, rkb, in), K)
                      .slice(pad, K, 0));
    };

    // Steps 1 and 2: grinding and the challenge.
    const auto material = shake128(
        keccak, "grind", sponge_input(constant_bytes({kHashGrinding}), sig_id),
        kGrindBytes);
    const Bits gm = Bits(material.out);
    const size_t gb = 8 * (kSeedBytes - kNonceBytes);
    Bits ciphers;
    {
      const Bits plain = gm.slice(0, gb)
                             .concat(Bits(nonce))
                             .concat(gm.slice(gb, 2 * gb))
                             .concat(Bits(nonce));
      // The top two bits of a key's last byte: 10 for k0, 11 for k1.
      const Bits keys =
          gm.slice(2 * gb, 2 * gb + seed - 2)
              .concat(h.constant(Bit{}, std::vector<uint64_t>{0, 1}, Shape{2}))
              .concat(gm.slice(2 * gb + seed, 2 * gb + 2 * seed - 2))
              .concat(h.constant(Bit{}, std::vector<uint64_t>{1, 1}, Shape{2}));
      const auto rk = Lanes::schedule(h, "grind.aes.key",
                                      to_lanes(Bits(keys.reshape({2, seed})), 2));
      const Bits c = from_lanes(
          Lanes::encrypt(h, "grind.aes", rk,
                         to_lanes(Bits(plain.reshape({2, seed})), 2)), 2);
      ciphers = Bits(h.priv("grind.c", Bits(c.flat()), Placement::kBatch));
    }
    if (p.w > 1)
      assert_zero(
          ciphers.slice(0, p.w - 1) + ciphers.slice(seed, seed + p.w - 1),
          "grind.zero");
    const auto challenge = shake128(
        keccak, "challenge",
        sponge_input(constant_bytes({kHashChallenge}), sig_id, nonce, ciphers),
        p.challenge_bytes());
    // Bit j of i*_e, [R L].
    std::vector<size_t> ib_idx(R * L);
    for (size_t e = 0; e < R; ++e)
      for (size_t j = 0; j < L; ++j) ib_idx[e * L + j] = 16 * e + j;
    const Bits ibits = Bits(challenge.out).reindex(ib_idx);

    // psi on the last axis of V ([.., 128]).
    auto psi = [&](const Bits& v) {
      const Bits l = v.slice(0, seed / 2, 1);
      return Bits(Bits(l + v.slice(seed / 2, seed, 1)).concat(l, 1));
    };
    // Steps 3 and 4, a repetition at a time (the repetitions' predicates
    // then share their templates). Per repetition, the keys are the tree's
    // levels 1 .. L - 1, the two of SeedCommit and the X of SeedExpand; the
    // blocks are the N - 2 inner nodes, then the N leaves under each of the
    // 2 + X leaf keys.
    const size_t nkeys = (L - 1) + 2 + X;
    const size_t EB = 8 * p.exp_bytes();
    const Bits saltb = Bits(salt);
    Bits folds;  // [R, L + 1, EB]
    for (size_t e = 0; e < R; ++e) {
      const std::string tag = "." + std::to_string(e);
      const Bits nd = Bits(Bits(nodes).slice(e, e + 1, 0).reshape({2 * N - 2, seed}));
      // The marks: level d holds the nodes 2^d .. 2^(d+1) - 1.
      auto ibit = [&](size_t j) {
        return Bits(ibits.slice(e * L + j, e * L + j + 1));
      };
      std::vector<Bits> level;  // level[d - 1] is [2^d]
      {
        const Bits top = ibit(L - 1);
        level.push_back(Bits(Bits(~top).concat(top)));
      }
      for (size_t d = 1; d < L; ++d) {
        const size_t width = size_t{1} << d;
        const Bits b = ibit(L - 1 - d).reindex(std::vector<size_t>(width, 0));
        const Bits right = Bits(h.priv(
            "mark" + tag + ".depth" + std::to_string(d + 1), level.back() & b));
        level.push_back(Bits(Bits(level.back() + right)
                                 .reshape({width, 1})
                                 .concat(right.reshape({width, 1}), 1)
                                 .reshape({2 * width})));
      }
      Bits mark = level[0];
      for (size_t d = 1; d < L; ++d) mark = Bits(mark.concat(level[d]));
      const Bits open = Bits(~mark);  // [2 N - 2]

      // The ciphers.
      std::vector<uint64_t> tw;
      auto tweak = [&](uint8_t sel, size_t v) {
        const uint32_t t = uint32_t(sel) + 4 * uint32_t(v);
        for (unsigned q = 0; q < 16; ++q) tw.push_back((t >> q) & 1);
      };
      for (size_t d = 1; d < L; ++d) tweak(kSelTree, e + 64 * d);
      tweak(kSelCommit0, e);
      tweak(kSelCommit1, e);
      for (size_t t = 0; t < X; ++t) tweak(kSelExpand, e + 64 * t);
      const Bits keys =
          Bits(sigpop::repeated(Bits(saltb.slice(0, seed - 16)), nkeys)
                   .reshape({nkeys, seed - 16})
                   .concat(h.constant(Bit{}, tw, Shape{nkeys, 16}), 1));
      std::vector<size_t> key_of, src;
      for (size_t k = 2; k < N; ++k) {
        size_t d = 0;
        while ((k >> (d + 1)) != 0) ++d;
        key_of.push_back(d - 1);
        src.push_back(k - 2);
      }
      for (size_t c = 0; c < 2 + X; ++c)
        for (size_t i = 0; i < N; ++i) {
          key_of.push_back((L - 1) + c);
          src.push_back((N - 2) + i);
        }
      const Bits ct =
          aes("blc" + tag, keys, nkeys, Bits(nd.reindex(src, 0)), key_of);
      {
        // The tree: parents q = 2 .. N - 1 at rows q - 2.
        std::vector<size_t> left, right;
        for (size_t q = 2; q < N; ++q) {
          left.push_back(2 * q - 2);
          right.push_back(2 * q - 1);
        }
        const Bits parent = nd.slice(0, N - 2, 0);
        const Bits lc = nd.reindex(left, 0), rc = nd.reindex(right, 0);
        const Bits free =
            Bits(spread(Bits(open.slice(0, N - 2)), seed).reshape({N - 2, seed}));
        assert_zero(free & (lc + ct.slice(0, N - 2, 0) + psi(parent)),
                    "tree" + tag + ".left");
        assert_zero(free & (rc + lc + parent), "tree" + tag + ".right");
      }
      const Bits leaves = nd.slice(N - 2, 2 * N - 2, 0);  // [N, 128]
      auto leaf_cipher = [&](size_t c) {
        return Bits(ct.slice((N - 2) + c * N, (N - 2) + (c + 1) * N, 0));
      };
      {
        // Step 4, the commitments.
        const Bits pl = psi(leaves);
        const Bits want =
            Bits(Bits(leaf_cipher(0) + pl).concat(Bits(leaf_cipher(1) + pl), 1));
        const Bits have =
            Bits(Bits(ls_com).slice(e, e + 1, 0).reshape({N, 2 * seed}));
        const Bits free = Bits(spread(Bits(open.slice(N - 2, 2 * N - 2)), 2 * seed)
                                   .reshape({N, 2 * seed}));
        assert_zero(free & (have + want), "commit" + tag);
      }
      // The expansions, [N, EB]: the seed, then the committed stream.
      Bits str = leaves;
      if (EB > seed) {
        Bits tail;
        for (size_t t = 1; t < X; ++t) {
          const Bits piece = Bits(leaf_cipher(2 + t) + leaf_cipher(2));
          tail = t == 1 ? piece : Bits(tail.concat(piece, 1));
        }
        str = Bits(str.concat(
            Bits(h.priv("exp" + tag, Bits(tail.slice(0, EB - seed, 1)),
                        Placement::kBatch)),
            1));
      }
      // Step 5's buckets: bucket t < L sums the leaves whose omega has bit
      // t, bucket L all of them.
      Bits fold;
      for (size_t t = 0; t <= L; ++t) {
        std::vector<size_t> in;
        for (size_t i = 0; i < N; ++i)
          if (t == L || ((host::omega(i) >> t) & 1)) in.push_back(i);
        const Bits piece = Bits(Bits(str.reindex(in, 0)).sum(0).reshape({1, EB}));
        fold = t == 0 ? piece : Bits(fold.concat(piece, 0));
      }
      const Bits fd =
          linear("eval.fold" + tag, fold).reshape({1, L + 1, EB});
      folds = e == 0 ? fd : Bits(folds.concat(fd, 0));
    }

    // Step 5. r = omega_{i*}, [R].
    std::vector<uint8_t> rcoef(R * L);
    for (size_t e = 0; e < R; ++e)
      for (size_t j = 0; j < L; ++j)
        rcoef[e * L + j] = host::omega(size_t{1} << j);
    const Val r =
        (Val(ibits).reshape({R, L}) * elements(rcoef, Shape{R, L})).sum(1);
    // Elements of GF(16) lifted, bit b to lift(2^b): [.., 4 count] -> flat.
    auto lifted = [&](const Bits& v) {
      std::vector<E> lift4(4);
      for (unsigned b = 0; b < 4; ++b)
        lift4[b] = k256.embed[host::lift(uint8_t(1u << b))];
      return (Val(v.reshape({v.size() / 4, 4})) * h.constant(lift4, Shape{4}))
          .sum(1);
    };
    const Val folded =
        lifted(Bits(folds.slice(0, 8 * xb, 2))).reshape({R, L + 1, n});
    std::vector<uint8_t> xi(R * L * n), xiu(R * L * eta);
    for (size_t e = 0; e < R; ++e)
      for (size_t t = 0; t < L; ++t) {
        for (size_t c = 0; c < n; ++c)
          xi[(e * L + t) * n + c] = uint8_t(1u << t);
        for (size_t c = 0; c < eta; ++c)
          xiu[(e * L + t) * eta + c] = uint8_t(1u << t);
      }
    // Delta as n lifted elements: zero on the first 2 * kSeedBytes.
    const Val dl =
        Val(h.constant(std::vector<E>(R * 2 * sb, f.zero()), Shape{R, 2 * sb}))
            .concat(lifted(Bits(delta)).reshape({R, n - 2 * sb}), 1);
    const auto vx =
        h.priv("eval.x",
               (folded.slice(0, L, 1) * elements(xi, Shape{R, L, n})).sum(1) +
                   spread(r, n).reshape({R, n}) *
                       (folded.slice(L, L + 1, 1).reshape({R, n}) + dl));
    // The u part: elements of K, by the same buckets.
    const Val fu = Val(Bits(folds.slice(8 * xb, 8 * (xb + eta), 2))
                           .reshape({R, L + 1, eta, 8})
                           .from_digits(k256.root));
    const auto vu = h.priv(
        "eval.u",
        (fu.slice(0, L, 1) * elements(xiu, Shape{R, L, eta})).sum(1) +
            spread(r, eta).reshape({R, eta}) *
                fu.slice(L, L + 1, 1).reshape({R, eta}));

    // Step 6.
    std::vector<SpongeCall<F>> com1;
    for (size_t e = 0; e < R; ++e)
      com1.push_back(
          shake128(keccak, "com1." + std::to_string(e),
                   sponge_input(constant_bytes({kHashCom1, uint8_t(e)}), salt,
                                Bits(ls_com).slice(e, e + 1, 0).flat(),
                                Bits(delta).slice(e, e + 1, 0).flat()),
                   kDigestBytes));

    // Step 7. The pairs (j, k), k <= j, of ext = (vx, r), row-major.
    const size_t np = (n + 1) * (n + 2) / 2;
    const auto matrix =
        h.pub(Field{}, "pk.system", Shape{mh, np}, depends_on(pk),
              computes("mqom-system", {n, mh}),
              [p, emb, pf, np](const std::vector<uint8_t>& keyb) {
                const F& f = *pf;
                const size_t n = p.n, mh = p.mhat();
                host::Equations eq;
                try {
                  eq = host::expand_equations(p, keyb);
                } catch (const std::invalid_argument& e) {
                  throw StatementRefused(e.what());
                }
                std::vector<E> out(mh * np, f.zero());
                for (size_t i = 0; i < mh; ++i) {
                  size_t at = i * np;
                  for (size_t j = 0; j < n; ++j)
                    for (size_t k = 0; k <= j; ++k)
                      out[at++] = emb.embed[eq.a[(i * n + j) * n + k]];
                  for (size_t k = 0; k < n; ++k)
                    out[at++] = emb.embed[eq.b[i * n + k]];
                  out[at++] = emb.embed[keyb[2 * kSeedBytes + i]];
                }
                return out;
              })
            .cache();
    std::vector<size_t> pj, pkk;
    for (size_t j = 0; j <= n; ++j)
      for (size_t k = 0; k <= j; ++k) {
        pj.push_back(j);
        pkk.push_back(k);
      }
    const Val ext = Val(vx).concat(r.reshape({R, 1}), 1);  // [R, n + 1]
    const auto pairs =
        h.priv("piop.pairs", ext.reindex(pj, 1) * ext.reindex(pkk, 1));
    Bits gamma_bits;
    Val vz;
    for (size_t e = 0; e < R; ++e) {
      const auto g =
          shake128(keccak, "gamma." + std::to_string(e),
                   sponge_input(constant_bytes({kHashGamma}), com1[e].out),
                   p.gamma_bytes());
      const auto z =
          h.priv("piop.vz." + std::to_string(e),
                 ops::RowDot(matrix)(Val(pairs).slice(e, e + 1, 0).flat()));
      gamma_bits = e == 0 ? Bits(g.out) : Bits(gamma_bits.concat(Bits(g.out)));
      vz = e == 0 ? Val(z) : Val(vz.concat(Val(z)));
    }
    const Val gamma =
        gamma_bits.reshape({R, eta, mh, 8}).from_digits(k256.root);
    // vz against every row of Gamma, [R, eta, mh].
    std::vector<size_t> vz_idx(R * eta * mh);
    for (size_t e = 0; e < R; ++e)
      for (size_t t = 0; t < eta; ++t)
        for (size_t i = 0; i < mh; ++i)
          vz_idx[(e * eta + t) * mh + i] = e * mh + i;
    const Val vz_rows = vz.reindex(vz_idx).reshape({R, eta, mh});
    const Val a1 = Bits(alpha1).reshape({R, eta, 8}).from_digits(k256.root);
    const Val rs = spread(r, eta).reshape({R, eta});
    // alpha0's bytes, committed as bits: the hash of step 8 reads them.
    const Val a0 = Val(vu) + rs * a1 + (gamma * vz_rows).sum(2);
    const auto unembed = std::make_shared<Unembed<F>>(f, k256);
    const auto alpha0 =
        h.priv(Bit{}, "piop.alpha0", Shape{R, 8 * eta}, depends_on(a0),
               [pf, unembed](const std::vector<E>& v) {
                 return sigpop::byte_bits(*pf, unembed->bytes(v));
               });
    assert_zero(Bits(alpha0).reshape({R, eta, 8}).from_digits(k256.root) + a0,
                "piop.alpha");

    // The message's digest.
    Bits digest;
    if (mode == Message::kPublic && msg_bytes == 0) {
      digest = bytes_of(host::message_digest({}));
    } else if (mode == Message::kPublic) {
      msg = h.pub_bytes("msg", msg_bytes);
      digest = h.pub(Bit{}, "msg.digest", 8 * kDigestBytes, depends_on(msg),
                     computes("mqom-message-digest", {}),
                     [pf](const std::vector<uint8_t>& mb) {
                       return sigpop::byte_bits(*pf, host::message_digest(mb));
                     });
    } else {
      // The buffer 03 || message || padding in whole blocks.
      msg_part = kRate * ((1 + msg_bytes) / kRate + 1) - 1;
      x = h.priv(Bit{}, "msg", 8 * msg_part);
      flags = h.priv(Bit{}, "msg.in_message", 1 + msg_part);
      digest = sponge_varlen(keccak, "msg.digest", kShake128,
                             sponge_input(constant_bytes({kHashMessage}), x),
                             flags, kDigestBytes, 1, 1 + msg_bytes);
    }
    if (reps != p.tau) return;

    // Step 8.
    Bits alphas = bytes_of({kHashCom2});
    Bits com1s = h.pub(Bit{}, "pk.bits", 8 * p.pk_bytes(), depends_on(pk),
                       computes("mqom-pk-bits", {}),
                       [pf](const std::vector<uint8_t>& keyb) {
                         return sigpop::byte_bits(*pf, keyb);
                       });
    for (size_t e = 0; e < R; ++e) {
      alphas = alphas.concat(Bits(alpha0).slice(e, e + 1, 0).flat())
                   .concat(Bits(alpha1).slice(e, e + 1, 0).flat());
      com1s = com1s.concat(Bits(com1[e].out));
    }
    const auto com2 = shake128(keccak, "com2", alphas, kDigestBytes);
    const auto presig =
        shake128(keccak, "presig",
                 sponge_input(constant_bytes({kHashPresig}), com1s, com2.out),
                 kDigestBytes);
    const auto check =
        shake128(keccak, "sig_id",
                 sponge_input(constant_bytes({kHashSigId}), presig.out, digest),
                 kDigestBytes);
    assert_zero(Bits(check.out) + Bits(sig_id), "sig_id.match");
  }

  Assignment statement(const ByteVec& key, const ByteVec& message) const {
    Assignment st;
    st.set(pk, key);
    if (mode == Message::kPublic) {
      if (message.size() != msg_bytes)
        throw std::runtime_error("mqom: the public message's length");
      if (msg_bytes > 0) st.set(msg, message);
    }
    return st;
  }
  // The witness of the signature SIG: the head, and the verifier's trees
  // and commitments with zeros on the hidden paths.
  Assignment witness(const ByteVec& message, const ByteVec& sig) const {
    host::Transcript t;
    if (!host::open(set, sig, &t))
      throw std::runtime_error("mqom: the signature's length");
    const F& f = env.hf;
    const size_t N = set.leaves();
    Assignment w;
    w.set(sig_id, sigpop::byte_bits(f, t.sig_id));
    w.set(salt, sigpop::byte_bits(f, t.salt));
    w.set(nonce, sigpop::byte_bits(f, t.nonce));
    ByteVec nb, cb, db, ab;
    for (size_t e = 0; e < reps; ++e) {
      for (size_t k = 2; k < 2 * N; ++k)
        nb.insert(nb.end(), t.nodes[e][k].begin(), t.nodes[e][k].end());
      cb.insert(cb.end(), t.ls_com[e].begin(), t.ls_com[e].end());
      db.insert(db.end(), t.delta[e].begin(), t.delta[e].end());
      ab.insert(ab.end(), t.alpha1[e].begin(), t.alpha1[e].end());
    }
    w.set(nodes, sigpop::byte_bits(f, nb));
    w.set(ls_com, sigpop::byte_bits(f, cb));
    w.set(delta, sigpop::byte_bits(f, db));
    w.set(alpha1, sigpop::byte_bits(f, ab));
    if (mode == Message::kHidden) {
      if (message.size() > msg_bytes)
        throw std::runtime_error("mqom: a hidden message beyond the maximum");
      // The message's part: the suffix after the message and 0x80 at the
      // end of that block (FIPS 202's pad10*1), buffer byte j at part byte
      // j - 1; no branch reads the length.
      ByteVec part = message;
      part.resize(msg_part, 0);
      const uint64_t at = 1 + message.size();
      const uint64_t end =
          kRate * (uint64_t(ct::Divisor64(kRate).divmod(at).q) + 1) - 1;
      for (size_t i = 0; i < msg_part; ++i) {
        part[i] ^= uint8_t(lib::keccak::kShake128.suffix &
                           ct::mask(ct::eq(uint64_t(i) + 1, at)));
        part[i] ^= uint8_t(0x80 & ct::mask(ct::eq(uint64_t(i) + 1, end)));
      }
      w.set(x, sigpop::byte_bits(f, part));
      w.set(flags, lib::message::length_flags(f, 1 + msg_part, at));
    }
    return w;
  }
};

}  // namespace proofs::gordiehowe::examples::mqom

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MQOM_MQOM_H_
