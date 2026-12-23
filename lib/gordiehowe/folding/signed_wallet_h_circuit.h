// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_H_CIRCUIT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_H_CIRCUIT_H_

#include <array>
#include <cstdint>
#include <span>
#include <vector>

#include "gf2k/gf2_128.h"
#include "gordiehowe/folding/independent_sha256.h"
#include "gordiehowe/lib/sha256.h"
#include "merkle/merkle_commitment.h"

namespace proofs::gordiehowe::folding {

// A V2 binary opening is already over the native GH hash field. Reuse
// the SHA gadget's batched compression table for all columns in the proof.
class SignedWalletHCircuit {
 public:
  using F = GF2_128<>;
  using E = F::Elt;
  using Digest = BasicDigest<SHA256>;
  using Assignment = ConstraintSystem<SHA256, F>::Assignment;
  static constexpr size_t kQueries = 34, kSent = 54, kWords = kSent + 2;
  static constexpr size_t kNonce = 64;
  static constexpr size_t kColumnBytes = kNonce + kWords * F::kBytes;
  using Column = std::array<uint8_t, kColumnBytes>;

  struct Opening {
    Digest digest;
    std::array<E, kSent> coeff;
    std::array<E, kSent + 1> beta;
    E r_target, f_target;
  };

  SignedWalletHCircuit(Domain<F>& h, size_t count)
      : count_(count),
        context_(h.pub(Bit{}, "context", 256)),
        leaves_(h.pub(Bit{}, "bound-leaves", Shape{count, 256})),
        coeff_(h.pub(Field{}, "R-weights", Shape{count, kSent})),
        beta_(h.pub(Field{}, "F-weights", Shape{count, kSent + 1})),
        r_(h.pub(Field{}, "R-target", count)),
        f_(h.pub(Field{}, "F-target", count)),
        columns_(h.priv(Bit{}, "opened-columns", Shape{count, 8 * kColumnBytes})) {
    // The hash and the two field equations use the very same bits, in
    // native little-endian order. Slots 0 and 1 are fstar and R.
    const auto& field = h.field();
    std::vector<E> basis, difference;
    for (size_t j = 0; j < 128; ++j) {
      std::array<uint8_t, 16> bytes{};
      bytes[j / 8] = 1 << (j % 8);
      const E x = *field.of_bytes_field(bytes.data());
      E y = x;
      for (size_t i = 0; i < 16; ++i) field.mul(y, y);
      basis.push_back(x);
      difference.push_back(field.subf(y, x));
    }
    const auto bits = columns_.slice(8 * kNonce, 8 * kColumnBytes, 1);
    const auto words = (Expr<F>(bits.reshape({count * kWords, 128})) * h.constant(basis))
                           .sum(1)
                           .reshape({count, kWords});
    assert_equal(words.slice(1, 2, 1).flat() + (words.slice(2, kWords, 1) * coeff_).sum(1), r_,
                 "R-equation");
    assert_equal(words.slice(0, 1, 1).flat() + (words.slice(1, kWords, 1) * beta_).sum(1), f_,
                 "F-equation");
    // Exactly one subfield witness row in the signed V2 ROM profile.
    // It follows fstar, R and R'. The Frobenius difference is GF(2)-linear.
    assert_zero((Expr<F>(bits.slice(3 * 128, 4 * 128, 1)) * h.constant(difference)).sum(1),
                "subfield-row");
    std::vector<uint64_t> tag(8);
    for (size_t i = 0; i < 8; ++i) tag[i] = (kMerkleLeafTag >> i) & 1;
    const auto tags = h.constant(Bit{}, tag, Shape{1, 8}).reindex(std::vector<size_t>(count, 0), 0);
    const auto hashes =
        independent_sha256(h, "V2-leaf", tags.concat(columns_, 1));
    assert_equal(hashes, leaves_ ^ context_, "authenticate-columns");
  }

  size_t count() const { return count_; }

  Assignment statement(const Digest& context, std::span<const Opening> openings) const {
    check(openings.size() == count_, "wrong H opening count");
    std::vector<E> binding, leaves, coeff, beta, r, f;
    leaves.reserve(count_ * 256);
    coeff.reserve(count_ * kSent);
    beta.reserve(count_ * (1 + kSent));
    for (const auto byte : context.data) append(binding, byte);
    for (const auto& x : openings) {
      for (size_t j = 0; j < Digest::kLength; ++j) append(leaves, x.digest.data[j] ^ context.data[j]);
      coeff.insert(coeff.end(), x.coeff.begin(), x.coeff.end());
      beta.insert(beta.end(), x.beta.begin(), x.beta.end());
      r.push_back(x.r_target);
      f.push_back(x.f_target);
    }
    Assignment st;
    st.set(context_, std::move(binding))
        .set(leaves_, std::move(leaves))
        .set(coeff_, std::move(coeff))
        .set(beta_, std::move(beta))
        .set(r_, std::move(r))
        .set(f_, std::move(f));
    return st;
  }

  Assignment witness(std::span<const Column> columns) const {
    check(columns.size() == count_, "wrong H witness count");
    std::vector<E> bits;
    bits.reserve(count_ * kColumnBytes * 8);
    for (const auto& column : columns)
      for (const auto byte : column) append(bits, byte);
    Assignment w;
    w.set(columns_, std::move(bits));
    return w;
  }

 private:
  void append(std::vector<E>& out, uint8_t byte) const {
    for (size_t i = 0; i < 8; ++i) out.push_back(ct::bit_elt(*context_.f, byte >> i));
  }
  size_t count_;
  Ref<F, Bit, Public> context_, leaves_;
  Ref<F, Field, Public> coeff_, beta_, r_, f_;
  Ref<F, Bit, Committed> columns_;
};

}  // namespace proofs::gordiehowe::folding
#endif
