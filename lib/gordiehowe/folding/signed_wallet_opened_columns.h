// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_OPENED_COLUMNS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_OPENED_COLUMNS_H_

#include "gordiehowe/folding/signed_wallet_columns.h"
#include "gordiehowe/folding/signed_wallet_sumcheck.h"

namespace proofs::gordiehowe::folding {

struct SignedWalletHLeaf {
  size_t ordinal;
  AggregateDigest digest;
};
using SignedWalletHLeafClaims = std::vector<SignedWalletHLeaf>;

// The native batching point starts a fresh XOF. Use the wallet's own field
// sampler (including Goldilocks rejection) and enforce its exact byte grant.
template <class I>
std::optional<std::vector<typename I::Elt>> signed_wallet_batch(
    const I& inner, const EvaluationBatchSeed& sampler) {
  constexpr size_t count = I::kCharacteristicTwo ? 55*30 : 31*18;
  constexpr size_t budget = fs_stream_budget<SHA256>() + 4*I::kBytes*count;
  if (sampler.key.size() != SHA256::kDigestSize || sampler.seed.size() != SHA256::kDigestSize)
    return std::nullopt;
  FSXOF xof(sampler.key.data(), sampler.key.size(), sampler.seed.data(), sampler.seed.size());
  bool exhausted = false;
  auto draw = [&](size_t bytes, uint8_t* out) {
    if (bytes > budget - xof.read()) exhausted = true;
    if (exhausted) std::fill_n(out, bytes, 0);
    else xof.bytes(out, bytes);
  };
  std::vector<typename I::Elt> coefficients(count);
  for (auto& x : coefficients) {
    x = inner.sample(draw);
    if (exhausted) return std::nullopt;
  }
  return coefficients;
}

// Reconstruct the two unpublished entries of every authenticated column.
// The same committed E/H words and parsed sent rows occur in both checks.
// A leaf hash may consume the reconstructed field cells privately. For other
// queries, the public claim contains their two native values in query order.
template <class F>
class SignedWalletOpenedColumns : public SignedWalletArithmetic<F> {
  using Base = SignedWalletArithmetic<F>;
  using Term = typename Base::Term;
  using I = std::conditional_t<F::kCharacteristicTwo, GF2_128<>, Fp64G2>;
  using X = typename I::Elt;
  static constexpr bool binary = F::kCharacteristicTwo;
  static constexpr size_t k = binary ? 653 : 512, n = binary ? 9795 : 3584;
  static constexpr size_t g = binary ? 53 : 29, s = binary ? 29 : 17;
  static constexpr size_t requests = binary ? 34 : 49, rounds = binary ? 10 : 9;

  struct Grid {
    I inner{};
    std::vector<X> y;
    std::array<X,s> denominator;

    X vanishing(size_t pos) const {
      X z = inner.one();
      for (size_t j = 0; j < k; ++j) inner.mul(z, inner.subf(y[pos], y[j]));
      return z;
    }

    Grid() : y(n, inner.zero()) {
      y[1] = inner.one();
      if constexpr (binary) LCH14ReedSolomon<I>(2, n, inner).interpolate(y.data());
      else SubgroupReedSolomon<I>(2, n, inner.of_scalar(goldilocks_root_2_32()), 32, inner)
          .interpolate(y.data());
      for (size_t i = 0; i < s; ++i) {
        X z = vanishing(k+i);
        for (size_t j = 0; j < s; ++j)
          if (i != j) inner.mul(z, inner.subf(y[k+i], y[k+j]));
        denominator[i] = inner.invertf(z);
      }
    }

    // V(y) times the Lagrange basis on the s upper nodes divided by V(u_i).
    // Products excluding i also work at a queried upper node.
    std::array<X,s> correction(size_t pos) const {
      std::array<X,s> w;
      X prefix = vanishing(pos);
      for (size_t i = 0; i < s; ++i) {
        w[i] = inner.mulf(prefix, denominator[i]);
        inner.mul(prefix, inner.subf(y[pos], y[k+i]));
      }
      X suffix = inner.one();
      for (size_t i = s; i-- > 0;) {
        inner.mul(w[i], suffix);
        inner.mul(suffix, inner.subf(y[pos], y[k+i]));
      }
      return w;
    }
  };

  static bool decode(const I& inner, const std::vector<uint8_t>& buf,
                     size_t count, std::vector<X>& out) {
    if (buf.size() != I::kBytes * count) return false;
    for (size_t i = 0; i < count; ++i) {
      const auto x = inner.of_bytes_field(buf.data() + I::kBytes*i);
      if (!x) return false;
      out.push_back(*x);
    }
    return true;
  }

  std::vector<std::array<std::array<size_t,2>,requests>> solved_;
  static const Grid& grid_data() { static const Grid grid; return grid; }

 public:
  static X query_point(size_t position) { return grid_data().y.at(k+position); }
  static auto query_correction(size_t position) { return grid_data().correction(k + position); }
  const std::array<size_t,2>& slots(size_t lane, size_t ordinal) const {
    return solved_.at(lane).at(ordinal);  // fstar, R in native leaf order
  }

  bool bind(AggregateFieldProgram<F>& p, std::span<const SignedWalletLayout> layouts,
            std::span<const size_t> packet_bits, const SignedWalletColumns& columns,
            std::span<const SignedWalletEvaluationInputs> inputs, size_t& next,
            std::span<const SignedWalletHLeafClaims> leaves = {}) {
    if (inputs.size() != layouts.size() || packet_bits.size() != inputs.size() ||
        (!leaves.empty() && (!binary || leaves.size() != layouts.size())) ||
        p.codewords.size() != 2 || inputs.size() > (SIZE_MAX-next)/(s+4*requests)) return false;
    const auto& grid = grid_data();
    const auto& inner = grid.inner;
    const auto& f = this->f_;
    const auto basis = wallet_word_basis(f);
    for (size_t lane = 0; lane < layouts.size(); ++lane) {
      const auto& e = inputs[lane][binary];
      if (!e.columns) return false;
      const auto& c = *e.columns;
      std::array<bool,requests> hidden{};
      size_t disclosed = requests;
      if (!leaves.empty()) {
        for (const auto& leaf : leaves[lane]) {
          if (leaf.ordinal >= requests || hidden[leaf.ordinal]) return false;
          hidden[leaf.ordinal] = true;
          --disclosed;
        }
      }
      auto& slots = solved_.emplace_back();
      std::vector<X> coeff, batch, target_r, target_f, challenge;
      if (c.positions.size() != requests || !decode(inner, c.row_coefficients, g, coeff) ||
          !decode(inner, c.r, disclosed, target_r) || !decode(inner, c.fstar, disclosed, target_f) ||
          !decode(inner, e.point, rounds, challenge)) return false;
      if (c.sampler) {
        if (!c.batch.empty()) return false;
        auto sampled = signed_wallet_batch(inner, *c.sampler);
        if (!sampled) return false;
        batch = std::move(*sampled);
      } else if (!decode(inner, c.batch, (2+g)*(s+1), batch)) return false;
      auto sorted = c.positions;
      std::sort(sorted.begin(), sorted.end());
      if (sorted.back() >= n-k || std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end())
        return false;
      X lambda = inner.zero();
      for (const auto x : challenge) inner.add(lambda, x);
      const size_t low = p.codewords[1].lane_offsets[lane], ev = p.codewords[0].lane_offsets[lane];
      const size_t h_byte = SignedWalletResponses::response_offset(layouts[lane], binary, 1);
      std::array<size_t,s> upper;
      std::vector<Term> terms;
      for (size_t i = 0; i < s; ++i) {
        terms.clear();
        const size_t first = 1 + packet_bits[lane] + 8*h_byte + 128*(k+i);
        for (size_t j = 0; j < basis.size(); ++j) terms.push_back({first+j, 0, basis[j]});
        upper[i] = this->gate(p, next, terms);
      }
      size_t target = 0;
      for (size_t j = 0; j < requests; ++j) {
        const size_t pos = k + c.positions[j];
        std::array<size_t,g+1> sent;
        for (size_t i = 0; i < sent.size(); ++i) {
          const auto cell = columns.cell(binary, lane, i*requests+j);
          if (!cell) return false;
          sent[i] = 1 + *cell;
        }
        terms = {{1+ev+pos, 0, f.one()}, {sent[0], 0, wallet_lift(f, inner.negf(lambda))}};
        for (size_t i = 0; i < g; ++i)
          terms.push_back({sent[1+i], 0, wallet_lift(f, inner.negf(coeff[i]))});
        const size_t r_slot = this->gate(p, next, terms);
        terms = {{1+low+pos, 0, f.one()}};
        const auto weights = grid.correction(pos);
        for (size_t i = 0; i < s; ++i) {
          const auto w = wallet_lift(f, weights[i]);
          terms.push_back({upper[i], 0, w});
          terms.push_back({1+low+k+i, 0, f.negf(w)});
        }
        for (size_t i = 0; i < g+2; ++i) {
          const X* poly = batch.data() + i*(s+1);
          X v = poly[s];
          for (size_t l = s; l-- > 0;) v = inner.addf(inner.mulf(v, grid.y[pos]), poly[l]);
          terms.push_back({i ? sent[i-1] : r_slot, 0, wallet_lift(f, inner.negf(v))});
        }
        const size_t f_slot = this->gate(p, next, terms);
        slots[j] = {f_slot, r_slot};
        if (!hidden[j]) {
          this->equal(p, r_slot, this->gate(p, next, {{0, 0, wallet_lift(f, target_r[target])}}));
          this->equal(p, f_slot, this->gate(p, next, {{0, 0, wallet_lift(f, target_f[target])}}));
          ++target;
        }
      }
    }
    return true;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
