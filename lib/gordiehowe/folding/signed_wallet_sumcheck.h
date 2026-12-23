// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_SUMCHECK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_SUMCHECK_H_

#include "gordiehowe/folding/signed_wallet_arithmetic.h"
#include "gordiehowe/folding/signed_wallet_responses.h"
#include "gordiehowe/folding/wallet_replay.h"
#include "merkle/merkle_commitment.h"

namespace proofs::gordiehowe::folding {

using SignedWalletEvaluationInputs = std::array<EvaluationSumcheckInputs, 2>;

// The evaluation challenge ports currently come from authenticated native
// replay. Every sigma, round coefficient and systematic E entry is private
// and read from the original packet. The endpoint folds E in native bit order.
template <class F>
class SignedWalletSumcheck : public SignedWalletArithmetic<F> {
  using Base = SignedWalletArithmetic<F>;
  using Term = typename Base::Term;
  using I = std::conditional_t<F::kCharacteristicTwo, GF2_128<>, Fp64G2>;

 public:
  bool bind(AggregateFieldProgram<F>& p, std::span<const SignedWalletLayout> layouts,
            std::span<const size_t> packet_bits, std::span<const SignedWalletEvaluationInputs> inputs,
            size_t& next) {
    constexpr bool binary = F::kCharacteristicTwo;
    constexpr size_t rounds = binary ? 10 : 9, targets = binary ? 11 : 3;
    constexpr size_t mask = binary ? 34 : 49, width = binary ? 619 : 463;
    if (inputs.size() != layouts.size() || p.codewords.size() != 2 ||
        inputs.size() > (SIZE_MAX-next)/4096) return false;
    const F f;
    const I inner;
    const auto one = f.one(), negative = f.mone();
    const auto basis = wallet_word_basis(f);
    auto terms = [&](std::initializer_list<Term> ts) { return this->gate(p, next, ts); };
    for (size_t lane = 0; lane < inputs.size(); ++lane) {
      const auto& in = inputs[lane][binary];
      auto ports = [&](const std::vector<uint8_t>& bytes, size_t n, std::vector<size_t>& slots) {
        if (bytes.size() != 16*n) return false;
        for (size_t j = 0; j < n; ++j) {
          const auto x = inner.of_bytes_field(bytes.data()+16*j);
          if (!x) return false;
          slots.push_back(terms({{0, 0, wallet_lift(f,*x)}}));
        }
        return true;
      };
      std::vector<size_t> rho, alpha, target, r;
      if (!ports(in.rho, 1, rho) || !ports(in.coefficients, targets, alpha) ||
          !ports(in.targets, targets, target) || !ports(in.point, rounds, r)) return false;
      // y_dot opens with the claim and each round's two coefficients.
      const size_t sigma_bit = packet_bits[lane] + 8*layouts[lane].y_dot_at(binary);
      std::vector<size_t> messages;
      std::vector<Term> expression;
      for (size_t i = 0; i < 1+2*rounds; ++i) {
        expression.clear();
        for (size_t j = 0; j < basis.size(); ++j)
          expression.push_back({1+sigma_bit+128*i+j, 0, basis[j]});
        messages.push_back(this->gate(p, next, expression));
      }
      expression.clear();
      for (size_t i = 0; i < targets; ++i) expression.push_back({alpha[i], target[i], one});
      const size_t dot = this->gate(p, next, expression);
      size_t claim = terms({{messages[0], 0, one}, {rho[0], dot, one}});
      for (size_t i = 0; i < rounds; ++i) {
        const size_t c0 = messages[1+2*i], c2 = messages[2+2*i];
        const size_t slope = terms({{claim, 0, one}, {c0, 0, f.negf(f.addf(one,one))}, {c2, 0, negative},
                                    {r[i], c2, one}});
        claim = terms({{c0, 0, one}, {r[i], slope, one}});
      }
      std::vector<size_t> values(width);
      const size_t e_cells = p.codewords[0].lane_offsets[lane];
      for (size_t i = 0; i < width; ++i) values[i] = 1 + e_cells + mask + i;
      for (size_t i = rounds; i-- > 0;) {
        const size_t n = (values.size()+1)/2;
        for (size_t j = 0; j < n; ++j) {
          const size_t l = values[2*j];
          const size_t h = 2*j+1 < values.size() ? values[2*j+1] : 1+p.zero_pad;
          values[j] = terms({{l, 0, one}, {r[i], h, one}, {r[i], l, negative}});
        }
        values.resize(n);
      }
      this->equal(p, claim, values[0]);
    }
    return true;
  }

};

}  // namespace proofs::gordiehowe::folding
#endif
