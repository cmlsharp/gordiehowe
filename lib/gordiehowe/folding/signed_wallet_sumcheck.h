// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_SUMCHECK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_SUMCHECK_H_

#include "gordiehowe/folding/signed_wallet_field_words.h"
#include "gordiehowe/folding/signed_wallet_responses.h"
#include "merkle/merkle_commitment.h"

namespace proofs::gordiehowe::folding {

using SignedWalletEvaluationInputs = std::array<EvaluationSumcheckInputs, 2>;

// The evaluation challenge ports currently come from authenticated native
// replay. Every sigma, round coefficient and systematic E entry is private
// and read from the original packet. The endpoint folds E in native bit order.
template <class F>
class SignedWalletSumcheck {
  using E = typename F::Elt;
  using I = std::conditional_t<F::kCharacteristicTwo, GF2_128<>, Fp64G2>;
  struct Term { size_t left, right; E weight; };
  struct Gate { size_t slot, begin, end; };
  std::vector<Gate> gates_;
  std::vector<std::pair<size_t,size_t>> equalities_;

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
    auto gate = [&](std::span<const Term> rhs) {
      const size_t row = p.equations++, begin = p.corners.size(), slot = 1 + next++;
      for (const auto& t : rhs)
        if (t.weight != f.zero()) p.corners.push_back({row, t.left, t.right, t.weight});
      gates_.push_back({slot, begin, p.corners.size()});
      p.corners.push_back({row, slot, 0, negative});
      return slot;
    };
    auto terms = [&](std::initializer_list<Term> ts) { return gate(std::span(ts.begin(), ts.size())); };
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
      const size_t e_byte = SignedWalletResponses::response_offset(layouts[lane], binary, 0);
      const size_t sigma_bit = packet_bits[lane] + 8*(e_byte - 16*(1+2*rounds));
      std::vector<size_t> messages;
      std::vector<Term> expression;
      for (size_t i = 0; i < 1+2*rounds; ++i) {
        expression.clear();
        for (size_t j = 0; j < basis.size(); ++j)
          expression.push_back({1+sigma_bit+128*i+j, 0, basis[j]});
        messages.push_back(gate(expression));
      }
      expression.clear();
      for (size_t i = 0; i < targets; ++i) expression.push_back({alpha[i], target[i], one});
      const size_t dot = gate(expression);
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
      const size_t row = p.equations++;
      p.corners.push_back({row, claim, 0, one});
      p.corners.push_back({row, values[0], 0, negative});
      equalities_.emplace_back(claim,values[0]);
    }
    return true;
  }

  bool fill(const AggregateFieldProgram<F>& p, std::vector<E>& w) const {
    const F f;
    auto value = [&](size_t slot) { return slot ? w[slot-1] : f.one(); };
    for (const auto& gate : gates_) {
      E sum = f.zero();
      for (size_t i = gate.begin; i < gate.end; ++i) {
        const auto& c = p.corners[i];
        f.add(sum, f.mulf(c.coefficient, f.mulf(value(c.left), value(c.right))));
      }
      w[gate.slot-1] = sum;
    }
    for (const auto& [a,b] : equalities_) if (value(a) != value(b)) return false;
    return true;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
