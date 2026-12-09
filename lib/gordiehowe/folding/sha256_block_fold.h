// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_BLOCK_FOLD_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_BLOCK_FOLD_H_

#include "gordiehowe/folding/sha256_step.h"
#include "random/transcript.h"

namespace proofs::gordiehowe::folding::sha256_step {

// A dense-opening prototype of the step-index sumcheck. The verifier has
// the entire fixed trace and evaluates its opening directly. Replacing that
// operation with a GH opening is part of the succinct construction.
template <class F, class Hash>
class BlockFold {
 public:
  static_assert(F::kCharacteristicTwo);
  using E = typename F::Elt;
  using Triple = std::array<E, 3>;
  using Proof = std::vector<Triple>;
  using Table = std::vector<Triple>;

  explicit BlockFold(const F &field) : f(field) {}

  Proof prove(std::span<const Step> steps, size_t bytes,
              const State &digest) const {
    if (steps.empty() || !std::has_single_bit(steps.size()))
      fail("SHA-256 block fold requires a positive power of two");
    const auto matrix = columns(steps);
    const size_t gates = matrix.front().size() * 32;
    Transcript ts(steps, bytes, digest);
    const auto lane_point = challenge(ts, std::bit_width(steps.size()) - 1);
    const auto gate = weights(challenge(ts, std::bit_width(gates - 1)), gates);
    auto lane = weights(lane_point, steps.size());
    std::vector<Table> rows(steps.size(), Table(gates));
    for (size_t i = 0; i < steps.size(); ++i)
      for (size_t j = 0; j < gates; ++j)
        for (size_t k = 0; k < 3; ++k)
          rows[i][j][k] =
              (matrix[i][j / 32][k] >> (j % 32)) & 1 ? f.one() : f.zero();

    Proof proof;
    for (size_t n = rows.size(); n > 1; n /= 2) {
      Triple m{f.zero(), f.zero(), f.zero()};
      for (size_t i = 0; i < n; i += 2) {
        Triple q{f.zero(), f.zero(), f.zero()};
        for (size_t j = 0; j < gates; ++j) {
          const auto &x = rows[i][j], &y = rows[i + 1][j];
          const E q0 = f.addf(f.mulf(x[0], x[1]), x[2]);
          const E at_one = f.addf(f.mulf(y[0], y[1]), y[2]);
          const E q2 = f.mulf(f.addf(x[0], y[0]), f.addf(x[1], y[1]));
          const E q1 = f.addf(f.addf(q0, at_one), q2);
          f.add(q[0], f.mulf(gate[j], q0));
          f.add(q[1], f.mulf(gate[j], q1));
          f.add(q[2], f.mulf(gate[j], q2));
        }
        const E dw = f.addf(lane[i], lane[i + 1]);
        f.add(m[0], f.mulf(lane[i], q[0]));
        f.add(m[1], f.addf(f.mulf(lane[i], q[2]), f.mulf(dw, q[1])));
        f.add(m[2], f.mulf(dw, q[2]));
      }
      proof.push_back(m);
      const E r = round(ts, m);
      for (size_t i = 0; i < n; i += 2) {
        lane[i / 2] = blend(lane[i], lane[i + 1], r);
        for (size_t j = 0; j < gates; ++j)
          for (size_t k = 0; k < 3; ++k)
            rows[i / 2][j][k] = blend(rows[i][j][k], rows[i + 1][j][k], r);
      }
    }
    return proof;
  }

  bool verify(std::span<const Step> steps, size_t bytes, const State &digest,
              const Proof &proof) const {
    if (!binding(steps, bytes, digest) || !std::has_single_bit(steps.size()) ||
        proof.size() != std::bit_width(steps.size()) - 1)
      return false;
    const auto matrix = columns(steps);
    const size_t gates = matrix.front().size() * 32;
    Transcript ts(steps, bytes, digest);
    const auto alpha = challenge(ts, proof.size());
    const auto gate = weights(challenge(ts, std::bit_width(gates - 1)), gates);
    E claim = f.zero(), eq = f.one();
    std::vector<E> point;
    for (size_t i = 0; i < proof.size(); ++i) {
      const auto &m = proof[i];
      const E r = round(ts, m);
      point.push_back(r);
      // g(0)+g(1)=claim, hence c1=claim+c2+c3 in characteristic two.
      const E c1 = f.addf(claim, f.addf(m[1], m[2]));
      claim = f.addf(
          m[0],
          f.mulf(r, f.addf(c1, f.mulf(r, f.addf(m[1], f.mulf(r, m[2]))))));
      f.mul(eq, f.addf(f.one(), f.addf(alpha[i], r)));
    }
    // Dense evaluation of the committed step coordinates at the sumcheck
    // point, followed by one relaxed compression check at that point.
    const auto lane = weights(point, steps.size());
    E residual = f.zero();
    for (size_t j = 0; j < gates; ++j) {
      Triple x{f.zero(), f.zero(), f.zero()};
      for (size_t i = 0; i < steps.size(); ++i)
        for (size_t k = 0; k < 3; ++k)
          if ((matrix[i][j / 32][k] >> (j % 32)) & 1) f.add(x[k], lane[i]);
      f.add(residual, f.mulf(gate[j], f.addf(f.mulf(x[0], x[1]), x[2])));
    }
    return !ts.t.exhausted() && claim == f.mulf(eq, residual);
  }

 private:
  const F &f;
  inline static constexpr uint8_t label[] =
      "GordieHowe/SHA256/block-fold/dense/v1";

  struct Transcript {
    BasicTranscript<Hash> t{label, sizeof(label) - 1, BasicProofSeed<Hash>{}};
    Transcript(std::span<const Step> s, size_t bytes, const State &digest) {
      Hash h;
      auto number = [&](uint64_t x) {
        uint8_t b[8];
        u64_to_le(b, x);
        h.Update(b, 8);
      };
      number(F::kBits);
      number(s.size());
      number(bytes);
      for (auto x : digest) number(x);
      for (const auto &step : s) {
        h.Update(step.block.data(), step.block.size());
        for (auto x : step.in) number(x);
        for (const auto &fam : step.trace.fam) {
          number(fam.size());
          for (auto x : fam) number(x);
        }
      }
      uint8_t root[Hash::kDigestSize];
      h.DigestData(root);
      t.write(root, sizeof(root));
    }
  };

  static std::vector<std::vector<WordGate>> columns(
      std::span<const Step> steps) {
    std::vector<std::vector<WordGate>> out;
    out.reserve(steps.size());
    for (const auto &s : steps) out.push_back(operands(s));
    return out;
  }
  std::vector<E> challenge(Transcript &ts, size_t n) const {
    std::vector<E> p(n);
    ts.t.extend_point_budget_for(n, f);
    ts.t.elt(p.data(), n, f);
    ts.t.close_open_point();
    return p;
  }
  E round(Transcript &ts, const Triple &m) const {
    ts.t.write(m.data(), 1, m.size(), f);
    return ts.t.elt(f);
  }
  E blend(const E &x, const E &y, const E &r) const {
    return f.addf(x, f.mulf(r, f.addf(x, y)));
  }
  std::vector<E> weights(const std::vector<E> &point, size_t n) const {
    std::vector<E> v{f.one()};
    for (const auto &r : point) {
      const size_t m = v.size();
      v.resize(2 * m);
      for (size_t j = 0; j < m; ++j) {
        v[j + m] = f.mulf(v[j], r);
        f.add(v[j], v[j + m]);
      }
    }
    v.resize(n);
    return v;
  }
};

}  // namespace proofs::gordiehowe::folding::sha256_step

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_BLOCK_FOLD_H_
