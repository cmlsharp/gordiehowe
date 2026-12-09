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
  static constexpr size_t kGates = 32 * (144 + 9 * 64 + 8);
  static constexpr size_t kGateRounds = std::bit_width(kGates - 1);
  struct JointProof {
    Proof block;
    Proof gate;
    Triple opening;

    // Public block count fixes the block-round count; the 23,296-site
    // compression fixes 15 gate rounds. No per-vector length is transmitted.
    std::vector<uint8_t> bytes(const F &field) const {
      std::vector<uint8_t> out;
      auto append = [&](const E &value) {
        uint8_t encoded[F::kBytes];
        field.to_bytes_field(encoded, value);
        out.insert(out.end(), encoded, encoded + sizeof(encoded));
      };
      for (const auto &round : block)
        for (const auto &value : round) append(value);
      for (const auto &round : gate)
        for (const auto &value : round) append(value);
      for (const auto &value : opening) append(value);
      return out;
    }
  };

  explicit BlockFold(const F &field) : f(field) {}

  Proof prove(std::span<const Step> steps, size_t bytes,
              const State &digest, const BasicDigest<Hash> *root = nullptr) const {
    if (steps.empty() || !std::has_single_bit(steps.size()))
      fail("SHA-256 block fold requires a positive power of two");
    const auto matrix = columns(steps);
    const size_t gates = matrix.front().size() * 32;
    Transcript ts(steps, bytes, digest, root);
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
    return verify_impl(steps, bytes, digest, proof, false);
  }

  // Keep only one folded field triple per bit site during the terminal
  // opening. This still reads the disclosed native trace and is not a
  // succinct commitment opening.
  bool verify_streaming(std::span<const Step> steps, size_t bytes,
                        const State &digest, const Proof &proof) const {
    return verify_impl(steps, bytes, digest, proof, true);
  }

  // Fold the block axis and then the 15-bit gate axis. The final three
  // values are an MLE opening of the original native trace. This prototype
  // authenticates them by a dense read; a succinct version needs a GH
  // opening against the same committed trace and boundary words.
  JointProof prove_joint(std::span<const Step> steps, size_t bytes,
                         const State &digest, const BasicDigest<Hash> *root = nullptr) const {
    JointProof out{prove(steps, bytes, digest, root), {},
                   Triple{f.zero(), f.zero(), f.zero()}};
    const size_t gates = operands(steps.front()).size() * 32;
    const size_t gate_bits = std::bit_width(gates - 1);
    const size_t padded = size_t{1} << gate_bits;
    Transcript ts(steps, bytes, digest, root);
    const auto alpha = challenge(ts, out.block.size());
    const auto beta = challenge(ts, gate_bits);
    E claim = f.zero(), eq = f.one();
    std::vector<E> block_point;
    for (const auto &m : out.block) {
      const E r = round(ts, m);
      block_point.push_back(r);
      const E c1 = f.addf(claim, f.addf(m[1], m[2]));
      claim = f.addf(
          m[0],
          f.mulf(r, f.addf(c1, f.mulf(r, f.addf(m[1], f.mulf(r, m[2]))))));
      f.mul(eq, f.addf(f.one(), f.addf(alpha[block_point.size() - 1], r)));
    }
    auto gate_weight = weights(beta, padded);
    for (auto &w : gate_weight) f.mul(w, eq);
    auto block_weight = weights(block_point, steps.size());
    std::vector<Triple> rows(padded,
                             Triple{f.zero(), f.zero(), f.zero()});
    for (size_t i = 0; i < steps.size(); ++i) {
      const auto words = operands(steps[i]);
      for (size_t j = 0; j < gates; ++j)
        for (size_t k = 0; k < 3; ++k)
          if ((words[j / 32][k] >> (j % 32)) & 1)
            f.add(rows[j][k], block_weight[i]);
    }
    for (size_t n = padded; n > 1; n /= 2) {
      Triple m{f.zero(), f.zero(), f.zero()};
      for (size_t i = 0; i < n; i += 2) {
        const auto &x = rows[i], &y = rows[i + 1];
        const E da = f.addf(x[0], y[0]);
        const E db = f.addf(x[1], y[1]);
        const E dc = f.addf(x[2], y[2]);
        const E p0 = f.addf(f.mulf(x[0], x[1]), x[2]);
        const E p1 = f.addf(f.addf(f.mulf(x[0], db),
                                   f.mulf(da, x[1])), dc);
        const E p2 = f.mulf(da, db);
        const E dw = f.addf(gate_weight[i], gate_weight[i + 1]);
        f.add(m[0], f.mulf(gate_weight[i], p0));
        f.add(m[1], f.addf(f.mulf(gate_weight[i], p2),
                           f.mulf(dw, p1)));
        f.add(m[2], f.mulf(dw, p2));
      }
      out.gate.push_back(m);
      const E r = round(ts, m);
      for (size_t i = 0; i < n; i += 2) {
        gate_weight[i / 2] = blend(gate_weight[i], gate_weight[i + 1], r);
        for (size_t k = 0; k < 3; ++k)
          rows[i / 2][k] = blend(rows[i][k], rows[i + 1][k], r);
      }
    }
    out.opening = rows[0];
    return out;
  }

  // Verify the low-degree rounds and return the points whose three operands
  // must still be authenticated. For the coded wire the root comes first.
  bool reduce_joint(std::span<const Step> disclosed, size_t blocks, size_t bytes,
                    const State &digest, const JointProof &proof,
                    const BasicDigest<Hash> *root, std::vector<E> &block_point,
                    std::vector<E> &gate_point) const {
    if (!std::has_single_bit(blocks) || proof.block.size() != std::bit_width(blocks) - 1 ||
        proof.gate.size() != kGateRounds || (!root && disclosed.size() != blocks))
      return false;
    Transcript ts(disclosed, bytes, digest, root, blocks);
    const auto alpha = challenge(ts, proof.block.size());
    const auto beta = challenge(ts, kGateRounds);
    E claim = f.zero(), eq_block = f.one();
    block_point.clear();
    gate_point.clear();
    for (size_t i = 0; i < proof.block.size(); ++i) {
      const auto &m = proof.block[i];
      const E r = round(ts, m);
      block_point.push_back(r);
      const E c1 = f.addf(claim, f.addf(m[1], m[2]));
      claim = f.addf(
          m[0],
          f.mulf(r, f.addf(c1, f.mulf(r, f.addf(m[1], f.mulf(r, m[2]))))));
      f.mul(eq_block, f.addf(f.one(), f.addf(alpha[i], r)));
    }
    E eq_gate = f.one();
    for (size_t i = 0; i < proof.gate.size(); ++i) {
      const auto &m = proof.gate[i];
      const E r = round(ts, m);
      gate_point.push_back(r);
      const E c1 = f.addf(claim, f.addf(m[1], m[2]));
      claim = f.addf(
          m[0],
          f.mulf(r, f.addf(c1, f.mulf(r, f.addf(m[1], f.mulf(r, m[2]))))));
      f.mul(eq_gate, f.addf(f.one(), f.addf(beta[i], r)));
    }
    const auto &x = proof.opening;
    const E residual = f.addf(f.mulf(x[0], x[1]), x[2]);
    if (claim != f.mulf(f.mulf(eq_block, eq_gate), residual))
      return false;

    return !ts.t.exhausted();
  }

  bool verify_joint_dense(std::span<const Step> steps, size_t bytes,
                          const State &digest,
                          const JointProof &proof) const {
    if (!binding(steps, bytes, digest)) return false;
    std::vector<E> block_point, gate_point;
    if (!reduce_joint(steps, steps.size(), bytes, digest, proof, nullptr, block_point, gate_point))
      return false;
    constexpr size_t gates = kGates, padded = size_t{1} << kGateRounds;
    // Dense authentication of the three joint MLE openings. Replacing this
    // loop with an authenticated GH linear opening is the remaining gap.
    const auto block_weight = weights(block_point, steps.size());
    const auto gate_weight = weights(gate_point, padded);
    Triple expected{f.zero(), f.zero(), f.zero()};
    for (size_t i = 0; i < steps.size(); ++i) {
      const auto words = operands(steps[i]);
      if (words.size() * 32 != gates) return false;
      for (size_t j = 0; j < gates; ++j) {
        const E w = f.mulf(block_weight[i], gate_weight[j]);
        for (size_t k = 0; k < 3; ++k)
          if ((words[j / 32][k] >> (j % 32)) & 1)
            f.add(expected[k], w);
      }
    }
    return expected == proof.opening;
  }

  // The public SHA message length determines every boundary of the single
  // payload. Its first blocks*3008 bytes are the disclosed native trace.
  bool verify_joint_wire(size_t message_bytes, const State &digest,
                         std::span<const uint8_t> wire) const {
    if (message_bytes > UINT64_MAX / 8) return false;
    const size_t blocks = message_bytes / 64 + (message_bytes % 64 < 56 ? 1 : 2);
    if (!std::has_single_bit(blocks) || blocks > wire.size() / kStepBytes) return false;
    const size_t trace_bytes = blocks * kStepBytes;
    const size_t block_rounds = std::bit_width(blocks) - 1;
    // 144 schedule additions, nine word checks per round, eight feed-forward additions.
    constexpr size_t gate_rounds = std::bit_width(32u * (144 + 9 * 64 + 8) - 1);
    if (wire.size() - trace_bytes != (block_rounds + gate_rounds + 1) * 3 * F::kBytes)
      return false;
    auto steps = read_steps(wire.first(trace_bytes), blocks);
    if (!steps) return false;
    wire = wire.subspan(trace_bytes);
    auto read_triple = [&](Triple &values) {
      for (auto &v : values) {
        const auto value = f.of_bytes_field(wire.data());
        if (!value) return false;
        v = *value;
        wire = wire.subspan(F::kBytes);
      }
      return true;
    };
    JointProof proof;
    proof.block.resize(block_rounds);
    proof.gate.resize(gate_rounds);
    for (auto &round : proof.block) if (!read_triple(round)) return false;
    for (auto &round : proof.gate) if (!read_triple(round)) return false;
    return read_triple(proof.opening) && verify_joint_dense(*steps, message_bytes, digest, proof);
  }

 private:
  bool verify_impl(std::span<const Step> steps, size_t bytes,
                   const State &digest, const Proof &proof,
                   bool stream_terminal) const {
    if (!binding(steps, bytes, digest) || !std::has_single_bit(steps.size()) ||
        proof.size() != std::bit_width(steps.size()) - 1)
      return false;
    const size_t gates = operands(steps.front()).size() * 32;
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
    if (stream_terminal) {
      // A fixed-size accumulation buffer replaces the matrix of native
      // operand words. Each step is converted once and then discarded.
      std::vector<Triple> x(gates, Triple{f.zero(), f.zero(), f.zero()});
      for (size_t i = 0; i < steps.size(); ++i)
      {
        const auto words = operands(steps[i]);
        if (words.size() * 32 != gates) return false;
        for (size_t j = 0; j < gates; ++j)
          for (size_t k = 0; k < 3; ++k)
            if ((words[j / 32][k] >> (j % 32)) & 1)
              f.add(x[j][k], lane[i]);
      }
      for (size_t j = 0; j < gates; ++j)
        f.add(residual,
              f.mulf(gate[j], f.addf(f.mulf(x[j][0], x[j][1]), x[j][2])));
    } else {
      const auto matrix = columns(steps);
      for (size_t j = 0; j < gates; ++j) {
        Triple x{f.zero(), f.zero(), f.zero()};
        for (size_t i = 0; i < steps.size(); ++i)
          for (size_t k = 0; k < 3; ++k)
            if ((matrix[i][j / 32][k] >> (j % 32)) & 1)
              f.add(x[k], lane[i]);
        f.add(residual, f.mulf(gate[j], f.addf(f.mulf(x[0], x[1]), x[2])));
      }
    }
    return !ts.t.exhausted() && claim == f.mulf(eq, residual);
  }

  const F &f;
  inline static constexpr uint8_t label[] =
      "GordieHowe/SHA256/block-fold/dense/v1";

  struct Transcript {
    BasicTranscript<Hash> t{label, sizeof(label) - 1, BasicProofSeed<Hash>{}};
    Transcript(std::span<const Step> s, size_t bytes, const State &digest,
               const BasicDigest<Hash> *root = nullptr, size_t blocks = 0) {
      Hash h;
      auto number = [&](uint64_t x) {
        uint8_t b[8];
        u64_to_le(b, x);
        h.Update(b, 8);
      };
      if (root) {
        constexpr char tag[] = "GH/SHA256/packed-step-root/v1";
        h.Update(reinterpret_cast<const uint8_t *>(tag), sizeof(tag) - 1);
        h.Update(root->data, Hash::kDigestSize);
      }
      number(F::kBits);
      number(blocks ? blocks : s.size());
      number(bytes);
      for (auto x : digest) number(x);
      if (!root) for (const auto &step : s) {
        h.Update(step.block.data(), step.block.size());
        for (auto x : step.in) number(x);
        for (const auto &fam : step.trace.fam) {
          number(fam.size());
          for (auto x : fam) number(x);
        }
      }
      uint8_t input_digest[Hash::kDigestSize];
      h.DigestData(input_digest);
      t.write(input_digest, sizeof(input_digest));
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
