// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_PACKED_FOLD_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_PACKED_FOLD_H_

#include "gordiehowe/folding/aggregate_merkle_path.h"
#include "gordiehowe/folding/sha256_block_fold.h"
#include "zk/zk_packed.h"

namespace proofs::gordiehowe::folding::sha256_step {

// Fixed-length, public-digest SHA-256 preimages. The source commitments
// carry packed 16-bit words, including each step's input and output state.
template <class F>
class BasicPackedBlockFold {
 public:
  using Field = F;
  using E = typename F::Elt;
  using Fold = BlockFold<F, SHA256>;
  static constexpr size_t kWordBits = F::kSubFieldBits;
  static constexpr size_t kWords = kStepBytes / 2;
  static constexpr size_t kTerminal = 256;
  static_assert(kWordBits == 16);

  explicit BasicPackedBlockFold(const F &field) : f(field), basis_(field) {}

  std::optional<ByteVector> prove(std::span<const Step> steps, size_t bytes,
                                  const State &digest) const {
    const auto n = block_count(bytes);
    if (!n || n != steps.size()) return std::nullopt;
    for (const auto &step : steps)
      for (size_t i = 0; i < kFamilyWords.size(); ++i)
        if (step.trace.fam[i].size() != kFamilyWords[i]) return std::nullopt;
    const auto schedule = merkle_switch_schedule(n * kWords, kTerminal);
    auto raw = disclose_steps(steps);
    std::vector<E> words(16 * schedule.front().k, f.zero());
    for (size_t i = 0; i < raw.size() / 2; ++i)
      words[i] = f.of_scalar(uint16_t(raw[2*i]) | uint16_t(raw[2*i+1]) << 8);
    const SwitchDomain<F> domain(f, schedule.front());
    auto commitment = std::make_unique<SwitchCommitment<F>>(f, schedule.front(), words, domain);
    const auto root = commitment->root();
    auto joint = Fold(f).prove_joint(steps, bytes, digest, &root);
    ByteVector result;
    AggregateTranscript ts(label(bytes, digest), 65536);
    AggregateIO io(result, ts);
    if (!protocol(io, n, bytes, digest, schedule, root, joint,
                  std::move(words), std::move(commitment))) return std::nullopt;
    return result;
  }

  bool verify(size_t bytes, const State &digest, std::span<const uint8_t> wire) const {
    const auto n = block_count(bytes);
    if (!n) return false;
    const auto schedule = merkle_switch_schedule(n * kWords, kTerminal);
    AggregateTranscript ts(label(bytes, digest), 65536);
    AggregateIO io(wire, ts);
    typename Fold::JointProof joint;
    joint.block.resize(std::bit_width(n)-1);
    joint.gate.resize(Fold::kGateRounds);
    return protocol(io, n, bytes, digest, schedule, {}, joint, {}, nullptr);
  }

 private:
  // Table-built transposition of the existing public affine map. Flipping
  // each fixed-format input bit gives its incidence list in the three gate
  // columns. SHA round constants are picked up from the zero-input image.
  struct GateMap {
    std::vector<std::vector<uint32_t>> affected;
    std::vector<uint32_t> constant;
    GateMap() : affected(kStepBytes * 8) {
      std::vector<uint8_t> bytes(kStepBytes, 0);
      auto eval = [&] { return operands(read_steps(bytes, 1)->front()); };
      const auto zero = eval();
      for (size_t i = 0; i < zero.size(); ++i) {
        for (size_t k = 0; k < 3; ++k)
          record(constant, zero[i][k], i, k);
      }
      for (size_t b = 0; b < affected.size(); ++b) {
        bytes[b/8] ^= uint8_t(1u << (b%8));
        const auto values = eval();
        bytes[b/8] ^= uint8_t(1u << (b%8));
        for (size_t j = 0; j < values.size(); ++j)
          for (size_t k = 0; k < 3; ++k)
            record(affected[b], values[j][k] ^ zero[j][k], j, k);
      }
    }

    static void record(std::vector<uint32_t> &out, uint32_t mask, size_t row, size_t col) {
      while (mask) {
        out.push_back(uint32_t((32 * row + std::countr_zero(mask)) * 3 + col));
        mask &= mask - 1;
      }
    }
  };

  static size_t block_count(size_t bytes) {
    if (bytes > UINT64_MAX / 8) return 0;
    const size_t n = bytes/64 + (bytes%64 < 56 ? 1 : 2);
    // The public verifier provisions resources for this experimental profile.
    return std::has_single_bit(n) && n <= 256 ? n : 0;
  }

  static ByteVector label(size_t bytes, const State &digest) {
    ByteVector label;
    append_label(label, "GH/SHA256/packed-steps/binary256/radius/v1");
    append_length(label, kTerminal);
    append_length(label, bytes);
    for (uint32_t value : digest) append_length(label, value);
    return label;
  }

  std::vector<E> challenges(AggregateIO &io, size_t n) const {
    return io.transcript.draw([&](AggregatePoint &point) {
      std::vector<E> result(n);
      point.elt(result.data(), n, f);
      return result;
    });
  }

  std::vector<E> weights(const std::vector<E> &point, size_t n) const {
    std::vector<E> w{f.one()};
    for (const E &r : point) {
      const size_t half = w.size();
      w.resize(2 * half);
      for (size_t i = 0; i < half; ++i) {
        w[half+i] = f.mulf(w[i], r);
        f.add(w[i], w[half+i]);
      }
    }
    w.resize(n);
    return w;
  }

  // The binding circuit contains only bit equalities. Each equation is
  // multiplied by its own multilinear equality weight on the fresh point.
  E binding_form(std::vector<E> &t, size_t n, size_t bytes, const State &digest,
                 const std::vector<E> &row) const {
    constexpr size_t h_family = size_t(sha::Family::kH);
    size_t h_offset = 8 * 96;
    for (size_t i = 0; i < h_family; ++i) h_offset += 32 * kFamilyWords[i];
    const size_t stride = kStepBytes * 8;
    E constant = f.zero();
    size_t index = 0;
    const auto initial = iv();
    auto add_literal = [&](uint32_t value, size_t bit) {
      if ((value >> bit) & 1) f.add(constant, row[index]);
    };
    for (size_t j = 0; j < n; ++j) {
      for (size_t b = 0; b < 256; ++b, ++index) {
        f.add(t[j*stride + 64*8 + b], row[index]);
        if (j) f.add(t[(j-1)*stride + h_offset + b], row[index]);
        else add_literal(initial[b/32], b%32);
      }
    }
    for (size_t b = 0; b < 256; ++b, ++index) {
      f.add(t[(n-1)*stride + h_offset + b], row[index]);
      add_literal(digest[b/32], b%32);
    }
    const size_t end = n * 64;
    for (size_t i = bytes; i < end; ++i) {
      uint8_t value = 0;
      if (i == bytes) value = 0x80;
      else if (end - i <= 8) value = uint8_t((uint64_t(bytes) * 8) >> (8 * (end-i-1)));
      for (size_t b = 0; b < 8; ++b, ++index) {
        f.add(t[(i/64)*stride + (i%64)*8 + b], row[index]);
        add_literal(value, b);
      }
    }
    return constant;
  }

 public:
  // All opening backends prove these same mixed terminal and boundary
  // equations. A backend with an authenticated native subfield test can
  // omit the two explicit membership openings.
  bool front(AggregateIO &io, size_t n, size_t bytes, const State &digest, size_t cells,
             AggregateDigest &root, typename Fold::JointProof &joint,
             std::span<const E> words, bool native_membership,
             std::vector<SwitchClaim<F>> &claims) const {
    if (cells < n*kWords || (io.proving() && words.size() != cells)) return false;
    if (!io.root(root)) return false;
    for (auto &round : joint.block) if (!io.array(f, round)) return false;
    for (auto &round : joint.gate) if (!io.array(f, round)) return false;
    if (!io.array(f, joint.opening)) return false;
    std::vector<E> block_point, gate_point;
    if (!Fold(f).reduce_joint({}, n, bytes, digest, joint, &root, block_point, gate_point))
      return false;

    const auto mix = challenges(io, 3);
    const size_t binds = 256*n + 256 + (64*n-bytes)*8;
    const auto bind = weights(challenges(io, std::bit_width(binds-1)), binds);
    std::vector<E> member_point;
    if (!native_membership) member_point = challenges(io, std::bit_width(cells-1));
    if (!io.valid()) return false;

    const auto block = weights(block_point, n);
    const auto gate = weights(gate_point, Fold::kGates);
    std::vector<E> gate_mix(3*Fold::kGates);
    for (size_t j = 0; j < Fold::kGates; ++j)
      for (size_t k = 0; k < 3; ++k) gate_mix[3*j+k] = f.mulf(gate[j], mix[k]);
    static const GateMap map;
    E expected = f.zero();
    for (size_t k = 0; k < 3; ++k) f.add(expected, f.mulf(mix[k], joint.opening[k]));
    // The lane weights sum to one on this complete Boolean cube.
    for (auto index : map.constant) f.add(expected, gate_mix[index]);
    claims.assign(native_membership ? 16 : 18, {std::vector<E>(cells, f.zero()), f.zero()});
    // The three gate weights have the same local shape in every block.
    // Transpose and twist it once, then scale by the twisted block coordinate.
    std::vector<std::array<E,16>> local(kWords);
    for (auto &word : local) word.fill(f.zero());
    auto add_bit = [&](auto &word, size_t bit, E coefficient) {
      if (coefficient == f.zero()) return;
      std::array<E,16> twist;
      inverse_frobenius_powers(coefficient, twist.size(), twist.data(), f);
      for (size_t s = 0; s < twist.size(); ++s)
        f.add(word[s], f.mulf(basis_.dual(bit % 16), twist[s]));
    };
    for (size_t b = 0; b < map.affected.size(); ++b) {
      E value = f.zero();
      for (auto index : map.affected[b]) f.add(value, gate_mix[index]);
      add_bit(local[b/16], b, value);
    }
    std::vector<E> binding_bits(n * map.affected.size(), f.zero());
    f.add(expected, binding_form(binding_bits, n, bytes, digest, bind));
    for (size_t j = 0; j < n; ++j) {
      std::array<E,16> scale;
      inverse_frobenius_powers(block[j], scale.size(), scale.data(), f);
      for (size_t w = 0; w < kWords; ++w) {
        const size_t index = j*kWords + w;
        std::array<E,16> word;
        for (size_t s = 0; s < word.size(); ++s) word[s] = f.mulf(local[w][s], scale[s]);
        for (size_t bit = 0; bit < 16; ++bit)
          add_bit(word, bit, binding_bits[index*16+bit]);
        for (size_t s = 0; s < word.size(); ++s) claims[s].weights[index] = word[s];
      }
    }
    if (!native_membership) {
      claims[16].weights = weights(member_point, cells);
      for (auto &r : member_point) r = inverse_frobenius(r, 16, f);
      claims[17].weights = weights(member_point, cells);
    }
    for (auto &c : claims) {
      if (io.proving())
        for (size_t j = 0; j < cells; ++j)
          f.add(c.target, f.mulf(c.weights[j], words[j]));
      if (!io.field(f, c.target)) return false;
    }
    E terminal = f.zero();
    for (size_t s = 0; s < 16; ++s) f.add(terminal, frobenius(claims[s].target, s, f));
    return terminal == expected && (native_membership ||
        claims[16].target == frobenius(claims[17].target, 16, f));
  }

 private:
  bool protocol(AggregateIO &io, size_t n, size_t bytes, const State &digest,
                const SwitchSchedule &schedule, AggregateDigest root, typename Fold::JointProof &joint,
                std::vector<E> words, std::unique_ptr<SwitchCommitment<F>> commitment) const {
    const size_t cells = 16 * schedule.front().k;
    std::vector<SwitchClaim<F>> claims;
    if (!front(io, n, bytes, digest, cells, root, joint, words, false, claims)) return false;
    return recursive_switch_with(f, io, schedule, root, claims.size(),
        [&](const auto &u) { return switch_batch(f, claims, u, cells); },
        std::move(words), std::move(commitment), true) && io.finished();
  }

  const F &f;
  PackedBasis<F> basis_;
};

using PackedBlockFold = BasicPackedBlockFold<GF2_256<>>;

}  // namespace proofs::gordiehowe::folding::sha256_step
#endif
