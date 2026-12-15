// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_WALLET_H_PROOF_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_WALLET_H_PROOF_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <span>
#include <vector>

#include "gordiehowe/folding/issued_wallet_h_block.h"
#include "gordiehowe/folding/packed_binary_rows.h"
#include "gordiehowe/folding/signed_wallet_h_leaf.h"

namespace proofs::gordiehowe::folding {

// A single packed bit commitment for every H leaf in the group. First
// reduce the repeated SHA and opening equations over the leaf index,
// then reduce the two wire indices of the resulting quadratic form.
// All coins, including the final line reduction, follow the same root.
class PackedWalletHProof : private PackedBinaryRows<20> {
  using Circuit = SignedWalletHCircuit;
  using Shape = SignedWalletHLeaves;
  using Column = Circuit::Column;
  using Opening = Circuit::Opening;
  static constexpr size_t kMessage = 2 + 8 * Circuit::kNonce;
  static constexpr size_t kGate = 2 + 8 * Circuit::kColumnBytes;
  using Coeff = std::array<E, Circuit::kWords>;
  const size_t count_;
  std::array<E, 128> basis_, difference_;

 public:
  static constexpr uint8_t kVersion = 2;

  explicit PackedWalletHProof(size_t count) : count_(count) {
    const auto& s = Shape::shape();
    check(kGate + s.ends.size() <= kSize && s.ends.size() + 259 <= kSize, "H shape too large");
    const Circuit::F inner;
    for (size_t b = 0; b < 128; ++b) {
      std::array<uint8_t, 16> bytes{};
      bytes[b / 8] = 1 << (b % 8);
      auto x = *inner.of_bytes_field(bytes.data());
      basis_[b] = wallet_lift(f_, x);
      difference_[b] = f_.addf(frobenius(basis_[b], 16, f_), basis_[b]);
    }
  }

  size_t count() const { return count_; }
  auto digest() const {
    constexpr std::string_view name = "GH/packed-wallet-H/1";
    return std::span(reinterpret_cast<const uint8_t*>(name.data()), name.size());
  }

  static uint64_t projected_bytes(size_t lanes, size_t batch) {
    if (!batch || batch > StreamedWordCommitment::kMaxWords / kWords / Circuit::kQueries ||
        lanes > UINT32_MAX)
      return UINT64_MAX;
    const size_t leaves = std::bit_ceil(batch * Circuit::kQueries);
    // The tape remains live across the lane and wire reductions. Up to
    // sixteen workers need two wire vectors each. Allow 4 GB for the
    // reductions, their shared SHA shape, scratch and auxiliary tables.
    const uint64_t opening = PackedBitOpening::projected_bytes(leaves * kWords);
    return opening + 4'000'000'000ULL + 1'000'000ULL * lanes + 4096ULL * leaves;
  }

  ByteVector prove(const Digest& context, std::span<const Opening> data,
                   std::span<const Column> columns, RandomEngine&) const {
    if (!valid(data) || columns.size() != count_) return {};
    std::optional<internal::TaskPool> pool;
    if (!parallel::current && default_multithreaded()) {
      const auto threads = std::min<size_t>(parallel::kChunks, internal::available_cores());
      if (threads > 1) pool.emplace(threads - 1);
    }
    parallel::Scope scope(pool ? &*pool : parallel::current);
    const size_t leaves = std::bit_ceil(count_);
    std::vector<uint32_t> tape(leaves * kWords);
    parallel::for_each(leaves, 1, [&](size_t i) {
      encode(columns[std::min(i, count_ - 1)], std::span(tape).subspan(i * kWords, kWords));
    });
    ByteVector wire;
    AggregateTranscript tr(label(context, data), 65536);
    AggregateIO io(wire, tr, TerminalEncoding::kOmitCoordinate);
    if (!run(data, io, tape) || !io.finished()) return {};
    return wire;
  }

  bool verify(const Digest& context, std::span<const Opening> data, const ByteVector& proof) const {
    if (!valid(data)) return false;
    AggregateTranscript tr(label(context, data), 65536);
    AggregateIO io(std::span<const uint8_t>(proof), tr, TerminalEncoding::kOmitCoordinate);
    return run(data, io, {}) && io.finished();
  }

 private:
  bool valid(std::span<const Opening> data) const {
    return data.size() == count_ && count_ && count_ % Circuit::kQueries == 0 &&
           projected_bytes(count_ / Circuit::kQueries, count_ / Circuit::kQueries) <=
               kAggregateMemoryLimit;
  }

  ByteVector label(const Digest& context, std::span<const Opening> data) const {
    SHA256 hash;
    const Circuit::F h;
    auto absorb = [&](const auto& x) {
      uint8_t bytes[16];
      h.to_bytes_field(bytes, x);
      hash.Update(bytes, 16);
    };
    for (const auto& x : data) {
      hash.Update(x.digest.data, 32);
      for (const auto& c : x.coeff) absorb(c);
      for (const auto& c : x.beta) absorb(c);
      absorb(x.r_target);
      absorb(x.f_target);
    }
    Digest public_inputs;
    hash.DigestData(public_inputs.data);
    ByteVector label;
    append_frame(label, 0, digest());
    append_length(label, count_);
    append_frame(label, 0, context.data);
    append_frame(label, 0, public_inputs.data);
    return label;
  }

  static void encode(const Column& source, std::span<uint32_t> tape) {
    const auto& s = Shape::shape();
    std::vector<uint8_t> bits(kGate + s.ends.size());
    bits[0] = 1;
    for (size_t j = 0; j < 8 * source.size(); ++j) bits[2 + j] = (source[j / 8] >> (j % 8)) & 1;
    size_t at = 0;
    for (size_t j = 0; j < s.ends.size(); ++j) {
      uint8_t bit = 0;
      for (; at < s.ends[j]; ++at) {
        const auto [l, r] = s.products[at];
        bit ^= bits[l] & bits[r];
      }
      bits[kGate + j] = bit;
    }
    for (size_t i = 0; i < bits.size(); ++i) tape[i / 32] |= uint32_t(bits[i]) << (i % 32);
  }

  // In H(v) = target the SHA output bits and both solved rows have
  // public right hand sides. The subfield test has target zero.
  E equations(const Opening& x, const Vec& gate, Coeff& w) const {
    const size_t d = Shape::shape().ends.size();
    const E r = gate[d + 256], b = gate[d + 257];
    E t = f_.addf(f_.mulf(r, wallet_lift(f_, x.r_target)), f_.mulf(b, wallet_lift(f_, x.f_target)));
    for (size_t i = 0; i < 256; ++i)
      if ((x.digest.data[i / 8] >> (i % 8)) & 1) f_.add(t, gate[d + i]);
    w[0] = b;
    w[1] = f_.addf(r, f_.mulf(b, wallet_lift(f_, x.beta[0])));
    for (size_t i = 0; i < x.coeff.size(); ++i)
      w[2 + i] = f_.addf(f_.mulf(r, wallet_lift(f_, x.coeff[i])),
                         f_.mulf(b, wallet_lift(f_, x.beta[1 + i])));
    return t;
  }

  // For the leading coefficient on a line only quadratic terms
  // survive. v[0] is then the difference of two public ones, i.e. zero.
  E evaluate(const Vec& gate, const Vec& v, const Coeff& w, bool leading) const {
    const auto& s = Shape::shape();
    F::Accum acc{};
    size_t at = 0;
    for (size_t j = 0; j < s.ends.size(); ++j) {
      E y = leading ? f_.zero() : v[kGate + j];
      for (; at < s.ends[j]; ++at) {
        const auto [l, r] = s.products[at];
        if (r)
          f_.add(y, f_.mulf(v[l], v[r]));
        else if (!leading)
          f_.add(y, v[l]);
      }
      f_.mac(acc, gate[j], y);
    }
    const size_t d = s.ends.size();
    if (!leading) {
      for (size_t i = 0; i < 256; ++i) f_.mac(acc, gate[d + i], v[s.digest[i]]);
      for (size_t i = 0; i < 128; ++i)
        f_.mac(acc, v[kMessage + 3 * 128 + i], f_.mulf(difference_[i], gate[d + 258]));
    }
    for (size_t j = 0; j < w.size(); ++j) {
      F::Accum word{};
      for (size_t i = 0; i < 128; ++i) f_.mac(word, basis_[i], v[kMessage + j * 128 + i]);
      f_.mac(acc, w[j], f_.reduce(word));
    }
    return f_.reduce(acc);
  }

  bool lanes(AggregateIO& io, const Vec& gate, std::span<const Opening> data,
             std::span<const uint32_t> tape, Vec& z, Coeff& out, E& claim) const {
    const size_t count = std::bit_ceil(count_);
    auto a = io.transcript.draw(
        [&](AggregatePoint& p) { return aggregate_vector(f_, p, std::countr_zero(count)); });
    if (!io.valid()) return false;
    std::vector<Coeff> coefficients(count);
    const Vec weights = aggregate_eq(f_, a);
    Vec targets(count);
    claim = f_.zero();
    for (size_t i = 0; i < count; ++i) {
      targets[i] = equations(data[std::min(i, count_ - 1)], gate, coefficients[i]);
      f_.add(claim, f_.mulf(targets[i], weights[i]));
    }
    for (size_t width = count; width > 1; width /= 2) {
      const size_t half = width / 2;
      std::array<E, 3> msg{};
      if (io.proving()) {
        const Vec prefix = aggregate_eq(f_, z);
        const Vec suffix = aggregate_eq(f_, std::span(a).subspan(z.size() + 1));
        const size_t grain = parallel::grain_for(half, parallel::kChunks);
        std::vector<std::array<E, 3>> sums(parallel::chunks(half, grain));
        parallel::for_chunks(half, grain, [&](size_t begin, size_t end) {
          Vec x, y;
          auto& total = sums[begin / grain];
          for (size_t j = begin; j < end; ++j) {
            fold(x, tape, (2 * j) * prefix.size(), prefix);
            fold(y, tape, (2 * j + 1) * prefix.size(), prefix);
            const auto& lo = coefficients[2 * j];
            const auto& hi = coefficients[2 * j + 1];
            // Original Boolean endpoints are the public affine targets.
            const E left = z.empty() ? targets[2 * j] : evaluate(gate, x, lo, false);
            const E right = z.empty() ? targets[2 * j + 1] : evaluate(gate, y, hi, false);
            for (size_t i = 0; i < kSize; ++i) f_.add(x[i], y[i]);
            Coeff delta;
            for (size_t i = 0; i < delta.size(); ++i) delta[i] = f_.addf(lo[i], hi[i]);
            const E c = evaluate(gate, x, delta, true);
            f_.add(total[0], f_.mulf(suffix[j], left));
            f_.add(total[1], f_.mulf(suffix[j], right));
            f_.add(total[2], f_.mulf(suffix[j], c));
          }
        });
        for (const auto& sum : sums)
          for (size_t i = 0; i < 3; ++i) f_.add(msg[i], sum[i]);
      }
      if (!io.array(f_, msg) || switch_line(f_, msg[0], msg[1], a[z.size()]) != claim) return false;
      const auto r = draw(io);
      if (!io.valid()) return false;
      z.push_back(r);
      claim = line(msg[0], msg[1], msg[2], r);
      for (size_t j = 0; j < half; ++j)
        for (size_t i = 0; i < out.size(); ++i)
          coefficients[j][i] =
              switch_line(f_, coefficients[2 * j][i], coefficients[2 * j + 1][i], r);
    }
    out = coefficients.front();
    return true;
  }

  // Wire 0 and wire 1 in the template denote public one and zero.
  // Place them in a virtual upper half, outside the committed bit table.
  template <class Visit>
  void matrix(const Vec& gate, const Coeff& w, Visit visit) const {
    const auto& s = Shape::shape();
    auto slot = [](size_t j) { return j < 2 ? kSize + j : j; };
    size_t at = 0;
    for (size_t j = 0; j < s.ends.size(); ++j) {
      for (; at < s.ends[j]; ++at) {
        const auto [l, r] = s.products[at];
        visit(slot(l), slot(r), gate[j]);
      }
      visit(kGate + j, kSize, gate[j]);
    }
    const size_t d = s.ends.size();
    for (size_t i = 0; i < 256; ++i) visit(slot(s.digest[i]), kSize, gate[d + i]);
    for (size_t j = 0; j < w.size(); ++j) {
      for (size_t i = 0; i < 128; ++i) {
        E weight = f_.mulf(w[j], basis_[i]);
        if (j == 3) f_.add(weight, f_.mulf(gate[d + 258], difference_[i]));
        visit(kMessage + j * 128 + i, kSize, weight);
      }
    }
  }

  bool run(std::span<const Opening> openings, AggregateIO& io,
           std::span<const uint32_t> tape) const {
    Digest root{};
    if (io.proving()) root = StreamedWordCommitment::scan(tape).root;
    if (!io.root(root)) return false;
    const auto g =
        io.transcript.draw([&](AggregatePoint& p) { return aggregate_vector(f_, p, std::countr_zero(kSize)); });
    if (!io.valid()) return false;
    const auto gate = aggregate_eq(f_, g);
    E claim;
    Vec lane;
    Coeff w;
    if (!lanes(io, gate, openings, tape, lane, w, claim)) return false;

    return finish(io, tape, root, lane, claim, [&](auto visit) { matrix(gate, w, visit); });
  }
};

using PackedWalletHBlock = WalletHBlock<PackedWalletHProof>;

}  // namespace proofs::gordiehowe::folding
#endif
