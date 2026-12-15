// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_BIT_OPENING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_BIT_OPENING_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <vector>

#include "gordiehowe/folding/aggregation_gkr.h"
#include "gordiehowe/folding/streamed_word_commitment.h"
#include "zk/zk_packed.h"

namespace proofs::gordiehowe::folding {

// A public, unmasked multilinear opening on a power-of-two bit table.
// The commitment uses 32-bit subfield words in row-major order. The low
// five coordinates select the bit, the high seven select the source row.
// The verifier pins the root separately (e.g. before a GKR reduction).
class PackedBitOpening {
  template <size_t>
  friend class PackedBinaryRows;

 public:
  using F = GF2_256<>;
  using E = F::Elt;
  using Words = StreamedWordCommitment;
  using Digest = AggregateDigest;

  struct Claim {
    Digest root;
    std::vector<E> point;
    E target;
  };

  // Two word tapes (input and one FFT coset), one row's twiddles,
  // the full-width child and its weights, and a rate-four child tree.
  // Later transforms and interpolation scratch reuse the coset budget.
  static uint64_t projected_bytes(size_t words) {
    if (!Words::valid(words)) return UINT64_MAX;
    const uint64_t k = words / Words::kRows;
    const uint64_t raw = 8 * words + 2 * k + 64 * k + (4 * k / 16) * (16 * 32 + 64);
    return raw * 5 / 4 + 8'000'000'000ULL;
  }

  static std::optional<ByteVector> prove(const Claim& claim, std::span<const uint32_t> words) {
    if (!valid(claim) || words.size() != word_count(claim)) return std::nullopt;
    ByteVector wire;
    AggregateTranscript transcript(label(claim), 65536);
    AggregateIO io(wire, transcript, TerminalEncoding::kOmitCoordinate);
    if (!run(claim, io, words) || !io.finished()) return std::nullopt;
    return wire;
  }

  static bool verify(const Claim& claim, std::span<const uint8_t> wire) {
    if (!valid(claim)) return false;
    AggregateTranscript transcript(label(claim), 65536);
    AggregateIO io(wire, transcript, TerminalEncoding::kOmitCoordinate);
    return run(claim, io, {}) && io.finished();
  }

 private:
  static constexpr size_t kRows = Words::kRows, kRowBits = std::countr_zero(kRows);
  static constexpr size_t kForms = 34;
  using Values = std::array<E, kForms>;

  static size_t word_count(const Claim& claim) { return size_t{1} << (claim.point.size() - 5); }
  static bool valid(const Claim& claim) {
    return claim.point.size() >= 5 && claim.point.size() < 64 &&
           projected_bytes(word_count(claim)) <= 256'000'000'000ULL;
  }

  static ByteVector label(const Claim& claim) {
    ByteVector out;
    append_label(out, "GH/streamed-bit-opening/v1");
    append_length(out, word_count(claim));
    append_frame(out, 0, claim.root.data);
    const F f;
    auto put = [&](const E& x) {
      std::array<uint8_t, F::kBytes> bytes;
      f.to_bytes_field(bytes.data(), x);
      append_frame(out, 1, bytes);
    };
    for (const auto& x : claim.point) put(x);
    put(claim.target);
    return out;
  }

  static E lift(uint32_t word) {
    static const auto digits = [] {
      std::array<std::array<E, 256>, 4> t;
      for (size_t j = 0; j < 4; ++j)
        for (uint64_t b = 0; b < 256; ++b) t[j][b] = E(switch_binary32().of_scalar(b << (8 * j)).n);
      return t;
    }();
    auto x = digits[0][word & 255];
    for (size_t j = 1; j < 4; ++j) x.n = gf2_256_add(x.n, digits[j][(word >> (8 * j)) & 255].n);
    return x;
  }

  // For word point z, form i opens sum_y eq(z^(2^-i), y) * word[y].
  // Twisting the short point avoids applying inverse Frobenius to a
  // table of weights. Factor each equality table over three index ranges.
  struct Form {
    std::vector<E> low, high, rows;
    void init(const F& f, std::span<const E> z) {
      const size_t mid = (z.size() - kRowBits) / 2;
      low = aggregate_eq(f, z.first(mid));
      high = aggregate_eq(f, z.subspan(mid, z.size() - kRowBits - mid));
      rows = aggregate_eq(f, z.last(kRowBits));
    }
    E column(const F& f, size_t j) const {
      return f.mulf(low[j % low.size()], high[j / low.size()]);
    }
  };
  using Forms = std::array<Form, kForms>;

  static bool forms(const F& f, const Claim& claim, AggregateIO& io, Forms& out) {
    const auto z = std::span(claim.point).subspan(5);
    std::array<std::vector<E>, 32> points;
    for (const auto& x : z) {
      std::array<E, 32> powers;
      inverse_frobenius_powers(x, powers.size(), powers.data(), f);
      for (size_t i = 0; i < points.size(); ++i) points[i].push_back(powers[i]);
    }
    for (size_t i = 0; i < 32; ++i) out[i].init(f, points[i]);
    // Independently test word^(2^32) = word on the committed table.
    auto challenge =
        io.transcript.draw([&](AggregatePoint& p) { return aggregate_vector(f, p, z.size()); });
    if (!io.valid()) return false;
    out[32].init(f, challenge);
    for (auto& r : challenge) r = frobenius(r, 32, f);
    out[33].init(f, challenge);
    return true;
  }

  template <size_t N, class Body>
  static std::array<E, N> sum_columns(const F& f, size_t k, Body body) {
    const size_t grain = parallel::grain_for(k, parallel::kChunks);
    std::vector<std::array<E, N>> parts(parallel::chunks(k, grain));
    parallel::for_chunks(k, grain, [&](size_t begin, size_t end) {
      for (size_t j = begin; j < end; ++j) body(parts[begin / grain], j);
    });
    std::array<E, N> result{};
    for (const auto& part : parts)
      for (size_t i = 0; i < N; ++i) f.add(result[i], part[i]);
    return result;
  }

  static Values measure(const F& f, const Forms& forms, std::span<const uint32_t> words) {
    const size_t k = words.size() / kRows;
    return sum_columns<kForms>(f, k, [&](Values& v, size_t j) {
      std::array<E, kRows> column;
      for (size_t row = 0; row < kRows; ++row) column[row] = lift(words[row * k + j]);
      for (size_t i = 0; i < kForms; ++i) {
        E x = f.zero();
        for (size_t row = 0; row < kRows; ++row) f.add(x, f.mulf(forms[i].rows[row], column[row]));
        f.add(v[i], f.mulf(x, forms[i].column(f, j)));
      }
    });
  }

  // Bit b of a word w equals Tr(dual[b]*w). Move each Frobenius power
  // outside the sum using its own twisted opening on the same root.
  static bool check_measurements(const F& f, const Claim& claim, const Values& v) {
    if (frobenius(v[32], 32, f) != v[33]) return false;
    static const PackedBasis<GF2_256<5>> basis(switch_binary32());
    const auto selectors = aggregate_eq(f, std::span(claim.point).first(5));
    E actual = f.zero();
    for (size_t i = 0; i < 32; ++i) {
      E d = f.zero();
      for (size_t b = 0; b < 32; ++b) f.add(d, f.mulf(selectors[b], E(basis.dual_pow(i, b).n)));
      f.add(actual, f.mulf(d, frobenius(v[i], i, f)));
    }
    return actual == claim.target;
  }

  // Evaluate one sumcheck round by replaying the original four-byte
  // words. Fold only the tiny row factors between rounds. The prover
  // never allocates a full-width vector with one value per source word.
  static std::array<E, 2> round(const F& f, const Forms& forms, std::span<const E> prefix,
                                std::span<const uint32_t> words) {
    const size_t k = words.size() / kRows, width = kRows / prefix.size(), half = width / 2;
    return sum_columns<2>(f, k, [&](auto& pair, size_t j) {
      std::array<E, kRows> weights{}, values{};
      for (const auto& form : forms) {
        const E c = form.column(f, j);
        for (size_t row = 0; row < width; ++row) f.add(weights[row], f.mulf(c, form.rows[row]));
      }
      for (size_t t = 0; t < prefix.size(); ++t)
        for (size_t row = 0; row < width; ++row)
          f.add(values[row], f.mulf(prefix[t], lift(words[(t * width + row) * k + j])));
      for (size_t row = 0; row < half; ++row) {
        f.add(pair[0], f.mulf(weights[row], values[row]));
        f.add(pair[1], f.mulf(f.addf(weights[row], weights[row + half]),
                              f.addf(values[row], values[row + half])));
      }
    });
  }

  // The parent is the only stage with four-byte entries. After it,
  // full-width challenges require ordinary 256-bit field elements.
  static SwitchSchedule tail(size_t k) {
    SwitchSchedule result;
    do {
      k = (k + 15) / 16;
      const size_t rate = result.empty() ? 4 : 8;
      result.push_back({k, std::max<size_t>(16, std::bit_ceil(rate * k))});
    } while (k > 4096);
    k = (k + 15) / 16;
    result.push_back({k, std::max<size_t>(16, std::bit_ceil(8 * k))});
    return result;
  }

  static bool open_source(const F& f, AggregateIO& io, const Digest& root, size_t n,
                          std::span<const uint32_t> words, std::span<const size_t> positions,
                          std::span<const E> row_point, std::vector<E>& targets) {
    Words::Opening proof;
    if (io.proving()) {
      proof = Words::scan(words, positions);
      if (proof.root != root) return false;
    }
    std::vector<std::pair<size_t, Digest>> layer;
    for (size_t j = 0; j < positions.size(); ++j) {
      Words::Column bytes{};
      if (io.proving()) bytes = proof.columns[j];
      if (!io.raw(bytes)) return false;
      layer.emplace_back(n + positions[j], Words::leaf(bytes));
      std::array<E, kRows> column;
      for (size_t row = 0; row < kRows; ++row)
        column[row] = lift(u32_of_le(bytes.data() + 4 * row));
      targets.push_back(switch_mle(f, column, row_point));
    }
    return switch_paths(io, root, std::move(layer), [&](size_t i) { return proof.siblings.at(i); });
  }

  static bool run(const Claim& claim, AggregateIO& io, std::span<const uint32_t> words) {
    const F f;
    const size_t k = word_count(claim) / kRows, n = Words::kRate * k;
    Forms measurements;
    if (!forms(f, claim, io, measurements)) return false;
    Values v{};
    if (io.proving()) v = measure(f, measurements, words);
    if (!io.array(f, v) || !check_measurements(f, claim, v)) return false;
    auto u = io.transcript.draw([&](AggregatePoint& p) { return aggregate_vector(f, p, kForms); });
    if (!io.valid()) return false;
    E target = f.zero();
    for (size_t i = 0; i < kForms; ++i) {
      f.add(target, f.mulf(v[i], u[i]));
      for (auto& w : measurements[i].rows) f.mul(w, u[i]);
    }
    std::vector<E> point, prefix{f.one()};
    for (size_t width = kRows; width > 1; width /= 2) {
      std::array<E, 2> pair{};
      if (io.proving()) pair = round(f, measurements, prefix, words);
      if (!io.array(f, pair)) return false;
      const auto r = io.transcript.draw([&](AggregatePoint& p) { return p.elt(f); });
      if (!io.valid()) return false;
      point.push_back(r);
      // In characteristic two p(1)+p(0) = c1+c2.
      target = f.addf(pair[0], f.mulf(r, f.addf(f.addf(target, pair[1]), f.mulf(r, pair[1]))));
      for (auto& form : measurements)
        for (size_t j = 0; j < width / 2; ++j)
          form.rows[j] = switch_line(f, form.rows[j], form.rows[j + width / 2], r);
      if (io.proving()) {
        const size_t count = prefix.size();
        prefix.resize(2 * count);
        for (size_t j = count; j-- > 0;) {
          const auto high = f.mulf(prefix[j], r);
          prefix[2 * j] = f.addf(prefix[j], high);
          prefix[2 * j + 1] = high;
        }
      }
    }

    const auto schedule = tail(k);
    const auto first = schedule.front();
    std::vector<E> child;
    std::unique_ptr<SwitchCommitment<F>> commitment;
    Digest child_root{};
    if (io.proving()) {
      child.resize(first.cells(), f.zero());
      parallel::for_each(k, parallel::grain_for(k, parallel::kChunks), [&](size_t j) {
        for (size_t row = 0; row < kRows; ++row)
          f.add(child[j], f.mulf(prefix[row], lift(words[row * k + j])));
      });
      const SwitchDomain<F> grid(f, first);
      commitment = std::make_unique<SwitchCommitment<F>>(f, first, child, grid);
      child_root = commitment->root();
    }
    if (!io.root(child_root)) return false;
    const auto queries = switch_radius_queries(k, n);
    if (!queries) return false;
    const auto positions =
        io.transcript.draw([&](AggregatePoint& p) { return p.subset(n, *queries); });
    std::vector<E> targets;
    if (!io.valid() || !open_source(f, io, claim.root, n, words, positions, point, targets))
      return false;

    // Batch the folded endpoint with all parent query claims. On small
    // tables use the same prefix of the 32-bit additive grid as on large
    // tables, bypassing the compact switch's automatic 16-bit grid choice.
    auto initial = [&](const std::vector<E>& scales) {
      SwitchClaim<F> out{std::vector<E>(first.cells(), f.zero()), f.mulf(target, scales[0])};
      for (size_t j = 0; j < k; ++j) {
        E w = f.zero();
        for (const auto& form : measurements) f.add(w, f.mulf(form.rows[0], form.column(f, j)));
        out.weights[j] = f.mulf(w, scales[0]);
      }
      for (size_t j = 0; j < positions.size(); ++j)
        f.add(out.target, f.mulf(targets[j], scales[1 + j]));
      const SwitchDomain<F> grid(f, {k, std::max<size_t>(n, 1 << 17), kRows, true});
      grid.add_query_weights(positions, std::span(scales).subspan(1), out.weights);
      return out;
    };
    return recursive_switch_with(f, io, schedule, child_root, 1 + positions.size(), initial,
                                 std::move(child), std::move(commitment), true);
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
