// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_QUADRATIC_AGGREGATE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_QUADRATIC_AGGREGATE_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <limits>
#include <optional>
#include <tuple>

#include "gordiehowe/folding/aggregation_gkr.h"

namespace proofs::gordiehowe::folding {

// A public schedule, independent of witness values and Merkle queries.
// Use wide first rows for bit tapes, then narrower rows after folding has
// mixed the inputs with full-field challenges. The last child is disclosed.
inline SwitchSchedule compact_switch_schedule(size_t cells, size_t terminal, bool binary,
                                               bool codewords) {
  if (!cells || terminal < 16 || cells > (uint64_t{1} << 32)) return {};
  SwitchSchedule stages;
  const size_t stop = std::min<size_t>(terminal, 1024);
  do {
    const bool source = stages.empty();
    size_t rows = cells <= 4096 ? 4 : 8;
    if (source) {
      if (codewords || cells <= 4096) rows = 16;
      else if (!binary) rows = 32;
      else rows = cells <= 128*16384 ? 128 : 64;
    }
    const size_t k = (cells + rows-1) / rows;
    size_t n = std::max<size_t>(16, std::bit_ceil((cells <= 4096 ? 4 : 8)*k));
    // Fitting this grid into GF(2^16) halves the narrow binary wire
    // width. The exact query count compensates for the smaller distance.
    if (source && binary && !codewords && k <= 16384) n = std::min<size_t>(n, 65536);
    stages.push_back({k, n, rows, source});
    cells = k;
  } while (cells > stop);
  const size_t k = (cells+15)/16;
  stages.push_back({k, std::max<size_t>(16, std::bit_ceil(8*k))});
  return stages;
}

inline constexpr uint64_t kAggregateMemoryLimit = 256'000'000'000ULL;

// Accumulate in a wide type so that an over-budget dimension cannot wrap
// into a small allocation estimate. The factor of two covers vector growth
// and rounding a gate equality table up to a power of two.
struct AggregateMemory {
  using Wide = unsigned __int128;
  Wide bytes = 0;

  template <class F>
  void add_gkr(Wide corners, Wide equations, Wide bits, Wide cells) {
    bytes += 2 * corners * sizeof(AggregateCorner<F>) + 2 * bits * sizeof(size_t);
    bytes += (corners + 2*bits + 1) * sizeof(AggregateWiringTerm<typename F::Elt>);
    bytes += 2 * (equations + bits + 1) * F::kBytes;
    bytes += 12 * cells * F::kBytes;
  }

  template <class F>
  void add_field(const AggregateFieldProgram<F>& p) {
    if (p.schedule.empty()) return;
    add_gkr<F>(p.corners.size(), p.equations, p.bit_cells.size(), p.cells());
    for (size_t i = 0; i+1 < p.schedule.size(); ++i) {
      const auto& grid = p.schedule[i];
      bytes += Wide(grid.n) * (grid.rows * F::kBytes + 2 * sizeof(AggregateDigest));
      // A binary worker holds two padded rows plus FFT temporaries.
      // Odd workers hold one base-field row, with shared factor tables.
      if constexpr (F::kCharacteristicTwo)
        bytes += (parallel::kChunks*4+8) * Wide(std::bit_ceil(grid.k)) * F::kBytes;
      else
        bytes += (parallel::kChunks+12) * Wide(grid.n) * sizeof(Fp64G::Elt);
    }
  }

  uint64_t with_headroom() const {
    return static_cast<uint64_t>(std::min<Wide>(UINT64_MAX, 8'000'000'000ULL + bytes*5/4));
  }
};

struct AggregateProgram {
  size_t stream_budget;
  AggregateFieldProgram<Fp64G4> odd;
  AggregateFieldProgram<GF2_256<>> binary;
  bool radius_queries = false;

  bool compact_switch() const {
    return !odd.schedule.empty() && odd.schedule.front().packed;
  }

  std::array<size_t, 2> terminal_rows() const {
    auto rows = [](const SwitchSchedule& s) { return s.at(s.size()-2).rows; };
    return {rows(odd.schedule), rows(binary.schedule)};
  }

  // Call before sizing the assignment and pinning the program. The new
  // schedule can extend the zero suffix, never move a GKR input slot.
  bool set_compact_switch(size_t terminal) {
    if (radius_queries || !valid_schedule<Fp64G4>(odd.schedule) ||
        !valid_schedule<GF2_256<>>(binary.schedule)) return false;
    auto a = compact_switch_schedule(odd.cells(), terminal, false, !odd.codewords.empty());
    auto h = compact_switch_schedule(binary.cells(), terminal, true, !binary.codewords.empty());
    if (a.empty() || h.empty()) return false;
    odd.schedule = std::move(a);
    binary.schedule = std::move(h);
    radius_queries = true;
    return true;
  }

  // Planning estimate for the native wallet and RS producers. Count both
  // fields, all Merkle levels, the resident program and GKR work together
  // even where lifetimes do not overlap. Allow 16 simultaneous transforms,
  // 25% allocator headroom and 8 GB for replay, auxiliary tables and runtime.
  // This controls producer admission, never the proof's acceptance relation.
  uint64_t projected_prover_bytes() const {
    AggregateMemory memory;
    memory.add_field(odd);
    memory.add_field(binary);
    return memory.with_headroom();
  }

  static bool valid_query_rate(size_t rate) {
    return !rate || (std::has_single_bit(rate) && rate >= 2 && rate <= 32);
  }

  // The message dimensions and terminal disclosure stay fixed. Change only
  // the grids before computing the public circuit pin.
  bool set_query_rate(size_t rate) {
    if (compact_switch() || !valid_query_rate(rate)) return false;
    if (!rate) return !radius_queries;
    const size_t max_k = std::bit_floor(SIZE_MAX)/rate;
    for (const auto* schedule : {&odd.schedule, &binary.schedule})
      if (std::any_of(schedule->begin(), schedule->end(),
                      [&](const auto& grid) { return grid.k > max_k; })) return false;
    for (auto* schedule : {&odd.schedule, &binary.schedule})
      for (auto& grid : *schedule) grid.n = std::max<size_t>(16, std::bit_ceil(rate*grid.k));
    radius_queries = true;
    return true;
  }

  // This is also the canonical byte stream for exporting the verifier's
  // actual numerical circuits, tape layout, grids, and sampler budget.
  template <class Sink>
  void write_pin_input(Sink& hash) const {
    const bool has_sites = !odd.sites.empty() || !binary.sites.empty();
    auto has_rs = [](const auto& sites) {
      return std::any_of(sites.begin(), sites.end(), [](const auto& site) { return site.wallet_rs; });
    };
    const bool wallet_rs = has_rs(odd.sites) || has_rs(binary.sites);
    const bool codewords = !odd.codewords.empty() || !binary.codewords.empty();
    const std::string_view name = codewords ? "GH-aggregate-quadratics/4" :
        wallet_rs ? "GH-aggregate-quadratics/3" :
        (has_sites ? "GH-aggregate-quadratics/2" : "GH-aggregate-quadratics/1");
    if (compact_switch()) {
      constexpr std::string_view prefix = "GH-aggregate-compact-switch/1";
      hash.Update(reinterpret_cast<const uint8_t*>(prefix.data()), prefix.size());
    } else if (radius_queries) {
      constexpr std::string_view prefix = "GH-aggregate-radius-queries/1";
      hash.Update(reinterpret_cast<const uint8_t*>(prefix.data()), prefix.size());
    }
    hash.Update(reinterpret_cast<const uint8_t*>(name.data()), name.size());
    hash.Update8(stream_budget);
    hash.Update8(compact_switch() ? kPackedSwitchQueries : kSwitchQueries);
    auto field_program = [&]<class F>(const F& f, const AggregateFieldProgram<F>& p) {
      auto scalar = [&](const typename F::Elt& elt) {
        std::array<uint8_t, F::kBytes> value;
        f.to_bytes_field(value.data(), elt);
        hash.Update(value.data(), value.size());
      };
      hash.Update8(p.schedule.size());
      for (auto s : p.schedule) {
        hash.Update8(s.k);
        hash.Update8(s.n);
        if (compact_switch()) hash.Update8(s.rows);
      }
      hash.Update8(p.equations);
      hash.Update8(p.corners.size());
      // Batch the canonical little-endian records. Both the program file
      // and the pin consume the same bytes, independent of struct padding.
      constexpr size_t stride = 24 + F::kBytes;
      std::array<uint8_t, 64 * stride> buffer;
      size_t used = 0;
      for (const auto& c : p.corners) {
        auto* record = buffer.data() + used;
        u64_to_le(record, c.equation);
        u64_to_le(record + 8, c.left);
        u64_to_le(record + 16, c.right);
        f.to_bytes_field(record + 24, c.coefficient);
        used += stride;
        if (used == buffer.size()) {
          hash.Update(buffer.data(), used);
          used = 0;
        }
      }
      if (used) hash.Update(buffer.data(), used);
      hash.Update8(p.zero_pad);
      hash.Update8(p.bit_cells.size());
      for (size_t z : p.bit_cells) hash.Update8(z);
      auto forms = [&](const auto& coordinates) {
        hash.Update8(coordinates.size());
        for (const auto& row : coordinates) {
          hash.Update8(row.size());
          for (const auto& form : row) {
            scalar(form.constant);
            hash.Update8(form.terms.size());
            for (const auto& [z, weight] : form.terms) {
              hash.Update8(z);
              scalar(weight);
            }
          }
        }
      };
      forms(p.maps);
      if (has_sites || codewords) {
        hash.Update8(p.sites.size());
        for (const auto& site : p.sites) {
          if (wallet_rs || codewords) hash.Update8(site.wallet_rs);
          hash.Update8(site.rows.size());
          for (const auto& row : site.rows) {
            hash.Update8(row.size());
            for (const auto& [index, weight] : row) {
              hash.Update8(index);
              scalar(weight);
            }
          }
          forms(site.inputs);
          forms(site.outputs);
        }
      }
      if (codewords) {
        hash.Update8(p.codewords.size());
        for (const auto& site : p.codewords) {
          hash.Update8(site.k);
          hash.Update8(site.n);
          hash.Update8(site.lane_offsets.size());
          for (size_t off : site.lane_offsets) hash.Update8(off);
        }
      }
    };
    field_program(Fp64G4{}, odd);
    field_program(GF2_256<>{}, binary);
  }

  AggregateDigest pin() const {
    SHA256 hash;
    write_pin_input(hash);
    AggregateDigest out;
    hash.DigestData(out.data);
    return out;
  }

  bool valid_shape(const AggregationBlock& public_block) const {
    if (odd.schedule.empty() || binary.schedule.empty() ||
        odd.schedule.front().packed != binary.schedule.front().packed ||
        stream_budget < 32 || public_block.capacity % 32 ||
        public_block.capacity > std::numeric_limits<uint32_t>::max() / 8 ||
        public_block.statements.empty() ||
        public_block.statements.size() > std::numeric_limits<size_t>::max()/2) return false;
    const size_t lanes = std::bit_ceil(public_block.statements.size());
    const size_t words = public_block.capacity / 32;
    return odd.valid(words, lanes, Fp64G4{}, radius_queries) &&
           binary.valid(words, lanes, GF2_256<>{}, radius_queries);
  }

  bool valid(const AggregationBlock& public_block) const {
    return valid_shape(public_block) && public_block.outer_pin == pin();
  }
};

struct AggregateAssignment {
  std::vector<Fp64G4::Elt> odd;
  std::vector<GF2_256<>::Elt> binary;
};

// Public roots for applications in which a verifier knows the commitments
// independently of the proof. Build the trees one at a time.
inline std::optional<std::array<AggregateDigest, 2>> aggregate_assignment_roots(
    const AggregationBlock& block, const AggregateProgram& p, const AggregateAssignment& w) {
  if (!p.valid(block) || w.odd.size() != p.odd.cells() || w.binary.size() != p.binary.cells() ||
      (p.compact_switch() && p.projected_prover_bytes() > kAggregateMemoryLimit))
    return std::nullopt;
  auto commit = []<class F>(const F& f, const AggregateFieldProgram<F>& field,
                            const std::vector<typename F::Elt>& cells) {
    const auto grid = field.schedule.front();
    const SwitchDomain<F> domain(f, grid);
    return SwitchCommitment<F>(f, grid, cells, domain).root();
  };
  return std::array{commit(Fp64G4{}, p.odd, w.odd), commit(GF2_256<>{}, p.binary, w.binary)};
}

using AggregateCounts = std::array<uint32_t, 256>;

// Enumerate r^j*x^i in the binary field's polynomial basis.
template <class Visitor>
void aggregate_bit_weights(const GF2_256<>& f, GF2_256<>::Elt r, size_t words,
                           Visitor visit) {
  auto power = f.one();
  const auto x = f.of_scalar_field(2);
  for (size_t j = 0; j < words; ++j) {
    auto weight = power;
    for (size_t i = 0; i < 256; ++i) {
      visit(256*j+i, weight);
      f.mul(weight, x);
    }
    f.mul(power, r);
  }
}

inline bool aggregate_counts(AggregateIO& io, const AggregateProgram& program,
                             const AggregateAssignment* witness, GF2_256<>::Elt r,
                             AggregateCounts& counts) {
  const size_t bits = program.odd.bit_cells.size();
  const Fp64G4 odd;
  const GF2_256<> binary;
  if (witness) {
    aggregate_bit_weights(binary, r, bits/256, [&](size_t z, auto weight) {
      if (witness->odd[program.odd.bit_cells[z]] != odd.one()) return;
      const auto limbs = weight.unpack().u64();
      for (size_t i = 0; i < limbs.size(); ++i)
        for (uint64_t v = limbs[i]; v; v &= v-1) ++counts[64*i+std::countr_zero(v)];
    });
  }
  std::array<uint8_t, 1024> bytes{};
  for (size_t t = 0; t < counts.size(); ++t)
    for (size_t j = 0; j < 4; ++j) bytes[4*t+j] = uint8_t(counts[t] >> (8*j));
  if (!io.string(bytes)) return false;
  for (size_t t = 0; t < counts.size(); ++t) {
    counts[t] = 0;
    for (size_t j = 0; j < 4; ++j) counts[t] |= uint32_t(bytes[4*t+j]) << (8*j);
    if (counts[t] > bits) return false;
  }
  return true;
}

inline void add_reconciliation(const Fp64G4& f, const std::vector<size_t>& loc,
                               GF2_256<>::Elt r, const AggregateCounts& counts,
                               std::span<const Fp64G4::Elt> u, SwitchClaim<Fp64G4>& out) {
  // Eight at a time avoids adding individual coordinates of every 256-bit
  // binary coefficient in the odd field.
  std::array<std::array<Fp64G4::Elt, 256>, 32> lookup;
  for (size_t j = 0; j < 32; ++j) {
    lookup[j][0] = f.zero();
    for (unsigned v = 1; v < 256; ++v)
      lookup[j][v] = f.addf(lookup[j][v & (v-1)], u[8*j+std::countr_zero(v)]);
  }
  const GF2_256<> binary;
  aggregate_bit_weights(binary, r, loc.size()/256, [&](size_t z, auto weight) {
    std::array<uint8_t, 32> bytes;
    binary.to_bytes_field(bytes.data(), weight);
    for (size_t j = 0; j < 32; ++j) f.add(out.weights[loc[z]], lookup[j][bytes[j]]);
  });
  for (size_t t = 0; t < 256; ++t) f.add(out.target, f.mulf(u[t], f.of_scalar(counts[t])));
}

inline void add_reconciliation(const GF2_256<>& f, const std::vector<size_t>& loc,
                               GF2_256<>::Elt r, const AggregateCounts& counts,
                               std::span<const GF2_256<>::Elt> u, SwitchClaim<GF2_256<>>& out) {
  aggregate_bit_weights(f, r, loc.size()/256, [&](size_t z, auto weight) {
    f.add(out.weights[loc[z]], f.mulf(u[0], weight));
  });
  std::array<uint8_t, 32> bytes{};
  for (size_t t = 0; t < 256; ++t) bytes[t/8] |= (counts[t] & 1) << (t%8);
  f.add(out.target, f.mulf(u[0], *f.of_bytes_field(bytes.data())));
}

template <class F>
void aggregate_lane_form(const F& f, std::span<const typename F::Elt> lanes,
                         const std::vector<AggregateAffine<F>>& coordinate,
                         typename F::Elt coefficient, SwitchClaim<F>& out) {
  for (size_t l = 0; l < lanes.size(); ++l) {
    const auto scale = f.mulf(coefficient, lanes[l]);
    const auto& form = coordinate[l];
    f.sub(out.target, f.mulf(scale, form.constant));
    for (const auto& [z, weight] : form.terms) f.add(out.weights[z], f.mulf(scale, weight));
  }
}

// For Y=A·X check <u,Y>−<Aᵀu,X>. A is applied once for this site;
// only the lane weights and their public affine forms depend on the wallet.
template <class F>
void aggregate_linear_site(const F& f, const AggregateLinearSite<F>& site,
                           std::span<const typename F::Elt> lanes,
                           std::span<const typename F::Elt> u, SwitchClaim<F>& out) {
  for (size_t j = 0; j < site.outputs.size(); ++j)
    aggregate_lane_form(f, lanes, site.outputs[j], u[j], out);
  std::vector<typename F::Elt> transpose;
  if (site.wallet_rs) {
    transpose = wallet_interpolation_transpose(f, site.inputs.size(), u);
  } else {
    transpose.assign(site.inputs.size(), f.zero());
    for (size_t j = 0; j < site.rows.size(); ++j)
      for (const auto& [i, weight] : site.rows[j])
        f.add(transpose[i], f.mulf(u[j], weight));
  }
  for (size_t i = 0; i < transpose.size(); ++i)
    aggregate_lane_form(f, lanes, site.inputs[i], f.negf(transpose[i]), out);
}

template <class F>
void aggregate_codewords(const F& f, const AggregateWalletCodewords& site,
                         std::span<const typename F::Elt> lanes,
                         std::span<const typename F::Elt> u, SwitchClaim<F>& out) {
  const auto transpose = wallet_interpolation_transpose(f, site.k, u);
  std::vector<typename F::Elt> residual(u.begin(), u.end());
  for (size_t i = 0; i < site.k; ++i) f.sub(residual[i], transpose[i]);
  for (size_t l = 0; l < lanes.size(); ++l) {
    const size_t off = site.lane_offsets[l];
    for (size_t j = 0; j < site.n; ++j)
      f.add(out.weights[off+j], f.mulf(lanes[l], residual[j]));
  }
}

template <class F>
bool aggregate_field(const F& f, AggregateIO& io, const AggregateFieldProgram<F>& p,
                     AggregateDigest root, GF2_256<>::Elt r, const AggregateCounts& counts,
                     std::span<const typename F::Elt> point,
                     std::vector<typename F::Elt> message,
                     std::unique_ptr<SwitchCommitment<F>> commitment, bool radius_queries) {
  using E = typename F::Elt;
  auto gkr = aggregate_gkr(f, io, p, message);
  if (!gkr) return false;
  const auto claims = p.initial_claim_count();
  if (!claims) return false;
  auto initial = [&](const std::vector<E>& u) {
    constexpr size_t gkr_rows = 5;
    auto out = std::move(*gkr).batch(f, std::span(u).first(gkr_rows), p.zero_pad);
    size_t a = gkr_rows;
    const auto lanes = aggregate_eq(f, point);
    for (const auto& row : p.maps) {
      aggregate_lane_form(f, lanes, row, u[a++], out);
    }
    for (const auto& site : p.sites) {
      aggregate_linear_site(f, site, lanes, std::span(u).subspan(a, site.outputs.size()), out);
      a += site.outputs.size();
    }
    for (const auto& site : p.codewords) {
      aggregate_codewords(f, site, lanes, std::span(u).subspan(a, site.n), out);
      a += site.n;
    }
    add_reconciliation(f, p.bit_cells, r, counts, std::span(u).subspan(a), out);
    return out;
  };
  return recursive_switch_with(f, io, p.schedule, root, *claims, initial,
                               std::move(message), std::move(commitment), radius_queries);
}

inline bool run_quadratic_aggregate(const AggregationBlock& block, const AggregateProgram& p,
                                    AggregateIO& io, AggregateAssignment* witness,
                                    const std::array<AggregateDigest, 2>* expected = nullptr) {
  Fp64G4 a;
  GF2_256<> h;
  std::unique_ptr<SwitchCommitment<Fp64G4>> ca;
  std::unique_ptr<SwitchCommitment<GF2_256<>>> ch;
  AggregateDigest ar{}, hr{};
  if (witness) {
    if (p.compact_switch() && p.projected_prover_bytes() > kAggregateMemoryLimit) return false;
    if (witness->odd.size() != p.odd.cells() || witness->binary.size() != p.binary.cells())
      return false;
    SwitchDomain<Fp64G4> ad(a, p.odd.schedule.front());
    SwitchDomain<GF2_256<>> hd(h, p.binary.schedule.front());
    ca = std::make_unique<SwitchCommitment<Fp64G4>>(a,p.odd.schedule.front(),witness->odd,ad);
    ch = std::make_unique<SwitchCommitment<GF2_256<>>>(h,p.binary.schedule.front(),witness->binary,hd);
    ar = ca->root();
    hr = ch->root();
  }
  if (!io.root(ar) || !io.root(hr)) return false;
  if (expected && (ar != (*expected)[0] || hr != (*expected)[1])) return false;
  const size_t b = std::bit_width(block.statements.size()-1);
  auto [r, ac, hc] = io.transcript.draw([&](AggregatePoint& point) {
    auto fingerprint = point.elt(h);
    auto odd = aggregate_vector(a, point, b);
    auto binary = aggregate_vector(h, point, b);
    return std::make_tuple(fingerprint, std::move(odd), std::move(binary));
  });
  AggregateCounts counts{};
  if (!io.valid() || !aggregate_counts(io, p, witness, r, counts)) return false;
  AggregateAssignment empty;
  auto& v = witness ? *witness : empty;
  return aggregate_field(a, io, p.odd, ar, r, counts, ac, std::move(v.odd), std::move(ca), p.radius_queries) &&
         aggregate_field(h, io, p.binary, hr, r, counts, hc, std::move(v.binary), std::move(ch), p.radius_queries) &&
         io.finished();
}

inline std::optional<ByteVector> prove_quadratic_aggregate(const AggregationBlock& block,
    const AggregateProgram& program, AggregateAssignment witness,
    TerminalEncoding terminal = TerminalEncoding::kFull) {
  auto label = block.label();
  if (!label || !program.valid(block)) return std::nullopt;
  ByteVector wire;
  AggregateTranscript transcript(*label, program.stream_budget);
  AggregateIO io(wire, transcript, terminal);
  if (!run_quadratic_aggregate(block, program, io, &witness)) return std::nullopt;
  return wire;
}

inline bool verify_quadratic_aggregate(const AggregationBlock& block, const AggregateProgram& program,
                                       std::span<const uint8_t> wire,
                                       const std::array<AggregateDigest, 2>* expected = nullptr,
                                       TerminalEncoding terminal = TerminalEncoding::kFull) {
  auto label = block.label();
  if (!label || !program.valid(block)) return false;
  AggregateTranscript transcript(*label, program.stream_budget);
  AggregateIO io(wire, transcript, terminal);
  return run_quadratic_aggregate(block, program, io, nullptr, expected);
}

}  // namespace proofs::gordiehowe::folding
#endif
