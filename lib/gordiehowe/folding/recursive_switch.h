// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_RECURSIVE_SWITCH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_RECURSIVE_SWITCH_H_

#include <algorithm>
#include <array>
#include <bit>
#include <limits>
#include <memory>
#include <optional>
#include <span>
#include <utility>
#include <vector>

#include <openssl/bn.h>

#include "gordiehowe/folding/aggregate_threads.h"
#include "gordiehowe/folding/aggregation_transcript.h"
#include "gordiehowe/folding/switch_packing.h"

namespace proofs::gordiehowe::folding {

// A branch starts from an authenticated table. Each stage produces one
// child claim for the sumcheck and one for every queried parent column.
inline constexpr size_t kSwitchQueries = 178;
// The packed profile's shorter rows can add stages: even 32 stages in the
// two branches together cost less than one (3/5)^178 missed-column term
// at this target.
inline constexpr size_t kPackedSwitchQueries = kSwitchQueries + 8;

// Sample the fewest distinct columns giving the per-stage query charge
// (3/5)^REFERENCE. The decoder radius leaves 2(e+1)+k <= n.
inline std::optional<size_t> switch_radius_queries(size_t k, size_t n,
                                                   size_t reference = kSwitchQueries) {
  if (!k || k > n/2 || n-k < 2 || n > std::numeric_limits<BN_ULONG>::max())
    return std::nullopt;
  const size_t good = n - (n-k)/2;  // n-e-1
  using Integer = std::unique_ptr<BIGNUM, decltype(&BN_free)>;
  Integer miss(BN_new(), BN_free), total(BN_new(), BN_free);
  if (!miss || !total || !BN_one(miss.get()) || !BN_one(total.get())) return std::nullopt;
  for (size_t i = 0; i < reference; ++i)
    if (!BN_mul_word(miss.get(), 5) || !BN_mul_word(total.get(), 3)) return std::nullopt;
  for (size_t q = 1; q <= good; ++q) {
    if (!BN_mul_word(miss.get(), good-q+1) || !BN_mul_word(total.get(), n-q+1))
      return std::nullopt;
    if (BN_cmp(miss.get(), total.get()) <= 0) return q;
  }
  return good+1;
}

using SwitchSchedule = std::vector<SwitchDomainSize>;

template <class F>
bool valid_schedule(const SwitchSchedule& schedule) {
  if (schedule.size() < 2) return false;
  for (size_t j = 0; j < schedule.size(); ++j) {
    const auto grid = schedule[j];
    if (!grid.template valid<F>()) return false;
    // Only the first grid may be packed; an unpacked schedule has 16 rows.
    if (j && grid.packed) return false;
    if (!schedule.front().packed && grid.rows != kSwitchRows) return false;
    if (j && grid.k != (schedule[j-1].k + grid.rows-1) / grid.rows) return false;
  }
  return true;
}

template <class F>
struct SwitchClaim {
  std::vector<typename F::Elt> weights;
  typename F::Elt target;
};

template <class F>
class SwitchCommitment {
 public:
  using E = F::Elt;
  SwitchCommitment(const F& f, SwitchDomainSize size, std::span<const E> message,
                   const SwitchDomain<F>& domain)
      : rows_(size.rows), columns_(domain.encode(message)), tree_(size.n) {
    parallel::for_chunks(size.n, aggregate_grain(size.n, 1024), [&](size_t begin, size_t end) {
      for (size_t i = begin; i < end; ++i) tree_.set_leaf(i, leaf(f, column(i)));
    });
    root_ = tree_.build_tree();
  }

  static AggregateDigest leaf(const F& f, std::span<const E> col) {
    check(!col.empty() && col.size() <= kMaxSwitchRows, "invalid switch column height");
    std::array<uint8_t, 1 + kMaxSwitchRows * F::kBytes> payload;
    payload[0] = kMerkleLeafTag;
    for (size_t i = 0; i < col.size(); ++i)
      f.to_bytes_field(payload.data() + 1 + i * F::kBytes, col[i]);
    SHA256 hash;
    hash.Update(payload.data(), 1 + col.size() * F::kBytes);
    AggregateDigest out;
    hash.DigestData(out.data);
    return out;
  }

  std::span<const E> column(size_t pos) const {
    return std::span<const E>(columns_).subspan(rows_ * pos, rows_);
  }
  const AggregateDigest& root() const { return root_; }
  const AggregateDigest& node(size_t i) const { return tree_.layers_[i]; }

 private:
  size_t rows_;
  std::vector<E> columns_;
  BasicMerkleTree<SHA256> tree_;
  AggregateDigest root_;
};

template <class F>
typename F::Elt switch_line(const F& f, typename F::Elt lo, typename F::Elt hi,
                            typename F::Elt r) {
  return f.addf(lo, f.mulf(r, f.subf(hi, lo)));
}

template <class F>
typename F::Elt switch_mle(const F& f, std::span<const typename F::Elt> col,
                           std::span<const typename F::Elt> point) {
  check(point.size() < std::bit_width(kMaxSwitchRows) &&
        col.size() == (size_t{1} << point.size()), "invalid switch dimensions");
  std::array<typename F::Elt, kMaxSwitchRows> work;
  std::copy(col.begin(), col.end(), work.begin());
  size_t width = col.size();
  for (const auto& r : point) {
    width /= 2;
    for (size_t j = 0; j < width; ++j)
      work[j] = switch_line(f, work[j], work[j + width], r);
  }
  return work[0];
}

// Row bits are consumed high to low. The low branch has coefficient
// 1-r and is nonzero unless r=1, when the high branch has coefficient one.
template <class F>
std::pair<size_t, typename F::Elt> switch_terminal_pivot(
    const F& f, std::span<const typename F::Elt> point) {
  size_t row = 0;
  auto weight = f.one();
  for (const auto& r : point) {
    const bool high = r == f.one();
    row = 2*row + size_t(high);
    if (!high) f.mul(weight, f.subf(f.one(), r));
  }
  return {row, f.invertf(weight)};
}

// Read each missing sibling once. Parents are visited in descending heap
// index, the same wire order as BasicMerkleTree::generate_compressed_proof.
// Verification holds at most two sparse layers regardless of domain size.
// The paths from the leaves LAYER (heap index, digest; ascending) to ROOT:
// each missing sibling read once, SIBLING(i) giving node i's digest to a
// prover. Parents are visited in descending heap index, the wire order of
// BasicMerkleTree::generate_compressed_proof; the verifier holds at most two
// sparse layers.
template <class Sibling>
bool switch_paths(AggregateIO& io, const AggregateDigest& root,
                  std::vector<std::pair<size_t, AggregateDigest>> layer, Sibling sibling) {
  using Node = std::pair<size_t, AggregateDigest>;
  if (layer.empty() || !layer.front().first) return false;
  while (layer.front().first != 1) {
    std::vector<Node> parents;
    for (size_t i = layer.size(); i > 0;) {
      const auto [node, digest] = layer[--i];
      AggregateDigest left{}, right{};
      if ((node & 1) && i && layer[i-1].first == node-1) {
        right = digest;
        left = layer[--i].second;
      } else {
        AggregateDigest missing{};
        if (io.proving()) missing = sibling(node ^ 1);
        if (!io.raw(missing.data)) return false;
        left = (node & 1) ? missing : digest;
        right = (node & 1) ? digest : missing;
      }
      parents.emplace_back(node / 2, AggregateDigest::hash2(left, right));
    }
    std::reverse(parents.begin(), parents.end());
    layer.swap(parents);
  }
  return layer.size() == 1 && layer.front().second == root;
}

template <class F>
bool switch_open(const F& f, AggregateIO& io, size_t n,
                 const AggregateDigest& root, const SwitchCommitment<F>* commitment,
                 const std::vector<size_t>& positions,
                 std::span<const typename F::Elt> point,
                 std::vector<typename F::Elt>& targets,
                 std::span<const typename F::Elt> terminal_values = {}, bool packed = false) {
  using E = F::Elt;
  using Node = std::pair<size_t, AggregateDigest>;
  if (!std::has_single_bit(n) || positions.empty() || positions.back() >= n ||
      (!terminal_values.empty() && terminal_values.size() != positions.size()) ||
      std::adjacent_find(positions.begin(), positions.end(),
                         [](size_t x, size_t y) { return x >= y; }) != positions.end())
    return false;
  if (point.size() >= std::bit_width(kMaxSwitchRows)) return false;
  const size_t rows = size_t{1} << point.size();
  std::vector<Node> layer;
  const bool omit = !terminal_values.empty();
  const auto pivot = omit ? switch_terminal_pivot(f, point)
                          : std::pair<size_t, E>{rows, f.zero()};
  for (size_t pos : positions) {
    std::array<E, kMaxSwitchRows> work{};
    auto column = std::span(work).first(rows);
    if (commitment) {
      const auto source = commitment->column(pos);
      if (source.size() != rows) return false;
      std::copy(source.begin(), source.end(), column.begin());
    }
    // The packed profile writes each entry in its shortest form
    // (switch_packed_column); the column hashes the expanded values.
    if (packed) {
      if (!switch_packed_column(f, io, n, column, pivot.first)) return false;
    } else {
      for (size_t j = 0; j < rows; ++j)
        if (j != pivot.first && !io.scalar_bytes(f, column[j], false)) return false;
    }
    if (omit) {
      const E actual = column[pivot.first];
      column[pivot.first] = f.zero();
      const E target = terminal_values[layer.size()];
      column[pivot.first] = f.mulf(f.subf(target, switch_mle(f, column, point)), pivot.second);
      if (commitment && column[pivot.first] != actual) return false;
      targets.push_back(target);
    } else {
      targets.push_back(switch_mle(f, column, point));
    }
    layer.emplace_back(n + pos, SwitchCommitment<F>::leaf(f, column));
  }
  return switch_paths(io, root, std::move(layer),
                      [&](size_t i) { return commitment->node(i); });
}

template <class F>
SwitchClaim<F> switch_batch(const F& f, const std::vector<SwitchClaim<F>>& claims,
                            const std::vector<typename F::Elt>& u, size_t cells) {
  SwitchClaim<F> out{std::vector<typename F::Elt>(cells, f.zero()), f.zero()};
  for (size_t a = 0; a < claims.size(); ++a) {
    f.add(out.target, f.mulf(u[a], claims[a].target));
    for (size_t j = 0; j < cells; ++j)
      f.add(out.weights[j], f.mulf(u[a], claims[a].weights[j]));
  }
  return out;
}

// The first root is already present in the joint commitment write. An
// intermediate child root or the complete final child precedes every draw
// of parent columns. A child places its cells by its own row count.
template <class F, class InitialBatch>
bool recursive_switch_with(const F& f, AggregateIO& io, const SwitchSchedule& schedule,
                           AggregateDigest root, size_t initial_count, InitialBatch initial,
                           std::vector<typename F::Elt> message,
                           std::unique_ptr<SwitchCommitment<F>> commitment,
                           bool radius_queries = false) {
  using E = typename F::Elt;
  if (!valid_schedule<F>(schedule) || io.proving() != bool(commitment)) return false;
  if (io.proving() && (message.size() != schedule.front().cells() ||
                      !(commitment->root() == root))) return false;
  auto coefficients = [&](size_t count) {
    return io.transcript.draw([&](AggregatePoint& stream) {
      std::vector<E> out(count);
      stream.elt(out.data(), out.size(), f);
      return out;
    });
  };
  auto u = coefficients(initial_count);
  if (!io.valid()) return false;
  auto combined = initial(u);
  if (combined.weights.size() != schedule.front().cells()) return false;
  // A packed first grid takes the tape along rows: the claim's weights and
  // the message move to the commitment's column-major order. The packed
  // profile always samples by radius, over at most 16 queried stages.
  const bool packed = schedule.front().packed;
  if (packed) {
    if (!radius_queries || schedule.size() > 17) return false;
    schedule.front().interleave(combined.weights);
    if (io.proving()) schedule.front().interleave(message);
  }
  for (size_t stage = 0; stage + 1 < schedule.size(); ++stage) {
    const auto [k, n, rows, source] = schedule[stage];
    const bool last = stage + 2 == schedule.size();
    std::vector<E> point(std::bit_width(rows)-1);
    size_t width = rows;
    // The rounds' sums and folds run in parallel chunks of the columns q.
    const size_t grain = aggregate_grain(k, 256);
    for (size_t round = 0; round < point.size(); ++round) {
      const size_t half = width / 2;
      std::array<E, 2> pair{f.zero(), f.zero()};
      if (io.proving()) {
        pair = aggregate_sums<2>(f, k, grain, [&](size_t begin, size_t end, std::array<E, 2>& out) {
          for (size_t q = begin; q < end; ++q) {
            for (size_t j = 0; j < half; ++j) {
              size_t lo = rows*q+j, hi = lo+half;
              f.add(out[0], f.mulf(combined.weights[lo], message[lo]));
              f.add(out[1], f.mulf(f.subf(combined.weights[hi], combined.weights[lo]),
                                   f.subf(message[hi], message[lo])));
            }
          }
        });
      }
      if (!io.array(f, pair)) return false;
      const E r = io.transcript.draw([&](AggregatePoint& stream) { return stream.elt(f); });
      if (!io.valid()) return false;
      point[round] = r;
      E linear = f.subf(f.subf(combined.target, f.addf(pair[0], pair[0])), pair[1]);
      combined.target = f.addf(pair[0], f.mulf(r, f.addf(linear, f.mulf(r, pair[1]))));
      parallel::for_chunks(k, grain, [&](size_t begin, size_t end) {
        for (size_t q = begin; q < end; ++q) {
          for (size_t j = 0; j < half; ++j) {
            const size_t lo = rows*q+j, hi = lo+half;
            combined.weights[lo] = switch_line(f, combined.weights[lo], combined.weights[hi], r);
            if (io.proving()) message[lo] = switch_line(f, message[lo], message[hi], r);
          }
        }
      });
      width = half;
    }
    std::vector<E> child(schedule[stage+1].cells(), f.zero());
    SwitchClaim<F> endpoint{std::vector<E>(child.size(), f.zero()), combined.target};
    for (size_t q = 0; q < k; ++q) {
      endpoint.weights[q] = combined.weights[rows*q];
      if (io.proving()) child[q] = message[rows*q];
    }
    std::unique_ptr<SwitchCommitment<F>> next;
    AggregateDigest next_root{};
    if (last) {
      if (!io.array(f, child)) return false;
    } else {
      if (io.proving()) {
        SwitchDomain<F> child_domain(f, schedule[stage + 1]);
        next = std::make_unique<SwitchCommitment<F>>(f, schedule[stage + 1], child, child_domain);
        next_root = next->root();
      }
      if (!io.root(next_root)) return false;
    }
    const auto queries = radius_queries
        ? switch_radius_queries(k, n, packed ? kPackedSwitchQueries : kSwitchQueries)
        : std::optional{std::min(kSwitchQueries, n)};
    if (!queries) return false;
    auto positions = io.transcript.draw([&](AggregatePoint& stream) {
      return stream.subset(n, *queries);
    });
    if (!io.valid()) return false;
    const bool omit = last && io.terminal == TerminalEncoding::kOmitCoordinate;
    std::vector<E> targets;
    if (!omit && !switch_open(f, io, n, root, commitment.get(), positions, point, targets, {},
                              source))
      return false;
    SwitchDomain<F> parent_domain(f, schedule[stage]);
    if (last) {
      E dot = f.zero();
      for (size_t j = 0; j < k; ++j) f.add(dot, f.mulf(endpoint.weights[j], child[j]));
      if (dot != endpoint.target) return false;
      std::vector<E> expected(positions.size(), f.zero());
      for (size_t i = 0; i < positions.size(); ++i)
        parent_domain.visit_weights(positions[i], [&](size_t j, auto weight) {
          f.add(expected[i], f.mulf(child[j], weight));
        });
      if (omit && !switch_open(f, io, n, root, commitment.get(), positions, point,
                               targets, std::span<const E>(expected), source)) return false;
      return targets == expected;
    }
    // The next batch follows the query draw. The query rows' weights are
    // accumulated in one pass (add_query_weights), never stored per query.
    u = coefficients(1 + positions.size());
    if (!io.valid()) return false;
    combined = std::move(endpoint);
    f.mul(combined.target, u.front());
    for (auto& w : combined.weights) f.mul(w, u.front());
    for (size_t i = 0; i < positions.size(); ++i)
      f.add(combined.target, f.mulf(u[i+1], targets[i]));
    parent_domain.add_query_weights(positions, std::span<const E>(u).subspan(1),
                                    combined.weights);
    commitment = std::move(next);
    message = std::move(child);
    root = next_root;
  }
  return false;
}

template <class F>
bool recursive_switch(const F& f, AggregateIO& io, const SwitchSchedule& schedule,
                      AggregateDigest root, const std::vector<SwitchClaim<F>>& claims,
                      std::vector<typename F::Elt> message = {},
                      std::unique_ptr<SwitchCommitment<F>> commitment = nullptr) {
  if (!valid_schedule<F>(schedule)) return false;
  const size_t cells = schedule.front().cells();
  for (const auto& c : claims)
    if (c.weights.size() != cells) return false;
  return recursive_switch_with(f, io, schedule, root, claims.size(),
      [&](const auto& u) { return switch_batch(f, claims, u, cells); },
      std::move(message), std::move(commitment), schedule.front().packed);
}

}  // namespace proofs::gordiehowe::folding
#endif
