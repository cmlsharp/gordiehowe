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
#include <string_view>
#include <utility>
#include <vector>

#include <openssl/bn.h>

#include "gordiehowe/folding/aggregate_parallel.h"
#include "gordiehowe/folding/aggregation_transcript.h"
#include "gordiehowe/folding/switch_domain.h"
#include "gpu/field_encoding.h"
#include "util/prover_profile.h"

namespace proofs::gordiehowe::folding {

// A branch starts from an authenticated 16-row table. Each stage produces
// one child claim for the sumcheck and one for every queried parent column.
inline constexpr size_t kSwitchRows = 16;
inline constexpr size_t kSwitchQueries = 178;

// Sample the fewest distinct columns giving the fixed profile's per-stage
// query charge (3/5)^178. The decoder radius leaves 2(e+1)+k <= n.
inline std::optional<size_t> switch_radius_queries(size_t k, size_t n) {
  if (!k || k > n/2 || n-k < 2 || n > std::numeric_limits<BN_ULONG>::max())
    return std::nullopt;
  const size_t good = n - (n-k)/2;  // n-e-1
  using Integer = std::unique_ptr<BIGNUM, decltype(&BN_free)>;
  Integer miss(BN_new(), BN_free), total(BN_new(), BN_free);
  if (!miss || !total || !BN_one(miss.get()) || !BN_one(total.get())) return std::nullopt;
  for (size_t i = 0; i < kSwitchQueries; ++i)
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
    if (!schedule[j].template valid<F>()) return false;
    if (j && schedule[j].k != (schedule[j-1].k + 15) / 16) return false;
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
      : columns_(profiling::measure(key("encode"), [&] { return domain.encode(message); })),
        tree_(size.n) {
    // On the device backend past the crossover (gpu/gpu_backend.h): every
    // leaf and the tree in one pass over the column-major table. The leaf
    // has no salt, so every column shares the one-byte prefix. A device
    // failure throws gpu::DeviceError; the caller proves again on the CPU.
    if (gpu::use_for_commit(columns_.size() * F::kBytes, parallel::current != nullptr) &&
        gpu::memory_is_encoding(f)) {
      profiling::Scope scope(key("device"));
      static_assert(sizeof(AggregateDigest) == 32);
      gpu::commit_columns(
          gpu::HashAlg::kSha256,
          gpu::column_major_view<F>(columns_.data(), kSwitchRows, size.n),
          &kMerkleLeafTag, 1, 0, tree_.layers_[0].data);
      root_ = tree_.layers_[1];
      return;
    }
    {
      profiling::Scope scope(key("leaves"));
      parallel::for_each(size.n, aggregate_grain(size.n, 256),
                         [&](size_t i) { tree_.set_leaf(i, leaf(f, column(i))); });
    }
    profiling::Scope scope(key("tree"));
    root_ = tree_.build_tree();
  }

  // Profiler keys (util/prover_profile.h) of this field's commitments.
  static const char* key(std::string_view part) {
    if (part == "encode") return F::kCharacteristicTwo ? "outer.bin.encode" : "outer.odd.encode";
    if (part == "leaves") return F::kCharacteristicTwo ? "outer.bin.leaves" : "outer.odd.leaves";
    if (part == "device") return F::kCharacteristicTwo ? "outer.bin.device" : "outer.odd.device";
    return F::kCharacteristicTwo ? "outer.bin.tree" : "outer.odd.tree";
  }

  static AggregateDigest leaf(const F& f, std::span<const E> col) {
    std::array<uint8_t, 1 + kSwitchRows * F::kBytes> payload;
    payload[0] = kMerkleLeafTag;
    for (size_t i = 0; i < kSwitchRows; ++i)
      f.to_bytes_field(payload.data() + 1 + i * F::kBytes, col[i]);
    SHA256 hash;
    hash.Update(payload.data(), payload.size());
    AggregateDigest out;
    hash.DigestData(out.data);
    return out;
  }

  std::span<const E> column(size_t pos) const {
    return std::span<const E>(columns_).subspan(kSwitchRows * pos, kSwitchRows);
  }
  const AggregateDigest& root() const { return root_; }
  const AggregateDigest& node(size_t i) const { return tree_.layers_[i]; }

 private:
  parallel::Buffer<E> columns_;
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
                           const std::array<typename F::Elt, 4>& point) {
  std::array<typename F::Elt, kSwitchRows> work;
  std::copy_n(col.begin(), kSwitchRows, work.begin());
  size_t width = kSwitchRows;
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
    const F& f, const std::array<typename F::Elt, 4>& point) {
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
template <class F>
bool switch_open(const F& f, AggregateIO& io, size_t n,
                 const AggregateDigest& root, const SwitchCommitment<F>* commitment,
                 const std::vector<size_t>& positions,
                 const std::array<typename F::Elt, 4>& point,
                 std::vector<typename F::Elt>& targets,
                 std::span<const typename F::Elt> terminal_values = {}) {
  using E = F::Elt;
  using Node = std::pair<size_t, AggregateDigest>;
  if (!std::has_single_bit(n) || positions.empty() || positions.back() >= n ||
      (!terminal_values.empty() && terminal_values.size() != positions.size()) ||
      std::adjacent_find(positions.begin(), positions.end(),
                         [](size_t x, size_t y) { return x >= y; }) != positions.end())
    return false;
  std::vector<Node> layer;
  const bool omit = !terminal_values.empty();
  const auto pivot = omit ? switch_terminal_pivot(f, point)
                          : std::pair<size_t, E>{kSwitchRows, f.zero()};
  for (size_t pos : positions) {
    std::array<E, kSwitchRows> column{};
    if (commitment) std::copy_n(commitment->column(pos).begin(), kSwitchRows, column.begin());
    for (size_t j = 0; j < column.size(); ++j)
      if (j != pivot.first && !io.scalar_bytes(f, column[j], false)) return false;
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
        if (commitment) missing = commitment->node(node ^ 1);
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
// of parent columns. The child places cell i at (i / 16, i % 16).
template <class F, class InitialBatch>
bool recursive_switch_with(const F& f, AggregateIO& io, const SwitchSchedule& schedule,
                           AggregateDigest root, size_t initial_count, InitialBatch initial,
                           std::vector<typename F::Elt> message,
                           std::unique_ptr<SwitchCommitment<F>> commitment,
                           bool radius_queries = false) {
  using E = typename F::Elt;
  if (!valid_schedule<F>(schedule) || io.proving() != bool(commitment)) return false;
  if (io.proving() && (message.size() != 16 * schedule[0].k ||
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
  constexpr bool bin = F::kCharacteristicTwo;
  auto combined = profiling::measure(bin ? "outer.bin.batch" : "outer.odd.batch",
                                     [&] { return initial(u); });
  if (combined.weights.size() != 16 * schedule.front().k) return false;
  for (size_t stage = 0; stage + 1 < schedule.size(); ++stage) {
    const auto [k, n] = schedule[stage];
    const size_t child_k = schedule[stage + 1].k;
    const bool last = stage + 2 == schedule.size();
    std::array<E, 4> point;
    size_t width = 16;
    for (size_t round = 0; round < 4; ++round) {
      profiling::Scope scope(bin ? "outer.bin.rounds" : "outer.odd.rounds");
      const size_t half = width / 2;
      std::array<E, 2> pair{f.zero(), f.zero()};
      if (io.proving()) {
        pair = chunked_sum<F, 2>(f, k, [&](size_t b, size_t e, std::array<E, 2>& sums) {
          for (size_t q = b; q < e; ++q) {
            for (size_t j = 0; j < half; ++j) {
              size_t lo = 16*q+j, hi = lo+half;
              f.add(sums[0], f.mulf(combined.weights[lo], message[lo]));
              f.add(sums[1], f.mulf(f.subf(combined.weights[hi], combined.weights[lo]),
                                    f.subf(message[hi], message[lo])));
            }
          }
        }, 256);
      }
      if (!io.array(f, pair)) return false;
      const E r = io.transcript.draw([&](AggregatePoint& stream) { return stream.elt(f); });
      if (!io.valid()) return false;
      point[round] = r;
      E linear = f.subf(f.subf(combined.target, f.addf(pair[0], pair[0])), pair[1]);
      combined.target = f.addf(pair[0], f.mulf(r, f.addf(linear, f.mulf(r, pair[1]))));
      // A column's fold reads and writes that column alone.
      parallel::for_chunks(k, aggregate_grain(k, 256), [&](size_t b, size_t e) {
        for (size_t q = b; q < e; ++q) {
          for (size_t j = 0; j < half; ++j) {
            const size_t lo = 16*q+j, hi = lo+half;
            combined.weights[lo] = switch_line(f, combined.weights[lo], combined.weights[hi], r);
            if (io.proving()) message[lo] = switch_line(f, message[lo], message[hi], r);
          }
        }
      });
      width = half;
    }
    std::vector<E> child(16 * child_k, f.zero());
    SwitchClaim<F> endpoint{std::vector<E>(child.size(), f.zero()), combined.target};
    for (size_t q = 0; q < k; ++q) {
      endpoint.weights[q] = combined.weights[16*q];
      if (io.proving()) child[q] = message[16*q];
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
    const auto queries = radius_queries ? switch_radius_queries(k, n) :
                                          std::optional{std::min(kSwitchQueries, n)};
    if (!queries) return false;
    auto positions = io.transcript.draw([&](AggregatePoint& stream) {
      return stream.subset(n, *queries);
    });
    if (!io.valid()) return false;
    const bool omit = last && io.terminal == TerminalEncoding::kOmitCoordinate;
    std::vector<E> targets;
    if (!omit && !profiling::measure(bin ? "outer.bin.open" : "outer.odd.open", [&] {
          return switch_open(f, io, n, root, commitment.get(), positions, point, targets);
        }))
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
                               targets, std::span<const E>(expected))) return false;
      return targets == expected;
    }
    // The next batch follows the query draw. Accumulate each interpolation
    // row immediately so 178 simultaneous copies of the weights are avoided.
    u = coefficients(1 + positions.size());
    if (!io.valid()) return false;
    profiling::Scope scope(bin ? "outer.bin.weights" : "outer.odd.weights");
    combined = std::move(endpoint);
    f.mul(combined.target, u.front());
    parallel::for_chunks(combined.weights.size(), aggregate_grain(combined.weights.size()),
                         [&](size_t b, size_t e) {
      for (size_t j = b; j < e; ++j) f.mul(combined.weights[j], u.front());
    });
    for (size_t i = 0; i < positions.size(); ++i)
      f.add(combined.target, f.mulf(u[i+1], targets[i]));
    // Each query's interpolation row is independent of the others. A chunk
    // of queries accumulates its rows into its own k coefficients, and the
    // chunks' coefficients are then added to the batch: field sums, so the
    // same coefficients as the queries taken one at a time.
    const size_t opened = positions.size();
    // Thirty-two chunks: each holds k coefficients of its own, so more
    // chunks would cost memory, and fewer would wait on the slowest core.
    const size_t grain = parallel::grain_for(opened, 2 * parallel::kChunks);
    const size_t chunks = parallel::chunks(opened, grain);
    if (chunks < 2) {
      for (size_t i = 0; i < opened; ++i)
        parent_domain.visit_weights(positions[i], [&](size_t j, auto weight) {
          f.add(combined.weights[j], f.mulf(u[i+1], weight));
        });
    } else {
      std::vector<std::vector<E>> part(chunks);
      parallel::for_chunks(opened, grain, [&](size_t b, size_t e) {
        auto& acc = part[b / grain];
        acc.assign(k, f.zero());
        for (size_t i = b; i < e; ++i)
          parent_domain.visit_weights(positions[i], [&](size_t j, auto weight) {
            f.add(acc[j], f.mulf(u[i+1], weight));
          });
      });
      parallel::for_chunks(k, aggregate_grain(k), [&](size_t b, size_t e) {
        for (const auto& acc : part)
          for (size_t j = b; j < e; ++j) f.add(combined.weights[j], acc[j]);
      });
    }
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
  const size_t cells = 16 * schedule.front().k;
  for (const auto& c : claims)
    if (c.weights.size() != cells) return false;
  return recursive_switch_with(f, io, schedule, root, claims.size(),
      [&](const auto& u) { return switch_batch(f, claims, u, cells); },
      std::move(message), std::move(commitment));
}

}  // namespace proofs::gordiehowe::folding
#endif
