// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_CONTROLS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_CONTROLS_H_

#include <numeric>

#include "gordiehowe/folding/aggregate_merkle_path.h"
#include "gordiehowe/folding/signed_wallet_batch_prefix.h"
#include "gordiehowe/folding/signed_wallet_columns.h"
#include "gordiehowe/folding/signed_wallet_fixed_fields.h"
#include "gordiehowe/folding/signed_wallet_h_leaf.h"
#include "gordiehowe/folding/signed_wallet_layout.h"
#include "gordiehowe/folding/signed_wallet_opened_columns.h"
#include "gordiehowe/folding/signed_wallet_public_openings.h"
#include "gordiehowe/folding/signed_wallet_responses.h"
#include "gordiehowe/folding/signed_wallet_sumcheck.h"

namespace proofs::gordiehowe::folding {

// The endpoints, directions, and canonical sibling-list slots of a path.
// A wallet verifier can derive this public claim with plan_merkle_cut and
// check_merkle_remainder. Its sibling values come exclusively from the packet.
struct SignedWalletPath {
  size_t lane, domain, start;
  AggregateDigest leaf, top;
  std::vector<size_t> slots;
};

struct SignedWalletFieldChecks {
  bool responses = false;
  bool columns = false;
  bool fixed_fields = false;
};

struct SignedWalletSlice {
  size_t lane, offset;
  std::span<const uint8_t> bytes;
};

// The issued V2 wallet's complete byte tape, framing and length controls.
// Optional SHA paths read their sibling bits directly from this same tape.
class SignedWalletControlBlock {
 public:
  // WALLET is the wallet system's proof layout (SignedWalletLayout).
  static std::optional<SignedWalletControlBlock> make(
      const ProofLayout& wallet, const AggregateDigest& wallet_pin,
      std::span<const ByteVector> statements,
      std::span<const ByteVector> headers, const std::vector<uint64_t>& lengths,
      size_t terminal_cells, std::span<const SignedWalletPath> paths = {},
      SignedWalletFieldChecks fields = {}, std::span<const SignedWalletEvaluationInputs> opening = {},
      const SignedWalletBatchDisclosure* batch_prefix = nullptr,
      std::span<const SignedWalletHLeafClaims> leaves = {},
      const SignedWalletPublicOpenings* public_trees = nullptr,
      std::span<const SignedWalletSlice> disclosed = {}, size_t inverse_rate = 0,
      bool compact_switch = false) {
    if (statements.empty() || statements.size() != headers.size() ||
        statements.size() != lengths.size() || terminal_cells < 16) return std::nullopt;
    if (!opening.empty()) {
      if (opening.size() != lengths.size()) return std::nullopt;
      fields = {.responses=true, .columns=true, .fixed_fields=true};
    }
    SignedWalletControlBlock out;
    out.block = {2, wallet_pin, {}, 0, {}, {}, lengths};
    // One u32 population count per binary fingerprint coordinate.
    constexpr size_t limit = (UINT32_MAX / 8) & ~size_t{31};
    size_t bytes = 0;
    for (size_t l = 0; l < lengths.size(); ++l) {
      if (statements[l].size() != 1344 || bytes > limit - 8 || lengths[l] > limit - bytes - 8)
        return std::nullopt;
      auto layout = SignedWalletLayout::from_header(wallet, headers[l], lengths[l]);
      if (!layout) return std::nullopt;
      auto& st = out.block.statements.emplace_back(statements[l]);
      st.insert(st.end(), headers[l].begin(), headers[l].end());
      out.layouts_.push_back(std::move(*layout));
      bytes += 8 + lengths[l];
    }
    out.block.capacity = (bytes + 31) & ~size_t{31};
    const size_t bits = 8 * out.block.capacity;
    AggregateProgram program{};
    program.stream_budget = 65536;
    auto set_field = [&](auto& p) {
      p.schedule = merkle_switch_schedule(bits + 1, terminal_cells);
      p.zero_pad = bits;
      p.bit_cells.resize(bits);
      std::iota(p.bit_cells.begin(), p.bit_cells.end(), 0);
    };
    set_field(program.odd);
    set_field(program.binary);
    const GF2_256<> h;
    size_t first = 0;
    std::vector<size_t> packet_starts;
    for (size_t l = 0; l < lengths.size(); ++l) {
      for (size_t b = 0; b < 64; ++b)
        SignedWalletLayout::constrain_bit(program.binary, h, first+b, (lengths[l] >> b) & 1);
      first += 64;
      packet_starts.push_back(first);
      if (!out.layouts_[l].constrain_controls(program.binary, first)) return std::nullopt;
      if (!opening.empty()) {
        const auto& a = opening[l][0].columns;
        const auto& hcols = opening[l][1].columns;
        if ((a && a->sampler) || (hcols && hcols->sampler)) {
          if (!a || !hcols || !a->sampler || !hcols->sampler ||
              a->sampler->seed.size() != out.layouts_[l].seed_bytes() ||
              a->sampler->seed != hcols->sampler->seed) return std::nullopt;
          for (size_t j = 0; j < out.layouts_[l].seed_bytes()*8; ++j)
            SignedWalletLayout::constrain_bit(program.binary, h, first+j,
                                              (a->sampler->seed[j/8] >> (j%8)) & 1);
        }
      }
      first += 8 * lengths[l];
    }
    for (size_t b = first; b < bits; ++b)
      SignedWalletLayout::constrain_bit(program.binary, h, b, false);
    for (const auto& s : disclosed) {
      if (s.lane >= lengths.size() || s.offset > lengths[s.lane] ||
          s.bytes.size() > lengths[s.lane]-s.offset ||
          !SignedWalletBatchDisclosure::pin_bytes(program.binary,
              packet_starts[s.lane]+8*s.offset, s.bytes)) return std::nullopt;
    }
    std::vector<SignedWalletEvaluationInputs> derived;
    if (batch_prefix) {
      derived.assign(opening.begin(), opening.end());
      if (!batch_prefix->bind(program.binary, statements, out.layouts_, packet_starts, derived))
        return std::nullopt;
      opening = derived;
    }
    size_t next_cell = bits + 1;
    for (const auto& path : paths) {
      if (path.lane >= lengths.size() ||
          !out.bind_path(program.binary, path, packet_starts[path.lane], next_cell, terminal_cells))
        return std::nullopt;
    }
    size_t next_odd = bits + 1;
    if (fields.responses) {
      if (!out.responses_.bind(program, out.layouts_, packet_starts, next_odd, next_cell))
        return std::nullopt;
      const auto ac = program.odd.initial_claim_count(), hc = program.binary.initial_claim_count();
      if (!ac || !hc || std::max(*ac, *hc) > SIZE_MAX / 64) return std::nullopt;
      program.stream_budget = std::max(program.stream_budget, 64 * std::max(*ac, *hc));
    }
    if (fields.columns && !out.columns_.bind(program, out.layouts_, packet_starts, next_odd, next_cell))
      return std::nullopt;
    if (fields.fixed_fields &&
        !out.fixed_.bind(program.odd, out.layouts_, packet_starts, fields.responses, next_odd))
      return std::nullopt;
    if (!opening.empty() &&
        (!out.odd_sumcheck_.bind(program.odd, out.layouts_, packet_starts, opening, next_odd) ||
         !out.binary_sumcheck_.bind(program.binary, out.layouts_, packet_starts, opening, next_cell)))
      return std::nullopt;
    const bool solve = std::any_of(opening.begin(), opening.end(), [](const auto& lane) {
      return lane[0].columns.has_value() || lane[1].columns.has_value();
    });
    if (solve &&
        (!out.odd_solve_.bind(program.odd, out.layouts_, packet_starts, out.columns_, opening, next_odd) ||
         !out.binary_solve_.bind(program.binary, out.layouts_, packet_starts, out.columns_, opening, next_cell, leaves)))
      return std::nullopt;
    if (!leaves.empty() &&
        (!solve || !out.leaves_.bind(program.binary, out.layouts_, packet_starts,
                                     out.columns_, out.binary_solve_, leaves, next_cell)))
      return std::nullopt;
    if (public_trees && (!solve || !public_trees->bind(program.binary, out.layouts_,
                                                      packet_starts, opening, leaves))) return std::nullopt;
    if (fields.responses || fields.columns || fields.fixed_fields)
      program.odd.schedule = merkle_switch_schedule(next_odd, terminal_cells);
    if (!paths.empty() || fields.responses || fields.columns)
      program.binary.schedule = merkle_switch_schedule(next_cell, terminal_cells);
    if (compact_switch) {
      if (inverse_rate || !program.set_compact_switch(terminal_cells)) return std::nullopt;
    } else if (!program.set_query_rate(inverse_rate)) return std::nullopt;
    out.program = PinnedAggregateProgram(std::move(program));
    out.block.outer_pin = out.program.pin();
    return out;
  }

  std::optional<AggregateAssignment> assignment(std::span<const ByteVector> packets) const {
    if (packets.size() != layouts_.size()) return std::nullopt;
    ByteVector tape;
    tape.reserve(block.capacity);
    for (size_t i = 0; i < packets.size(); ++i) {
      if (!layouts_[i].matches_controls(packets[i])) return std::nullopt;
      append_length(tape, packets[i].size());
      tape.insert(tape.end(), packets[i].begin(), packets[i].end());
    }
    const Fp64G4 a;
    const GF2_256<> h;
    AggregateAssignment w;
    w.odd.assign(program->odd.cells(), a.zero());
    w.binary.assign(program->binary.cells(), h.zero());
    // Every tape bit is written, a 0/1 element chosen without a branch.
    for (size_t i = 0; i < tape.size(); ++i)
      for (size_t b = 0; b < 8; ++b) {
        w.odd[8*i+b] = ct::bit_elt(a, uint64_t(tape[i] >> b));
        w.binary[8*i+b] = ct::bit_elt(h, uint64_t(tape[i] >> b));
      }
    for (const auto& path : paths_) {
      auto input = path.input;
      for (const auto off : path.offsets) {
        auto& sibling = input.siblings.emplace_back();
        std::copy_n(packets[path.lane].data() + off, AggregateDigest::kLength, sibling.data);
      }
      const AggregateMerklePath sha({}, std::span(&input, 1), path.offsets.size(), true);
      size_t next = path.advice_start;
      for (const auto& [first, count] : path.advice_ranges) {
        std::copy_n(sha.assignment.binary.begin() + first, count, w.binary.begin() + next);
        next += count;
      }
    }
    if (!responses_.fill(packets, w) || !columns_.fill(packets, w) || !fixed_.fill(packets, w.odd))
      return std::nullopt;
    if (!odd_sumcheck_.fill(program->odd, w.odd) || !binary_sumcheck_.fill(program->binary, w.binary))
      return std::nullopt;
    if (!odd_solve_.fill(program->odd, w.odd) || !binary_solve_.fill(program->binary, w.binary))
      return std::nullopt;
    if (!leaves_.fill(packets, w.binary)) return std::nullopt;
    return w;
  }

  AggregationBlock block{};
  PinnedAggregateProgram program;

  const SignedWalletColumns& columns() const { return columns_; }

 private:
  struct BoundPath {
    size_t lane, advice_start;
    MerkleSubpath<SHA256> input;
    std::vector<size_t> offsets;
    std::vector<std::pair<size_t, size_t>> advice_ranges;
  };

  // Replace each source GKR slot by the public one, the shared zero slot,
  // the appropriate packet bit, or a fresh SHA intermediate. Renaming the
  // slots preserves each quadratic equation. Only intermediates need advice.
  bool bind_path(AggregateFieldProgram<GF2_256<>>& dst, const SignedWalletPath& path, size_t packet_start, size_t& next_cell,
                 size_t terminal_cells) {
    if (path.slots.empty() || path.slots.size() >= std::numeric_limits<size_t>::digits ||
        (path.start >> path.slots.size()) == 0) return false;
    BoundPath binding{path.lane, next_cell, {path.leaf, path.top, path.start, {}, {}}, {}, {}};
    for (const auto slot : path.slots) {
      const auto off = layouts_[path.lane].sibling_offset(path.domain, slot);
      if (!off) return false;
      binding.offsets.push_back(*off);
    }
    const AggregateMerklePath sha({}, std::span(&binding.input, 1), path.slots.size(), false, terminal_cells);
    const auto& src = sha.program->binary;
    const size_t used = sha.used_binary_cells();
    if (used > SIZE_MAX - next_cell || src.equations > SIZE_MAX - dst.equations) return false;
    std::vector<size_t> slots(1 + used);
    slots[0] = 0;
    slots[1] = 1 + dst.zero_pad;
    size_t bit = 0;
    for (size_t cell = 1; cell < used; ++cell) {
      if (bit < src.bit_cells.size() && src.bit_cells[bit] == cell) {
        const size_t index = packet_start + 8*binding.offsets[bit / 256] + bit % 256;
        slots[1 + cell] = 1 + dst.bit_cells[index];
        ++bit;
      } else {
        slots[1 + cell] = 1 + next_cell++;
        if (!binding.advice_ranges.empty() &&
            binding.advice_ranges.back().first + binding.advice_ranges.back().second == cell)
          ++binding.advice_ranges.back().second;
        else
          binding.advice_ranges.emplace_back(cell, 1);
      }
    }
    for (const auto& c : src.corners)
      dst.corner(dst.equations + c.equation, slots[c.left], slots[c.right], src.coefficient(c));
    dst.equations += src.equations;
    auto& statement = block.statements[path.lane];
    append_length(statement, path.domain);
    append_length(statement, path.start);
    append_length(statement, path.slots.size());
    for (const auto slot : path.slots) append_length(statement, slot);
    statement.insert(statement.end(), std::begin(path.leaf.data), std::end(path.leaf.data));
    statement.insert(statement.end(), std::begin(path.top.data), std::end(path.top.data));
    paths_.push_back(std::move(binding));
    return true;
  }

  SignedWalletControlBlock() = default;
  SignedWalletResponses responses_;
  SignedWalletColumns columns_;
  SignedWalletFixedFields fixed_;
  SignedWalletSumcheck<Fp64G4> odd_sumcheck_;
  SignedWalletSumcheck<GF2_256<>> binary_sumcheck_;
  SignedWalletOpenedColumns<Fp64G4> odd_solve_;
  SignedWalletOpenedColumns<GF2_256<>> binary_solve_;
  SignedWalletHLeaves leaves_;
  std::vector<SignedWalletLayout> layouts_;
  std::vector<BoundPath> paths_;
};

}  // namespace proofs::gordiehowe::folding
#endif
