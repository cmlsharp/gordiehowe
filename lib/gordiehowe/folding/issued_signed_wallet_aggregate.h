// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_SIGNED_WALLET_AGGREGATE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_SIGNED_WALLET_AGGREGATE_H_

#include "gordiehowe/folding/aggregate_parallel.h"
#include "gordiehowe/folding/issued_merkle_block.h"
#include "gordiehowe/folding/signed_wallet_controls.h"
#include "gordiehowe/folding/signed_wallet_private_leaf_block.h"

namespace proofs::gordiehowe::folding {

// The first q binary queries use the GH leaf circuit. All remaining leaves
// and both compressed paths are authenticated publicly. The verifier receives
// the ordered statements and this wire only. Native replay computes all
// transcript ports, evaluates the original GKR reductions and checks the seal.
template <class Circuit = SignedWalletControlBlock>
class BasicIssuedSignedWalletAggregate {
  static constexpr bool compact = std::is_same_v<Circuit,SignedWalletPrivateLeafBlock>;
  static constexpr std::array<size_t,2> kDomains{0,1};
  size_t hidden_, terminal_, inverse_rate_;
  TerminalEncoding encoding_;

  std::array<uint8_t,8> magic() const {
    uint8_t version = inverse_rate_ ? 16 + (compact ? 8 : 0) + std::countr_zero(inverse_rate_)
                                    : (compact ? 2 : 1);
    if (encoding_ == TerminalEncoding::kOmitCoordinate) version |= 0x40;
    return {'G','H','S','W','A','G','G', version};
  }

  struct Omission { size_t offset, bytes; bool full_word; };
  // Nonces and column values occur in query order inside each native row.
  // Control words, responses, path siblings and the final seal stay on wire.
  std::vector<Omission> omissions(const SignedWalletLayout& layout) const {
    std::vector<Omission> out{{SignedWalletResponses::nonce_offset(layout,true), 64*hidden_, false}};
    size_t index = 0;
    for (const auto& run : layout.column_runs()[1]) {
      for (size_t j = 0; j < run.count;) {
        const size_t ordinal = (index+j)%34;
        const size_t count = std::min(run.count-j, (ordinal < hidden_ ? hidden_ : 34)-ordinal);
        if (ordinal < hidden_) out.push_back({run.offset+j*run.width, count*run.width, !run.subfield});
        j += count;
      }
      index += run.count;
    }
    return out;
  }

  static bool dimensions(std::span<const ByteVector> statements, size_t hidden, size_t terminal) {
    return !statements.empty() && statements.size() <= UINT32_MAX && hidden && hidden <= 34 &&
           terminal >= 16 && terminal <= UINT32_MAX &&
           std::all_of(statements.begin(), statements.end(), [](const auto& s) { return s.size() == 1344; });
  }

  static AggregateDigest context(const AggregateDigest& pin, std::span<const uint8_t> prefix) {
    constexpr std::string_view label = "GH/issued-signed-wallet/private-leaves/v1";
    SHA256 sha;
    sha.Update(reinterpret_cast<const uint8_t*>(label.data()), label.size());
    sha.Update(pin.data, 32);
    // The verified header distinguishes the two wire encodings. Both decode
    // to the same committed columns and may transcode an already issued proof.
    const uint8_t logical_version = prefix[7] & ~uint8_t{0x40};
    sha.Update(prefix.data(), 7);
    sha.Update(&logical_version, 1);
    prefix = prefix.subspan(8);
    // The SHA wrapper accepts one update of at most INT_MAX-1 bytes.
    while (!prefix.empty()) {
      const size_t n = std::min<size_t>(prefix.size(), 1U << 24);
      sha.Update(prefix.data(), n);
      prefix = prefix.subspan(n);
    }
    AggregateDigest out;
    sha.DigestData(out.data);
    return out;
  }

  // The native omitted-path reader consumes the path count and skips its
  // digests. Everything through E, including all Fiat-Shamir inputs, is intact.
  static std::optional<ByteVector> residual(const SignedWalletLayout& layout,
                                            const ByteVector& packet) {
    ByteVector out;
    size_t first = 0;
    for (size_t d : kDomains) {
      const auto path = layout.sibling_offset(d, 0);
      if (!path || *path < first || *path > layout.sections()[d].end) return std::nullopt;
      out.insert(out.end(), packet.begin()+first, packet.begin()+*path);
      first = layout.sections()[d].end;
    }
    out.insert(out.end(), packet.begin()+first, packet.end());
    return out;
  }

  // Rebuild public inputs from the standalone wire on both sides. At a
  // private coordinate use a canonical placeholder (zero for short entries,
  // X for full GF(2^128) entries). Each other query's reconstruction depends
  // only on its own sent column and the shared, fully disclosed responses.
  template <class Prepare>
  std::optional<Circuit> read_part(
      const AggregateDigest& pin, std::span<const ByteVector> statements,
      const ByteVector& wire, ReadBuffer& in, Prepare& prepare,
      std::vector<ByteVector>* placeholders = nullptr,
      SignedWalletPrivateLeafBlock::RowEvidence* evidence = nullptr, size_t evidence_index = 0,
      bool defer_pin = false) const {
    if (!AggregateProgram::valid_query_rate(inverse_rate_) || !dimensions(statements, hidden_, terminal_) || !in.have(20) ||
        std::memcmp(in.next(8), magic().data(), 8) ||
        u32_of_le(in.next(4)) != statements.size() || u32_of_le(in.next(4)) != hidden_ ||
        u32_of_le(in.next(4)) != terminal_) return std::nullopt;
    std::vector<ByteVector> headers;
    std::vector<uint64_t> lengths;
    std::vector<SignedWalletEvaluationInputs> inputs;
    std::vector<SignedWalletHLeafClaims> leaves;
    std::vector<SignedWalletSlice> slices;
    std::vector<SignedWalletLayout> layouts;
    SignedWalletPrivateLeafBlock::Baselines baselines;
    for (size_t lane = 0; lane < statements.size(); ++lane) {
      if (!in.have(8)) return std::nullopt;
      const size_t length = u32_of_le(in.next(4));
      const size_t header_bytes = u32_of_le(in.next(4));
      // At most one nonempty run per sent value, two initial empty runs,
      // and one sibling count in each domain.
      if (header_bytes > 4*(1470+1836+4) || !in.have(header_bytes)) return std::nullopt;
      const uint8_t* h = in.next(header_bytes);
      ByteVector header(h,h+header_bytes);
      auto layout = SignedWalletLayout::from_header(header, length);
      if (!layout) return std::nullopt;
      ByteVector packet(length,0);
      size_t first = 0;
      auto receive = [&](size_t end) {
        if (end < first || end > length || !in.have(end-first)) return false;
        if (first < end) {
          const auto* src = in.next(end-first);
          std::copy_n(src, end-first, packet.begin()+first);
          if constexpr (!compact) slices.push_back({lane, first, std::span(src, end-first)});
        }
        return true;
      };
      for (const auto& gap : omissions(*layout)) {
        if (!receive(gap.offset) || gap.bytes > length-gap.offset) return std::nullopt;
        if (gap.full_word)
          for (size_t j = 0; j < gap.bytes; j += 16) packet[gap.offset+j] = 2;
        first = gap.offset+gap.bytes;
      }
      if (!receive(length) || !layout->matches_controls(packet) || !in.have(32*hidden_)) return std::nullopt;
      auto& private_leaves = leaves.emplace_back();
      for (size_t j = 0; j < hidden_; ++j) {
        auto& leaf = private_leaves.emplace_back();
        leaf.ordinal = j;
        std::copy_n(in.next(32), 32, leaf.digest.data);
      }
      const auto slim = residual(*layout, packet);
      if (!slim) return std::nullopt;
      auto claims = profiling::measure("agg.part.replay", [&] {
        return prepare(statements[lane]).replay_for_merkle_openings(
            *slim, kDomains, MerklePathEncoding::kOmitted, EvaluationCapture::kSeededColumns);
      });
      profiling::Scope openings_scope("agg.part.openings");
      auto trees = SignedWalletPublicOpenings::read(*layout, packet);
      if (!claims || claims->size() != 2 || !trees) return std::nullopt;
      auto& opening = inputs.emplace_back();
      for (size_t d : kDomains) {
        auto& claim = (*claims)[d];
        if (!claim.evaluation || !claim.evaluation->columns || claim.root != (*trees)[d].root ||
            claim.tree_size != (d ? 9142 : 3072)) return std::nullopt;
        opening[d] = std::move(*claim.evaluation);
        auto& c = *opening[d].columns;
        if (!c.sampler || c.positions != claim.positions) return std::nullopt;
        c.batch.clear();  // The public sampler reproduces the native batch.
        if (d) {
          if (c.r.size() != 34*16 || c.fstar.size() != 34*16) return std::nullopt;
          if constexpr (compact) {
            const GF2_128<> hfield;
            auto& base = baselines.emplace_back();
            for (size_t j = 0; j < hidden_; ++j)
              base.push_back({*hfield.of_bytes_field(c.fstar.data()+16*j),
                              *hfield.of_bytes_field(c.r.data()+16*j)});
          }
          c.r.erase(c.r.begin(), c.r.begin()+16*hidden_);
          c.fstar.erase(c.fstar.begin(), c.fstar.begin()+16*hidden_);
          if (!SignedWalletPublicOpenings::verify(GF2_128<>{}, *layout, (*trees)[d], c, private_leaves))
            return std::nullopt;
        } else if (!SignedWalletPublicOpenings::verify(Fp64G2{}, *layout, (*trees)[d], c, {}))
          return std::nullopt;
      }
      if constexpr (compact) {
        layouts.push_back(std::move(*layout));
        if (placeholders) placeholders->push_back(std::move(packet));
      }
      else {
        lengths.push_back(length);
        headers.push_back(std::move(header));
      }
    }
    const auto prefix = std::span(wire).first(wire.size()-in.remaining());
    profiling::Scope make_scope("agg.part.make");
    if constexpr (compact)
      return Circuit::make(context(pin,prefix),statements,layouts,inputs,leaves,baselines,
                           terminal_,inverse_rate_,evidence,evidence_index,!defer_pin);
    else
      return Circuit::make(context(pin,prefix),statements,headers,lengths,terminal_,
                           {},{},inputs,nullptr,leaves,nullptr,slices,inverse_rate_);
  }

 public:
  BasicIssuedSignedWalletAggregate(size_t hidden_per_wallet, size_t terminal_cells, size_t inverse_rate = 0,
                                   TerminalEncoding encoding = TerminalEncoding::kFull)
      : hidden_(hidden_per_wallet), terminal_(terminal_cells), inverse_rate_(inverse_rate), encoding_(encoding) {}

  struct Size { size_t hidden_bytes = 0, outer_bytes = 0; };

  // Exact prefix length under this policy, before the four-byte proof length
  // and the outer proof. The block header is 20 additional bytes for all lanes.
  std::optional<size_t> disclosed_lane_bytes(const SignedWalletLayout& layout) const {
    if (!hidden_ || hidden_ > 34) return std::nullopt;
    size_t size = layout.packet_bytes()+8+layout.header().size()+32*hidden_;
    for (const auto& gap : omissions(layout)) size -= gap.bytes;
    return size;
  }

  // A failure of the device backend (gpu/gpu_backend.h) abandons the
  // unfinished block: the backend turns itself off for the process, and the
  // block is proved again from the wallets on the CPU. The outer prover
  // draws no randomness, so both runs produce the same bytes.
  template <class Prepare>
  std::optional<ByteVector> prove(const AggregateDigest& pin, std::span<const ByteVector> statements,
                                 std::span<const ByteVector> wallets, Prepare prepare,
                                 Size* sizes = nullptr, bool check_completion = false,
                                 SignedWalletPrivateLeafBlock::RowEvidence* evidence = nullptr,
                                 size_t evidence_index = 0) const {
    try {
      return prove_once(pin, statements, wallets, prepare, sizes, check_completion,
                        evidence, evidence_index);
    } catch (const gpu::DeviceError&) {
      const gpu::ScopedCpuOnly cpu;
      return prove_once(pin, statements, wallets, prepare, sizes, check_completion,
                        evidence, evidence_index);
    }
  }

 private:
  template <class Prepare>
  std::optional<ByteVector> prove_once(const AggregateDigest& pin, std::span<const ByteVector> statements,
                                 std::span<const ByteVector> wallets, Prepare prepare,
                                 Size* sizes, bool check_completion,
                                 SignedWalletPrivateLeafBlock::RowEvidence* evidence,
                                 size_t evidence_index) const {
    if (!AggregateProgram::valid_query_rate(inverse_rate_) || wallets.size() != statements.size() ||
        !dimensions(statements,hidden_,terminal_))
      return std::nullopt;
    Size size;
    // One PQ_PHASE line per aggregate (util/prover_profile.h): wallet replay,
    // public reconstruction, assignment and the outer proof's parts.
    profiling::Session session("gh.agg.prove", "issued", wallets.size(), hidden_);
    const auto tag = magic();
    ByteVector wire(tag.begin(),tag.end());
    for (const auto value : {wallets.size(), hidden_, terminal_}) append_block_u32(wire, value);
    for (size_t i = 0; i < wallets.size(); ++i) {
      profiling::Scope scope("agg.replay");
      const auto& packet = wallets[i];
      const auto layout = SignedWalletLayout::from_packet(packet);
      if (!layout || packet.size() > UINT32_MAX) return std::nullopt;
      const auto claim = prepare(statements[i]).replay_for_merkle_aggregation(
          packet, 1, MerklePathEncoding::kComplete);
      if (!claim || claim->leaves.size() != 34) return std::nullopt;
      const auto header = layout->header();
      append_block_u32(wire, packet.size());
      append_block_u32(wire, header.size());
      wire.insert(wire.end(),header.begin(),header.end());
      size_t first = 0;
      for (const auto& gap : omissions(*layout)) {
        wire.insert(wire.end(),packet.begin()+first,packet.begin()+gap.offset);
        first = gap.offset+gap.bytes;
        size.hidden_bytes += gap.bytes;
      }
      wire.insert(wire.end(),packet.begin()+first,packet.end());
      for (size_t j = 0; j < hidden_; ++j)
        wire.insert(wire.end(),std::begin(claim->leaves[j].data),std::end(claim->leaves[j].data));
    }
    ReadBuffer in(wire);
    std::vector<ByteVector> placeholders;
    auto part = profiling::measure("agg.read_part", [&] {
      return read_part(pin, statements, wire, in, prepare,
                       check_completion ? &placeholders : nullptr, evidence, evidence_index,
                       /*defer_pin=*/compact);
    });
    if (!part || in.remaining()) return std::nullopt;
    // The block's pin is a hash of the whole public program, a serial
    // quarter of a second for two wallets. The witness's assignment and its
    // two initial commitments need the program but not the pin, so
    // multi-threaded (aggregate_parallel.h) a worker hashes the pin while
    // this thread and the others commit; single-threaded the two run in
    // turn. The compact circuit's make leaves the pin to this caller.
    const AggregateThreads threads;
    std::optional<AggregateAssignment> w;
    std::optional<AggregateInitial> initial;
    internal::run_tasks(threads.pool(), 2, [&](size_t task) {
      if (task == 0) {
        if constexpr (compact) part->block.outer_pin = part->program.pin();
        return;
      }
      w = profiling::measure("agg.assignment", [&] { return part->assignment(wallets); });
      if (w) initial = profiling::measure("agg.commit", [&] {
        return aggregate_commit_initial(part->program, *w);
      });
    }, 1);
    if (!w || !initial) return std::nullopt;
    if constexpr (compact) {
      if (check_completion) {
        const auto complete = part->complete(std::move(placeholders), *w);
        if (!complete) return std::nullopt;
        for (size_t i = 0; i < complete->size(); ++i)
          if ((*complete)[i] != wallets[i] || !prepare(statements[i]).verify((*complete)[i]))
            return std::nullopt;
      }
    }
    const auto proof = profiling::measure("agg.outer", [&] {
      return prove_quadratic_aggregate(part->block, part->program, std::move(*w), encoding_,
                                       /*pinned=*/true, &*initial);
    });
    if (!proof || proof->size() > UINT32_MAX) return std::nullopt;
    size.outer_bytes = proof->size();
    append_block_u32(wire, size.outer_bytes);
    wire.insert(wire.end(),proof->begin(),proof->end());
    if (sizes) *sizes = size;
    return wire;
  }

 public:

  template <class Prepare>
  std::optional<Circuit> verified_circuit(const AggregateDigest& pin,
      std::span<const ByteVector> statements, const ByteVector& wire, Prepare prepare,
      SignedWalletPrivateLeafBlock::RowEvidence* evidence = nullptr, size_t evidence_index = 0) const {
    if (evidence && !compact) return std::nullopt;
    std::optional<SignedWalletPrivateLeafBlock::RowEvidence> rows;
    if (evidence) rows.emplace();
    ReadBuffer in(wire);
    auto part = read_part(pin, statements, wire, in, prepare, nullptr, rows ? &*rows : nullptr, evidence_index);
    if (!part || !in.have(4)) return std::nullopt;
    const size_t n = u32_of_le(in.next(4));
    // make set the block's pin from the program it rebuilt.
    if (n != in.remaining() || !verify_quadratic_aggregate(part->block, part->program,
                                                std::span(in.next(n), n), nullptr, encoding_,
                                                /*pinned=*/true)) return std::nullopt;
    if (evidence) *evidence = std::move(*rows);
    return part;
  }

  template <class Prepare>
  bool verify(const AggregateDigest& pin, std::span<const ByteVector> statements,
              const ByteVector& wire, Prepare prepare) const {
    return verified_circuit(pin, statements, wire, prepare).has_value();
  }
};

using IssuedSignedWalletAggregate = BasicIssuedSignedWalletAggregate<>;
using IssuedLeafOnlyAggregate = BasicIssuedSignedWalletAggregate<SignedWalletPrivateLeafBlock>;

}  // namespace proofs::gordiehowe::folding
#endif
