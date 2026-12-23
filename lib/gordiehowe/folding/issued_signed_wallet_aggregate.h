// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_SIGNED_WALLET_AGGREGATE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_SIGNED_WALLET_AGGREGATE_H_

#include "gordiehowe/folding/aggregate_threads.h"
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
  ProofLayout wallet_;
  size_t hidden_, terminal_, inverse_rate_;
  TerminalEncoding encoding_;
  bool compact_switch_;

  std::array<uint8_t,8> magic() const {
    uint8_t version = inverse_rate_ ? 16 + (compact ? 8 : 0) + std::countr_zero(inverse_rate_)
                                    : (compact ? 2 : 1);
    if (encoding_ == TerminalEncoding::kOmitCoordinate) version |= 0x40;
    if (compact_switch_) version |= 0x80;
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

  // Rebuild public inputs from the standalone wire on both sides. At a
  // private coordinate use a canonical placeholder (zero for short entries,
  // X for full GF(2^128) entries). Each other query's reconstruction depends
  // only on its own sent column and the shared, fully disclosed responses.
  template <class Prepare>
  std::optional<Circuit> read_part(
      const AggregateDigest& pin, std::span<const ByteVector> statements,
      const ByteVector& wire, ReadBuffer& in, Prepare& prepare,
      std::vector<ByteVector>* placeholders = nullptr,
      SignedWalletPrivateLeafBlock::RowEvidence* evidence = nullptr, size_t evidence_index = 0) const {
    if (!AggregateProgram::valid_query_rate(inverse_rate_) || !dimensions(statements, hidden_, terminal_) || !in.have(20) ||
        std::memcmp(in.next(8), magic().data(), 8) ||
        u32_of_le(in.next(4)) != statements.size() || u32_of_le(in.next(4)) != hidden_ ||
        u32_of_le(in.next(4)) != terminal_) return std::nullopt;
    std::vector<ByteVector> headers;
    std::vector<uint64_t> lengths;
    std::vector<SignedWalletEvaluationInputs> inputs(statements.size());
    std::vector<SignedWalletHLeafClaims> leaves;
    std::vector<SignedWalletSlice> slices;
    std::vector<SignedWalletLayout> layouts;
    std::vector<ByteVector> packets;
    SignedWalletPrivateLeafBlock::Baselines baselines(compact ? statements.size() : 0);
    // The lanes are read in order; the wallet systems are prepared in order
    // too, since preparing fills the compiled system's shared memo.
    std::vector<std::optional<decltype(prepare(statements[0]))>> prepared(statements.size());
    for (size_t lane = 0; lane < statements.size(); ++lane) {
      if (!in.have(8)) return std::nullopt;
      const size_t length = u32_of_le(in.next(4));
      const size_t header_bytes = u32_of_le(in.next(4));
      // At most one nonempty run per sent value, two initial empty runs,
      // and one sibling count in each domain.
      if (header_bytes > 4*(1470+1836+4) || !in.have(header_bytes)) return std::nullopt;
      const uint8_t* h = in.next(header_bytes);
      ByteVector header(h,h+header_bytes);
      auto layout = SignedWalletLayout::from_header(wallet_, header, length);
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
      prepared[lane].emplace(prepare(statements[lane]));
      layouts.push_back(std::move(*layout));
      packets.push_back(std::move(packet));
      if constexpr (!compact) {
        lengths.push_back(length);
        headers.push_back(std::move(header));
      }
    }
    // Each lane's replay and openings, as parallel tasks.
    std::vector<uint8_t> accepted(statements.size(), 0);
    aggregate_tasks(statements.size(), [&](size_t lane) {
      const auto& layout = layouts[lane];
      const auto& packet = packets[lane];
      const auto& private_leaves = leaves[lane];
      // The placeholder columns change the private queries' leaves: both
      // openings are deferred, and authenticated below against the
      // original roots with the private leaves' digests.
      DomainTrace<SHA256>::Options seeded;
      seeded.opening.merkle = MerkleCheck::kDefer;
      seeded.opening.evaluation = seeded.opening.columns = seeded.opening.batch_seed = true;
      const auto replay = replay_wallet(*prepared[lane], packet, kDomains,
                                        PathEncoding::kComplete, seeded, {}, false);
      auto trees = SignedWalletPublicOpenings::read(layout, packet);
      if (!replay || !trees) return;
      auto& opening = inputs[lane];
      for (size_t d : kDomains) {
        const auto& claim = replay->opening(d);
        auto evaluation = evaluation_inputs(replay->domain(d).opening);
        if (!evaluation || !evaluation->columns || claim.root != (*trees)[d].root ||
            claim.tree_size != layout.tree_size(d)) return;
        opening[d] = std::move(*evaluation);
        auto& c = *opening[d].columns;
        if (!c.sampler || c.positions != claim.positions) return;
        c.batch.clear();  // The public sampler reproduces the native batch.
        if (d) {
          if (c.r.size() != 34*16 || c.fstar.size() != 34*16) return;
          if constexpr (compact) {
            const GF2_128<> hfield;
            auto& base = baselines[lane];
            for (size_t j = 0; j < hidden_; ++j)
              base.push_back({*hfield.of_bytes_field(c.fstar.data()+16*j),
                              *hfield.of_bytes_field(c.r.data()+16*j)});
          }
          c.r.erase(c.r.begin(), c.r.begin()+16*hidden_);
          c.fstar.erase(c.fstar.begin(), c.fstar.begin()+16*hidden_);
          if (!SignedWalletPublicOpenings::verify(GF2_128<>{}, layout, (*trees)[d], c, private_leaves))
            return;
        } else if (!SignedWalletPublicOpenings::verify(Fp64G2{}, layout, (*trees)[d], c, {})) {
          return;
        }
      }
      accepted[lane] = 1;
    });
    for (const auto ok : accepted) if (!ok) return std::nullopt;
    if constexpr (compact) {
      if (placeholders)
        for (auto& packet : packets) placeholders->push_back(std::move(packet));
    } else {
      layouts.clear();
    }
    const auto prefix = std::span(wire).first(wire.size()-in.remaining());
    if constexpr (compact)
      return Circuit::make(context(pin,prefix),statements,layouts,inputs,leaves,baselines,
                           terminal_,inverse_rate_,evidence,evidence_index,compact_switch_);
    else
      return Circuit::make(wallet_,context(pin,prefix),statements,headers,lengths,terminal_,
                           {},{},inputs,nullptr,leaves,nullptr,slices,inverse_rate_,
                           compact_switch_);
  }

 public:
  // WALLET is the wallet system's proof layout (its proof_layout()).
  // COMPACT_SWITCH selects the compact switch profile
  // (AggregateProgram::set_compact_switch), marked in the wire's version.
  BasicIssuedSignedWalletAggregate(ProofLayout wallet, size_t hidden_per_wallet,
                                   size_t terminal_cells, size_t inverse_rate = 0,
                                   TerminalEncoding encoding = TerminalEncoding::kFull,
                                   bool compact_switch = false)
      : wallet_(std::move(wallet)), hidden_(hidden_per_wallet), terminal_(terminal_cells),
        inverse_rate_(inverse_rate), encoding_(encoding), compact_switch_(compact_switch) {}

  struct Size { size_t hidden_bytes = 0, outer_bytes = 0; };

  // Exact prefix length under this policy, before the four-byte proof length
  // and the outer proof. The block header is 20 additional bytes for all lanes.
  std::optional<size_t> disclosed_lane_bytes(const SignedWalletLayout& layout) const {
    if (!hidden_ || hidden_ > 34) return std::nullopt;
    size_t size = layout.packet_bytes()+8+layout.header().size()+32*hidden_;
    for (const auto& gap : omissions(layout)) size -= gap.bytes;
    return size;
  }

  template <class Prepare>
  std::optional<ByteVector> prove(const AggregateDigest& pin, std::span<const ByteVector> statements,
                                 std::span<const ByteVector> wallets, Prepare prepare,
                                 Size* sizes = nullptr, bool check_completion = false,
                                 SignedWalletPrivateLeafBlock::RowEvidence* evidence = nullptr,
                                 size_t evidence_index = 0) const {
    if (!AggregateProgram::valid_query_rate(inverse_rate_) || wallets.size() != statements.size() ||
        !dimensions(statements,hidden_,terminal_))
      return std::nullopt;
    AggregateThreads threads;
    // Each wallet's private leaves, from its replay: the systems prepared
    // in order (preparing fills the compiled system's shared memo), the
    // replays as parallel tasks.
    std::vector<std::optional<decltype(prepare(statements[0]))>> prepared(wallets.size());
    for (size_t i = 0; i < wallets.size(); ++i) prepared[i].emplace(prepare(statements[i]));
    std::vector<std::optional<ByteVector>> private_leaves(wallets.size());
    aggregate_tasks(wallets.size(), [&](size_t i) {
      const auto replay = replay_wallet(*prepared[i], wallets[i], std::array<size_t, 1>{1},
                                        PathEncoding::kComplete, {}, {}, false);
      if (!replay || replay->opening(1).leaves.size() != 34) return;
      auto& digests = private_leaves[i].emplace();
      for (size_t j = 0; j < hidden_; ++j) {
        const auto& leaf = replay->opening(1).leaves[j].data;
        digests.insert(digests.end(), std::begin(leaf), std::end(leaf));
      }
    });
    prepared.clear();
    Size size;
    const auto tag = magic();
    ByteVector wire(tag.begin(),tag.end());
    for (const auto value : {wallets.size(), hidden_, terminal_}) append_block_u32(wire, value);
    for (size_t i = 0; i < wallets.size(); ++i) {
      const auto& packet = wallets[i];
      const auto layout = SignedWalletLayout::from_packet(wallet_, packet);
      if (!layout || packet.size() > UINT32_MAX) return std::nullopt;
      if (!private_leaves[i]) return std::nullopt;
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
      wire.insert(wire.end(),private_leaves[i]->begin(),private_leaves[i]->end());
    }
    ReadBuffer in(wire);
    std::vector<ByteVector> placeholders;
    auto part = read_part(pin, statements, wire, in, prepare,
                          check_completion ? &placeholders : nullptr, evidence, evidence_index);
    if (!part || in.remaining()) return std::nullopt;
    auto w = part->assignment(wallets);
    if (!w) return std::nullopt;
    if constexpr (compact) {
      if (check_completion) {
        const auto complete = part->complete(std::move(placeholders), *w);
        if (!complete) return std::nullopt;
        for (size_t i = 0; i < complete->size(); ++i)
          if ((*complete)[i] != wallets[i] || !prepare(statements[i]).verify((*complete)[i]))
            return std::nullopt;
      }
    }
    const auto proof = prove_quadratic_aggregate(part->block, part->program, std::move(*w), encoding_);
    if (!proof || proof->size() > UINT32_MAX) return std::nullopt;
    size.outer_bytes = proof->size();
    append_block_u32(wire, size.outer_bytes);
    wire.insert(wire.end(),proof->begin(),proof->end());
    if (sizes) *sizes = size;
    return wire;
  }

  template <class Prepare>
  std::optional<Circuit> verified_circuit(const AggregateDigest& pin,
      std::span<const ByteVector> statements, const ByteVector& wire, Prepare prepare,
      SignedWalletPrivateLeafBlock::RowEvidence* evidence = nullptr, size_t evidence_index = 0) const {
    if (evidence && !compact) return std::nullopt;
    AggregateThreads threads;
    std::optional<SignedWalletPrivateLeafBlock::RowEvidence> rows;
    if (evidence) rows.emplace();
    ReadBuffer in(wire);
    auto part = read_part(pin, statements, wire, in, prepare, nullptr, rows ? &*rows : nullptr, evidence_index);
    if (!part || !in.have(4)) return std::nullopt;
    const size_t n = u32_of_le(in.next(4));
    if (n != in.remaining() || !verify_quadratic_aggregate(part->block, part->program,
                                                std::span(in.next(n), n), nullptr, encoding_)) return std::nullopt;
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
