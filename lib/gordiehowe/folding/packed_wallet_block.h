// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_WALLET_BLOCK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_WALLET_BLOCK_H_

#include <functional>

#include "gordiehowe/folding/packed_wallet_forms.h"

namespace proofs::gordiehowe::folding {

template <bool Early>
class BasicPackedWalletBlock {
  using Plan = PackedWalletPlan;
  using Gold = PackedGoldOpening;
  using Sha = PackedHashRows<Early>;
  using Bytes = ByteVector;
  using Packets = std::span<const Bytes>;
  static constexpr std::array<uint8_t, 8> kMagic{'G', 'H', 'W', 'B', 'O', 'T', 'H', Early ? 2 : 1};

 public:
  static constexpr bool kEarly = Early;
  static constexpr size_t kRetained = Plan::lane_bytes(Early);
  static size_t max_rows(size_t wallets) {
    return std::bit_ceil(Sha::count(wallets * Plan::max_blocks(Early)));
  }
  static size_t odd_words(size_t wallets) { return PackedWalletEquations::words(wallets, Early); }
  static size_t max_binary_words(size_t wallets) { return max_rows(wallets) * Sha::kRowWords; }
  using Progress = std::function<void(const char*)>;
  struct Stats {
    size_t retained = 0, rows = 0, binary_words = 0, odd_words = 0;
    size_t odd_bytes = 0, binary_bytes = 0;
  };

  // Whether both commitments take a block of WALLETS wallets.
  static bool valid(size_t wallets) {
    if (!wallets || wallets > Gold::kMaxWords / (Plan::odd_words(Early) * 130)) return false;
    return StreamedWordCommitment::valid(max_binary_words(wallets)) &&
           Gold::valid(odd_words(wallets));
  }

  template <class Prepare>
  static std::optional<Bytes> prove(const AggregateDigest& pin, Packets statements, Packets wallets,
                                    Prepare prepare, Stats* stats = nullptr,
                                    Progress progress = {}) {
    if (!valid(statements.size()) || statements.size() != wallets.size()) return std::nullopt;
    Plan plan(Early);
    if (progress) progress("native-replay");
    Bytes prefix;
    for (size_t j = 0; j < wallets.size(); ++j) {
      if (!plan.add(statements[j], &wallets[j], prefix, prepare)) return std::nullopt;
    }
    Bytes wire(kMagic.begin(), kMagic.end());
    append_block_u32(wire, statements.size());
    wire.insert(wire.end(), prefix.begin(), prefix.end());
    AggregateTranscript tr(label(pin, statements, wire), 65536);
    AggregateIO io(wire, tr, TerminalEncoding::kOmitCoordinate);
    if (!run(plan, io, stats, &wire, progress)) return std::nullopt;
    return wire;
  }

  template <class Prepare>
  static bool verify(const AggregateDigest& pin, Packets statements, std::span<const uint8_t> wire,
                     Prepare prepare) {
    if (!valid(statements.size())) return false;
    const size_t start = 12 + kRetained * statements.size();
    if (wire.size() <= start || !std::equal(kMagic.begin(), kMagic.end(), wire.begin()) ||
        u32_of_le(wire.data() + 8) != statements.size())
      return false;
    Bytes prefix(wire.begin() + 12, wire.begin() + start);
    Plan plan(Early);
    for (const auto& st : statements)
      if (!plan.add(st, nullptr, prefix, prepare)) return false;
    AggregateTranscript tr(label(pin, statements, wire.first(start)), 65536);
    AggregateIO io(wire.subspan(start), tr, TerminalEncoding::kOmitCoordinate);
    return run(plan, io, nullptr, nullptr);
  }

 private:
  static Bytes label(const AggregateDigest& pin, Packets statements,
                     std::span<const uint8_t> prefix) {
    Bytes bytes;
    append_label(bytes, Early ? "GH/packed-signed-V2/rounds/v1" : "GH/packed-signed-V2/both/v1");
    append_frame(bytes, 0, pin.data);
    append_length(bytes, statements.size());
    for (const auto& st : statements) append_frame(bytes, 0, st);
    append_frame(bytes, 0, prefix);
    return bytes;
  }

  static bool run(const Plan& plan, AggregateIO& io, Stats* stats, const Bytes* wire,
                  const Progress& progress = {}) {
    AggregateThreads threads;
    const size_t retained = wire ? wire->size() : 0;
    PackedWalletEquations equations(plan);
    AggregateDigest gold{}, binary{};
    std::vector<uint32_t> tape;
    if (io.proving()) {
      if (progress) progress("sha-commit");
      tape = Sha::encode(plan.blocks, plan.xofs);
      binary = StreamedWordCommitment::scan(tape).root;
    }
    if (!io.root(binary)) return false;
    {
      std::vector<Gold::B> base;
      std::unique_ptr<Gold> tree;
      if (io.proving()) {
        if (progress) progress("odd-commit");
        base = equations.assignment();
        tree = std::make_unique<Gold>(base);
        gold = tree->root();
      }
      if (!io.root(gold)) return false;
      const GF2_256<> h;
      const auto r = io.transcript.draw([&](AggregatePoint& p) { return p.elt(h); });
      if (progress) progress("odd-proof");
      AggregateCounts counts{};
      if (!io.valid() || !equations.counts(io, base, r, counts) ||
          !equations.odd(io, gold, tree.get(), base, r, counts))
        return false;
      tree.reset();
      std::vector<Gold::B>().swap(base);
      const size_t boundary = wire ? wire->size() : 0;
      if (progress) progress("sha-proof");
      if (!equations.binary(io, r, counts, binary, tape)) return false;
      if (stats && wire)
        *stats = {retained,
                  plan.blocks.size(),
                  tape.size(),
                  odd_words(plan.lanes.size()),
                  boundary - retained - 64 - 1024,
                  wire->size() - boundary};
    }
    return io.finished();
  }
};
using PackedWalletBlock = BasicPackedWalletBlock<false>;
using PackedRoundBlock = BasicPackedWalletBlock<true>;
}  // namespace proofs::gordiehowe::folding
#endif
