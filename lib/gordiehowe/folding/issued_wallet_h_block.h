// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_WALLET_H_BLOCK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_ISSUED_WALLET_H_BLOCK_H_

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <optional>
#include <span>
#include <string_view>
#include <utility>
#include <vector>

#include "gordiehowe/folding/issued_merkle_block.h"
#include "gordiehowe/folding/signed_wallet_h_circuit.h"
#include "gordiehowe/folding/signed_wallet_opened_columns.h"
#include "zk/zk_proof.h"

namespace proofs::gordiehowe::folding {

class NativeWalletHProof {
  using Circuit = SignedWalletHCircuit;
  using F = Circuit::F;
  using E = F::Elt;
  using Column = Circuit::Column;
  using Opening = Circuit::Opening;
  using Digest = Circuit::Digest;
  using Compiled = ConstraintSystem<SHA256, F>::Compiled;
  const Circuit& circuit_;
  const Compiled& outer_;

 public:
  static constexpr uint8_t kVersion = 1;
  NativeWalletHProof(const Circuit& circuit, const Compiled& outer)
      : circuit_(circuit), outer_(outer) {}
  size_t count() const { return circuit_.count(); }
  auto digest() const { return outer_.digest(); }
  WalletBytes prove(const Digest& ctx, std::span<const Opening> data,
                    std::span<const Column> columns, RandomEngine& rng) const {
    const auto st = circuit_.statement(ctx, data);
    return outer_.prepare(st).prove(circuit_.witness(columns), rng);
  }
  bool verify(const Digest& ctx, std::span<const Opening> data, const WalletBytes& proof) const {
    return outer_.prepare(circuit_.statement(ctx, data)).verify(proof);
  }

  // Calibrated on 16-block SHA preimages. Allow 96 MB per simultaneous
  // column for the resident circuit, witness, prover tables and scratch,
  // 1 MB per wallet for both wire forms and replay data, and 8 GB reserve.
  // Check before compiling a batch or allocating the wallet vectors.
  static uint64_t projected_bytes(size_t lanes, size_t batch) {
    using Wide = AggregateMemory::Wide;
    const Wide bytes =
        8'000'000'000ULL + Wide(lanes) * 1'000'000 + Wide(batch) * Circuit::kQueries * 96'000'000;
    return static_cast<uint64_t>(std::min<Wide>(bytes, UINT64_MAX));
  }
};

// Replace the entire H nonce and column stream with the opened leaf
// digests. The native verifier handles the rest of the wallet, including
// the complete A opening. One shared proof checks the H preimages, both solved
// rows and the subfield restriction across each group of wallets.
template <class Backend>
class WalletHBlock {
  using Circuit = SignedWalletHCircuit;
  using F = Circuit::F;
  using E = F::Elt;
  using Column = Circuit::Column;
  using Opening = Circuit::Opening;
  using Digest = Circuit::Digest;
  static constexpr size_t kQueries = Circuit::kQueries, kSent = Circuit::kSent;
  static constexpr size_t kNonce = Circuit::kNonce, kSeal = SignedWalletLayout::kSealBytes;
  static constexpr size_t kTree = 9142;
  static constexpr std::array<size_t, 1> kH{1};
  static constexpr std::array<uint8_t, 8> kMagic{'G', 'H', 'W', 'H',
                                                 'A', 'L', 'L', Backend::kVersion};
  Backend backend_;

 public:
  struct Size {
    size_t omitted = 0, prefix = 0, proofs = 0;
  };

  template <class... Args>
  explicit WalletHBlock(Args&&... args) : backend_(std::forward<Args>(args)...) {}

  static uint64_t projected_bytes(size_t lanes, size_t batch) {
    return Backend::projected_bytes(lanes, batch);
  }

  static bool fits(size_t lanes, size_t batch) {
    return batch && batch <= lanes && lanes <= UINT32_MAX &&
           projected_bytes(lanes, batch) <= kAggregateMemoryLimit;
  }

  // The tape of full field words determines the unique native run stream.
  // This inverse uses neither the original run controls nor the solved words.
  static void append_columns(WalletBytes& packet, std::span<const Column> columns) {
    check(columns.size() == kQueries, "wrong V2 H column count");
    const F field;
    std::vector<E> sent(kSent * kQueries);
    for (size_t j = 0; j < kQueries; ++j) {
      const auto& column = columns[j];
      packet.insert(packet.end(), column.begin(), column.begin() + kNonce);
      for (size_t row = 0; row < kSent; ++row)
        sent[row * kQueries + j] =
            *field.of_bytes_field(column.data() + kNonce + (row + 2) * F::kBytes);
    }
    ColumnRuns<F>::write(sent.data(), sent.size(), field, packet, ZkProof<F, SHA256>::kMaxRun);
  }

  template <class Prepare>
  std::optional<WalletBytes> prove(const Digest& pin, std::span<const WalletBytes> statements,
                                   std::span<const WalletBytes> wallets, Prepare prepare,
                                   RandomEngine& rng, Size* sizes = nullptr,
                                   bool check_completion = false) const {
    if (statements.size() != wallets.size() || !valid(statements)) return std::nullopt;
    Size size;
    WalletBytes wire(kMagic.begin(), kMagic.end());
    append_block_u32(wire, wallets.size());
    append_block_u32(wire, batch());
    std::vector<Column> columns;
    columns.reserve(wallets.size() * kQueries);
    for (size_t i = 0; i < wallets.size(); ++i) {
      const auto& wallet = wallets[i];
      const auto layout = SignedWalletLayout::from_packet(wallet);
      if (!layout) return std::nullopt;
      const auto pending =
          prepare(statements[i])
              .replay_for_merkle_openings(wallet, kH, MerklePathEncoding::kComplete,
                                          EvaluationCapture::kColumns);
      if (!pending || pending->size() != 1 || !capture(*layout, wallet, pending->front(), columns))
        return std::nullopt;
      const auto& claim = pending->front();
      const size_t start = SignedWalletResponses::nonce_offset(*layout, true);
      const size_t end = claim.path_offset - 4;
      append_block_u32(wire, start);
      wire.insert(wire.end(), wallet.begin(), wallet.begin() + start);
      wire.insert(wire.end(), wallet.begin() + end, wallet.end());
      for (const auto& leaf : claim.leaves)
        wire.insert(wire.end(), std::begin(leaf.data), std::end(leaf.data));
      size.omitted += end - start;
      if (check_completion) {
        WalletBytes rebuilt(wallet.begin(), wallet.begin() + start);
        append_columns(rebuilt, std::span(columns).last(kQueries));
        rebuilt.insert(rebuilt.end(), wallet.begin() + end, wallet.end());
        if (rebuilt != wallet || !prepare(statements[i]).verify(rebuilt)) return std::nullopt;
      }
    }
    size.prefix = wire.size();
    // Use precisely the verifier's public inputs, including the reconstructed
    // constants. Only the witness bits come from fully opened wallet proofs.
    ReadBuffer in(wire);
    auto data = read(statements, in, prepare);
    if (!data || in.remaining()) return std::nullopt;
    const auto root = context(pin, wire);
    pad(columns);
    for (size_t i = 0; i < data->size(); i += backend_.count()) {
      const auto proof =
          backend_.prove(group(root, i), std::span(*data).subspan(i, backend_.count()),
                         std::span(columns).subspan(i, backend_.count()), rng);
      if (proof.empty() || proof.size() > UINT32_MAX) return std::nullopt;
      append_block_u32(wire, proof.size());
      wire.insert(wire.end(), proof.begin(), proof.end());
      size.proofs += proof.size();
    }
    if (sizes) *sizes = size;
    return wire;
  }

  template <class Prepare>
  bool verify(const Digest& pin, std::span<const WalletBytes> statements, const WalletBytes& wire,
              Prepare prepare) const {
    if (!valid(statements)) return false;
    ReadBuffer in(wire);
    const auto data = read(statements, in, prepare);
    if (!data) return false;
    const auto root = context(pin, std::span(wire).first(wire.size() - in.remaining()));
    for (size_t i = 0; i < data->size(); i += backend_.count()) {
      const auto proof = read_block_bytes(in);
      if (!proof || proof->empty()) return false;
      if (!backend_.verify(group(root, i), std::span(*data).subspan(i, backend_.count()), *proof))
        return false;
    }
    return !in.remaining();
  }

 private:
  size_t batch() const { return backend_.count() / kQueries; }

  bool valid(std::span<const WalletBytes> statements) const {
    return backend_.count() % kQueries == 0 && fits(statements.size(), batch()) &&
           std::all_of(statements.begin(), statements.end(),
                       [](const auto& s) { return s.size() == 1344; });
  }

  // Repeat the last real opening for unused rows of the final group.
  // The prefix commits to the actual wallet count and group width.
  template <class T>
  void pad(std::vector<T>& values) const {
    const size_t tail = values.size() % backend_.count();
    if (tail) values.resize(values.size() + backend_.count() - tail, values.back());
  }

  static bool capture(const SignedWalletLayout& layout, const WalletBytes& wallet,
                      const PendingMerkleOpening<SHA256>& claim, std::vector<Column>& out) {
    if (claim.tree_size != kTree || claim.leaves.size() != kQueries ||
        layout.sibling_offset(1, 0) != claim.path_offset || !claim.evaluation ||
        !claim.evaluation->columns)
      return false;
    const auto& c = *claim.evaluation->columns;
    if (c.r.size() != kQueries * F::kBytes || c.fstar.size() != c.r.size()) return false;
    const size_t offset = SignedWalletResponses::nonce_offset(layout, true);
    const size_t first = out.size();
    out.resize(first + kQueries);
    for (size_t j = 0; j < kQueries; ++j) {
      auto* col = out[first + j].data();
      std::copy_n(wallet.data() + offset + j * kNonce, kNonce, col);
      std::copy_n(c.fstar.data() + j * F::kBytes, F::kBytes, col + kNonce);
      std::copy_n(c.r.data() + j * F::kBytes, F::kBytes, col + kNonce + F::kBytes);
    }
    const F h;
    size_t n = 0;
    for (const auto& run : layout.column_runs()[1]) {
      const auto* src = wallet.data() + run.offset;
      for (size_t j = 0; j < run.count; ++j, ++n, src += run.width) {
        const auto word = run.subfield ? h.of_bytes_subfield(src) : h.of_bytes_field(src);
        if (!word || n >= kQueries * kSent) return false;
        h.to_bytes_field(out[first + n % kQueries].data() + kNonce + (2 + n / kQueries) * F::kBytes,
                         *word);
      }
    }
    return n == kQueries * kSent;
  }

  // Replay the full signed verifier on zero H columns with the H path
  // deferred. All challenges and both response extensions precede these
  // columns. The replay therefore gives the affine maps at the origin.
  template <class Prepare>
  std::optional<std::vector<Opening>> read(std::span<const WalletBytes> statements, ReadBuffer& in,
                                           Prepare& prepare) const {
    if (!in.have(16) || std::memcmp(in.next(8), kMagic.data(), 8) ||
        u32_of_le(in.next(4)) != statements.size() || u32_of_le(in.next(4)) != batch())
      return std::nullopt;
    std::vector<Opening> data;
    data.reserve(statements.size() * kQueries);
    for (const auto& st : statements) {
      if (!in.have(4)) return std::nullopt;
      const size_t start = u32_of_le(in.next(4));
      // Upper bound from the fixed sections, 1,470 A words with one
      // control each, and at most 49*13 A siblings.
      if (start > 131072 || !in.have(start + 4)) return std::nullopt;
      const auto* prefix = in.next(start);
      const size_t count = u32_of_le(in.next(4));
      if (count < kQueries || count > kQueries * 15 ||
          !in.have((count + kQueries) * Digest::kLength + kSeal))
        return std::nullopt;
      std::vector<Digest> siblings(count);
      for (auto& d : siblings) in.next(Digest::kLength, d.data);
      const auto* seal = in.next(kSeal);
      std::array<Digest, kQueries> leaves;
      for (auto& d : leaves) in.next(Digest::kLength, d.data);

      WalletBytes packet(prefix, prefix + start);
      packet.resize(start + kQueries * kNonce, 0);
      append_block_u32(packet, 0);
      append_block_u32(packet, kSent * kQueries);
      packet.resize(packet.size() + kSent * kQueries * F::kSubFieldBytes, 0);
      append_block_u32(packet, count);
      const size_t path = packet.size();
      packet.resize(path + count * Digest::kLength + kSeal);
      const auto layout = SignedWalletLayout::from_packet(packet);
      if (!layout || SignedWalletResponses::nonce_offset(*layout, true) != start ||
          layout->sibling_offset(1, 0) != path)
        return std::nullopt;
      packet.resize(path);
      packet.insert(packet.end(), seal, seal + kSeal);
      const auto pending = prepare(st).replay_for_merkle_openings(
          packet, kH, MerklePathEncoding::kOmitted, EvaluationCapture::kColumns);
      if (!pending || pending->size() != 1) return std::nullopt;
      const auto& claim = pending->front();
      auto sorted = claim.positions;
      std::sort(sorted.begin(), sorted.end());
      if (sorted.size() != kQueries || sorted.back() >= kTree ||
          std::adjacent_find(sorted.begin(), sorted.end()) != sorted.end())
        return std::nullopt;
      if (claim.tree_size != kTree || claim.path_offset != path || claim.sibling_count != count ||
          !claim.evaluation ||
          !BasicMerkleTreeVerifier<SHA256>(kTree, claim.root)
               .verify_compressed_proof(siblings.data(), count, leaves.data(),
                                        claim.positions.data(), kQueries) ||
          !append_equations(*claim.evaluation, claim.positions, leaves, data))
        return std::nullopt;
    }
    pad(data);
    return data;
  }

  static bool append_equations(const EvaluationSumcheckInputs& e,
                               const std::vector<size_t>& positions,
                               const std::array<Digest, kQueries>& leaves,
                               std::vector<Opening>& out) {
    if (!e.columns || e.point.size() != 10 * F::kBytes) return false;
    const auto& c = *e.columns;
    if (positions != c.positions || c.row_coefficients.size() != (kSent - 1) * F::kBytes ||
        c.r.size() != kQueries * F::kBytes || c.fstar.size() != c.r.size() ||
        c.batch.size() != (1 + kSent) * 30 * F::kBytes)
      return false;
    const F h;
    auto word = [&](const auto& bytes, size_t i) {
      return *h.of_bytes_field(bytes.data() + i * F::kBytes);
    };
    std::array<E, kSent> coeff;
    coeff[0] = h.zero();
    for (size_t j = 0; j < 10; ++j) h.add(coeff[0], word(e.point, j));
    for (size_t j = 1; j < kSent; ++j) coeff[j] = word(c.row_coefficients, j - 1);
    for (size_t j = 0; j < kQueries; ++j) {
      auto& x = out.emplace_back();
      x.digest = leaves[j];
      x.coeff = coeff;
      const auto y = SignedWalletOpenedColumns<GF2_256<>>::query_point(positions[j]);
      for (size_t i = 0; i < x.beta.size(); ++i) {
        E b = word(c.batch, i * 30 + 29);
        for (size_t t = 29; t-- > 0;) b = h.addf(h.mulf(b, y), word(c.batch, i * 30 + t));
        x.beta[i] = b;
      }
      // R + coeff . sent = R(0).  F + beta . (R,sent) = F(0) + beta[0] R(0).
      x.r_target = word(c.r, j);
      x.f_target = h.addf(word(c.fstar, j), h.mulf(x.beta[0], x.r_target));
    }
    return true;
  }

  Digest context(const Digest& pin, std::span<const uint8_t> prefix) const {
    constexpr std::string_view label = "GH/issued-wallet-H/v1";
    SHA256 hash;
    hash.Update(reinterpret_cast<const uint8_t*>(label.data()), label.size());
    hash.Update(pin.data, Digest::kLength);
    const auto vk = backend_.digest();
    hash.Update(vk.data(), vk.size());
    while (!prefix.empty()) {
      const size_t n = std::min<size_t>(prefix.size(), 1U << 24);
      hash.Update(prefix.data(), n);
      prefix = prefix.subspan(n);
    }
    Digest out;
    hash.DigestData(out.data);
    return out;
  }

  static Digest group(const Digest& root, size_t first) {
    SHA256 hash;
    hash.Update(root.data, Digest::kLength);
    hash.Update8(first);
    Digest out;
    hash.DigestData(out.data);
    return out;
  }
};

using IssuedWalletHBlock = WalletHBlock<NativeWalletHProof>;

}  // namespace proofs::gordiehowe::folding
#endif
