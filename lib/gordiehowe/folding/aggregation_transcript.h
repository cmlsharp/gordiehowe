// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATION_TRANSCRIPT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_AGGREGATION_TRANSCRIPT_H_

#include <algorithm>
#include <array>
#include <cstdint>
#include <future>
#include <map>
#include <optional>
#include <span>
#include <string_view>
#include <vector>

#include "merkle/merkle_tree.h"
#include "random/transcript.h"
#include "util/serialization.h"

namespace proofs::gordiehowe::folding {

using AggregateDigest = BasicDigest<SHA256>;
using ByteVector = std::vector<uint8_t>;

inline void append_length(ByteVector& out, uint64_t n) {
  std::array<uint8_t, 8> bytes;
  u64_to_le(bytes.data(), n);
  out.insert(out.end(), bytes.begin(), bytes.end());
}

inline void append_frame(ByteVector& out, uint8_t tag,
                         std::span<const uint8_t> payload) {
  out.push_back(tag);
  append_length(out, payload.size());
  out.insert(out.end(), payload.begin(), payload.end());
}

inline void append_label(ByteVector& out, std::string_view label) {
  append_frame(out, 0, {reinterpret_cast<const uint8_t*>(label.data()),
                        label.size()});
}

// A block's outer pin, which may still be in the making
// (PinnedAggregateProgram hashes its program on a worker): reading it
// waits until the hash is done. A digest converts to a ready pin.
class AggregatePin {
 public:
  AggregatePin() : AggregatePin(AggregateDigest{}) {}
  AggregatePin(const AggregateDigest& digest) {
    std::promise<AggregateDigest> ready;
    ready.set_value(digest);
    pin_ = ready.get_future().share();
  }
  explicit AggregatePin(std::shared_future<AggregateDigest> pending) : pin_(std::move(pending)) {}

  const AggregateDigest& get() const { return pin_.get(); }
  friend bool operator==(const AggregatePin& a, const AggregatePin& b) {
    return a.get() == b.get();
  }

 private:
  std::shared_future<AggregateDigest> pin_;
};

// AggregationContext.prefixBytes and the optional WalletBlockLengthHeader.
struct AggregationBlock {
  uint8_t version;
  AggregateDigest wallet_pin;
  AggregatePin outer_pin;
  uint64_t capacity;
  std::vector<ByteVector> statements;
  std::optional<std::vector<AggregateDigest>> identities;
  std::optional<std::vector<uint64_t>> lengths;

  std::optional<ByteVector> label() const {
    if ((version != 1 && version != 2) ||
        (identities && identities->size() != statements.size()) ||
        (lengths && lengths->size() != statements.size())) return std::nullopt;
    ByteVector out;
    if (lengths) {
      append_label(out, "GH-issued-aggregation-public-lengths-v1");
      for (uint64_t length : *lengths) append_length(out, length);
    }
    append_label(out, "GH-issued-aggregation-v1");
    append_frame(out, 0, {&version, 1});
    append_frame(out, 0, wallet_pin.data);
    append_frame(out, 0, outer_pin.get().data);
    std::array<uint8_t, 8> cap;
    u64_to_le(cap.data(), capacity);
    append_frame(out, 0, cap);
    for (const auto& statement : statements) {
      out.push_back(1);
      append_length(out, statement.size());
      out.insert(out.end(), statement.begin(), statement.end());
    }
    out.push_back(0);
    const uint8_t flag = identities.has_value();
    append_frame(out, 0, {&flag, 1});
    if (identities) {
      for (const auto& id : *identities) {
        out.push_back(1);
        append_frame(out, 0, id.data);
      }
    }
    out.push_back(0);
    return out;
  }
};

// One typed challenge round consumes a bounded prefix of its own stream.
// With kS=0 the salt contributes zero bytes to both hash and XOF input.
class AggregatePoint : public RandomEngine {
 public:
  AggregatePoint(const AggregateDigest& key, size_t budget)
      : stream_(key.data, 32, key.data, 0, 32), budget_(budget) {}

  void bytes(uint8_t* out, size_t n) override {
    if (failed_ || n > budget_ - stream_.read()) {
      failed_ = true;
      std::fill_n(out, n, 0);
      return;
    }
    stream_.bytes(out, n);
  }

  // Same forward Fisher-Yates swaps as RandomEngine::choose. Only the
  // positions touched by the first k swaps need storage on a wide domain.
  std::vector<size_t> subset(size_t n, size_t k) {
    std::map<size_t, size_t> displaced;
    auto value = [&](size_t i) {
      const auto p = displaced.find(i);
      return p == displaced.end() ? i : p->second;
    };
    std::vector<size_t> out;
    out.reserve(k);
    for (size_t i = 0; i < k; ++i) {
      size_t j = i + nat(n - i);
      out.push_back(value(j));
      if (j != i) displaced[j] = value(i);
      displaced.erase(i);
    }
    std::sort(out.begin(), out.end());
    return out;
  }

  const uint8_t* head() { return stream_.head(); }
  bool failed() const { return failed_; }

 private:
  FSXOF stream_;
  size_t budget_;
  bool failed_ = false;
};

class AggregateTranscript {
 public:
  AggregateTranscript(std::span<const uint8_t> label, size_t stream_budget)
      : budget_(stream_budget), valid_(stream_budget >= 32) {
    absorb(label);
    const uint8_t observer = 0;  // MergeBytes.label for a single leaf.
    absorb({&observer, 1});
  }

  void absorb(std::span<const uint8_t> data) {
    // SHA256::Update accepts chunks smaller than INT_MAX.
    while (!data.empty()) {
      const size_t n = std::min<size_t>(data.size(), 1u << 24);
      hash_.Update(data.data(), n);
      data = data.subspan(n);
    }
  }

  void root(const AggregateDigest& digest) {
    ByteVector frame;
    append_frame(frame, 0, digest.data);
    absorb(frame);
  }

  template <class Reader>
  auto draw(Reader reader) {
    SHA256 copied;
    copied.CopyState(hash_);
    AggregateDigest key;
    copied.DigestData(key.data);
    AggregatePoint point(key, budget_);
    auto result = reader(point);
    valid_ &= !point.failed();
    ByteVector writeback;
    append_frame(writeback, 3, {point.head(), 32});
    absorb(writeback);
    return result;
  }

  bool valid() const { return valid_; }

 private:
  SHA256 hash_;
  size_t budget_;
  bool valid_;
};

// The verifier pins every length. Each read fails before consuming an
// incomplete frame, and callers require an empty remainder at the end.
class AggregateCursor {
 public:
  explicit AggregateCursor(std::span<const uint8_t> wire) : wire_(wire) {}
  bool take(size_t n, std::span<const uint8_t>& result) {
    if (n > wire_.size()) return false;
    result = wire_.first(n);
    wire_ = wire_.subspan(n);
    return true;
  }
  bool empty() const { return wire_.empty(); }

 private:
  std::span<const uint8_t> wire_;
};

// The proof carries canonical payloads. Tags and fixed lengths are recovered
// from the public schedule and absorbed into the Fiat--Shamir transcript.
enum class TerminalEncoding { kFull, kOmitCoordinate };

class AggregateIO {
 public:
  AggregateIO(ByteVector& output, AggregateTranscript& transcript,
              TerminalEncoding terminal = TerminalEncoding::kFull)
      : transcript(transcript), terminal(terminal), output_(&output), input_({}) {}
  AggregateIO(std::span<const uint8_t> input, AggregateTranscript& transcript,
              TerminalEncoding terminal = TerminalEncoding::kFull)
      : transcript(transcript), terminal(terminal), output_(nullptr), input_(input) {}

  bool proving() const { return output_ != nullptr; }
  bool finished() const { return ok_ && input_.empty() && transcript.valid(); }
  bool valid() const { return ok_ && transcript.valid(); }

  bool raw(std::span<uint8_t> bytes) {
    if (!ok_) return false;
    if (proving()) {
      output_->insert(output_->end(), bytes.begin(), bytes.end());
    } else {
      std::span<const uint8_t> data;
      if (!input_.take(bytes.size(), data)) return ok_ = false;
      std::copy(data.begin(), data.end(), bytes.begin());
    }
    return true;
  }

  bool root(AggregateDigest& value) {
    if (!raw(value.data)) return false;
    transcript.root(value);
    return true;
  }

  bool string(std::span<uint8_t> bytes) {
    if (!raw(bytes)) return false;
    ByteVector frame;
    append_frame(frame, 0, bytes);
    transcript.absorb(frame);
    return true;
  }

  template <class F>
  bool scalar_bytes(const F& f, typename F::Elt& value, bool absorb) {
    std::array<uint8_t, F::kBytes> buf{};
    if (proving()) f.to_bytes_field(buf.data(), value);
    if (!raw(buf)) return false;
    if (!proving()) {
      auto decoded = f.of_bytes_field(buf.data());
      if (!decoded) return ok_ = false;
      value = *decoded;
    }
    if (absorb) transcript.absorb(buf);
    return true;
  }

  template <class F>
  bool field(const F& f, typename F::Elt& value) {
    constexpr uint8_t tag = 1;
    transcript.absorb({&tag, 1});
    return scalar_bytes(f, value, true);
  }

  template <class F>
  bool array(const F& f, std::span<typename F::Elt> values) {
    ByteVector header{2};
    append_length(header, values.size());
    transcript.absorb(header);
    for (auto& v : values)
      if (!scalar_bytes(f, v, true)) return false;
    return true;
  }

  AggregateTranscript& transcript;
  const TerminalEncoding terminal;

 private:
  ByteVector* output_;
  AggregateCursor input_;
  bool ok_ = true;
};

}  // namespace proofs::gordiehowe::folding
#endif
