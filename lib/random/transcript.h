// Copyright 2026 Google LLC.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.
// Modified 2026 by Chad Sharp and Paul Grubbs: FSPRF replaced by a cSHAKE256 FSXOF keyed by key and proof seed; transcript templated on Hash with seed and fork, a record of write0's zero run, segmented SHA-256 writes for pending aggregate checks

#ifndef PRIVACY_PROOFS_ZK_LIB_RANDOM_TRANSCRIPT_H_
#define PRIVACY_PROOFS_ZK_LIB_RANDOM_TRANSCRIPT_H_

#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <memory>
#include <optional>
#include <type_traits>
#include <vector>

#include "random/random.h"
#include "util/crypto.h"
#include "util/panic.h"
#include "util/parallel.h"
#include "util/readbuffer.h"
#include "util/serialization.h"
#include "util/sha256_zero_run.h"

extern "C" {
#include "SP800-185.h"  // lib/third_party/xkcp
}

namespace proofs {

// FSXOF and BasicTranscript together implement the Fiat-Shamir transform.
//
// The transcript absorbs tagged writes into the running hash Hash, whose
// digest is k = Hash::kDigestSize bytes. Its first two writes are the label
// and the proof's seed sigma (BasicProofSeed, k bytes), both as byte strings
// TAG_BSTR || u64le(n) || bytes. A challenge point starts at the first
// challenge drawn after a write: its key is the digest of the running hash,
// and its stream is cSHAKE256 (NIST SP 800-185) with function name N = "",
// customization S = kFSXOFCustomization (without its terminating NUL), on
// input key || sigma. Every challenge of the point, rejection sampling included, reads
// consecutive stream bytes from stream byte 0. The next write closes the
// point: it first absorbs the challenge write-back
//     TAG_CHALLENGE || u64le(k) || the first k bytes of the stream,
// so the next key depends on the challenges. A point may read at most
// fs_stream_budget<Hash>() bytes of its stream, plus what extend_point_budget
// grants it; reading more marks the transcript exhausted, and the Ligero
// prover aborts and the Ligero verifier rejects on an exhausted transcript.
constexpr char kFSXOFCustomization[] = "Longfellow-FS-XOF-v1";

// e: the stream bytes a challenge point may read beyond the first k. An
// honest run of any report_bench construction overruns with probability
// at most 2^-256 per proof in both profiles
// (analysis/fs_budget.py). The squeeze is lazy, so the
// budget costs nothing.
constexpr size_t kFSStreamExtraBytes = 206848;

// k + e: the stream bytes one challenge point may read.
template <class Hash>
constexpr size_t fs_stream_budget() {
  return Hash::kDigestSize + kFSStreamExtraBytes;
}

// The challenge stream of one point: cSHAKE256 (XKCP, lib/third_party/xkcp)
// with N = "" and S = kFSXOFCustomization on key || seed, squeezed lazily. Reads
// start at stream byte 0 and are counted; the first k stream bytes are kept
// for the write-back, and head() squeezes any of them not yet read.
class FSXOF {
 public:
  static constexpr size_t kMaxHead = kMaxProtocolDigestSize;

  // cSHAKE256 with N = "" and S = kFSXOFCustomization before any input:
  // the state after the customization block, the same for every stream,
  // computed once per process. Every FSXOF starts from a copy of it.
  static const cSHAKE_Instance &customized() {
    static const cSHAKE_Instance s = [] {
      cSHAKE_Instance x;
      const int ret = cSHAKE256_Initialize(
          &x, 0, nullptr, 0,
          reinterpret_cast<const BitSequence *>(kFSXOFCustomization),
          8 * (sizeof(kFSXOFCustomization) - 1));
      check(ret == 0, "cSHAKE256_Initialize failed");
      return x;
    }();
    return s;
  }

  FSXOF(const uint8_t key[/*n*/], size_t n, const uint8_t seed[/*m*/],
        size_t m, size_t k = 0)
      : FSXOF(customized(), key, n, seed, m, k) {}

  // The stream from the saved customization state CUSTOMIZED (customized()):
  // the same stream as the constructor above.
  FSXOF(const cSHAKE_Instance &customized, const uint8_t key[/*n*/],
        size_t n, const uint8_t seed[/*m*/], size_t m, size_t k = 0)
      : xof_(customized), k_(k), read_(0) {
    check(k <= kMaxHead, "FSXOF: head longer than kMaxHead");
    int ret = cSHAKE256_Update(&xof_, key, 8 * n);
    check(ret == 0, "cSHAKE256_Update failed");
    ret = cSHAKE256_Update(&xof_, seed, 8 * m);
    check(ret == 0, "cSHAKE256_Update failed");
    ret = cSHAKE256_Final(&xof_, nullptr);
    check(ret == 0, "cSHAKE256_Final failed");
  }

  FSXOF(const FSXOF &) = delete;
  FSXOF &operator=(const FSXOF &) = delete;

  void bytes(uint8_t *out, size_t n) {
    squeeze(out, n);
    // keep what falls in the first k bytes
    for (size_t i = 0; i < n && read_ + i < k_; ++i) {
      head_[read_ + i] = out[i];
    }
    read_ += n;
  }

  // The first k stream bytes. Squeezes those not read yet, so call it only
  // when the point is done.
  const uint8_t *head() {
    if (read_ < k_) {
      uint8_t rest[kMaxHead];
      bytes(rest, k_ - read_);
    }
    return head_;
  }

  // Stream bytes read so far.
  size_t read() const { return read_; }

 private:
  void squeeze(uint8_t *out, size_t n) {
    if (n == 0) {
      return;
    }
    int ret = cSHAKE256_Squeeze(&xof_, out, 8 * n);
    check(ret == 0, "cSHAKE256_Squeeze failed");
  }

  cSHAKE_Instance xof_;
  uint8_t head_[kMaxHead];
  size_t k_;
  size_t read_;
};

// Grinding (proof of work) at a challenge point, for any number of bits w in
// [0, kMaxGrindBits]; w = 0 is no grind. A ground point is a challenge
// point whose stream answers both the test and the challenges:
//   1. the prover writes a nonce, the byte string of nb =
//      grind_nonce_bytes(w, k) bytes (the counter j, little-endian), as an
//      ordinary write TAG_BSTR || u64le(nb) || nonce;
//   2. the point that opens after it reads its first grind_test_bytes(w) =
//      ceil(w / 8) stream bytes g, and the test passes iff the first w bits
//      of g are zero (grind_ok: the most significant bit of g[0] first; the
//      last 8 ceil(w / 8) - w bits of g are read and unused);
//   3. the point's challenges are read from the stream bytes after g, as
//      at any point. The point is granted the ceil(w / 8) bytes of g beyond
//      its budget (extend_point_budget), so its challenges may read as much
//      as at a point without a grind.
// The verifier writes the proof's nonce, reads g and rejects when the test
// fails. The honest prover searches j = 0, 1, ..., 2^(8 nb) - 1 and takes
// the least j that passes (BasicTranscript::grind), the same at one thread
// and at many; when none passes it fails, with probability exactly
// (1 - 2^-w)^(2^(8 nb)) per ground point (grind_failure_log2).
constexpr unsigned kMaxGrindBits = 16;

// Tests only: a prover whose ground point takes a nonce that FAILS the test
// and carries on honestly, so that a test can show a verifier rejects such
// a proof on the grind alone. hook() is declared weak and defined nowhere
// in the library: a binary that does not define it (every normal build)
// links it as null and the search is the honest one. A test that defines
// it (gordiehowe_round_target_test.cc) counts the searches in CALLS and
// makes search number FAIL_CALL (counted from 0; -1: none) take the least
// failing counter, and that transcript's ground_searched() (the prover's
// call) then reports a pass. The verifier's ground() reads neither the
// hook nor that flag.
namespace grind_testing {
struct Hook {
  std::atomic<long> calls{0};
  std::atomic<long> fail_call{-1};
};
Hook *hook() __attribute__((weak));
}  // namespace grind_testing

// The stream bytes the test reads: ceil(W / 8).
constexpr size_t grind_test_bytes(unsigned w) { return (size_t(w) + 7) / 8; }

// Whether the first W bits of G are zero, the most significant bit of G[0]
// first. G holds grind_test_bytes(W) bytes.
inline bool grind_ok(const uint8_t g[/*grind_test_bytes(w)*/], unsigned w) {
  for (unsigned i = 0; i < w / 8; ++i)
    if (g[i] != 0) return false;
  const unsigned r = w % 8;
  return r == 0 || (g[w / 8] >> (8 - r)) == 0;
}

// log2 of the probability (1 - 2^-W)^(2^(8 NB)) that the honest search
// over NB nonce bytes fails (exact up to the rounding of log2; exact for
// W = 1, where it is -2^(8 NB)).
inline double grind_failure_log2_at(unsigned w, size_t nb) {
  return std::ldexp(1.0, int(8 * nb)) * std::log2(1 - std::ldexp(1.0, -int(w)));
}

// The nonce width in bytes at W bits for a transcript whose digest is K
// bytes (the completeness rule): the least NB such that a search over all
// 2^(8 NB) nonces fails with probability (1 - 2^-W)^(2^(8 NB)) at most
// 2^-(8 K). 0 at W = 0 (no nonce). At K = 32: 1 byte at W = 1, 2 bytes
// for W = 2..8, 3 for W = 9..16; at K = 48: 2 bytes for W = 1..7, 3 for
// W = 8..15, 4 at W = 16.
inline size_t grind_nonce_bytes(unsigned w, size_t k) {
  if (w == 0) return 0;
  size_t nb = 1;
  while (grind_failure_log2_at(w, nb) > -8.0 * double(k)) ++nb;
  return nb;
}

// log2 of the probability that the honest search fails at a ground point
// of W bits, NB = grind_nonce_bytes(W, K). W = 0 has no search and never
// fails; it returns 0 there (read: no term).
inline double grind_failure_log2(unsigned w, size_t k) {
  if (w == 0) return 0;
  return grind_failure_log2_at(w, grind_nonce_bytes(w, k));
}

// The per-proof seed sigma: k = Hash::kDigestSize bytes the prover draws
// from its RNG for each proof (once per transcript, so once for the two
// halves of a split proof). The transcript writes it right after the label and
// appends it to every challenge XOF input. In a serialized proof sigma is the
// first k bytes, before the first half's commitment root.
template <class Hash = UpstreamHash>
struct BasicProofSeed {
  static constexpr size_t kLength = Hash::kDigestSize;
  uint8_t bytes[kLength];

  static BasicProofSeed draw(RandomEngine &rng) {
    BasicProofSeed s;
    rng.bytes(s.bytes, kLength);
    return s;
  }

  bool operator==(const BasicProofSeed &y) const {
    return std::memcmp(bytes, y.bytes, kLength) == 0;
  }

  void write(std::vector<uint8_t> &buf) const {
    buf.insert(buf.end(), bytes, bytes + kLength);
  }

  // False on underflow.
  bool read(ReadBuffer &buf) {
    if (!buf.have(kLength)) {
      return false;
    }
    buf.next(kLength, bytes);
    return true;
  }
};

// Counters of one transcript. A write is one typed write: its bytes are
// its tag, its length field if any, and its payload. A challenge point is
// counted when it opens; its write-back (1 + 8 + k bytes) is counted when it
// closes. The counters never enter the hash.
struct TranscriptStats {
  size_t writes = 0;          // typed writes
  size_t write_bytes = 0;     // bytes absorbed by typed writes
  size_t writeback_bytes = 0; // bytes absorbed by challenge write-backs
  size_t max_write_bytes = 0; // largest single typed write
  size_t points = 0;          // challenge points opened
  size_t read_bytes = 0;      // stream bytes read by challenges
  size_t max_point_read = 0;  // most stream bytes read at one point
};

// A random engine whose stream has a bound: a transcript's challenge point
// (its stream budget), or a wrapper of one. A sampler by rejection that is
// handed a RandomEngine asks it through stream_bound_exhausted, and stops
// drawing when the bound is passed: the proof is then refused or rejected
// by the party that owns the transcript.
class BoundedStream {
 public:
  virtual ~BoundedStream() = default;
  // Whether the stream has been read past its bound.
  virtual bool stream_exhausted() const = 0;
};
// Whether RNG is a bounded stream read past its bound; false for an engine
// without one.
inline bool stream_bound_exhausted(const RandomEngine &rng) {
  const auto *b = dynamic_cast<const BoundedStream *>(&rng);
  return b != nullptr && b->stream_exhausted();
}

template <class Hash = UpstreamHash>
class BasicTranscript : public RandomEngine, public BoundedStream {
  enum { TAG_BSTR = 0, TAG_FIELD_ELEM = 1, TAG_ARRAY = 2, TAG_CHALLENGE = 3 };

public:
  static constexpr size_t kDigestSize = Hash::kDigestSize;
  // The tag byte opening each typed write, and the write-back's.
  static constexpr uint8_t kTagBstr = TAG_BSTR, kTagFieldElem = TAG_FIELD_ELEM,
                           kTagArray = TAG_ARRAY,
                           kTagChallenge = TAG_CHALLENGE;

  using Seed = BasicProofSeed<Hash>;

  // A transcript must be explicitly initialized so that each instance of
  // the Random oracle is unique: its label, then the proof's seed.
  BasicTranscript(const uint8_t init[], size_t init_len, const Seed &seed,
                  size_t version = 6)
      : sha_(), xof_(), seed_(seed), budget_(fs_stream_budget<Hash>()),
        exhausted_(false), version_(version) {
    write(init, init_len);
    write(seed_.bytes, Seed::kLength);
  }

  // Remove default copy and move implementations.
  BasicTranscript(const BasicTranscript &) = delete;
  BasicTranscript &operator=(const BasicTranscript &) = delete;

  // Explicit copy to avoid accidental passing by value. The copy has the
  // running hash, budget and exhaustion flag; an open challenge point
  // restarts at stream byte 0 in the copy, and its write-back is the same.
  BasicTranscript clone() {
    return BasicTranscript(sha_, seed_, budget_, exhausted_, version_, stats_);
  }

  // The proof's seed.
  const Seed &seed() const { return seed_; }

  // The counters so far (TranscriptStats).
  const TranscriptStats &stats() const { return stats_; }

  // Read bytes from the stream of the current challenge point, opening the
  // point if none is open. Reading past the budget marks the transcript
  // exhausted; the bytes are still stream bytes.
  void bytes(uint8_t buf[/*n*/], size_t n) override {
    if (!xof_) {
      uint8_t key[kDigestSize];
      get(key);
      xof_ = std::make_unique<FSXOF>(key, sizeof(key), seed_.bytes,
                                     Seed::kLength, kDigestSize);
      ++stats_.points;
    }
    xof_->bytes(buf, n);
    stats_.read_bytes += n;
    if (xof_->read() > stats_.max_point_read) {
      stats_.max_point_read = xof_->read();
    }
    if (xof_->read() > budget_ + point_extra_) {
      exhausted_ = true;
    }
  }

  // Whether some challenge point read more than the budget.
  bool exhausted() const { return exhausted_; }
  bool stream_exhausted() const override { return exhausted_; }

  // Whether a challenge point is open: a read since the last write.
  bool point_open() const { return xof_ != nullptr; }

  // Closes the open challenge point, if any, absorbing its write-back, so
  // that get() digests every read so far (a forked branch at its join).
  void close_open_point() { close_point(); }

  // Marks the transcript exhausted when E holds: a forked branch's overrun
  // carried into the transcript it joins.
  void absorb_exhausted(bool e) { exhausted_ = exhausted_ || e; }

  // A branch of this transcript (gordiehowe/transcript_fork.h): closes the
  // open point, if any (its write-back absorbed here), then a copy of the
  // running hash, seed, budget, exhaustion flag and version with no point
  // open, whose first item is the byte string LABEL.
  std::unique_ptr<BasicTranscript> fork(const uint8_t label[/*n*/],
                                        size_t n) {
    close_point();
    std::unique_ptr<BasicTranscript> b(new BasicTranscript(
        sha_, seed_, budget_, exhausted_, version_, stats_));
    b->write(label, n);
    return b;
  }

  // Grants the open challenge point, or the next one to open, BYTES of
  // stream beyond the budget, until it closes. A point that draws one
  // challenge per row of a linear combination grants itself a size per
  // row (extend_point_budget_for), so the rows' number is not bounded by
  // the budget; Ligero's quadratic test grants its own draws the same way
  // (ligero_transcript.h). Prover and verifier grant the same, so the
  // challenges and the transcript do not change.
  void extend_point_budget(size_t bytes) { point_extra_ += bytes; }
  // The bytes granted so far to the open challenge point, or to the next one
  // to open (extend_point_budget).
  size_t point_grant() const { return point_extra_; }
  // The grant for N field elements of FIELD: four times their bytes, which
  // covers their rejection sampling (each attempt accepts with probability
  // at least 1/2) beyond the budget's own margin.
  template <class Field>
  void extend_point_budget_for(size_t n, const Field &) {
    extend_point_budget(4 * n * Field::kBytes);
  }

  // A test seam: the stream budget of challenge points opened from now on.
  void set_stream_budget(size_t budget) { budget_ = budget; }

  // The ground point of W bits (kMaxGrindBits above): writes NONCE, the
  // proof's grind_nonce_bytes(W, k) bytes, opens the next challenge point,
  // grants it the test bytes and reads them. Whether the test passes; the
  // point's challenges follow on the same stream. Nothing at W = 0.
  bool ground(const uint8_t nonce[/*grind_nonce_bytes(w, k)*/], unsigned w) {
    check(w <= kMaxGrindBits, "ground: w above kMaxGrindBits");
    if (w == 0) return true;
    write(nonce, grind_nonce_bytes(w, kDigestSize));
    const size_t gb = grind_test_bytes(w);
    extend_point_budget(gb);
    uint8_t g[grind_test_bytes(kMaxGrindBits)];
    bytes(g, gb);
    return grind_ok(g, w);
  }

  // The prover's ground(): the nonce its search (grind) returned, at the
  // same point. Whether the test passes, or the search was a test's failing
  // one (grind_testing), which only grind() sets and only this reads; the
  // verifier calls ground() and never reads it.
  bool ground_searched(const uint8_t nonce[/*grind_nonce_bytes(w, k)*/],
                       unsigned w) {
    const bool ok = ground(nonce, w);
    const bool failed_on_request = test_failed_search_;
    test_failed_search_ = false;
    return ok || failed_on_request;
  }

  // The honest search for the ground point of W bits on this transcript:
  // the least counter j in [0, 2^(8 nb)), nb = grind_nonce_bytes(W, k),
  // whose nonce (j in nb bytes, little-endian) passes ground(), as those nb
  // bytes; none when no counter passes. It changes nothing in the
  // transcript but closing an open point (whose write-back the nonce's
  // write absorbs first). The running hash with the nonce write's tag and
  // length, and the stream's customization state (FSXOF::customized), are
  // saved once; an attempt absorbs the nonce, finalizes the key and runs
  // the stream on key || seed for the test bytes (one Keccak-f). With a
  // runner on the calling thread (util/parallel.h: the prover's pool) the
  // attempts run in blocks of fixed chunks; the result is the least passing
  // j either way. The search reads only the transcript's public data.
  std::optional<std::vector<uint8_t>> grind(unsigned w) {
    check(w <= kMaxGrindBits, "grind: w above kMaxGrindBits");
    if (w == 0) return std::vector<uint8_t>{};
    close_point();
    const size_t nb = grind_nonce_bytes(w, kDigestSize);
    check(nb <= 8, "grind: a nonce wider than the counter");
    const size_t gb = grind_test_bytes(w);
    Hash mid;
    mid.CopyState(sha_);
    {
      uint8_t hdr[9];
      hdr[0] = static_cast<uint8_t>(TAG_BSTR);
      u64_to_le(hdr + 1, nb);
      mid.Update(hdr, sizeof(hdr));
    }
    const cSHAKE_Instance &cust = FSXOF::customized();
    const uint8_t *seed = seed_.bytes;
    auto nonce_of = [nb](uint64_t j, uint8_t *out) {
      for (size_t i = 0; i < nb; ++i) out[i] = static_cast<uint8_t>(j >> (8 * i));
    };
    auto attempt = [&](uint64_t j) {
      uint8_t nonce[8];
      nonce_of(j, nonce);
      Hash h;
      h.CopyState(mid);
      h.Update(nonce, nb);
      uint8_t key[kDigestSize];
      h.DigestData(key);
      FSXOF x(cust, key, kDigestSize, seed, Seed::kLength);
      uint8_t g[grind_test_bytes(kMaxGrindBits)];
      x.bytes(g, gb);
      return grind_ok(g, w);
    };
    const uint64_t count = nb >= 8 ? UINT64_MAX : (uint64_t{1} << (8 * nb));
    std::optional<uint64_t> found;
    // A test's failing search (grind_testing::hook, null in every normal
    // build): the least counter that fails.
    if (grind_testing::hook != nullptr) {
      grind_testing::Hook *h = grind_testing::hook();
      if (h != nullptr && h->calls.fetch_add(1) == h->fail_call.load()) {
        uint64_t j = 0;
        while (attempt(j)) ++j;
        std::vector<uint8_t> out(nb);
        nonce_of(j, out.data());
        test_failed_search_ = true;
        return out;
      }
    }
    if (parallel::current == nullptr) {
      for (uint64_t j = 0; j < count; ++j)
        if (attempt(j)) {
          found = j;
          break;
        }
    } else {
      // Blocks of kChunks chunks of GRAIN counters, in order. In a block
      // every chunk scans its counters up to the least pass found so far,
      // so the block's result is its least passing counter.
      const uint64_t grain =
          std::max<uint64_t>(16, (uint64_t{1} << w) / parallel::kChunks);
      const uint64_t block = grain * parallel::kChunks;
      for (uint64_t base = 0; base < count && !found; base += block) {
        const uint64_t n = std::min(block, count - base);
        std::atomic<uint64_t> best{UINT64_MAX};
        parallel::for_chunks(size_t(n), size_t(grain), [&](size_t b, size_t e) {
          for (uint64_t j = base + b; j < base + e; ++j) {
            if (j > best.load(std::memory_order_relaxed)) return;
            if (!attempt(j)) continue;
            uint64_t cur = best.load(std::memory_order_relaxed);
            while (j < cur && !best.compare_exchange_weak(
                                  cur, j, std::memory_order_relaxed)) {
            }
            return;
          }
        });
        if (best.load() != UINT64_MAX) found = best.load();
        if (count - base <= block) break;
      }
    }
    if (!found) return std::nullopt;
    std::vector<uint8_t> out(nb);
    nonce_of(*found, out.data());
    return out;
  }

  // Snapshot the hash of the transcript so far. While a challenge point is
  // open this is the point's key: the write-back is absorbed only when the
  // point closes.
  void get(uint8_t key[/*Hash::kDigestSize*/]) {

    // fork the state because we will finalize it
    Hash tmp_hash;
    tmp_hash.CopyState(sha_);
    tmp_hash.DigestData(key);
  }

  // Typed write operations.  We tag byte-array(n), field-element, and
  // array-of-field-element(n).
  //
  // We make a few arbitrary choices that make no real difference.
  // All lengths are 64-bit.  We distinguish a field element from
  // an array of one field element, which is kind of arbitrary.

  // byte string
  void write(const uint8_t data[/*n*/], size_t n) {
    tag(TAG_BSTR);
    length(n);

    write_untyped(data, n);
    count_write(1 + 8 + n);
  }

  // N zero bytes. RECORD, when set, receives the run of the N zeros
  // (ZeroRunRecord): with a SHA-256 transcript, the run and the digest
  // right after it; nothing otherwise. The transcript is the same either
  // way.
  void write0(size_t n, ZeroRunRecord *record = nullptr) {
    tag(TAG_BSTR);
    length(n);
    if constexpr (requires { sha_.zero_run(n); }) {
      if (record != nullptr) record->run = sha_.zero_run(n);
    }

    count_write(1 + 8 + n);
    uint8_t data[32] = {};
    for (; n > 32; n -= 32) {
      write_untyped(data, 32);
    }
    write_untyped(data, n);
    if constexpr (requires { sha_.zero_run(n); }) {
      static_assert(Hash::kDigestSize == sizeof(SHA256ZeroRun::State));
      if (record != nullptr && record->run.has_value())
        get(record->digest.data());
    }
  }

  // one field element
  template <class Field>
  void write(const typename Field::Elt &e, const Field &F) {
    tag(TAG_FIELD_ELEM);

    write_untyped(e, F);
    count_write(1 + Field::kBytes);
  }

  // Only for explicit pending aggregate obligations. Ordinary verification
  // never resumes the hash from a prover-supplied chaining state.
  template <class Field>
  void write_segment(const typename Field::Elt* e, size_t n, const Field& f,
                     SHA256Segment* segment) {
    if (!segment) return write(e, 1, n, f);
    if constexpr (std::is_same_v<Hash, SHA256>) {
      tag(TAG_ARRAY);
      length(n);
      std::vector<uint8_t> data(n * Field::kBytes);
      for (size_t i = 0; i < n; ++i) f.to_bytes_field(data.data() + i * Field::kBytes, e[i]);
      if (!sha_.absorb_segment(*segment, data)) exhausted_ = true;
      count_write(1 + 8 + data.size());
    } else {
      exhausted_ = true;
    }
  }

  // array of field elements
  template <class Field>
  void write(const typename Field::Elt e[/*n*/], size_t ince, size_t n,
             const Field &F) {
    tag(TAG_ARRAY);
    length(n);

    for (size_t i = 0; i < n; ++i) {
      write_untyped(e[i * ince], F);
    }
    count_write(1 + 8 + n * Field::kBytes);
  }

private:
  template<class Field> friend class SingleHand;

  // Only the detached working copy in replay_issued reads supplied keys.
  // The parent consumes one checked-length segment after that replay.
  void pending_point(const SHA256Segment::State& key) {
    point_extra_ = 0;
    xof_ = std::make_unique<FSXOF>(key.data(), key.size(), seed_.bytes,
                                   Seed::kLength, kDigestSize);
  }

  bool pending_segment(SHA256Segment& segment, std::span<const uint8_t> payload) {
    return !xof_ && sha_.absorb_segment(segment, payload);
  }

  explicit BasicTranscript(const Hash &sha, const Seed &seed, size_t budget,
                           bool exhausted, size_t version,
                           const TranscriptStats &stats)
      : sha_(), seed_(seed), budget_(budget), exhausted_(exhausted),
        version_(version), stats_(stats) {
    sha_.CopyState(sha);
  }

  void count_write(size_t n) {
    ++stats_.writes;
    stats_.write_bytes += n;
    if (n > stats_.max_write_bytes) {
      stats_.max_write_bytes = n;
    }
  }

  // Output a 1-byte tag
  void tag(size_t t) {
    uint8_t d = static_cast<uint8_t>(t);
    write_untyped(&d, 1);
  }

  // Output a 8-byte length.  We pass the length
  // as size_t, but we always write it as uint64_t
  void length(size_t x) {
    uint8_t a[8];
    u64_to_le(a, x);
    write_untyped(a, 8);
  }

  // Close the open challenge point, if any: absorb its write-back
  //     TAG_CHALLENGE || u64le(k) || the first k bytes of its stream.
  void close_point() {
    if (!xof_) {
      return;
    }
    uint8_t hdr[9];
    hdr[0] = static_cast<uint8_t>(TAG_CHALLENGE);
    u64_to_le(hdr + 1, kDigestSize);
    sha_.Update(hdr, sizeof(hdr));
    sha_.Update(xof_->head(), kDigestSize);
    stats_.writeback_bytes += sizeof(hdr) + kDigestSize;
    xof_.reset();
    point_extra_ = 0;
  }

  void write_untyped(const uint8_t data[/*n*/], size_t n) {
    close_point();
    sha_.Update(data, n);
  }

  template <class Field>
  void write_untyped(const typename Field::Elt &e, const Field &F) {
    uint8_t buf[Field::kBytes];
    F.to_bytes_field(buf, e);
    write_untyped(buf, sizeof(buf));
  }

  Hash sha_;
  std::unique_ptr<FSXOF> xof_;
  Seed seed_;
  size_t budget_;
  size_t point_extra_ = 0;  // extend_point_budget's grant to the point
  // A test's failing search took this transcript's nonce (grind_testing).
  bool test_failed_search_ = false;
  bool exhausted_;
  const size_t version_; // version 4+ fixes the TAG_ARRAY typo.
  TranscriptStats stats_;
};

using ProofSeed = BasicProofSeed<>;
using Transcript = BasicTranscript<>;
} // namespace proofs

#endif // PRIVACY_PROOFS_ZK_LIB_RANDOM_TRANSCRIPT_H_
