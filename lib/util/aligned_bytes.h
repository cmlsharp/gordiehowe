// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// An owned block of bytes whose start is 64-byte aligned and whose
// allocation is a whole number of 64-byte lines, zero-filled when made
// unless the caller asks for it unfilled (for_overwrite).
// Arrays stored at 64-byte aligned offsets of a block are read in place
// as the in-memory arrays they hold (sumcheck/single_hand.h's index, which
// a runtime file stores).

#ifndef PRIVACY_PROOFS_ZK_LIB_UTIL_ALIGNED_BYTES_H_
#define PRIVACY_PROOFS_ZK_LIB_UTIL_ALIGNED_BYTES_H_

#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <new>
#include <utility>
#include <vector>

namespace proofs {

class AlignedBytes {
 public:
  static constexpr size_t kAlign = 64;
  // N rounded up to a whole number of lines.
  static constexpr size_t round_up(size_t n) {
    return (n + kAlign - 1) / kAlign * kAlign;
  }

  AlignedBytes() = default;
  explicit AlignedBytes(size_t n) : AlignedBytes(for_overwrite(n)) {
    if (n != 0) std::memset(p_.get(), 0, round_up(n));
  }
  // N bytes as the allocation made them: the caller writes every one of
  // them, or uses none.
  static AlignedBytes for_overwrite(size_t n) {
    AlignedBytes b;
    if (n == 0) return b;
    void *q = std::aligned_alloc(kAlign, round_up(n));
    if (q == nullptr) throw std::bad_alloc();
    b.p_.reset(static_cast<uint8_t *>(q));
    b.n_ = n;
    return b;
  }

  AlignedBytes(AlignedBytes &&o) noexcept
      : p_(std::move(o.p_)), n_(std::exchange(o.n_, 0)) {}
  AlignedBytes &operator=(AlignedBytes &&o) noexcept {
    p_ = std::move(o.p_);
    n_ = std::exchange(o.n_, 0);
    return *this;
  }

  uint8_t *data() { return p_.get(); }
  const uint8_t *data() const { return p_.get(); }
  size_t size() const { return n_; }
  bool empty() const { return n_ == 0; }
  std::vector<uint8_t> copy() const {
    return std::vector<uint8_t>(data(), data() + n_);
  }

 private:
  struct Free {
    void operator()(uint8_t *q) const { std::free(q); }
  };
  std::unique_ptr<uint8_t, Free> p_;
  size_t n_ = 0;
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_UTIL_ALIGNED_BYTES_H_
