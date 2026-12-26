// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_CHUNKED_LIST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_CHUNKED_LIST_H_

// A list that grows at its end and whose elements never move: they lie in
// chunks of kChunk elements, so a reference to one stays valid as the list
// grows, and growth neither copies the elements nor reserves room for twice
// their number. The elements are not contiguous.

#include <cstddef>
#include <iterator>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <vector>

namespace proofs::gordiehowe::compiler {

template <class T>
class ChunkedList {
 public:
  static constexpr size_t kChunk = 256;

  template <bool Const>
  class Iterator {
   public:
    using List = std::conditional_t<Const, const ChunkedList, ChunkedList>;
    using iterator_category = std::forward_iterator_tag;
    using value_type = T;
    using difference_type = ptrdiff_t;
    using reference = std::conditional_t<Const, const T &, T &>;
    using pointer = std::conditional_t<Const, const T *, T *>;
    Iterator() = default;
    Iterator(List *l, size_t i) : l_(l), i_(i) {}
    reference operator*() const { return (*l_)[i_]; }
    pointer operator->() const { return &(*l_)[i_]; }
    Iterator &operator++() {
      ++i_;
      return *this;
    }
    Iterator operator++(int) {
      Iterator x = *this;
      ++i_;
      return x;
    }
    bool operator==(const Iterator &) const = default;

   private:
    List *l_ = nullptr;
    size_t i_ = 0;
  };

  ChunkedList() = default;
  ChunkedList(const ChunkedList &o) {
    for (const T &x : o) push_back(x);
  }
  ChunkedList(ChunkedList &&o) noexcept
      : chunks_(std::exchange(o.chunks_, {})), size_(std::exchange(o.size_, 0)) {}
  ChunkedList &operator=(ChunkedList o) noexcept {
    chunks_.swap(o.chunks_);
    std::swap(size_, o.size_);
    return *this;
  }

  size_t size() const { return size_; }
  bool empty() const { return size_ == 0; }
  T &operator[](size_t i) { return chunks_[i / kChunk][i % kChunk]; }
  const T &operator[](size_t i) const { return chunks_[i / kChunk][i % kChunk]; }
  T &at(size_t i) {
    check(i);
    return (*this)[i];
  }
  const T &at(size_t i) const {
    check(i);
    return (*this)[i];
  }

  template <class... A>
  T &emplace_back(A &&...a) {
    if (size_ % kChunk == 0) {
      // Room for the whole chunk at once: its vector never reallocates.
      chunks_.emplace_back();
      chunks_.back().reserve(kChunk);
    }
    T &x = chunks_.back().emplace_back(std::forward<A>(a)...);
    ++size_;
    return x;
  }
  void push_back(const T &x) { emplace_back(x); }
  void push_back(T &&x) { emplace_back(std::move(x)); }
  void clear() {
    chunks_.clear();
    size_ = 0;
  }
  // Appends default elements up to N in all.
  void grow(size_t n) {
    while (size_ < n) emplace_back();
  }

  Iterator<false> begin() { return {this, 0}; }
  Iterator<false> end() { return {this, size_}; }
  Iterator<true> begin() const { return {this, 0}; }
  Iterator<true> end() const { return {this, size_}; }

 private:
  void check(size_t i) const {
    if (i >= size_) throw std::out_of_range("ChunkedList: past its end");
  }
  std::vector<std::vector<T>> chunks_;
  size_t size_ = 0;
};

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_CHUNKED_LIST_H_
