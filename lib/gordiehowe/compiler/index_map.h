// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_INDEX_MAP_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_INDEX_MAP_H_

// Functions from 0 .. n-1 to indices, held by run: a run's entries advance
// by one step, so a table a relation repeats is a few runs whatever its
// length. An index map (IndexMap) gives 32-bit indices; a source map
// (SourceMap) gives coordinates of values, a wiring's sources.
//
// A map whose runs would take more bytes than its entries holds the entries
// instead. Its bytes in a runtime file are those of its arrays in memory.

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <optional>
#include <type_traits>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/raw_bytes.h"
#include "util/panic.h"

namespace proofs::gordiehowe::compiler {

// Entry i of a run is START + (i - AT) * STEP, up to the next run's AT. A
// START of kNoIndex gives no index, for every entry of the run (STEP 0).
struct Run {
  uint32_t at, start;
  int32_t step;
  bool operator==(const Run &) const = default;
};
// The same for coordinates of value VALUE; a VALUE of kNoIndex gives zeros
// (START and STEP 0).
struct SourceRun {
  uint32_t at, value, start;
  int32_t step;
  bool operator==(const SourceRun &) const = default;
};
inline constexpr uint32_t kNoIndex = UINT32_MAX;

// A coordinate of a value, or a zero.
struct Source {
  uint32_t value, at;
  bool zero() const { return value == kNoIndex; }
  bool operator==(const Source &) const = default;
};

namespace run_map {
// What RunMap reads of its entries, per kind: whether E is none, E moved by
// D, and the distance from A to B when a run may hold both.
struct IndexRuns {
  using Entry = uint32_t;
  using RunOf = Run;
  static constexpr Entry kNone = kNoIndex;
  static bool none(Entry e) { return e == kNoIndex; }
  static uint32_t index(Entry e) { return e; }
  static Entry moved(Entry e, int64_t d) { return uint32_t(int64_t(e) + d); }
  static bool same(Entry, Entry) { return true; }
  static RunOf run(uint32_t at, Entry e, int32_t step) { return {at, e, step}; }
  static Entry start(const RunOf &r) { return r.start; }
};
struct SourceRuns {
  using Entry = Source;
  using RunOf = SourceRun;
  static constexpr Entry kNone = {kNoIndex, 0};
  static bool none(Entry e) { return e.zero(); }
  static uint32_t index(Entry e) { return e.at; }
  static Entry moved(Entry e, int64_t d) {
    return {e.value, uint32_t(int64_t(e.at) + d)};
  }
  static bool same(Entry a, Entry b) { return a.value == b.value; }
  static RunOf run(uint32_t at, Entry e, int32_t step) {
    return {at, e.value, e.at, step};
  }
  static Entry start(const RunOf &r) { return {r.value, r.start}; }
};
}  // namespace run_map

template <class K>
class RunMap {
 public:
  using Entry = typename K::Entry;
  using RunOf = typename K::RunOf;
  static constexpr Entry kNone = K::kNone;
  static_assert(std::endian::native == std::endian::little,
                "a map's bytes are its arrays in memory, little-endian");

  RunMap() = default;
  // The map of ENTRIES, in the smaller form.
  static RunMap of(std::vector<Entry> entries) {
    RunMap m;
    m.n_ = entries.size();
    check(m.n_ < kNoIndex, "an index map of 2^32 - 1 entries or more");
    const size_t limit = m.n_ * sizeof(Entry) / sizeof(RunOf);
    for (size_t i = 0; i < m.n_;) {
      if (m.runs_.size() == limit) {
        m.runs_ = {};
        m.list_ = std::move(entries);
        m.list_.shrink_to_fit();
        return m;
      }
      const Entry e = entries[i];
      size_t end = i + 1;
      int32_t step = 0;
      if (end < m.n_ && distance(e, entries[end], &step))
        while (end < m.n_ && follows(e, int64_t(end - i) * step, entries[end]))
          ++end;
      m.runs_.push_back(K::run(uint32_t(i), e, step));
      i = end;
    }
    m.runs_.shrink_to_fit();
    return m;
  }
  // Appends N entries E, E + STEP, ... to a map built by run, in the last
  // run when they continue it.
  void push(Entry e, size_t n, int32_t step) {
    check(list_.empty(), "a run appended to a listed map");
    if (n == 0) return;
    check(n < kNoIndex - n_, "an index map of 2^32 - 1 entries or more");
    if (K::none(e)) step = 0;
    if (runs_.empty() || runs_.back().step != step ||
        !follows(K::start(runs_.back()),
                 int64_t(n_ - runs_.back().at) * step, e))
      runs_.push_back(K::run(uint32_t(n_), e, step));
    n_ += n;
  }
  // Appends N entries E, E + STEP, .... However a map's entries are appended,
  // its runs are the ones of() finds in them: each run extended while the
  // next entry continues it.
  void append(Entry e, size_t n, int32_t step) {
    check(list_.empty(), "a run appended to a listed map");
    check(n < kNoIndex - n_, "an index map of 2^32 - 1 entries or more");
    if (K::none(e)) step = 0;
    while (n != 0) {
      if (runs_.empty() || !joins(e)) {
        runs_.push_back(K::run(uint32_t(n_), e, n == 1 ? 0 : step));
        n_ += n;
        return;
      }
      if (runs_.back().step == step) {
        n_ += n;
        return;
      }
      ++n_;
      --n;
      if (n != 0) e = K::moved(e, step);
    }
  }
  // A map built by append in the smaller form, as of() gives it.
  RunMap compact() const {
    if (runs_.size() <= n_ * sizeof(Entry) / sizeof(RunOf)) return *this;
    RunMap m;
    m.n_ = n_;
    m.list_ = entries();
    return m;
  }

  size_t size() const { return n_; }
  bool empty() const { return n_ == 0; }
  // The runs, empty for a listed map, and the runs or entries it stores.
  const std::vector<RunOf> &runs() const { return runs_; }
  bool listed() const { return !list_.empty(); }
  size_t stored() const { return listed() ? list_.size() : runs_.size(); }
  bool operator==(const RunMap &) const = default;

  // Entry I, by a binary search over the runs. A loop over the entries
  // takes them by run (each).
  Entry operator[](size_t i) const {
    check(i < n_, "an entry of an index map");
    if (listed()) return list_[i];
    const RunOf &r = runs_[run_of(i)];
    return K::moved(K::start(r), int64_t(i - r.at) * r.step);
  }

  // The entries as a list.
  std::vector<Entry> entries() const {
    std::vector<Entry> out;
    out.reserve(n_);
    each([&](size_t, Entry e, size_t n, int32_t step) {
      for (size_t k = 0; k < n; ++k)
        out.push_back(K::moved(e, int64_t(k) * step));
    });
    return out;
  }
  // FN(i, e, n, step) for the runs of the entries B <= i < E in order:
  // entries i .. i + n - 1 are e, e + step, ....
  template <class Fn>
  void each(size_t b, size_t e, Fn &&fn) const {
    if (b >= e) return;
    check(e <= n_, "a range of an index map");
    if (listed()) {
      for (size_t i = b; i < e; ++i) fn(i, list_[i], size_t(1), int32_t(0));
      return;
    }
    for (size_t r = run_of(b); b < e; ++r) {
      const size_t end = std::min(e, end_of(r));
      const RunOf &u = runs_[r];
      fn(b, K::moved(K::start(u), int64_t(b - u.at) * u.step), end - b, u.step);
      b = end;
    }
  }
  template <class Fn>
  void each(Fn &&fn) const {
    each(0, n_, fn);
  }
  // FN(e, n, step) for the N entries at B, B + STEP, ... in order, by runs:
  // n of them are e, e + step, ....
  template <class Fn>
  void each_step(size_t b, size_t n, int32_t step, Fn &&fn) const {
    while (n != 0) {
      check(b < n_, "an entry of an index map");
      if (listed()) {
        fn(list_[b], size_t(1), int32_t(0));
        b += size_t(ptrdiff_t(step));
        --n;
        continue;
      }
      const size_t r = run_of(b);
      const RunOf &u = runs_[r];
      size_t m = n;
      if (step > 0)
        m = std::min(n, (end_of(r) - 1 - b) / size_t(step) + 1);
      else if (step < 0)
        m = std::min(n, (b - u.at) / size_t(-int64_t(step)) + 1);
      fn(K::moved(K::start(u), int64_t(b - u.at) * u.step), m,
         m == 1 ? 0 : int32_t(int64_t(step) * u.step));
      b += m * size_t(ptrdiff_t(step));
      n -= m;
    }
  }
  // Whether OK(e, hi) holds for each run, whose largest index is HI and
  // whose other entries have E's value. Runs of kNone are not asked.
  template <class Fn>
  bool all_runs(Fn &&ok) const {
    bool all = true;
    each([&](size_t, Entry e, size_t n, int32_t step) {
      if (all && !K::none(e))
        all = ok(e, std::max(K::index(e),
                             K::index(K::moved(e, int64_t(n - 1) * step))));
    });
    return all;
  }

  // The map's bytes: its length, whether it is listed, its stored count,
  // then its array.
  std::vector<uint8_t> bytes() const {
    const uint32_t head[3] = {uint32_t(n_), listed() ? 1u : 0u,
                              uint32_t(stored())};
    const size_t body = listed() ? list_.size() * sizeof(Entry)
                                 : runs_.size() * sizeof(RunOf);
    std::vector<uint8_t> out;
    out.reserve(sizeof(head) + body);
    put_raw(out, head, 3);
    if (listed())
      put_raw(out, list_.data(), list_.size());
    else
      put_raw(out, runs_.data(), runs_.size());
    return out;
  }
  // The map of BYTES, or none when they are not one: every run is nonempty
  // and its indices fit 32 bits. What the indices refer to is the reader's
  // to check (all_runs).
  static std::optional<RunMap> of_bytes(const uint8_t *p, size_t size) {
    uint32_t head[3];
    if (size < sizeof(head)) return std::nullopt;
    get_raw(p, head, 3);
    const auto [n, form, stored] = head;
    if (n == kNoIndex || form > 1) return std::nullopt;
    RunMap m;
    m.n_ = n;
    p += sizeof(head);
    size -= sizeof(head);
    const bool read = form == 1 ? n > 0 && stored == n && take(p, size, stored, m.list_)
                                : take(p, size, stored, m.runs_);
    if (!read || !m.well_formed()) return std::nullopt;
    return m;
  }
  static std::optional<RunMap> of_bytes(const std::vector<uint8_t> &b) {
    return of_bytes(b.data(), b.size());
  }
  // The runtime file's fields (state_io.h).
  template <class A>
  void fields(A &a) {
    std::vector<uint8_t> b;
    if (!a.reading()) b = bytes();
    a(b);
    if (!a.reading()) return;
    auto m = of_bytes(b);
    if (m)
      *this = std::move(*m);
    else
      a.reader()->fail();
  }

 private:
  template <class T>
  static bool take(const uint8_t *p, size_t size, size_t n, std::vector<T> &v) {
    if (size != n * sizeof(T)) return false;
    v.resize(n);
    get_raw(p, v.data(), n);
    return true;
  }
  // Whether E continues the last run, whose step it sets when the run has
  // one entry.
  bool joins(Entry e) {
    RunOf &r = runs_.back();
    const Entry start = K::start(r);
    const size_t len = n_ - r.at;
    return len == 1 ? distance(start, e, &r.step)
                    : follows(start, int64_t(len) * r.step, e);
  }
  // The step from A to B, two entries of one run.
  static bool distance(Entry a, Entry b, int32_t *step) {
    if (K::none(a) || K::none(b)) return K::none(a) && K::none(b);
    const int64_t d = int64_t(K::index(b)) - int64_t(K::index(a));
    if (!K::same(a, b) || d != int64_t(int32_t(d))) return false;
    *step = int32_t(d);
    return true;
  }
  // Whether E is the entry at distance D from START.
  static bool follows(Entry start, int64_t d, Entry e) {
    if (K::none(start) || K::none(e)) return K::none(start) && K::none(e);
    return K::same(start, e) &&
           int64_t(K::index(start)) + d == int64_t(K::index(e));
  }
  size_t end_of(size_t r) const {
    return r + 1 < runs_.size() ? runs_[r + 1].at : n_;
  }
  size_t run_of(size_t i) const {
    const auto it =
        std::upper_bound(runs_.begin(), runs_.end(), i,
                         [](size_t x, const RunOf &r) { return x < r.at; });
    return size_t(it - runs_.begin()) - 1;
  }
  bool well_formed() const {
    if (listed())
      return std::all_of(list_.begin(), list_.end(), [](Entry e) {
        return K::none(e) ? e == K::kNone : K::index(e) != kNoIndex;
      });
    if (runs_.empty()) return n_ == 0;
    if (runs_[0].at != 0) return false;
    for (size_t r = 0; r < runs_.size(); ++r) {
      const Entry e = K::start(runs_[r]);
      if (end_of(r) <= runs_[r].at) return false;
      if (K::none(e)) {
        if (!(e == K::kNone) || runs_[r].step != 0) return false;
        continue;
      }
      const int64_t last = int64_t(K::index(e)) +
                           int64_t(end_of(r) - runs_[r].at - 1) * runs_[r].step;
      if (K::index(e) == kNoIndex || last < 0 || last >= int64_t(kNoIndex))
        return false;
    }
    return true;
  }

  // One of the two is empty.
  std::vector<RunOf> runs_;
  std::vector<Entry> list_;
  size_t n_ = 0;
};

using IndexMap = RunMap<run_map::IndexRuns>;
using SourceMap = RunMap<run_map::SourceRuns>;

// Appends the positions AT, AT + 1, ..., AT + N - 1 to M, or N times none
// for an AT of kNoIndex.
inline void push_positions(IndexMap &m, size_t at, size_t n = 1) {
  check(at == kNoIndex || at + n <= kNoIndex, "a position past 2^32 - 1");
  m.push(uint32_t(at), n, 1);
}

// Entries FIRST .. FIRST + N - 1 of an index map whose runs are consecutive
// positions (push_positions), as a domain's layout (tree_zk.h) places its
// circuit inputs and a region's words. The map outlives what reads it. The
// walks over positions (each_in, meets, within, nondecreasing, cuts) take a
// range without a kNoIndex.
class Positions {
 public:
  Positions(const IndexMap &l)  // NOLINT(runtime/explicit)
      : list_(&l), n_(l.size()) {}
  Positions(const IndexMap &l, size_t first, size_t last)
      : list_(&l), first_(first), n_(last - first) {
    check(first <= last && last <= l.size(), "a range of L positions");
  }
  size_t size() const { return n_; }
  bool empty() const { return n_ == 0; }
  size_t operator[](size_t y) const { return (*list_)[first_ + y]; }
  // The same range of the same list.
  bool operator==(const Positions &o) const = default;

  // FN(y, at, n) for the runs of the entries B <= y < E in order: entries y
  // .. y + n - 1 are AT .. AT + n - 1, or all kNoIndex when AT is.
  template <class Fn>
  void each(size_t b, size_t e, Fn &&fn) const {
    list_->each(first_ + b, first_ + e,
                [&](size_t y, uint32_t at, size_t n, int32_t step) {
                  check(step == 1 || n == 1 || at == kNoIndex,
                        "a run of consecutive positions");
                  fn(y - first_, size_t(at), n);
                });
  }
  template <class Fn>
  void each(Fn &&fn) const {
    each(0, n_, fn);
  }
  // The same for the entries at positions LO <= pos < HI.
  template <class Fn>
  void each_in(size_t lo, size_t hi, Fn &&fn) const {
    each([&](size_t y, size_t at, size_t n) {
      const size_t b = std::max(at, lo), e = std::min(at + n, hi);
      if (b < e) fn(y + (b - at), b, e - b);
    });
  }
  // Whether an entry lies at a position LO <= pos < HI.
  bool meets(size_t lo, size_t hi) const {
    bool any = false;
    each_in(lo, hi, [&](size_t, size_t, size_t) { any = true; });
    return any;
  }
  // Whether every entry does.
  bool within(size_t lo, size_t hi) const {
    bool all = true;
    each([&](size_t, size_t at, size_t n) {
      all = all && lo <= at && at + n <= hi;
    });
    return all;
  }
  // Whether no entry is below the one before it.
  bool nondecreasing() const {
    bool ok = true;
    size_t last = 0;
    each([&](size_t, size_t at, size_t n) {
      ok = ok && last <= at;
      last = at + n - 1;
    });
    return ok;
  }
  // Positions c_0 <= ... <= c_NQ such that every entry lies in one range
  // [c_q, c_{q+1}), each range holding about size() / NQ entries (a position
  // stays whole).
  std::vector<size_t> cuts(size_t nq) const {
    check(n_ > 0 && nq > 0, "the cuts of a position list");
    // (position, 1 at a run's start, -1 after its end).
    std::vector<std::pair<size_t, int>> ends;
    each([&](size_t, size_t at, size_t n) {
      ends.push_back({at, 1});
      ends.push_back({at + n, -1});
    });
    std::sort(ends.begin(), ends.end());
    std::vector<size_t> cut = {ends.front().first};
    size_t seen = 0, depth = 0, pos = ends.front().first;
    for (const auto &[p, step] : ends) {
      // DEPTH entries lie at each position of [pos, p).
      while (depth > 0 && cut.size() < nq) {
        const size_t want = (cut.size() * n_ + nq - 1) / nq;
        const size_t k = want > seen ? (want - seen + depth - 1) / depth : 0;
        if (k > p - pos) break;
        cut.push_back(pos + k);
      }
      seen += depth * (p - pos);
      pos = p;
      depth += size_t(step);
    }
    cut.resize(nq, pos);
    cut.push_back(pos);
    return cut;
  }

 private:
  const IndexMap *list_;
  size_t first_ = 0, n_ = 0;
};

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_INDEX_MAP_H_
