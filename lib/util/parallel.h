// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Data parallelism inside the proof system's kernels (research branch
// intra-domain-par). A kernel splits its index range into chunks and runs
// them through the calling thread's runner when it has one (GordieHowe's
// multi-threaded mode installs its fork-join pool, gordiehowe/threads.h);
// the chunk boundaries depend only on the range and the grain, never on the
// thread count. Without a runner a kernel runs as one chunk on the calling
// thread. Each chunk writes only its own outputs; a reduction keeps one
// partial per chunk and combines them in chunk order. Field sums are exact,
// so a kernel's results are the same bytes in both modes and for any number
// of threads.

#ifndef PRIVACY_PROOFS_ZK_LIB_UTIL_PARALLEL_H_
#define PRIVACY_PROOFS_ZK_LIB_UTIL_PARALLEL_H_

#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <memory>
#include <mutex>
#include <new>
#include <type_traits>
#include <utility>
#include <vector>

#if defined(__linux__)
#include <sys/mman.h>
#endif

namespace proofs::parallel {

// Runs FN(I) for I in [0, N), possibly concurrently, returning when all
// have finished (rethrowing the first exception in index order).
class Runner {
 public:
  virtual ~Runner() = default;
  virtual void run(size_t n, const std::function<void(size_t)> &fn) = 0;
};

// The calling thread's runner, or null (sequential).
inline thread_local Runner *current = nullptr;

// Installs R as the calling thread's runner for the scope.
class Scope {
 public:
  explicit Scope(Runner *r) : prev_(current) { current = r; }
  ~Scope() { current = prev_; }
  Scope(const Scope &) = delete;
  Scope &operator=(const Scope &) = delete;

 private:
  Runner *prev_;
};

// The chunks of [0, N) of GRAIN indices each (the last may be shorter).
inline size_t chunks(size_t n, size_t grain) {
  return grain == 0 ? 0 : (n + grain - 1) / grain;
}

// The kernel trace, a diagnostic off by default: while a thread's trace is
// set, each for_chunks call it makes adds its range, its chunks and the
// number of distinct threads that ran them. It changes no result.
struct ChunkTrace {
  size_t calls = 0, items = 0, chunks = 0;
  // Calls split over a runner (two chunks or more), and the sum and the
  // maximum of their distinct threads.
  size_t split = 0, threads = 0, max_threads = 0;
};
inline thread_local ChunkTrace *trace = nullptr;
// A small number per thread, in order of first use.
inline unsigned thread_slot() {
  static std::atomic<unsigned> next{0};
  thread_local const unsigned id = next++;
  return id;
}

// FN(BEGIN, END) for each chunk of [0, N) of GRAIN indices.
template <class Fn>
void for_chunks(size_t n, size_t grain, Fn &&fn) {
  const size_t nc = chunks(n, grain);
  if (trace != nullptr) {
    ++trace->calls;
    trace->items += n;
    trace->chunks += nc;
  }
  if (current == nullptr || nc < 2) {
    for (size_t c = 0; c < nc; ++c)
      fn(c * grain, std::min(n, (c + 1) * grain));
    return;
  }
  if (trace != nullptr) {
    ChunkTrace *const t = trace;
    std::atomic<uint64_t> seen{0};
    current->run(nc, [&](size_t c) {
      seen.fetch_or(uint64_t(1) << (thread_slot() % 64),
                    std::memory_order_relaxed);
      fn(c * grain, std::min(n, (c + 1) * grain));
    });
    const size_t k = size_t(__builtin_popcountll(seen.load()));
    ++t->split;
    t->threads += k;
    t->max_threads = std::max(t->max_threads, k);
    return;
  }
  current->run(nc, [&](size_t c) {
    fn(c * grain, std::min(n, (c + 1) * grain));
  });
}

// FN(I) for each I in [0, N), in chunks of GRAIN indices.
template <class Fn>
void for_each(size_t n, size_t grain, Fn &&fn) {
  for_chunks(n, grain, [&](size_t b, size_t e) {
    for (size_t i = b; i < e; ++i) fn(i);
  });
}

// The grain that splits N indices into at most K chunks (at least 1), or
// one chunk when the calling thread has no runner: a chunk's fixed costs
// (an interpolator, a partial vector) are paid once per chunk, and a
// sequential kernel gains nothing from more. Field sums are exact, so the
// results do not depend on the chunking.
inline size_t grain_for(size_t n, size_t k) {
  if (current == nullptr) return std::max<size_t>(1, n);
  return std::max<size_t>(1, (n + k - 1) / k);
}

// The number of chunks the kernels aim for: enough to balance a few
// threads, few enough that a chunk's fixed costs stay small. A constant,
// so that chunk boundaries never depend on the thread count.
constexpr size_t kChunks = 16;

// Advises the kernel that it may back with huge pages (Linux transparent
// huge pages in madvise mode) the 2 MiB pages from the first boundary in
// [P, P + BYTES) on, the page holding the range's end included when the
// mapping runs ROOM bytes past the end (reserve_large leaves the room),
// when BYTES is at least kHugeAdvice. A large buffer the allocator maps
// fresh would otherwise fault in one 4 KiB page at a time. The page
// holding P stays in 4 KiB pages: the allocator writes its header there.
// Elsewhere, or below the size, it does nothing. The advice changes no
// value.
inline constexpr size_t kHugeAdvice = size_t(2) << 20;
inline void advise_huge(void *p, size_t bytes, size_t room = 0) {
#if defined(__linux__) && defined(MADV_HUGEPAGE)
  if (bytes < kHugeAdvice) return;
  constexpr uintptr_t kHuge = uintptr_t(1) << 21;
  const uintptr_t a = reinterpret_cast<uintptr_t>(p), e = a + bytes;
  const uintptr_t lo = (a + kHuge - 1) & ~(kHuge - 1);
  const uintptr_t up = (e + kHuge - 1) & ~(kHuge - 1);
  const uintptr_t hi = up <= e + room ? up : e & ~(kHuge - 1);
  if (hi > lo)
    (void)madvise(reinterpret_cast<void *>(lo), hi - lo, MADV_HUGEPAGE);
#else
  (void)p;
  (void)bytes;
  (void)room;
#endif
}

// V with room for N elements, its new storage given the huge-page advice
// before anything is written there: for a large std::vector that a proof
// fills to its size once. Its capacity runs a huge page past N elements,
// so the 2 MiB page holding the last of them lies inside the mapping
// (advise_huge); the room past N is never written. V keeps its elements;
// with room already for N, nothing changes.
template <class V>
void reserve_large(V &v, size_t n) {
  if (v.capacity() >= n) return;
  using T = typename V::value_type;
  if (n * sizeof(T) < kHugeAdvice) {
    v.reserve(n);
    return;
  }
  const size_t room = (size_t(1) << 21) / sizeof(T) + 1;
  v.reserve(n + room);
  advise_huge(v.data(), n * sizeof(T), room * sizeof(T));
}

// Storage of at least kHugePage bytes on whole 2 MiB pages: aligned to
// 2 MiB, its size rounded up to a multiple, and all of it given the
// huge-page advice, so the kernel may back it with huge pages from its
// first byte to its last. A buffer of a few megabytes that the allocator
// maps fresh would otherwise fault 4 KiB at a time outside the aligned
// pages inside it (advise_huge), and such buffers recur in every proof
// and verification. Below the size, operator new as usual.
inline constexpr size_t kHugePage = size_t(1) << 21;
inline void *allocate_large(size_t bytes) {
  if (bytes < kHugePage) return ::operator new(bytes);
  const size_t whole = (bytes + kHugePage - 1) & ~(kHugePage - 1);
  void *p = ::operator new(whole, std::align_val_t(kHugePage));
#if defined(__linux__) && defined(MADV_HUGEPAGE)
  (void)madvise(p, whole, MADV_HUGEPAGE);
#endif
  return p;
}
inline void deallocate_large(void *p, size_t bytes) {
  if (bytes < kHugePage) {
    ::operator delete(p);
    return;
  }
  ::operator delete(p, std::align_val_t(kHugePage));
}

// The standard allocator's semantics (an element value-initialized as
// usual) on allocate_large's storage: a std::vector of it that grows to a
// few megabytes lies on whole huge pages, where a plain std::vector's
// storage starts inside a 2 MiB page that faults 4 KiB at a time.
template <class T>
struct Large {
  using value_type = T;
  Large() = default;
  template <class U>
  Large(const Large<U> &) {}  // NOLINT
  T *allocate(size_t n) {
    return static_cast<T *>(allocate_large(n * sizeof(T)));
  }
  void deallocate(T *p, size_t n) { deallocate_large(p, n * sizeof(T)); }
  template <class U>
  bool operator==(const Large<U> &) const {
    return true;
  }
};

// One operation's storage for its large working arrays (a verification:
// gordiehowe/system.h). It reserves BYTES on whole huge pages
// (allocate_large) and touches none of them; while a thread has it as its
// current workspace (WorkspaceScope), a Buffer of at least kWorkspaceMin
// bytes takes its storage from it, first fit, and gives it back when
// freed. So the operation's phases, one after another, write the same
// pages: the GKR replay's arrays, then the packing stages' combination and
// regions, in every domain. Without it each phase's arrays would be
// storage the allocator maps afresh, faulted in page by page; its first
// fit takes the lowest pages that are free, so a phase writes the pages
// an earlier one held. A request it has no room for goes to
// allocate_large. The storage holds what its last user wrote: a Buffer's
// elements are written before they are read (ForOverwrite), as on any
// storage the allocator reuses.
//
// No Buffer outlives the operation: when the workspace ends or its lease
// does (WorkspacePool), every range must be back, which is checked in
// every build (a range still out aborts). A buffer kept from one
// operation to the next is a KeptBuffer, which never takes a workspace.
inline constexpr size_t kWorkspaceMin = size_t(16) << 10;
class Workspace {
 public:
  Workspace() = default;
  explicit Workspace(size_t bytes) { reserve(bytes); }
  Workspace(const Workspace &) = delete;
  Workspace &operator=(const Workspace &) = delete;
  ~Workspace() { close(); }
  size_t size() const { return b_ != nullptr ? b_->size : 0; }
  // The ranges taken and not yet given back.
  size_t live() const {
    if (b_ == nullptr) return 0;
    std::lock_guard<std::mutex> g(lock());
    return b_->live;
  }
  // Aborts, in every build, when a range is still out: a Buffer that
  // outlived the operation (WHO names the end it outlived).
  void check_returned(const char *who) const {
    if (const size_t n = live(); n != 0) {
      std::fprintf(stderr,
                   "parallel::Workspace: %zu range(s) still out at the end "
                   "of %s\n",
                   n, who);
      std::abort();
    }
  }
  // Room for BYTES: the storage it holds when large enough, else new
  // storage in its place (the old one closed as at the end).
  void reserve(size_t bytes) {
    const size_t whole = (bytes + kHugePage - 1) & ~(kHugePage - 1);
    if (whole <= size()) return;
    check_returned("the workspace's storage");
    close();
    b_ = new Block;
    b_->base = static_cast<char *>(allocate_large(whole));
    b_->size = whole;
    b_->free.push_back({0, whole});
    std::lock_guard<std::mutex> g(lock());
    blocks().push_back(b_);
    open_blocks().fetch_add(1, std::memory_order_relaxed);
  }

  // BYTES of the storage (aligned to kAlign), or null without room.
  void *take(size_t bytes) {
    if (b_ == nullptr) return nullptr;
    const size_t n = (bytes + kAlign - 1) & ~(kAlign - 1);
    std::lock_guard<std::mutex> g(lock());
    auto &fr = b_->free;
    for (size_t i = 0; i < fr.size(); ++i) {
      if (fr[i].second < n) continue;
      const size_t off = fr[i].first;
      fr[i].first += n;
      fr[i].second -= n;
      if (fr[i].second == 0) fr.erase(fr.begin() + long(i));
      ++b_->live;
#ifdef GH_WORKSPACE_POISON
      // A test build's check that no reader sees an earlier user's values:
      // every range starts as a byte pattern no field element read
      // expects.
      std::memset(b_->base + off, 0xA5, n);
#endif
      return b_->base + off;
    }
    return nullptr;
  }
  // Gives back P's BYTES when a workspace's storage holds P: true then.
  static bool give(void *p, size_t bytes) {
    if (open_blocks().load(std::memory_order_relaxed) == 0) return false;
    std::lock_guard<std::mutex> g(lock());
    char *c = static_cast<char *>(p);
    for (Block *b : blocks()) {
      if (c < b->base || c >= b->base + b->size) continue;
      const size_t off = size_t(c - b->base);
      const size_t n = (bytes + kAlign - 1) & ~(kAlign - 1);
      auto &fr = b->free;
      auto it = std::lower_bound(
          fr.begin(), fr.end(), off,
          [](const std::pair<size_t, size_t> &r, size_t o) { return r.first < o; });
      it = fr.insert(it, {off, n});
      // Merges with the next range, then with the previous.
      if (it + 1 != fr.end() && it->first + it->second == (it + 1)->first) {
        it->second += (it + 1)->second;
        fr.erase(it + 1);
      }
      if (it != fr.begin() && (it - 1)->first + (it - 1)->second == it->first) {
        (it - 1)->second += it->second;
        fr.erase(it);
      }
      --b->live;
      return true;
    }
    return false;
  }
  // The bytes of a workspace that a Buffer of BYTES takes: none below
  // kWorkspaceMin (it takes storage of its own), else BYTES rounded up to
  // the alignment of a range's start (take).
  static constexpr size_t footprint(size_t bytes) {
    return bytes < kWorkspaceMin ? 0 : (bytes + kAlign - 1) & ~(kAlign - 1);
  }
  // The Buffers that asked a workspace for storage and found no room
  // (ForOverwrite::allocate), since the process started, in every build.
  // An operation sizes its workspace to hold its arrays (a verification:
  // DomainBase::verify_workspace), so none should: a test checks that
  // this count stays put across a verification.
  static size_t spills() { return spill_count().load(std::memory_order_relaxed); }
  static void count_spill() {
    spill_count().fetch_add(1, std::memory_order_relaxed);
  }
  // The Buffers of kWorkspaceMin bytes or more made where no workspace was
  // set (ForOverwrite::allocate), since the process started: a prover's,
  // and a verification's only if one of its threads runs without its
  // workspace, so a test checks that this count stays put across a
  // verification too.
  static size_t unscoped() {
    return unscoped_count().load(std::memory_order_relaxed);
  }
  // The calling thread's workspace (WorkspaceScope), or null.
  static Workspace *&current() {
    static thread_local Workspace *w = nullptr;
    return w;
  }

 private:
  static constexpr size_t kAlign = 64;
  struct Block {
    char *base = nullptr;
    size_t size = 0, live = 0;
    // The free ranges (offset, bytes), in increasing offset, none adjacent.
    std::vector<std::pair<size_t, size_t>> free;
  };
  // The storages whose ranges a Buffer may hold, under LOCK. The list and
  // the lock are never destroyed: a Buffer in a static object made before
  // them (a test's cache of compiled systems) is freed at exit after they
  // would be, and its deallocation still looks the list up.
  static std::vector<Block *> &blocks() {
    static auto *v = new std::vector<Block *>;
    return *v;
  }
  static std::atomic<size_t> &spill_count() {
    static std::atomic<size_t> n{0};
    return n;
  }
  static std::atomic<size_t> &unscoped_count() {
    static std::atomic<size_t> n{0};
    return n;
  }
  template <class T, class Source>
  friend struct ForOverwrite;
  static std::atomic<size_t> &open_blocks() {
    static std::atomic<size_t> n{0};
    return n;
  }
  static std::mutex &lock() {
    static auto *m = new std::mutex;
    return *m;
  }
  // Ends the storage, every range of which is back (check_returned).
  void close() {
    if (b_ == nullptr) return;
    check_returned("the workspace");
    std::lock_guard<std::mutex> g(lock());
    drop(b_);
    b_ = nullptr;
  }
  // Under LOCK: frees B's storage and forgets B.
  static void drop(Block *b) {
    auto &v = blocks();
    v.erase(std::find(v.begin(), v.end(), b));
    open_blocks().fetch_sub(1, std::memory_order_relaxed);
    deallocate_large(b->base, b->size);
    delete b;
  }
  Block *b_ = nullptr;
};
// Makes W the calling thread's workspace until the scope ends.
//
// The rule: only a verifier sets a scope (gordiehowe/compiler/
// compiled_domain.h's DomainVerifier, at the start of its reductions and
// of its opening, on the lease its system gives it). Under it, a Buffer
// (ForOverwrite) of kWorkspaceMin bytes or more takes the workspace's
// storage, and nothing else does: a KeptBuffer, a std::vector and any
// other allocation take their own. The prover never sets one. Its buffers
// hold the witness and its masks, and a workspace is kept from one
// operation to the next holding what its last user wrote, so a prover's
// workspace would carry secret values into whatever runs on it next. A
// verifier's buffers hold the proof and public values only.
class WorkspaceScope {
 public:
  explicit WorkspaceScope(Workspace *w) : prev_(Workspace::current()) {
    Workspace::current() = w;
  }
  ~WorkspaceScope() { Workspace::current() = prev_; }
  WorkspaceScope(const WorkspaceScope &) = delete;
  WorkspaceScope &operator=(const WorkspaceScope &) = delete;

 private:
  Workspace *prev_;
};
// The workspaces of a verifier's operations (gordiehowe/system.h): each
// operation in flight leases one, and the pool keeps those returned, at
// most as many as the operations that ran at once, so that a later
// operation writes pages an earlier one faulted in.
class WorkspacePool {
 public:
  class Lease {
   public:
    Lease(WorkspacePool *pool, std::unique_ptr<Workspace> w)
        : pool_(pool), w_(std::move(w)) {}
    Lease(const Lease &) = delete;
    Lease &operator=(const Lease &) = delete;
    ~Lease() {
      w_->check_returned("a workspace lease");
      std::lock_guard<std::mutex> g(pool_->mu_);
      pool_->free_.push_back(std::move(w_));
    }
    Workspace &operator*() const { return *w_; }
    Workspace *operator->() const { return w_.get(); }

   private:
    WorkspacePool *pool_;
    std::unique_ptr<Workspace> w_;
  };
  // A workspace no other operation holds, with room for BYTES.
  Lease lease(size_t bytes) {
    std::unique_ptr<Workspace> w;
    {
      std::lock_guard<std::mutex> g(mu_);
      if (!free_.empty()) {
        w = std::move(free_.back());
        free_.pop_back();
      }
    }
    if (w == nullptr) w = std::make_unique<Workspace>();
    w->reserve(bytes);
    return Lease(this, std::move(w));
  }

 private:
  std::mutex mu_;
  std::vector<std::unique_ptr<Workspace>> free_;
};

// An allocator whose value-initialization of an element writes nothing:
// a vector sized with it (resize, the count constructor) leaves its new
// elements as the allocation made them. Its element types are field
// elements, words and rows, trivially copyable and destructible, which
// the allocation creates. A kernel whose chunks write every element of
// such a vector touches each page first on the thread that fills it; a
// std::vector would write every element first on the calling thread, one
// page fault after another, before the chunks run. An allocation of
// kWorkspaceMin bytes or more takes the calling thread's workspace when it
// has one with room (Workspace); else a large one lies on whole huge pages
// (allocate_large).
//
// SOURCE says where the storage comes from: FromWorkspace, as above, or
// OwnStorage, always allocate_large (a KeptBuffer, kept from one operation
// to the next).
struct FromWorkspace {};
struct OwnStorage {};
template <class T, class Source = FromWorkspace>
struct ForOverwrite {
  using value_type = T;
  ForOverwrite() = default;
  template <class U>
  ForOverwrite(const ForOverwrite<U, Source> &) {}  // NOLINT
  T *allocate(size_t n) {
    const size_t bytes = n * sizeof(T);
    if constexpr (std::is_same_v<Source, FromWorkspace>)
      if (bytes >= kWorkspaceMin) {
        Workspace *w = Workspace::current();
        if (w == nullptr) {
          Workspace::unscoped_count().fetch_add(1, std::memory_order_relaxed);
        } else {
          if (void *p = w->take(bytes)) return static_cast<T *>(p);
          Workspace::count_spill();
        }
      }
    return static_cast<T *>(allocate_large(bytes));
  }
  void deallocate(T *p, size_t n) {
    if constexpr (std::is_same_v<Source, FromWorkspace>)
      if (Workspace::give(p, n * sizeof(T))) return;
    deallocate_large(p, n * sizeof(T));
  }
  template <class U>
  void construct(U *) noexcept {
    static_assert(std::is_trivially_copyable_v<U> &&
                      std::is_trivially_destructible_v<U>,
                  "ForOverwrite: elements the allocation creates");
  }
  template <class U, class A0, class... A>
  void construct(U *p, A0 &&a0, A &&...a) {
    ::new (static_cast<void *>(p))
        U(std::forward<A0>(a0), std::forward<A>(a)...);
  }
  template <class U>
  bool operator==(const ForOverwrite<U, Source> &) const {
    return true;
  }
};
// A vector whose elements the caller's chunks write (ForOverwrite).
template <class T>
using Buffer = std::vector<T, ForOverwrite<T>>;
// A Buffer kept from one operation to the next (a thread's buffer kept from
// call to call): its storage is its own, never a workspace's.
template <class T>
using KeptBuffer = std::vector<T, ForOverwrite<T, OwnStorage>>;

// A std::vector of N value-initialized elements for chunks to overwrite.
// Under a runner, its storage is reserved and its pages first written in
// chunks (zero bytes into the reserved storage, which holds no element
// yet), so the page faults of a large output fall on every runner thread;
// the value-initialization then writes memory already mapped. Without a
// runner, or below 1 MiB, it is std::vector<T>(n). Either way the result is
// the same vector.
template <class T>
std::vector<T> presized(size_t n) {
  static_assert(std::is_trivially_copyable_v<T>,
                "presized: elements the chunks overwrite");
  std::vector<T> v;
  const size_t bytes = n * sizeof(T);
  if (current != nullptr && bytes >= (size_t(1) << 20)) {
    v.reserve(n);
    unsigned char *p = reinterpret_cast<unsigned char *>(v.data());
    for_chunks(bytes, size_t(1) << 22, [p](size_t b, size_t e) {
      std::memset(p + b, 0, e - b);
    });
  }
  v.resize(n);
  return v;
}

// OUT resized to N copies of X, written in chunks under a runner. OUT
// keeps its capacity, so a buffer reused from proof to proof
// (gordiehowe/compiler/prover_scratch.h) writes pages it already holds.
template <class T>
void fill(Buffer<T> &out, size_t n, const T &x) {
  out.resize(n);
  T *p = out.data();
  for_chunks(n, grain_for(n, kChunks), [&](size_t b, size_t e) {
    std::fill(p + b, p + e, x);
  });
}
// A Buffer of N copies of X, written in chunks under a runner.
template <class T>
Buffer<T> filled(size_t n, const T &x) {
  Buffer<T> out;
  fill(out, n, x);
  return out;
}

}  // namespace proofs::parallel

#endif  // PRIVACY_PROOFS_ZK_LIB_UTIL_PARALLEL_H_
