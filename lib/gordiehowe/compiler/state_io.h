// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_STATE_IO_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_STATE_IO_H_

// The runtime file's compiled state as bytes (runtime_file.h): one field
// list per type serves both directions. A type lists its fields in a member
// `template <class A> void fields(A &a)` or a free `state_fields(A &a, T &x)`
// found by argument-dependent lookup, as `a(x.p, x.q, ...)`; StateIo writes
// them in order, or reads them back in order.
//
// Integers are varints (signed ones zigzag-coded), a bool 0 or 1 (another
// value fails the read), doubles, field elements and other classes without
// padding their bytes in memory (raw_bytes.h): a runtime file is read by a build of the
// compiler that wrote it (the header's compiler digest), on the same
// architecture.

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/chunked_list.h"
#include "gordiehowe/compiler/raw_bytes.h"
#include "gordiehowe/compiler/runtime_file.h"

namespace proofs::gordiehowe::compiler {

// Field elements of these types are written as their bytes in memory.
template <class... Elts>
class StateIo {
 public:
  // Writing to OUT.
  explicit StateIo(std::vector<uint8_t> &out) : out_(&out) {}
  // Reading from IN.
  explicit StateIo(ByteReader &in) : in_(&in) {}
  bool reading() const { return in_ != nullptr; }
  // Whether every read so far found its bytes.
  bool ok() const { return in_ == nullptr || in_->ok(); }
  ByteReader *reader() const { return in_; }
  std::vector<uint8_t> *writer() const { return out_; }

  template <class... T>
  void operator()(T &...x) {
    (io(x), ...);
  }

  template <class T>
  void io(T &x) {
    if constexpr ((std::is_same_v<T, Elts> || ...) || std::is_floating_point_v<T>) {
      raw(x);
    } else if constexpr (std::is_same_v<T, bool>) {
      uint64_t v = x ? 1 : 0;
      word(v);
      if (v > 1) in_->fail();
      x = v == 1;
    } else if constexpr (std::is_enum_v<T>) {
      using U = std::underlying_type_t<T>;
      U u = static_cast<U>(x);
      io(u);
      x = static_cast<T>(u);
    } else if constexpr (std::is_integral_v<T> && std::is_signed_v<T>) {
      uint64_t v = (uint64_t(int64_t(x)) << 1) ^ uint64_t(int64_t(x) >> 63);
      word(v);
      x = T(int64_t(v >> 1) ^ -int64_t(v & 1));
    } else if constexpr (std::is_integral_v<T>) {
      uint64_t v = uint64_t(x);
      word(v);
      x = T(v);
    } else if constexpr (requires { x.fields(*this); }) {
      x.fields(*this);
    } else if constexpr (requires { state_fields(*this, x); }) {
      state_fields(*this, x);
    } else {
      // Another class whose bytes are its value (a Bound).
      static_assert(RawBytes<T>,
                    "StateIo: a type with neither fields nor padding-free bytes");
      raw(x);
    }
  }
  // X as its bytes in memory (raw_bytes.h).
  template <RawBytes T>
  void raw(T &x) {
    if (out_ != nullptr) {
      put_raw(*out_, &x, 1);
    } else {
      const uint8_t *p = in_->bytes(sizeof(T));
      if (p != nullptr) get_raw(p, &x, 1);
    }
  }
  void io(std::string &s) {
    size_t n = s.size();
    count(n, 1);
    if (out_ != nullptr) {
      out_->insert(out_->end(), s.begin(), s.end());
    } else {
      const uint8_t *p = in_->bytes(n);
      s = p == nullptr ? std::string()
                       : std::string(reinterpret_cast<const char *>(p), n);
    }
  }
  template <class T, class Al>
  void io(std::vector<T, Al> &v) {
    size_t n = v.size();
    count(n, 1);
    if constexpr (std::is_same_v<T, uint8_t>) {
      if (out_ != nullptr) {
        out_->insert(out_->end(), v.begin(), v.end());
      } else {
        const uint8_t *p = in_->bytes(n);
        v = p == nullptr ? std::vector<T, Al>() : std::vector<T, Al>(p, p + n);
      }
    } else if constexpr (std::is_same_v<T, bool>) {
      if (in_ != nullptr) v.assign(n, false);
      for (size_t i = 0; i < n; ++i) {
        bool b = v[i];
        io(b);
        v[i] = b;
      }
    } else {
      if (in_ != nullptr) {
        v.clear();
        v.resize(n);
      }
      for (auto &x : v) io(x);
    }
  }
  template <class T>
  void io(ChunkedList<T> &v) {
    size_t n = v.size();
    count(n, 1);
    if (in_ != nullptr) {
      v.clear();
      v.grow(n);
    }
    for (T &x : v) io(x);
  }
  // Reading: a byte vector's bytes in place in the input (as io of a
  // std::vector<uint8_t> wrote them), N their count; null when they are
  // missing.
  const uint8_t *bytes_in_place(size_t &n) {
    count(n, 1);
    return in_->bytes(n);
  }
  template <class T, size_t N>
  void io(std::array<T, N> &v) {
    for (auto &x : v) io(x);
  }
  template <class A, class B>
  void io(std::pair<A, B> &p) {
    io(p.first);
    io(p.second);
  }
  template <class K, class V, class C>
  void io(std::map<K, V, C> &m) {
    size_t n = m.size();
    count(n, 2);
    if (out_ != nullptr) {
      for (auto &[k, v] : m) {
        K kk = k;
        io(kk);
        io(v);
      }
      return;
    }
    m.clear();
    for (size_t i = 0; i < n && in_->ok(); ++i) {
      K k{};
      V v{};
      io(k);
      io(v);
      m.emplace_hint(m.end(), std::move(k), std::move(v));
    }
  }
  template <class K, class C>
  void io(std::set<K, C> &s) {
    size_t n = s.size();
    count(n, 1);
    if (out_ != nullptr) {
      for (const K &k : s) {
        K kk = k;
        io(kk);
      }
      return;
    }
    s.clear();
    for (size_t i = 0; i < n && in_->ok(); ++i) {
      K k{};
      io(k);
      s.emplace_hint(s.end(), std::move(k));
    }
  }
  template <class T>
  void io(std::optional<T> &o) {
    bool has = o.has_value();
    io(has);
    if (in_ != nullptr) {
      if (has)
        o.emplace();
      else
        o.reset();
    }
    if (has) io(*o);
  }
  template <class T>
  void io(std::unique_ptr<T> &p) {
    bool has = p != nullptr;
    io(has);
    if (in_ != nullptr) p = has ? std::make_unique<T>() : nullptr;
    if (has) io(*p);
  }

 private:
  void word(uint64_t &v) {
    if (out_ != nullptr)
      put_var(*out_, v);
    else
      v = in_->var();
  }
  // A count of items of at least MIN bytes each.
  void count(size_t &n, size_t min) {
    if (out_ != nullptr)
      put_var(*out_, n);
    else
      n = in_->var_count(min);
  }
  std::vector<uint8_t> *out_ = nullptr;
  ByteReader *in_ = nullptr;
};

// Objects of an abstract class BASE that a runtime file holds by kind: each
// kind T writes a tag (state_tag) and its bytes, and a load reads the tag
// and calls the kind's T::load_state(f, in). A kind registers its loader
// over F when a binary instantiates its save (save_state_tag), as every
// binary that builds such objects does.
template <class Base, class F>
using StateLoader = std::shared_ptr<const Base> (*)(const F &, ByteReader &);
template <class Base, class F>
std::map<std::string, StateLoader<Base, F>> &state_loaders() {
  static std::map<std::string, StateLoader<Base, F>> m;
  return m;
}
template <class Base, class F, class T>
struct StateLoaderRegistration {
  static std::shared_ptr<const Base> load(const F &f, ByteReader &in) {
    return T::load_state(f, in);
  }
  static const bool done;
};
template <class Base, class F, class T>
const bool StateLoaderRegistration<Base, F, T>::done =
    (state_loaders<Base, F>().emplace(T::state_tag(),
                                      &StateLoaderRegistration::load),
     true);
// Writes kind T's tag, registering its loader.
template <class Base, class F, class T>
void save_state_tag(std::vector<uint8_t> &out) {
  (void)StateLoaderRegistration<Base, F, T>::done;
  put_var(out, T::state_tag().size());
  const std::string t = T::state_tag();
  out.insert(out.end(), t.begin(), t.end());
}
// An object of a registered kind: its tag, then its loader.
template <class Base, class F>
std::shared_ptr<const Base> load_state_tagged(const F &f, ByteReader &in) {
  const size_t n = in.var_count(1);
  const uint8_t *p = in.bytes(n);
  if (p == nullptr)
    throw RuntimeFileError("runtime file: a stored object's kind does not read");
  const std::string tag(reinterpret_cast<const char *>(p), n);
  const auto &m = state_loaders<Base, F>();
  const auto it = m.find(tag);
  if (it == m.end())
    throw RuntimeFileError("runtime file: a stored object of kind '" + tag +
                           "', which this binary does not hold");
  auto x = it->second(f, in);
  if (x == nullptr || !in.ok())
    throw RuntimeFileError("runtime file: a stored object of kind '" + tag +
                           "' does not read");
  return x;
}

// Writes X's fields with a writing StateIo.
template <class... Elts, class T>
void save_state(std::vector<uint8_t> &out, const T &x) {
  StateIo<Elts...> a(out);
  a.io(const_cast<T &>(x));
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_STATE_IO_H_
