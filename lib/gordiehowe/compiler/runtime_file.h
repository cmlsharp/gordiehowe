// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe runtime file: a compiled system as the prover and the verifier
// load it, written by the compile step (system.h's write_runtime_file) and
// read by load (system.h's load), with no compile in between.
//
// The file is a .ghc container (ghc.h, version 3) of the runtime kind:
// every section's type is ByteArray. The first section, "directory",
// holds the kind ("gordiehowe.runtime"), the format (kRuntimeFormat, bumped
// when any section's layout changes), and per later section its name, its
// role (both parties, prover only or verifier only), its byte count and its
// SHA-256, then the SHA-256 of the directory's bytes before it. The
// sections follow in the directory's order. Which sections a
// file has and what they hold is system.h's (the header, the realized
// program) and compiled_domain.h's (each domain's stored state and GKR
// indexes).
//
// Trust. A runtime file is a trusted input of both parties: it is the
// compiled system, as a compiler's output would be (deployments distribute
// it signed; this code signs nothing). The loader checks its integrity
// only: the container's structure, the directory and its hash, every
// section's size and SHA-256, the kind and format, and the header's
// identity (system.h). A
// file that fails any check is refused (RuntimeFileError), never used in
// part.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_RUNTIME_FILE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_RUNTIME_FILE_H_

#include <array>
#include <bit>
#include <cerrno>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <system_error>
#include <type_traits>
#include <utility>
#include <vector>

#include <fcntl.h>
#include <sys/stat.h>
#include <unistd.h>
#include <zstd.h>

#include "gordiehowe/compiler/ghc.h"
#include "gordiehowe/core.h"
#include "sumcheck/circuit.h"
#include "sumcheck/quad.h"
#include "util/aligned_bytes.h"
#include "util/crypto.h"

namespace proofs::gordiehowe {

// The compiler digest: SHA-256 (hex) of the compiler's, library functions'
// and examples' headers, written by CMake into the gordiehowe_compiler_digest
// library (compiler_digest.cmake).
extern const char kCompilerDigest[];

// A runtime file that cannot be loaded: unreadable, not a runtime file,
// truncated or corrupted (a size or hash that does not match), another
// format, or another compiled system than the one loading it (system.h).
struct RuntimeFileError : std::runtime_error {
  using std::runtime_error::runtime_error;
};

namespace compiler {

// The runtime file's format; bumped when a section's layout changes.
inline constexpr uint64_t kRuntimeFormat = 21;
inline constexpr const char kRuntimeKind[] = "gordiehowe.runtime";

// Which party reads a section.
enum class RuntimeRole : uint8_t { kBoth = 0, kProver = 1, kVerifier = 2 };

using Sha256Digest = std::array<uint8_t, SHA256::kDigestSize>;

// A reader over bytes that fails instead of aborting.
class ByteReader {
 public:
  explicit ByteReader(const std::vector<uint8_t> &b) : p_(b.data()), n_(b.size()) {}
  ByteReader(const uint8_t *p, size_t n) : p_(p), n_(n) {}
  // The bytes not yet read, and the bytes read.
  size_t left() const { return ok_ ? n_ - at_ : 0; }
  size_t pos() const { return at_; }
  bool ok() const { return ok_; }
  bool done() const { return ok_ && at_ == n_; }
  uint64_t u64() {
    if (!have(8)) return 0;
    uint64_t x = 0;
    for (size_t i = 0; i < 8; ++i) x |= uint64_t(p_[at_ + i]) << (8 * i);
    at_ += 8;
    return x;
  }
  uint32_t u32() {
    if (!have(4)) return 0;
    uint32_t x = 0;
    for (size_t i = 0; i < 4; ++i) x |= uint32_t(p_[at_ + i]) << (8 * i);
    at_ += 4;
    return x;
  }
  const uint8_t *bytes(size_t n) {
    if (!have(n)) return nullptr;
    const uint8_t *p = p_ + at_;
    at_ += n;
    return p;
  }
  std::vector<uint8_t> blob() {
    const uint64_t n = u64();
    const uint8_t *p = bytes(size_t(n));
    return p == nullptr ? std::vector<uint8_t>{}
                        : std::vector<uint8_t>(p, p + n);
  }
  std::string str() {
    const uint64_t n = u64();
    const uint8_t *p = bytes(size_t(n));
    return p == nullptr ? std::string()
                        : std::string(reinterpret_cast<const char *>(p), n);
  }
  // An unsigned LEB128 varint (put_var), and a zigzag-coded signed one
  // (put_svar).
  uint64_t var() {
    uint64_t x = 0;
    for (unsigned sh = 0; sh < 64; sh += 7) {
      if (!have(1)) return 0;
      const uint8_t b = p_[at_++];
      x |= uint64_t(b & 0x7f) << sh;
      if ((b & 0x80) == 0) return x;
    }
    ok_ = false;
    return 0;
  }
  // A varint count of items that each take at least MIN bytes, as count.
  size_t var_count(size_t min = 1) {
    const uint64_t n = var();
    if (!ok_ || (min > 0 && n > (n_ - at_) / min)) {
      ok_ = false;
      return 0;
    }
    return size_t(n);
  }
  int64_t svar() {
    const uint64_t z = var();
    return int64_t(z >> 1) ^ -int64_t(z & 1);
  }
  // A double from its IEEE-754 bit pattern (put_f64).
  double f64() {
    const uint64_t b = u64();
    double x;
    std::memcpy(&x, &b, sizeof(x));
    return x;
  }
  // A count of items that each take at least MIN bytes: fails when the
  // rest of the input cannot hold them, so a corrupt count allocates
  // nothing.
  size_t count(size_t min = 1) {
    const uint64_t n = u64();
    if (!ok_ || (min > 0 && n > (n_ - at_) / min)) {
      ok_ = false;
      return 0;
    }
    return size_t(n);
  }
  void fail() { ok_ = false; }

 private:
  bool have(size_t n) {
    if (ok_ && n_ - at_ >= n) return true;
    ok_ = false;
    return false;
  }
  const uint8_t *p_;
  size_t n_;
  size_t at_ = 0;
  bool ok_ = true;
};

inline void put_u32(std::vector<uint8_t> &out, uint32_t x) {
  for (size_t i = 0; i < 4; ++i) out.push_back((x >> (8 * i)) & 0xff);
}
inline void put_blob(std::vector<uint8_t> &out, const std::vector<uint8_t> &b) {
  put_u64(out, b.size());
  out.insert(out.end(), b.begin(), b.end());
}
// X as an unsigned LEB128 varint, and signed X zigzag-coded.
inline void put_var(std::vector<uint8_t> &out, uint64_t x) {
  while (x >= 0x80) {
    out.push_back(uint8_t(x | 0x80));
    x >>= 7;
  }
  out.push_back(uint8_t(x));
}
inline void put_svar(std::vector<uint8_t> &out, int64_t x) {
  put_var(out, (uint64_t(x) << 1) ^ uint64_t(x >> 63));
}
// X as its IEEE-754 bit pattern, so that it reads back exactly.
inline void put_f64(std::vector<uint8_t> &out, double x) {
  uint64_t b;
  std::memcpy(&b, &x, sizeof(b));
  put_u64(out, b);
}


inline Sha256Digest sha256_of(const uint8_t *p, size_t n) {
  Sha256Digest k;
  SHA256 h;
  // SHA256::Update takes at most INT_MAX bytes at a time.
  constexpr size_t kPiece = size_t(1) << 30;
  for (size_t at = 0; at < n; at += kPiece) h.Update(p + at, std::min(kPiece, n - at));
  h.DigestData(k.data());
  return k;
}
inline Sha256Digest sha256_of(const std::vector<uint8_t> &b) {
  return sha256_of(b.data(), b.size());
}

inline std::string hex(const uint8_t *p, size_t n) {
  static const char *d = "0123456789abcdef";
  std::string s;
  for (size_t i = 0; i < n; ++i) {
    s.push_back(d[p[i] >> 4]);
    s.push_back(d[p[i] & 15]);
  }
  return s;
}

// The N bytes at P compressed by zstd (level 3), with its length first;
// and back: a block of the length the frame states, every byte of it
// written, or nothing when the frame is malformed or holds another length.
inline std::vector<uint8_t> zstd_pack(const uint8_t *p, size_t n) {
  std::vector<uint8_t> z(ZSTD_compressBound(n));
  const size_t zn = ZSTD_compress(z.data(), z.size(), p, n, 3);
  if (ZSTD_isError(zn)) throw std::runtime_error("zstd compression failed");
  z.resize(zn);
  return z;
}
inline std::vector<uint8_t> zstd_pack(const std::vector<uint8_t> &bytes) {
  return zstd_pack(bytes.data(), bytes.size());
}
inline std::optional<AlignedBytes> zstd_unpack(const uint8_t *z, size_t zn) {
  const unsigned long long n = ZSTD_getFrameContentSize(z, zn);
  if (n == ZSTD_CONTENTSIZE_ERROR || n == ZSTD_CONTENTSIZE_UNKNOWN || n > (uint64_t(1) << 40))
    return std::nullopt;
  AlignedBytes out = AlignedBytes::for_overwrite(static_cast<size_t>(n));
  const size_t got = ZSTD_decompress(out.data(), out.size(), z, zn);
  if (ZSTD_isError(got) || got != n) return std::nullopt;
  return out;
}

// The next N bytes of the open file FD into P; false when a read fails or
// the file ends before them.
inline bool read_exact(int fd, uint8_t *p, size_t n) {
  size_t at = 0;
  while (at < n) {
    const ssize_t got = ::read(fd, p + at, n - at);
    if (got < 0 && errno == EINTR) continue;
    if (got <= 0) return false;
    at += static_cast<size_t>(got);
  }
  return true;
}

// The regular file at PATH, read once into a block of its size; nothing
// when it cannot be read in full.
inline std::optional<AlignedBytes> read_file(const std::string &path) {
  const int fd = ::open(path.c_str(), O_RDONLY | O_CLOEXEC);
  if (fd < 0) return std::nullopt;
  std::optional<AlignedBytes> b;
  struct stat st;
  if (::fstat(fd, &st) == 0 && S_ISREG(st.st_mode)) {
    b = AlignedBytes::for_overwrite(static_cast<size_t>(st.st_size));
    if (!read_exact(fd, b->data(), b->size())) b.reset();
  }
  ::close(fd);
  return b;
}

// Writes BYTES to PATH through a temporary file in the same directory,
// renamed into place, so that a reader never sees a partial file; creates
// the directory DIR. Returns "" or why it could not.
inline std::string write_file(const std::string &dir, const std::string &path,
                              const std::vector<uint8_t> &bytes) {
  const std::string mk = "mkdir -p '" + dir + "'";
  if (dir.find('\'') != std::string::npos || std::system(mk.c_str()) != 0)
    return "cannot create the directory " + dir;
  const std::string tmp =
      path + ".tmp." + std::to_string(static_cast<long>(::getpid()));
  std::FILE *f = std::fopen(tmp.c_str(), "wb");
  if (f == nullptr) return "cannot write " + tmp;
  const bool ok = std::fwrite(bytes.data(), 1, bytes.size(), f) ==
                  bytes.size();
  const bool closed = std::fclose(f) == 0;
  if (!ok || !closed || std::rename(tmp.c_str(), path.c_str()) != 0) {
    std::remove(tmp.c_str());
    return "cannot write " + path;
  }
  return "";
}


// ---------------------------------------------------------- the file --

// A runtime file's sections: built by the compile step (add, then bytes or
// write), or parsed from a file's bytes, whose sections it then refers to
// in place.
class RuntimeFile {
 public:
  struct Entry {
    std::string name;
    RuntimeRole role = RuntimeRole::kBoth;
    // Written sections own their bytes; parsed ones point into the file's.
    std::vector<uint8_t> owned;
    const uint8_t *data = nullptr;
    size_t size = 0;
    Sha256Digest sha{};
    const uint8_t *ptr() const { return owned.empty() ? data : owned.data(); }
    ByteReader reader() const { return ByteReader(ptr(), size); }
    std::vector<uint8_t> copy() const { return std::vector<uint8_t>(ptr(), ptr() + size); }
  };

  // Adds section NAME (a new name, not "directory") read by ROLE.
  void add(const std::string &name, RuntimeRole role, std::vector<uint8_t> bytes) {
    if (name.empty() || name == "directory" || find(name) != nullptr)
      throw std::runtime_error("runtime file: section '" + name + "' twice or reserved");
    Entry e;
    e.name = name;
    e.role = role;
    e.owned = std::move(bytes);
    e.size = e.owned.size();
    e.sha = sha256_of(e.owned);
    entries_.push_back(std::move(e));
  }

  // The section NAME's bytes, or null without one.
  const Entry *find(const std::string &name) const {
    for (const Entry &e : entries_)
      if (e.name == name) return &e;
    return nullptr;
  }
  // The same, refusing the file without one.
  const Entry &at(const std::string &name) const {
    const Entry *e = find(name);
    if (e == nullptr) throw RuntimeFileError("runtime file: no section '" + name + "'");
    return *e;
  }
  const std::vector<Entry> &entries() const { return entries_; }
  // The file's size (after bytes() or parse()).
  size_t file_size() const { return file_size_; }

  // The container: the directory, then the sections, each a ByteArray.
  std::vector<uint8_t> bytes() const {
    std::vector<uint8_t> dir;
    put_str(dir, kRuntimeKind);
    put_u64(dir, kRuntimeFormat);
    put_u64(dir, entries_.size());
    for (const Entry &e : entries_) {
      put_str(dir, e.name);
      dir.push_back(uint8_t(e.role));
      put_u64(dir, e.size);
      dir.insert(dir.end(), e.sha.begin(), e.sha.end());
    }
    // The directory's own SHA-256, last, over the bytes before it.
    const Sha256Digest dh = sha256_of(dir);
    dir.insert(dir.end(), dh.begin(), dh.end());
    ghc::Bytes o;
    o.out = {0x47, 0x48, 0x43, 0x03};
    auto section = [&](const std::string &name, const uint8_t *p, size_t n) {
      o.string(name);
      ghc::Ty{"ByteArray", {}}.encode(o);
      o.nat(0);
      ghc::Bytes v;
      v.byte_array(p, n);
      o.nat(v.out.size());
      o.bytes(v);
    };
    section("directory", dir.data(), dir.size());
    for (const Entry &e : entries_) section(e.name, e.ptr(), e.size);
    o.string("");
    return o.out;
  }

  // Writes the file at PATH (through a temporary file renamed into place).
  void write(const std::string &path) {
    std::vector<uint8_t> b = bytes();
    file_size_ = b.size();
    const std::filesystem::path p(path);
    std::error_code ec;
    if (p.has_parent_path()) std::filesystem::create_directories(p.parent_path(), ec);
    const std::string why = write_file(p.has_parent_path() ? p.parent_path().string() : ".",
                                       path, b);
    if (!why.empty()) throw RuntimeFileError("runtime file: " + why);
  }

  // The file at PATH, checked (parse).
  static RuntimeFile read(const std::string &path) {
    auto b = read_file(path);
    if (!b) throw RuntimeFileError("runtime file: cannot read " + path);
    return parse(std::move(*b));
  }

  // The sections of BYTES, checked: a .ghc version 3 container whose
  // sections are all ByteArray values, the first the directory of the
  // runtime kind and format, listing every later section in order with its
  // size and SHA-256 and ending in its own SHA-256. Any failure is a
  // RuntimeFileError.
  static RuntimeFile parse(AlignedBytes bytes) {
    RuntimeFile f;
    f.file_ = std::make_shared<const AlignedBytes>(std::move(bytes));
    f.file_size_ = f.file_->size();
    const AlignedBytes &b = *f.file_;
    if (b.size() < 4 || std::memcmp(b.data(), "GHC\x03", 4) != 0)
      throw RuntimeFileError("runtime file: not a .ghc version 3 file");
    struct Raw {
      std::string name;
      const uint8_t *data;
      size_t size;
    };
    std::vector<Raw> raw;
    try {
      ghc::Schema::Cursor c{b.data(), b.size(), 4};
      auto str = [&]() {
        const uint64_t n = ghc::Schema::nat(c);
        if (n > c.n - c.pos) throw ghc::Error("unexpected end of data in a name");
        std::string s(reinterpret_cast<const char *>(c.b + c.pos), n);
        c.pos += n;
        return s;
      };
      for (;;) {
        std::string name = str();
        if (name.empty()) break;
        // The type: ByteArray, a constant (0 then its name).
        if (ghc::Schema::nat(c) != 0 || str() != "ByteArray")
          throw ghc::Error("section " + name + " is not a ByteArray");
        if (ghc::Schema::nat(c) != 0) throw ghc::Error("section " + name + ": flags");
        const uint64_t len = ghc::Schema::nat(c);
        if (len > c.n - c.pos) throw ghc::Error("section " + name + ": length past the end");
        ghc::Schema::Cursor v{c.b + c.pos, size_t(len), 0};
        const uint64_t n = ghc::Schema::nat(v);
        if (n != len - v.pos) throw ghc::Error("section " + name + ": byte count");
        raw.push_back({std::move(name), c.b + c.pos + v.pos, size_t(n)});
        c.pos += len;
      }
      if (c.pos != b.size()) throw ghc::Error("bytes after the end marker");
    } catch (const ghc::Error &e) {
      throw RuntimeFileError(std::string("runtime file: malformed or truncated container: ") +
                             e.what());
    }
    if (raw.empty() || raw[0].name != "directory")
      throw RuntimeFileError("runtime file: no directory");
    ByteReader r(raw[0].data, raw[0].size);
    const std::string kind = r.str();
    const uint64_t format = r.u64();
    if (!r.ok() || kind != kRuntimeKind)
      throw RuntimeFileError("runtime file: not of the runtime kind");
    if (format != kRuntimeFormat)
      throw RuntimeFileError("runtime file: format " + std::to_string(format) +
                             ", this build reads format " + std::to_string(kRuntimeFormat));
    // The directory's hash, over its bytes before the last 32.
    if (raw[0].size < SHA256::kDigestSize ||
        sha256_of(raw[0].data, raw[0].size - SHA256::kDigestSize) !=
            [&] {
              Sha256Digest d;
              std::memcpy(d.data(), raw[0].data + raw[0].size - SHA256::kDigestSize,
                          SHA256::kDigestSize);
              return d;
            }())
      throw RuntimeFileError("runtime file: the directory does not match its hash "
                             "(a corrupted file)");
    r = ByteReader(raw[0].data, raw[0].size - SHA256::kDigestSize);
    r.str();
    r.u64();
    const size_t n = r.count(8 + 1 + 8 + SHA256::kDigestSize);
    if (!r.ok() || n + 1 != raw.size())
      throw RuntimeFileError("runtime file: the directory does not list its sections");
    for (size_t i = 0; i < n; ++i) {
      Entry e;
      e.name = r.str();
      const uint8_t *role = r.bytes(1);
      const uint64_t size = r.u64();
      const uint8_t *sha = r.bytes(SHA256::kDigestSize);
      if (!r.ok() || role == nullptr || *role > 2 || sha == nullptr)
        throw RuntimeFileError("runtime file: a malformed directory");
      const Raw &s = raw[i + 1];
      if (s.name != e.name || s.size != size)
        throw RuntimeFileError("runtime file: section '" + s.name +
                               "' is not the directory's entry " + std::to_string(i));
      e.role = RuntimeRole(*role);
      e.data = s.data;
      e.size = s.size;
      std::memcpy(e.sha.data(), sha, SHA256::kDigestSize);
      if (sha256_of(e.data, e.size) != e.sha)
        throw RuntimeFileError("runtime file: section '" + e.name +
                               "' does not match its hash (a corrupted file)");
      f.entries_.push_back(std::move(e));
    }
    if (!r.done()) throw RuntimeFileError("runtime file: a malformed directory");
    return f;
  }
  // The same, of a copy of BYTES.
  static RuntimeFile parse(const std::vector<uint8_t> &bytes) {
    AlignedBytes b = AlignedBytes::for_overwrite(bytes.size());
    if (!bytes.empty()) std::memcpy(b.data(), bytes.data(), bytes.size());
    return parse(std::move(b));
  }

 private:
  std::vector<Entry> entries_;
  // A parsed file's bytes, which its entries point into.
  std::shared_ptr<const AlignedBytes> file_;
  size_t file_size_ = 0;
};

// ------------------------------------------------------------ circuits --

// The largest wire index, count or table index the record holds; a
// circuit beyond it is not stored (uint32_t fields).
inline constexpr uint64_t kMaxRecordValue = 0xffffffffull;

// The record of a domain's circuit C as Longfellow's scheduler returned it
// (before the domain added its packed run, aliases and input products):
// its header, its id (computed by the domain after those additions), the
// packed bits the scheduler chose (PACKED), and each layer's wires and
// quad in its
// compressed form (Quad: the constants, the delta table of (dg, dh0, dh1,
// constant index) and each term's index into it). Empty when a value
// exceeds kMaxRecordValue.
template <class F>
std::vector<uint8_t> circuit_record(const F &f, const Circuit<F> &c,
                                    const std::vector<std::pair<size_t, size_t>>
                                        &packed) {
  std::vector<uint8_t> out;
  for (uint64_t x : {uint64_t(c.nv), uint64_t(c.logv), uint64_t(c.nc),
                     uint64_t(c.logc), uint64_t(c.nl), uint64_t(c.ninputs),
                     uint64_t(c.npub_in), uint64_t(c.subfield_boundary)})
    put_u64(out, x);
  out.insert(out.end(), c.id, c.id + sizeof(c.id));
  put_u64(out, packed.size());
  for (const auto &[a, b] : packed) {
    put_u64(out, a);
    put_u64(out, b);
  }
  put_u64(out, c.l.size());
  std::vector<uint8_t> eb(F::kBytes);
  for (const auto &layer : c.l) {
    const auto &q = *layer.quad;
    put_u64(out, layer.nw);
    put_u64(out, layer.logw);
    put_u64(out, q.size());
    put_u64(out, q.constants().size());
    for (const auto &v : q.constants()) {
      f.to_bytes_field(eb.data(), v);
      out.insert(out.end(), eb.begin(), eb.end());
    }
    put_u64(out, q.deltas().size());
    for (const auto &d : q.deltas()) {
      put_u32(out, uint32_t(static_cast<uint32_t>(d.dg)));
      put_u32(out, uint32_t(static_cast<uint32_t>(d.dh[0])));
      put_u32(out, uint32_t(static_cast<uint32_t>(d.dh[1])));
      put_u32(out, d.vi);
    }
    for (size_t i = 0; i < size_t(q.size()); ++i)
      put_u32(out, q.delta_index(typename Quad<F>::index_t(i)));
  }
  return out;
}

// The scheduled circuit of a record, with its id and its packed bits (also
// in PACKED); null when the record is malformed (a delta or constant index
// out of range among them).
// The record is read in place from R, which ends past it; each layer's
// arrays are filled from the record's bytes directly.
template <class F>
std::unique_ptr<Circuit<F>> circuit_of_record(
    const F &f, ByteReader &r, std::vector<std::pair<size_t, size_t>> &packed) {
  using Q = Quad<F>;
  using DC = typename Q::delta_corner;
  static_assert(sizeof(DC) == 16 && std::is_trivially_copyable_v<DC>,
                "a delta table entry is the record's four u32");
  static_assert(std::endian::native == std::endian::little,
                "the record's integers are little-endian");
  auto c = std::make_unique<Circuit<F>>();
  c->nv = r.u64();
  c->logv = r.u64();
  c->nc = r.u64();
  c->logc = r.u64();
  c->nl = r.u64();
  c->ninputs = r.u64();
  c->npub_in = r.u64();
  c->subfield_boundary = r.u64();
  const uint8_t *id = r.bytes(sizeof(c->id));
  if (id == nullptr) return nullptr;
  std::memcpy(c->id, id, sizeof(c->id));
  const size_t np = r.count(16);
  packed.clear();
  for (size_t i = 0; r.ok() && i < np; ++i) {
    const size_t a = r.u64();
    packed.push_back({a, size_t(r.u64())});
  }
  c->packed_bits = packed;
  const uint64_t nl = r.u64();
  if (!r.ok() || nl != c->nl || nl > Circuit<F>::kMaxLayers) return nullptr;
  for (uint64_t ly = 0; ly < nl; ++ly) {
    Layer<F> layer;
    layer.nw = r.u64();
    layer.logw = r.u64();
    const uint64_t nq = r.u64();
    const size_t nk = r.count(F::kBytes);
    const uint8_t *kb = r.bytes(nk * F::kBytes);
    if (kb == nullptr || nq == 0 || nq > kMaxRecordValue) return nullptr;
    auto kv = std::make_shared<std::vector<typename F::Elt>>();
    kv->reserve(nk);
    for (size_t i = 0; i < nk; ++i) {
      auto v = f.of_bytes_field(kb + i * F::kBytes);
      if (!v.has_value()) return nullptr;
      kv->push_back(v.value());
    }
    const size_t nd = r.count(16);
    const uint8_t *db = r.bytes(nd * 16);
    if (db == nullptr) return nullptr;
    auto dt = std::make_shared<typename Q::delta_table_t>(nd);
    std::memcpy(static_cast<void *>(dt->data()), db, nd * 16);
    for (const DC &d : *dt)
      if (d.vi >= nk) return nullptr;
    const uint8_t *ib = r.bytes(size_t(nq) * 4);
    if (ib == nullptr) return nullptr;
    auto q = std::make_unique<Q>(typename Q::index_t(nq), std::move(kv),
                                 std::move(dt));
    const bool in_range = q->assign_all([&](size_t i) {
      uint32_t x;
      std::memcpy(&x, ib + 4 * i, 4);
      return x;
    });
    if (!in_range) return nullptr;
    layer.quad = std::move(q);
    c->l.push_back(std::move(layer));
  }
  if (!r.ok()) return nullptr;
  return c;
}
template <class F>
std::unique_ptr<Circuit<F>> circuit_of_record(
    const F &f, const std::vector<uint8_t> &rec,
    std::vector<std::pair<size_t, size_t>> &packed) {
  ByteReader r(rec);
  auto c = circuit_of_record(f, r, packed);
  return c != nullptr && r.done() ? std::move(c) : nullptr;
}

// A domain's final circuit C as a runtime file stores it: its record
// (circuit_record, with C's packed bits), then what the domain added to the
// scheduler's circuit (the extension packing and the input products). Empty
// when the record is. The packed input aliases are the layout's
// (TreeInputs::alias_group), which the state holds: the read circuit has
// none.
template <class F>
std::vector<uint8_t> final_circuit_record(const F &f, const Circuit<F> &c) {
  std::vector<uint8_t> out = circuit_record(f, c, c.packed_bits);
  if (out.empty()) return out;
  put_u64(out, c.extension_packing ? 1 : 0);
  put_u64(out, c.input_products.size());
  for (const auto &p : c.input_products)
    for (size_t x : p) put_var(out, x);
  return out;
}

// The circuit of a final_circuit_record REC, or null when it is malformed.
template <class F>
std::unique_ptr<Circuit<F>> circuit_of_final_record(const F &f,
                                                    const uint8_t *rec,
                                                    size_t size) {
  if (rec == nullptr) return nullptr;
  ByteReader r(rec, size);
  // The record's own part, read in place, then the additions.
  std::vector<std::pair<size_t, size_t>> packed;
  auto c = circuit_of_record(f, r, packed);
  if (c == nullptr) return nullptr;
  c->extension_packing = r.u64() != 0;
  const size_t np = r.count(3);
  for (size_t i = 0; r.ok() && i < np; ++i) {
    std::array<size_t, 3> p;
    for (size_t &x : p) x = r.var();
    c->input_products.push_back(p);
  }
  if (!r.done()) return nullptr;
  return c;
}

}  // namespace compiler
}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_RUNTIME_FILE_H_
