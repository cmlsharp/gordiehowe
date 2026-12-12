// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the host side that the proofs of possession of the NIST
// additional-signature candidates share (docs/signature-pop.md), free of
// the proof system's headers so that a scheme's host verifier compiles and
// is tested on its own: the fixture a reference implementation writes
// (analysis/signature-pop/gen_fixture.c), the XOFs, AES-128 with the
// advice its in-circuit form needs, and the small binary fields.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_HOST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_HOST_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include <openssl/evp.h>

namespace proofs::gordiehowe::examples::sigpop {

using ByteVec = std::vector<uint8_t>;

// Which of the two relations a system proves.
enum class Message { kPublic, kHidden };
inline const char *message_name(Message m) {
  return m == Message::kPublic ? "public" : "hidden";
}

// One key, message and detached signature from a reference implementation.
struct Fixture {
  std::string algorithm;
  ByteVec pk, msg, sig;
  bool sig_first = false;

  static Fixture read(const std::string &path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) throw std::runtime_error("fixture " + path + ": cannot open");
    auto bytes = [&](size_t n) {
      ByteVec b(n);
      if (n && !in.read(reinterpret_cast<char *>(b.data()), n))
        throw std::runtime_error("fixture " + path + ": truncated");
      return b;
    };
    auto field = [&] {
      const ByteVec l = bytes(4);
      const size_t n = size_t(l[0]) | size_t(l[1]) << 8 | size_t(l[2]) << 16 |
                       size_t(l[3]) << 24;
      if (n > (size_t{1} << 28))
        throw std::runtime_error("fixture " + path + ": a field too long");
      return bytes(n);
    };
    const ByteVec head = bytes(8);
    if (head != ByteVec{'G', 'H', 'S', 'P', 1, 0, 0, 0})
      throw std::runtime_error("fixture " + path + ": not a version-1 fixture");
    Fixture f;
    const ByteVec name = field();
    f.algorithm.assign(name.begin(), name.end());
    f.pk = field();
    f.msg = field();
    f.sig = field();
    f.sig_first = bytes(1)[0] != 0;
    if (in.peek() != std::ifstream::traits_type::eof())
      throw std::runtime_error("fixture " + path + ": trailing bytes");
    return f;
  }
};

// SHAKE256(IN) and SHAKE128(IN) squeezed to OUT_BYTES, on the host (OpenSSL).
inline ByteVec xof(const EVP_MD *md, const ByteVec &in, size_t out_bytes) {
  ByteVec out(out_bytes);
  EVP_MD_CTX *ctx = EVP_MD_CTX_new();
  const bool ok = ctx != nullptr && EVP_DigestInit_ex(ctx, md, nullptr) == 1 &&
                  EVP_DigestUpdate(ctx, in.data(), in.size()) == 1 &&
                  EVP_DigestFinalXOF(ctx, out.data(), out.size()) == 1;
  EVP_MD_CTX_free(ctx);
  if (!ok) throw std::runtime_error("the host XOF failed");
  return out;
}
inline ByteVec shake256(const ByteVec &in, size_t out_bytes) {
  return xof(EVP_shake256(), in, out_bytes);
}
inline ByteVec shake128(const ByteVec &in, size_t out_bytes) {
  return xof(EVP_shake128(), in, out_bytes);
}
// SHA3-256(IN) and SHA3-512(IN), on the host (OpenSSL).
inline ByteVec digest(const EVP_MD *md, const ByteVec &in) {
  ByteVec out(size_t(EVP_MD_get_size(md)));
  unsigned len = 0;
  EVP_MD_CTX *ctx = EVP_MD_CTX_new();
  const bool ok = ctx != nullptr && EVP_DigestInit_ex(ctx, md, nullptr) == 1 &&
                  EVP_DigestUpdate(ctx, in.data(), in.size()) == 1 &&
                  EVP_DigestFinal_ex(ctx, out.data(), &len) == 1 &&
                  len == out.size();
  EVP_MD_CTX_free(ctx);
  if (!ok) throw std::runtime_error("the host hash failed");
  return out;
}
inline ByteVec sha3_256(const ByteVec &in) { return digest(EVP_sha3_256(), in); }
inline ByteVec sha3_512(const ByteVec &in) { return digest(EVP_sha3_512(), in); }

// A binary field K = GF(2)[X] / (MODULUS) of 2^BITS elements (BITS = 4 or
// 8), an element the bits of its polynomial: the reference implementations'
// representation.
struct SmallField {
  unsigned bits;
  unsigned modulus;  // with its leading term: 0x13, 0x11b
  constexpr unsigned size() const { return 1u << bits; }
  constexpr uint8_t mul(uint8_t a, uint8_t b) const {
    unsigned r = 0, x = a;
    for (unsigned i = 0; i < bits; ++i) {
      if ((b >> i) & 1) r ^= x;
      x <<= 1;
      if (x >> bits) x ^= modulus;
    }
    return uint8_t(r);
  }
};
// GF(16) = GF(2)[X] / (X^4 + X + 1) and the AES field GF(256).
inline constexpr SmallField kGF16{4, 0x13};
inline constexpr SmallField kGF256{8, 0x11b};

// AES-128-CTR under KEY from the counter block IV, N bytes (OpenSSL): the
// counter is the whole block, big-endian. With a zero IV this is the
// public-key expansion of UOV and MAYO, whose counter never wraps.
inline ByteVec aes128_ctr(const uint8_t *key, const uint8_t *iv, size_t n) {
  ByteVec out(n), zero(n, 0);
  std::unique_ptr<EVP_CIPHER_CTX, decltype(&EVP_CIPHER_CTX_free)> ctx(
      EVP_CIPHER_CTX_new(), EVP_CIPHER_CTX_free);
  int len = 0, tail = 0;
  if (!ctx ||
      EVP_EncryptInit_ex(ctx.get(), EVP_aes_128_ctr(), nullptr, key, iv) != 1 ||
      EVP_EncryptUpdate(ctx.get(), out.data(), &len, zero.data(), int(n)) != 1 ||
      EVP_EncryptFinal_ex(ctx.get(), out.data() + len, &tail) != 1 ||
      size_t(len + tail) != n)
    throw std::runtime_error("AES-128-CTR failed");
  return out;
}
inline ByteVec aes128_ctr(const uint8_t *key, size_t n) {
  const uint8_t iv[16] = {0};
  return aes128_ctr(key, iv, n);
}

// AES-128 (FIPS 197) on bytes, with the advice of its in-circuit form
// (aes.h): every S-box input and its inverse in GF(2^8), 0 for 0.
namespace aes {

using Block = std::array<uint8_t, 16>;

constexpr uint8_t xtime(uint8_t b) {
  return uint8_t((unsigned(b) << 1) ^ ((b >> 7) * 0x1b));
}
constexpr uint8_t mul(uint8_t a, uint8_t b) {
  uint8_t p = 0;
  for (unsigned i = 0; i < 8; ++i) {
    if (b & 1) p ^= a;
    a = xtime(a);
    b >>= 1;
  }
  return p;
}
constexpr uint8_t inverse(uint8_t b) {
  uint8_t inv = 1, a = b;
  for (unsigned e = 254; e; e >>= 1) {
    if (e & 1) inv = mul(inv, a);
    a = mul(a, a);
  }
  return b == 0 ? 0 : inv;
}
constexpr uint8_t rotl8(uint8_t x, unsigned k) {
  return uint8_t((x << k) | (x >> (8 - k)));
}
// The S-box's affine map of the inverse.
constexpr uint8_t affine(uint8_t inv) {
  return inv ^ rotl8(inv, 1) ^ rotl8(inv, 2) ^ rotl8(inv, 3) ^ rotl8(inv, 4) ^
         0x63;
}
inline const std::array<uint8_t, 256> &inverses() {
  static const std::array<uint8_t, 256> t = [] {
    std::array<uint8_t, 256> v{};
    for (unsigned i = 0; i < 256; ++i) v[i] = inverse(uint8_t(i));
    return v;
  }();
  return t;
}

// The S-box inputs and their inverses of one batch of encryptions under one
// key, in the order the in-circuit form lists them: the schedule's forty,
// then round r's sixteen per block, block after block, r = 0..9.
struct Trace {
  ByteVec x, y;
};

// The eleven round keys of KEY; the schedule's forty S-box inputs and their
// inverses are appended to TRACE.
inline std::array<Block, 11> expand(const Block &key, Trace *trace = nullptr) {
  const auto &inv = inverses();
  std::array<Block, 11> rk;
  rk[0] = key;
  uint8_t rc = 1;
  for (unsigned round = 1; round <= 10; ++round) {
    Block &w = rk[round];
    const Block &last = rk[round - 1];
    for (unsigned j = 0; j < 4; ++j) {
      const uint8_t x = last[12 + (j + 1) % 4], y = inv[x];
      if (trace) {
        trace->x.push_back(x);
        trace->y.push_back(y);
      }
      w[j] = last[j] ^ affine(y) ^ (j ? 0 : rc);
    }
    for (unsigned i = 4; i < 16; ++i) w[i] = last[i] ^ w[i - 4];
    rc = xtime(rc);
  }
  return rk;
}
// AES-128 of the block X under the round keys RK. Round r's sixteen S-box
// inputs and inverses are appended to ROUNDS[r].
inline Block encrypt(const std::array<Block, 11> &rk, const Block &x,
                     std::array<Trace, 10> *rounds = nullptr) {
  const auto &inv = inverses();
  Block s = x;
  for (unsigned j = 0; j < 16; ++j) s[j] ^= rk[0][j];
  for (unsigned round = 1; round <= 10; ++round) {
    Block b;
    for (auto &v : s) {
      const uint8_t y = inv[v];
      if (rounds) {
        (*rounds)[round - 1].x.push_back(v);
        (*rounds)[round - 1].y.push_back(y);
      }
      v = affine(y);
    }
    for (unsigned c = 0; c < 4; ++c)
      for (unsigned r = 0; r < 4; ++r) b[4 * c + r] = s[4 * ((c + r) % 4) + r];
    s = b;
    if (round != 10) {
      for (unsigned c = 0; c < 4; ++c) {
        const uint8_t *p = &b[4 * c];
        const uint8_t sum = p[0] ^ p[1] ^ p[2] ^ p[3];
        for (unsigned r = 0; r < 4; ++r)
          s[4 * c + r] = p[r] ^ sum ^ xtime(p[r] ^ p[(r + 1) % 4]);
      }
    }
    for (unsigned j = 0; j < 16; ++j) s[j] ^= rk[round][j];
  }
  return s;
}
// The trace of the encryptions of BLOCKS under KEY, the round keys to RK.
inline Trace trace(const Block &key, const std::vector<Block> &blocks,
                   std::array<Block, 11> *rk_out = nullptr) {
  Trace t;
  const auto rk = expand(key, &t);
  std::array<Trace, 10> rounds;
  for (const Block &b : blocks) encrypt(rk, b, &rounds);
  for (const Trace &r : rounds) {
    t.x.insert(t.x.end(), r.x.begin(), r.x.end());
    t.y.insert(t.y.end(), r.y.begin(), r.y.end());
  }
  if (rk_out) *rk_out = rk;
  return t;
}

}  // namespace aes

}  // namespace proofs::gordiehowe::examples::sigpop

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_HOST_H_
