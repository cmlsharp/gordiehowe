// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: what the proofs of possession of the NIST additional-signature
// candidates share (docs/signature-pop.md).
//
// A proof of possession takes a pinned verifier V with a public key pk and
// proves knowledge of a signature that V accepts. There are two relations:
//
//   Message::kPublic  statement (pk, m), witness sig:
//                     V.verify(pk, m, sig) accepts;
//   Message::kHidden  statement pk, witness (m, sig) with |m| <= MAX:
//                     V.verify(pk, m, sig) accepts.
//
// This header holds the fixture a reference implementation writes
// (analysis/signature-pop/gen_fixture.c), the bit conventions, and the
// embedding of a small binary field into a domain's field.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_COMMON_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_COMMON_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

#include <openssl/evp.h>

#include "gordiehowe/examples/shared/setup.h"

namespace proofs::gordiehowe::examples::sigpop {

using ByteVec = std::vector<uint8_t>;

// Which of the two relations a system proves.
enum class Message { kPublic, kHidden };
inline const char *message_name(Message m) {
  return m == Message::kPublic ? "public" : "hidden";
}

// The profile of the one binary domain H of a proof of possession at the
// parameter set P: the field's defaults at the per-round target of the
// repository's other proofs of possession (param_sets.h's
// lattice_emulated: 2^-123 at v2, 2^-251 at v2q, the set's own otherwise).
template <class P>
auto hash_profile(const HashEnv<P> &env) {
  return domain_profile<P>(env.hf, env.rsh, P::kFormat.lattice_emulated.hash);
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

// The bits of BYTES as field elements: bit 8 m + i is bit i of byte m.
template <class F>
std::vector<typename F::Elt> byte_bits(const F &f, const ByteVec &bytes) {
  std::vector<typename F::Elt> out;
  out.reserve(8 * bytes.size());
  for (uint8_t b : bytes)
    for (unsigned i = 0; i < 8; ++i)
      out.push_back((b >> i) & 1 ? f.one() : f.zero());
  return out;
}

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

// The embedding of K in the binary field F, and the packing of [F : K]
// elements of K into one element of F.
//
// root is a root of K's modulus in F, so the F_2-linear map that sends the
// polynomial sum_b a_b X^b to sum_b a_b root^b is a field embedding
// (embed). For the generator x of F over GF(2), 1, x, ..., x^(d-1) with
// d = [F : K] is a basis of F over the image of K (x has degree d over it),
// so sum_k x^k embed(a_k) = sum_k x^k embed(b_k) exactly when a = b: an
// equation between packed values is d equations in K.
template <class F>
struct Embedding {
  using E = typename F::Elt;
  SmallField k;
  size_t width;  // [F : K]
  E root;
  std::vector<E> embed;  // 2^bits
  std::vector<E> shift;  // x^0 .. x^(width-1)

  Embedding(const F &f, SmallField field)
      : k(field), width(F::kBits / field.bits), embed(field.size()) {
    // The modulus has all its roots in GF(2^bits), a subfield of GF(2^16),
    // F's designated subfield, whose elements are of_scalar(0..65535).
    bool found = false;
    for (unsigned n = 2; n < 65536 && !found; ++n) {
      const E x = f.of_scalar(n);
      E pow = f.one(), y = f.zero();
      for (unsigned b = 0; b <= k.bits; ++b) {
        if ((k.modulus >> b) & 1) f.add(y, pow);
        pow = f.mulf(pow, x);
      }
      if (y == f.zero()) {
        root = x;
        found = true;
      }
    }
    if (!found) throw std::runtime_error("no root of the small field's modulus");
    embed[0] = f.zero();
    E pow = f.one();
    for (unsigned b = 0; b < k.bits; ++b) {
      for (unsigned a = 0; a < (1u << b); ++a)
        embed[a + (1u << b)] = f.addf(embed[a], pow);
      pow = f.mulf(pow, root);
    }
    const E x = f.of_scalar_field(2);
    pow = f.one();
    for (size_t i = 0; i < width; ++i) {
      shift.push_back(pow);
      pow = f.mulf(pow, x);
    }
  }
  // x^POS embed(A).
  E packed(const F &f, size_t pos, uint8_t a) const {
    return f.mulf(shift[pos], embed[a]);
  }
  // Test: the embedding is multiplicative on every pair, and the width * bits
  // coordinates x^i root^b are independent over GF(2).
  void check(const F &f) const {
    for (unsigned i = 0; i < k.size(); ++i)
      for (unsigned j = 0; j < k.size(); ++j)
        if (f.mulf(embed[i], embed[j]) != embed[k.mul(uint8_t(i), uint8_t(j))])
          throw std::runtime_error("the small-field embedding is not a "
                                   "homomorphism");
    std::vector<E> pivots(F::kBits, f.zero());
    for (size_t q = 0; q < width; ++q)
      for (unsigned b = 0; b < k.bits; ++b) {
        E column = packed(f, q, uint8_t(1u << b));
        bool independent = false;
        for (size_t t = 0; t < F::kBits && !independent; ++t) {
          if (!column[t]) continue;
          if (pivots[t] == f.zero()) {
            pivots[t] = column;
            independent = true;
          } else {
            f.add(column, pivots[t]);
          }
        }
        if (!independent)
          throw std::runtime_error("dependent packed coordinates");
      }
  }
};

}  // namespace proofs::gordiehowe::examples::sigpop

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_COMMON_H_
