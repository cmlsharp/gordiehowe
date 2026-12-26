// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Test support for the SLH-DSA proof of possession: verification.h's program
// on plain bits with OpenSSL's hashes (Host), which checks the program
// against OpenSSL's own signatures, and OpenSSL's signer, whose keys and
// signatures are fixed by a seed. The targets that include it link
// OpenSSL::Crypto (3.5 or later).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_TESTING_H_

#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/params.h>

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/examples/slh_dsa/verification.h"

namespace proofs::gordiehowe::examples::slh_dsa::support {

using Bytes = std::vector<uint8_t>;

// A bit string with the operations of Expr<F, Bit> the program uses, one
// byte per bit.
struct BitString {
  Bytes v;
  size_t size() const { return v.size(); }
  BitString flat() const { return *this; }
  BitString at(size_t i) const { return {{v.at(i)}}; }
  BitString slice(size_t a, size_t b) const { return {Bytes(v.begin() + a, v.begin() + b)}; }
  BitString concat(const BitString &b) const {
    BitString c = *this;
    c.v.insert(c.v.end(), b.v.begin(), b.v.end());
    return c;
  }
  BitString reindex(const std::vector<size_t> &ix) const {
    BitString c;
    for (auto i : ix) c.v.push_back(v.at(i));
    return c;
  }
  BitString operator~() const {
    BitString c = *this;
    for (auto &x : c.v) x ^= 1;
    return c;
  }
  BitString operator+(const BitString &b) const {
    if (size() != b.size()) throw std::logic_error("xor shape");
    BitString c = *this;
    for (size_t i = 0; i < size(); ++i) c.v[i] ^= b.v[i];
    return c;
  }
  BitString operator&(const BitString &b) const {
    if (size() != 1 && size() != b.size()) throw std::logic_error("and shape");
    BitString c = b;
    for (size_t i = 0; i < c.size(); ++i) c.v[i] &= v[size() == 1 ? 0 : i];
    return c;
  }
  BitString mux(const BitString &t, const BitString &f) const {
    if (size() != 1 || t.size() != f.size()) throw std::logic_error("mux shape");
    const uint8_t mask = uint8_t(0) - v.at(0);
    BitString c = f;
    for (size_t i = 0; i < c.size(); ++i) c.v[i] ^= (c.v[i] ^ t.v[i]) & mask;
    return c;
  }
  Bytes packed() const {
    if (size() % 8) throw std::logic_error("non-byte hash input");
    Bytes b(size() / 8);
    for (size_t i = 0; i < size(); ++i) b[i / 8] |= v[i] << (i % 8);
    return b;
  }
};

inline void check(bool ok, const char *operation) {
  if (!ok) throw std::runtime_error(std::string(operation) + " failed");
}

template <class T, auto Free>
using Owned = std::unique_ptr<T, decltype(Free)>;

// Verification's backend on plain bits. blocks counts the compressions or
// permutations the relation proves for the same program.
struct Host {
  using Bits = BitString;
  size_t blocks = 0;
  static Bits bytes(const Bytes &data) {
    Bits b;
    b.v.reserve(data.size() * 8);
    for (auto x : data)
      for (size_t j = 0; j < 8; ++j) b.v.push_back((x >> j) & 1);
    return b;
  }
  Bits shake(const Bits &input, size_t length) {
    const Bytes in = input.packed();
    Bytes out(length);
    blocks += in.size() / 136 + 1 + (length - 1) / 136;
    Owned<EVP_MD_CTX, EVP_MD_CTX_free> ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
    check(ctx && EVP_DigestInit_ex(ctx.get(), EVP_shake256(), nullptr) == 1 &&
              EVP_DigestUpdate(ctx.get(), in.data(), in.size()) == 1 &&
              EVP_DigestFinalXOF(ctx.get(), out.data(), out.size()) == 1,
          "OpenSSL SHAKE256");
    return bytes(out);
  }
  // The block itself stands for the chaining value after it: OpenSSL then
  // hashes the whole message.
  Bits seed_block(const Bits &block) {
    ++blocks;
    return block;
  }
  Bits sha256(const Bits &input, const Bits *prefix) {
    const Bytes in = (prefix ? prefix->concat(input) : input).packed();
    blocks += (input.size() / 8 + 1 + 8 + 63) / 64;
    Bytes out(32);
    unsigned len = 0;
    check(EVP_Digest(in.data(), in.size(), out.data(), &len, EVP_sha256(),
                     nullptr) == 1 &&
              len == out.size(),
          "OpenSSL SHA-256");
    return bytes(out);
  }
  std::vector<Bits> short_hashes(const std::vector<Bits> &messages, const Bits &prefix,
                                 size_t length) {
    std::vector<Bits> out;
    for (const auto &msg : messages)
      out.push_back(sha256(msg, &prefix).slice(0, length * 8));
    return out;
  }
  static Bits wire(const Bits &value) { return value; }
};

// A public key, a signature under it, and the signed message and context.
struct Instance {
  Bytes pk, sig, msg, ctx;
};

// The bytes 0, 1, ..., N - 1.
inline Bytes counting_bytes(size_t n) {
  Bytes b(n);
  for (size_t i = 0; i < n; ++i) b[i] = uint8_t(i);
  return b;
}

// OpenSSL's deterministic pure signature on MSG under CONTEXT by the key of
// the seed 00 01 .. at the set P (SK.seed || SK.prf || PK.seed).
inline Instance signed_example(const Parameters &p, Bytes msg, Bytes context) {
  Owned<EVP_PKEY_CTX, EVP_PKEY_CTX_free> gen(
      EVP_PKEY_CTX_new_from_name(nullptr, p.name, nullptr), EVP_PKEY_CTX_free);
  check(gen && EVP_PKEY_keygen_init(gen.get()) == 1, "OpenSSL SLH-DSA keygen init");
  Bytes seed = counting_bytes(3 * p.n);
  OSSL_PARAM seed_param[] = {
      OSSL_PARAM_construct_octet_string(OSSL_PKEY_PARAM_SLH_DSA_SEED, seed.data(),
                                        seed.size()),
      OSSL_PARAM_construct_end()};
  check(EVP_PKEY_CTX_set_params(gen.get(), seed_param) == 1, "OpenSSL SLH-DSA seed");
  EVP_PKEY *raw = nullptr;
  check(EVP_PKEY_generate(gen.get(), &raw) == 1, "OpenSSL SLH-DSA keygen");
  Owned<EVP_PKEY, EVP_PKEY_free> key(raw, EVP_PKEY_free);
  Instance in{Bytes(p.key_bytes()), Bytes(p.sig_bytes()), std::move(msg), std::move(context)};
  size_t pk_len = in.pk.size(), sig_len = in.sig.size();
  check(EVP_PKEY_get_raw_public_key(key.get(), in.pk.data(), &pk_len) == 1 &&
            pk_len == in.pk.size(),
        "OpenSSL SLH-DSA public key");
  Owned<EVP_PKEY_CTX, EVP_PKEY_CTX_free> sign(
      EVP_PKEY_CTX_new_from_pkey(nullptr, key.get(), nullptr), EVP_PKEY_CTX_free);
  Owned<EVP_SIGNATURE, EVP_SIGNATURE_free> method(
      EVP_SIGNATURE_fetch(nullptr, p.name, nullptr), EVP_SIGNATURE_free);
  int deterministic = 1;
  OSSL_PARAM sign_params[] = {
      OSSL_PARAM_construct_int(OSSL_SIGNATURE_PARAM_DETERMINISTIC, &deterministic),
      OSSL_PARAM_construct_end()};
  check(sign && method &&
            EVP_PKEY_sign_message_init(sign.get(), method.get(), sign_params) == 1,
        "OpenSSL SLH-DSA sign init");
  if (!in.ctx.empty()) {
    OSSL_PARAM params[] = {
        OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_CONTEXT_STRING, in.ctx.data(),
                                          in.ctx.size()),
        OSSL_PARAM_construct_end()};
    check(EVP_PKEY_CTX_set_params(sign.get(), params) == 1, "OpenSSL SLH-DSA context");
  }
  check(
      EVP_PKEY_sign(sign.get(), in.sig.data(), &sig_len, in.msg.data(), in.msg.size()) == 1 &&
          sig_len == in.sig.size(),
      "OpenSSL SLH-DSA sign");
  return in;
}

// The benches' example at the set P: the message 00 01 .. 1f under the
// empty context.
inline Instance benchmark_example(const Parameters &p) {
  return signed_example(p, counting_bytes(32), {});
}

// Whether the program accepts IN at the set P; BLOCKS receives its
// compressions or permutations.
inline bool verifies(const Parameters &p, const Instance &in,
                     size_t *blocks = nullptr) {
  Host host;
  const auto msg = host.bytes(in.msg), ctx = host.bytes(in.ctx);
  const auto root = Verification<Host>(host, p).root(host.bytes(in.pk), host.bytes(in.sig),
                                                     msg.size() ? &msg : nullptr,
                                                     ctx.size() ? &ctx : nullptr);
  if (blocks) *blocks = host.blocks;
  const auto bytes = root.packed();
  return std::equal(bytes.begin(), bytes.end(), in.pk.begin() + p.n);
}

}  // namespace proofs::gordiehowe::examples::slh_dsa::support
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SLH_DSA_TESTING_H_
