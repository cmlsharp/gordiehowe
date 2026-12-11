// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// A bit interpreter for differential tests against OpenSSL's independent
// SLH-DSA implementation. It also supplies the benchmark's signed instance.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_HOST_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_HOST_TESTING_H_

#include <openssl/core_names.h>
#include <openssl/evp.h>
#include <openssl/params.h>

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <stdexcept>
#include <utility>
#include <vector>

#include "gordiehowe/examples/slh_dsa/verification.h"

namespace proofs::gordiehowe::examples::slh_dsa::test {

using Bytes = std::vector<uint8_t>;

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

// The parts one after another (the circuit's n-ary concat).
inline BitString concat(const std::vector<BitString> &parts, size_t = 0) {
  BitString c;
  for (const auto &p : parts) c.v.insert(c.v.end(), p.v.begin(), p.v.end());
  return c;
}

inline void check(bool ok, const char *operation) {
  if (!ok) throw std::runtime_error(operation);
}

template <class T, auto Free>
using Owned = std::unique_ptr<T, decltype(Free)>;

struct Host {
  using Bits = BitString;
  size_t permutations = 0, sha256_blocks = 0, sha512_blocks = 0;
  bool eligible = true;
  void require(const Bits &v) { eligible &= v.v.at(0) == 1; }
  // A sort's order: sorted row k was padded row ORDER[k]; ROWS were real.
  struct Route {
    std::vector<size_t> order;
    size_t rows;
  };
  // ROWS sorted by their first KEY_BITS bits (least significant first),
  // padded to a power of two with all-ones keys, and their route.
  static std::pair<std::vector<Bits>, Route> sort_rows(const std::vector<Bits> &rows,
                                                       size_t key_bits) {
    std::vector<Bits> padded = rows;
    Bits pad{Bytes(rows.at(0).size(), 0)};
    std::fill_n(pad.v.begin(), key_bits, 1);
    padded.resize(std::bit_ceil(rows.size()), pad);
    const auto key = [&](size_t i) {
      size_t k = 0;
      for (size_t b = 0; b < key_bits; ++b) k |= size_t(padded[i].v[b]) << b;
      return k;
    };
    Route route{std::vector<size_t>(padded.size()), rows.size()};
    for (size_t i = 0; i < padded.size(); ++i) route.order[i] = i;
    std::stable_sort(route.order.begin(), route.order.end(),
                     [&](size_t a, size_t b) { return key(a) < key(b); });
    std::vector<Bits> sorted;
    for (size_t i : route.order) sorted.push_back(padded[i]);
    return {sorted, route};
  }
  // ROWS in sorted order returned to the original order.
  static std::vector<Bits> unroute(const Route &route, const std::vector<Bits> &rows) {
    std::vector<Bits> out(route.order.size());
    for (size_t k = 0; k < route.order.size(); ++k) out[route.order[k]] = rows.at(k);
    out.resize(route.rows);
    return out;
  }
  static Bits bytes(const Bytes &data) {
    Bits b;
    b.v.reserve(data.size() * 8);
    for (auto x : data)
      for (size_t j = 0; j < 8; ++j) b.v.push_back((x >> j) & 1);
    return b;
  }
  Bits shake(const Bits &b, size_t length) {
    const Bytes in = b.packed();
    Bytes out(length);
    permutations += in.size() / 136 + 1 + (length - 1) / 136;
    Owned<EVP_MD_CTX, EVP_MD_CTX_free> ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
    check(ctx && EVP_DigestInit_ex(ctx.get(), EVP_shake256(), nullptr) == 1 &&
              EVP_DigestUpdate(ctx.get(), in.data(), in.size()) == 1 &&
              EVP_DigestFinalXOF(ctx.get(), out.data(), out.size()) == 1,
          "OpenSSL SHAKE256");
    return bytes(out);
  }
  Bits seed_block(const Bits &block, bool wide) {
    ++(wide ? sha512_blocks : sha256_blocks);
    return block;
  }

  // EVP evaluates the complete standards-defined message independently of
  // the circuit's cached compression state. Count the actual circuit blocks.
  Bits sha2(const Bits &input, bool wide, const Bits *prefix) {
    const Bytes in = (prefix ? prefix->concat(input) : input).packed();
    const size_t block = wide ? 128 : 64, length_field = wide ? 16 : 8;
    const size_t blocks = (input.size() / 8 + 1 + length_field + block - 1) / block;
    (wide ? sha512_blocks : sha256_blocks) += blocks;
    Bytes out(wide ? 64 : 32);
    unsigned len = 0;
    check(EVP_Digest(in.data(), in.size(), out.data(), &len,
                     wide ? EVP_sha512() : EVP_sha256(), nullptr) == 1 &&
              len == out.size(),
          "OpenSSL SHA-2");
    return bytes(out);
  }
  std::vector<Bits> short_hashes(const std::vector<Bits> &messages, const Bits &prefix,
                                 size_t length) {
    std::vector<Bits> out;
    for (const auto &msg : messages)
      out.push_back(sha2(msg, false, &prefix).slice(0, length * 8));
    return out;
  }
  static Bits wire(const Bits &value) { return value; }
  static bool commit_hash_inputs() { return false; }
};

struct Instance {
  Bytes pk, sig, msg, ctx;
};

// OpenSSL 3.5+ creates a fresh key and signs in pure mode, including ctx.
inline Instance signed_example(Bytes msg, Bytes context, Parameters p = kShake128s) {
  const std::string alg = p.name();
  Owned<EVP_PKEY_CTX, EVP_PKEY_CTX_free> gen(
      EVP_PKEY_CTX_new_from_name(nullptr, alg.c_str(), nullptr), EVP_PKEY_CTX_free);
  check(gen && EVP_PKEY_keygen_init(gen.get()) == 1, "OpenSSL SLH keygen init");
  EVP_PKEY *raw = nullptr;
  check(EVP_PKEY_generate(gen.get(), &raw) == 1, "OpenSSL SLH keygen");
  Owned<EVP_PKEY, EVP_PKEY_free> key(raw, EVP_PKEY_free);
  Instance in{Bytes(p.key_bytes()), Bytes(p.sig_bytes()), std::move(msg), std::move(context)};
  size_t pk_len = in.pk.size(), sig_len = in.sig.size();
  check(EVP_PKEY_get_raw_public_key(key.get(), in.pk.data(), &pk_len) == 1 &&
            pk_len == in.pk.size(),
        "OpenSSL SLH public key");
  Owned<EVP_PKEY_CTX, EVP_PKEY_CTX_free> sign(
      EVP_PKEY_CTX_new_from_pkey(nullptr, key.get(), nullptr), EVP_PKEY_CTX_free);
  Owned<EVP_SIGNATURE, EVP_SIGNATURE_free> method(
      EVP_SIGNATURE_fetch(nullptr, alg.c_str(), nullptr), EVP_SIGNATURE_free);
  check(sign && method && EVP_PKEY_sign_message_init(sign.get(), method.get(), nullptr) == 1,
        "OpenSSL SLH sign init");
  if (!in.ctx.empty()) {
    OSSL_PARAM params[] = {
        OSSL_PARAM_construct_octet_string(OSSL_SIGNATURE_PARAM_CONTEXT_STRING, in.ctx.data(),
                                          in.ctx.size()),
        OSSL_PARAM_construct_end()};
    check(EVP_PKEY_CTX_set_params(sign.get(), params) == 1, "OpenSSL SLH context");
  }
  check(
      EVP_PKEY_sign(sign.get(), in.sig.data(), &sig_len, in.msg.data(), in.msg.size()) == 1 &&
          sig_len == in.sig.size(),
      "OpenSSL SLH sign");
  return in;
}

inline bool verifies(const Instance &in, size_t *perms = nullptr, Parameters p = kShake128s,
                     WotsSchedule schedule = WotsSchedule::Full, bool *eligible = nullptr) {
  Host host;
  const auto msg = host.bytes(in.msg), ctx = host.bytes(in.ctx);
  const auto root = Verification<Host>(host, p, true, schedule)
                        .root(host.bytes(in.pk), host.bytes(in.sig), msg.size() ? &msg : nullptr,
                              ctx.size() ? &ctx : nullptr);
  if (perms) *perms = host.permutations + host.sha256_blocks + host.sha512_blocks;
  const auto bytes = root.packed();
  if (eligible) *eligible = host.eligible;
  return host.eligible && std::equal(bytes.begin(), bytes.end(), in.pk.begin() + p.n);
}

// The benchmark signs fresh instances until the chosen relation applies.
// Applications that already hold a signature can choose the full circuit.
inline Instance benchmark_instance(Parameters p, Bytes msg, WotsSchedule schedule,
                                   bool first_layer_only = false) {
  for (size_t trial = 0; trial < 32; ++trial) {
    auto in = signed_example(msg, {}, p);
    if (schedule == WotsSchedule::Full) return in;
    if (first_layer_only) {
      Host host;
      Verification<Host> verifier(host, p, true, schedule);
      const auto key = host.bytes(in.pk), sig = host.bytes(in.sig), message = host.bytes(msg);
      const auto first = verifier.front(key, sig.slice(0, 8 * p.front_bytes()),
                                        msg.empty() ? nullptr : &message, nullptr);
      verifier.xmss(key, host.bytes({0, 0, 0, 0}), first,
                    sig.slice(8 * p.front_bytes(), 8 * (p.front_bytes() + p.layer_bytes())));
      if (host.eligible) return in;
    } else {
      bool eligible;
      if (verifies(in, nullptr, p, schedule, &eligible)) return in;
      if (eligible) throw std::logic_error("bounded verifier disagrees with OpenSSL signature");
    }
  }
  throw std::runtime_error("no eligible OpenSSL fixture after 32 samples");
}

}  // namespace proofs::gordiehowe::examples::slh_dsa::test
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_HOST_TESTING_H_
