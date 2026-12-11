// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the SHA-2 family (sha2.h). The host reference against FIPS
// 180-4's example vectors and OpenSSL for SHA-224, SHA-256, SHA-384,
// SHA-512 and SHA-512/256, and from a midstate; proofs of each function's
// one- and two-block vectors in domain H of every published profile, of a
// digest continued from a public midstate, of blocks compressed in lanes
// from one shared state, and rejection of a changed committed word, a
// wrong midstate and a wrong digest.

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "gordiehowe/lib/sha2.h"
#include "gordiehowe/tests/gordiehowe_sha256_test.h"
#include "openssl/evp.h"
#include "params/param_sets_testing.h"
#include "random/secure_random_engine.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

namespace s2 = lib::sha2;

const s2::Variant *const kVariants[] = {&s2::kSha224, &s2::kSha256,
                                        &s2::kSha384, &s2::kSha512,
                                        &s2::kSha512_256};

std::vector<uint8_t> bytes(const std::string &s) {
  return std::vector<uint8_t>(s.begin(), s.end());
}
std::vector<uint8_t> unhex(const std::string &h) {
  std::vector<uint8_t> out;
  for (size_t i = 0; i < h.size(); i += 2)
    out.push_back(uint8_t(std::stoul(h.substr(i, 2), nullptr, 16)));
  return out;
}

// FIPS 180-4's example messages (NIST CSRC "Examples with intermediate
// values"): the empty message, "abc" (one block), and the 448-bit and
// 896-bit messages (two blocks at 32-bit and 64-bit words).
const std::string kTwo32 =
    "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
const std::string kTwo64 =
    "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmn"
    "hijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
struct Vector {
  const s2::Variant *v;
  std::string msg, digest;
};
const std::vector<Vector> kVectors = {
    {&s2::kSha224, "",
     "d14a028c2a3a2bc9476102bb288234c415a2b01f828ea62ac5b3e42f"},
    {&s2::kSha224, "abc",
     "23097d223405d8228642a477bda255b32aadbce4bda0b3f7e36c9da7"},
    {&s2::kSha224, kTwo32,
     "75388b16512776cc5dba5da1fd890150b0c6455cb4f58b1952522525"},
    {&s2::kSha256, "",
     "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},
    {&s2::kSha256, "abc",
     "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"},
    {&s2::kSha256, kTwo32,
     "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"},
    {&s2::kSha384, "",
     "38b060a751ac96384cd9327eb1b1e36a21fdb71114be07434c0cc7bf63f6e1da"
     "274edebfe76f65fbd51ad2f14898b95b"},
    {&s2::kSha384, "abc",
     "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed"
     "8086072ba1e7cc2358baeca134c825a7"},
    {&s2::kSha384, kTwo64,
     "09330c33f71147e83d192fc782cd1b4753111b173b3b05d22fa08086e3b0f712"
     "fcc7c71a557e2db966c3e9fa91746039"},
    {&s2::kSha512, "",
     "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
     "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"},
    {&s2::kSha512, "abc",
     "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
     "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"},
    {&s2::kSha512, kTwo64,
     "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018"
     "501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"},
    {&s2::kSha512_256, "",
     "c672b8d1ef56ed28ab87c3622c5114069bdd3ad7b8f9737498d0c01ecef0967a"},
    {&s2::kSha512_256, "abc",
     "53048e2681941ef99b2e29b76b4c7dabe4c2d0c634fc6d46e0e2f13107e7af23"},
    {&s2::kSha512_256, kTwo64,
     "3928e184fb8690f840da3988121d31be65cb9d3ef83ee6146feac861e19b563a"},
};

std::vector<uint8_t> openssl_digest(const s2::Variant &v,
                                    const std::vector<uint8_t> &m) {
  const EVP_MD *md = &v == &s2::kSha224   ? EVP_sha224()
                     : &v == &s2::kSha256 ? EVP_sha256()
                     : &v == &s2::kSha384 ? EVP_sha384()
                     : &v == &s2::kSha512 ? EVP_sha512()
                                          : EVP_sha512_256();
  std::vector<uint8_t> d(EVP_MAX_MD_SIZE);
  unsigned n = 0;
  EXPECT_EQ(1, EVP_Digest(m.data(), m.size(), d.data(), &n, md, nullptr));
  d.resize(n);
  return d;
}

TEST(GordieHoweSha2, HostNistVectors) {
  for (const Vector &t : kVectors)
    EXPECT_EQ(s2::host_digest(*t.v, bytes(t.msg)), unhex(t.digest))
        << t.v->name << " '" << t.msg << "'";
}

// Lengths about each block boundary and the length field's.
TEST(GordieHoweSha2, HostMatchesOpenSSL) {
  for (const s2::Variant *v : kVariants) {
    const size_t B = v->block_bytes(), L = v->length_bytes();
    for (size_t n : {size_t(0), size_t(1), B - L - 1, B - L, B - 1, B, B + 1,
                     2 * B - L, 3 * B + 7}) {
      const auto m = message(n, 11 + uint32_t(n));
      EXPECT_EQ(s2::host_digest(*v, m), openssl_digest(*v, m))
          << v->name << " " << n;
      EXPECT_EQ(s2::blocks_of(*v, n) * B, s2::padding(*v, n).size())
          << v->name << " " << n;
    }
  }
}

// A digest continued from the chaining value after whole blocks of a
// prefix (the prefix counted in the length) equals the whole message's.
TEST(GordieHoweSha2, HostMidstate) {
  for (const s2::Variant *v : kVariants) {
    const auto prefix = message(2 * v->block_bytes(), 5);
    const auto mid = v->word == 32 ? s2::host_state<uint32_t>(*v, prefix)
                                   : s2::host_state<uint64_t>(*v, prefix);
    for (size_t n : {size_t(0), size_t(3), v->block_bytes() + 5}) {
      const auto tail = message(n, 6 + uint32_t(n));
      auto all = prefix;
      all.insert(all.end(), tail.begin(), tail.end());
      EXPECT_EQ(s2::host_digest(*v, tail, mid.data(), prefix.size()),
                openssl_digest(*v, all))
          << v->name << " " << n;
    }
  }
}

template <class P>
class GordieHoweSha2System : public ::testing::Test {};
TYPED_TEST_SUITE(GordieHoweSha2System, param_sets::Profiles,
                 param_sets::ProfileName);

// The bits of chaining-value words H, each of V's width, low bit first.
template <class E>
std::vector<typename E::Elt> word_bits(const E &env, const s2::Variant &v,
                                       const std::vector<uint64_t> &h) {
  std::vector<typename E::Elt> out;
  for (uint64_t x : h)
    for (size_t p = 0; p < v.word; ++p)
      out.push_back((x >> p) & 1 ? env.f.one() : env.f.zero());
  return out;
}

// V(m) of a private message M to a public digest, the message's first
// PRIOR bytes (whole blocks) absorbed into a public midstate when PRIOR > 0.
template <class P>
struct Sha2System : ShaEnv<P> {
  using E = ShaEnv<P>;
  using typename E::Elt;
  using typename E::HF;
  using typename E::Sys;
  const s2::Variant &v;
  Sys cs{"gh-sha2"};
  std::vector<uint8_t> msg;
  size_t prior;
  Ref<HF, Bit, Committed> m, out;
  Ref<HF, Bit, Public> want, mid;

  Sha2System(const s2::Variant &vv, std::vector<uint8_t> mm, size_t pr = 0)
      : v(vv), msg(std::move(mm)), prior(pr) {
    auto &H = cs.domain(this->profile(), "H");
    m = H.priv(Bit{}, "msg", 8 * (msg.size() - prior));
    want = H.pub(Bit{}, "digest", 8 * v.digest_bytes);
    if (prior == 0) {
      out = s2::digest(H, "sha", v, m);
    } else {
      mid = H.pub(Bit{}, "mid", 8 * v.word);
      out = s2::digest(
          H, "sha", v, m,
          s2::continuing(Expr<HF, Bit>(mid).reshape({8, v.word})), prior);
    }
    check_digest("digest", out, want);
  }
  std::vector<uint64_t> midstate() const {
    const std::vector<uint8_t> p(msg.begin(), msg.begin() + prior);
    return v.word == 32 ? s2::host_state<uint32_t>(v, p)
                        : s2::host_state<uint64_t>(v, p);
  }
  typename Sys::Assignment statement(const std::vector<uint8_t> &digest,
                                     const std::vector<uint64_t> &h) const {
    typename Sys::Assignment st;
    st.set(want, this->bits(digest));
    if (prior > 0) st.set(mid, word_bits(*this, v, h));
    return st;
  }
  typename Sys::Assignment statement(const std::vector<uint8_t> &digest) const {
    return statement(digest, midstate());
  }
  typename Sys::Assignment witness() const {
    typename Sys::Assignment w;
    w.set(m, this->bits(std::vector<uint8_t>(msg.begin() + prior, msg.end())));
    return w;
  }
};

// Each function's one- and two-block vectors (the private message
// nonempty), and the digest with one bit changed.
TYPED_TEST(GordieHoweSha2System, NistVectorsVerify) {
  for (const Vector &t : kVectors) {
    if (t.msg.empty()) continue;
    Sha2System<TypeParam> s(*t.v, bytes(t.msg));
    auto comp = compile(s.cs);
    const auto d = unhex(t.digest);
    auto prep = comp->prepare(s.statement(d));
    SecureRandomEngine rng;
    const auto proof = prep.prove(s.witness(), rng);
    EXPECT_TRUE(prep.verify(proof)) << t.v->name << " " << t.msg.size();
    auto bad = d;
    bad.back() ^= 0x80;
    EXPECT_FALSE(comp->prepare(s.statement(bad)).verify(proof))
        << "wrong digest " << t.v->name << " " << t.msg.size();
  }
}

// A digest continued from a public midstate (one block of the message
// absorbed): the whole message's digest verifies; another midstate does
// not.
TYPED_TEST(GordieHoweSha2System, MidstateVerifies) {
  for (const s2::Variant *v : {&s2::kSha256, &s2::kSha512}) {
    const auto msg = message(v->block_bytes() + 21, 8);
    Sha2System<TypeParam> s(*v, msg, v->block_bytes());
    auto comp = compile(s.cs);
    const auto d = openssl_digest(*v, msg);
    auto prep = comp->prepare(s.statement(d));
    SecureRandomEngine rng;
    const auto proof = prep.prove(s.witness(), rng);
    EXPECT_TRUE(prep.verify(proof)) << v->name;
    auto other = s.midstate();
    other[3] ^= 1;
    EXPECT_FALSE(comp->prepare(s.statement(d, other)).verify(proof))
        << "wrong midstate " << v->name;
  }
}

// Three private blocks compressed in lanes from one public state: each
// lane's output equals the host's compression of its block.
TYPED_TEST(GordieHoweSha2System, LanesVerify) {
  using E = ShaEnv<TypeParam>;
  using HF = typename E::HF;
  for (const s2::Variant *v : {&s2::kSha224, &s2::kSha384}) {
    E env;
    typename E::Sys cs{"gh-sha2-lanes"};
    auto &H = cs.domain(env.profile(), "H");
    const size_t B = v->block_bytes(), nl = 3;
    const auto blocks = message(nl * B, 4);
    const auto state = v->initial();
    const auto st = H.pub(Bit{}, "state", 8 * v->word);
    const auto bl = H.priv(Bit{}, "blocks", 8 * nl * B);
    const auto want = H.pub(Bit{}, "outs", nl * 8 * v->word);
    const Expr<HF, Bit> out =
        s2::lanes(H, "sha", *v, Expr<HF, Bit>(bl).reshape({nl, 8 * B}),
                  Expr<HF, Bit>(st).reshape({8, v->word}));
    assert_equal(out.flat(), want, "outs").pin(Placement::kCircuit);
    std::vector<uint64_t> outs;
    for (size_t j = 0; j < nl; ++j) {
      const std::vector<uint8_t> b(blocks.begin() + B * j,
                                   blocks.begin() + B * (j + 1));
      const auto h = v->word == 32
                         ? s2::host_state<uint32_t>(*v, b, state.data())
                         : s2::host_state<uint64_t>(*v, b, state.data());
      outs.insert(outs.end(), h.begin(), h.end());
    }
    auto comp = compile(cs);
    auto statement = [&](const std::vector<uint64_t> &o) {
      typename E::Sys::Assignment a;
      a.set(st, word_bits(env, *v, state));
      a.set(want, word_bits(env, *v, o));
      return a;
    };
    typename E::Sys::Assignment w;
    w.set(bl, env.bits(blocks));
    auto prep = comp->prepare(statement(outs));
    SecureRandomEngine rng;
    const auto proof = prep.prove(w, rng);
    EXPECT_TRUE(prep.verify(proof)) << v->name;
    auto bad = outs;
    bad[8 + 2] ^= 4;
    EXPECT_FALSE(comp->prepare(statement(bad)).verify(proof))
        << "wrong lane output " << v->name;
  }
}

// The committed family a (a working variable) with one bit changed, in
// the prover's values: rejected, at each word width.
TYPED_TEST(GordieHoweSha2System, TamperedFamilyRejects) {
  using T = Sha2System<TypeParam>;
  for (const s2::Variant *v : {&s2::kSha256, &s2::kSha512}) {
    const auto msg = bytes(kTwo64);
    T s(*v, msg);
    auto comp = compile(s.cs);
    const auto &N = s.out.g->nodes;
    const auto &f = s.f;
    auto accepts = [&](bool flip) {
      auto prep = comp->prepare(s.statement(openssl_digest(*v, msg)));
      typename T::Sys::ProveOptions opt;
      opt.require_satisfied = false;
      size_t hits = 0;
      opt.tamper = [&](size_t id, typename T::Sys::Value &x) {
        const std::string &nm = N.at(id).name;
        if (nm != "sha.a" && nm != "sha.a.words") return;
        ++hits;
        if (!flip) return;
        // Bit 0 of the first word (a GF(2^16) word's coefficient of
        // beta_0).
        auto &e = std::get<std::vector<typename T::Elt>>(x).at(0);
        if (nm == "sha.a")
          e = e == f.one() ? f.zero() : f.one();
        else
          f.add(e, f.beta(0));
      };
      SecureRandomEngine rng;
      const bool ok = prep.verify(prep.prove(s.witness(), rng, opt));
      EXPECT_EQ(1u, hits) << v->name;
      return ok;
    };
    EXPECT_TRUE(accepts(false)) << "honest through the hook " << v->name;
    EXPECT_FALSE(accepts(true)) << "flipped bit " << v->name;
  }
}

}  // namespace
}  // namespace proofs::gordiehowe
