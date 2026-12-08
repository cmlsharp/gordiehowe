// SPDX-License-Identifier: Apache-2.0
// Feed interpolation endpoints from real, independently issued GH proofs to
// the public shared-map verifier. All original wallet checks run literally.

#include <memory>
#include <vector>

#include "gordiehowe/examples/sha256/sha256_preimage.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/folding/public_interpolation.h"
#include "gordiehowe/instances.h"
#include "gordiehowe/tests/gordiehowe_sha256_test.h"
#include "gtest/gtest.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe {
namespace {

template <class F>
struct ObservedRS {
  using Elt = typename F::Elt;
  struct Endpoint {
    std::vector<Elt> input, output;
  };
  using Trace = std::vector<Endpoint>;
  struct Encoder {
    size_t k, n;
    LCH14ReedSolomon<F> native;
    Trace *trace;
    void interpolate(Elt *values, bool subfield_only = false) const {
      if (trace == nullptr) {
        native.interpolate(values, subfield_only);
        return;
      }
      auto &site = trace->emplace_back();
      site.input.assign(values, values + k);
      native.interpolate(values, subfield_only);
      site.output.assign(values, values + n);
    }
  };
  const F &field;
  Trace *current = nullptr;  // Set only during a single-threaded verifier.
  std::unique_ptr<Encoder> make(size_t k, size_t n) const {
    return std::make_unique<Encoder>(Encoder{k, n, {k, n, field}, current});
  }
};

template <class P>
void check_issued_traces() {
  using F = typename P::HashField;
  using Hash = typename P::ProtocolHash;
  using Sys = ConstraintSystem<Hash, F>;
  F field;
  ObservedRS<F> rs{field};
  Sys system{"issued-sha256-traces"};
  auto &domain = system.domain(examples::domain_profile<P>(field, rs), "H");
  auto relation = examples::sha256_preimage::sha256_preimage(
      system, domain, 4, lib::sha256::Sha256Mode::kBatched);
  auto compiled =
      compile(system, examples::mac_profile<P>("issued-sha256-traces"));
  auto bits = [&](const std::vector<uint8_t> &bytes) {
    std::vector<typename F::Elt> out;
    for (auto b : bytes)
      for (unsigned j = 0; j < 8; ++j)
        out.push_back((b >> j) & 1 ? field.one() : field.zero());
    return out;
  };
  struct Wallet {
    typename Sys::Assignment statement;
    std::vector<uint8_t> proof;
    typename ObservedRS<F>::Trace trace;
  };
  std::vector<Wallet> wallets(3);
  SecureRandomEngine rng;
  constexpr uint8_t label[] = "GH/issued-trace-test";
  BasicTranscript<Hash> transcript(label, sizeof(label) - 1,
                                   BasicProofSeed<Hash>{});
  for (size_t i = 0; i < wallets.size(); ++i) {
    auto &w = wallets[i];
    const std::vector<uint8_t> msg{1, 2, 3, static_cast<uint8_t>(i)};
    const auto digest = openssl_sha256(msg);
    w.statement.set(relation.statement.digest, bits(digest));
    typename Sys::Assignment witness;
    witness.set(relation.witness.message, bits(msg));
    w.proof = compiled->prepare(w.statement).prove(witness, rng);
    transcript.write(digest.data(), digest.size());
    transcript.write(w.proof.data(), w.proof.size());
  }
  BasicDigest<Hash> block;
  transcript.get(block.data);
  for (auto &w : wallets) {
    rs.current = &w.trace;
    ASSERT_TRUE(compiled->prepare(w.statement).verify(w.proof, nullptr, false));
    rs.current = nullptr;
    ASSERT_FALSE(w.trace.empty());
    ASSERT_EQ(w.trace.size(), wallets.front().trace.size());
  }
  for (size_t index = 0; index < wallets.front().trace.size(); ++index) {
    std::vector<folding::InterpolationEndpoints<F>> endpoints;
    for (const auto &w : wallets)
      endpoints.push_back({w.trace[index].input, w.trace[index].output});
    const auto k = endpoints.front().input.size(),
               n = endpoints.front().output.size();
    auto verify = [&] {
      return folding::verify_public_interpolation<F, Hash>(field, block, index,
                                                           k, n, endpoints);
    };
    EXPECT_TRUE(verify()) << index;
    field.add(wallets.back().trace[index].output.back(), field.one());
    EXPECT_FALSE(verify()) << index;
  }
}

TEST(GordieHoweFolding, V1IssuedTrace) {
  check_issued_traces<param_sets::ROMParams>();
}
TEST(GordieHoweFolding, V2IssuedTrace) {
  check_issued_traces<param_sets::V2Params>();
}

}  // namespace
}  // namespace proofs::gordiehowe
