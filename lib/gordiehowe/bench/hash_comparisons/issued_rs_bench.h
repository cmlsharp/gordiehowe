// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_ISSUED_RS_BENCH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_ISSUED_RS_BENCH_H_

#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdio>
#include <limits>
#include <memory>
#include <string_view>
#include <utility>
#include <vector>

#include "bench/cli.h"
#include "gordiehowe/bench/hash_comparisons/signed_payment.h"
#include "gordiehowe/folding/aggregation_gkr.h"

namespace proofs::gordiehowe::examples::signed_payment_bench::issued_rs {

template <class F>
struct Endpoint {
  size_t k;
  std::vector<typename F::Elt> y;  // Systematic coordinates precede the extension.
};

template <class F, class Factory>
struct Observer {
  const Factory& original;
  std::vector<Endpoint<F>>* current = nullptr;
  const Observer& factory() const { return *this; }
  struct Encoder {
    size_t k, n;
    decltype(original.make(0, 0)) inner;
    const Observer& observer;
    void interpolate(typename F::Elt* y, bool subfield_only = false) const {
      inner->interpolate(y, subfield_only);
      if (observer.current)
        observer.current->push_back({k, {y, y+n}});
    }
  };
  std::unique_ptr<Encoder> make(size_t k, size_t n) const {
    return std::make_unique<Encoder>(Encoder{k, n, original.make(k, n), *this});
  }
};

template <class P>
struct Env : emu::Env<P> {
  using Base = emu::Env<P>;
  Observer<typename Base::AF, typename Base::RSA::Factory> rsa{Base::rsa.factory()};
  Observer<typename Base::HF, typename Base::RSH> rsh{Base::rsh};
};

using Clock = std::chrono::steady_clock;
inline double elapsed(Clock::time_point t) {
  return std::chrono::duration<double,std::milli>(Clock::now()-t).count();
}

template <class F, class I, class Factory>
bool measure(const char* profile, const char* name, const F& f, const Factory& factory,
             const std::vector<std::vector<Endpoint<I>>>& traces,
             const folding::AggregateDigest& key, size_t reps) {
  const size_t lanes = traces.size(), sites = traces.front().size();
  if (!sites) return false;
  const I inner;
  for (const auto& tr : traces) if (tr.size() != sites) return false;
  folding::AggregatePoint point(key, std::numeric_limits<size_t>::max()/2);
  const auto bits = folding::aggregate_vector(f, point, std::bit_width(lanes-1));
  const auto weights = folding::aggregate_eq(f, bits);
  for (size_t s = 0; s < sites; ++s) {
    const auto& first = traces.front()[s];
    const size_t k = first.k, n = first.y.size();
    if (!folding::valid_wallet_interpolation<F>(k, n)) return false;
    for (const auto& tr : traces) if (tr[s].k != k || tr[s].y.size() != n) return false;
    const auto u = folding::aggregate_vector(f, point, n);
    if (point.failed()) return false;
    auto encoder = factory.make(k,n);
    for (size_t rep = 1; rep <= reps; ++rep) {
      auto start = Clock::now();
      for (const auto& tr : traces) {
        std::vector<typename I::Elt> y(n);
        std::copy_n(tr[s].y.data(), k, y.data());
        encoder->interpolate(y.data());
        if (y != tr[s].y) return false;
      }
      const double native_ms = elapsed(start);
      start = Clock::now();
      const auto v = folding::wallet_interpolation_transpose(f, k, u);
      const double adjoint_ms = elapsed(start);
      auto dot_agrees = [&](const auto& projected) {
        auto lhs = f.zero(), rhs = f.zero();
        for (size_t j = 0; j < n; ++j) f.add(lhs, f.mulf(u[j], projected[j]));
        for (size_t j = 0; j < k; ++j) f.add(rhs, f.mulf(v[j], projected[j]));
        return lhs == rhs;
      };
      start = Clock::now();
      std::vector<typename F::Elt> projected(n, f.zero());
      for (size_t lane = 0; lane < lanes; ++lane)
        for (size_t j = 0; j < n; ++j)
          f.add(projected[j], f.mulf(weights[lane], folding::wallet_lift(f, traces[lane][s].y[j])));
      // For a non-power-of-two block the unused lanes carry zero endpoints.
      const bool direct_ok = dot_agrees(projected);
      const double projection_ms = elapsed(start);
      start = Clock::now();
      folding::WalletProjection<F, I> sums(f, inner, n);
      for (size_t lane = 0; lane < lanes; ++lane) sums.add(weights[lane], traces[lane][s].y);
      const auto tower = sums.values();
      const bool tower_ok = dot_agrees(tower);
      const double tower_ms = elapsed(start);
      if (!direct_ok || !tower_ok || projected != tower) return false;
      std::printf("ISSUED_RS profile=%s field=%s site=%zu lanes=%zu k=%zu n=%zu rep=%zu "
                  "literal_ms=%.3f adjoint_ms=%.3f lift_project_dot_ms=%.3f "
                  "tower_project_dot_ms=%.3f accepted=1\n",
                  profile, name, s, lanes, k, n, rep, native_ms, adjoint_ms, projection_ms, tower_ms);
    }
  }
  return true;
}

template <class P>
int run_profile(const bench::Flags& flags) {
  using Base = emu::Env<P>;
  const size_t lanes = flags.num("lanes"), reps = flags.num("reps");
  if (!lanes || lanes > UINT32_MAX || !reps) throw bench::UsageError("positive lanes and repetitions required");
  Env<P> env;
  const auto rel = compile_payment_with_encoders<P>(env, make_payment(0));
  const auto& wallet = rel.template typed<typename Base::Sys>();
  std::vector<std::vector<Endpoint<typename Base::AF>>> odd(lanes);
  std::vector<std::vector<Endpoint<typename Base::HF>>> binary(lanes);
  SecureRandomEngine rng;
  SHA256 hash;
  const std::string_view label = "GH-signed-wallet-RS-measurement/1";
  hash.Update(reinterpret_cast<const uint8_t*>(label.data()), label.size());
  for (size_t i = 0; i < lanes; ++i) {
    const auto fixture = make_payment(static_cast<uint32_t>(i));
    const auto prepared = wallet.compiled().prepare(wallet.statement(fixture.statement));
    const auto bytes = prepared.prove(wallet.witness(fixture.witness), rng);
    env.rsa.current = &odd[i];
    env.rsh.current = &binary[i];
    if (!prepared.verify(bytes)) return 1;
    env.rsa.current = nullptr;
    env.rsh.current = nullptr;
    hash.Update8(bytes.size());
    hash.Update(bytes.data(), bytes.size());
  }
  folding::AggregateDigest key;
  hash.DigestData(key.data);
  return measure(P::kId, "A", Fp64G4{}, env.rsa.original, odd, key, reps) &&
         measure(P::kId, "H", GF2_256<>{}, env.rsh.original, binary, key, reps) ? 0 : 1;
}

inline int run(const bench::Flags& flags) {
  const auto profile = bench::apply_common_flags(flags);
  if (default_multithreaded()) throw bench::UsageError("issued RS traces require GH_THREADS=single");
  if (profile == param_sets::ROMParams::kId) return run_profile<param_sets::ROMParams>(flags);
  if (profile == param_sets::V2Params::kId) return run_profile<param_sets::V2Params>(flags);
  throw bench::UsageError("issued RS traces use --profile narrow or v2");
}

}  // namespace proofs::gordiehowe::examples::signed_payment_bench::issued_rs
#endif
