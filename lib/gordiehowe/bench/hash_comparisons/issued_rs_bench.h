// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_ISSUED_RS_BENCH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_ISSUED_RS_BENCH_H_

#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdio>
#include <fstream>
#include <limits>
#include <memory>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <vector>

#include "bench/cli.h"
#include "gordiehowe/bench/hash_comparisons/signed_payment.h"
#include "gordiehowe/folding/aggregate_merkle_path.h"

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
inline void save_verified_proof(const bench::Flags& flags, std::span<const uint8_t> proof) {
  if (flags.str("proof-out").empty()) return;
  std::ofstream out(flags.str("proof-out"), std::ios::binary);
  out.write(reinterpret_cast<const char*>(proof.data()), proof.size());
  out.close();
  if (!out) throw bench::UsageError("could not write the verified proof");
}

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

// Each systematic codeword has one range for its input and output ports.
// Unused lanes repeat the last real lane's equation.
template <class F, class I>
bool pack_codewords(const F& f, const std::vector<std::vector<Endpoint<I>>>& traces, size_t terminal,
                    folding::AggregateFieldProgram<F>& program, std::vector<typename F::Elt>& cells) {
  const size_t count = traces.front().size();
  if (!count) return false;
  for (const auto& lane : traces) if (lane.size() != count) return false;
  for (size_t s = 0; s < count; ++s) {
    const size_t k = traces.front()[s].k, n = traces.front()[s].y.size();
    if (!folding::valid_wallet_interpolation<F>(k, n) ||
        traces.size() > (cells.max_size() - cells.size()) / n) return false;
    folding::AggregateWalletCodewords range{k, n, {}};
    for (const auto& lane : traces) {
      if (lane[s].k != k || lane[s].y.size() != n) return false;
      range.lane_offsets.push_back(cells.size());
      for (const auto& value : lane[s].y) cells.push_back(folding::wallet_lift(f, value));
    }
    const size_t pad = range.lane_offsets.back();
    range.lane_offsets.resize(std::bit_ceil(traces.size()), pad);
    program.codewords.push_back(std::move(range));
  }
  program.zero_pad = cells.size();
  program.schedule = folding::merkle_switch_schedule(cells.size() + 1, terminal);
  cells.resize(program.cells(), f.zero());
  return true;
}

// Compact terminal columns can have different heights in the two fields.
inline std::string terminal_coordinates(folding::TerminalEncoding encoding, bool packed,
                                        std::array<size_t, 2> rows) {
  const size_t omit = encoding == folding::TerminalEncoding::kOmitCoordinate;
  if (!packed) return std::to_string(folding::kSwitchRows - omit);
  return std::to_string(rows[0]-omit) + "/" + std::to_string(rows[1]-omit);
}

// The verifier needs independently authenticated roots. Here the ordinary
// signed-wallet verifier supplies their source traces before the timed proof.
inline int prove_endpoints(folding::AggregationBlock block,
    const std::vector<std::vector<Endpoint<Fp64G2>>>& odd,
    const std::vector<std::vector<Endpoint<GF2_128<>>>>& binary, const bench::Flags& flags,
    size_t signed_bytes, double issuance_ms) {
  const Fp64G4 a;
  const GF2_256<> h;
  folding::AggregateProgram program{};
  folding::AggregateAssignment cells;
  const size_t terminal = flags.num("terminal-cells"), reps = flags.num("reps");
  auto start = Clock::now();
  if (!pack_codewords(a, odd, terminal, program.odd, cells.odd) ||
      !pack_codewords(h, binary, terminal, program.binary, cells.binary)) return 1;
  const bool packed = flags.on("compact-switch");
  if (packed) {
    if (!program.set_compact_switch(terminal)) return 1;
    const auto projected = program.projected_prover_bytes();
    if (projected > folding::kAggregateMemoryLimit)
      throw bench::UsageError("projected prover working memory exceeds 256 GB");
    std::printf("ISSUED_COMPACT_SWITCH projected_prover_bytes=%llu\n",
                static_cast<unsigned long long>(projected));
    cells.odd.resize(program.odd.cells(), a.zero());
    cells.binary.resize(program.binary.cells(), h.zero());
  }
  const auto ac = program.odd.initial_claim_count(), hc = program.binary.initial_claim_count();
  if (!ac || !hc || std::max(*ac, *hc) > SIZE_MAX / 64) return 1;
  // An odd-field draw may reject and consume extra 32-byte candidates.
  program.stream_budget = std::max<size_t>(65536, 64 * std::max(*ac, *hc));
  block.outer_pin = program.pin();
  const double pack_ms = elapsed(start);
  start = Clock::now();
  const auto expected = folding::aggregate_assignment_roots(block, program, cells);
  if (!expected) return 1;
  const double roots_ms = elapsed(start);
  const auto encoding = packed || flags.on("omit-terminal-coordinate")
      ? folding::TerminalEncoding::kOmitCoordinate : folding::TerminalEncoding::kFull;
  for (size_t rep = 1; rep <= reps; ++rep) {
    auto witness = rep == reps ? std::move(cells) : cells;
    start = Clock::now();
    const auto proof = folding::prove_quadratic_aggregate(block, program, std::move(witness), encoding);
    const double prove_ms = elapsed(start);
    if (!proof) return 1;
    start = Clock::now();
    const bool ok = folding::verify_quadratic_aggregate(block, program, *proof, &*expected, encoding);
    const double verify_ms = elapsed(start);
    auto wrong = *expected;
    wrong[1].data[0] ^= 1;
    if (!ok || folding::verify_quadratic_aggregate(block, program, *proof, &wrong, encoding)) return 1;
    if (rep == 1) save_verified_proof(flags, *proof);
    const auto coordinates = terminal_coordinates(encoding, packed, program.terminal_rows());
    std::printf("ISSUED_RS_PROOF version=%u lanes=%zu rep=%zu terminal_cells=%zu wallets_bytes=%zu odd_cells=%zu "
                "binary_cells=%zu proof_bytes=%zu issue_and_replay_ms=%.3f pack_ms=%.3f "
                "public_roots_ms=%.3f prove_ms=%.3f verify_ms=%.3f terminal_coordinates=%s accepted=1\n",
                unsigned(block.version), block.statements.size(), rep, terminal, signed_bytes,
                program.odd.cells(), program.binary.cells(), proof->size(), issuance_ms, pack_ms,
                roots_ms, prove_ms, verify_ms, coordinates.c_str());
    std::fflush(stdout);
  }
  return 0;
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
  const bool proving = flags.on("prove-endpoints");
  if (flags.num("terminal-cells") < 16 ||
      (!proving && (flags.given("terminal-cells") || flags.given("proof-out") ||
                    flags.on("omit-terminal-coordinate") || flags.on("compact-switch"))))
    throw bench::UsageError("terminal and output options require --prove-endpoints and at least 16 terminal cells");
  size_t signed_bytes = 0;
  constexpr uint8_t version = std::is_same_v<P, param_sets::V2Params> ? 2 : 1;
  folding::AggregationBlock block{version, {}, {}, 0, {}, {}, {}};
  if (proving) {
    const auto digest = wallet.compiled().digest();
    SHA256 pin;
    constexpr std::string_view name = "GH-signed-wallet-interpolation-roots/1";
    pin.Update(reinterpret_cast<const uint8_t*>(name.data()), name.size());
    pin.Update(digest.data(), digest.size());
    pin.DigestData(block.wallet_pin.data);
    block.identities.emplace();
  }
  const std::string_view label = "GH-signed-wallet-RS-measurement/1";
  hash.Update(reinterpret_cast<const uint8_t*>(label.data()), label.size());
  // Use the same seeded wallet inputs in both outer threading modes.
  // The observers also need the verifier's sequential call order.
  typename Base::Sys::ProveOptions wallet_options;
  wallet_options.multithreaded = false;
  const auto start = Clock::now();
  for (size_t i = 0; i < lanes; ++i) {
    const auto fixture = make_payment(static_cast<uint32_t>(i));
    const auto prepared = wallet.compiled().prepare(wallet.statement(fixture.statement));
    const auto bytes = prepared.prove(wallet.witness(fixture.witness), rng, wallet_options);
    env.rsa.current = &odd[i];
    env.rsh.current = &binary[i];
    if (!prepared.verify(bytes, nullptr, false)) return 1;
    env.rsa.current = nullptr;
    env.rsh.current = nullptr;
    hash.Update8(bytes.size());
    hash.Update(bytes.data(), bytes.size());
    if (proving) {
      signed_bytes += bytes.size();
      auto& st = block.statements.emplace_back();
      st.insert(st.end(), fixture.statement.pk.begin(), fixture.statement.pk.end());
      st.insert(st.end(), fixture.statement.id.begin(), fixture.statement.id.end());
      SHA256 id;
      id.Update(bytes.data(), bytes.size());
      id.DigestData(block.identities->emplace_back().data);
    }
  }
  if (proving)
    return prove_endpoints(std::move(block), odd, binary, flags, signed_bytes, elapsed(start));
  folding::AggregateDigest key;
  hash.DigestData(key.data);
  return measure(P::kId, "A", Fp64G4{}, env.rsa.original, odd, key, reps) &&
         measure(P::kId, "H", GF2_256<>{}, env.rsh.original, binary, key, reps) ? 0 : 1;
}

inline int run(const bench::Flags& flags) {
  const auto profile = bench::apply_common_flags(flags);
  if (profile == param_sets::ROMParams::kId) return run_profile<param_sets::ROMParams>(flags);
  if (profile == param_sets::V2Params::kId) return run_profile<param_sets::V2Params>(flags);
  throw bench::UsageError("issued RS traces use --profile narrow or v2");
}

}  // namespace proofs::gordiehowe::examples::signed_payment_bench::issued_rs
#endif
