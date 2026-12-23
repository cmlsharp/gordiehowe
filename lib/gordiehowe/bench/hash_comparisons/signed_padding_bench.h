// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SIGNED_PADDING_BENCH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SIGNED_PADDING_BENCH_H_

#include "gordiehowe/bench/hash_comparisons/signed_payment.h"
#include "gordiehowe/folding/wallet_replay.h"

namespace proofs::gordiehowe::examples::signed_payment_bench {

inline int measure_public_padding(const bench::Flags& flags) {
  using P = param_sets::V2Params;
  using Wallet = emu::Env<P>::Sys;
  if (bench::apply_common_flags(flags) != P::kId)
    throw bench::UsageError("the measured padding is for signed V2 ROM wallets");
  const size_t lanes = flags.num("lanes"), reps = flags.num("reps");
  if (!lanes || lanes > UINT32_MAX || !reps) throw bench::UsageError("positive lanes and repetitions required");
  emu::Env<P> env;
  const auto relation = compile_payment<P>(env, make_payment(0));
  const auto& wallet = relation.typed<Wallet>();
  SecureRandomEngine rng;
  const std::array<size_t,2> domains{0,1}, steps{4266,1061}, tails{62,35};
  std::vector<ZeroRunRecord> captures;
  size_t bytes = 0;
  for (size_t i = 0; i < lanes; ++i) {
    const auto fixture = make_payment(static_cast<uint32_t>(i));
    const auto local = wallet.compiled().prepare(wallet.statement(fixture.statement));
    const auto packet = local.prove(wallet.witness(fixture.witness), rng);
    bytes += packet.size();
    DomainTrace<SHA256>::Options zeros;
    zeros.gkr_zero_run = true;
    const auto replay = folding::replay_wallet(local, packet, domains,
                                               folding::PathEncoding::kComplete, zeros);
    if (!replay) return 1;
    for (size_t d : domains) {
      const auto& capture = replay->domain(d).gkr_zero_run;
      if (!capture || !capture->run) return 1;
      const auto& run = *capture->run;
      if (run.blocks() != steps[d] || run.tail() != tails[d] || run.aligned_bytes() != 401*64) return 1;
      captures.push_back(*capture);
    }
  }
  for (size_t i = 0; i < reps; ++i) {
    const auto start = std::chrono::steady_clock::now();
    for (const auto& c : captures)
      if (c.run->challenge_digest() != c.digest) return 1;
    const double elapsed = std::chrono::duration<double,std::milli>(
        std::chrono::steady_clock::now()-start).count();
    std::printf("ISSUED_PUBLIC_PADDING lanes=%zu wallets_bytes=%zu disclosure_bytes=%zu "
                "public_compressions=%zu rep=%zu replay_ms=%.3f matched_digests=%zu\n",
                lanes, bytes, 64*lanes, 5327*lanes, i+1, elapsed, 2*lanes);
  }
  for (const auto& c : std::span(captures).first(2)) {
    auto changed = c.run->start();
    changed[0] ^= 1;
    const auto bad = SHA256ZeroRun::at(changed, c.run->aligned_bytes(), c.run->blocks(), c.run->tail());
    if (!bad || bad->challenge_digest() == c.digest) return 1;
  }
  return 0;
}

}  // namespace proofs::gordiehowe::examples::signed_payment_bench
#endif
