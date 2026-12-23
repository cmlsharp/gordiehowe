// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SIGNED_PUBLIC_OPENINGS_BENCH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SIGNED_PUBLIC_OPENINGS_BENCH_H_

#include "gordiehowe/bench/hash_comparisons/signed_payment.h"
#include "gordiehowe/folding/signed_wallet_public_openings.h"
#include "gordiehowe/folding/issued_signed_wallet_aggregate.h"

namespace proofs::gordiehowe::examples::signed_payment_bench {

inline int measure_public_openings(const bench::Flags& flags) {
  using P = param_sets::V2Params;
  using Wallet = emu::Env<P>::Sys;
  using Trees = folding::SignedWalletPublicOpenings;
  if (bench::apply_common_flags(flags) != P::kId)
    throw bench::UsageError("the public opening benchmark uses signed V2 ROM wallets");
  const size_t lanes = flags.num("lanes"), reps = flags.num("reps");
  if (!lanes || lanes > UINT32_MAX || !reps) throw bench::UsageError("positive lanes and repetitions required");
  emu::Env<P> env;
  const auto relation = compile_payment<P>(env, make_payment(0));
  const auto& wallet = relation.typed<Wallet>();
  const ProofLayout wallet_layout = wallet.compiled().proof_layout();
  SecureRandomEngine rng;
  const std::array<size_t,2> domains{0,1};
  struct Lane {
    folding::SignedWalletLayout layout;
    std::array<Trees::Domain,2> trees;
    std::array<folding::EvaluationColumnInputs,2> columns;
  };
  std::vector<Lane> inputs;
  size_t bytes = 0, encoding = 0, field_bytes = 0, position_bytes = 0, path_digests = 0;
  for (size_t i = 0; i < lanes; ++i) {
    const auto fixture = make_payment(static_cast<uint32_t>(i));
    const auto local = wallet.compiled().prepare(wallet.statement(fixture.statement));
    const auto packet = local.prove(wallet.witness(fixture.witness), rng);
    bytes += packet.size();
    const auto layout = folding::SignedWalletLayout::from_packet(wallet_layout, packet);
    if (!layout) return 1;
    auto pair = Trees::read(*layout, packet);
    if (!pair) return 1;
    DomainTrace<SHA256>::Options columns;
    columns.opening.evaluation = columns.opening.columns = true;
    const auto replay = folding::replay_wallet(local, packet, domains,
                                               folding::PathEncoding::kComplete, columns);
    if (!replay) return 1;
    auto& lane = inputs.emplace_back(*layout, std::move(*pair));
    for (size_t d : domains) {
      const auto& claim = replay->opening(d);
      auto evaluation = folding::evaluation_inputs(replay->domain(d).opening);
      if (!evaluation || !evaluation->columns || claim.root != lane.trees[d].root) return 1;
      auto& captured = *evaluation->columns;
      auto& c = lane.columns[d];
      c.positions = std::move(captured.positions);
      c.r = std::move(captured.r);
      c.fstar = std::move(captured.fstar);
      if (c.positions != claim.positions) return 1;
      encoding += 32 + lane.trees[d].tail.size();
      field_bytes += c.r.size()+c.fstar.size();
      position_bytes += 4*c.positions.size();
      path_digests += claim.siblings.size();
    }
  }
  for (size_t rep = 1; rep <= reps; ++rep) {
    const auto start = std::chrono::steady_clock::now();
    for (const auto& l : inputs) {
      if (!Trees::verify(Fp64G2{}, l.layout, l.trees[0], l.columns[0], {}) ||
          !Trees::verify(GF2_128<>{}, l.layout, l.trees[1], l.columns[1], {})) return 1;
    }
    const double elapsed = std::chrono::duration<double,std::milli>(
        std::chrono::steady_clock::now()-start).count();
    std::printf("ISSUED_TREE_REPLAY lanes=%zu wallets_bytes=%zu public_tree_bytes=%zu "
                "solved_bytes=%zu positions_bytes=%zu leaves=%zu path_digests=%zu roots=%zu "
                "rep=%zu replay_ms=%.3f accepted=1\n", lanes, bytes, encoding, field_bytes,
                position_bytes, 83*lanes, path_digests, 2*lanes, rep, elapsed);
  }
  for (const size_t hidden : {1,2,4,8,16,34}) {
    const folding::IssuedSignedWalletAggregate policy(wallet_layout,hidden,4096);
    size_t prefix = 24;
    for (const auto& lane : inputs) {
      const auto size = policy.disclosed_lane_bytes(lane.layout);
      if (!size) return 1;
      prefix += *size;
    }
    std::printf("ISSUED_PRIVATE_LEAF_FLOOR lanes=%zu hidden_per_wallet=%zu input_bytes=%zu "
                "public_bytes=%zu max_ratio=%.6f\n",lanes,hidden,bytes,prefix,double(bytes)/prefix);
  }
  return 0;
}

}  // namespace proofs::gordiehowe::examples::signed_payment_bench
#endif
