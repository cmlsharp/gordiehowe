// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Named frontend inputs for the ML-DSA-44 formal relations. Shared expressions
// are selected by semantic application roots and explicit operand paths.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MLDSA_MLDSA_SHAPE_INPUTS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MLDSA_MLDSA_SHAPE_INPUTS_H_

#include "gordiehowe/examples/mldsa/mldsa_source_roles.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::mldsa {

// The part of the native program at the same parameters that an emulated
// program holds: domain `H` (the hash of mu, c-tilde's absorbs,
// SampleInBall and its memory check), with the native crossing's operand
// of domain `H` (`mac.equal`'s left side), which the emulated crossing reads
// as its own. Its values keep their names.
inline ProgramEmbeddingSpec mldsa_emulated_native_embedding() {
  ProgramEmbeddingSpec d{"native.H", "mldsa-native", {{"h2c.mu.blocks.r0", "h2c.sample.mem.fresh"}}};
  d.exprs = {{ShapeExprSelector::Root::kPredicateLeft, "mac.equal", {}}};
  return d;
}

// The Keccak rounds of the native program's SHAKE calls, one family row per
// round: the round relation, its linear part and that part's column parities,
// and the round's output view. `μ`'s absorb is `h2c.mu.blocks`, `c̃'`'s absorbs
// `h2c.c_tilde`, SampleInBall's stream `h2c.sib`.
inline ShapeFamilyInput mldsa_keccak_rounds(const Scope &s) {
  using Root = ShapeExprSelector::Root;
  using Edge = ShapeExprSelector::Edge;
  ShapeFamilyInput f;
  f.name = "keccak_rounds";
  auto round = [&](const std::string &pred) {
    s.shape_expr(pred + ".shape.linear",
        {Root::kPredicateLeft, pred, {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
    s.shape_expr(pred + ".shape.columns",
        {Root::kPredicateLeft, pred,
         {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst},
          {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
    s.shape_value(pred + ".shape.output", {Root::kPredicateLeft, pred, {{Edge::kFirst}}});
    f.rows.push_back({{pred}, {pred + ".shape.linear", pred + ".shape.columns"},
                      {pred + ".shape.output"}});
  };
  // The absorbed blocks of `c̃'`'s later permutations: the input of each one's
  // first round.
  for (size_t p = 2; p <= 7; ++p) {
    const std::string pred = "h2c.c_tilde.r" + std::to_string(24 * (p - 1));
    s.shape_expr(pred + ".shape.absorbed",
        {Root::kPredicateLeft, pred,
         {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst},
          {Edge::kFirst}, {Edge::kFirst}}});
  }
  for (size_t r = 0; r < 24; ++r) round("h2c.mu.blocks.r" + std::to_string(r));
  for (size_t r = 0; r < 168; ++r) round("h2c.c_tilde.r" + std::to_string(r));
  for (size_t r = 0; r < 48; ++r) round("h2c.sib.r" + std::to_string(r));
  return f;
}

inline NamedShapeInputs mldsa_native_shape_inputs(const Scope &s) {
  using Root = ShapeExprSelector::Root;
  using Edge = ShapeExprSelector::Edge;
  // Completion witnesses remain checked value metadata, not source roles.
  s.shape_value("z.digit.low",
      {Root::kValueDefinition, "z",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_value("z.digit.high",
      {Root::kValueDefinition, "z",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("z.completion.low",
      {Root::kPredicateLeft, "range.norm.z.top",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("z.completion.high",
      {Root::kPredicateLeft, "range.norm.z.top",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.offset.digit.low",
      {Root::kValueDefinition, "hint.offset",
       {{Edge::kFirst}}});
  s.shape_value("hint.offset.digit.high",
      {Root::kValueDefinition, "hint.offset",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.slack.digit.low",
      {Root::kValueDefinition, "hint.slack",
       {{Edge::kFirst}}});
  s.shape_value("hint.slack.digit.high",
      {Root::kValueDefinition, "hint.slack",
       {{Edge::kSecond}, {Edge::kFirst}}});

  s.shape_expr("signature.relation.shape.left.first.second.first.first",
      {Root::kPredicateLeft, "signature.relation",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("signature.relation.shape.left.second.first.first",
      {Root::kPredicateLeft, "signature.relation",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("hint.interval.shape.right.first.shared.second.shared.first",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("hint.decompose.shape.left.first.first.second.first.first.first.first.second.first",
      {Root::kPredicateLeft, "hint.decompose",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("hint.interval.shape.right.first.shared.first.second",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("hint.interval.shape.right.first.shared.second",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}}});
  s.shape_expr("hint.interval.shape.right.first",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.right",
      {Root::kPredicateRight, "mac.equal",
       {}});
  s.shape_expr("h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first",
      {Root::kPredicateLeft, "h2c.mu.padding.suffix",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.mu.blocks.r0.shape.left.second.first.first.shared.first.first.first",
      {Root::kPredicateLeft, "h2c.mu.blocks.r0",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.mu.padding.suffix.shape.left.first.first",
      {Root::kPredicateLeft, "h2c.mu.padding.suffix",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.mu.padding.suffix.shape.left.second.first",
      {Root::kPredicateLeft, "h2c.mu.padding.suffix",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("h2c.mu.padding.output.shape.left.first.first.shared.first.first",
      {Root::kPredicateLeft, "h2c.mu.padding.output",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.mu.padding.output.shape.left.first.first",
      {Root::kPredicateLeft, "h2c.mu.padding.output",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.mu.padding.output.shape.left.second.second.first",
      {Root::kPredicateLeft, "h2c.mu.padding.output",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first",
      {Root::kPredicateLeft, "h2c.c_tilde.r0",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first",
      {Root::kPredicateLeft, "h2c.c_tilde.r0",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.sib.r0.shape.left.second.first.first.shared.first.first.first",
      {Root::kPredicateLeft, "h2c.sib.r0",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.sib.r24.shape.left.second.first.first.shared.first.first.first",
      {Root::kPredicateLeft, "h2c.sib.r24",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.sample.select.start.shape.left.first.first",
      {Root::kPredicateLeft, "h2c.sample.select.start",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.sample.select.step.shape.left.second.first",
      {Root::kPredicateLeft, "h2c.sample.select.step",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("h2c.sample.select.route.shape.left.first.first.first.shared.first.first.first.shared.argument0",
      {Root::kPredicateLeft, "h2c.sample.select.route",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kArgument, 0}}});
  s.shape_expr("h2c.sample.select.route.shape.left.first.first.first.shared.first.first.first",
      {Root::kPredicateLeft, "h2c.sample.select.route",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.sample.select.route.shape.left.first.first.first",
      {Root::kPredicateLeft, "h2c.sample.select.route",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.sample.select.step.shape.left.second.second.first.second.first.first",
      {Root::kPredicateLeft, "h2c.sample.select.step",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second.shared.second",
      {Root::kPredicateLeft, "h2c.sample.select.step",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}, {Edge::kSecond}, {Edge::kShared}, {Edge::kSecond}}});
  s.shape_expr("h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second",
      {Root::kPredicateLeft, "h2c.sample.select.step",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}, {Edge::kSecond}}});
  s.shape_expr("h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.first.second",
      {Root::kPredicateLeft, "h2c.sample.select.step",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("h2c.sample.select.step.shape.left.second.second.first.second.first.second.second",
      {Root::kPredicateLeft, "h2c.sample.select.step",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}}});
  s.shape_expr("h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second.shared.second",
      {Root::kPredicateLeft, "h2c.sample.select.step",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kSecond}}});
  s.shape_expr("h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second",
      {Root::kPredicateLeft, "h2c.sample.select.step",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("h2c.sample.mem.unit.shape.left.second.first.first",
      {Root::kPredicateLeft, "h2c.sample.mem.unit",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("h2c.sample.mem.shape.left.first.first.second.first.first.first.first.first",
      {Root::kPredicateLeft, "h2c.sample.mem",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.left.shared.first.second.second.shared",
      {Root::kPredicateLeft, "mac.equal",
       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}}});
  s.shape_expr("mac.equal.shape.left.shared.first.second.first",
      {Root::kPredicateLeft, "mac.equal",
       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.left.shared.first.second.second",
      {Root::kPredicateLeft, "mac.equal",
       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}}});
  s.shape_expr("mac.equal.shape.left",
      {Root::kPredicateLeft, "mac.equal",
       {}});
  s.shape_value("signature.relation.shape.right",
      {Root::kPredicateRight, "signature.relation",
       {}});
  s.shape_value("hint.w1_bound.shape.left.argument1.first",
      {Root::kPredicateLeft, "hint.w1_bound",
       {{Edge::kArgument, 1}, {Edge::kFirst}}});
  s.shape_value("hint.w1_bound.shape.right",
      {Root::kPredicateRight, "hint.w1_bound",
       {}});
  s.shape_value("hint.interval.shape.right.first.shared.first.second.shared.argument1.first",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kArgument, 1}, {Edge::kFirst}}});
  s.shape_value("hint.decompose.shape.left.first.second.first.first.second.first",
      {Root::kPredicateLeft, "hint.decompose",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.interval.shape.right.second.first",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("h2c.mu.padding.min.shape.left.second",
      {Root::kPredicateLeft, "h2c.mu.padding.min",
       {{Edge::kSecond}}});
  s.shape_value("h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first.shared.first.first.first.second",
      {Root::kPredicateLeft, "h2c.mu.padding.suffix",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.padding.output.shape.right",
      {Root::kPredicateRight, "h2c.mu.padding.output",
       {}});
  s.shape_value("h2c.mu.blocks.r0.shape.left.second.first.second.first.first",
      {Root::kPredicateLeft, "h2c.mu.blocks.r0",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_value("h2c.mu.blocks.r0.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r0",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r0.shape.right",
      {Root::kPredicateRight, "h2c.mu.blocks.r0",
       {}});
  s.shape_value("h2c.mu.blocks.r1.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r1",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r2.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r2",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r3.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r3",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r4.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r4",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r5.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r5",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r6.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r6",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r7.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r7",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r8.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r8",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r9.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r9",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r10.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r10",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r11.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r11",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r12.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r12",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r13.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r13",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r14.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r14",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r15.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r15",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r16.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r16",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r17.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r17",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r18.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r18",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r19.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r19",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r21.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r21",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.blocks.r23.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.blocks.r23",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.padding.monotone.shape.right",
      {Root::kPredicateRight, "h2c.mu.padding.monotone",
       {}});
  s.shape_value("h2c.mu.padding.max.shape.right",
      {Root::kPredicateRight, "h2c.mu.padding.max",
       {}});
  s.shape_value("h2c.mu.padding.suffix.shape.left.second.first.shared.first.second.first",
      {Root::kPredicateLeft, "h2c.mu.padding.suffix",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("h2c.mu.padding.suffix.shape.left.second.second",
      {Root::kPredicateLeft, "h2c.mu.padding.suffix",
       {{Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.mu.padding.suffix.shape.right",
      {Root::kPredicateRight, "h2c.mu.padding.suffix",
       {}});
  s.shape_value("h2c.mu.padding.zeros.shape.left.second.second.second",
      {Root::kPredicateLeft, "h2c.mu.padding.zeros",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first.shared.first.second",
      {Root::kPredicateLeft, "h2c.c_tilde.r0",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_value("h2c.sib.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first.first.second",
      {Root::kPredicateLeft, "h2c.sib.r0",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_value("h2c.sample.select.start.shape.left.second",
      {Root::kPredicateLeft, "h2c.sample.select.start",
       {{Edge::kSecond}}});
  s.shape_value("h2c.sample.select.start.shape.right",
      {Root::kPredicateRight, "h2c.sample.select.start",
       {}});
  s.shape_value("h2c.sample.select.route.shape.left.first.first.first.shared.first.second.second.first",
      {Root::kPredicateLeft, "h2c.sample.select.route",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("h2c.sample.select.step.shape.right",
      {Root::kPredicateRight, "h2c.sample.select.step",
       {}});
  s.shape_value("h2c.sample.select.route.shape.left.second.first.second.first",
      {Root::kPredicateLeft, "h2c.sample.select.route",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("h2c.sample.mem.unit.shape.right",
      {Root::kPredicateRight, "h2c.sample.mem.unit",
       {}});
  s.shape_value("h2c.sample.mem.origin.shape.left.second.first.second.first",
      {Root::kPredicateLeft, "h2c.sample.mem.origin",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("h2c.sample.mem.shape.left.first.first.second.first.first.first.second.first",
      {Root::kPredicateLeft, "h2c.sample.mem",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("h2c.sample.mem.shape.left.second.first.second.first.first.first.first.first.first",
      {Root::kPredicateLeft, "h2c.sample.mem",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_value("h2c.sample.mem.shape.left.second.first.second.second.first.first.first.first.first",
      {Root::kPredicateLeft, "h2c.sample.mem",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_value("h2c.sample.mem.shape.left.second.first.second.second.first.first.first.first.second.first",
      {Root::kPredicateLeft, "h2c.sample.mem",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("h2c.sample.mem.fresh.shape.left.argument1",
      {Root::kPredicateLeft, "h2c.sample.mem.fresh",
       {{Edge::kArgument, 1}}});
  s.shape_value("h2c.sample.mem.fresh.shape.right",
      {Root::kPredicateRight, "h2c.sample.mem.fresh",
       {}});
  NamedShapeInputs out{
      {"z.digit.low",
       "z.digit.high",
       "z.completion.low",
       "z.completion.high",
       "hint.offset.digit.low",
       "hint.offset.digit.high",
       "hint.slack.digit.low",
       "hint.slack.digit.high",
       "range.static:A.512",
       "mac.blind",
       "key.a_hat",
       "key.t1",
       "z",
       "hint.offset",
       "hint.slack",
       "tr",
       "msg",
       "w1",
       "h2c.mu.out",
       "h2c.c_tilde.r167.value.words",
       "h2c.c_tilde.r167.value",
       "h2c.c_tilde.out",
       "h2c.sib.r23.value.words",
       "h2c.sib.r23.value",
       "h2c.sib.r47.value.words",
       "h2c.sib.r47.value",
       "h2c.sib.out.p0",
       "h2c.sib.out.p1",
       "signature.relation.shape.right",
       "hint.w1_bound.shape.left.argument1.first",
       "hint.w1_bound.shape.right",
       "hint.interval.shape.right.first.shared.first.second.shared.argument1.first",
       "hint.decompose.shape.left.first.second.first.first.second.first",
       "hint.interval.shape.right.second.first",
       "h2c.mu.padding.min.shape.left.second",
       "h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first.shared.first.first.first.second",
       "h2c.mu.padding.output.shape.right",
       "h2c.mu.blocks.r0.shape.left.second.first.second.first.first",
       "h2c.mu.blocks.r0.shape.left.second.second",
       "h2c.mu.blocks.r0.shape.right",
       "h2c.mu.blocks.r1.shape.left.second.second",
       "h2c.mu.blocks.r2.shape.left.second.second",
       "h2c.mu.blocks.r3.shape.left.second.second",
       "h2c.mu.blocks.r4.shape.left.second.second",
       "h2c.mu.blocks.r5.shape.left.second.second",
       "h2c.mu.blocks.r6.shape.left.second.second",
       "h2c.mu.blocks.r7.shape.left.second.second",
       "h2c.mu.blocks.r8.shape.left.second.second",
       "h2c.mu.blocks.r9.shape.left.second.second",
       "h2c.mu.blocks.r10.shape.left.second.second",
       "h2c.mu.blocks.r11.shape.left.second.second",
       "h2c.mu.blocks.r12.shape.left.second.second",
       "h2c.mu.blocks.r13.shape.left.second.second",
       "h2c.mu.blocks.r14.shape.left.second.second",
       "h2c.mu.blocks.r15.shape.left.second.second",
       "h2c.mu.blocks.r16.shape.left.second.second",
       "h2c.mu.blocks.r17.shape.left.second.second",
       "h2c.mu.blocks.r18.shape.left.second.second",
       "h2c.mu.blocks.r19.shape.left.second.second",
       "h2c.mu.blocks.r21.shape.left.second.second",
       "h2c.mu.blocks.r23.shape.left.second.second",
       "h2c.mu.padding.monotone.shape.right",
       "h2c.mu.padding.max.shape.right",
       "h2c.mu.padding.suffix.shape.left.second.first.shared.first.second.first",
       "h2c.mu.padding.suffix.shape.left.second.second",
       "h2c.mu.padding.suffix.shape.right",
       "h2c.mu.padding.zeros.shape.left.second.second.second",
       "h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first.shared.first.second",
       "h2c.sib.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first.first.second",
       "h2c.sample.select.start.shape.left.second",
       "h2c.sample.select.start.shape.right",
       "h2c.sample.select.route.shape.left.first.first.first.shared.first.second.second.first",
       "h2c.sample.select.step.shape.right",
       "h2c.sample.select.route.shape.left.second.first.second.first",
       "h2c.sample.mem.unit.shape.right",
       "h2c.sample.mem.origin.shape.left.second.first.second.first",
       "h2c.sample.mem.shape.left.first.first.second.first.first.first.second.first",
       "h2c.sample.mem.shape.left.second.first.second.first.first.first.first.first.first",
       "h2c.sample.mem.shape.left.second.first.second.second.first.first.first.first.first",
       "h2c.sample.mem.shape.left.second.first.second.second.first.first.first.first.second.first",
       "h2c.sample.mem.fresh.shape.left.argument1",
       "h2c.sample.mem.fresh.shape.right",
       "norm.z.offset",
       "h2c.sample.select.delta",
       "h2c.sample.mem.delta",
       "h2c.sample.select#2.delta",
       "h2c.sample.mem#2.delta"},
      {"signature.relation",
       "hint.w1_bound",
       "hint.decompose",
       "hint.interval",
       "norm.z",
       "hint.offset",
       "hint.slack",
       "hint_weight.weight",
       "h2c.mu.padding.monotone",
       "h2c.mu.padding.max",
       "h2c.mu.padding.min",
       "h2c.mu.padding.suffix",
       "h2c.mu.padding.zeros",
       "h2c.mu.padding.output",
       "h2c.sample.select.start",
       "h2c.sample.select.step",
       "h2c.sample.select.route",
       "h2c.sample.mem.unit",
       "h2c.sample.mem.origin",
       "h2c.sample.mem",
       "h2c.sample.mem.fresh",
       "mac.equal",
       "mac.A",
       "range.norm.z.top",
       "mac.blind.boolean",
       "mac.low",
       "mac.high",
       "mac.nowrap",
       "mac",
       "h.boolean",
       "challenge.c.boolean",
       "hint.w1.boolean",
       "hint.nonpositive.boolean",
       "h2c.sample.mem#2",
       "h2c.sample.select#2.route"},
      {"signature.relation.shape.left.first.second.first.first",
       "signature.relation.shape.left.second.first.first",
       "hint.interval.shape.right.first.shared.second.shared.first",
       "hint.decompose.shape.left.first.first.second.first.first.first.first.second.first",
       "hint.interval.shape.right.first.shared.first.second",
       "hint.interval.shape.right.first.shared.second",
       "hint.interval.shape.right.first",
       "mac.equal.shape.right",
       "h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first",
       "h2c.mu.blocks.r0.shape.left.second.first.first.shared.first.first.first",
       "h2c.mu.padding.suffix.shape.left.first.first",
       "h2c.mu.padding.suffix.shape.left.second.first",
       "h2c.mu.padding.output.shape.left.first.first.shared.first.first",
       "h2c.mu.padding.output.shape.left.first.first",
       "h2c.mu.padding.output.shape.left.second.second.first",
       "h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first",
       "h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first",
       "h2c.sib.r0.shape.left.second.first.first.shared.first.first.first",
       "h2c.sib.r24.shape.left.second.first.first.shared.first.first.first",
       "h2c.sample.select.start.shape.left.first.first",
       "h2c.sample.select.step.shape.left.second.first",
       "h2c.sample.select.route.shape.left.first.first.first.shared.first.first.first.shared.argument0",
       "h2c.sample.select.route.shape.left.first.first.first.shared.first.first.first",
       "h2c.sample.select.route.shape.left.first.first.first",
       "h2c.sample.select.step.shape.left.second.second.first.second.first.first",
       "h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second.shared.second",
       "h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second",
       "h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.first.second",
       "h2c.sample.select.step.shape.left.second.second.first.second.first.second.second",
       "h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second.shared.second",
       "h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second",
       "h2c.sample.mem.unit.shape.left.second.first.first",
       "h2c.sample.mem.shape.left.first.first.second.first.first.first.first.first",
       "mac.equal.shape.left.shared.first.second.second.shared",
       "mac.equal.shape.left.shared.first.second.first",
       "mac.equal.shape.left.shared.first.second.second",
       "mac.equal.shape.left"},
      {}, {"w1.words"}};
  // The second SampleInBall draw's challenge values and predicates (a
  // program drawing SampleInBall's challenges twice; absent elsewhere).
  out.optional = {"h2c.sample.select#2.delta", "h2c.sample.mem#2.delta", "h2c.sample.mem#2",
                  "h2c.sample.select#2.route"};
  return out;
}

// The native naming schema (Lean `GordieHowe.MLDSA44.MldsaNNames` and its V1
// extension `MldsaNNamesV1`,
// formal/GordieHowe/Applications/MLDSA44/Names/Native.lean), with its facts
// class `MldsaNNamesFacts` (Names/NativeFacts.lean): each schema field, in
// its declaration order (the components' fields in order, the extension's
// last), with the kind and source names of the objects it holds. The
// constants are the value aliases of mldsa_native_shape_inputs at their
// reading positions; an index map is a bit view's (its value named) or the
// `.reindex` a selector reaches; the Keccak rounds are families and grids of
// mldsa_keccak_rounds's names; the realization's predicates and the source
// challenges are computed; domain `A`'s run ends before domain `H`'s.
inline NamingSchema mldsa_native_names() {
  using Kind = NamingField::Kind;
  using Form = NamingField::Form;
  using Root = ShapeExprSelector::Root;
  using Edge = ShapeExprSelector::Edge;
  auto one = [](std::string field, Kind kind, std::string name) {
    return NamingField{std::move(field), kind, {std::move(name)}};
  };
  auto list = [](std::string field, Kind kind, std::vector<std::string> names,
                 std::vector<std::string> v1_members = {}) {
    NamingField f{std::move(field), kind, std::move(names), Form::kList};
    f.v1_members = std::move(v1_members);
    return f;
  };
  auto range = [](std::string field, std::string lo, std::string hi) {
    return NamingField{std::move(field), Kind::kPred, {std::move(lo), std::move(hi)}, Form::kRange};
  };
  auto family = [](std::string field, Kind kind, std::vector<std::string> names) {
    return NamingField{std::move(field), kind, std::move(names), Form::kFamily};
  };
  auto grid = [](std::string field, Kind kind, size_t rows, std::vector<std::string> names) {
    return NamingField{std::move(field), kind, std::move(names), Form::kGrid, rows};
  };
  auto v1 = [](NamingField f) {
    f.v1 = true;
    return f;
  };
  auto redraw = [](NamingField f) {
    f.redraw = true;
    return f;
  };
  auto selected = [](std::string field, ShapeExprSelector selector) {
    NamingField f{std::move(field), Kind::kIndexMap};
    f.selector = {std::move(selector)};
    return f;
  };
  auto bits = [](std::string field, std::string value) {
    NamingField f{std::move(field), Kind::kIndexMap, {std::move(value)}};
    f.bits = true;
    return f;
  };
  // The Keccak rounds' predicates: `μ`'s absorb, then the core's (`c̃'`'s
  // seven permutations and the stream's two), 24 rounds each.
  auto rounds_of = [](const std::string &stem, size_t n) {
    std::vector<std::string> out;
    for (size_t r = 0; r < n; ++r) out.push_back(stem + std::to_string(r));
    return out;
  };
  const std::vector<std::string> mu = rounds_of("h2c.mu.blocks.r", 24);
  const std::vector<std::string> ctilde = rounds_of("h2c.c_tilde.r", 168);
  const std::vector<std::string> sib = rounds_of("h2c.sib.r", 48);
  std::vector<std::string> core = ctilde;
  core.insert(core.end(), sib.begin(), sib.end());
  // Each round's name with SUFFIX (its output value, its linear part).
  auto rounds = [](const std::vector<std::string> &preds, const std::string &suffix) {
    std::vector<std::string> out;
    for (const std::string &p : preds) out.push_back(p + suffix);
    return out;
  };
  // The absorbed blocks of `c̃'`'s permutations 2 to 7.
  std::vector<std::string> absorbed;
  for (size_t p = 2; p <= 7; ++p)
    absorbed.push_back("h2c.c_tilde.r" + std::to_string(24 * (p - 1)) + ".shape.absorbed");
  // The `θ` column sums of each round's linear part: the shared entry at the
  // same coordinates below each round's predicate (ROWS 0: a family).
  auto col_sums = [](std::string field, std::vector<std::string> preds, size_t rows) {
    NamingField f{std::move(field), Kind::kExpr, std::move(preds),
                  rows == 0 ? Form::kFamily : Form::kGrid, rows};
    f.selector = {{Root::kPredicateLeft, "",
                   {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst},
                    {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}};
    return f;
  };
  // The second draw's predicates (a V2 program with SampleInBall's second
  // draw: its memory check and selection); none at a program without one.
  NamingField second_draws{"secondDrawPreds", Kind::kPred,
                           {"h2c.sample.mem#2", "h2c.sample.select#2.route"}, Form::kList};
  second_draws.optional_members = second_draws.names;
  NamingField realization{"realizationPreds", Kind::kPred, {}, Form::kRealizationPreds};
  NamingField sources{"sourceChallenges", Kind::kChal, {}, Form::kSourceChallenges};
  NamingField a_range{"aPredRange", Kind::kPred, {"signature.relation"}, Form::kRange};
  a_range.before = "h2c.mu.blocks.r0";
  a_range.domain = "A";
  NamingSchema out{"GordieHowe.MLDSA44.MldsaNNames",
                   "GordieHowe.MLDSA44.MldsaNNamesV1",
                   "GordieHowe.Applications.MLDSA44.Names.NativeFacts",
                   "The native naming schema",
                   {
                    list("hTypedMuValues", Kind::kValue,
                         {"msg", "msg.in_message"}),
                    list("extractorReads", Kind::kValue,
                         {"z", "h", "msg", "msg.in_message", "h2c.c_tilde.out"}),
                    list("extractorHReads", Kind::kValue,
                         {"msg", "msg.in_message", "h2c.c_tilde.out"}),
                    a_range,
                    range("muPreds", "h2c.mu.blocks.r0", "h2c.mu.padding.output"),
                    range("hashPreds", "h2c.mu.blocks.r0", "h2c.sib.r47"),
                    one("predicateCount", Kind::kCount, "predicates"),
                    one("exprCount", Kind::kCount, "exprs"),
                    one("phaseCount", Kind::kCount, "phases"),
                    one("challengeCount", Kind::kCount, "challenges"),
                    one("domainA", Kind::kDomain, "A"),
                    one("domainH", Kind::kDomain, "H"),
                    one("fieldA", Kind::kField, "A"),
                    one("fieldH", Kind::kField, "H"),
                    one("keyAHat", Kind::kValue, "key.a_hat"),
                    one("keyT1", Kind::kValue, "key.t1"),
                    one("z", Kind::kValue, "z"),
                    one("h", Kind::kValue, "h"),
                    one("challengeC", Kind::kValue, "challenge.c"),
                    one("signatureW", Kind::kValue, "signature.w"),
                    one("normZOffset", Kind::kValue, "norm.z.offset"),
                    one("hintW1", Kind::kValue, "hint.w1"),
                    one("hintNonpositive", Kind::kValue, "hint.nonpositive"),
                    one("hintOffset", Kind::kValue, "hint.offset"),
                    one("hintSlack", Kind::kValue, "hint.slack"),
                    one("rangeNormZH0", Kind::kValue, "range.norm.z.h0"),
                    one("rangeNormZH1", Kind::kValue, "range.norm.z.h1"),
                    one("rangeStaticA512", Kind::kValue, "range.static:A.512"),
                    list("zDigits", Kind::kValue,
                         {"range.norm.z.d*"}),
                    list("hintOffsetDigits", Kind::kValue,
                         {"range.hint.offset.d*"}),
                    list("hintSlackDigits", Kind::kValue,
                         {"range.hint.slack.d*"}),
                    one("constZeros1024", Kind::kConst, "signature.relation.shape.right"),
                    one("constBits43", Kind::kConst, "hint.w1_bound.shape.left.argument1.first"),
                    one("constOnes1024", Kind::kConst, "hint.w1_bound.shape.right"),
                    one("constBits0", Kind::kConst, "hint.interval.shape.right.first.shared.first.second.shared.argument1.first"),
                    one("constOne", Kind::kConst, "hint.decompose.shape.left.first.second.first.first.second.first"),
                    one("constGamma2Minus1", Kind::kConst, "hint.interval.shape.right.second.first"),
                    one("constOneH", Kind::kConst, "h2c.mu.padding.min.shape.left.second"),
                    one("zeroH", Kind::kConst, "h2c.mu.padding.max.shape.right"),
                    one("gf16Basis", Kind::kConst, "h2c.mu.padding.suffix.shape.left.second.first.shared.first.second.first"),
                    list("aCells", Kind::kValue,
                         {"h", "challenge.c", "signature.w", "hint.w1", "hint.nonpositive", "range.norm.z.d*", "range.hint.offset.d*", "range.hint.slack.d*"}),
                    list("aBoundValues", Kind::kValue,
                         {"z", "hint.offset", "hint.slack"}),
                    list("nonCommittedSourceValues", Kind::kValue,
                         {"key.a_hat", "key.t1", "tr", "z", "hint.offset", "hint.slack"}),
                    list("aWitnessRoleValues", Kind::kValue,
                         {"z", "h", "challenge.c", "signature.w", "hint.w1", "hint.nonpositive", "hint.offset", "hint.slack"}),
                    one("signatureRelation", Kind::kPred, "signature.relation"),
                    one("hintW1Bound", Kind::kPred, "hint.w1_bound"),
                    one("hintDecompose", Kind::kPred, "hint.decompose"),
                    one("hintInterval", Kind::kPred, "hint.interval"),
                    one("rangeNormZTop", Kind::kPred, "range.norm.z.top"),
                    one("hBoolean", Kind::kPred, "h.boolean"),
                    one("challengeCBoolean", Kind::kPred, "challenge.c.boolean"),
                    one("hintW1Boolean", Kind::kPred, "hint.w1.boolean"),
                    one("hintNonpositiveBoolean", Kind::kPred, "hint.nonpositive.boolean"),
                    one("normZ", Kind::kPred, "norm.z"),
                    one("hintOffsetRange", Kind::kPred, "hint.offset"),
                    one("hintSlackRange", Kind::kPred, "hint.slack"),
                    one("hintWeight", Kind::kPred, "hint_weight.weight"),
                    list("booleanPreds", Kind::kPred,
                         {"h.boolean", "challenge.c.boolean", "hint.w1.boolean", "hint.nonpositive.boolean"}),
                    list("aSourcePreds", Kind::kPred,
                         {"signature.relation", "hint.w1_bound", "hint.decompose", "hint.interval", "h.boolean", "challenge.c.boolean", "hint.w1.boolean", "hint.nonpositive.boolean", "norm.z", "hint.offset", "hint.slack", "hint_weight.weight"}),
                    list("aGadgetSourcePreds", Kind::kPred,
                         {"hint.w1_bound", "hint.decompose", "hint.interval", "h.boolean", "challenge.c.boolean", "hint.w1.boolean", "hint.nonpositive.boolean", "norm.z", "hint.offset", "hint.slack", "hint_weight.weight"}),
                    one("challengeSupport", Kind::kExpr, "signature.relation.shape.left.first.second.first.first"),
                    one("challengeSign", Kind::kExpr, "signature.relation.shape.left.second.first.first"),
                    one("useHintHS", Kind::kExpr, "hint.interval.shape.right.first.shared.second.shared.first"),
                    one("useHintHMinusHS", Kind::kExpr, "hint.decompose.shape.left.first.first.second.first.first.first.first.second.first"),
                    one("useHintIsZero", Kind::kExpr, "hint.interval.shape.right.first.shared.first.second"),
                    one("useHintIsTop", Kind::kExpr, "hint.interval.shape.right.first.shared.second"),
                    one("useHintEndpoint", Kind::kExpr, "hint.interval.shape.right.first"),
                    selected("challengeSupportIdx", {Root::kPredicateLeft, "signature.relation", {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("challengeSignIdx", {Root::kPredicateLeft, "signature.relation", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("constBitsBroadcastIdx", {Root::kPredicateLeft, "hint.w1_bound", {{Edge::kArgument, 1}}}),
                    selected("constBroadcastIdx", {Root::kPredicateRight, "hint.interval", {{Edge::kSecond}}}),
                    one("tr", Kind::kValue, "tr"),
                    one("msg", Kind::kValue, "msg"),
                    one("msgInMessage", Kind::kValue, "msg.in_message"),
                    one("w1Words", Kind::kValue, "w1.words"),
                    one("w1", Kind::kValue, "w1"),
                    one("muBlocksR23Value", Kind::kValue, "h2c.mu.blocks.r23.value"),
                    one("muOutWords", Kind::kValue, "h2c.mu.out.words"),
                    one("muOut", Kind::kValue, "h2c.mu.out"),
                    one("cTildeR167ValueWords", Kind::kValue, "h2c.c_tilde.r167.value.words"),
                    one("cTildeR167Value", Kind::kValue, "h2c.c_tilde.r167.value"),
                    one("cTildeOut", Kind::kValue, "h2c.c_tilde.out"),
                    one("sibR23ValueWords", Kind::kValue, "h2c.sib.r23.value.words"),
                    one("sibR23Value", Kind::kValue, "h2c.sib.r23.value"),
                    one("sibR47ValueWords", Kind::kValue, "h2c.sib.r47.value.words"),
                    one("sibR47Value", Kind::kValue, "h2c.sib.r47.value"),
                    one("sibOutP0", Kind::kValue, "h2c.sib.out.p0"),
                    one("sibOutP1", Kind::kValue, "h2c.sib.out.p1"),
                    one("muPadZeros16", Kind::kConst, "h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first.shared.first.first.first.second"),
                    one("zeros512", Kind::kConst, "h2c.mu.padding.output.shape.right"),
                    one("keccakOnesState", Kind::kConst, "h2c.mu.blocks.r0.shape.left.second.first.second.first.first"),
                    one("keccakZerosState", Kind::kConst, "h2c.mu.blocks.r0.shape.right"),
                    list("keccakRoundConstants", Kind::kValue,
                         {"h2c.mu.blocks.r0.shape.left.second.second", "h2c.mu.blocks.r1.shape.left.second.second", "h2c.mu.blocks.r2.shape.left.second.second", "h2c.mu.blocks.r3.shape.left.second.second", "h2c.mu.blocks.r4.shape.left.second.second", "h2c.mu.blocks.r5.shape.left.second.second", "h2c.mu.blocks.r6.shape.left.second.second", "h2c.mu.blocks.r7.shape.left.second.second", "h2c.mu.blocks.r8.shape.left.second.second", "h2c.mu.blocks.r9.shape.left.second.second", "h2c.mu.blocks.r10.shape.left.second.second", "h2c.mu.blocks.r11.shape.left.second.second", "h2c.mu.blocks.r12.shape.left.second.second", "h2c.mu.blocks.r13.shape.left.second.second", "h2c.mu.blocks.r14.shape.left.second.second", "h2c.mu.blocks.r15.shape.left.second.second", "h2c.mu.blocks.r16.shape.left.second.second", "h2c.mu.blocks.r17.shape.left.second.second", "h2c.mu.blocks.r18.shape.left.second.second", "h2c.mu.blocks.r19.shape.left.second.second", "h2c.mu.blocks.r6.shape.left.second.second", "h2c.mu.blocks.r21.shape.left.second.second", "h2c.mu.blocks.r5.shape.left.second.second", "h2c.mu.blocks.r23.shape.left.second.second"}),
                    one("muPadMonotoneZeros", Kind::kConst, "h2c.mu.padding.monotone.shape.right"),
                    one("muPadSuffix", Kind::kConst, "h2c.mu.padding.suffix.shape.left.second.second"),
                    one("muPadZeros136", Kind::kConst, "h2c.mu.padding.suffix.shape.right"),
                    one("muPadFinalBit", Kind::kConst, "h2c.mu.padding.zeros.shape.left.second.second.second"),
                    one("cTildeInputPad", Kind::kConst, "h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first.shared.first.second"),
                    one("sibInputPad", Kind::kConst, "h2c.sib.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first.first.second"),
                    list("hashWordRoleValues", Kind::kValue,
                         {"w1.words", "h2c.mu.out.words"}),
                    list("muPadConsts", Kind::kValue,
                         {"h2c.mu.padding.min.shape.left.second", "h2c.mu.padding.monotone.shape.right", "h2c.mu.padding.max.shape.right", "h2c.mu.padding.suffix.shape.left.second.second", "h2c.mu.padding.suffix.shape.right", "h2c.mu.padding.zeros.shape.left.second.second.second"}),
                    list("hashInputConsts", Kind::kValue,
                         {"h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first.shared.first.first.first.second", "h2c.mu.padding.output.shape.right", "h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first.shared.first.second", "h2c.sib.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first.first.second"}),
                    list("hashOutputViews", Kind::kValue,
                         {"h2c.c_tilde.out", "h2c.c_tilde.r167.value", "h2c.sib.out.p0", "h2c.sib.r23.value", "h2c.sib.out.p1", "h2c.sib.r47.value"}),
                    one("muPadMonotonePred", Kind::kPred, "h2c.mu.padding.monotone"),
                    one("muPadMaxPred", Kind::kPred, "h2c.mu.padding.max"),
                    one("muPadMinPred", Kind::kPred, "h2c.mu.padding.min"),
                    one("muPadSuffixPred", Kind::kPred, "h2c.mu.padding.suffix"),
                    one("muPadZerosPred", Kind::kPred, "h2c.mu.padding.zeros"),
                    one("muPadOutputPred", Kind::kPred, "h2c.mu.padding.output"),
                    list("muPadPreds", Kind::kPred,
                         {"h2c.mu.padding.monotone", "h2c.mu.padding.max", "h2c.mu.padding.min", "h2c.mu.padding.suffix", "h2c.mu.padding.zeros", "h2c.mu.padding.output"}),
                    list("muPadPredsNoOutput", Kind::kPred,
                         {"h2c.mu.padding.monotone", "h2c.mu.padding.max", "h2c.mu.padding.min", "h2c.mu.padding.suffix", "h2c.mu.padding.zeros"}),
                    one("muBuffer", Kind::kExpr, "h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first"),
                    one("muAbsorbed", Kind::kExpr, "h2c.mu.blocks.r0.shape.left.second.first.first.shared.first.first.first"),
                    one("muPadShiftedFlags", Kind::kExpr, "h2c.mu.padding.suffix.shape.left.first.first"),
                    one("muPadPackedBytes", Kind::kExpr, "h2c.mu.padding.suffix.shape.left.second.first"),
                    one("muPadSelectorPair", Kind::kExpr, "h2c.mu.padding.output.shape.left.first.first.shared.first.first"),
                    one("muPadSelector", Kind::kExpr, "h2c.mu.padding.output.shape.left.first.first"),
                    one("muOutView", Kind::kExpr, "h2c.mu.padding.output.shape.left.second.second.first"),
                    one("cTildeInput", Kind::kExpr, "h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first"),
                    one("cTildeAbsorbed0", Kind::kExpr, "h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first"),
                    one("sibAbsorbed", Kind::kExpr, "h2c.sib.r0.shape.left.second.first.first.shared.first.first.first"),
                    one("sibSqueezeInput", Kind::kExpr, "h2c.sib.r24.shape.left.second.first.first.shared.first.first.first"),
                    family("cTildeAbsorbed", Kind::kExpr, absorbed),
                    family("muRoundPreds", Kind::kPred, rounds(mu, "")),
                    grid("coreRoundPreds", Kind::kPred, 9, rounds(core, "")),
                    family("muRoundOutputs", Kind::kValue, rounds(mu, ".shape.output")),
                    grid("cTildeRoundOutputs", Kind::kValue, 7, rounds(ctilde, ".shape.output")),
                    grid("sibRoundOutputs", Kind::kValue, 2, rounds(sib, ".shape.output")),
                    family("muRoundLinear", Kind::kExpr, rounds(mu, ".shape.linear")),
                    grid("coreRoundLinear", Kind::kExpr, 9, rounds(core, ".shape.linear")),
                    col_sums("muRoundColSums", mu, 0),
                    col_sums("coreRoundColSums", core, 9),
                    family("muRoundWords", Kind::kValue, rounds(mu, ".value.words")),
                    grid("cTildeRoundWords", Kind::kValue, 7, rounds(ctilde, ".value.words")),
                    grid("sibRoundWords", Kind::kValue, 2, rounds(sib, ".value.words")),
                    bits("w1WordsBitViewIdx", "w1"),
                    bits("roundWordsViewIdx", "h2c.mu.blocks.r0.value"),
                    bits("muOutViewIdx", "h2c.mu.out"),
                    bits("cTildeOutViewIdx", "h2c.c_tilde.out"),
                    bits("sibOutViewIdx", "h2c.sib.out.p0"),
                    selected("run512Idx", {Root::kPredicateLeft, "h2c.mu.padding.output", {{Edge::kSecond}, {Edge::kFirst}}}),
                    selected("run528Idx", {Root::kPredicateLeft, "h2c.mu.padding.suffix", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("run560Idx", {Root::kPredicateLeft, "h2c.mu.padding.suffix", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("keccakRateIdx", {Root::kPredicateLeft, "h2c.mu.padding.suffix", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("keccakStateIdx", {Root::kPredicateLeft, "h2c.mu.blocks.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("keccakThetaColSumIdx", {Root::kPredicateLeft, "h2c.mu.blocks.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}}),
                    selected("keccakLin1Idx", {Root::kPredicateLeft, "h2c.mu.blocks.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}}),
                    selected("keccakLin2Idx", {Root::kPredicateLeft, "h2c.mu.blocks.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("keccakLin3Idx", {Root::kPredicateLeft, "h2c.mu.blocks.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("keccakLin4Idx", {Root::kPredicateLeft, "h2c.mu.blocks.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}}),
                    selected("keccakLin5Idx", {Root::kPredicateLeft, "h2c.mu.blocks.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("keccakChi1Idx", {Root::kPredicateLeft, "h2c.mu.blocks.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("keccakChi2Idx", {Root::kPredicateLeft, "h2c.mu.blocks.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}}}),
                    selected("flagsShiftIdx", {Root::kPredicateLeft, "h2c.mu.padding.monotone", {{Edge::kFirst}}}),
                    selected("flagsIdx", {Root::kPredicateLeft, "h2c.mu.padding.monotone", {{Edge::kSecond}, {Edge::kFirst}}}),
                    selected("muPadZeros135Idx", {Root::kPredicateLeft, "h2c.mu.padding.monotone", {{Edge::kSecond}, {Edge::kSecond}}}),
                    selected("flag98Idx", {Root::kPredicateLeft, "h2c.mu.padding.max", {}}),
                    selected("flag65Idx", {Root::kPredicateLeft, "h2c.mu.padding.min", {{Edge::kFirst}}}),
                    selected("run136Idx", {Root::kPredicateLeft, "h2c.mu.padding.suffix", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("byteBitRepIdx", {Root::kPredicateLeft, "h2c.mu.padding.suffix", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("byteConstZeroIdx", {Root::kPredicateLeft, "h2c.mu.padding.zeros", {{Edge::kFirst}, {Edge::kSecond}}}),
                    selected("run2Idx", {Root::kPredicateLeft, "h2c.mu.padding.output", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("entry0Idx", {Root::kPredicateLeft, "h2c.mu.padding.output", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}}),
                    selected("entry1Idx", {Root::kPredicateLeft, "h2c.mu.padding.output", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}}}),
                    selected("zeros512Idx", {Root::kPredicateLeft, "h2c.mu.padding.output", {{Edge::kFirst}}}),
                    selected("w1RunIdx", {Root::kPredicateLeft, "h2c.c_tilde.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("cTildePaddedIdx", {Root::kPredicateLeft, "h2c.c_tilde.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("cTildeMessageIdx", {Root::kPredicateLeft, "h2c.c_tilde.r0", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("cTildeBlock1Idx", {Root::kPredicateLeft, "h2c.c_tilde.r24", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("cTildeBlock2Idx", {Root::kPredicateLeft, "h2c.c_tilde.r48", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("cTildeBlock3Idx", {Root::kPredicateLeft, "h2c.c_tilde.r72", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("cTildeBlock4Idx", {Root::kPredicateLeft, "h2c.c_tilde.r96", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("cTildeBlock5Idx", {Root::kPredicateLeft, "h2c.c_tilde.r120", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("cTildeBlock6Idx", {Root::kPredicateLeft, "h2c.c_tilde.r144", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    one("selectJ", Kind::kValue, "h2c.sample.select.j"),
                    one("selectThresholdWords", Kind::kValue, "h2c.sample.select.threshold.words"),
                    one("selectThreshold", Kind::kValue, "h2c.sample.select.threshold"),
                    one("sampleSelectDeltaValue", Kind::kValue, "h2c.sample.select.delta"),
                    one("memReadValue", Kind::kValue, "h2c.sample.mem.read_value"),
                    one("memReadOrigin", Kind::kValue, "h2c.sample.mem.read_origin"),
                    one("memCEnc", Kind::kValue, "h2c.sample.mem.c_enc"),
                    one("memFinalOrigin", Kind::kValue, "h2c.sample.mem.final_origin"),
                    one("memUnit", Kind::kValue, "h2c.sample.mem.unit"),
                    one("memOrigin", Kind::kValue, "h2c.sample.mem.origin"),
                    one("sampleMemDeltaValue", Kind::kValue, "h2c.sample.mem.delta"),
                    one("selectStartBits", Kind::kConst, "h2c.sample.select.start.shape.left.second"),
                    one("selectZeros8", Kind::kConst, "h2c.sample.select.start.shape.right"),
                    one("selectOnes225", Kind::kConst, "h2c.sample.select.route.shape.left.first.first.first.shared.first.second.second.first"),
                    one("selectZeros2104", Kind::kConst, "h2c.sample.select.step.shape.right"),
                    one("selectLabels", Kind::kConst, "h2c.sample.select.route.shape.left.second.first.second.first"),
                    one("memZeros39", Kind::kConst, "h2c.sample.mem.unit.shape.right"),
                    one("memOriginBasis", Kind::kConst, "h2c.sample.mem.origin.shape.left.second.first.second.first"),
                    one("memAddresses", Kind::kConst, "h2c.sample.mem.shape.left.first.first.second.first.first.first.second.first"),
                    one("memUntouchedAddresses", Kind::kConst, "h2c.sample.mem.shape.left.second.first.second.first.first.first.first.first.first"),
                    one("memZeros217", Kind::kConst, "h2c.sample.mem.shape.left.second.first.second.second.first.first.first.first.first"),
                    one("memStepOrigins", Kind::kConst, "h2c.sample.mem.shape.left.second.first.second.second.first.first.first.first.second.first"),
                    one("memStepOriginBits", Kind::kConst, "h2c.sample.mem.fresh.shape.left.argument1"),
                    one("memOnes39", Kind::kConst, "h2c.sample.mem.fresh.shape.right"),
                    list("hTypedValues", Kind::kValue,
                         {"msg", "msg.in_message", "h2c.sample.select.j", "h2c.sample.mem.read_value", "h2c.sample.mem.read_origin", "h2c.sample.mem.c_enc", "h2c.sample.mem.final_origin", "h2c.sample.mem.unit", "h2c.sample.mem.origin"}),
                    list("hTypedCoreValues", Kind::kValue,
                         {"h2c.sample.select.j", "h2c.sample.mem.read_value", "h2c.sample.mem.read_origin", "h2c.sample.mem.c_enc", "h2c.sample.mem.final_origin", "h2c.sample.mem.unit", "h2c.sample.mem.origin"}),
                    list("sampleReads", Kind::kValue,
                         {"h2c.sib.out.p0", "h2c.sib.out.p1", "h2c.sample.select.j", "h2c.sample.select.threshold", "h2c.sample.mem.read_value", "h2c.sample.mem.read_origin", "h2c.sample.mem.c_enc", "h2c.sample.mem.final_origin", "h2c.sample.mem.unit", "h2c.sample.mem.origin"}),
                    list("hWordCells", Kind::kValue,
                         {"w1.words", "h2c.mu.out.words", "h2c.sample.select.threshold.words", "h2c.sample.mem.read_value", "h2c.sample.mem.c_enc", "h2c.sample.mem.final_origin", "h2c.sample.mem.unit", "h2c.sample.mem.origin"}),
                    list("hBitCells", Kind::kValue,
                         {"msg", "msg.in_message", "h2c.sample.select.j", "h2c.sample.mem.read_origin"}),
                    list("memCells", Kind::kValue,
                         {"h2c.sample.mem.read_value", "h2c.sample.mem.read_origin", "h2c.sample.mem.c_enc", "h2c.sample.mem.final_origin", "h2c.sample.mem.unit", "h2c.sample.mem.origin"}),
                    list("memWordCells", Kind::kValue,
                         {"h2c.sample.mem.read_value", "h2c.sample.mem.c_enc", "h2c.sample.mem.final_origin", "h2c.sample.mem.unit", "h2c.sample.mem.origin"}),
                    list("selectionRoleValues", Kind::kValue,
                         {"h2c.sample.select.j", "h2c.sample.select.threshold.words", "h2c.sample.mem.read_value", "h2c.sample.mem.read_origin", "h2c.sample.mem.c_enc", "h2c.sample.mem.final_origin", "h2c.sample.mem.unit", "h2c.sample.mem.origin"}),
                    list("ringReadValues", Kind::kValue,
                         {"z", "h", "challenge.c", "signature.w", "norm.z.offset", "hint.w1", "hint.nonpositive", "hint.offset", "hint.slack", "w1", "h2c.mu.out", "h2c.c_tilde.out", "h2c.sample.select.j", "h2c.sample.select.threshold.words", "h2c.sample.mem.read_value", "h2c.sample.mem.read_origin", "h2c.sample.mem.c_enc", "h2c.sample.mem.final_origin", "h2c.sample.mem.unit", "h2c.sample.mem.origin"}),
                    one("selectStart", Kind::kPred, "h2c.sample.select.start"),
                    one("selectStep", Kind::kPred, "h2c.sample.select.step"),
                    one("selectRoute", Kind::kPred, "h2c.sample.select.route"),
                    one("memUnitPred", Kind::kPred, "h2c.sample.mem.unit"),
                    one("memOriginPred", Kind::kPred, "h2c.sample.mem.origin"),
                    one("memPermutation", Kind::kPred, "h2c.sample.mem"),
                    one("memFresh", Kind::kPred, "h2c.sample.mem.fresh"),
                    range("hPreds", "h2c.mu.blocks.r0", "h2c.sample.mem.fresh"),
                    range("corePreds", "h2c.c_tilde.r0", "h2c.sample.mem.fresh"),
                    range("samplePreds", "h2c.sample.select.start", "h2c.sample.mem.fresh"),
                    list("selectPreds", Kind::kPred,
                         {"h2c.sample.select.start", "h2c.sample.select.step", "h2c.sample.select.route"}),
                    list("memPreds", Kind::kPred,
                         {"h2c.sample.mem.unit", "h2c.sample.mem.origin", "h2c.sample.mem", "h2c.sample.mem.fresh"}),
                    second_draws,
                    one("selectThresholds", Kind::kExpr, "h2c.sample.select.start.shape.left.first.first"),
                    one("selectThresholdRows", Kind::kExpr, "h2c.sample.select.step.shape.left.second.first"),
                    one("selectStreamBits", Kind::kExpr, "h2c.sample.select.route.shape.left.first.first.first.shared.first.first.first.shared.argument0"),
                    one("selectAccept", Kind::kExpr, "h2c.sample.select.route.shape.left.first.first.first.shared.first.first.first"),
                    one("selection", Kind::kExpr, "h2c.sample.select.route.shape.left.first.first.first"),
                    one("selectionRows", Kind::kExpr, "h2c.sample.select.step.shape.left.second.second.first.second.first.first"),
                    one("selectThrBit0", Kind::kExpr, "h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second.shared.second"),
                    one("selectAnd01", Kind::kExpr, "h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second"),
                    one("selectThrBit2", Kind::kExpr, "h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.first.second"),
                    one("selectAnd03", Kind::kExpr, "h2c.sample.select.step.shape.left.second.second.first.second.first.second.second"),
                    one("selectThrBit4", Kind::kExpr, "h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second.shared.second"),
                    one("selectAnd45", Kind::kExpr, "h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second"),
                    one("memSigns", Kind::kExpr, "h2c.sample.mem.unit.shape.left.second.first.first"),
                    one("memSelectedAddresses", Kind::kExpr, "h2c.sample.mem.shape.left.first.first.second.first.first.first.first.first"),
                    bits("thresholdWordsViewIdx", "h2c.sample.select.threshold"),
                    selected("run256Idx", {Root::kPredicateLeft, "h2c.sample.mem", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("thresholdLowPairsIdx", {Root::kPredicateLeft, "h2c.sample.select.start", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kArgument, 0}}}),
                    selected("identity264Idx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("dupPairsIdx", {Root::kPredicateLeft, "h2c.sample.select.start", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("thresholdDecodeIdx", {Root::kPredicateLeft, "h2c.sample.select.start", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("first8Idx", {Root::kPredicateLeft, "h2c.sample.select.start", {{Edge::kFirst}}}),
                    selected("rowsNextIdx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kFirst}}}),
                    selected("rowsPrevIdx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("streamFrom64Idx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kArgument, 0}, {Edge::kShared}}}),
                    selected("first39Idx", {Root::kPredicateLeft, "h2c.sample.mem.unit", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}}}),
                    selected("rows39To263Idx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}}),
                    selected("from312Idx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}}}),
                    selected("topBitsIdx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kSecond}}}),
                    selected("rows0To262Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("selectCol0Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}, {Edge::kSecond}, {Edge::kShared}, {Edge::kSecond}, {Edge::kShared}}}),
                    selected("selectLevel1Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("selectCol1Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}}}),
                    selected("selectLevel2Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("selectCol2Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}}}),
                    selected("selectLevel3Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("selectCol3Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("selectLevel4Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("selectCol4Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kSecond}, {Edge::kShared}}}),
                    selected("selectLevel5Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("selectCol5Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}}}),
                    selected("selectLevel6Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("selectCol6Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("selectLevel7Idx", {Root::kPredicateLeft, "h2c.sample.select.step", {{Edge::kSecond}, {Edge::kSecond}}}),
                    selected("zeros264Idx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kThird}}}),
                    selected("identity2112Idx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("perByteUIdx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("broadcast39Idx", {Root::kPredicateLeft, "h2c.sample.mem.unit", {{Edge::kSecond}, {Edge::kSecond}}}),
                    selected("identity312Idx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("perByteU39Idx", {Root::kPredicateLeft, "h2c.sample.select.route", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("identity234Idx", {Root::kPredicateLeft, "h2c.sample.mem.origin", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("originBasisIdx", {Root::kPredicateLeft, "h2c.sample.mem.origin", {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}}}),
                    selected("deltaBroadcast295Idx", {Root::kPredicateLeft, "h2c.sample.mem", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}}),
                    selected("identity295Idx", {Root::kPredicateLeft, "h2c.sample.mem", {{Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}}),
                    one("sampleSelectDelta", Kind::kChal, "h2c.sample.select.delta"),
                    one("sampleMemDelta", Kind::kChal, "h2c.sample.mem.delta"),
                    sources,
                    one("macA", Kind::kPred, "mac.A"),
                    one("macEqual", Kind::kPred, "mac.equal"),
                    realization,
                    one("macEqualRight", Kind::kExpr, "mac.equal.shape.right"),
                    one("decodedSign", Kind::kExpr, "mac.equal.shape.left.shared.first.second.second.shared"),
                    one("decodedSupport", Kind::kExpr, "mac.equal.shape.left.shared.first.second.first"),
                    one("decodedSignAlias", Kind::kExpr, "mac.equal.shape.left.shared.first.second.second"),
                    one("macEqualLeft", Kind::kExpr, "mac.equal.shape.left"),
                    selected("macEqualRightIdx", {Root::kPredicateRight, "mac.equal", {{Edge::kShared}}}),
                    selected("macEqualLeftIdx", {Root::kPredicateLeft, "mac.equal", {{Edge::kShared}}}),
                    v1(one("macBlindBoolean", Kind::kPred, "mac.blind.boolean")),
                    v1(one("macLow", Kind::kPred, "mac.low")),
                    v1(one("macHigh", Kind::kPred, "mac.high")),
                    v1(one("macNowrap", Kind::kPred, "mac.nowrap")),
                    v1(one("mac", Kind::kPred, "mac")),
                    v1(list("ringAPreds", Kind::kPred,
                         {"hint.w1_bound", "hint.decompose", "hint.interval", "range.norm.z.top", "h.boolean", "challenge.c.boolean", "hint.w1.boolean", "hint.nonpositive.boolean", "mac.blind.boolean", "norm.z", "hint.offset", "hint.slack", "hint_weight.weight"})),
                    redraw(one("memPermutationCopy", Kind::kPred, "h2c.sample.mem#2")),
                    redraw(one("selectRouteCopy", Kind::kPred, "h2c.sample.select#2.route")),
                    redraw(one("sampleSelectDeltaCopy", Kind::kChal, "h2c.sample.select#2.delta")),
                    redraw(one("sampleMemDeltaCopy", Kind::kChal, "h2c.sample.mem#2.delta")),
                    redraw(one("sampleSelectDeltaCopyValue", Kind::kValue, "h2c.sample.select#2.delta")),
                    redraw(one("sampleMemDeltaCopyValue", Kind::kValue, "h2c.sample.mem#2.delta"))
                   }};
  // SampleInBall's second draw (Lean `MldsaNSecondDrawNames`): each delta
  // drawn again, its value, and the copies of the selection's route and the
  // memory check read at it.
  out.schema_redraw = "GordieHowe.MLDSA44.MldsaNSecondDrawNames";
  out.redraws = {{"sampleSelectDelta", "sampleSelectDeltaCopy", "sampleSelectDeltaValue",
                  "sampleSelectDeltaCopyValue", {{"selectRoute", "selectRouteCopy"}}},
                 {"sampleMemDelta", "sampleMemDeltaCopy", "sampleMemDeltaValue",
                  "sampleMemDeltaCopyValue", {{"memPermutation", "memPermutationCopy"}}}};
  out.facts_class = "GordieHowe.MLDSA44.MldsaNNamesFacts";
  out.facts = {{"muPreds_lo", "rfl"},
               {"corePreds_lo", "rfl"},
               {"corePreds_hi", "rfl"},
               {"muPreds_le", "by decide"},
               {"corePreds_le", "by decide"},
               {"hTypedValues_eq", "rfl"},
               {"extractorReads_eq", "rfl"},
               {"aGadgetSourcePreds_eq", "rfl"},
               {"aSourcePreds_eq", "rfl"},
               {"aPredRange_hi", "rfl"},
               {"hTypedCoreValues_eq", "rfl"},
               {"ringReadValues_eq", "rfl"}};
  // The facts about the names alone the honest proofs read (EMITTER-CONTRACT
  // §5), each as the hand-written classes state it.
  const std::string mem = "[(names.memReadValue : Nat), names.memReadOrigin, names.memCEnc, "
                          "names.memFinalOrigin, names.memUnit, names.memOrigin]";
  out.name_facts = {
      {"hashInputs_ne",
       "**The hash's committed inputs** (the buffer, its flags, `w1`'s and `μ`'s words) **are "
       "distinct.**",
       "(names.msgInMessage : Nat) ≠ names.msg ∧ (names.w1Words : Nat) ≠ names.msg ∧\n"
       "      (names.w1Words : Nat) ≠ names.msgInMessage ∧ (names.muOutWords : Nat) ≠ names.msg ∧\n"
       "      (names.muOutWords : Nat) ≠ names.msgInMessage ∧ (names.muOutWords : Nat) ≠ names.w1Words",
       "by decide"},
      {"memCells_ne", "**The memory check's committed cells are distinct.**",
       "(names.memReadOrigin : Nat) ≠ names.memReadValue ∧\n"
       "      (names.memCEnc : Nat) ≠ names.memReadValue ∧\n"
       "      (names.memCEnc : Nat) ≠ names.memReadOrigin ∧\n"
       "      (names.memFinalOrigin : Nat) ≠ names.memReadValue ∧\n"
       "      (names.memFinalOrigin : Nat) ≠ names.memReadOrigin ∧\n"
       "      (names.memFinalOrigin : Nat) ≠ names.memCEnc ∧\n"
       "      (names.memUnit : Nat) ≠ names.memReadValue ∧\n"
       "      (names.memUnit : Nat) ≠ names.memReadOrigin ∧\n"
       "      (names.memUnit : Nat) ≠ names.memCEnc ∧\n"
       "      (names.memUnit : Nat) ≠ names.memFinalOrigin ∧\n"
       "      (names.memOrigin : Nat) ≠ names.memReadValue ∧\n"
       "      (names.memOrigin : Nat) ≠ names.memReadOrigin ∧\n"
       "      (names.memOrigin : Nat) ≠ names.memCEnc ∧\n"
       "      (names.memOrigin : Nat) ≠ names.memFinalOrigin ∧\n"
       "      (names.memOrigin : Nat) ≠ names.memUnit",
       "by decide"},
      {"selCells_ne",
       "**The selection's committed cells are distinct, and none is a memory cell.**",
       "(names.selectThresholdWords : Nat) ≠ names.selectJ ∧\n      ∀ v ∈ " + mem +
           ",\n        v ≠ names.selectJ ∧ v ≠ names.selectThresholdWords",
       "by decide"},
      {"hWordCells_eq", "**Domain `H`'s committed word cells**, by name.",
       "names.hWordCells = [names.w1Words, names.muOutWords, names.selectThresholdWords,\n"
       "      names.memReadValue, names.memCEnc, names.memFinalOrigin, names.memUnit, names.memOrigin]",
       "by decide"},
      {"hBitCells_eq", "**Domain `H`'s committed bit cells**, by name.",
       "names.hBitCells = [names.msg, names.msgInMessage, names.selectJ, names.memReadOrigin]",
       "by decide"},
      {"memCells_eq", "**The memory check's committed cells**, by name.",
       "names.memCells = [names.memReadValue, names.memReadOrigin, names.memCEnc,\n"
       "      names.memFinalOrigin, names.memUnit, names.memOrigin]",
       "by decide"},
      {"aCells_eq", "**Domain `A`'s committed values**, by name.",
       "names.aCells = [names.h, names.challengeC, names.signatureW, names.hintW1,\n"
       "      names.hintNonpositive] ++ names.zDigits ++ names.hintOffsetDigits ++ names.hintSlackDigits",
       "by decide"},
      {"aSourcePreds_eq", "**Domain `A`'s source predicates**, by name.",
       "names.aSourcePreds = [names.signatureRelation, names.hintW1Bound, names.hintDecompose,\n"
       "      names.hintInterval, names.hBoolean, names.challengeCBoolean, names.hintW1Boolean,\n"
       "      names.hintNonpositiveBoolean, names.normZ, names.hintOffsetRange, names.hintSlackRange,\n"
       "      names.hintWeight]",
       "by decide"},
      {"preds_cover",
       "**Every predicate** is domain `H`'s, the crossing `mac.equal`, a realization predicate, "
       "one of domain `A`'s source predicates or one of the second draw's (checked on the "
       "predicate table by the export).",
       "∀ q < names.predicateCount, ((names.hPreds.lo : Nat) ≤ q ∧ q ≤ names.hPreds.hi) ∨\n"
       "      q = names.macEqual ∨ q ∈ names.realizationPreds.map RealizedProgram.Id.val ∨\n"
       "      q ∈ names.aSourcePreds.map RealizedProgram.Id.val ∨\n"
       "      q ∈ names.secondDrawPreds.map RealizedProgram.Id.val",
       "by decide +kernel",
       {"hPreds", "macEqual", "realizationPreds", "aSourcePreds", "secondDrawPreds"}},
      {"wordsOwner_checks",
       "**The rounds' words are distinct values**, none the buffer, its flags, `w1`'s or `μ`'s "
       "words.",
       "(∀ p t, NN.wordsOwner? (NN.wordsVal p t) = some (p, t)) ∧\n"
       "      NN.wordsOwner? names.msg = none ∧ NN.wordsOwner? names.msgInMessage = none ∧\n"
       "      NN.wordsOwner? names.w1Words = none ∧ NN.wordsOwner? names.muOutWords = none",
       "by decide +kernel"},
      {"cells_notHash",
       "**The selection's and the memory check's committed cells are no hash values.**",
       "¬ GordieHowe.MLDSA44.IsHashValue (program := Program.program) names.selectJ ∧\n"
       "      ¬ GordieHowe.MLDSA44.IsHashValue (program := Program.program) "
       "names.selectThresholdWords ∧\n      ∀ v ∈ " + mem +
           ",\n        ¬ GordieHowe.MLDSA44.IsHashValue (program := Program.program) v",
       "by decide +kernel"},
      {"hPreds_toList",
       "**Domain `H`'s predicates** are `μ`'s rounds, `μ`'s padding, the core's rounds, the "
       "selection's and the memory check's, in this order.",
       "names.hPreds.toList =\n"
       "      (List.finRange 24).map (NN.roundPred 0) ++\n"
       "      ([names.muPadMonotonePred, names.muPadMaxPred, names.muPadMinPred,\n"
       "        names.muPadSuffixPred, names.muPadZerosPred, names.muPadOutputPred] :\n"
       "        List RealizedProgram.PredId).map RealizedProgram.Id.val ++\n"
       "      (List.finRange 9).flatMap (fun p => (List.finRange 24).map (NN.roundPred p.succ)) ++\n"
       "      ([names.selectStart, names.selectStep, names.selectRoute, names.memUnitPred,\n"
       "        names.memOriginPred, names.memPermutation, names.memFresh] :\n"
       "        List RealizedProgram.PredId).map RealizedProgram.Id.val",
       "by decide +kernel"},
      {"aCellOf_roles",
       "**Each committed cell of domain `A` has its role** (the cells are distinct).",
       "∀ p ∈ GordieHowe.MLDSA44.Native.aCellRoles Program.program,\n"
       "      GordieHowe.MLDSA44.Native.aCellOf? Program.program p.1 = some p.2",
       "by decide"},
      {"secondDrawPreds_eq",
       "**The second draw's predicates** are the copies of the memory check and the "
       "selection's route, by name.",
       "names.secondDrawPreds = [names.memPermutationCopy, names.selectRouteCopy]",
       "by decide", {}, false, true}};
  out.fact_imports = {"GordieHowe.Applications.MLDSA44.Names.NativeDefs"};
  // The rounds' word slots of the source-role table, row = permutation, and
  // the table's fixed slots (Lean Honest/SourceSlots.lean).
  out.role_slots.cls = "GordieHowe.MLDSA44.MldsaNRoleSlots";
  out.role_slots.module = "GordieHowe.Applications.MLDSA44.Names.NativeRoles";
  out.role_slots.field = "hashRoundSlots";
  out.role_slots.rows = 10;
  out.role_slots.role = SourceRole::kHashWord;
  out.role_slots.names = rounds(mu, ".value.words");
  for (const std::string &n : rounds(core, ".value.words")) out.role_slots.names.push_back(n);
  out.role_slots.facts_class = "GordieHowe.MLDSA44.MldsaNRoleSlotsFacts";
  out.role_slots.facts = {{"rows", "rfl"},
                          {"count", "rfl"},
                          {"stride_pos", "by decide"},
                          {"row_le", "by decide"},
                          {"mu_lt_base", "by decide"}};
  out.role_slots.fixed = mldsa_fixed_source_slots();
  out.role_slots.above = 3;
  // The objects the frontends read through `shape_decide`'s numeral-keyed
  // rewrites (the module Reads).
  out.reads.values = {"keyAHat", "keyT1", "z", "h", "challengeC", "signatureW", "normZOffset",
                      "hintW1", "hintNonpositive", "hintOffset", "hintSlack", "tr", "msg",
                      "msgInMessage", "w1", "muBlocksR23Value", "muOut", "cTildeR167ValueWords",
                      "cTildeR167Value", "cTildeOut", "sibR23ValueWords", "sibR23Value",
                      "sibR47ValueWords", "sibR47Value", "sibOutP0", "sibOutP1", "selectJ",
                      "selectThreshold", "sampleSelectDeltaValue", "memReadValue",
                      "memReadOrigin", "memCEnc", "memFinalOrigin", "memUnit", "memOrigin",
                      "sampleMemDeltaValue", "constZeros1024", "constBits43", "constOnes1024",
                      "constBits0", "constOne", "constGamma2Minus1", "constOneH", "zeroH",
                      "gf16Basis", "muPadZeros16", "zeros512", "keccakOnesState",
                      "keccakZerosState", "keccakRoundConstants", "muPadMonotoneZeros",
                      "muPadSuffix", "muPadZeros136", "muPadFinalBit", "cTildeInputPad",
                      "sibInputPad", "selectStartBits", "selectZeros8", "selectOnes225",
                      "selectZeros2104", "selectLabels", "memZeros39", "memOriginBasis",
                      "memAddresses", "memUntouchedAddresses", "memZeros217", "memStepOrigins",
                      "memStepOriginBits", "memOnes39", "sampleSelectDeltaCopyValue",
                      "sampleMemDeltaCopyValue"};
  out.reads.exprs = {"challengeSupport", "challengeSign", "useHintHS", "useHintHMinusHS",
                     "useHintIsZero", "useHintIsTop", "useHintEndpoint", "muBuffer", "muAbsorbed",
                     "muPadShiftedFlags", "muPadPackedBytes", "muPadSelectorPair",
                     "muPadSelector", "muOutView", "cTildeInput", "cTildeAbsorbed0",
                     "cTildeAbsorbed", "sibAbsorbed", "sibSqueezeInput", "selectThresholds",
                     "selectThresholdRows", "selectStreamBits", "selectAccept", "selection",
                     "selectionRows", "selectThrBit0", "selectAnd01", "selectThrBit2",
                     "selectAnd03", "selectThrBit4", "selectAnd45", "memSigns",
                     "memSelectedAddresses", "macEqualRight", "decodedSign", "decodedSupport",
                     "decodedSignAlias", "macEqualLeft"};
  out.reads.preds = {"signatureRelation", "hintW1Bound", "hintDecompose", "hintInterval",
                     "hBoolean", "challengeCBoolean", "hintW1Boolean", "hintNonpositiveBoolean",
                     "normZ", "hintOffsetRange", "hintSlackRange", "hintWeight",
                     "muPadMonotonePred", "muPadMaxPred", "muPadMinPred", "muPadSuffixPred",
                     "muPadZerosPred", "muPadOutputPred", "selectStart", "selectStep",
                     "selectRoute", "memOriginPred", "memPermutation", "memFresh", "macEqual",
                     "memPermutationCopy", "selectRouteCopy"};
  out.reads.bool_preds = {"booleanPreds"};
  out.reads.node_reads = {"extractorReads", "sampleReads"};
  out.reads.chals = {"sampleSelectDelta", "sampleMemDelta", "sampleSelectDeltaCopy",
                     "sampleMemDeltaCopy"};
  out.reads.domains = {"domainA", "domainH"};
  out.reads.len_refs = {"decodedSign", "decodedSupport", "decodedSignAlias", "macEqualLeft"};
  return out;
}

// The emulated naming schema (Lean `GordieHowe.MLDSA44.Emulated.MldsaENames`
// and its V1 extension `MldsaENamesV1`,
// formal/GordieHowe/Applications/MLDSA44/Names/Emulated.lean): each schema
// field, in its declaration order (the extension's last), with the kind
// and source names of the objects it holds. The constants are the value
// aliases of mldsa_emulated_shape_inputs at their reading positions.
inline NamingSchema mldsa_emulated_names() {
  using Kind = NamingField::Kind;
  using Form = NamingField::Form;
  using Root = ShapeExprSelector::Root;
  using Edge = ShapeExprSelector::Edge;
  auto one = [](std::string field, Kind kind, std::string name) {
    return NamingField{std::move(field), kind, {std::move(name)}};
  };
  auto list = [](std::string field, Kind kind, std::vector<std::string> names,
                 std::vector<std::string> v1_members = {}) {
    NamingField f{std::move(field), kind, std::move(names), Form::kList};
    f.v1_members = std::move(v1_members);
    return f;
  };
  auto v1 = [](NamingField f) {
    f.v1 = true;
    return f;
  };
  auto redraw = [](NamingField f) {
    f.redraw = true;
    return f;
  };
  auto selected = [](std::string field, ShapeExprSelector selector) {
    NamingField f{std::move(field), Kind::kIndexMap};
    f.selector = {std::move(selector)};
    return f;
  };
  NamingField held{"heldPreds", Kind::kPred, {"h2c.mu.blocks.r0", "h2c.sample.mem.fresh"},
                   Form::kRange};
  NamingField sources{"sourceChallenges", Kind::kChal, {}, Form::kSourceChallenges};
  NamingField realization{"realizationPreds", Kind::kPred, {}, Form::kRealizationPreds};
  NamingSchema out{"GordieHowe.MLDSA44.Emulated.MldsaENames",
          "GordieHowe.MLDSA44.Emulated.MldsaENamesV1",
          "GordieHowe.Applications.MLDSA44.Names.Emulated",
          "The emulated naming schema",
          {one("keyA", Kind::kValue, "key.a"),
           one("keyT1", Kind::kValue, "key.t1"),
           one("z", Kind::kValue, "z"),
           one("h", Kind::kValue, "h"),
           one("challengeC", Kind::kValue, "challenge.c"),
           one("signatureW", Kind::kValue, "signature.w"),
           one("normZOffset", Kind::kValue, "norm.z.offset"),
           one("hintW1", Kind::kValue, "hint.w1"),
           one("hintNonpositive", Kind::kValue, "hint.nonpositive"),
           one("hintOffset", Kind::kValue, "hint.offset"),
           one("hintSlack", Kind::kValue, "hint.slack"),
           one("tr", Kind::kValue, "tr"),
           one("msg", Kind::kValue, "msg"),
           one("msgInMessage", Kind::kValue, "msg.in_message"),
           one("selectJ", Kind::kValue, "h2c.sample.select.j"),
           one("selectThreshold", Kind::kValue, "h2c.sample.select.threshold"),
           one("memReadValue", Kind::kValue, "h2c.sample.mem.read_value"),
           one("memReadOrigin", Kind::kValue, "h2c.sample.mem.read_origin"),
           one("memCEnc", Kind::kValue, "h2c.sample.mem.c_enc"),
           one("memFinalOrigin", Kind::kValue, "h2c.sample.mem.final_origin"),
           one("memUnit", Kind::kValue, "h2c.sample.mem.unit"),
           one("memOrigin", Kind::kValue, "h2c.sample.mem.origin"),
           one("constBits43", Kind::kConst, "hint.w1_bound.shape.left.argument1.first"),
           one("constOnes1024", Kind::kConst, "hint.w1_bound.shape.right"),
           one("constBits0", Kind::kConst,
               "hint.interval.shape.right.first.shared.first.second.shared.argument1.first"),
           one("constOne", Kind::kConst,
               "hint.decompose.shape.left.first.shared.first.second.first.first.second.first"),
           one("constNegQ", Kind::kConst, "hint.decompose.shape.left.second.second.first"),
           one("constZeros1024", Kind::kConst, "hint.decompose.shape.right"),
           one("constGamma2Minus1", Kind::kConst, "hint.interval.shape.right.second.first"),
           list("signatureWDigits", Kind::kValue, {"range.signature.w.d*"}),
           list("zDigits", Kind::kValue, {"range.norm.z.d*"}),
           list("hintOffsetDigits", Kind::kValue, {"range.hint.offset.d*"}),
           list("hintSlackDigits", Kind::kValue, {"range.hint.slack.d*"}),
           list("digitValues", Kind::kValue,
                {"range.signature.w.d*", "range.norm.z.d*", "range.hint.offset.d*",
                 "range.hint.slack.d*"}),
           list("aFixedCells", Kind::kValue, {"h", "challenge.c", "hint.w1", "hint.nonpositive"}),
           list("boundValues", Kind::kValue, {"z", "signature.w", "hint.offset", "hint.slack"}),
           list("nonCommittedSourceValues", Kind::kValue,
                {"key.a", "key.t1", "tr", "z", "signature.w", "hint.offset", "hint.slack"}),
           list("statementRangeValues", Kind::kValue, {"key.a", "key.t1"}),
           one("hintW1Bound", Kind::kPred, "hint.w1_bound"),
           one("hintDecompose", Kind::kPred, "hint.decompose"),
           one("hintInterval", Kind::kPred, "hint.interval"),
           one("macA", Kind::kPred, "mac.A"),
           one("signatureRelationEqual", Kind::kPred, "signature.relation.realized"),
           one("rangeNormZTop", Kind::kPred, "range.norm.z.top"),
           one("hBoolean", Kind::kPred, "h.boolean"),
           one("challengeCBoolean", Kind::kPred, "challenge.c.boolean"),
           one("hintW1Boolean", Kind::kPred, "hint.w1.boolean"),
           one("hintNonpositiveBoolean", Kind::kPred, "hint.nonpositive.boolean"),
           one("signatureWRange", Kind::kPred, "signature.w"),
           one("normZ", Kind::kPred, "norm.z"),
           one("hintOffsetRange", Kind::kPred, "hint.offset"),
           one("hintSlackRange", Kind::kPred, "hint.slack"),
           one("hintWeight", Kind::kPred, "hint_weight.weight"),
           one("signatureRelationQ", Kind::kPred, "signature.relation.q"),
           one("signatureRelationSource", Kind::kPred, "signature.relation.source"),
           one("macEqual", Kind::kPred, "mac.equal"),
           list("algebraPreds", Kind::kPred,
                {"hint.w1_bound", "hint.decompose", "hint.interval", "h.boolean",
                 "challenge.c.boolean", "hint.w1.boolean", "hint.nonpositive.boolean",
                 "signature.w", "norm.z", "hint.offset", "hint.slack", "hint_weight.weight",
                 "signature.relation.source"}),
           realization,
           list("booleanPreds", Kind::kPred,
                {"h.boolean", "challenge.c.boolean", "hint.w1.boolean", "hint.nonpositive.boolean"}),
           held,
           one("useHintHS", Kind::kExpr,
               "hint.interval.shape.right.first.shared.second.shared.first"),
           one("useHintHMinusHS", Kind::kExpr,
               "hint.decompose.shape.left.first.shared.first.first.second.first.first.first.first."
               "second.first"),
           one("useHintIsZero", Kind::kExpr, "hint.interval.shape.right.first.shared.first.second"),
           one("useHintIsTop", Kind::kExpr, "hint.interval.shape.right.first.shared.second"),
           one("useHintEndpoint", Kind::kExpr, "hint.interval.shape.right.first"),
           one("decomposeResidual", Kind::kExpr, "hint.decompose.shape.left.first"),
           one("macEqualRight", Kind::kExpr, "mac.equal.shape.right"),
           one("challengeSupport", Kind::kExpr,
               "signature.relation.shape.left.first.second.first.first"),
           one("challengeSign", Kind::kExpr, "signature.relation.shape.left.second.first.first"),
           one("macEqualLeft", Kind::kExpr, "mac.equal.shape.left"),
           selected("constBitsBroadcastIdx",
                    {Root::kPredicateLeft, "hint.w1_bound", {{Edge::kArgument, 1}}}),
           selected("constBroadcastIdx",
                    {Root::kPredicateLeft, "hint.decompose", {{Edge::kSecond}, {Edge::kSecond}}}),
           one("macEqualRightIdx", Kind::kIndexMap, "mac.equal.shape.right"),
           one("challengeSupportIdx", Kind::kIndexMap,
               "signature.relation.shape.left.first.second.first.first"),
           one("challengeSignIdx", Kind::kIndexMap,
               "signature.relation.shape.left.second.first.first"),
           one("sampleSelectDelta", Kind::kChal, "h2c.sample.select.delta"),
           one("sampleMemDelta", Kind::kChal, "h2c.sample.mem.delta"),
           sources,
           one("challengeCount", Kind::kCount, "challenges"),
           one("predicateCount", Kind::kCount, "predicates"),
           one("exprCount", Kind::kCount, "exprs"),
           one("phaseCount", Kind::kCount, "phases"),
           one("domainA", Kind::kDomain, "A"),
           one("domainH", Kind::kDomain, "H"),
           one("fieldA", Kind::kField, "A"),
           one("fieldH", Kind::kField, "H"),
           one("nativeEmbedding", Kind::kEmbedding, "native.H"),
           {"offsetBound", Kind::kBound, {"hint.offset", "hint.slack"}},
           {"signatureWBase", Kind::kDigitBase, {"signature.w"}},
           {"zBase", Kind::kDigitBase, {"z"}},
           {"hintOffsetBase", Kind::kDigitBase, {"hint.offset"}},
           {"hintSlackBase", Kind::kDigitBase, {"hint.slack"}},
           v1(one("macBlind", Kind::kValue, "mac.blind")),
           v1(one("macBlindBoolean", Kind::kPred, "mac.blind.boolean")),
           v1(one("macLow", Kind::kPred, "mac.low")),
           v1(one("macHigh", Kind::kPred, "mac.high")),
           v1(one("macNowrap", Kind::kPred, "mac.nowrap")),
           v1(one("mac", Kind::kPred, "mac")),
           redraw(one("sampleSelectDeltaCopy", Kind::kChal, "h2c.sample.select#2.delta")),
           redraw(one("sampleMemDeltaCopy", Kind::kChal, "h2c.sample.mem#2.delta"))}};
  // SampleInBall's second draw (Lean `MldsaESecondDrawNames`): each delta
  // drawn again; the frontend reads the copies through the native program.
  out.schema_redraw = "GordieHowe.MLDSA44.Emulated.MldsaESecondDrawNames";
  out.redraws = {{"sampleSelectDelta", "sampleSelectDeltaCopy"},
                 {"sampleMemDelta", "sampleMemDeltaCopy"}};
  // The facts about the names alone the algebra's proofs read
  // (EMITTER-CONTRACT §5), as the class MldsaEAlgebra states them.
  out.name_facts = {
      {"aFixedCells_eq",
       "**Domain `A`'s fixed committed values**: the hint, the challenge, UseHint's output bits "
       "and signs.",
       "names.aFixedCells = [names.h, names.challengeC, names.hintW1, names.hintNonpositive]",
       "by decide"},
      {"algebraPreds_eq",
       "**Domain `A`'s algebra predicates**, by name.",
       "names.algebraPreds = [names.hintW1Bound, names.hintDecompose, names.hintInterval,\n"
       "      names.hBoolean, names.challengeCBoolean, names.hintW1Boolean,\n"
       "      names.hintNonpositiveBoolean, names.signatureWRange, names.normZ, names.hintOffsetRange,\n"
       "      names.hintSlackRange, names.hintWeight, names.signatureRelationSource]",
       "by decide"}};
  // The objects the frontends read through `shape_decide`'s numeral-keyed
  // rewrites (the module Reads): every scalar field's but the MAC's blind.
  out.reads.values = {"keyA", "keyT1", "z", "h", "challengeC", "signatureW", "normZOffset",
                      "hintW1", "hintNonpositive", "hintOffset", "hintSlack", "tr", "msg",
                      "msgInMessage", "selectJ", "selectThreshold", "memReadValue",
                      "memReadOrigin", "memCEnc", "memFinalOrigin", "memUnit", "memOrigin",
                      "constBits43", "constOnes1024", "constBits0", "constOne", "constNegQ",
                      "constZeros1024", "constGamma2Minus1"};
  out.reads.exprs = {"useHintHS", "useHintHMinusHS", "useHintIsZero", "useHintIsTop",
                     "useHintEndpoint", "decomposeResidual", "macEqualRight", "challengeSupport",
                     "challengeSign", "macEqualLeft"};
  out.reads.preds = {"hintW1Bound", "hintDecompose", "hintInterval", "macA",
                     "signatureRelationEqual", "rangeNormZTop", "hBoolean", "challengeCBoolean",
                     "hintW1Boolean", "hintNonpositiveBoolean", "signatureWRange", "normZ",
                     "hintOffsetRange", "hintSlackRange", "hintWeight", "signatureRelationQ",
                     "signatureRelationSource", "macEqual", "macBlindBoolean", "macLow",
                     "macHigh", "macNowrap", "mac"};
  out.reads.bool_preds = {"booleanPreds", "macBlindBoolean"};
  out.reads.chals = {"sampleSelectDelta", "sampleMemDelta", "sampleSelectDeltaCopy",
                     "sampleMemDeltaCopy"};
  out.reads.domains = {"domainA", "domainH"};
  out.reads.len_refs = {"macEqualLeft", "decomposeResidual", "macEqualRight"};
  return out;
}

inline NamedShapeInputs mldsa_emulated_shape_inputs(const Scope &s) {
  using Root = ShapeExprSelector::Root;
  s.shape_predicate("signature.relation.source",
      {"signature.relation", PredicateShapeSelector::Role::kSource,
       PredicateShapeSelector::Body::kMod});
  s.shape_predicate("signature.relation.realized",
      {"signature.relation", PredicateShapeSelector::Role::kRealization,
       PredicateShapeSelector::Body::kEqual});
  using Edge = ShapeExprSelector::Edge;
  // Completion witnesses remain checked value metadata, not source roles.
  s.shape_value("z.digit.low",
      {Root::kValueDefinition, "z",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_value("z.digit.high",
      {Root::kValueDefinition, "z",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("z.completion.low",
      {Root::kPredicateLeft, "range.norm.z.top",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("z.completion.high",
      {Root::kPredicateLeft, "range.norm.z.top",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.offset.digit.low",
      {Root::kValueDefinition, "hint.offset",
       {{Edge::kFirst}}});
  s.shape_value("hint.offset.digit.high",
      {Root::kValueDefinition, "hint.offset",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.slack.digit.low",
      {Root::kValueDefinition, "hint.slack",
       {{Edge::kFirst}}});
  s.shape_value("hint.slack.digit.high",
      {Root::kValueDefinition, "hint.slack",
       {{Edge::kSecond}, {Edge::kFirst}}});

  s.shape_expr("hint.interval.shape.right.first.shared.second.shared.first",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("hint.decompose.shape.left.first.shared.first.first.second.first.first.first.first.second.first",
      {Root::kPredicateLeft, "hint.decompose",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("hint.interval.shape.right.first.shared.first.second",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("hint.interval.shape.right.first.shared.second",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}}});
  s.shape_expr("hint.interval.shape.right.first",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}}});
  s.shape_expr("hint.decompose.shape.left.first",
      {Root::kPredicateLeft, "hint.decompose",
       {{Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.right",
      {Root::kPredicateRight, "mac.equal",
       {}});
  s.shape_expr("signature.relation.shape.left.first.second.first.first",
      {Root::kPredicateLeft, "signature.relation.source",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("signature.relation.shape.left.second.first.first",
      {Root::kPredicateLeft, "signature.relation.source",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_value("hint.w1_bound.shape.left.argument1.first",
      {Root::kPredicateLeft, "hint.w1_bound",
       {{Edge::kArgument, 1}, {Edge::kFirst}}});
  s.shape_value("hint.w1_bound.shape.right",
      {Root::kPredicateRight, "hint.w1_bound",
       {}});
  s.shape_value("hint.interval.shape.right.first.shared.first.second.shared.argument1.first",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kArgument, 1}, {Edge::kFirst}}});
  s.shape_value("hint.decompose.shape.left.first.shared.first.second.first.first.second.first",
      {Root::kPredicateLeft, "hint.decompose",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.decompose.shape.left.second.second.first",
      {Root::kPredicateLeft, "hint.decompose",
       {{Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.decompose.shape.right",
      {Root::kPredicateRight, "hint.decompose",
       {}});
  s.shape_value("hint.interval.shape.right.second.first",
      {Root::kPredicateRight, "hint.interval",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.left",
      {Root::kPredicateLeft, "mac.equal",
       {}});
  return {
      {"z.digit.low",
       "z.digit.high",
       "z.completion.low",
       "z.completion.high",
       "hint.offset.digit.low",
       "hint.offset.digit.high",
       "hint.slack.digit.low",
       "hint.slack.digit.high",
       "z",
       "signature.w",
       "hint.offset",
       "hint.slack",
       "hint.w1_bound.shape.left.argument1.first",
       "hint.w1_bound.shape.right",
       "hint.interval.shape.right.first.shared.first.second.shared.argument1.first",
       "hint.decompose.shape.left.first.shared.first.second.first.first.second.first",
       "hint.decompose.shape.left.second.second.first",
       "hint.decompose.shape.right",
       "hint.interval.shape.right.second.first",
       "norm.z.offset",
       "mac.blind"},
      {"hint.w1_bound",
       "hint.decompose",
       "hint.interval",
       "signature.w",
       "norm.z",
       "hint.offset",
       "hint.slack",
       "hint_weight.weight",
       "signature.relation.source",
       "mac.equal",
       "h.boolean",
       "challenge.c.boolean",
       "hint.w1.boolean",
       "hint.nonpositive.boolean",
       "mac.A",
       "range.norm.z.top",
       "mac.blind.boolean",
       "mac.low",
       "mac.high",
       "mac.nowrap",
       "signature.relation.realized",
       "signature.relation.q",
       "mac"},
      {"hint.interval.shape.right.first.shared.second.shared.first",
       "hint.decompose.shape.left.first.shared.first.first.second.first.first.first.first.second.first",
       "hint.interval.shape.right.first.shared.first.second",
       "hint.interval.shape.right.first.shared.second",
       "hint.interval.shape.right.first",
       "hint.decompose.shape.left.first",
       "mac.equal.shape.right",
       "signature.relation.shape.left.first.second.first.first",
       "signature.relation.shape.left.second.first.first",
       "mac.equal.shape.left"},
      {}};
}

// Domain `A`'s gadgets that the ring programs hold, by their predicates:
// the hint's w1 bound, decomposition and interval, the norm range's top
// row, the Booleanities of h, c and the hint's flags, then MIDDLE, then the
// norm of z, the hint's offset and slack and the hint weight. The relation
// is not held: the ring programs read the public key from the committed
// member.
inline std::vector<std::string> mldsa_held_gadgets(const std::string &middle) {
  return {"hint.w1_bound", "hint.decompose", "hint.interval", "range.norm.z.top",
          "h.boolean", "challenge.c.boolean", "hint.w1.boolean", "hint.nonpositive.boolean",
          middle, "norm.z", "hint.offset", "hint.slack", "hint_weight.weight"};
}

// The native program's domain `H` core (c-tilde's absorbs, SampleInBall and
// its memory check) that a ring program holds, with the support and sign of
// H's decoded challenge in the native crossing's operand (`mac.equal`'s
// left side: w1, then support, then sign), which the ring's crossing reads
// in its own operand.
//
// The ring programs commit mu in domain `H` (`mu.words`, `mu`) in place of
// hashing it from tr and the message, so the core's mu (`h2c.mu.out.words`,
// `h2c.mu.out`, the hash's output) is the ring's committed mu. The alias is
// declared here, not inferred: the two values have different names and
// different definitions in their programs, and nothing but this declaration
// says that the ring's committed mu stands for the native hash's output.
inline ProgramEmbeddingSpec mldsa_native_core_embedding(const std::string &name,
                                                        bool gadgets) {
  using Root = ShapeExprSelector::Root;
  using Edge = ShapeExprSelector::Edge;
  ProgramEmbeddingSpec d{name, "mldsa-native", {{"h2c.c_tilde.r0", "h2c.sample.mem.fresh"}}};
  if (gadgets) d.bodies = mldsa_held_gadgets("mac.blind.boolean");
  for (Edge last : {Edge::kFirst, Edge::kSecond})
    d.exprs.push_back({Root::kPredicateLeft, "mac.equal",
                       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {last}}});
  d.aliases = {{"h2c.mu.out.words", "mu.words"}, {"h2c.mu.out", "mu"}};
  return d;
}

inline ProgramEmbeddingSpec mldsa_ring_native_embedding() {
  return mldsa_native_core_embedding("native.parts", true);
}

inline ProgramEmbeddingSpec mldsa_ring_carrier_native_embedding() {
  return mldsa_native_core_embedding("native.core", false);
}

// The emulated program's domain `A` gadgets that the carrier holds, with
// the range of w'.
inline ProgramEmbeddingSpec mldsa_ring_carrier_emulated_embedding() {
  ProgramEmbeddingSpec d{"emulated.A", "mldsa-emulated", {}};
  d.bodies = mldsa_held_gadgets("signature.w");
  return d;
}

inline NamedShapeInputs mldsa_ring_native_shape_inputs(const Scope &s) {
  using Root = ShapeExprSelector::Root;
  using Edge = ShapeExprSelector::Edge;
  // Completion witnesses remain checked value metadata, not source roles.
  s.shape_value("z.digit.low",
      {Root::kValueDefinition, "z",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_value("z.digit.high",
      {Root::kValueDefinition, "z",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("z.completion.low",
      {Root::kPredicateLeft, "range.norm.z.top",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("z.completion.high",
      {Root::kPredicateLeft, "range.norm.z.top",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.offset.digit.low",
      {Root::kValueDefinition, "hint.offset",
       {{Edge::kFirst}}});
  s.shape_value("hint.offset.digit.high",
      {Root::kValueDefinition, "hint.offset",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.slack.digit.low",
      {Root::kValueDefinition, "hint.slack",
       {{Edge::kFirst}}});
  s.shape_value("hint.slack.digit.high",
      {Root::kValueDefinition, "hint.slack",
       {{Edge::kSecond}, {Edge::kFirst}}});

  s.shape_expr("member.select.shape.left.first.second.second.first.first.first.shared.first.second.first.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.first.second.second.first.first.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.right",
      {Root::kPredicateRight, "mac.equal",
       {}});
  s.shape_expr("mac.equal.shape.left",
      {Root::kPredicateLeft, "mac.equal",
       {}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.second.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.second.first.first.first.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.powers.shape.definition.first.second.shared.first.first.first.first.first.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.powers.shape.definition.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.second.shared.first.second.first.second.first.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.powers.shape.definition.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.digests.shape.definition.first.first.first.shared.first.first.first.first.first.first.first.first.first",
      {Root::kValueDefinition, "member.table.digests",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.digests.shape.definition.first.first.first",
      {Root::kValueDefinition, "member.table.digests",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.left.shared.first.second.second.first",
      {Root::kPredicateLeft, "mac.equal",
       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.left.shared.first.second.second.second",
      {Root::kPredicateLeft, "mac.equal",
       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kSecond}}});
  s.shape_value("member.select.shape.right",
      {Root::kPredicateRight, "member.select",
       {}});
  s.shape_value("hint.decompose.shape.one",
      {Root::kPredicateLeft, "hint.decompose",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("signature.relation.0.shape.right",
      {Root::kPredicateRight, "signature.relation.0",
       {}});
  s.shape_expr("mac.equal.shape.left.shared.first.second.second.second.shared",
      {Root::kPredicateLeft, "mac.equal",
       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}}});
  s.shape_expr("member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first.shared.second.first.shared.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first.shared.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.second.first.second.first.shared.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.second.first.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  return {
      {"z.digit.low",
       "z.digit.high",
       "z.completion.low",
       "z.completion.high",
       "hint.offset.digit.low",
       "hint.offset.digit.high",
       "hint.slack.digit.low",
       "hint.slack.digit.high",
       "range.static:A.512",
       "ring.keys",
       "ring.mu",
       "member.select.index",
       "member.table.gamma",
       "member.table.powers",
       "member.table.digests",
       "member.select.shape.right",
       "hint.decompose.shape.one",
       "signature.relation.0.shape.right",
       "h2c.c_tilde.out",
       "mac.blind",
       "norm.z.offset"},
      {"signature.relation.0",
       "signature.relation.1",
       "signature.relation.2",
       "signature.relation.3",
       "member.select.index.boolean",
       "norm.z",
       "mac.equal",
       "mac.A",
       "range.norm.z.top",
       "mac.blind.boolean",
       "mac.low",
       "mac.high",
       "mac.nowrap",
       "mac",
       "member.select",
       "member.mu.boolean",
       "challenge.c.boolean"},
      {"member.select.shape.left.first.second.second.first.first.first.shared.first.second.first.first",
       "member.select.shape.left.first.second.second.first.first.first",
       "mac.equal.shape.right",
       "mac.equal.shape.left",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.second.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.second.first.first.first.first.second",
       "member.table.powers.shape.definition.first.second.shared.first.first.first.first.first.first.second",
       "member.table.powers.shape.definition.first.first",
       "member.table.powers.shape.definition.first.second.shared.first.second.first.second.first.first.second",
       "member.table.powers.shape.definition.first.second",
       "member.table.digests.shape.definition.first.first.first.shared.first.first.first.first.first.first.first.first.first",
       "member.table.digests.shape.definition.first.first.first",
       "mac.equal.shape.left.shared.first.second.second.first",
       "mac.equal.shape.left.shared.first.second.second.second",
       "mac.equal.shape.left.shared.first.second.second.second.shared",
       "member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first.shared.second.first.shared.second.first",
       "member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first.shared.second.first",
       "member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first",
       "member.select.shape.left.second.first.second.first.shared.second.first",
       "member.select.shape.left.second.first.second.first"},
      {}};
}

inline NamedShapeInputs mldsa_ring_carrier_shape_inputs(const Scope &s) {
  using Root = ShapeExprSelector::Root;
  using Edge = ShapeExprSelector::Edge;
  // Completion witnesses remain checked value metadata, not source roles.
  s.shape_value("z.digit.low",
      {Root::kValueDefinition, "z",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_value("z.digit.high",
      {Root::kValueDefinition, "z",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("z.completion.low",
      {Root::kPredicateLeft, "range.norm.z.top",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("z.completion.high",
      {Root::kPredicateLeft, "range.norm.z.top",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.offset.digit.low",
      {Root::kValueDefinition, "hint.offset",
       {{Edge::kFirst}}});
  s.shape_value("hint.offset.digit.high",
      {Root::kValueDefinition, "hint.offset",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.slack.digit.low",
      {Root::kValueDefinition, "hint.slack",
       {{Edge::kFirst}}});
  s.shape_value("hint.slack.digit.high",
      {Root::kValueDefinition, "hint.slack",
       {{Edge::kSecond}, {Edge::kFirst}}});

  s.shape_expr("member.select.shape.left.first.second.second.first.first.first.shared.first.second.first.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.first.second.second.first.first.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.right",
      {Root::kPredicateRight, "mac.equal",
       {}});
  s.shape_expr("mac.equal.shape.left.shared.first.second.second.second",
      {Root::kPredicateLeft, "mac.equal",
       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kSecond}}});
  s.shape_expr("mac.equal.shape.left",
      {Root::kPredicateLeft, "mac.equal",
       {}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.first.first.second.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.first.shared.first.second.first.first.first.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.powers.shape.definition.first.second.shared.first.first.first.first.first.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.powers.shape.definition.first.first",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.powers.shape.definition.first.second.shared.first.second.first.second.first.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.powers.shape.definition.first.second",
      {Root::kValueDefinition, "member.table.powers",
       {{Edge::kFirst}, {Edge::kSecond}}});
  s.shape_expr("member.table.digests.shape.definition.first.first.first.shared.first.first.first.first.first.first.first.first.first.first",
      {Root::kValueDefinition, "member.table.digests",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("member.table.digests.shape.definition.first.first.first",
      {Root::kValueDefinition, "member.table.digests",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.left.shared.first.second.second.first",
      {Root::kPredicateLeft, "mac.equal",
       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("member.select.shape.right",
      {Root::kPredicateRight, "member.select",
       {}});
  s.shape_value("hint.decompose.shape.one",
      {Root::kPredicateLeft, "hint.decompose",
       {{Edge::kFirst}, {Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("hint.w1_bound.shape.left.argument1.first",
      {Root::kPredicateLeft, "hint.w1_bound",
       {{Edge::kArgument, 1}, {Edge::kFirst}}});
  s.shape_value("signature.relation.q.digit.low",
      {Root::kValueDefinition, "signature.relation.q",
       {{Edge::kFirst}, {Edge::kFirst}}});
  s.shape_value("signature.relation.q.digit.middle",
      {Root::kValueDefinition, "signature.relation.q",
       {{Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_value("signature.relation.q.digit.high",
      {Root::kValueDefinition, "signature.relation.q",
       {{Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("mac.equal.shape.left.shared.first.second.second.second.shared",
      {Root::kPredicateLeft, "mac.equal",
       {{Edge::kShared}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kSecond}, {Edge::kShared}}});
  s.shape_expr("member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first.shared.second.first.shared.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first.shared.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.second.first.second.first.shared.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}, {Edge::kShared}, {Edge::kSecond}, {Edge::kFirst}}});
  s.shape_expr("member.select.shape.left.second.first.second.first",
      {Root::kPredicateLeft, "member.select",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  // The last row's last block of a_hat: the end of the checked expression
  // table, which holds the relation's shared expressions (mldsa_ring_carrier.h).
  s.shape_expr("signature.relation.3.shape.left.second.first.first.first.first",
      {Root::kPredicateLeft, "signature.relation.3",
       {{Edge::kSecond}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}}});
  // The relation's constant -q qlo (the rows' E_i = w' - q q' - q qlo).
  s.shape_value("signature.relation.0.shape.left.first.first.first.first.first.first.first.first.second.first",
      {Root::kPredicateLeft, "signature.relation.0",
       {{Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst}, {Edge::kFirst},
        {Edge::kFirst}, {Edge::kFirst}, {Edge::kSecond}, {Edge::kFirst}}});
  return {
      {"z.digit.low",
       "z.digit.high",
       "z.completion.low",
       "z.completion.high",
       "hint.offset.digit.low",
       "hint.offset.digit.high",
       "hint.slack.digit.low",
       "hint.slack.digit.high",
       "ring.keys",
       "ring.mu",
       "member.select.index",
       "member.table.gamma",
       "challenge.c",
       "signature.relation.q",
       "signature.Q",
       "signature.r",
       "signature.relation.0.public0",
       "signature.relation.0.public1",
       "signature.lambda",
       "member.table.powers",
       "member.table.digests",
       "member.select.shape.right",
       "hint.decompose.shape.one",
       "hint.w1_bound.shape.left.argument1.first",
       "h2c.c_tilde.out",
       "mac.blind",
       "signature.relation.q.digit.low",
       "signature.relation.q.digit.middle",
       "signature.relation.q.digit.high",
       "norm.z.offset",
       "signature.relation.0.shape.left.first.first.first.first.first.first.first.first.second.first"},
      {"signature.relation.0",
       "signature.relation.1",
       "signature.relation.2",
       "signature.relation.3",
       "member.select.index.boolean",
       "signature.w",
       "norm.z",
       "signature.relation.q",
       "mac.equal",
       "mac.A",
       "range.norm.z.top",
       "mac.blind.boolean",
       "mac.low",
       "mac.high",
       "mac.nowrap",
       "mac",
       "member.select",
       "member.mu.boolean",
       "challenge.c.boolean"},
      {"member.select.shape.left.first.second.second.first.first.first.shared.first.second.first.first",
       "member.select.shape.left.first.second.second.first.first.first",
       "mac.equal.shape.right",
       "mac.equal.shape.left.shared.first.second.second.second",
       "mac.equal.shape.left",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first.shared.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.first.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second.shared.first",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.first.first.second",
       "member.table.powers.shape.definition.first.first.shared.first.first.first.second.first.first",
       "member.table.powers.shape.definition.first.first.shared.first.second.first.first.first.first.second",
       "member.table.powers.shape.definition.first.second.shared.first.first.first.first.first.first.second",
       "member.table.powers.shape.definition.first.first",
       "member.table.powers.shape.definition.first.second.shared.first.second.first.second.first.first.second",
       "member.table.powers.shape.definition.first.second",
       "member.table.digests.shape.definition.first.first.first.shared.first.first.first.first.first.first.first.first.first.first",
       "member.table.digests.shape.definition.first.first.first",
       "mac.equal.shape.left.shared.first.second.second.first",
       "mac.equal.shape.left.shared.first.second.second.second.shared",
       "member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first.shared.second.first.shared.second.first",
       "member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first.shared.second.first",
       "member.select.shape.left.second.first.second.first.shared.second.first.shared.second.first",
       "member.select.shape.left.second.first.second.first.shared.second.first",
       "member.select.shape.left.second.first.second.first",
       "signature.relation.3.shape.left.second.first.first.first.first"},
      {}};
}

// The ML-DSA-44 ring naming schemas (Lean `GordieHowe.MLDSA44.Ring.MldsaRingNNames`
// and, CARRIER, `MldsaRingCNames`, in `GordieHowe/Applications/MLDSA44/Names/Ring.lean`),
// one schema at every profile: the member table, the evaluation relation's rows, the
// algebra's and the crossing's objects, then the carrier's own. Positions inside a
// predicate or a value's definition are selected from it: a relation row's left side is
// `A + B + C + D₀ + D₁ + D₂ + D₃` nested to the left (Lean `rowLhs`), so `A` is
// `first⁶`, `B` `first⁵.second`, `C` `first⁴.second` and `D_j` `first^(3-j).second`.
// The row's `E` is `w` (native), `w′ − q q′ + (−q qlo)` (carrier) at `first⁴` of `A`.
inline NamingSchema mldsa_ring_names(bool carrier) {
  using Kind = NamingField::Kind;
  using Form = NamingField::Form;
  using Root = ShapeExprSelector::Root;
  using Edge = ShapeExprSelector::Edge;
  // A selector's path from its dotted edges (`first`, `second`, `shared`).
  auto path = [](const std::string &dotted) {
    std::vector<ShapeExprSelector::Step> out;
    for (size_t at = 0; at < dotted.size();) {
      size_t end = dotted.find('.', at);
      if (end == std::string::npos) end = dotted.size();
      const std::string e = dotted.substr(at, end - at);
      if (e == "first") out.push_back({Edge::kFirst});
      else if (e == "second") out.push_back({Edge::kSecond});
      else if (e == "shared") out.push_back({Edge::kShared});
      else throw std::logic_error("ring names: no edge '" + e + "'");
      at = end + 1;
    }
    return out;
  };
  // K edges `first`, then REST.
  auto firsts = [](size_t k, const std::string &rest) {
    std::string out;
    for (size_t i = 0; i < k; ++i) out += "first.";
    return rest.empty() && !out.empty() ? out.substr(0, out.size() - 1) : out + rest;
  };
  // Term D_j of a row's left side.
  auto term = [&](size_t j, const std::string &rest) {
    return firsts(3 - j, "second" + (rest.empty() ? "" : "." + rest));
  };
  auto one = [](std::string field, Kind kind, std::string name) {
    return NamingField{std::move(field), kind, {std::move(name)}};
  };
  auto selected = [&](std::string field, Kind kind, Root root, std::string name,
                      const std::string &dotted) {
    NamingField f{std::move(field), kind};
    f.selector = {{root, std::move(name), path(dotted)}};
    return f;
  };
  // A vector or matrix of shared expressions: each name a row, each path a
  // column, every entry selected from its row's predicate's left side.
  auto table = [&](std::string field, Form form, std::vector<std::string> names,
                   const std::vector<std::string> &paths) {
    NamingField f{std::move(field), Kind::kExpr, std::move(names), form};
    for (const std::string &x : paths) f.selector.push_back({Root::kPredicateLeft, "", path(x)});
    return f;
  };
  auto chals = [](std::string field, std::string embedding) {
    return NamingField{std::move(field), Kind::kChal, {std::move(embedding)},
                       Form::kEmbeddingChallenges};
  };
  const std::string rel0 = "signature.relation.0";
  const std::vector<std::string> rows = {rel0, "signature.relation.1", "signature.relation.2",
                                         "signature.relation.3"};
  std::vector<std::string> a_cols, z_cols, z_row_cols;
  for (size_t j = 0; j < 4; ++j) {
    a_cols.push_back(term(j, "first.first.first.first"));
    z_cols.push_back(term(j, "first.second"));
    z_row_cols.push_back(term(j, "first.second.shared.first.first"));
  }
  const std::string eval = firsts(4, "second.second");
  NamingSchema out{
      carrier ? "GordieHowe.MLDSA44.Ring.MldsaRingCNames"
              : "GordieHowe.MLDSA44.Ring.MldsaRingNNames",
      "",
      "GordieHowe.Applications.MLDSA44.Names.Ring",
      carrier ? "The carrier ring naming schema" : "The native ring naming schema",
      {
          // The member table (Lean `MldsaRingTableNames`).
          one("ringTr", Kind::kValue, "ring.tr"),
          one("ringKeys", Kind::kValue, "ring.keys"),
          one("ringMu", Kind::kValue, "ring.mu"),
          one("memberAHat", Kind::kValue, "member.a_hat"),
          one("memberT1", Kind::kValue, "member.t1"),
          one("memberMu", Kind::kValue, "member.mu"),
          one("memberSelectIndex", Kind::kValue, "member.select.index"),
          one("memberTablePowers", Kind::kValue, "member.table.powers"),
          one("memberTableDigests", Kind::kValue, "member.table.digests"),
          one("memberSelect", Kind::kPred, "member.select"),
          one("memberSelectIndexBoolean", Kind::kPred, "member.select.index.boolean"),
          one("memberMuBoolean", Kind::kPred, "member.mu.boolean"),
          one("memberTableGamma", Kind::kChal, "member.table.gamma"),
          selected("memberRecord", Kind::kExpr, Root::kPredicateLeft, "member.select",
                   "first.second.second.first.first.first"),
          selected("memberMuPadded", Kind::kExpr, Root::kPredicateLeft, "member.select",
                   "first.second.second.first.first.first.shared.first.second.first.first"),
          selected("constZero", Kind::kConst, Root::kPredicateRight, rel0, ""),
          // The evaluation relation's rows (Lean `MldsaRingRowNames`).
          one("z", Kind::kValue, "z"),
          one("challengeC", Kind::kValue, "challenge.c"),
          one("signatureW", Kind::kValue, "signature.w"),
          one("signatureQ", Kind::kValue, "signature.Q"),
          one("signatureR", Kind::kValue, "signature.r"),
          one("signatureRChal", Kind::kChal, "signature.r"),
          one("signatureRelationPublic0", Kind::kValue, rel0 + ".public0"),
          one("signatureRelationPublic1", Kind::kValue, rel0 + ".public1"),
          one("signatureLambda", Kind::kValue, "signature.lambda"),
          selected("constOne", Kind::kConst, Root::kValueDefinition, rel0 + ".public1", "second"),
          NamingField{"signatureRelation", Kind::kPred, rows, Form::kFamily},
          selected("powersRef", Kind::kExpr, Root::kValueDefinition, rel0 + ".public0", ""),
          selected("power128Ref", Kind::kExpr, Root::kValueDefinition, rel0 + ".public1",
                   "first.first"),
          selected("powersHeadRef", Kind::kExpr, Root::kPredicateLeft, rel0,
                   firsts(5, "second.second.first.second")),
          selected("challengeEvalRef", Kind::kExpr, Root::kPredicateLeft, rel0, eval),
          selected("challengeSupportRef", Kind::kExpr, Root::kPredicateLeft, rel0,
                   eval + ".shared.first.first.first"),
          selected("challengeSignRef", Kind::kExpr, Root::kPredicateLeft, rel0,
                   eval + ".shared.first.first.second.first"),
          table("rowW", Form::kVector, rows, {firsts(carrier ? 10 : 8, "")}),
          table("rowQ", Form::kVector, rows, {firsts(5, "second.second.first.first")}),
          table("rowT", Form::kVector, rows, {firsts(4, "second.first.first.first")}),
          table("rowA", Form::kMatrix, rows, a_cols),
          table("rowZ", Form::kVector, {rel0}, z_cols),
          table("rowZRow", Form::kVector, {rel0}, z_row_cols),
          // The algebra's checks (Lean `MldsaRingAlgebraNames`).
          one("h", Kind::kValue, "h"),
          one("hintW1", Kind::kValue, "hint.w1"),
          one("hintOffset", Kind::kValue, "hint.offset"),
          one("hintSlack", Kind::kValue, "hint.slack"),
          one("normZOffset", Kind::kValue, "norm.z.offset"),
          one("challengeCBoolean", Kind::kPred, "challenge.c.boolean"),
          one("normZ", Kind::kPred, "norm.z"),
          NamingField{"realizationPreds", Kind::kPred, {}, Form::kRealizationPreds},
          // The crossing (Lean `MldsaRingCrossNames`).
          one("mu", Kind::kValue, "mu"),
          one("w1", Kind::kValue, "w1"),
          one("cTildeOut", Kind::kValue, "h2c.c_tilde.out"),
          one("macEqual", Kind::kPred, "mac.equal"),
          selected("macEqualLeft", Kind::kExpr, Root::kPredicateLeft, "mac.equal", ""),
          selected("macEqualRight", Kind::kExpr, Root::kPredicateRight, "mac.equal", ""),
          selected("macEqualSupport", Kind::kExpr, Root::kPredicateLeft, "mac.equal",
                   "shared.first.second.second.first"),
          selected("macEqualSign", Kind::kExpr, Root::kPredicateLeft, "mac.equal",
                   "shared.first.second.second.second"),
          selected("macEqualSignShared", Kind::kExpr, Root::kPredicateLeft, "mac.equal",
                   "shared.first.second.second.second.shared"),
          selected("macEqualLeftIdx", Kind::kIndexMap, Root::kPredicateLeft, "mac.equal",
                   "shared"),
          selected("macEqualRightIdx", Kind::kIndexMap, Root::kPredicateRight, "mac.equal",
                   "shared"),
          chals("nativeChallenges", carrier ? mldsa_ring_carrier_native_embedding().name
                                            : mldsa_ring_native_embedding().name),
          one("domainA", Kind::kDomain, "A"),
          one("domainH", Kind::kDomain, "H"),
      }};
  if (!carrier) {
    // SampleInBall's second draw (Lean `MldsaRingNSecondDrawNames`, extending
    // `MldsaRingNNames`), resolved only at a program that draws both deltas
    // twice: each delta and its copy.
    auto redraw = [&](std::string field, std::string name) {
      NamingField f = one(std::move(field), Kind::kChal, std::move(name));
      f.redraw = true;
      return f;
    };
    for (NamingField f : {redraw("sampleSelectDelta", "h2c.sample.select.delta"),
                          redraw("sampleMemDelta", "h2c.sample.mem.delta"),
                          redraw("sampleSelectDeltaCopy", "h2c.sample.select#2.delta"),
                          redraw("sampleMemDeltaCopy", "h2c.sample.mem#2.delta")})
      out.fields.push_back(std::move(f));
    out.schema_redraw = "GordieHowe.MLDSA44.Ring.MldsaRingNSecondDrawNames";
    out.redraws = {{"sampleSelectDelta", "sampleSelectDeltaCopy"},
                   {"sampleMemDelta", "sampleMemDeltaCopy"}};
    return out;
  }
  // The carrier's own (Lean `MldsaRingCNames`): the quotient q′ of the rows,
  // its range and digits, the constant −q qlo, the emulated gadgets' source
  // challenges and the held hash core.
  for (NamingField f : {
           one("signatureRelationQ", Kind::kValue, "signature.relation.q"),
           table("rowQuot", Form::kVector, rows, {firsts(9, "second.first")}),
           selected("constQQlo", Kind::kConst, Root::kPredicateLeft, rel0,
                    firsts(8, "second.first")),
           one("signatureWRange", Kind::kPred, "signature.w"),
           one("signatureRelationQRange", Kind::kPred, "signature.relation.q"),
           chals("emulatedChallenges", mldsa_ring_carrier_emulated_embedding().name),
           NamingField{"signatureRelationQDigits", Kind::kValue,
                       {"range.signature.relation.q.d*"}, Form::kList},
           NamingField{"signatureRelationQBase", Kind::kDigitBase, {"signature.relation.q"}},
           NamingField{"hashCorePreds", Kind::kPred, {"h2c.c_tilde.r0", "h2c.sample.mem.fresh"},
                       Form::kRange},
       })
    out.fields.push_back(std::move(f));
  return out;
}

}  // namespace proofs::gordiehowe::examples::mldsa

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MLDSA_MLDSA_SHAPE_INPUTS_H_
