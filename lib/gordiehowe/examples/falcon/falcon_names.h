// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The naming schemas of the Falcon-512 proofs of possession (Lean
// `GordieHowe.Falcon512.FalconNNames` and `FalconENames`,
// formal/GordieHowe/Applications/Falcon512/Names/): each schema field, with
// the kind and the source names of the objects it holds, resolved by name
// at every program the export writes. The fields every program has (the
// counts, domains and fields, the hash `h2p.shake` with its Keccak table
// and padding, the selection `h2p.select`, the crossing and the statement:
// Lean `FalconHNames`) are shared by both schemas; each schema adds its
// domain `A`'s objects and the second draw's (a program drawing the
// selection's challenge twice). The constants are value aliases at their
// reading positions (falcon_hash.h, falcon_native.h, falcon_emulated.h); an
// index map is a bit view's (its value named), the `.reindex` heading a
// named shared expression or the `.reindex` a selector reaches; the Keccak
// rounds are a family (the absorb) and a grid of ten rows (the squeezes).
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FALCON_FALCON_NAMES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FALCON_FALCON_NAMES_H_

#include <cstddef>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/source_metadata.h"

namespace proofs::gordiehowe::examples::falcon {

namespace names_internal {

using Kind = NamingField::Kind;
using Form = NamingField::Form;
using Root = ShapeExprSelector::Root;
using Edge = ShapeExprSelector::Edge;
using Path = std::vector<ShapeExprSelector::Step>;

inline NamingField one(std::string field, Kind kind, std::string name) {
  return NamingField{std::move(field), kind, {std::move(name)}};
}
inline NamingField list(std::string field, Kind kind, std::vector<std::string> names) {
  return NamingField{std::move(field), kind, std::move(names), Form::kList};
}
inline NamingField family(std::string field, Kind kind, std::vector<std::string> names) {
  return NamingField{std::move(field), kind, std::move(names), Form::kFamily};
}
inline NamingField grid(std::string field, Kind kind, size_t rows,
                        std::vector<std::string> names) {
  return NamingField{std::move(field), kind, std::move(names), Form::kGrid, rows};
}
inline NamingField redraw(NamingField f) {
  f.redraw = true;
  return f;
}
// The index map of the `.reindex` at PATH below the left side of predicate
// PRED.
inline NamingField selected(std::string field, std::string pred, Path path) {
  NamingField f{std::move(field), Kind::kIndexMap};
  f.selector = {{Root::kPredicateLeft, std::move(pred), std::move(path)}};
  return f;
}
// The select of the bit view VALUE.
inline NamingField bits(std::string field, std::string value) {
  NamingField f{std::move(field), Kind::kIndexMap, {std::move(value)}};
  f.bits = true;
  return f;
}

// The rounds of `h2p.shake`'s eleven Keccak-f permutations: the absorb's 24
// (`h2p.shake.blocks.r{t}`), then the ten squeezes' 240
// (`h2p.shake.squeeze.r{24 p + t}`), each name with SUFFIX.
inline std::vector<std::string> absorb_rounds(const std::string &suffix = "") {
  std::vector<std::string> out;
  for (size_t t = 0; t < 24; ++t) out.push_back("h2p.shake.blocks.r" + std::to_string(t) + suffix);
  return out;
}
inline std::vector<std::string> squeeze_rounds(const std::string &suffix = "") {
  std::vector<std::string> out;
  for (size_t s = 0; s < 240; ++s)
    out.push_back("h2p.shake.squeeze.r" + std::to_string(s) + suffix);
  return out;
}

}  // namespace names_internal

// The fields of `FalconHNames` (Names/Common.lean) and its library parents
// `Keccak.KeccakTableNames` and `Keccak.ShakePaddingNames`
// (Keccak/Names.lean), in declaration order, with domain `A`'s source
// predicates A_SOURCE_PREDS (the program-wide list `aSourcePreds`, whose
// members each schema names).
inline std::vector<NamingField> falcon_common_naming_fields(
    std::vector<std::string> a_source_preds) {
  using namespace names_internal;
  const Edge F = Edge::kFirst, S = Edge::kSecond, Sh = Edge::kShared;
  // The second draw's copy of the selection's route (none at a program
  // drawing the selection's challenge once).
  NamingField second_draws = list("secondDrawPreds", Kind::kPred, {"h2p.select#2.route"});
  second_draws.optional_members = second_draws.names;
  // Each round's constant `ι` reads; rounds 20 and 22 read the constants of
  // rounds 6 and 5 again (deduplicated), each named at its own round.
  std::vector<std::string> round_constants;
  for (size_t t = 0; t < 24; ++t)
    round_constants.push_back("h2p.shake.blocks.r" + std::to_string(t) +
                              ".constant.left.second.second");
  // The stream's views: the squeezed state, then the ten squeezes' outputs.
  std::vector<std::string> views = {"h2p.shake.state"};
  for (size_t p = 1; p <= 10; ++p) views.push_back("h2p.shake.out.p" + std::to_string(p));
  const std::string r0 = "h2p.shake.blocks.r0";
  return {
      // FalconProgramNames: the counts, the domains, the hash's run, the
      // challenges and the predicates by role.
      one("domainH", Kind::kDomain, "H"),
      one("domainA", Kind::kDomain, "A"),
      one("fieldH", Kind::kField, "H"),
      one("fieldA", Kind::kField, "A"),
      one("predicateCount", Kind::kCount, "predicates"),
      one("exprCount", Kind::kCount, "exprs"),
      one("challengeCount", Kind::kCount, "challenges"),
      one("phaseCount", Kind::kCount, "phases"),
      NamingField{"hashPreds", Kind::kPred, {"h2p.shake.blocks.r0", "h2p.shake.squeeze.r239"},
                  Form::kRange},
      NamingField{"sourceChallenges", Kind::kChal, {}, Form::kSourceChallenges},
      NamingField{"realizationPreds", Kind::kPred, {}, Form::kRealizationPreds},
      list("aSourcePreds", Kind::kPred, std::move(a_source_preds)),
      second_draws,
      // Keccak.KeccakTableNames: the round table.
      one("keccakOnesState", Kind::kConst, "h2p.shake.blocks.r0.constant.left.second.first.second.first.first"),
      one("keccakZerosState", Kind::kConst, "h2p.shake.blocks.r0.constant.right"),
      list("keccakRoundConstants", Kind::kValue, round_constants),
      bits("roundWordsViewIdx", "h2p.shake.blocks.r0.value"),
      one("keccakRateIdx", Kind::kIndexMap,
          "h2p.shake.padding.suffix.shape.left.second.first.shared.first.first.first.first.shared.first"),
      one("keccakStateIdx", Kind::kIndexMap,
          "h2p.shake.blocks.r0.shape.left.second.first.first.shared.first.first.first"),
      selected("keccakThetaColSumIdx", r0, {{S}, {F}, {F}, {Sh}, {F}, {F}, {S}, {F}, {F}, {Sh}, {F}}),
      selected("keccakLin1Idx", r0, {{S}, {F}, {F}, {Sh}, {F}, {F}, {S}, {F}}),
      selected("keccakLin2Idx", r0, {{S}, {F}, {F}, {Sh}, {F}, {S}}),
      selected("keccakLin3Idx", r0, {{S}, {F}, {F}, {Sh}, {F}, {S}, {F}, {F}}),
      selected("keccakLin4Idx", r0, {{S}, {F}, {F}, {Sh}, {F}, {S}, {F}}),
      selected("keccakLin5Idx", r0, {{S}, {F}, {F}, {Sh}}),
      selected("keccakChi1Idx", r0, {{S}, {F}, {S}, {F}, {S}}),
      selected("keccakChi2Idx", r0, {{S}, {F}, {S}, {S}}),
      // Keccak.ShakePaddingNames: the padding of the message's buffer.
      one("padMonotone", Kind::kPred, "h2p.shake.padding.monotone"),
      one("padMax", Kind::kPred, "h2p.shake.padding.max"),
      one("padMin", Kind::kPred, "h2p.shake.padding.min"),
      one("padSuffix", Kind::kPred, "h2p.shake.padding.suffix"),
      one("padZeros", Kind::kPred, "h2p.shake.padding.zeros"),
      one("padOutput", Kind::kPred, "h2p.shake.padding.output"),
      one("padShiftedFlags", Kind::kExpr, "h2p.shake.padding.suffix.shape.left.first.first"),
      one("padPackedBytes", Kind::kExpr, "h2p.shake.padding.suffix.shape.left.second.first"),
      one("padSelectorPair", Kind::kExpr, "h2p.shake.padding.output.shape.left.first.first.shared.first.first"),
      one("padSelector", Kind::kExpr, "h2p.shake.padding.output.shape.left.first.first"),
      one("padOne", Kind::kConst, "h2p.shake.padding.min.constant.left.second"),
      one("padZero", Kind::kConst, "h2p.shake.padding.max.constant.right"),
      one("padMonotoneZeros", Kind::kConst, "h2p.shake.padding.monotone.constant.right"),
      one("padByteBasis", Kind::kConst, "h2p.shake.padding.suffix.constant.left.second.first.shared.first.second.first"),
      one("padSuffixBits", Kind::kConst, "h2p.shake.padding.suffix.constant.left.second.second"),
      one("padZeros136", Kind::kConst, "h2p.shake.padding.suffix.constant.right"),
      one("padFinalBit", Kind::kConst, "h2p.shake.padding.zeros.constant.left.second.second.second"),
      selected("flagsShiftIdx", "h2p.shake.padding.monotone", {{F}}),
      selected("flagsIdx", "h2p.shake.padding.monotone", {{S}, {F}}),
      selected("zeros135Idx", "h2p.shake.padding.monotone", {{S}, {S}}),
      selected("maxFlagIdx", "h2p.shake.padding.max", {}),
      selected("minFlagIdx", "h2p.shake.padding.min", {{F}}),
      one("run136Idx", Kind::kIndexMap, "h2p.shake.padding.suffix.shape.left.first.first"),
      selected("byteBitRepIdx", "h2p.shake.padding.suffix", {{S}, {F}, {Sh}, {F}, {S}}),
      selected("byteConstZeroIdx", "h2p.shake.padding.zeros", {{F}, {S}}),
      one("run2Idx", Kind::kIndexMap, "h2p.shake.padding.output.shape.left.first.first.shared.first.first"),
      selected("entry0Idx", "h2p.shake.padding.output", {{F}, {F}, {Sh}, {F}}),
      selected("entry1Idx", "h2p.shake.padding.output", {{F}, {F}, {Sh}, {S}}),
      selected("outputBroadcastIdx", "h2p.shake.padding.output", {{F}}),
      // FalconHashNames: the buffer, the views and the rounds.
      one("nonce", Kind::kValue, "nonce"),
      one("message", Kind::kValue, "message"),
      one("messageInMessage", Kind::kValue, "message.in_message"),
      one("shakeStateWords", Kind::kValue, "h2p.shake.state.words"),
      one("shakeState", Kind::kValue, "h2p.shake.state"),
      one("absorbLastOutput", Kind::kValue, "h2p.shake.blocks.r23.value"),
      list("streamViews", Kind::kValue, views),
      one("bufferInput", Kind::kExpr, "h2p.shake.padding.suffix.shape.left.second.first.shared.first.first.first.first.shared.first"),
      one("buffer", Kind::kExpr, "h2p.shake.padding.suffix.shape.left.second.first.shared.first.first.first.first"),
      one("absorbed", Kind::kExpr, "h2p.shake.blocks.r0.shape.left.second.first.first.shared.first.first.first"),
      one("absorbOutView", Kind::kExpr, "h2p.shake.padding.output.shape.left.second.second.first"),
      one("squeezeInput", Kind::kExpr, "h2p.shake.squeeze.r0.shape.left.second.first.first.shared.first.first.first"),
      one("zeros512", Kind::kConst, "h2p.shake.blocks.r0.constant.left.second.first.first.shared.first.first.first.shared.first.first.second"),
      family("absorbRoundPreds", Kind::kPred, absorb_rounds()),
      grid("squeezeRoundPreds", Kind::kPred, 10, squeeze_rounds()),
      family("absorbRoundOutputs", Kind::kValue, absorb_rounds(".value")),
      grid("squeezeRoundOutputs", Kind::kValue, 10, squeeze_rounds(".value")),
      family("absorbRoundWords", Kind::kValue, absorb_rounds(".value.words")),
      grid("squeezeRoundWords", Kind::kValue, 10, squeeze_rounds(".value.words")),
      family("absorbRoundLinear", Kind::kExpr, absorb_rounds(".linear")),
      grid("squeezeRoundLinear", Kind::kExpr, 10, squeeze_rounds(".linear")),
      family("absorbRoundColSums", Kind::kExpr, absorb_rounds(".columns")),
      grid("squeezeRoundColSums", Kind::kExpr, 10, squeeze_rounds(".columns")),
      bits("outViewIdx", "h2p.shake.out.p1"),
      bits("lastOutViewIdx", "h2p.shake.out.p10"),
      // FalconSelectNames: the selection of the first n samples below 5q.
      one("selectRawWords", Kind::kValue, "h2p.select.raw.words"),
      one("selectRaw", Kind::kValue, "h2p.select.raw"),
      one("selectCount", Kind::kValue, "h2p.select.count"),
      one("selectFull", Kind::kValue, "h2p.select.full"),
      one("selectDeltaValue", Kind::kValue, "h2p.select.delta"),
      one("selectStart", Kind::kPred, "h2p.select.start"),
      one("selectStep", Kind::kPred, "h2p.select.step"),
      one("selectDone", Kind::kPred, "h2p.select.done"),
      one("selectRoute", Kind::kPred, "h2p.select.route"),
      list("selectPreds", Kind::kPred,
           {"h2p.select.start", "h2p.select.step", "h2p.select.done", "h2p.select.route"}),
      one("selectStream", Kind::kExpr, "h2p.select.route.shape.left.first.first.first.shared.first.first.first.shared.argument.0"),
      one("selectLt", Kind::kExpr, "h2p.select.route.shape.left.first.first.first.shared.first.first.first"),
      one("selectAcc", Kind::kExpr, "h2p.select.route.shape.left.first.first.first"),
      one("selectCutoffBits", Kind::kConst, "h2p.select.route.constant.left.first.first.first.shared.first.first.first.shared.argument.1.first"),
      one("selectOnes", Kind::kConst, "h2p.select.route.constant.left.first.first.first.shared.first.second.second.first"),
      one("selectG", Kind::kConst, "h2p.select.step.constant.left.second.second.second.first"),
      one("selectZerosStep", Kind::kConst, "h2p.select.step.constant.right"),
      one("selectGN", Kind::kConst, "h2p.select.done.constant.left.second.second.first"),
      one("selectZerosDone", Kind::kConst, "h2p.select.done.constant.right"),
      one("selectBasis", Kind::kConst, "h2p.select.route.constant.left.second.first.second.second.first.first.second.first"),
      one("selectLabels", Kind::kConst, "h2p.select.route.constant.left.second.first.second.first"),
      one("selectOne", Kind::kConst, "h2p.select.route.constant.left.first.first.third.first"),
      one("selectZero", Kind::kConst, "h2p.select.route.constant.right"),
      one("selectDelta", Kind::kChal, "h2p.select.delta"),
      bits("selectRawViewIdx", "h2p.select.raw"),
      one("selectStreamIdx", Kind::kIndexMap, "h2p.select.route.shape.left.first.first.first.shared.first.first.first.shared.argument.0"),
      selected("selectCutoffIdx", "h2p.select.route",
               {{F}, {F}, {F}, {Sh}, {F}, {F}, {F}, {Sh}, {Edge::kArgument, 1}}),
      selected("selectBasisIdx", "h2p.select.route", {{S}, {F}, {S}, {S}, {F}, {F}, {S}}),
      // FalconCrossNames: the crossing, the signature's values and the statement.
      one("crossingCA", Kind::kValue, "crossing.c_A"),
      one("s2", Kind::kValue, "s2"),
      one("signatureS1", Kind::kValue, "signature.s1"),
      one("statementHhat", Kind::kValue, "statement.hhat"),
      one("macEqual", Kind::kPred, "mac.equal"),
      one("crossingCABoolean", Kind::kPred, "crossing.c_A.boolean"),
      one("signatureEquationSource", Kind::kPred, "signature.equation.source"),
      one("signatureEquationRealized", Kind::kPred, "signature.equation.realized"),
  };
}

// The source-role table's fixed slots both programs share (Lean
// Honest/SourceSlots.lean): the hash's bit inputs and its squeezed state's
// words, the selection's cells and the statement's key.
inline std::vector<FixedSourceSlot> falcon_common_fixed_slots() {
  return {{"nonce", SourceRole::kHashBit, 0, "HashSlot.nonce"},
          {"message", SourceRole::kHashBit, 1, "HashSlot.message"},
          {"message.in_message", SourceRole::kHashBit, 2, "HashSlot.flags"},
          {"h2p.shake.state.words", SourceRole::kHashWord, 0, "HashSlot.state"},
          {"h2p.select.raw.words", SourceRole::kSelection, 0, "SelectionSlot.raw"},
          {"h2p.select.count", SourceRole::kSelection, 1, "SelectionSlot.count"},
          {"h2p.select.full", SourceRole::kSelection, 2, "SelectionSlot.full"},
          {"statement.hhat", SourceRole::kStmtMember, 0, "StmtSlot.hhat"}};
}

// What both schemas share besides the fields: the second draw of the
// selection's challenge (Lean `FalconNSecondDrawNames`,
// `FalconESecondDrawNames`), the facts class's proofs (Lean
// `FalconHNamesFacts`, Names/CommonFacts.lean, extended by each schema's
// facts class), the covering fact's fields and the grid of the rounds'
// source-role slots (Lean `FalconRoleSlots`, Names/Roles.lean). SCHEMA,
// SCHEMA_REDRAW, MODULE and FACTS_CLASS name the schema's Lean class, its
// redraw extension, the module declaring its facts class and that class.
inline NamingSchema falcon_schema(std::string schema, std::string schema_redraw,
                                  std::string module, std::string description,
                                  std::string facts_class,
                                  std::vector<NamingField> fields) {
  using namespace names_internal;
  // The second draw's predicate, challenge and the value holding it.
  fields.push_back(redraw(one("selectRouteCopy", Kind::kPred, "h2p.select#2.route")));
  fields.push_back(redraw(one("selectDeltaCopy", Kind::kChal, "h2p.select#2.delta")));
  fields.push_back(redraw(one("selectDeltaCopyValue", Kind::kValue, "h2p.select#2.delta")));
  NamingSchema out{std::move(schema), "", std::move(module), std::move(description),
                   std::move(fields)};
  out.schema_redraw = std::move(schema_redraw);
  out.redraws = {{"selectDelta", "selectDeltaCopy", "selectDeltaValue", "selectDeltaCopyValue",
                  {{"selectRoute", "selectRouteCopy"}}}};
  out.facts_class = std::move(facts_class);
  out.facts = {{"selectPreds_eq", "rfl"},
               {"hashPreds_toList", "by decide +kernel"},
               {"hashInputs_ne", "by decide"},
               {"wordsOwner_checks", "by decide +kernel"},
               {"selCells_ne", "by decide"},
               {"selCells_notHash", "by decide +kernel"},
               {"preds_cover", "by decide +kernel"}};
  out.facts_cover = {"hashPreds", "selectPreds", "macEqual", "realizationPreds", "aSourcePreds",
                     "secondDrawPreds"};
  out.name_facts = {
      {"secondDrawPreds_eq",
       "**The second draw's predicates** are the copy of the selection's route, by name.",
       "names.secondDrawPreds = [names.selectRouteCopy]", "by decide", {}, false, true}};
  // The rounds' word slots, row = permutation (the absorb, then the ten
  // squeezes), above the squeezed state's words.
  RoleSlotGrid &g = out.role_slots;
  g.cls = "GordieHowe.Falcon512.FalconRoleSlots";
  g.module = "GordieHowe.Applications.Falcon512.Names.Roles";
  g.field = "hashRoundSlots";
  g.rows = 11;
  g.role = SourceRole::kHashWord;
  g.names = absorb_rounds(".value.words");
  for (const std::string &n : squeeze_rounds(".value.words")) g.names.push_back(n);
  g.facts_class = "GordieHowe.Falcon512.FalconRoleSlotsFacts";
  g.facts = {{"rows", "rfl"},
             {"count", "rfl"},
             {"stride_pos", "by decide"},
             {"row_le", "by decide"},
             {"state_lt_base", "by decide"}};
  g.fixed = falcon_common_fixed_slots();
  g.above = 3;
  return out;
}

// The native naming schema (Lean `GordieHowe.Falcon512.FalconNNames`,
// Names/Native.lean, and its facts class `FalconNNamesFacts`,
// Names/NativeFacts.lean): the common fields, then domain `A`'s norm and
// encoding (`FalconNormNames`).
inline NamingSchema falcon_native_names() {
  using namespace names_internal;
  std::vector<NamingField> fields = falcon_common_naming_fields(
      {"norm.center", "norm.top", "norm.column0", "norm.column1", "norm.column2",
       "norm.column3", "norm.column4", "norm.column5", "norm.normalize", "norm.complement",
       "crossing.c_A.boolean", "norm.Dc.boolean", "encoding.b.boolean", "norm.a", "norm.sq",
       "norm.cc", "norm.nd", "norm.nc", "norm.D", "encoding.high", "encoding.slack",
       "signature.equation.source"});
  const std::vector<NamingField> norm = {
      one("normA", Kind::kValue, "norm.a"),
      one("normSq", Kind::kValue, "norm.sq"),
      one("normCc", Kind::kValue, "norm.cc"),
      one("normNd", Kind::kValue, "norm.nd"),
      one("normNc", Kind::kValue, "norm.nc"),
      one("normD", Kind::kValue, "norm.D"),
      one("normDc", Kind::kValue, "norm.Dc"),
      one("normTarget", Kind::kValue, "norm.target"),
      one("encodingSlackOffset", Kind::kValue, "encoding.slack.offset"),
      one("normZero", Kind::kConst, "norm.zero"),
      one("normCenterZeros", Kind::kConst, "norm.center.constant.right"),
      one("signatureZeros", Kind::kConst, "signature.equation.realized.constant.right"),
      list("normValues", Kind::kValue,
           {"crossing.c_A", "s2", "signature.s1", "norm.a", "norm.sq", "norm.cc", "norm.nd",
            "norm.nc", "norm.D", "norm.Dc"}),
      one("normCenter", Kind::kPred, "norm.center"),
      one("normTop", Kind::kPred, "norm.top"),
      one("normColumn0", Kind::kPred, "norm.column0"),
      one("normColumn1", Kind::kPred, "norm.column1"),
      one("normColumn2", Kind::kPred, "norm.column2"),
      one("normColumn3", Kind::kPred, "norm.column3"),
      one("normColumn4", Kind::kPred, "norm.column4"),
      one("normColumn5", Kind::kPred, "norm.column5"),
      one("normNormalize", Kind::kPred, "norm.normalize"),
      one("normComplement", Kind::kPred, "norm.complement"),
      one("normDcBoolean", Kind::kPred, "norm.Dc.boolean"),
      one("encodingBBoolean", Kind::kPred, "encoding.b.boolean"),
      one("normARange", Kind::kPred, "norm.a"),
      one("normSqRange", Kind::kPred, "norm.sq"),
      one("normCcRange", Kind::kPred, "norm.cc"),
      one("normNdRange", Kind::kPred, "norm.nd"),
      one("normNcRange", Kind::kPred, "norm.nc"),
      one("normDRange", Kind::kPred, "norm.D"),
      one("encodingHigh", Kind::kPred, "encoding.high"),
      one("encodingSlack", Kind::kPred, "encoding.slack"),
      one("normCenterInput", Kind::kExpr, "norm.center.shape.left.first.first"),
      one("normCenterDigit0", Kind::kExpr, "norm.center.shape.left.second.first.first.first.first"),
      one("normCenterDigit1", Kind::kExpr, "norm.center.shape.left.second.first.first.first.second.first"),
      one("normCenterDigit2", Kind::kExpr, "norm.center.shape.left.second.first.first.second.first"),
      one("normTopCarry", Kind::kExpr, "norm.top.shape.left"),
      one("normColumn0Left", Kind::kExpr, "norm.column0.shape.left.first"),
      one("normColumn0Sq", Kind::kExpr, "norm.column0.shape.right.first"),
      one("normColumn0Cc", Kind::kExpr, "norm.column0.shape.right.second.first"),
      one("normColumn1Digit", Kind::kExpr, "norm.column1.shape.left.first.first.second"),
      one("normColumn1Carry", Kind::kExpr, "norm.column1.shape.left.second"),
      one("normColumn1Sq", Kind::kExpr, "norm.column1.shape.right.first"),
      one("normColumn1Cc", Kind::kExpr, "norm.column1.shape.right.second.first"),
      one("normColumn4Digit", Kind::kExpr, "norm.column4.shape.left.first.first"),
      one("normColumn2Carry", Kind::kExpr, "norm.column2.shape.left.second"),
      one("normColumn2Sq", Kind::kExpr, "norm.column2.shape.right.first"),
      one("normColumn2Cc", Kind::kExpr, "norm.column2.shape.right.second.first"),
      one("normColumn3Carry", Kind::kExpr, "norm.column3.shape.left.second"),
      one("normColumn3Sq", Kind::kExpr, "norm.column3.shape.right.first"),
      one("normColumn3Cc", Kind::kExpr, "norm.column3.shape.right.second.first"),
      one("normColumn4Carry", Kind::kExpr, "norm.column4.shape.left.second"),
      one("normColumn4Sq", Kind::kExpr, "norm.column4.shape.right.first"),
      one("normColumn4Cc", Kind::kExpr, "norm.column4.shape.right.second.first"),
      one("normColumn5Left", Kind::kExpr, "norm.column5.shape.left"),
      one("normColumn5Right", Kind::kExpr, "norm.column5.shape.right"),
      one("normNormalizeNd", Kind::kExpr, "norm.normalize.shape.left.first.first"),
      one("normNormalizeSq", Kind::kExpr, "norm.normalize.shape.left.first.second.first"),
      one("normNormalizeNc", Kind::kExpr, "norm.normalize.shape.left.second"),
      one("normNormalizeRight", Kind::kExpr, "norm.normalize.shape.right.second.first"),
      one("normComplementNd", Kind::kExpr, "norm.complement.shape.left.first.first"),
      one("normComplementDc", Kind::kExpr, "norm.complement.shape.left.second"),
      one("encodingHighExpr", Kind::kExpr, "encoding.b.boolean.shape.right.shared.second.first"),
      one("encodingMidExpr", Kind::kExpr, "encoding.b.boolean.shape.right.shared.first"),
      one("encodingB", Kind::kExpr, "encoding.b.boolean.shape.right"),
      // The norm's index maps, each the head of the named expression it is
      // read through.
      one("normCenterInputIdx", Kind::kIndexMap, "norm.center.shape.left.first.first"),
      one("normDigit0Idx", Kind::kIndexMap, "norm.center.shape.left.second.first.first.first.first"),
      one("normDigit1Idx", Kind::kIndexMap, "norm.center.shape.left.second.first.first.first.second.first"),
      one("normDigit2Idx", Kind::kIndexMap, "norm.center.shape.left.second.first.first.second.first"),
      one("normTopIdx", Kind::kIndexMap, "norm.top.shape.left"),
      one("normSq0Idx", Kind::kIndexMap, "norm.column0.shape.right.first"),
      one("normSq1Idx", Kind::kIndexMap, "norm.column1.shape.right.first"),
      one("normSq2Idx", Kind::kIndexMap, "norm.column2.shape.right.first"),
      one("normSq3Idx", Kind::kIndexMap, "norm.column3.shape.right.first"),
      one("normSq4Idx", Kind::kIndexMap, "norm.column4.shape.right.first"),
      one("normSq5Idx", Kind::kIndexMap, "norm.column5.shape.right"),
      one("normCc0Idx", Kind::kIndexMap, "norm.column0.shape.right.second.first"),
      one("normCc1Idx", Kind::kIndexMap, "norm.column1.shape.right.second.first"),
      one("normCc2Idx", Kind::kIndexMap, "norm.column2.shape.right.second.first"),
      one("normCc3Idx", Kind::kIndexMap, "norm.column3.shape.right.second.first"),
      one("normCc4Idx", Kind::kIndexMap, "norm.column4.shape.right.second.first"),
      one("normNdIdx", Kind::kIndexMap, "norm.normalize.shape.left.first.first"),
      one("normSqBatchIdx", Kind::kIndexMap, "norm.normalize.shape.left.first.second.first"),
      one("normNcIdx", Kind::kIndexMap, "norm.normalize.shape.left.second"),
      one("normNcOutIdx", Kind::kIndexMap, "norm.normalize.shape.right.second.first"),
      one("normComplementNdIdx", Kind::kIndexMap, "norm.complement.shape.left.first.first"),
      one("normDcIdx", Kind::kIndexMap, "norm.complement.shape.left.second"),
      one("encodingHighIdx", Kind::kIndexMap, "encoding.b.boolean.shape.right.shared.second.first"),
      one("encodingMidIdx", Kind::kIndexMap, "encoding.b.boolean.shape.right.shared.first"),
  };
  fields.insert(fields.end(), norm.begin(), norm.end());
  NamingSchema out = falcon_schema(
      "GordieHowe.Falcon512.FalconNNames", "GordieHowe.Falcon512.FalconNSecondDrawNames",
      "GordieHowe.Applications.Falcon512.Names.NativeFacts", "The native naming schema",
      "GordieHowe.Falcon512.FalconNNamesFacts", std::move(fields));
  out.facts.push_back({"normValues_eq", "rfl"});
  out.facts.push_back({"aSourcePreds_eq", "rfl"});
  out.role_slots.fixed.insert(
      out.role_slots.fixed.end(),
      {{"crossing.c_A", SourceRole::kAWitness, 0, "Native.AlgebraSlot.cA"},
       {"s2", SourceRole::kAWitness, 1, "Native.AlgebraSlot.s2"},
       {"signature.s1", SourceRole::kAWitness, 2, "Native.AlgebraSlot.s1"},
       {"norm.a", SourceRole::kAWitness, 3, "Native.AlgebraSlot.a"},
       {"norm.sq", SourceRole::kAWitness, 4, "Native.AlgebraSlot.sq"},
       {"norm.cc", SourceRole::kAWitness, 5, "Native.AlgebraSlot.cc"},
       {"norm.nd", SourceRole::kAWitness, 6, "Native.AlgebraSlot.nd"},
       {"norm.nc", SourceRole::kAWitness, 7, "Native.AlgebraSlot.nc"},
       {"norm.D", SourceRole::kAWitness, 8, "Native.AlgebraSlot.D"},
       {"norm.Dc", SourceRole::kAWitness, 9, "Native.AlgebraSlot.Dc"}});
  return out;
}

// The emulated naming schema (Lean `GordieHowe.Falcon512.FalconENames`,
// Names/Emulated.lean, and its facts class `FalconENamesFacts`,
// Names/EmulatedFacts.lean): the common fields, then domain `A`'s algebra
// (`FalconEAlgebraNames`), with the bases of the magnitudes' and the
// squares' digit sums.
inline NamingSchema falcon_emulated_names() {
  using namespace names_internal;
  std::vector<NamingField> fields = falcon_common_naming_fields(
      {"magnitudes.s1", "magnitudes.s2", "norm.sum", "crossing.c_A.boolean", "magnitudes.mag1",
       "magnitudes.mag2", "encoding.low2", "encoding.budget", "norm.bound",
       "signature.equation.source", "encoding.high2"});
  const std::vector<NamingField> algebra = {
      one("keyCoefficients", Kind::kValue, "key.coefficients"),
      one("magnitudesMag1", Kind::kValue, "magnitudes.mag1"),
      one("magnitudesMag2", Kind::kValue, "magnitudes.mag2"),
      one("encodingLow2", Kind::kValue, "encoding.low2"),
      one("encodingBudgetOffset", Kind::kValue, "encoding.budget.offset"),
      one("normSquares", Kind::kValue, "norm.squares"),
      list("mag1Digits", Kind::kValue, {"range.magnitudes.mag1.d*"}),
      list("normBoundDigits", Kind::kValue, {"range.norm.bound.d*"}),
      one("magnitudesShift", Kind::kConst, "magnitudes.shift"),
      one("magnitudesZero", Kind::kConst, "magnitudes.zero"),
      one("normSumZero", Kind::kConst, "norm.sum.zero"),
      one("magnitudesS1", Kind::kPred, "magnitudes.s1"),
      one("magnitudesS2", Kind::kPred, "magnitudes.s2"),
      one("normSum", Kind::kPred, "norm.sum"),
      one("magnitudesMag1Range", Kind::kPred, "magnitudes.mag1"),
      one("magnitudesMag2Range", Kind::kPred, "magnitudes.mag2"),
      one("encodingLow2Range", Kind::kPred, "encoding.low2"),
      one("encodingBudget", Kind::kPred, "encoding.budget"),
      one("normBound", Kind::kPred, "norm.bound"),
      one("encodingHigh2", Kind::kPred, "encoding.high2"),
      list("aValues", Kind::kValue,
           {"crossing.c_A", "s2", "signature.s1", "magnitudes.mag2", "encoding.low2",
            "range.magnitudes.mag1.d*", "range.norm.bound.d*"}),
      one("mag1Base", Kind::kDigitBase, "magnitudes.mag1"),
      one("normSquaresBase", Kind::kDigitBase, "norm.squares"),
  };
  fields.insert(fields.end(), algebra.begin(), algebra.end());
  NamingSchema out = falcon_schema(
      "GordieHowe.Falcon512.FalconENames", "GordieHowe.Falcon512.FalconESecondDrawNames",
      "GordieHowe.Applications.Falcon512.Names.EmulatedFacts", "The emulated naming schema",
      "GordieHowe.Falcon512.FalconENamesFacts", std::move(fields));
  out.facts.push_back({"aValues_eq", "rfl"});
  out.facts.push_back({"aSourcePreds_eq", "rfl"});
  out.role_slots.fixed.insert(
      out.role_slots.fixed.end(),
      {{"key.coefficients", SourceRole::kStmtMember, 1, "StmtSlot.keyCoefficients"},
       {"crossing.c_A", SourceRole::kAWitness, 0, "Emulated.AlgebraSlot.cA"},
       {"s2", SourceRole::kAWitness, 1, "Emulated.AlgebraSlot.s2"},
       {"signature.s1", SourceRole::kAWitness, 2, "Emulated.AlgebraSlot.s1"},
       {"magnitudes.mag1", SourceRole::kAWitness, 3, "Emulated.AlgebraSlot.mag1"},
       {"magnitudes.mag2", SourceRole::kAWitness, 4, "Emulated.AlgebraSlot.mag2"},
       {"encoding.low2", SourceRole::kAWitness, 5, "Emulated.AlgebraSlot.low2"},
       {"norm.squares", SourceRole::kAWitness, 6, "Emulated.AlgebraSlot.squares"}});
  return out;
}

// The Falcon-512 ring naming schemas (Lean `GordieHowe.Falcon512.Ring.FalconRingNNames`
// and, CARRIER, `FalconRingCNames`, in `GordieHowe/Applications/Falcon512/Names/Ring.lean`),
// one schema at every profile of the 64-member rings: the program's domain, field and
// realization (`FalconRingProgramNames`), the member table (`FalconRingTableNames`), the
// signature equation at the random point (`FalconRingPointNames`), then the native
// ring's norm and encoding (`FalconNormNames`, the single-signature schema's fields at the
// ring's names: its encoding under `enc`, its zero constants by selector or alias) or the
// carrier's algebra (`FalconRingCAlgebraNames`). The ring holds no other program and
// draws no challenge twice.
inline NamingSchema falcon_ring_names(bool carrier) {
  using namespace names_internal;
  const Edge F = Edge::kFirst;
  // A shared expression or a constant by one named selector.
  auto at = [](std::string field, Kind kind, Root root, std::string name, Path path) {
    NamingField f{std::move(field), kind};
    f.selector = {{root, std::move(name), std::move(path)}};
    return f;
  };
  std::vector<NamingField> fields = {
      // FalconRingProgramNames.
      one("domainA", Kind::kDomain, "A"),
      one("fieldA", Kind::kField, "A"),
      NamingField{"realizationPreds", Kind::kPred, {}, Form::kRealizationPreds},
      // FalconRingTableNames.
      one("statementRing", Kind::kValue, "statement.ring"),
      one("statementC", Kind::kValue, "statement.c"),
      one("keySpectrum", Kind::kValue, "key.spectrum"),
      one("memberSignerIndex", Kind::kValue, "member.signer.index"),
      one("memberRingPowers", Kind::kValue, "member.ring.powers"),
      one("memberRingDigests", Kind::kValue, "member.ring.digests"),
      one("memberSigner", Kind::kPred, "member.signer"),
      one("memberSignerIndexBoolean", Kind::kPred, "member.signer.index.boolean"),
      one("memberRingGamma", Kind::kChal, "member.ring.gamma"),
      one("memberSelectFold", Kind::kExpr, "member.signer.shape.left.second.first.second.first"),
      one("memberOne", Kind::kConst, "member.one"),
      one("memberZero", Kind::kConst, "member.zero"),
      // FalconRingPointNames.
      one("s2", Kind::kValue, "s2"),
      one("signatureS1", Kind::kValue, "signature.s1"),
      one("signatureQ", Kind::kValue, "signature.Q"),
      one("signatureR", Kind::kValue, "signature.r"),
      one("signatureRChal", Kind::kChal, "signature.r"),
      one("signatureEquationPublic0", Kind::kValue, "signature.equation.public0"),
      one("signatureLambda", Kind::kValue, "signature.lambda"),
      one("signatureEquationPublic1", Kind::kValue, "signature.equation.public1"),
      at("signatureZero", Kind::kConst, Root::kPredicateRight, "signature.equation", {}),
      one("signatureEquation", Kind::kPred, "signature.equation"),
      one("powersRef", Kind::kExpr, "signature.equation.public0.shape.definition"),
      at("power256Ref", Kind::kExpr, Root::kValueDefinition, "signature.equation.public1",
         {{F}, {F}}),
  };
  std::vector<NamingField> own;
  if (!carrier) {
    // FalconNormNames, at the ring's names.
    own = {
        one("normA", Kind::kValue, "norm.a"),
        one("normSq", Kind::kValue, "norm.sq"),
        one("normCc", Kind::kValue, "norm.cc"),
        one("normNd", Kind::kValue, "norm.nd"),
        one("normNc", Kind::kValue, "norm.nc"),
        one("normD", Kind::kValue, "norm.D"),
        one("normDc", Kind::kValue, "norm.Dc"),
        one("normTarget", Kind::kValue, "norm.target"),
        one("encodingSlackOffset", Kind::kValue, "enc.slack.offset"),
        at("normZero", Kind::kConst, Root::kPredicateRight, "norm.top", {}),
        one("normCenterZeros", Kind::kConst, "norm.center.zero"),
        one("normCenter", Kind::kPred, "norm.center"),
        one("normTop", Kind::kPred, "norm.top"),
        one("normColumn0", Kind::kPred, "norm.column0"),
        one("normColumn1", Kind::kPred, "norm.column1"),
        one("normColumn2", Kind::kPred, "norm.column2"),
        one("normColumn3", Kind::kPred, "norm.column3"),
        one("normColumn4", Kind::kPred, "norm.column4"),
        one("normColumn5", Kind::kPred, "norm.column5"),
        one("normNormalize", Kind::kPred, "norm.normalize"),
        one("normComplement", Kind::kPred, "norm.complement"),
        one("normDcBoolean", Kind::kPred, "norm.Dc.boolean"),
        one("encodingBBoolean", Kind::kPred, "enc.b.boolean"),
        one("normARange", Kind::kPred, "norm.a"),
        one("normSqRange", Kind::kPred, "norm.sq"),
        one("normCcRange", Kind::kPred, "norm.cc"),
        one("normNdRange", Kind::kPred, "norm.nd"),
        one("normNcRange", Kind::kPred, "norm.nc"),
        one("normDRange", Kind::kPred, "norm.D"),
        one("encodingHigh", Kind::kPred, "enc.high"),
        one("encodingSlack", Kind::kPred, "enc.slack"),
        one("normCenterInput", Kind::kExpr, "norm.center.shape.left.first.first"),
        one("normCenterDigit0", Kind::kExpr, "norm.center.shape.left.second.first.first.first.first"),
        one("normCenterDigit1", Kind::kExpr, "norm.center.shape.left.second.first.first.first.second.first"),
        one("normCenterDigit2", Kind::kExpr, "norm.center.shape.left.second.first.first.second.first"),
        one("normTopCarry", Kind::kExpr, "norm.top.shape.left"),
        one("normColumn0Left", Kind::kExpr, "norm.column0.shape.left.first"),
        one("normColumn0Sq", Kind::kExpr, "norm.column0.shape.right.first"),
        one("normColumn0Cc", Kind::kExpr, "norm.column0.shape.right.second.first"),
        one("normColumn1Digit", Kind::kExpr, "norm.column1.shape.left.first.first.second"),
        one("normColumn1Carry", Kind::kExpr, "norm.column1.shape.left.second"),
        one("normColumn1Sq", Kind::kExpr, "norm.column1.shape.right.first"),
        one("normColumn1Cc", Kind::kExpr, "norm.column1.shape.right.second.first"),
        one("normColumn4Digit", Kind::kExpr, "norm.column4.shape.left.first.first"),
        one("normColumn2Carry", Kind::kExpr, "norm.column2.shape.left.second"),
        one("normColumn2Sq", Kind::kExpr, "norm.column2.shape.right.first"),
        one("normColumn2Cc", Kind::kExpr, "norm.column2.shape.right.second.first"),
        one("normColumn3Carry", Kind::kExpr, "norm.column3.shape.left.second"),
        one("normColumn3Sq", Kind::kExpr, "norm.column3.shape.right.first"),
        one("normColumn3Cc", Kind::kExpr, "norm.column3.shape.right.second.first"),
        one("normColumn4Carry", Kind::kExpr, "norm.column4.shape.left.second"),
        one("normColumn4Sq", Kind::kExpr, "norm.column4.shape.right.first"),
        one("normColumn4Cc", Kind::kExpr, "norm.column4.shape.right.second.first"),
        one("normColumn5Left", Kind::kExpr, "norm.column5.shape.left"),
        one("normColumn5Right", Kind::kExpr, "norm.column5.shape.right"),
        one("normNormalizeNd", Kind::kExpr, "norm.normalize.shape.left.first.first"),
        one("normNormalizeSq", Kind::kExpr, "norm.normalize.shape.left.first.second.first"),
        one("normNormalizeNc", Kind::kExpr, "norm.normalize.shape.left.second"),
        one("normNormalizeRight", Kind::kExpr, "norm.normalize.shape.right.second.first"),
        one("normComplementNd", Kind::kExpr, "norm.complement.shape.left.first.first"),
        one("normComplementDc", Kind::kExpr, "norm.complement.shape.left.second"),
        one("encodingHighExpr", Kind::kExpr, "enc.b.boolean.shape.right.shared.second.first"),
        one("encodingMidExpr", Kind::kExpr, "enc.b.boolean.shape.right.shared.first"),
        one("encodingB", Kind::kExpr, "enc.b.boolean.shape.right"),
        // The norm's index maps, each the head of the named expression it is
        // read at.
        one("normCenterInputIdx", Kind::kIndexMap, "norm.center.shape.left.first.first"),
        one("normDigit0Idx", Kind::kIndexMap, "norm.center.shape.left.second.first.first.first.first"),
        one("normDigit1Idx", Kind::kIndexMap, "norm.center.shape.left.second.first.first.first.second.first"),
        one("normDigit2Idx", Kind::kIndexMap, "norm.center.shape.left.second.first.first.second.first"),
        one("normTopIdx", Kind::kIndexMap, "norm.top.shape.left"),
        one("normSq0Idx", Kind::kIndexMap, "norm.column0.shape.right.first"),
        one("normSq1Idx", Kind::kIndexMap, "norm.column1.shape.right.first"),
        one("normSq2Idx", Kind::kIndexMap, "norm.column2.shape.right.first"),
        one("normSq3Idx", Kind::kIndexMap, "norm.column3.shape.right.first"),
        one("normSq4Idx", Kind::kIndexMap, "norm.column4.shape.right.first"),
        one("normSq5Idx", Kind::kIndexMap, "norm.column5.shape.right"),
        one("normCc0Idx", Kind::kIndexMap, "norm.column0.shape.right.second.first"),
        one("normCc1Idx", Kind::kIndexMap, "norm.column1.shape.right.second.first"),
        one("normCc2Idx", Kind::kIndexMap, "norm.column2.shape.right.second.first"),
        one("normCc3Idx", Kind::kIndexMap, "norm.column3.shape.right.second.first"),
        one("normCc4Idx", Kind::kIndexMap, "norm.column4.shape.right.second.first"),
        one("normNdIdx", Kind::kIndexMap, "norm.normalize.shape.left.first.first"),
        one("normSqBatchIdx", Kind::kIndexMap, "norm.normalize.shape.left.first.second.first"),
        one("normNcIdx", Kind::kIndexMap, "norm.normalize.shape.left.second"),
        one("normNcOutIdx", Kind::kIndexMap, "norm.normalize.shape.right.second.first"),
        one("normComplementNdIdx", Kind::kIndexMap, "norm.complement.shape.left.first.first"),
        one("normDcIdx", Kind::kIndexMap, "norm.complement.shape.left.second"),
        one("encodingHighIdx", Kind::kIndexMap, "enc.b.boolean.shape.right.shared.second.first"),
        one("encodingMidIdx", Kind::kIndexMap, "enc.b.boolean.shape.right.shared.first"),
    };
  } else {
    // FalconRingCAlgebraNames: the emulated schema's names where the object
    // is the same, with the bases of the quotient's, the magnitudes' and the
    // squares' digit sums.
    own = {
        one("signatureEquationQ", Kind::kValue, "signature.equation.q"),
        list("signatureEquationQDigits", Kind::kValue, {"range.signature.equation.q.d*"}),
        one("signatureEquationQBase", Kind::kDigitBase, "signature.equation.q"),
        one("magnitudesMag1", Kind::kValue, "magnitudes.mag1"),
        list("mag1Digits", Kind::kValue, {"range.magnitudes.mag1.d*"}),
        one("mag1Base", Kind::kDigitBase, "magnitudes.mag1"),
        one("magnitudesMag2", Kind::kValue, "magnitudes.mag2"),
        one("encodingLow2", Kind::kValue, "encoding.low2"),
        one("encodingBudgetOffset", Kind::kValue, "encoding.budget.offset"),
        one("normSquares", Kind::kValue, "norm.squares"),
        list("normBoundDigits", Kind::kValue, {"range.norm.bound.d*"}),
        one("normSquaresBase", Kind::kDigitBase, "norm.squares"),
        one("signatureEquationOffset", Kind::kConst, "signature.equation.offset"),
        one("magnitudesModulus", Kind::kConst, "magnitudes.modulus"),
        one("magnitudesZero", Kind::kConst, "magnitudes.zero"),
        at("normSumZero", Kind::kConst, Root::kPredicateRight, "norm.sum", {}),
        one("magnitudesS1", Kind::kPred, "magnitudes.s1"),
        one("magnitudesS2", Kind::kPred, "magnitudes.s2"),
        one("normSum", Kind::kPred, "norm.sum"),
        one("signatureEquationQRange", Kind::kPred, "signature.equation.q"),
        one("magnitudesMag1Range", Kind::kPred, "magnitudes.mag1"),
        one("magnitudesMag2Range", Kind::kPred, "magnitudes.mag2"),
        one("encodingLow2Range", Kind::kPred, "encoding.low2"),
        one("encodingBudget", Kind::kPred, "encoding.budget"),
        one("normBound", Kind::kPred, "norm.bound"),
        one("encodingHigh2", Kind::kPred, "encoding.high2"),
    };
  }
  fields.insert(fields.end(), own.begin(), own.end());
  return {carrier ? "GordieHowe.Falcon512.Ring.FalconRingCNames"
                  : "GordieHowe.Falcon512.Ring.FalconRingNNames",
          "",
          "GordieHowe.Applications.Falcon512.Names.Ring",
          carrier ? "The carrier ring naming schema" : "The native ring naming schema",
          std::move(fields)};
}

}  // namespace proofs::gordiehowe::examples::falcon

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_FALCON_FALCON_NAMES_H_
