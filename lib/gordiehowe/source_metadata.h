// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Application-declared frontend names and honest source roles. These records
// carry no runtime algorithm or certificate witness and enter no digest.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_SOURCE_METADATA_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_SOURCE_METADATA_H_

#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace proofs::gordiehowe {

enum class SourceRole {
  kHashWord, kHashBit, kSelection, kAWitness,
  kRingSigma, kCarry, kStmtMember, kInput
};

// One repetition of a repeated gadget: the predicates, shared expressions and
// values whose shapes the family states, in the same order at every repetition.
struct ShapeFamilyRow {
  std::vector<std::string> predicates, exprs, values;
};

// A repeated gadget. The export groups its rows by shape and emits one checked
// family claim per group, in place of named facts for each repetition.
struct ShapeFamilyInput {
  std::string name;
  std::vector<ShapeFamilyRow> rows;
};

struct ValueShapeAlias {
  std::string name;
  size_t node;
};

// A derived handle or an expression DAG node. A weak identity does not alter
// Expr optimizations that inspect shared_ptr::use_count(). The compiled source
// retains live expressions; an alias whose expression expired is rejected.
struct ExprShapeAlias {
  std::string name;
  size_t derived = SIZE_MAX;
  std::weak_ptr<const void> expression;
};

// A structural expression name rooted at one named application value or
// predicate. Paths walk operands or explicitly enter a shared expression;
// no expression-arena or shared-pool index is part of this interface.
struct ShapeExprSelector {
  enum class Root { kValueDefinition, kPredicateLeft, kPredicateRight, kPredicateSet };
  enum class Edge { kFirst, kSecond, kThird, kShared, kArgument };
  struct Step {
    Edge edge;
    size_t argument = 0;
  };
  Root root = Root::kValueDefinition;
  std::string name;
  std::vector<Step> path;
};

struct SelectedShapeNode {
  std::string name;
  ShapeExprSelector selector;
};

// A part of another application's program that this program holds: the
// source program's configuration (at this program's profile), its
// predicates the part holds, by name, each the predicate of the same name
// here (runs of field equalities, by their first and last names, each a
// source predicate here; other bodies), the source's shared expressions the
// frontends read besides (by their coordinates in the source program), and
// the source's values this program holds under another name. The export
// computes the renaming, the part's values and shared expressions and the
// predicate pairs from the two programs (compiler/embedding.h); the
// embedding check reads both programs.
struct ProgramEmbeddingSpec {
  std::string name;
  std::string source_config;
  std::vector<std::pair<std::string, std::string>> equals;
  std::vector<std::string> bodies = {};
  std::vector<ShapeExprSelector> exprs = {};
  // (the source's name, the name here).
  std::vector<std::pair<std::string, std::string>> aliases = {};
};

// One field of an application's naming schema (Lean
// `GordieHowe.RealizedProgram.Id` and its lists, ranges, families and
// grids): the Lean field, the kind of the object it holds and the objects'
// source names.
//   KIND: a value, a constant (a value of kind constant), a predicate, a
//     shared expression or a challenge, found by name; a domain by its
//     declaration's name; a field by the name of the domain over it; an index map (Lean `IndexMap`, emitted as
//     the program's `idxN`); a count (NAMES holds one of "challenges",
//     "predicates", "exprs", "phases": the table's length or the number of
//     phases); an embedding's data (NAMES holds the name of one of the
//     configuration's embeddings: its record in the program's Shapes); a
//     range bound (NAMES holds range predicates, each a lookup into
//     [0, N) for one N: the field is N, a natural); a digit base (NAMES
//     holds bound values, each the digit sum `d_0 + b d_1 + b^2 d_2 + …`
//     for one b: the field is b, a natural).
//   FORM: one identifier (NAMES holds its one name); a list (one name per
//     member, in the declared order, repetitions allowed); an inclusive
//     range (the first and last names); a family (the members' names in
//     order, emitted as base, stride and count, each member checked at
//     base + stride * i); a grid (ROWS rows of NAMES.size() / ROWS members
//     each, row-major, checked at base + rowStride * r + stride * i); the
//     program's source challenges (no names, program order); the
//     realization's predicates (no names, program order: every predicate
//     of role realization, and every type check of a value that is not a
//     source value); a vector (Lean `Fin n → Id`, emitted `Id.vec ![…]`:
//     the shared entries the SELECTORs reach from the predicates NAMES
//     lists, one name and n selectors or n names and one selector, in
//     order); a matrix (Lean `Fin n → Fin m → Id`, emitted `Id.mat
//     ![![…], …]`: row i the shared entries the m SELECTORs reach from
//     the predicate NAMES[i]); the images of an embedding's challenges
//     (NAMES holds the name of one of the configuration's embeddings: the
//     challenges here its source's challenges are, in the source's order,
//     emitted as a family).
// A list member named `<stem>.d*` is a digit run: every value
// `<stem>.d0`, `<stem>.d1`, ... the program has, in digit order (the
// number of digits is the program's; `<stem>.d0` must exist and no digit
// may be skipped). A range whose BEFORE is set ends at the predicate just
// before the predicate named BEFORE (NAMES holds the first name only);
// with DOMAIN set, every member of the range is a predicate of the domain
// so named.
// An index map is the map of the `.reindex` heading the named shared
// expression (FORM one), of the `.reindex` SELECTOR reaches (no names), or
// the select of the named bit-view value (BITS).
// A family or grid of shared expressions with one SELECTOR whose name is
// empty names each member by the predicate NAMES lists, the member the
// shared entry SELECTOR's root and path reach from that predicate; a vector
// or matrix names its entries so, by its SELECTORs (none named). A shared
// expression or a constant (FORM one) may be named by one named SELECTOR
// instead (no names): the shared entry, or the constant value's leaf, it
// reaches.
// V1 marks a field of the published schema's extension only (absent at V2:
// a V2 program does not resolve it); a list member named in V1_MEMBERS is
// dropped at V2; a member named in OPTIONAL_MEMBERS is dropped where the
// program has no object of that name (a list with optional members states
// its length). REDRAW marks a field of the schema's redraw extension only
// (NamingSchema::schema_redraw: resolved only at a program that draws the
// schema's redrawn challenges twice).
struct NamingField {
  enum class Kind {
    kValue, kConst, kPred, kExpr, kIndexMap, kChal, kDomain, kField, kCount, kEmbedding, kBound,
    kDigitBase
  };
  enum class Form {
    kOne, kList, kRange, kFamily, kGrid, kSourceChallenges, kRealizationPreds, kVector, kMatrix,
    kEmbeddingChallenges
  };
  std::string field;
  Kind kind;
  std::vector<std::string> names = {};
  Form form = Form::kOne;
  size_t rows = 0;
  bool v1 = false;
  std::vector<std::string> v1_members = {};
  std::vector<ShapeExprSelector> selector = {};
  std::vector<std::string> optional_members = {};
  bool bits = false;
  std::string before = {}, domain = {};
  bool redraw = false;
};

// A challenge of the schema drawn twice (Lean `RealizedProgram.redrawOf`),
// by the schema's fields: the first draw's challenge CHAL and its redraw
// COPY (scalar challenge fields; CHAL's a shared field or the redraw
// extension's own); optionally the values VALUE and
// COPY_VALUE holding them (scalar value fields, each a value of kind
// challenge at its challenge, both drawn whole) and the pairs PREDS of
// predicate fields (the first draw's predicate, its copy at the redraw),
// each copy a field equality whose sides are the first's with the leaf
// VALUE read as COPY_VALUE and nothing else changed. The export checks each
// against the program before stating it.
struct NamingRedraw {
  std::string chal, copy, value = {}, copy_value = {};
  std::vector<std::pair<std::string, std::string>> preds = {};
};

// An application's naming schema: the Lean class the compiler instantiates
// for a program of the V2 proof format (SCHEMA) and its extension for a
// published program (SCHEMA_V1, holding the V1 fields too; empty: SCHEMA
// at every program), the module declaring them, the schema's description
// in the module's text, and its fields in declaration order. FACTS_CLASS
// (empty: none) is a class of facts about the names, declared in MODULE,
// that the module Names instantiates at every program; FACTS its fields,
// each with its proof.
// A fact about the names alone that the module Names states after the
// instance: the theorem's name, its docstring, its statement over the
// instance's fields (`names.<field>`; `NN.<def>` applies a definition of
// the schema's own class namespace to the instance, at the V1 extension
// through its parent) and its proof. COVERS (empty: none)
// names fields of predicates (ranges, lists, scalars) that together hold
// every predicate of the program, which the export checks before stating
// the fact. V1: stated at a published program only (its statement does not
// hold at V2). REDRAW: stated at the redraw extension only (its statement
// reads the extension's fields).
struct NameFact {
  std::string name, doc, statement, proof;
  std::vector<std::string> covers = {};
  bool v1 = false;
  bool redraw = false;
};

// A fixed witness slot of the source-role table's format: the source value
// NAME has role ROLE at slot SLOT, the library's constant LEAN (Lean
// `GordieHowe/Applications/MLDSA44/Honest/SourceSlots.lean`).
struct FixedSourceSlot {
  std::string name;
  SourceRole role;
  size_t slot;
  std::string lean;
};

// The source-role slots of a schema's grid of values, at a program with a
// source-role table: the Lean class CLS (declared in MODULE) holding the grid
// FIELD of the slots of the values NAMES (ROWS rows, row-major), its facts
// class FACTS_CLASS with each field's proof, and the role table's fixed
// slots FIXED, each checked against the table; every grid slot lies above
// the fixed slot FIXED[ABOVE] of the grid's role.
struct RoleSlotGrid {
  std::string cls, module, field;
  size_t rows = 0;
  SourceRole role = SourceRole::kHashWord;
  std::vector<std::string> names = {};
  std::string facts_class = {};
  std::vector<std::pair<std::string, std::string>> facts = {};
  std::vector<FixedSourceSlot> fixed = {};
  size_t above = 0;
};

// The schema's objects that the module Reads states numeral-keyed rewrites
// for (`shape_reads`), each set by the schema's fields holding them: the
// values' (and constants') headers and types (VALUES), the shared
// expressions' indices (EXPRS) and lengths (LEN_REFS), the predicates'
// indices and source-ness (PREDS) and Boolean checks (BOOL_PREDS), the
// values' empty node reads (NODE_READS), the challenges' samplers (CHALS),
// the domains' fields (DOMAINS). A field absent at the program is skipped.
struct NamingReads {
  std::vector<std::string> values = {}, exprs = {}, preds = {}, bool_preds = {},
                           node_reads = {}, chals = {}, domains = {}, len_refs = {};
};

struct NamingSchema {
  std::string schema, schema_v1, module, description;
  std::vector<NamingField> fields;
  std::string facts_class = {};
  std::vector<std::pair<std::string, std::string>> facts = {};
  // The fields of predicates (ranges, lists, scalars) a covering fact of
  // the facts class reads (empty: none): together they hold every
  // predicate of the program, which the export checks before stating it.
  std::vector<std::string> facts_cover = {};
  std::vector<NameFact> name_facts = {};
  // The modules the name facts' statements read besides MODULE.
  std::vector<std::string> fact_imports = {};
  RoleSlotGrid role_slots = {};
  NamingReads reads = {};
  // The extension of SCHEMA for a program that draws the challenges of
  // REDRAWS twice (empty: none), declared in MODULE, holding the fields
  // marked REDRAW too; the redraws it names. A program that draws none of
  // them again takes SCHEMA (or SCHEMA_V1); one that draws some but not
  // all fails the export, as does a published program that draws any.
  std::string schema_redraw = {};
  std::vector<NamingRedraw> redraws = {};
};

// Shared by every profile of an application. Names resolve after compilation;
// an absent or ambiguous name is an export error, never a positional fallback.
// A configuration with no names takes the positional ShapeInputs instead.
struct NamedShapeInputs {
  std::vector<std::string> values, predicates, exprs, equal_headers;
  // Semantic value names anchor fields whose private cells must be source-owned.
  std::vector<std::string> private_field_sources;
  // Inclusive runs of predicates, by their first and last names, that must all
  // be valid source predicates.
  std::vector<std::pair<std::string, std::string>> source_predicate_ranges = {};
  std::vector<ProgramEmbeddingSpec> embeddings = {};
  // When set, a checked table of the program's shared expressions up to and
  // including this named expression.
  std::string expr_table_end = {};
  // Whether the frontends read the program's number of challenge phases.
  bool phase_count = false;
  std::vector<ShapeFamilyInput> families = {};
  // The application's naming schema; empty, the export writes no Names.
  NamingSchema naming = {};
  // Names of VALUES and PREDICATES that a profile's program may lack (the
  // objects of a gadget's second draw): each is dropped where the program
  // has no object of that name, and resolves as the others where it has one.
  std::vector<std::string> optional = {};
};

// The names of S for a system whose MAC named MAC ends in the tail by
// modular masking where the frontend names the published tail's parts, by
// the lowerings' names. The MAC's lowering applies it to the system's
// recorded shape names when it takes that tail (compiler/mac.h's
// tail_modular: PlanRecords::Mac::modular), so the names follow the tail
// the system has and no format flag: the cells
// <mac>.cells stand where the blind <mac>.blind does, the carries' Boolean
// check <mac>.carry.boolean where the blind's <mac>.blind.boolean does, and
// the tail's assert_mod <mac> with its lookups <mac>.low, <mac>.high and
// <mac>.nowrap has no counterpart (the affine rows <mac>.A are the tail).
inline void modular_tail_shape_names(NamedShapeInputs &s,
                                     const std::string &mac) {
  auto rename = [&](std::vector<std::string> &names) {
    std::vector<std::string> out;
    for (const std::string &n : names) {
      if (n == mac || n == mac + ".low" || n == mac + ".high" ||
          n == mac + ".nowrap")
        continue;
      out.push_back(n == mac + ".blind"           ? mac + ".cells"
                    : n == mac + ".blind.boolean" ? mac + ".carry.boolean"
                                                  : n);
    }
    names = std::move(out);
  };
  rename(s.values);
  rename(s.predicates);
  rename(s.equal_headers);
  rename(s.private_field_sources);
  for (ProgramEmbeddingSpec &e : s.embeddings) rename(e.bodies);
}

// A predicate's stable source meaning disambiguates a source declaration
// from a realization that deliberately retains the same printed name.
struct PredicateShapeSelector {
  enum class Role { kSource, kRealization, kType };
  enum class Body { kEqual, kMem, kMod, kCross };
  std::string name;
  Role role;
  Body body;
};

struct PredicateShapeAlias {
  std::string name;
  PredicateShapeSelector selector;
};

struct SourceRoleDecl {
  size_t node;
  SourceRole role;
  // Semantic witness component, not a realized-program index.
  size_t slot;
};

struct NamedSourceRoleDecl {
  std::string name;
  SourceRole role;
  size_t slot;
};

struct SourceMetadata {
  NamedShapeInputs shapes;
  std::vector<ValueShapeAlias> values;
  std::vector<ExprShapeAlias> exprs;
  std::vector<SelectedShapeNode> selected_exprs;
  std::vector<SelectedShapeNode> selected_values;
  std::vector<PredicateShapeAlias> predicates;
  std::vector<SourceRoleDecl> roles;
  std::vector<NamedSourceRoleDecl> named_roles;
};

}  // namespace proofs::gordiehowe
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_SOURCE_METADATA_H_
