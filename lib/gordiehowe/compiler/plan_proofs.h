// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the proof modules of an exported plan and its realized program.
//
// Beside the data modules Plan (plan_export.h), Program and Derivs
// (plan_program.h) and the GKR certificates (emit_export.h), every export
// writes the program's data and the modules that check it, on the library
// core (GordieHowe/Applications/Program):
//   Cert, Structure, Honest.Nodes, Shapes  the compiler's certificates, the
//            structure records, the nodes containing `1` and the shapes the
//            frontends read: data, not trusted;
//   Names    the application's naming schema at the program (names_module),
//            when its configuration declares one;
//   FieldTable, Tableau, Figures, Data  the program's data
//            (`GordieHowe.ProgramData`), a constructor literal of the
//            program's named constants (program_data_modules);
//   GordieHoweCheck.<P>  the program passes its check
//            (`GordieHowe.ProgramData.programOkB`): one compiled run
//            (`gh_native_check`, source tree Check/Native), or one kernel leaf
//            per part and their composition (Check/Kernel); the library
//            GordieHoweCheck's source directory selects one
//            (scripts/cert_mode.sh);
//   Completion  projections of the program's check (`programOk_sound`);
//   Pending.*  the conditions proved outside `programOkB` (the tableaus, the
//            field table, the packing descriptors and the interpretation's
//            model), each in a module of its own, so Lake checks them in
//            parallel;
//   Core, Certified  the core conditions (`GordieHowe.CoreConditions`) and
//            the certified program (`GordieHowe.Certified`, or
//            `GordieHowe.CertifiedCore` for a configuration with no figures)
//            with its proof system.
// A module closing a check by `gh_native_check` imports kCheckModule and each
// of its imports also as `meta` (header): native mode compiles the check in
// the module's own environment. The modules hold proofs only: the numbers
// they mention are read from the export (the configuration, its domains, the
// program's counts) or, for the figure choices (the Chernoff exponent and
// point, the round errors' exponent, the largest arrays and reads), from
// this file's table figure_inputs, so the
// compiler writes its own certificate and no module is edited by hand.
//
// A system with a domain of the V2 proof format (v2_export.h: the evaluation
// test, the single-hand GKR, the product-free commitment) gets the modules
// whose text does not depend on the forms, each the text a system of the
// published format gets: FieldTable (excluding field-form `mod_q`s where
// the compiler's walk of the predicates finds none), Selections, Choices
// where figure_inputs has a row, Data, the native check, the kernel leaves (the circuits' leaf joins the
// certificates' own proofs; the tableaus' leaf is the published text: a
// domain under the evaluation test has no tableau descriptor and the part
// holds of it), their composition, Pending.Small, Pending.Model, Completion
// where a configuration reads the figures, Core, Certified and the source
// roles' and shapes' facts. Its parameters (Params) state the evaluation
// test's numbers (N, k, s, t) for a domain under that test.
//
// proof_modules() lists the modules in write order.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_PLAN_PROOFS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_PLAN_PROOFS_H_

#include <algorithm>
#include <cctype>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <map>
#include <optional>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/embedding.h"
#include "gordiehowe/compiler/field_registry.h"
#include "gordiehowe/compiler/ghc_program.h"
#include "gordiehowe/compiler/ligero_choice.h"
#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/plan_program.h"
#include "gordiehowe/compiler/structure_records.h"
#include "gordiehowe/compiler/table_selections.h"
#include "gordiehowe/compiler/ghc_structure.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::compiler {

// What the proof modules read from an export: its metadata and the
// realized program's facts below.
struct ProofModuleData {
  ExportMeta meta;
  // Computational source-role metadata, separate from certificate witnesses.
  std::vector<ResolvedSourceRole> source_roles;
  // Whether some mod_q is realized in the field form (Lean `isFieldForm`).
  bool field_form = false;
  // The nodes containing `1` that the honest strategy's checks read (Lean
  // `OneNodes`), as (field identifier, node name): the node of every
  // committed cell and the subfield of every subfield-typed value, each a
  // packing-tree node, so a subfield of its field. In field order, then in
  // the program's value order.
  std::vector<std::pair<size_t, std::string>> one_nodes;
  // Cert.ghc holds expression annotations, generators and completeness derivations.
  std::vector<uint8_t> cert_ghc;
  // The typed structure records loaded by Structure.lean.
  std::vector<uint8_t> structure_ghc;
  // Small pointer metadata exposed by a named equation at its definition.
  std::vector<std::pair<size_t, size_t>> member_values;
  // What the program's data modules read (program_data_modules): the program's
  // fields, each domain's field and plan, each circuit's domain, and the
  // program's parts the interpretation's model reads.
  struct Field {
    std::string name, characteristic;
    size_t degree = 0;
  };
  std::vector<Field> fields;
  struct Domain {
    std::string name;
    // The domain's field in the program's field list.
    size_t field = 0;
    // The plan's Ligero numbers (DomainPlan).
    size_t rate = 0, t = 0, block_enc = 0, reps = 1, r = 0, N = 0, k = 0;
    bool split = false;
    // The polynomial opening test (DomainPlan::polynomial).
    bool polynomial = false;
    // Whether the domain is of the V2 proof format (v2_export.h's v2_format:
    // the evaluation test, the single-hand GKR or the product-free
    // commitment).
    bool v2 = false;
    // The agreement threshold and the line certificate there
    // (ligero_choice.h's best_line_exhaustive), when the compiler chose
    // the tableau from a target (agree != 0).
    size_t agree = 0;
    std::optional<LineCertificate> line;
    // The packing tree's edges, each `m:d:mode` (field_registry.h), and
    // each edge's stage basis and trace-dual basis as the stage computed
    // them (stage.h), as the field's element codes.
    std::vector<std::string> edges;
    std::vector<std::pair<std::vector<std::string>, std::vector<std::string>>> edge_bases;
    // The packing tree's edges as the parameters module states them (Lean
    // `PackingEdge` records), and, for a domain under the evaluation test,
    // its numbers (Lean `OpeningParams.eval`'s record).
    std::vector<std::string> packing;
    std::string eval;
    // The rows of the first packing stage's extended stream point (0:
    // none), for its grant (figure_grants).
    size_t stage_rows = 0;
    // The stream bytes the verifier grants Ligero's constraint point
    // (DomainPlan::constraint_grant).
    size_t constraint_grant = 0;
  };
  std::vector<Domain> domain_data;
  // Each program field's packing descriptor queries (packing_queries_of):
  // the packing edges of its domains' trees (`m:d:mode`, field_registry.h),
  // the node names its domains' cells read with the degree each tree gives
  // the name (a tree child's degree, the field's degree otherwise), and its
  // domains' batches' (width, degree). Lean `PackingDesc`, at the answers the
  // checks need; the field's packing facts are checked equal to it there.
  struct PackingQueries {
    std::vector<std::string> edges;
    // Each edge's stage bases (Domain::edge_bases), once per edge.
    std::vector<std::pair<std::string,
                          std::pair<std::vector<std::string>, std::vector<std::string>>>>
        bases;
    std::vector<std::pair<std::string, size_t>> nodes;
    std::vector<std::pair<size_t, size_t>> skips;
  };
  std::vector<PackingQueries> packing_queries;
  // The program's phases and the protocol hash's digest bytes; each source
  // challenge's index, the plan's degree bound of its event and its
  // field (figure_choices).
  size_t phases = 0, digest_bytes = 0;
  // The protocol hash's name (the parameters module's `hash`).
  std::string hash;
  // Whether the proof ends in the seal (transcript_fork.h; the plan's
  // `sealing := .sealed`): the join of every domain's branch and the seal's
  // digest.
  bool sealed = false;
  struct SourceChallenge {
    size_t index = 0, field = 0;
    std::string degree;
  };
  std::vector<SourceChallenge> source_challenges;
  // The program's challenges (the source errors' list has one entry each).
  size_t challenges = 0;
  // Each circuit's domain.
  std::vector<size_t> circuit_domains;
  // The circuits' names (a domain's own circuit is named after the domain,
  // a link circuit after its binary domain and "Link").
  std::vector<std::string> circuit_names;
  // Whether an opaque value reads arguments; the field of the MAC's powers
  // (the first `macConv`'s, SIZE_MAX: no MAC); the fields of the
  // field-form `mod_q`s.
  bool opaque_args = false;
  // Whether a cross equal is realized by the link in the exponent: such a
  // program states its check and certificates, no core conditions and no
  // proof system (the link's own proof is not yet in the Lean).
  bool linked = false;
  size_t mac_field = SIZE_MAX;
  std::vector<size_t> field_form_fields;
  // The table selections' certificates (Lean `RealizedProgram.SelCert`
  // literals, table_selection_certs), in the order select_row declared them.
  std::vector<std::string> selections;
  // The shape facts of the module Shapes (shape_facts_of), when the
  // configuration lists values and predicates (shape_inputs).
  struct ShapeFact {
    // The claim (Lean `ShapeClaim`), the fact's name, its docstring, its
    // statement and the condition's lemma at its constructor
    // (`ShapesHold.<constructor>`).
    std::string claim, name, doc, statement, sound;
    // A family claim's row list and its named template facts, in template order.
    std::string rows_name = {};
    struct Part {
      std::string name, doc, statement;
    };
    std::vector<Part> parts = {};
    // An additional definition the claim names, and the module it imports.
    std::string definition = {}, import_module = {};
  };
  std::vector<ShapeFact> shape_facts;
  // The application's naming schema at the program (names_module), when
  // its configuration declares one.
  ResolvedNaming naming;
  // The module Reads (reads_module), when the schema names objects to
  // read: one numeral-keyed rewrite per part of an object the frontends
  // read (`shape_reads`), its name, statement and proof from the object's
  // shape facts, and the shape facts' value kinds given `shape_reads`.
  struct Read {
    std::string name, statement, proof;
  };
  std::vector<Read> reads;
  std::vector<std::string> reads_kinds;
  // The shape facts NameFacts reads at each redraw of the schema (in the
  // order of naming.redraws): its copy's value's kind and header, and its
  // redraw's full challenge, by name; empty where the redraw names no value
  // or the export has no shape facts.
  struct RedrawFacts {
    std::string kind, header, full;
  };
  std::vector<RedrawFacts> redraw_facts;
  // The scalar challenge fields of the schema whose challenge is drawn
  // whole (in field order): the field, its challenge's full-sampler shape
  // fact, and the challenge's field and size, which NameFacts states by name.
  struct ChalFacts {
    std::string field, full;
    size_t chal_field = 0, size = 0;
  };
  std::vector<ChalFacts> chal_facts;
};

namespace plan_proofs_internal {

inline std::string config(const ExportMeta &meta) {
  return meta.config + "-" + meta.profile;
}

inline std::string plural(size_t n, const std::string &one,
                          const std::string &many) {
  return std::to_string(n) + " " + (n == 1 ? one : many);
}

// TEXT's words joined into lines of at most WIDTH columns (a longer word
// stands alone). A backticked span is one word, so no line breaks inside
// one.
inline std::string wrap(const std::string &text, size_t width = 100) {
  // A newline in TEXT is a break of its own: each line is wrapped apart.
  if (const size_t nl = text.find('\n'); nl != std::string::npos)
    return wrap(text.substr(0, nl), width) + "\n" + wrap(text.substr(nl + 1), width);
  std::vector<std::string> words;
  std::string cur;
  bool tick = false;
  for (char c : text) {
    if (c == '`') tick = !tick;
    if (c == ' ' && !tick) {
      if (!cur.empty()) words.push_back(cur);
      cur.clear();
    } else {
      cur += c;
    }
  }
  if (!cur.empty()) words.push_back(cur);
  std::string out, line;
  for (const std::string &w : words) {
    if (!line.empty() && line.size() + 1 + w.size() > width) {
      out += line + "\n";
      line.clear();
    }
    line += (line.empty() ? "" : " ") + w;
  }
  return out + line;
}

// The module defining `gh_native_check` in both modes (its native check is
// LoadNative's), which every module closing a check by it imports.
inline constexpr char kCheckModule[] = "GordieHowe.Language.Realizations.Circuit.LoadNative";

// The module header up to and including the docstring: imports, the
// section, the title, the provenance lines, the DATA lines and the BODY
// paragraph, and with OPTIONS kLeanModuleOptions. A module importing kCheckModule (it closes a check by
// `gh_native_check` or registers a loaded data reader) also imports each
// of its imports as `meta`: native
// mode's check compiles the checker and the data in the module's own
// environment, which needs their code (LoadNative.lean).
inline std::string header(const ExportMeta &meta,
                          const std::vector<std::string> &imports,
                          const std::string &title,
                          const std::vector<std::string> &data,
                          const std::string &body, bool options = true) {
  std::string o = kLeanLicenseHeader;
  o += "module\n\n";
  for (const std::string &i : imports) o += "public import " + i + "\n";
  if (std::find(imports.begin(), imports.end(), std::string(kCheckModule)) != imports.end())
    for (const std::string &i : imports) o += "meta import " + i + "\n";
  o += "\n@[expose] public section\n\n";
  o += "/-!\n" + title + "\n\n";
  o += "Generated by `lib/gordiehowe/compiler/plan_proofs.h` from the "
       "compiled system; do not edit.\n\n";
  o += "- C++ commit: `" + meta.cpp_commit + "`\n";
  o += "- bench run: `" + meta.run_id + "`\n";
  for (const std::string &d : data) o += "- " + d + "\n";
  o += "\n" + wrap(body) + "\n-/\n\n";
  if (options) o += kLeanModuleOptions;
  return o;
}

// One theorem: its docstring, statement and proof, each docstring wrapped.
inline std::string theorem(const std::string &doc, const std::string &decl) {
  return wrap("/-- " + doc + " -/") + "\n" + decl + "\n\n";
}

// The theorem that the exported stage bases pass their checks
// (`FieldTable.edgeBasesB`), proved by PROOF.
inline std::string edge_bases_theorem(const std::string &proof) {
  return theorem("**The exported stage bases pass their checks** "
                 "(`GordieHowe.FieldTable.edgeBasesB`).",
                 "theorem edgeBasesOk : data.fieldTable.edgeBasesB = true := " + proof);
}

}  // namespace plan_proofs_internal

// A proof module: its leaf below the export's namespace (`Pending.Small`),
// its title line and its text. A check module (ROOT a check source tree,
// kNativeCheckRoot or kKernelCheckRoot) is `GordieHoweCheck.<P>` or its leaf
// LEAF below it, in that tree.
struct ProofModule {
  std::string leaf, title, text, root = {};
};



// Cert's title line for EXPORT's configuration.
inline std::string cert_title(const ExportMeta &meta) {
  return "# The certificates of `" + plan_proofs_internal::config(meta) + "`";
}

// The module Cert: the export's certificates, data the proof modules check.
inline ProofModule cert_module(const ProofModuleData &d) {
  const ExportMeta &m = d.meta;
  const std::string ns = lean_namespace(m, "Cert");
  std::vector<std::string> imports = {
      "GordieHowe.Language.Completeness.Deriv",
      "GordieHoweNative.Language.RealizedProgram.Annotations"};
  if (!d.cert_ghc.empty()) imports.push_back(plan_proofs_internal::kCheckModule);
  std::string o = plan_proofs_internal::header(
      m, imports, cert_title(m), {},
      "The compiler's certificates of the realized program `" +
          lean_namespace(m, "Program") +
          ".program`, from its lowerings' records: the shared expressions' "
          "annotations, the completeness certificate (`gens`, `cderivs`) and the assignment "
          "reads (`assignmentReads`). Data, not trusted: "
          "the checks hold for every certificate.");
  o += "namespace " + ns + "\n\nopen GordieHowe.RealizedProgram\n\n";
  if (!d.cert_ghc.empty()) {
    char hash[17];
    std::snprintf(hash, sizeof(hash), "%016llx",
                  static_cast<unsigned long long>(ghc::fnv1a(d.cert_ghc)));
    o += "load_ghc \"Cert.ghc\" \"" + std::string(hash) + "\"\n\n";
  }
  return {"Cert", cert_title(m), o + "end " + ns + "\n"};
}

// Structure's title line for EXPORT's configuration.
inline std::string structure_title(const ExportMeta &meta) {
  return "# The structure records of `" + plan_proofs_internal::config(meta) + "`";
}

// The module Structure: the structure records (D's structure_ghc), data
// the checkers read by pointer.
inline ProofModule structure_module(const ProofModuleData &d) {
  const ExportMeta &m = d.meta;
  const std::string ns = lean_namespace(m, "Structure");
  std::string o = plan_proofs_internal::header(
      m, {lean_module_name(m, "Program"), "GordieHoweNative.Language.RealizedProgram.Structure",
          plan_proofs_internal::kCheckModule},
      structure_title(m), {},
      "The structure records of the realized program `" + lean_namespace(m, "Program") +
          ".program` (`GordieHowe.RealizedProgram.Structure`): the objects the compiler "
          "created, named by pointer, with the plan's range requests the MAC records and "
          "modular equalities read. Data, not trusted: every record is checked at its "
          "pointer.");
  o += "namespace " + ns + "\n\nopen GordieHowe.RealizedProgram " +
       lean_namespace(m, "Program") + "\n\n";
  char hash[17];
  std::snprintf(hash, sizeof(hash), "%016llx",
                static_cast<unsigned long long>(ghc::fnv1a(d.structure_ghc)));
  o += "load_program_ghc \"Structure.ghc\" \"" + std::string(hash) + "\"\n\n";
  std::string members = "[";
  for (const auto &kv : d.member_values)
    members += (members.size() > 1 ? ", " : "") + std::string("(") +
        std::to_string(kv.first) + ", " + std::to_string(kv.second) + ")";
  members += "]";
  o += "/-- The member-value pointers in the emitted structure metadata. -/\n"
       "theorem memberValues_eq : records.memberValues = " + members + " := rfl\n\n";
  return {"Structure", structure_title(m), o + "end " + ns + "\n"};
}

// The Honest module's nodes: the nodes containing `1`
// (`GordieHowe.RealizedProgram.OneNodes`).
inline ProofModule honest_nodes_module(const ProofModuleData &d) {
  const ExportMeta &m = d.meta;
  const std::string ns = lean_namespace(m, "Honest");
  const std::string title =
      "# The nodes containing `1` in `" + plan_proofs_internal::config(m) + "`";
  std::string o = plan_proofs_internal::header(
      m, {"GordieHowe.Language.Honest.Check", plan_proofs_internal::kCheckModule}, title, {},
      "The nodes `" + ns +
          ".nodes` the honest strategy's checks read: the node of every "
          "committed cell and the subfield of every subfield-typed value, by "
          "field identifier and name.");
  o += "namespace " + ns + "\n\n";
  const auto bytes = ghc::honest_nodes_file(d.one_nodes);
  char hash[17];
  std::snprintf(hash, sizeof(hash), "%016llx",
                static_cast<unsigned long long>(ghc::fnv1a(bytes)));
  o += "load_ghc \"Nodes.ghc\" \"" + std::string(hash) + "\"\n\n";
  std::string nodes = "[";
  for (const auto &n : d.one_nodes)
    nodes += (nodes.size() > 1 ? ", " : "") + std::string("(") + std::to_string(n.first) +
        ", " + plan_export_internal::str(n.second) + ")";
  nodes += "]";
  o += "/-- The finite node list used by the completion checks. -/\n"
       "theorem nodes_eq : nodes = " + nodes + " := rfl\n\n";
  return {"Honest.Nodes", title, o + "end " + ns + "\n"};
}

namespace plan_proofs_internal {

// The Lean identifier suffix of domain NAME (`H`, `A`, `D0`): the name
// when it is alphanumeric and starts with a letter, otherwise `D<i>`.
inline std::string domain_suffix(const std::string &name, size_t i) {
  bool ok = !name.empty() && std::isalpha(static_cast<unsigned char>(name[0]));
  for (char c : name) ok = ok && std::isalnum(static_cast<unsigned char>(c));
  return ok ? name : "D" + std::to_string(i);
}

// A list of names as prose: `a`, `a` and `b`, `a`, `b` and `c`.
inline std::string and_list(const std::vector<std::string> &xs) {
  std::string o;
  for (size_t i = 0; i < xs.size(); ++i)
    o += (i == 0 ? "" : i + 1 == xs.size() ? " and " : ", ") + xs[i];
  return o;
}

}  // namespace plan_proofs_internal

// The proof system's choices for an export (field_registry.h): each
// field's entry, each domain's opening parameters (opening_params), the
// interpretation's descriptor and its Lean term written out, and the
// model's parts. WHY says what the library lacks when the export has no
// proof system. V2: some domain is of the V2 proof format.
struct SystemPlan {
  bool ok = false;
  bool v2 = false;
  std::string why;
  std::vector<const FieldModelEntry *> fields;
  // Each domain's Lean suffix and opening parameters (`GordieHowe.OpeningParams`).
  struct Domain {
    std::string suffix, tableau;
  };
  std::vector<Domain> domains;
  Frontend frontend = Frontend::kNone;
  // The opaque-function set (opaque_set); the interpretation's descriptor
  // (`GordieHowe.InterpDesc`) and its Lean term written out; the opaque
  // `Bit` values' bits and the opaque functions' target facts.
  std::string opaque, interp_desc, interp, opaque_bit, target_bits;
  // The modules defining the fields and the frontend's opaque functions.
  std::vector<std::string> modules;
};

// The opening test's parameters of the domain DM, as the parameters module
// states them (Lean `OpeningParams`): the evaluation test's numbers, a
// library tableau's key, or the plan's numbers with the compiler's weighted
// Johnson line certificate (ligero_choice.h). Empty when the compiler has
// none of the three.
inline std::string opening_params(const ProofModuleData::Domain &dm) {
  if (!dm.eval.empty()) return dm.eval;
  if (const KnownTableau *kt = known_tableau(dm.rate, dm.t, dm.block_enc, dm.reps))
    return ".library ." + tableau_key(*kt);
  if (dm.agree != 0 && dm.line && !dm.line->unique_decoding) {
    const LineCertificate &lc = *dm.line;
    auto n = [](size_t x) { return std::to_string(x); };
    return ".johnson { rate := " + n(dm.rate) + ", nreq := " + n(dm.t) + ", blockEnc := " +
           n(dm.block_enc) + ", nrep := " + n(dm.reps) + ", r := " + n(dm.r) + ", agree := " +
           n(dm.agree) + ", exceptions := " + n(lc.count) + ", m := " + n(lc.m) + ", B := " +
           n(lc.bj) + ", H := " + n(lc.h) + " }";
  }
  return "";
}

// Why Lean's packing facts realize no edge of domain DM's packing tree at
// some edge (field_registry.h's field_edge_shape, Lean `EdgeBasis.shapeB`),
// or empty when they realize every edge.
inline std::string lean_edges_why(const ProofModuleData &d, const SystemPlan &sp,
                                  const ProofModuleData::Domain &dm) {
  if (dm.field >= sp.fields.size() || dm.field >= d.fields.size())
    return "domain " + dm.name + "'s field has no Lean model";
  const ProofModuleData::Field &f = d.fields[dm.field];
  for (const std::string &edge : dm.edges) {
    std::string why;
    if (!field_edge_shape(*sp.fields[dm.field], f.characteristic == "2", f.degree, edge, &why))
      return "domain " + dm.name + "'s packing edge " + edge +
             " (child degree, relative degree, masks) has no Lean edge: " + why;
  }
  return "";
}

inline SystemPlan system_plan(const ProofModuleData &d) {
  using plan_proofs_internal::domain_suffix;
  SystemPlan sp;
  auto fail = [&](const std::string &why) {
    sp.ok = false;
    sp.why = why;
    return sp;
  };
  if (d.fields.empty() || d.domain_data.empty()) return fail("no field or no domain");
  for (const auto &f : d.fields) {
    const FieldModelEntry *e = field_model(f.name);
    if (e == nullptr) return fail("the field " + f.name + " has no Lean model");
    sp.fields.push_back(e);
    sp.modules.push_back(e->module);
  }
  for (size_t i = 0; i < d.domain_data.size(); ++i) {
    const ProofModuleData::Domain &dm = d.domain_data[i];
    SystemPlan::Domain o;
    o.suffix = domain_suffix(dm.name, i);
    if (dm.v2) {
      // The packing edges are the field's, as for the published format; the
      // opening test's record is the plan's (`openingTest`).
      if (const std::string why = lean_edges_why(d, sp, dm); !why.empty()) return fail(why);
      sp.v2 = true;
      o.tableau = opening_params(dm);
      if (o.tableau.empty())
        return fail("domain " + dm.name + " has no opening parameters: neither the "
                    "evaluation test's numbers nor a tableau the library certifies");
      sp.domains.push_back(o);
      continue;
    }
    if (dm.polynomial)
      return fail("domain " + dm.name +
                  " runs the polynomial opening test, which has no Lean "
                  "tableau certificate");
    if (!dm.split) return fail("domain " + dm.name + " has untested masks");
    if (const std::string why = lean_edges_why(d, sp, dm); !why.empty()) return fail(why);
    o.tableau = opening_params(dm);
    if (o.tableau.empty())
      return fail("domain " + dm.name +
                  "'s tableau has no library certificate and no weighted Johnson line "
                  "certificate from the compiler");
    sp.domains.push_back(o);
  }
  sp.frontend = frontend_of(d.meta.config);
  sp.modules.push_back(frontend_module(sp.frontend));
  const size_t nf = d.fields.size();
  sp.opaque = opaque_set(d.opaque_args, sp.frontend, nf);
  if (sp.opaque == "none") {
    sp.opaque_bit = "Interp.opaqueBit_of_lt_two fun _ _ _ => Nat.zero_lt_two";
  } else if (sp.opaque == "mdoc") {
    sp.opaque_bit = "mdocOps_opaqueBit rfl (by decide +kernel)";
    sp.target_bits = "mdocOps_target_bits";
  } else if (sp.opaque == "falcon") {
    sp.opaque_bit = "falconOps_opaqueBit (by decide +kernel)";
    sp.target_bits = "falconOps_target_bits";
  } else {
    sp.opaque_bit = "Interp.opaqueBit_of_lt_two targetBitsFn_lt_two";
    sp.target_bits = "targetBitsFn_target";
  }
  const std::string fn = opaque_fn(sp.opaque);
  const std::string F0 = sp.fields[0]->interp;
  if (nf == 1) {
    sp.interp_desc = ".one ." + field_key(*sp.fields[0]) + " ." + sp.opaque;
    sp.interp = "⟨fun _ => " + F0 + ", " + fn + "⟩";
  } else if (nf == 2) {
    sp.interp_desc = ".two ." + field_key(*sp.fields[0]) + " ." + field_key(*sp.fields[1]) +
                     " ." + sp.opaque;
    sp.interp = "Interp.twoField " + F0 + " " + sp.fields[1]->interp + " " +
                (sp.opaque == "none" ? "(" + fn + ")" : fn);
  } else {
    return fail("the program has " + std::to_string(nf) + " fields");
  }
  if (d.mac_field != SIZE_MAX) {
    if (d.mac_field >= nf || !*sp.fields[d.mac_field]->mac_ok)
      return fail("the MAC's field has no MAC field facts");
    if (sp.target_bits.empty()) return fail("a MAC with no opaque function");
  }
  // Every odd field's entry names its linear reading
  // (FieldRegistry.OddFieldsReadLinear); a field-form mod_q (odd
  // characteristic, mod.h) in a field without one is the registry's bug.
  for (size_t f : d.field_form_fields)
    if (f >= nf || !*sp.fields[f]->read_linear)
      return fail("internal compiler error (please report): the field-form mod_q's field " +
                  std::string(f < nf ? sp.fields[f]->name : "(none)") +
                  " has no linear reading in compiler/field_registry.h (read_linear); the "
                  "program itself is not rejected by this");
  for (size_t dom : d.circuit_domains)
    if (dom >= d.domain_data.size()) return fail("a circuit outside the domains");
  if (d.circuit_names.size() != d.circuit_domains.size())
    return fail("a circuit with no name");
  std::sort(sp.modules.begin(), sp.modules.end());
  sp.modules.erase(std::unique(sp.modules.begin(), sp.modules.end()), sp.modules.end());
  sp.ok = true;
  return sp;
}

// The packing descriptors. Field F's evaluation domain size `q`
// in its Lean packing facts (`FieldInterp.Packing.q`), as the Lean term
// FieldPackings writes it; P-256's as its numeral, since the field table
// imports no field's module.
inline std::string field_packing_q(const std::string &name) {
  static const std::pair<const char *, const char *> qs[] = {
      {"GF(2^128)", "2 ^ 2 ^ 4"},  {"GF(2^256)", "2 ^ 2 ^ 4"}, {"F_q^9", "12289"},
      {"F_q^20", "12289"},         {"F_q^6", "8380417"},       {"F_q^11", "8380417"},
      {"Goldilocks^2", "2 ^ 32"}, {"Goldilocks^4", "2 ^ 32"},  {"F_p256",
       "115792089210356248762697446949407573530086143415290314195533631308867097853951"}};
  for (const auto &[n, q] : qs)
    if (name == n) return q;
  return "0";
}

// Field F's packing descriptor (Lean `PackingDesc`) at its queries
// (packing_queries_of): the field's degree and `q`, each queried edge with
// whether the field's packing facts realize it at its shape
// (field_registry.h's field_edge_shape, Lean `FieldKey.shapeB`) and its mask
// cells, each edge's stage bases (Lean `PackingDesc.bases`, which the
// program's check module checks: `FieldTable.edgeBasesB`),
// each queried node name with the degree its tree gives it, each batch's
// (width, degree) with a skip domain, and the bit sumcheck's nodes (every
// library field has them). These are the answers the domain's checks need;
// Lean checks the field's packing facts equal to the descriptor at its keys
// (`GordieHowe.RuntimeInputs.PackingsOk`, from `PackingsShapeOk` and the
// bases' check). Its continuation lines start at
// INDENT and two spaces.
inline std::string packing_desc_text(const ProofModuleData &d, const SystemPlan &sp, size_t f,
                                     const std::string &indent = "") {
  static const ProofModuleData::PackingQueries none;
  const ProofModuleData::PackingQueries &q =
      f < d.packing_queries.size() ? d.packing_queries[f] : none;
  auto mode = [](const std::string &e) {
    return e.substr(e.rfind(':') + 1) == "s" ? ".squaringChain" : ".subfieldMasks";
  };
  const bool char2 = d.fields[f].characteristic == "2";
  std::string edges, nodes, skips, masks, bases;
  auto list = [](const std::vector<std::string> &v) {
    std::string out;
    for (const std::string &x : v) out += (out.empty() ? "" : ", ") + x;
    return "[" + out + "]";
  };
  for (const auto &[e, bs] : q.bases) {
    const size_t a = e.find(':'), b = e.find(':', a + 1);
    bases += std::string(bases.empty() ? "" : ", ") + "(" + e.substr(0, a) + ", " +
             e.substr(a + 1, b - a - 1) + ", " + mode(e) + ", " + list(bs.first) + ", " +
             list(bs.second) + ")";
  }
  for (const std::string &e : q.edges) {
    const size_t a = e.find(':'), b = e.find(':', a + 1);
    edges += std::string(edges.empty() ? "" : ", ") + "(" + e.substr(0, a) + ", " +
             e.substr(a + 1, b - a - 1) + ", " + mode(e) + ", " +
             (field_edge_shape(*sp.fields[f], char2, d.fields[f].degree, e) ? "true"
                                                                             : "false") +
             ")";
    const auto [npre, nown] = field_mask_nums(*sp.fields[f], char2, d.fields[f].degree, e);
    masks += std::string(masks.empty() ? "" : ", ") + "(" + e.substr(0, a) + ", " +
             e.substr(a + 1, b - a - 1) + ", " + mode(e) + ", " + std::to_string(npre) +
             ", " + std::to_string(nown) + ")";
  }
  for (const auto &[n, deg] : q.nodes)
    nodes += std::string(nodes.empty() ? "" : ", ") + "(" + plan_export_internal::str(n) +
             ", some " + std::to_string(deg) + ")";
  for (const auto &[w, D] : q.skips)
    skips += std::string(skips.empty() ? "" : ", ") + "(" + std::to_string(w) + ", " +
             std::to_string(D) + ", true)";
  const std::string nl = "\n" + indent + "  ";
  return "{ n := " + std::to_string(d.fields[f].degree) + ", q := " +
         field_packing_q(d.fields[f].name) + "," + nl + "edges := [" + edges + "]," + nl +
         "nodeDegs := [" + nodes + "]," + nl + "skips := [" + skips + "]," + nl +
         "hasNodes := true," + nl + "masks := [" + masks + "]," + nl + "bases := [" + bases +
         "] }";
}

namespace plan_proofs_internal {

// The library modules the program's data and check modules read.
inline constexpr char kProgramDataModule[] = "GordieHoweNative.Language.ProgramData";
// The table selections' certificate type (Selections).
inline constexpr char kSelectionCheckModule[] =
    "GordieHoweNative.Language.Realizations.SelectionCheck";
inline constexpr char kConditionsModule[] = "GordieHowe.Applications.Program.Conditions";
inline constexpr char kProgramCheckModule[] = "GordieHowe.Language.ProgramCheck";
// The exported stage bases' check (`FieldTable.edgeBasesB`).
inline constexpr char kFieldEdgesModule[] = "GordieHoweNative.Language.FieldEdges";
inline constexpr char kCertifiedModule[] = "GordieHowe.Applications.Program.Runtime";

// The source trees of the check modules (the library GordieHoweCheck, whose
// source directory scripts/cert_mode.sh switches): one compiled run, or
// leaves and their composition for the kernel.
inline constexpr char kNativeCheckRoot[] = "Check/Native";
inline constexpr char kKernelCheckRoot[] = "Check/Kernel";

// A natural list `[a, b, c]`.
inline std::string nat_list(const std::vector<size_t> &xs) {
  std::string o = "[";
  for (size_t i = 0; i < xs.size(); ++i) o += (i ? ", " : "") + std::to_string(xs[i]);
  return o + "]";
}

// The circuits' GKR modules below the export (`GKR.<circuit>`), in circuit
// order, and the distinct ones.
inline std::vector<std::string> circuit_modules(const ProofModuleData &d) {
  std::vector<std::string> out;
  for (const std::string &c : d.circuit_names) out.push_back("GKR." + c);
  return out;
}

inline std::vector<std::string> distinct(std::vector<std::string> xs) {
  std::vector<std::string> out;
  for (const std::string &x : xs)
    if (std::find(out.begin(), out.end(), x) == out.end()) out.push_back(x);
  return out;
}

// The module text of a program's data or check module: the header (no
// heartbeat or recursion-depth options), the namespace NS opened at OPENS,
// the BODY.
// The modules that may evaluate the sealed program and plan: the kernel check's
// leaves, which decide the program's check parts (19 per program, 608 over the
// 32 programs), and the pending conditions (Pending.Small, Pending.Model, 64),
// which decide the tableaus, field table, packings and the interpretation's
// model. Each imports the program and plan modules with `import all`, and the
// shapes leaf also the source programs of its embedding claims. The GKR
// certificate checks (emit_export.h) import the program the same way: each
// check entry E<k>, its leaves E<k>/P<j> and the Circuit module, 2254 modules
// over the 20 programs with GKR certificates. Every other module reads them
// through checked facts.
inline std::string with_import_all(std::string text, const std::vector<std::string> &mods) {
  std::string lines;
  for (const std::string &m : mods) lines += "import all " + m + "\n";
  const std::string at = "\n@[expose] public section";
  const size_t i = text.find(at);
  if (i == std::string::npos) throw std::runtime_error("import all: no public section");
  return text.insert(i + 1, lines);
}

inline std::string data_module_text(const ExportMeta &m, const std::vector<std::string> &imports,
                                    const std::string &title, const std::string &doc,
                                    const std::string &ns, const std::string &opens,
                                    const std::string &body) {
  return header(m, imports, title, {}, doc, false) + "namespace " + ns + "\n\n" +
         (opens.empty() ? "" : "open " + opens + "\n\n") + body + "end " + ns + "\n";
}

}  // namespace plan_proofs_internal

// The configuration's inputs to its figures (its choices; the Lean computes
// the figures from the program's data and these): the Chernoff exponent of
// the loads, the exponent `error_exp` of the round errors' dyadic bounds,
// per domain (by name) the largest array, the largest challenge read, the
// reads besides its first combination and whether its first packing
// stage's and Ligero's linear test's extended streams are granted, the
// point `z_num / z_den` at which the loads' Chernoff test is evaluated
// (`z^bytes < 2` for every load's bytes per draw), and whether a
// configuration reads the figures (its certified program is
// `GordieHowe.Certified`; otherwise the program's check certifies the
// figures and its certified program stays `GordieHowe.CertifiedCore`).
// They are design choices of the configuration; Lean checks that they pass.
struct FigureInputs {
  struct Domain {
    const char *name;
    size_t max_array, max_read, rest_read;
    bool grant_stage = false;
  };
  const char *config;
  size_t chernoff;
  size_t error_exp;
  std::vector<Domain> domains;
  uint64_t z_num = 65, z_den = 64;
  bool configuration = true;
};

// The figures' inputs of the configuration CONFIG (`<config>-<profile>`),
// or null when it states no figures.
inline const FigureInputs *figure_inputs(const std::string &config) {
  static const FigureInputs entries[] = {
      {"falcon-emulated-narrow", 3730, 140,
       {{"H", 16, 563, 563}, {"A", 3, 1158, 1158}}},
      {"falcon-emulated-wide", 2650, 260,
       {{"H", 16, 553, 553}, {"A", 4, 1286, 1286}}},
      {"falcon-native-narrow", 2780, 140,
       {{"H", 1024, 1250, 1250}, {"A", 1024, 2250, 2250}}},
      {"falcon-native-wide", 1870, 260,
       {{"H", 1024, 1250, 1250}, {"A", 1024, 2950, 200, true}}},
      {"falcon-ring-carrier-narrow", 4160, 140, {{"A", 1024, 600, 600}}},
      {"falcon-ring-carrier-wide", 3700, 260, {{"A", 1024, 600, 600}}},
      {"falcon-ring-native-narrow", 3600, 140, {{"A", 1024, 1250, 1250}}},
      {"falcon-ring-native-wide", 4260, 260,
       {{"A", 1024, 1250, 200, true}}},
      {"mldsa-emulated-narrow", 2780, 140,
       {{"A", 1024, 2400, 2400}, {"H", 1024, 1250, 1250}}},
      {"mldsa-emulated-wide", 940, 260,
       {{"A", 1024, 2400, 2400}, {"H", 1024, 1250, 1250}}},
      {"mldsa-native-narrow", 2800, 140,
       {{"A", 1024, 2200, 2200}, {"H", 1024, 1250, 1250}}},
      {"mldsa-native-wide", 990, 260,
       {{"A", 1024, 2400, 2400}, {"H", 1024, 1250, 1250}}},
      {"mldsa-ring-carrier-narrow", 2780, 140,
       {{"A", 1024, 2400, 2400}, {"H", 1024, 1250, 1250}}},
      {"mldsa-ring-carrier-wide", 940, 260,
       {{"A", 1024, 2400, 2400}, {"H", 1024, 1250, 1250}}},
      {"mldsa-ring-native-narrow", 2800, 140,
       {{"A", 1024, 2200, 2200}, {"H", 1024, 1250, 1250}}},
      {"mldsa-ring-native-wide", 990, 260,
       {{"A", 1024, 2400, 2400}, {"H", 1024, 1250, 1250}}},
      // ML-DSA-44 emulated at V2 (the shipped profile and the quantum-sized
      // one). Domain A's rest reads are at most 2120 elements at v2: under
      // the evaluation test the first round's reader reads 9 bytes per draw,
      // and (2 Lr, 9) passes `2^-2780` up to 4241 draws. At v2q the root's
      // stage load (2323 Goldilocks^4 elements, (9292, 8)) fails at 2780
      // (limit 4818) and passes at the wide sets' 940 (limit 9619).
      {"mldsa-emulated-v2", 2780, 140,
       {{"A", 1024, 2400, 2048}, {"H", 1024, 1250, 1250}}},
      {"mldsa-emulated-v2q", 940, 260,
       {{"A", 1024, 2400, 2048}, {"H", 1024, 1250, 1250}}},
      // Falcon-512 emulated at the shipped V2 profile, at the narrow sets'
      // Chernoff exponent. Domain H's reads grow past the narrow sets' 563
      // (its rest reads need 799, and pass 2^-3730 at 800); domain A's
      // claims need its largest read at 1158, and its rest reads are at
      // most 1024 elements, since at 1158 its rest load (Goldilocks^2)
      // fails 2^-3730.
      {"falcon-emulated-v2", 3730, 140,
       {{"H", 16, 800, 800}, {"A", 3, 1158, 1024}}},
      // Falcon-512 emulated at the quantum-sized V2 profile, at the wide
      // sets' Chernoff exponent. Domain H's reads grow past the wide sets'
      // 553 (its claims and rest reads fail at 553 and pass at 700); domain
      // A's rest reads are at most 1024 elements, since at 1250 its rest
      // load (Goldilocks^4) fails 2^-2650.
      {"falcon-emulated-v2q", 2650, 260,
       {{"H", 16, 700, 700}, {"A", 4, 1286, 1024}}},
      // The private rings at V2 and V2Q (64 members): their published
      // siblings' choices (v2 the narrow ones, v2q the wide ones) but for
      // domain A's rest reads, whose load fails the siblings' Chernoff
      // exponents at the siblings' 2200-2400 (ML-DSA) and 600-1250
      // (Falcon) rest reads. The rows take 1024 (ML-DSA; the rest reads
      // need at least 800) and 512 (Falcon; at least 350). The Falcon-512
      // native ring at V2Q keeps its 200 rest reads with the stage grant,
      // which pass up to 2^-4070 (the sibling's 2^-4260 fails). Each row
      // passes the Lean program check. A configuration reads the ML-DSA-44
      // rings' and the Falcon-512 rings' figures.
      {"falcon-ring-carrier-v2", 4160, 140, {{"A", 1024, 600, 512}}},
      {"falcon-ring-carrier-v2q", 3700, 260, {{"A", 1024, 600, 512}}},
      {"falcon-ring-native-v2", 3600, 140, {{"A", 1024, 1250, 512}}},
      {"falcon-ring-native-v2q", 4070, 260, {{"A", 1024, 1250, 200, true}}},
      {"mldsa-ring-carrier-v2", 2780, 140,
       {{"A", 1024, 2400, 1024}, {"H", 1024, 1250, 1250}}},
      {"mldsa-ring-carrier-v2q", 940, 260,
       {{"A", 1024, 2400, 1024}, {"H", 1024, 1250, 1250}}},
      {"mldsa-ring-native-v2", 2800, 140,
       {{"A", 1024, 2200, 1024}, {"H", 1024, 1250, 1250}}},
      {"mldsa-ring-native-v2q", 990, 260,
       {{"A", 1024, 2400, 1024}, {"H", 1024, 1250, 1250}}},
      // The ECDSA mDL: its range challenges draw 64 bytes per value
      // (P-256's 32-byte reader, twice), past `(65/64)^64 < 2`. At
      // `z = 93/92`, the largest `1 + 1/m` with `z^64 < 2`, its loads pass
      // up to `2^-2896` (domain H's reads bind). No configuration reads its
      // figures yet.
      {"mdoc-narrow", 2890, 140, {{"H", 16, 597, 597}, {"A", 1, 214, 214}},
       93, 92, false},
  };
  for (const FigureInputs &e : entries)
    if (config == e.config) return &e;
  return nullptr;
}

// The figures' inputs of the export META: its configuration's
// (figure_inputs(`<config>-<profile>`)), or null when it states no figures
// (ExportMeta::figures).
inline const FigureInputs *figure_inputs(const ExportMeta &meta) {
  return meta.figures ? figure_inputs(plan_proofs_internal::config(meta)) : nullptr;
}

// The configuration's grants (figure_inputs): each domain's grant to its
// first packing stage's and to Ligero's linear test's extended stream, four
// times the bytes of the plan's stream point's rows (0: none).
struct FigureGrants {
  std::vector<size_t> stage, linear;
};

inline FigureGrants figure_grants(const ProofModuleData &d, const SystemPlan &sp,
                                  const FigureInputs &in) {
  const size_t nd = d.domain_data.size();
  FigureGrants g;
  g.stage.assign(nd, 0);
  g.linear.assign(nd, 0);
  for (size_t i = 0; i < nd; ++i) {
    const FigureInputs::Domain *x = nullptr;
    for (const auto &y : in.domains)
      if (d.domain_data[i].name == y.name) x = &y;
    if (x == nullptr) continue;
    const size_t fb = sp.fields[d.domain_data[i].field]->bytes;
    if (x->grant_stage) g.stage[i] = 4 * d.domain_data[i].stage_rows * fb;
    // The constraint point's grant, at every domain: the verifier's
    // (DomainPlan::constraint_grant).
    g.linear[i] = d.domain_data[i].constraint_grant;
  }
  return g;
}

// The figure choices of the export D, whose configuration states figures
// (figure_inputs): the Chernoff exponent, the round errors' exponent and the
// Chernoff point; per domain, in the export's order, the largest array, the
// largest challenge read, the reads besides the first combination and the
// stream grants (FigureGrants); and the source errors, one entry per
// challenge of the program in index order: a source challenge's plan degree
// bound over its field's size (a redraw's 0: source_challenges_of), every
// other challenge's (0, 1). The Lean computes the figures from the program's
// data and these.
struct FigureChoices {
  size_t chernoff = 0, error_exp = 0;
  uint64_t z_num = 0, z_den = 0;
  std::vector<size_t> max_array, max_read, rest_read;
  FigureGrants grants;
  // (numerator, the field size's text `p ^ d`).
  std::vector<std::pair<std::string, std::string>> source_errors;
};

inline FigureChoices figure_choices(const ProofModuleData &d, const SystemPlan &sp) {
  using plan_proofs_internal::config;
  const FigureInputs *in = figure_inputs(d.meta);
  const ExportMeta &m = d.meta;
  const size_t nd = d.domain_data.size();
  if (in == nullptr) throw std::runtime_error("figures: no inputs for " + config(m));
  if (in->domains.size() != nd)
    throw std::runtime_error("figures: the inputs of " + config(m) + " name " +
                             std::to_string(in->domains.size()) + " domains, the export " +
                             std::to_string(nd));
  for (const auto *f : sp.fields)
    if (f->codec == nullptr)
      throw std::runtime_error("figures: a field of " + config(m) + " has no codec");
  FigureChoices c;
  c.chernoff = in->chernoff;
  c.error_exp = in->error_exp;
  c.z_num = in->z_num;
  c.z_den = in->z_den;
  for (const auto &dm : d.domain_data) {
    const FigureInputs::Domain *x = nullptr;
    for (const auto &y : in->domains)
      if (dm.name == y.name) x = &y;
    if (x == nullptr)
      throw std::runtime_error("figures: no inputs for domain " + dm.name + " of " + config(m));
    c.max_array.push_back(x->max_array);
    c.max_read.push_back(x->max_read);
    c.rest_read.push_back(x->rest_read);
  }
  c.grants = figure_grants(d, sp, *in);
  c.source_errors.assign(d.challenges, {"0", "1"});
  for (const auto &x : d.source_challenges) {
    if (x.index >= d.challenges)
      throw std::runtime_error("figures: the source challenge " + std::to_string(x.index) +
                               " of " + config(m) + " is past the program's challenges");
    c.source_errors[x.index] = {
        x.degree, d.fields.at(x.field).characteristic + " ^ " +
                      std::to_string(d.fields.at(x.field).degree)};
  }
  return c;
}

// The module Choices of the export D, whose configuration states figures
// (figure_inputs): its figure choices (figure_choices) as
// `GordieHowe.FigureChoices`, every field printed, one grant entry per
// domain (`{}` where none) and one source error per challenge. The Lean
// prints the figures from the program's data and these (the printer,
// scripts/print_figures.sh) into the module Figures.
inline ProofModule choices_module(const ProofModuleData &d, const SystemPlan &sp) {
  using plan_proofs_internal::config;
  using plan_proofs_internal::theorem;
  const ExportMeta &m = d.meta;
  const FigureChoices c = figure_choices(d, sp);
  const size_t nd = d.domain_data.size();
  const std::string root = "GordieHowe.Generated." + lean_name(m);
  auto num = [](uint64_t x) { return std::to_string(x); };
  std::string grants = "[";
  for (size_t i = 0; i < nd; ++i) {
    std::vector<std::string> f;
    if (c.grants.stage[i] != 0)
      f.push_back("stage := fun i => if i = 0 then " + num(c.grants.stage[i]) + " else 0");
    if (c.grants.linear[i] != 0) f.push_back("linear := " + num(c.grants.linear[i]));
    std::string e = "{}";
    if (!f.empty()) {
      e = "{ ";
      for (size_t k = 0; k < f.size(); ++k) e += (k == 0 ? "" : ", ") + f[k];
      e += " }";
    }
    grants += (i ? ", " : "") + e;
  }
  grants += "]";
  std::string src = "[";
  for (size_t j = 0; j < c.source_errors.size(); ++j)
    src += (j ? ", " : "") + std::string("(") + c.source_errors[j].first + ", " +
           c.source_errors[j].second + ")";
  src += "]";
  const std::string doc =
      "The figure choices of the program: the Chernoff exponent `" + num(c.chernoff) +
      "` at `z = " + num(c.z_num) + " / " + num(c.z_den) + "`, the round errors' exponent `" +
      num(c.error_exp) + "`, each domain's largest array, largest challenge read, reads besides "
      "its first combination and stream grants, and each challenge's source error.";
  const std::string body = theorem(
      "**The figure choices.**",
      "abbrev choices : GordieHowe.FigureChoices :=\n  { errorExp := " + num(c.error_exp) +
          ", chernoff := " + num(c.chernoff) + ", zNum := " + num(c.z_num) +
          ", zDen := " + num(c.z_den) + ",\n    maxArray := " +
          plan_proofs_internal::nat_list(c.max_array) +
          ", maxRead := " + plan_proofs_internal::nat_list(c.max_read) +
          ",\n    restRead := " + plan_proofs_internal::nat_list(c.rest_read) +
          ", grants := " + grants + ",\n    sourceErrors := " + src + " }");
  const std::string title = "# The figure choices of `" + config(m) + "`";
  return {"Choices", title,
          plan_proofs_internal::data_module_text(
              m, {plan_proofs_internal::kProgramDataModule}, title, doc, root,
              "RealizedProgram", body)};
}


// Whether the export states figures (figure_inputs): its data carries them
// and its check (`programOkB true`) requires them present and checked;
// otherwise its check requires them absent (`programOkB false`).
inline bool has_figures(const ProofModuleData &d) {
  return figure_inputs(d.meta) != nullptr;
}

// Whether the library builds the export's honest strategy and a
// configuration reads its figures (figure_inputs, `configuration`): its
// certified program is `GordieHowe.Certified` at its program conditions;
// otherwise `GordieHowe.CertifiedCore` at its core conditions.
inline bool certified_program(const ProofModuleData &d) {
  const FigureInputs *in = figure_inputs(d.meta);
  return in != nullptr && in->configuration;
}

// The name of the export's check module, `GordieHoweCheck.<lean_name>`, or
// of its leaf LEAF below it.
inline std::string check_module_name(const ExportMeta &m, const std::string &leaf = "") {
  return "GordieHoweCheck." + lean_name(m) + (leaf.empty() ? "" : "." + leaf);
}

// The parts of `GordieHowe.ProgramData.programOkB` (GordieHowe/Language/
// ProgramCheck.lean): each kernel leaf's module, its theorem and its part.
struct CheckPart {
  const char *leaf, *name, *part, *doc;
};

inline const std::vector<CheckPart> &check_parts() {
  static const std::vector<CheckPart> parts = {
      {"WellFormed", "wellFormedOk", "wellFormedB", "Well-formedness"},
      {"Order", "orderOk", "orderB", "The challenge order"},
      {"Pads", "padsOk", "padsB", "The pad order"},
      {"ExprAnn", "exprAnnOk", "exprAnnB", "The expression annotations"},
      {"Derivs", "derivsOk", "derivsB", "The derivations of the realization"},
      {"Cells", "cellsOk", "cellsB", "The cells checks"},
      {"Source", "sourceOk", "sourceB", "The source part's checks"},
      {"AssignmentReads", "assignmentReadsOk", "assignmentReadsB", "The exact assignment-read rows"},
      {"Locality", "localityOk", "localityB", "Locality"},
      {"Fields", "fieldsOk", "fieldsB", "Every domain's checks at its packing descriptor"},
      {"Tableaus", "tableausFitOk", "tableausB",
       "Every domain's tableau fits its field and the plan"},
      {"Selections", "selectionsOk", "selectionsPartB", "The table selections"},
      {"Completion", "completionOk", "completionPartB", "The completion certificate"},
      {"Roles", "rolesOk", "rolesB", "The honest roles"},
      {"NoFieldForm", "noFieldFormOk", "noFieldFormB", "No field-form predicates"},
      {"Shapes", "shapesOk", "shapesB", "The shapes"},
      {"Figures", "figuresPartOk", "figuresPartB", "The figures"},
      {"SourceRoles", "sourceRolesOk", "sourceRolesB", "The source-role contract"},
      {"GKR", "gkrOk", "gkrPartB", "Every circuit certificate"},
      {"OpaqueSet", "opaqueSetOk", "opaqueSetB",
       "The field table's opaque-function set is the program's"},
  };
  return parts;
}

// The module Params of the export D, when every domain has opening
// parameters (opening_params; otherwise nullopt): the parameters record the Lean's checks read in place of the plan (Lean
// `GordieHowe.ProofParams`): the hash, the opaque-function set, and per
// domain, in the program's order, the packing tree's edges and the opening
// test's parameters (a library tableau's key, a tableau with the compiler's
// Johnson line certificate, or the evaluation test's numbers). It states
// the description format (lean_format_line) after its import.
inline std::optional<ProofModule> params_module(const ProofModuleData &d) {
  const ExportMeta &m = d.meta;
  const std::string cfg = plan_proofs_internal::config(m);
  const std::string ns = "GordieHowe.Generated." + lean_name(m) + ".Params";
  std::string names, doms;
  const size_t nd = d.domain_data.size();
  for (size_t i = 0; i < nd; ++i) {
    names += (i == 0 ? "" : nd <= 2 ? " and " : ", ") + std::string("`") +
             d.domain_data[i].name + "`";
    const std::string opening = opening_params(d.domain_data[i]);
    if (opening.empty()) return std::nullopt;
    std::string edges;
    for (const std::string &e : d.domain_data[i].packing) edges += (edges.empty() ? "" : ", ") + e;
    doms += std::string(i ? ",\n" : "") + "      { packing := [" + edges +
            "],\n        opening := " + opening + " }";
  }
  const std::string title = "# The parameters of `" + cfg + "`";
  std::string o = kLeanLicenseHeader;
  o += "module\n\npublic import GordieHoweNative.Language.ProofParams\n\n";
  o += lean_format_line();
  o += "@[expose] public section\n\n/-!\n" + title + "\n\n";
  o += "Generated by `lib/gordiehowe/compiler/plan_proofs.h` from the compiled system; do not "
       "edit.\n\n";
  o += "- C++ commit: `" + m.cpp_commit + "`\n- bench run: `" + m.run_id + "`\n\n";
  o += "The hash, the opaque-function set, and for each domain of the program, in the "
       "program's order,\nthe packing tree's edges and the opening test's parameters. The "
       "domains: " + names + ".\n-/\n\n";
  o += "namespace " + ns + "\n\n";
  o += "/-- The parameters of `" + cfg + "`. Sealed: importers see the name, not the body; only "
       "the modules that check the parameters import it with `import all`. -/\n"
       "@[no_expose, irreducible] def params : GordieHowe.ProofParams :=\n  { hash := " +
       plan_export_internal::str(d.hash) + ",\n    opaqueSet := ." +
       opaque_set(d.opaque_args, frontend_of(d.meta.config), d.fields.size()) +
       ",\n    domains := [\n" + doms + "] }\n\nend " + ns + "\n";
  return ProofModule{"Params", title, o};
}

// The modules of the program's data and its check (the library core,
// GordieHowe/Applications/Program), when the library has the export's
// fields and tableaus (SP):
//   FieldTable  the interpretation's descriptor, each domain's field and
//               each circuit's domain (`GordieHowe.FieldTable`);
//   Tableau     each domain's tableau descriptor (`GordieHowe.TableauDesc`);
//   Choices     the figure choices (`GordieHowe.FigureChoices`), for a
//               configuration with figure inputs (has_figures); the module
//               Figures, the figures' numerals, is printed by the Lean from
//               the program's data and these (scripts/print_figures.sh);
//   Data        the program's data (`GordieHowe.ProgramData`), a constructor
//               literal of the program's named constants;
//   GordieHoweCheck.<P>  the program passes its check (`programOk`): one
//               compiled run (Check/Native), or one leaf module per part and
//               their composition (Check/Kernel);
//   Pending.*   the conditions proved outside the program's check;
//   Completion  the honest roles and the absence of field-form `mod_q`s;
//   Core        the core conditions (`GordieHowe.CoreConditions`);
//   Certified   the certified program (`GordieHowe.Certified`, or
//               `GordieHowe.CertifiedCore` with no figures) and its proof
//               system.
// A system of the V2 format (SP.v2) gets the modules of a system of the
// published format, in the same text.
inline std::vector<ProofModule> program_data_modules(const ProofModuleData &d,
                                                     const SystemPlan &sp) {
  using plan_proofs_internal::and_list;
  using plan_proofs_internal::config;
  using plan_proofs_internal::data_module_text;
  using plan_proofs_internal::kCheckModule;
  using plan_proofs_internal::kConditionsModule;
  using plan_proofs_internal::kProgramDataModule;
  using plan_proofs_internal::kSelectionCheckModule;
  using plan_proofs_internal::theorem;
  const ExportMeta &m = d.meta;
  const std::string root = "GordieHowe.Generated." + lean_name(m);
  const std::string cfg = config(m);
  const size_t nd = d.domain_data.size(), nc = d.circuit_domains.size();
  // The certified program's templates (Completion and the full Certified)
  // at either format; the figure choices are any configuration's with
  // figure inputs.
  const bool full = certified_program(d) && !d.linked;
  const bool figs = has_figures(d);
  const std::string figs_arg = figs ? "true" : "false";
  const bool shapes = !d.shape_facts.empty();
  // The program has no field-form `mod_q` (proof_module_data's walk of the
  // predicates; the kernel leaf NoFieldForm checks it again) and the honest
  // strategy reads it.
  const bool no_field_form = full && !d.field_form;
  auto num = [](size_t x) { return std::to_string(x); };
  auto mod = [&](const std::string &leaf) { return lean_module_name(m, leaf); };
  auto b = [](bool x) { return std::string(x ? "true" : "false"); };
  const std::string opens = "GordieHowe RealizedProgram";
  const std::string pending_doc =
      "A condition proved separately from `GordieHowe.ProgramData.programOkB`. "
      "Model conditions remain kernel-only; other pending conditions are separate parts "
      "until their integration into the program check.";
  std::vector<ProofModule> out;
  std::vector<std::string> fdesc, ddesc, cdesc;
  for (size_t f = 0; f < sp.fields.size(); ++f)
    fdesc.push_back("field `" + num(f) + "` " + sp.fields[f]->title);
  for (size_t i = 0; i < nd; ++i)
    ddesc.push_back("`" + d.domain_data[i].name + "` over field `" +
                    num(d.domain_data[i].field) + "`");
  for (size_t c = 0; c < nc; ++c)
    cdesc.push_back("circuit `" + num(c) + "` in domain `" +
                    d.domain_data[d.circuit_domains[c]].name + "`");
  // FieldTable.
  {
    std::vector<size_t> fields;
    for (const auto &dm : d.domain_data) fields.push_back(dm.field);
    const std::string title = "# The field table of `" + cfg + "`";
    // Each field's packing descriptor, by field identifier (`{}` for a
    // field no domain has).
    std::string plist;
    for (size_t f = 0; f < sp.fields.size(); ++f) {
      bool used = false;
      for (const auto &dm : d.domain_data) used = used || dm.field == f;
      plist += std::string(f ? ",\n      " : "\n      ") +
               (used ? packing_desc_text(d, sp, f, "      ") : std::string("{}"));
    }
    const std::string doc =
        "The interpretation's descriptor (" + and_list(fdesc) +
        (sp.fields.size() > 1 ? ", the last one also at every other identifier" : "") +
        ", the opaque functions `" + sp.opaque + "`), the domains " + and_list(ddesc) +
        (nc == 0 ? ", no circuit" : ", " + and_list(cdesc)) + "; " +
        (no_field_form ? "no field-form `mod_q`" : "field-form `mod_q`s not excluded") + ".";
    out.push_back(
        {"FieldTable", title,
         data_module_text(
             m, {kProgramDataModule}, title, doc, root, "",
             theorem("**The field table of the program.**",
                     "abbrev fieldTable : GordieHowe.FieldTable :=\n  { interp := " +
                         sp.interp_desc + ", domainFields := " +
                         plan_proofs_internal::nat_list(fields) + ",\n    circuitDomains := " +
                         plan_proofs_internal::nat_list(d.circuit_domains) +
                         ",\n    packing := [" + plist + "],\n    noFieldForm := " +
                         b(no_field_form) + " }"))});
  }
  // Selections.
  if (!d.selections.empty()) {
    const std::string title = "# The table selections of `" + cfg + "`";
    const std::string doc =
        "Each public-table row selection's certificate (`GordieHowe.RealizedProgram.SelCert`, "
        "`lib/gordiehowe/lib/table.h`'s `select_row`): its fingerprint predicate and the "
        "gadget's identifiers and row map, which the program check confirms "
        "(`GordieHowe.RealizedProgram.selectionsB`). Data, not trusted.";
    std::string list;
    for (size_t i = 0; i < d.selections.size(); ++i)
      list += (i == 0 ? "\n  [" : ",\n    ") + d.selections[i];
    out.push_back({"Selections", title,
                   data_module_text(m, {kSelectionCheckModule}, title, doc, root, "",
                                    theorem("**The table selections' certificates.**",
                                            "abbrev selections : List "
                                            "GordieHowe.RealizedProgram.SelCert :=" +
                                                list + "]"))});
  }
  // Figures.
  if (figs) out.push_back(choices_module(d, sp));
  // Data.
  const std::vector<std::string> circuits = plan_proofs_internal::circuit_modules(d);
  const std::vector<std::string> gkr = plan_proofs_internal::distinct(circuits);
  std::vector<std::string> data_imports = {mod("Program"), mod("Params"), mod("Structure"),
                                           mod("Cert"), mod("Derivs"), mod("Honest.Nodes")};
  for (const std::string &g : gkr) data_imports.push_back(mod(g));
  data_imports.push_back(mod("FieldTable"));
  if (figs) {
    data_imports.push_back(mod("Choices"));
    data_imports.push_back(mod("Figures"));
  }
  if (shapes) data_imports.push_back(mod("Shapes"));
  if (!d.source_roles.empty()) data_imports.push_back(mod("SourceRoles"));
  if (!d.selections.empty()) data_imports.push_back(mod("Selections"));
  {
    std::string cl = "[";
    for (size_t c = 0; c < nc; ++c) cl += (c ? ", " : "") + circuits[c] + ".cert";
    cl += "]";
    const std::string title = "# The data of `" + cfg + "`";
    const std::string doc =
        "`data`: the program's `GordieHowe.ProgramData`, a constructor literal of the "
        "program's named constants: its computational inputs (`runtimeInputs`: the program, the "
        "parameters, the field\ntable and the figures" +
        std::string(figs ? " (the choices and the figures the Lean prints from them)"
                         : " (none: the configuration states none)") +
        "; `completionInputs`: the structure records and the completion certificate), the "
        "hints, " +
        std::string(nc == 0 ? "no GKR certificate" : "the GKR certificates") + " and the shapes.";
    std::string body = theorem(
        "**The computational inputs** of the proof system and the certified data.",
        "abbrev runtimeInputs : GordieHowe.RuntimeInputs :=\n"
        "  { program := Program.program, params := Params.params, fieldTable := fieldTable,\n"
        "    figures := " +
            std::string(figs ? "some { choices := choices, figures := figures }" : "none") +
            " }");
    body += theorem(
        "**The computational inputs of the honest strategy.**",
        "abbrev completionInputs : GordieHowe.CompletionInputs :=\n"
        "  { records := Structure.records, gens := Cert.gens, cderivs := Cert.cderivs,\n"
        "    nodes := Honest.nodes }");
    body += theorem(
        "**The hints**, which only the check reads.",
        "abbrev hints : GordieHowe.Hints :=\n"
        "  { exprAnn := Cert.exprAnn, derivs := Derivs.derivations,\n"
        "    assignmentReads := Cert.assignmentReads }");
    body += theorem(
        "**The data of the program.** It has no compiled code: the GKR certificates have "
        "compiled code only through their readers, which the check (`programOk`) reads at the "
        "unfolded data.",
        "noncomputable abbrev data : GordieHowe.ProgramData :=\n"
        "  { inputs := runtimeInputs, completion := completionInputs, hints := hints,\n"
        "    circuits := " + cl + ",\n    shapes := " +
            (shapes ? "Shapes.shapes" : "[]") + ",\n    sourceRoles := " +
            (d.source_roles.empty() ? "none" : "some SourceRoles.roles") +
            (d.selections.empty() ? "" : ",\n    selections := selections") + " }");
    out.push_back({"Data", title,
                   data_module_text(m, data_imports, title, doc, root, "", body)});
  }
  // The check: native, then the kernel's leaves and composition.
  const std::string check = check_module_name(m);
  {
    std::vector<std::string> imports = data_imports;
    imports.push_back(mod("Data"));
    imports.push_back(plan_proofs_internal::kProgramCheckModule);
    imports.push_back(plan_proofs_internal::kFieldEdgesModule);
    imports.push_back(kCheckModule);
    const std::string title = "# The check of `" + cfg + "`";
    const std::string doc =
        "The program passes its check (`GordieHowe.ProgramData.programOkB`, figures " +
        std::string(figs ? "present" : "absent") + "), one compiled run "
        "at the unfolded data, each GKR certificate read through its reader "
        "(`gh_native_check`). The kernel source of this module states the same theorem from one "
        "leaf per part.";
    out.push_back({"", title,
                   data_module_text(
                       m, imports, title, doc, check, opens + " " + root,
                       theorem("**The program passes its check**, compiled at the unfolded data.",
                               "theorem programOk : data.programOkB " + figs_arg +
                                   " = true := by\n  delta data\n"
                               "  gh_native_check") +
                           plan_proofs_internal::edge_bases_theorem(
                               "by\n  delta data\n  gh_native_check")),
                   plan_proofs_internal::kNativeCheckRoot});
  }
  {
    std::vector<std::string> leaves;
    for (const CheckPart &p : check_parts()) {
      const std::string title = "# `" + std::string(p.name) + "` of `" + cfg + "`";
      leaves.push_back(check_module_name(m, p.leaf));
      // GKR composes its existing sliced proofs below; never decide it monolithically.
      if (std::string(p.leaf) == "GKR") continue;
      std::vector<std::string> imports = {mod("Data"), plan_proofs_internal::kProgramCheckModule};
      std::string proof = "by\n  decide +kernel";
      // The figures part states whether the program has figures.
      const std::string part =
          std::string(p.part) + (std::string(p.leaf) == "Figures" ? " " + figs_arg : "");
      if (std::string(p.leaf) == "Fields" || std::string(p.leaf) == "Locality") {
        imports.push_back(check_module_name(m, "AssignmentReads"));
        const std::string transport = std::string(p.leaf) == "Fields"
                                          ? "fieldsWithAssignmentReadsB_eq"
                                          : "localityWithAssignmentReadsB_eq";
        proof = "by\n  rw [← ProgramData." + transport + " data assignmentReadsOk]\n"
                "  decide +kernel";
      }
      // The generated programs the part evaluates, each imported with `import all`:
      // the program and its parameters, and for the shapes part the source
      // program of each embedding claim, which the claim's check reads.
      std::vector<std::string> sealed = {mod("Program"), mod("Params")};
      if (std::string(p.leaf) == "Shapes")
        for (const auto &f : d.shape_facts)
          if (!f.import_module.empty()) sealed.push_back(f.import_module);
      sealed = plan_proofs_internal::distinct(sealed);
      out.push_back(
          {p.leaf, title,
           plan_proofs_internal::with_import_all(data_module_text(
               m, imports, title,
               "One part of the check of `" + cfg + "` (`GordieHowe.ProgramData." + p.part +
                   "`), decided by the kernel in a module of its own.",
               check, opens + " " + root,
               theorem("**" + std::string(p.doc) + "** (`GordieHowe.ProgramData." + p.part +
                           "`).",
                       "theorem " + std::string(p.name) + " : data." + part +
                           " = true := " + proof)),
                           sealed),
           plan_proofs_internal::kKernelCheckRoot});
    }
    {
      // The exported stage bases' check (`FieldTable.edgeBasesB`), outside
      // `programOkB`: the packing descriptors' match (`PackingsOk.of_shape`)
      // reads it.
      const std::string title = "# The stage bases of `" + cfg + "`";
      leaves.push_back(check_module_name(m, "EdgeBases"));
      out.push_back(
          {"EdgeBases", title,
           data_module_text(m, {mod("Data"), plan_proofs_internal::kFieldEdgesModule}, title,
                            "The exported stage bases of `" + cfg +
                                "` pass their checks (`GordieHowe.FieldTable.edgeBasesB`), "
                                "decided by the kernel in a module of its own.",
                            check, opens + " " + root,
                            plan_proofs_internal::edge_bases_theorem("by\n  decide +kernel")),
           plan_proofs_internal::kKernelCheckRoot});
    }
    leaves.push_back(plan_proofs_internal::kProgramCheckModule);
    const std::string title = "# The check of `" + cfg + "`";
    const std::string doc =
        "The program passes its check (`GordieHowe.ProgramData.programOkB`, figures " +
        std::string(figs ? "present" : "absent") + "): its parts, each "
        "decided by the kernel in a leaf module, joined by `GordieHowe.and_intro` in the shape "
        "of `programOkB`. The kernel unfolds `programOkB` and its groups only.";
    out.push_back(
        {"", title,
         data_module_text(
             m, leaves, title, doc, check, opens + " " + root,
             theorem("**The program passes its check**, from its parts.",
                     "theorem programOk : data.programOkB " + figs_arg + " = true :=\n"
                     "  and_intro\n"
                     "    (and_intro\n"
                     "      (and_intro\n"
                     "        (and_intro\n"
                     "          (and_intro\n"
                     "            (and_intro\n"
                     "              (and_intro\n"
                     "                (and_intro (and_intro (and_intro wellFormedOk orderOk) padsOk)\n"
                     "                  (and_intro exprAnnOk derivsOk))\n"
                     "                (and_intro assignmentReadsOk\n"
                     "                  (and_intro\n"
                     "                    (and_intro\n"
                     "                      (and_intro (and_intro (and_intro cellsOk sourceOk) localityOk) fieldsOk)\n"
                     "                      tableausFitOk)\n"
                     "                    selectionsOk)))\n"
                     "              (and_intro (and_intro completionOk rolesOk) noFieldFormOk))\n"
                     "            shapesOk)\n"
                     "          figuresPartOk)\n"
                     "        sourceRolesOk)\n"
                     "      gkrOk)\n"
                     "    opaqueSetOk")),
         plan_proofs_internal::kKernelCheckRoot});
  }
  // Pending.Small.
  {
    const std::string title = "# Small conditions of `" + cfg + "`";
    std::string body = theorem("**The parameters check.**",
                               "theorem paramsOk : ParamsOk data.program data.params := by\n"
                               "  decide +kernel");
    body += theorem("**The field table is the program's.**",
                    "theorem fieldTableOk : data.FieldTableOk :=\n"
                    "  .of_fieldTableB (by decide +kernel)");
    body += theorem("**The packing descriptors are their keys' shape descriptors** at their "
                    "queries.",
                    "theorem packingsShapeOk : data.PackingsShapeOk := by\n  decide +kernel");
    // A linked program states no `noLinks`: it has no core conditions.
    if (!d.linked)
      body += theorem("**The program has no link in the exponent** "
                      "(`RealizedProgram.linkSites`).",
                      "theorem noLinksOk : data.program.linkSites = [] := by\n  decide +kernel");
    out.push_back({"Pending.Small", title,
                   plan_proofs_internal::with_import_all(
                       data_module_text(m, {mod("Data"), kConditionsModule}, title, pending_doc,
                                        root, opens, body),
                       {mod("Program"), mod("Params")})});
  }
  // Pending.Model.
  {
    std::vector<std::string> imports = {mod("Data"), kConditionsModule,
                                        "GordieHowe.Language.Realizations.RealizeMac",
                                        "GordieHowe.Language.Realizations.RealizeField"};
    for (const std::string &x : sp.modules) imports.push_back(x);
    const std::string mac =
        d.mac_field == SIZE_MAX
            ? "Interp.macModel_of_noTail (by decide +kernel)"
            : "Interp.macModel_of_tails (f := " + num(d.mac_field) +
                  ") (nm := \"mac.target_bits\") (by decide +kernel)\n      " +
                  sp.fields[d.mac_field]->mac_ok + " " + sp.target_bits;
    // The field-form model at the fields carrying field forms: `L.Forall` is
    // `True` at none, the field's fact at one and a conjunction at more.
    std::string ff_fact;
    for (size_t i = 0; i < d.field_form_fields.size(); ++i)
      ff_fact += std::string(i ? ", " : "") + sp.fields[d.field_form_fields[i]]->read_linear;
    if (d.field_form_fields.empty()) ff_fact = "trivial";
    if (d.field_form_fields.size() > 1) ff_fact = "⟨" + ff_fact + "⟩";
    const std::string ff = "Interp.fieldFormModel_of_fields (L := " +
                           plan_proofs_internal::nat_list(d.field_form_fields) +
                           ") (by decide +kernel)\n      " + ff_fact;
    const std::string title = "# The model of `" + cfg + "`'s interpretation";
    out.push_back(
        {"Pending.Model", title,
         plan_proofs_internal::with_import_all(data_module_text(
             m, imports, title, pending_doc, root, opens,
             theorem("**The model of the interpretation** (`Interp.Model.of_models`, the "
                     "registry's field models).",
                     "theorem model : data.interp.Model data.params data.program [] :=\n"
                     "  .of_models data.fieldTable.interp.models (by decide +kernel) "
                     "(by decide +kernel)\n    (by decide +kernel) (" + sp.opaque_bit +
                         ")\n    (" + mac + ")\n    (" + ff + ")")),
             {mod("Program"), mod("Params")})});
  }
  // The kernel GKR part, composed from the original bounded circuit proofs.
  {
    std::vector<std::string> imports = {mod("Data"), kConditionsModule, mod("Pending.Small")};
    for (const std::string &g : gkr) imports.push_back(check_module_name(m, g + ".Circuit"));
    std::string body = "theorem gkrOk : data.gkrPartB = true := by\n"
                       "  apply (ProgramData.gkrPartB_iff data).2\n  intro c hc\n"
                       "  rw [fieldTableOk.circuits_length] at hc\n";
    if (nc == 0) {
      body += "  have hl : data.fieldTable.circuitDomains.length = 0 := rfl\n  omega";
    } else {
      body += "  match c, hc with\n";
      for (size_t c = 0; c < nc; ++c)
        body += "  | " + num(c) + ", _ => exact ⟨" + circuits[c] + ".cert.circuit_ok, rfl⟩\n";
      body += "  | _ + " + num(nc) + ", h =>\n    have hl : data.fieldTable.circuitDomains.length = " +
              num(nc) + " := rfl\n    omega";
    }
    const std::string title = "# The circuits of `" + cfg + "`";
    out.push_back({"GKR", title,
                   data_module_text(m, imports, title,
                                    "The GKR part, from the original kernel circuit proofs.",
                                    check, opens + " " + root,
                                    theorem("**Every circuit's certificate checks.**", body)),
                   plan_proofs_internal::kKernelCheckRoot});
  }
  // Completion.
  if (full) {
    const std::string title = "# The honest strategy's conditions of `" + cfg + "`";
    const std::string body =
        theorem("**The honest roles**, from the program's check.",
                "theorem rolesOk : data.RolesOk data.completion :=\n"
                "  (programOk_sound data " + check + ".programOk).roles") +
        theorem("**No field-form predicates**, when the field table says so.",
                "theorem noFieldForm : data.NoFieldForm :=\n"
                "  (programOk_sound data " + check + ".programOk).noFieldForm");
    out.push_back({"Completion", title,
                   data_module_text(m, {check, kConditionsModule}, title,
                                    "Projections of the program's one check.", root, opens, body)});
  }
  // Core.
  {
    std::vector<std::string> imports = {check, kConditionsModule, mod("Pending.Small"),
                                        mod("Pending.Model")};
    std::string body = theorem("**The conditions the check gives.**",
                               "theorem checked : CheckedConditions data " + figs_arg + " :=\n"
                               "  programOk_sound data " + check + ".programOk");
    body += theorem("**The packing descriptors are the registry's packing facts** at their "
                    "queries, from their shapes and the stage bases' check.",
                    "theorem packingsOk : data.PackingsOk :=\n  .of_shape " + check +
                        ".edgeBasesOk packingsShapeOk");
    // A linked program has no core conditions: its proof system needs the
    // link's own proof, so `noLinks` fails for it.
    if (!d.linked)
      body += theorem("**The core conditions of the program.**",
                      "theorem core : CoreConditions data where\n"
                      "  wellFormed := checked.wellFormed\n  order := checked.order\n"
                      "  pads := checked.pads\n  derivable := checked.derivable\n"
                      "  cells := checked.cells\n  source := checked.source\n"
                      "  locality := checked.locality\n  noLinks := noLinksOk\n"
                      "  model := model\n"
                      "  params := paramsOk\n"
                      "  fields := .of_descs fieldTableOk checked.fieldDescs packingsOk\n"
                      "    (.of_descs packingsOk checked.tableaus)\n"
                      "  selections := checked.selections\n"
                      "  circuits := checked.circuits\n  fieldTable := fieldTableOk");
    const std::string title = "# The core conditions of `" + cfg + "`";
    out.push_back({"Core", title,
                   data_module_text(m, imports, title,
                                    d.linked
                                        ? "The conditions the check gives "
                                          "(`GordieHowe.programOk_sound`). The program is "
                                          "linked in the exponent, so it has no core "
                                          "conditions (`GordieHowe.CoreConditions.noLinks`)."
                                        : "The conditions the check gives "
                                          "(`GordieHowe.programOk_sound`) with the ones proved "
                                          "in modules of their own.",
                                    root, opens, body)});
  }
  // Certified.
  {
    std::vector<std::string> imports = {mod("Core")};
    if (full) imports.push_back(mod("Completion"));
    if (figs) imports.push_back("GordieHowe.Applications.Program.FiguresCheck");
    imports.push_back(plan_proofs_internal::kCertifiedModule);
    std::string body = theorem(
        "**The interpretation of the program**: the registry's at its field table, written out "
        "(`interp_eq`): " + and_list(fdesc) +
            (sp.fields.size() > 1 ? ", the last one also at every other identifier" : "") +
            ", the opaque functions `" + sp.opaque + "`.",
        "abbrev interp : Interp :=\n  " + sp.interp);
    body += theorem("**The interpretation is the registry's**, at reducible transparency.",
                    "theorem interp_eq : interp = data.interp := by\n  with_reducible rfl");
    body += theorem("**The proof systems of the program** (`RealizedProgram.ProofSystem`).",
                    "abbrev ProofSystems : Type 1 :=\n  Program.program.ProofSystem Params.params interp");
    std::string triples = "[";
    for (size_t c = 0; c < nc; ++c) {
      const std::string cert = circuits[c] + ".cert";
      triples += std::string(c ? ",\n    " : "") + "(" + cert + ".layered, " + cert +
                 ".width, " + cert + ".consts)";
    }
    triples += "]";
    body += theorem(
        "**The executable GKR source parts**, from the sections with compiled code.",
        "def runtimeParts : SourceParts :=\n  .ofTriples " + triples);
    body += theorem(
        "**The executable source parts are the checked certificates' parts.**",
        "theorem runtimeParts_eq : runtimeParts = data.parts :=\n  data.sourceParts_eq");
    const std::string at = full ? "conditions.toCoreConditions" : "core";
    const std::string runtime_system =
        "runtimeInputs.proofSystemOf runtimeParts (" + at + ".certs runtimeParts_eq)\n"
        "    " + at + ".coreFacts";
    if (figs)
      body += theorem("**The full figures statement, from the program check.**",
                      "theorem figuresOk : data.FiguresOk :=\n"
                      "  .of_descs data packingsOk checked.figures");
    if (full) {
      body += theorem("**The conditions of the program.**",
                      "theorem conditions : ProgramConditions data :=\n"
                      "  { core with\n    completion := checked.completion\n"
                      "    roles := rolesOk\n    noFieldForm := noFieldForm\n"
                      "    figures := figuresOk\n"
                      "    shapes := checked.shapes\n    sourceRoles := checked.sourceRoles }");
      body += theorem("**The ready data of the domains** (`GordieHowe.RuntimeInputs.ready`).",
                      "def ready : ∀ d : Fin Program.program.domains.length,\n"
                      "    Program.program.FieldReady interp d Params.params :=\n"
                      "  runtimeInputs.ready conditions.readyFacts");
      body += theorem("**The certified data of the program** "
                      "(`GordieHowe.RuntimeInputs.certified`), with full GKR certificates "
                      "confined to proofs and its ready data named (`ready`).",
                      "def certified : CertifiedProgram Params.params Program.program interp :=\n"
                      "  { runtimeInputs.certified completionInputs conditions.fullFacts with\n"
                      "    ready := ready }");
    }
    if (!d.linked)
      body += theorem(
          "**The proof system of the program** (`GordieHowe.RuntimeInputs.proofSystemOf`), with "
          "full GKR certificates confined to proofs.",
          "def proofSystem : ProofSystems :=\n  " + runtime_system);
    const std::string title = "# The certified program `" + cfg + "`";
    out.push_back(
        {"Certified", title,
         data_module_text(m, imports, title,
                          d.linked
                              ? "The program's interpretation and its executable GKR source "
                                "parts. The program is linked in the exponent, so it has no "
                                "proof system (`GordieHowe.CoreConditions.noLinks`)."
                          : full ? "The program's conditions, its certified data and its proof "
                                 "system, built from its computational inputs "
                                 "(`GordieHowe.RuntimeInputs`)."
                          : figs ? "The program's proof system at its core conditions, built "
                                   "from its computational inputs (`GordieHowe.RuntimeInputs`), "
                                   "and its figures' facts; no configuration reads them."
                               : "The program's proof system at its core conditions, built "
                                 "from its computational inputs (`GordieHowe.RuntimeInputs`): "
                                 "the configuration states no figures.",
                          root, opens, body)});
  }
  return out;
}

// The values and predicates of the configuration's program whose shape
// (a value's kind, a predicate's body) its applications' frontends read:
// the module Shapes states claims about each (shapes_module). The
// lists are the frontends' choice; Lean checks the facts once (shapesB).
struct ShapeInputs {
  const char *config;
  std::vector<size_t> values, predicates;
  // The shared expressions whose entries the frontends read.
  std::vector<size_t> exprs = {};
  // Metadata needed to reconstruct whole equality predicates from checked parts.
  std::vector<size_t> equal_headers = {};
};

// The shape facts of program P at the inputs IN: for each listed value its
// kind (constant, committed, opaque, a challenge, a public expression, a bit view or
// a value bound to its digits), for each listed predicate its body's parts (a field
// equality's sides, a lookup's records and set, a cross-field equality's
// operands and kind, a congruence's sides and its realization's form,
// quotient, quotient's lower end and range), for each listed shared
// expression its entry. A listed value of another kind is an error: no
// claim states it.
inline std::vector<ProofModuleData::ShapeFact> shape_facts_of(const ir::Program &p,
                                                              const ShapeInputs &in) {
  using program_printer_internal::Printer;
  using program_printer_internal::int_text;
  using program_printer_internal::paren;
  using plan_export_internal::str;
  Printer pr(p);
  std::vector<ProofModuleData::ShapeFact> out;
  auto num = [](size_t x) { return std::to_string(x); };
  for (size_t v : in.values) {
    if (v >= p.values.size())
      throw std::runtime_error("shapes: no value " + num(v) + " in " + in.config);
    const ir::Value &x = p.values[v];
    ProofModuleData::ShapeFact f;
    f.name = "value_" + num(v) + "_kind";
    f.doc = "**Value `" + num(v) + "`'s kind** (`" + x.name + "`).";
    const std::string lhs = "(Program.program.value " + num(v) + ").kind";
    switch (x.kind) {
      case ir::Value::kConstant: {
        // A long constant's claim is written as its runs, as the program writes it.
        constexpr size_t kLiteralEntries = 64;
        std::string entries = "[";
        for (size_t i = 0; i < x.entries.size() && x.entries.size() <= kLiteralEntries; ++i)
          entries += (i ? ", " : "") + x.entries[i];
        entries += "]";
        if (x.entries.size() > kLiteralEntries) entries = pr.constant(x.entries);
        f.claim = ".kindConstant " + num(v) + " " + entries;
        f.statement = lhs + " = .constant " + entries;
        f.sound = "kindConstant";
        break;
      }
      case ir::Value::kPadCopy:
        f.claim = ".kindPadCopy " + num(v) + " " + num(x.ref) + " " +
                  ir::pad_map_text(x.pad_map);
        f.statement = lhs + " = .padCopy " + num(x.ref) + " " +
                      ir::pad_map_text(x.pad_map);
        f.sound = "kindPadCopy";
        break;
      case ir::Value::kPriv:
        f.claim = ".kindPriv " + num(v);
        f.statement = lhs + " = .priv";
        f.sound = "kindPriv";
        break;
      case ir::Value::kOpaque: {
        std::string args = "[";
        for (size_t i = 0; i < x.args.size(); ++i) args += (i ? ", " : "") + num(x.args[i]);
        args += "]";
        f.claim = ".kindOpaque " + num(v) + " " + str(x.opaque) + " " + args;
        f.statement = lhs + " = .pub (.opaque " + str(x.opaque) + " " + args + ")";
        f.sound = "kindOpaque";
        break;
      }
      case ir::Value::kChallenge:
        f.claim = ".kindChallenge " + num(v) + " " + num(x.ref);
        f.statement = lhs + " = .challenge " + num(x.ref);
        f.sound = "kindChallenge";
        break;
      case ir::Value::kPubExpr:
        f.claim = ".kindExpr " + num(v);
        f.statement = "∃ e, " + lhs + " = .pub (.expr e)";
        f.sound = "kindExpr";
        break;
      case ir::Value::kBits:
        f.claim = ".kindBits " + num(v) + " " + num(x.ref) + " idx" + num(x.select);
        f.statement = lhs + " = .bits " + num(x.ref) + " idx" + num(x.select);
        f.sound = "kindBits";
        break;
      case ir::Value::kBound: {
        const std::string e = paren(pr.expr(x.expr));
        f.claim = ".kindBound " + num(v) + " " + e;
        f.statement = lhs + " = .bound " + e;
        f.sound = "kindBound";
        break;
      }
      default:
        throw std::runtime_error("shapes: value " + num(v) + " (" + x.name + ") of " +
                                 in.config + " has a kind no claim states");
    }
    out.push_back(std::move(f));
  }
  for (size_t k : in.predicates) {
    if (k >= p.predicates.size())
      throw std::runtime_error("shapes: no predicate " + num(k) + " in " + in.config);
    const ir::Predicate &q = p.predicates[k];
    ProofModuleData::ShapeFact f;
    f.name = "predicate_" + num(k) + "_body";
    f.doc = "**Predicate `" + num(k) + "`'s body** (`" + q.name + "`).";
    const std::string body = "(Program.program.predicate " + num(k) + ").body";
    const std::string d = num(q.domain);
    switch (q.body) {
      case ir::Predicate::kEqual: {
        const std::string l = paren(pr.expr(q.lhs)), r = paren(pr.expr(q.rhs));
        f.claim = ".equalParts " + num(k) + " " + d + " " + l + " " + r;
        f.statement = "∃ t, " + body + " = .equal " + d + " " + l + " " + r + " t";
        f.sound = "equalParts";
        break;
      }
      case ir::Predicate::kMem: {
        const std::string rs = "[" + pr.expr(q.lhs) + "]";
        const std::string set = q.set != ir::kNone ? "(.expr (" + pr.expr(q.set) + "))"
                                                   : "(.range " + q.range + ")";
        f.claim = ".memParts " + num(k) + " " + d + " " + rs + " " + set;
        f.statement = "∃ r, " + body + " = .mem " + d + " " + rs + " " + set + " r";
        f.sound = "memParts";
        break;
      }
      case ir::Predicate::kMod: {
        const ir::ModRealization &m = q.mod;
        const std::string l = paren(pr.expr(q.lhs)), r = paren(pr.expr(q.rhs));
        const std::string form = Printer::mod_form(m.form);
        const std::string quot =
            m.quotient == ir::kNone ? std::string("none") : "(some (" + pr.expr(m.quotient) + "))";
        const std::string lo = int_text(m.quotient_lo);
        f.claim = ".modParts " + num(k) + " " + d + " " + q.q + " " + l + " " + r + " " + form +
                  " " + quot + " " + paren(lo) + " " + m.qmax;
        f.statement = "∃ real, " + body + " = .mod " + d + " " + q.q + " " + l + " " + r +
                      " real ∧\n      real.form = " + form + " ∧ real.quotient = " + quot +
                      " ∧ real.quotientLo = " + lo + " ∧\n      real.qmax = " + m.qmax;
        f.sound = "modParts";
        break;
      }
      case ir::Predicate::kCross: {
        // The claim names the whole record (Lean `CrossPred`), as the
        // program writes it.
        const std::string cross = pr.cross(q);
        f.claim = ".crossParts " + num(k) + " " + cross;
        f.statement = body + " = .cross " + cross;
        f.sound = "crossParts";
        break;
      }
    }
    out.push_back(std::move(f));
  }
  for (size_t k : in.exprs) {
    if (k >= p.exprs.size())
      throw std::runtime_error("shapes: no shared expression " + num(k) + " in " + in.config);
    ProofModuleData::ShapeFact f;
    const std::string e = paren(pr.expr(p.exprs[k]));
    f.name = "expr_" + num(k) + "_eq";
    f.doc = "**Shared expression `" + num(k) + "`.**";
    f.claim = ".exprEq " + num(k) + " " + e;
    f.statement = "Program.program.expr " + num(k) + " = " + e;
    f.sound = "exprEq";
    out.push_back(std::move(f));
  }
  for (size_t k : in.equal_headers) {
    if (k >= p.predicates.size() || p.predicates[k].body != ir::Predicate::kEqual)
      throw std::runtime_error("shapes: no equality predicate " + num(k) + " in " + in.config);
    const ir::Predicate &q = p.predicates[k];
    std::string role = ".source";
    if (q.role == ir::Predicate::Role::kRealization) role = ".realization " + num(q.owner);
    if (q.role == ir::Predicate::Role::kType) role = ".type " + num(q.owner);
    const std::string header = "(" + str(q.name) + ", " + pr.reads(q.reads) + ", " +
        Printer::degree(q.degree) + ", " + role + ", some " + Printer::target(q.target) + ")";
    ProofModuleData::ShapeFact f;
    f.name = "predicate_" + num(k) + "_header";
    f.doc = "**Equality predicate `" + num(k) + "`'s metadata** (`" + q.name + "`).";
    f.claim = ".equalHeader " + num(k) + " " + header;
    f.statement = "(Program.program.predicate " + num(k) + ").equalHeader = " + header;
    f.sound = "equalHeader";
    out.push_back(std::move(f));
  }
  return out;
}

// Add small metadata only for explicitly requested names, plus complete
// program summaries. Source-role placement never implies a value kind.
// A value's finite metadata, as a Lean `ValueShape` term.
inline std::string named_value_header(const ir::Program &p,
                                      structure_records_internal::ivl::Mirror &mirror, size_t v) {
  using plan_export_internal::str;
  auto num = [](size_t n) { return std::to_string(n); };
  const auto &x = p.values.at(v);
  std::string node = "none";
  if (x.kind == ir::Value::kPriv || x.kind == ir::Value::kBits ||
      x.kind == ir::Value::kPadCopy || x.kind == ir::Value::kKeyPad)
    node = "some { name := " + str(x.node) + " }";
  std::string type = ".none";
  if (x.type_source == ir::Value::TypeSource::kNode) type = ".node";
  if (x.type_source == ir::Value::TypeSource::kPred) type = ".pred " + num(x.type_pred);
  const std::string role = x.owner == ir::kNone ? ".source" : ".realization " + num(x.owner);
  return "({ domain := " + num(x.domain == ir::kNone ? 0 : x.domain) +
      ", field := " + num(mirror.value_field(v)) + ", size := " + num(x.size()) +
      ", phase := " + num(x.phase) + ", node := " + node + ", typeSource := " + type +
      ", role := " + role + " } : ValueShape)";
}

inline void append_named_shape_metadata(const ir::Program &p, const ResolvedShapeInputs &in,
                                        std::vector<ProofModuleData::ShapeFact> &out) {
  using program_printer_internal::Printer;
  using plan_export_internal::str;
  auto num = [](size_t n) { return std::to_string(n); };
  auto add = [&](std::string name, std::string doc, std::string claim,
                 std::string statement, std::string sound) {
    ProofModuleData::ShapeFact f;
    f.name = std::move(name); f.doc = std::move(doc); f.claim = std::move(claim);
    f.statement = std::move(statement); f.sound = std::move(sound);
    out.push_back(std::move(f));
  };
  structure_records_internal::ivl::Mirror mirror(p);
  for (size_t i = 0; i < in.private_field_sources.size(); ++i) {
    const size_t v = in.private_field_sources[i];
    if (v >= p.values.size()) throw std::runtime_error("private field source anchor: invalid value");
    const auto &name = in.names.private_field_sources.at(i);
    const auto field = num(mirror.value_field(v));
    add(shape_fact_name("value", name, "private_field_sources"),
        "**Private cells in the field of `" + name + "` have source ownership.**",
        ".privateFieldSources " + field,
        "∀ v, v < Program.program.values.length → Program.program.privCellB v = true →\n"
        "    Program.program.valueField v = " + field + " → Program.program.IsSourceValue v",
        "privateFieldSources");
  }
  for (size_t i = 0; i < in.values.size(); ++i) {
    const auto v = in.values[i];
    const std::string header = named_value_header(p, mirror, v);
    add(shape_fact_name("value", in.names.values.at(i), "header"),
        "The valid value index and finite metadata of `" + in.names.values.at(i) + "`.",
        ".valueHeader " + num(v) + " " + header,
        num(v) + " < Program.program.values.length ∧ Program.program.valueShape " + num(v) +
            " = " + header, "valueHeader");
  }
  for (size_t i = 0; i < in.predicates.size(); ++i) {
    const auto k = in.predicates[i];
    const auto &q = p.predicates.at(k);
    std::string role = ".source";
    if (q.role == ir::Predicate::Role::kRealization) role = ".realization " + num(q.owner);
    if (q.role == ir::Predicate::Role::kType) role = ".type " + num(q.owner);
    add(shape_fact_name("predicate", in.names.predicates.at(i), "role"),
        "The valid predicate index and ownership of `" + in.names.predicates.at(i) + "`.",
        ".predicateRole " + num(k) + " (" + role + ")",
        num(k) + " < Program.program.predicates.length ∧ (Program.program.predicate " + num(k) +
            ").role = " + role, "predicateRole");
  }
  add("values_length", "The complete number of program values.",
      ".valueCount " + num(p.values.size()),
      "Program.program.values.length = " + num(p.values.size()), "valueCount");
  add("predicates_length", "The complete number of program predicates.",
      ".predicateCount " + num(p.predicates.size()),
      "Program.program.predicates.length = " + num(p.predicates.size()), "predicateCount");
  std::string checks = "[", ranges = "[", cross = "[";
  for (const auto &c : p.checks) {
    if (checks.size() > 1) checks += ", ";
    std::string args = "[";
    for (auto a : c.args) args += (args.size() > 1 ? ", " : "") + num(a);
    checks += "{ member := " + str(c.member) + ", offset := " + num(c.offset) +
        ", bytes := " + num(c.bytes) + ", check := " + str(c.check) + ", args := " + args + "] }";
  }
  for (size_t v = 0; v < p.values.size(); ++v)
    if (ir::is_stmt_value(p, v) && !p.values[v].bound.empty())
      ranges += (ranges.size() > 1 ? ", " : "") + std::string("(") + num(v) + ", " +
          p.values[v].bound + ")";
  for (size_t q = 0; q < p.predicates.size(); ++q)
    if (p.predicates[q].body == ir::Predicate::kCross)
      cross += (cross.size() > 1 ? ", " : "") + num(q);
  checks += "]"; ranges += "]"; cross += "]";
  add("statement_checks", "All statement member checks, in order.",
      ".statementChecks " + checks, "Program.program.statement.checks = " + checks,
      "statementChecks");
  add("statement_ranges", "All declared statement-value bounds, in order.",
      ".statementRanges " + ranges, "Program.program.declaredRanges = " + ranges,
      "statementRanges");
  add("cross_predicates", "All cross-field predicates, in order.",
      ".crossPredicates " + cross, "Program.program.crossPredicateIds = " + cross,
      "crossPredicates");
  Printer pr(p);
  for (size_t i = 0; i < in.values.size(); ++i) {
    const auto v = in.values[i];
    const auto &x = p.values.at(v);
    const std::string type = x.type == ir::VType::kBit ? ".bit"
        : x.type == ir::VType::kSub ? ".sub " + str(x.sub) : ".field";
    add(shape_fact_name("value", in.names.values.at(i), "type"),
        "The valid index and declared type of `" + in.names.values.at(i) + "`.",
        ".valueType " + num(v) + " (" + type + ")",
        num(v) + " < Program.program.values.length ∧ (Program.program.value " + num(v) +
            ").type = " + type, "valueType");
    if (x.kind == ir::Value::kPubExpr) {
      const auto body = program_printer_internal::paren(pr.expr(x.expr));
      add(shape_fact_name("value", in.names.values.at(i), "definition"),
          "The public expression defining `" + in.names.values.at(i) + "`.",
          ".kindExprEq " + num(v) + " " + body,
          "(Program.program.value " + num(v) + ").kind = .pub (.expr " + body + ")",
          "kindExprEq");
    }
  }

  std::string sources = "[";
  for (size_t c = 0; c < p.challenges.size(); ++c) {
    const auto &ch = p.challenges[c];
    if (ch.role == ir::Challenge::Role::kSource)
      sources += (sources.size() > 1 ? ", " : "") + num(c);
    if (ch.sampler != ir::Challenge::Sampler::kFull) continue;
    add(shape_fact_name("challenge", ch.name, "full"),
        "The full-field sampler and scalar parts of `" + ch.name + "`.",
        ".fullChallenge " + num(c) + " " + num(ch.field) + " " + num(ch.size),
        num(c) + " < Program.program.challenges.length ∧ (Program.program.challenge " +
            num(c) + ").sampler = .full ∧ Program.program.chalField " + num(c) + " = " +
            num(ch.field) + " ∧ (Program.program.challenge " + num(c) + ").size = " + num(ch.size),
        "fullChallenge");
  }
  sources += "]";
  add("source_challenges", "Every source-role challenge, in declaration order.",
      ".sourceChallenges " + sources, "Program.program.sourceChallengeIds = " + sources,
      "sourceChallenges");
  if (!in.names.expr_table_end.empty()) {
    const auto at = std::find(in.names.exprs.begin(), in.names.exprs.end(), in.names.expr_table_end);
    if (at == in.names.exprs.end())
      throw std::runtime_error("expression table: unrequested end '" + in.names.expr_table_end + "'");
    const size_t end = in.exprs.at(size_t(at - in.names.exprs.begin()));
    Printer pr(p);
    std::string table = "[";
    for (size_t k = 0; k <= end; ++k)
      table += std::string(k ? ",\n  " : "\n  ") + "(" + pr.expr(p.exprs.at(k)) + ")";
    table += "]";
    add("expr_table_holds", "**The program's first shared expressions** are `Shapes.exprTable`.",
        ".exprTable exprTable",
        "Shapes.exprTable.length ≤ Program.program.exprs.length ∧ ∀ j < Shapes.exprTable.length,\n"
        "    Program.program.expr j = Shapes.exprTable.getD j default",
        "exprTable");
    out.back().definition = "/-- **The program's first shared expressions**, checked by the claim "
        "`.exprTable`. -/\ndef exprTable : List Expr := " + table + "\n\n";
  }
  if (in.names.phase_count)
    add("phases_count", "The complete number of challenge phases.",
        ".phaseCount " + num(p.phases), "Program.program.phases = " + num(p.phases), "phaseCount");
  for (size_t i = 0; i < in.source_predicate_ranges.size(); ++i) {
    const auto [lo, hi] = in.source_predicate_ranges[i];
    const auto &first = in.names.source_predicate_ranges.at(i).first;
    add(shape_fact_name("predicate", first, "source_range"),
        "**The predicates from `" + first + "` through `" +
            in.names.source_predicate_ranges.at(i).second + "` are source predicates.**",
        ".sourcePredicates " + num(lo) + " " + num(hi),
        "∀ p, " + num(lo) + " ≤ p → p ≤ " + num(hi) +
            " → p < Program.program.predicates.length ∧\n"
            "    Program.program.inSource (Program.program.predicate p) = true",
        "sourcePredicates");
  }
  add("exprs_length", "The complete number of program shared expressions.",
      ".exprCount " + num(p.exprs.size()),
      "Program.program.exprs.length = " + num(p.exprs.size()), "exprCount");
  add("domains_length", "The complete number of program domains.",
      ".domainCount " + num(p.domains.size()),
      "Program.program.domains.length = " + num(p.domains.size()), "domainCount");
  add("challenges_length", "The complete number of program challenges.",
      ".challengeCount " + num(p.challenges.size()),
      "Program.program.challenges.length = " + num(p.challenges.size()), "challengeCount");
}

// The program embeddings PROGRAM declares, each computed from PROGRAM and its
// source program at META's profile (SOURCES, by configuration;
// compute_embedding). Each becomes one definition of the Shapes module and
// one claim; the claim's check reads both programs. CHALS (when given)
// receives each embedding's challenge images (`EmbedData.chals`) by its name.
inline void append_embedding_facts(
    const ExportMeta &meta, const std::vector<ProgramEmbeddingSpec> &specs,
    const ir::Program &program, const EmbeddingSources &sources,
    std::vector<ProofModuleData::ShapeFact> &out,
    std::map<std::string, std::vector<size_t>> *chals = nullptr) {
  auto nums = [](const std::vector<size_t> &xs) {
    std::string s = "[";
    for (size_t i = 0; i < xs.size(); ++i) s += (i ? ", " : "") + std::to_string(xs[i]);
    return s + "]";
  };
  auto pairs = [](const std::vector<std::pair<size_t, size_t>> &xs) {
    std::string s = "[";
    for (size_t i = 0; i < xs.size(); ++i)
      s += (i ? ", (" : "(") + std::to_string(xs[i].first) + ", " + std::to_string(xs[i].second) + ")";
    return s + "]";
  };
  for (const auto &spec : specs) {
    auto it = sources.find(spec.source_config);
    if (it == sources.end() || it->second.program == nullptr)
      plan_export_internal::export_fail("the embedding '" + spec.name + "' reads the program of '" +
                                        spec.source_config + "', which the export was not given");
    const EmbeddingData d = compute_embedding(spec, *it->second.program, program);
    if (chals != nullptr) (*chals)[spec.name] = d.chals;
    ExportMeta source = meta;
    source.config = spec.source_config;
    source.lean_name = it->second.lean_name;
    const std::string def = shape_fact_name("embedding", spec.name, "data");
    ProofModuleData::ShapeFact f;
    f.name = shape_fact_name("embedding", spec.name, "holds");
    f.doc = "**This program holds the part `" + spec.name + "` of `" + spec.source_config +
            "`**, at every renaming that agrees with the data.";
    f.claim = ".embedding " + def;
    f.statement = "∀ σ, Shapes." + def + ".Agrees σ → Shapes." + def + ".Holds Program.program σ";
    f.sound = "embedding";
    f.import_module = lean_module_name(source, "Program");
    f.definition = "/-- The part `" + spec.name + "` of `" + spec.source_config +
        "` this program holds. -/\ndef " + def + " : EmbedData where\n  source := " +
        lean_namespace(source, "Program") + ".program\n  vals := " + nums(d.vals) +
        "\n  refs := " + nums(d.refs) + "\n  chals := " + nums(d.chals) + "\n  V := " +
        nums(d.values) + "\n  R := " + nums(d.exprs) + "\n  equals := " + pairs(d.equals) +
        "\n  bodies := " + pairs(d.bodies) + "\n  sources := " + nums(d.sources) + "\n\n";
    out.push_back(std::move(f));
  }
}

// Resolve application names before emission, then retain those names in the
// checked facts. Numeric indices are implementation details of this export.
// The rows of one family claim being assembled: every value, predicate and
// shared-expression id of a repetition becomes a position of its row, in order
// of first use, so repetitions of one shape print one template.
struct ShapeFamilyRowBuilder {
  std::map<std::pair<char, size_t>, size_t> positions;
  std::vector<size_t> row;
  size_t at(char kind, size_t id) {
    const auto [it, fresh] = positions.try_emplace({kind, id}, row.size());
    if (fresh) row.push_back(id);
    return it->second;
  }
  // Print position `n` of the row in a template (`.leaf 3`) or, for a generic
  // row `r`, in a statement (`.leaf (r.getD 3 0)`).
  static std::string read(size_t n, bool statement) {
    return statement ? "(r.getD " + std::to_string(n) + " 0)" : std::to_string(n);
  }
  // Rewrite the printed expression `e`: the id after each `.leaf ` or `.ref `.
  std::pair<std::string, std::string> expr(const std::string &e) {
    // Expr.atRow keeps these literal, so a template must not hold ids there.
    if (e.find(".logic ") != std::string::npos || e.find(".linear ") != std::string::npos)
      throw std::runtime_error("shape family: a Logic or linear expression is not a template");
    for (size_t at = e.find(".scale ("); at != std::string::npos; at = e.find(".scale (", at + 1))
      if (e.compare(at + 8, 7, ".const ") != 0)
        throw std::runtime_error("shape family: a public coefficient is not a template");
    std::string tmpl, stmt;
    for (size_t i = 0; i < e.size();) {
      const bool leaf = e.compare(i, 6, ".leaf ") == 0, ref = e.compare(i, 5, ".ref ") == 0;
      if (!leaf && !ref) {
        tmpl += e[i];
        stmt += e[i];
        ++i;
        continue;
      }
      const size_t start = i + (leaf ? 6 : 5);
      size_t end = start;
      while (end < e.size() && e[end] >= '0' && e[end] <= '9') ++end;
      const size_t n = at(leaf ? 'v' : 'e', std::stoul(e.substr(start, end - start)));
      const std::string head = leaf ? ".leaf " : ".ref ";
      tmpl += head + read(n, false);
      stmt += head + read(n, true);
      i = end;
    }
    return {tmpl, stmt};
  }
};

inline void append_shape_families(const ir::Program &p, const ResolvedShapeInputs &in,
                                  std::vector<ProofModuleData::ShapeFact> &out) {
  using program_printer_internal::Printer;
  using program_printer_internal::paren;
  using plan_export_internal::str;
  using Part = ProofModuleData::ShapeFact::Part;
  Printer pr(p);
  structure_records_internal::ivl::Mirror mirror(p);
  auto num = [](size_t n) { return std::to_string(n); };
  for (const ResolvedShapeFamily &family : in.families) {
    struct Group {
      std::string claims;
      std::vector<Part> parts;
      std::vector<std::vector<size_t>> rows;
    };
    std::vector<Group> groups;
    for (const ResolvedShapeFamilyRow &row : family.rows) {
      ShapeFamilyRowBuilder b;
      std::string claims;
      std::vector<Part> parts;
      auto add = [&](const std::string &part, const std::string &claim,
                     const std::string &statement) {
        claims += std::string(claims.empty() ? "" : ",\n      ") + claim;
        parts.push_back({"family_" + family.name + "_" + part, "A part of the family `" +
                         family.name + "`, at each row.", statement});
      };
      for (size_t i = 0; i < row.predicates.size(); ++i) {
        const auto &q = p.predicates.at(row.predicates[i]);
        if (q.body != ir::Predicate::kEqual)
          throw std::runtime_error("shape family: predicate '" + q.name + "' is not an equality");
        const size_t at = b.at('p', row.predicates[i]);
        const auto [lt, ls] = b.expr(paren(pr.expr(q.lhs)));
        const auto [rt, rs] = b.expr(paren(pr.expr(q.rhs)));
        const std::string d = num(q.domain);
        const std::string pred = "(Program.program.predicate " + b.read(at, true) + ")";
        add("predicate" + num(i) + "_body", ".equalParts " + num(at) + " " + d + " " + lt + " " + rt,
            "∃ t, " + pred + ".body = .equal " + d + " " + ls + " " + rs + " t");
        std::string role = ".source";
        if (q.role == ir::Predicate::Role::kRealization) role = ".realization " + num(q.owner);
        if (q.role == ir::Predicate::Role::kType) role = ".type " + num(q.owner);
        add("predicate" + num(i) + "_role", ".predicateRole " + num(at) + " (" + role + ")",
            b.read(at, true) + " < Program.program.predicates.length ∧ " + pred + ".role = " + role);
      }
      for (size_t i = 0; i < row.exprs.size(); ++i) {
        const size_t at = b.at('e', row.exprs[i]);
        const auto [t, s] = b.expr(paren(pr.expr(p.exprs.at(row.exprs[i]))));
        add("expr" + num(i) + "_eq", ".exprEq " + num(at) + " " + t,
            "Program.program.expr " + b.read(at, true) + " = " + s);
      }
      for (size_t i = 0; i < row.values.size(); ++i) {
        const size_t v = row.values[i];
        const auto &x = p.values.at(v);
        const size_t at = b.at('v', v);
        const std::string value = "(Program.program.value " + b.read(at, true) + ")";
        const std::string part = "value" + num(i);
        if (x.kind == ir::Value::kPriv) {
          add(part + "_kind", ".kindPriv " + num(at), value + ".kind = .priv");
        } else if (x.kind == ir::Value::kBits) {
          const size_t w = b.at('v', x.ref);
          const std::string sel = "idx" + num(x.select);
          add(part + "_kind", ".kindBits " + num(at) + " " + num(w) + " " + sel,
              value + ".kind = .bits " + b.read(w, true) + " " + sel);
        } else {
          throw std::runtime_error("shape family: value '" + x.name +
                                   "' is neither committed nor a bit view");
        }
        const std::string header = named_value_header(p, mirror, v);
        add(part + "_header", ".valueHeader " + num(at) + " " + header,
            b.read(at, true) + " < Program.program.values.length ∧ Program.program.valueShape " +
                b.read(at, true) + " = " + header);
        const std::string type = x.type == ir::VType::kBit ? ".bit"
            : x.type == ir::VType::kSub ? ".sub " + str(x.sub) : ".field";
        add(part + "_type", ".valueType " + num(at) + " (" + type + ")",
            b.read(at, true) + " < Program.program.values.length ∧ " + value + ".type = " + type);
      }
      auto g = std::find_if(groups.begin(), groups.end(),
                            [&](const Group &x) { return x.claims == claims; });
      if (g == groups.end()) {
        groups.push_back({claims, std::move(parts), {}});
        g = groups.end() - 1;
      }
      g->rows.push_back(std::move(b.row));
    }
    for (size_t i = 0; i < groups.size(); ++i) {
      const Group &g = groups[i];
      ProofModuleData::ShapeFact f;
      const std::string tag = "family_" + family.name + "_" + num(i);
      f.rows_name = tag + "_rows";
      std::string rows = "[";
      for (size_t r = 0; r < g.rows.size(); ++r) {
        rows += std::string(r ? ",\n  [" : "[");
        for (size_t c = 0; c < g.rows[r].size(); ++c)
          rows += (c ? ", " : "") + num(g.rows[r][c]);
        rows += "]";
      }
      rows += "]";
      f.definition = "/-- The rows of a shape family. -/\ndef " + f.rows_name +
                     " : List (List Nat) := " + rows + "\n\n";
      f.claim = ".family " + f.rows_name + " [\n      " + g.claims + "]";
      f.parts = g.parts;
      for (Part &part : f.parts)
        part.name = tag + part.name.substr(("family_" + family.name).size());
      out.push_back(std::move(f));
    }
  }
}

inline std::vector<ProofModuleData::ShapeFact> named_shape_facts_of(
    const ir::Program &p, const ResolvedShapeInputs &in) {
  ShapeInputs indices{"application-declared names", in.values, in.predicates, in.exprs,
                      in.equal_headers};
  auto facts = shape_facts_of(p, indices);
  size_t at = 0;
  auto rename = [&](const std::vector<std::string> &names,
                    const std::string &kind, const std::string &part) {
    for (const auto &name : names)
      facts.at(at++).name = shape_fact_name(kind, name, part);
  };
  rename(in.names.values, "value", "kind");
  rename(in.names.predicates, "predicate", "body");
  rename(in.names.exprs, "expr", "eq");
  rename(in.names.equal_headers, "predicate", "header");
  if (at != facts.size()) throw std::runtime_error("named shapes: unresolved input");
  append_named_shape_metadata(p, in, facts);
  append_shape_families(p, in, facts);
  return facts;
}

// The shape modules of the export D, when its configuration lists shape
// inputs (shape_inputs):
//   Shapes      the data: `shapes`, the list of shape claims (Lean
//               `ShapeClaim`), which state small shape data only (indices,
//               names, argument lists, expressions, a form, integers);
//   ShapesCheck the check of the part `shapesB` (`shapesOk`, by
//               gh_native_check) and its condition (`shapesHold`, by
//               `shapes_sound`), projected from the program's check
//               (`programOk_sound`);
//   ShapeFacts  one named fact per claim, the condition at the claim's
//               position (`ShapesHold.kindPriv` ...), which the frontends
//               read in place of the program.
inline ProofModule shapes_module(const ProofModuleData &d) {
  using plan_proofs_internal::config;
  using plan_proofs_internal::header;
  using plan_proofs_internal::theorem;
  const ExportMeta &m = d.meta;
  const std::string prog = lean_module_name(m, "Program");
  const std::string prog_ns = lean_namespace(m, "Program");
  const std::string count = "shape claims: " + std::to_string(d.shape_facts.size());
  const std::string ns = lean_namespace(m, "Shapes");
  const std::string title = "# The shapes of `" + config(m) + "`";
  std::vector<std::string> imports = {prog, "GordieHoweNative.Language.RealizedProgram.Shapes"};
  std::string definitions;
  for (const auto &f : d.shape_facts) {
    if (!f.import_module.empty()) imports.push_back(f.import_module);
    definitions += f.definition;
  }
  std::string o = header(
      m, imports, title, {count},
      "The values' kinds and the predicates' bodies of `" + prog_ns +
          ".program` that its applications' frontends read, as data: shape claims "
          "(`RealizedProgram.ShapeClaim`) over small shape data only.");
  o += "namespace " + ns + "\n\nopen RealizedProgram " + prog_ns + "\n\n";
  o += definitions;
  std::string list;
  for (size_t i = 0; i < d.shape_facts.size(); ++i)
    list += std::string(i ? ",\n" : "") + "  " + d.shape_facts[i].claim;
  o += theorem("**The shapes** (`RealizedProgram.ShapeClaim`).",
               "def shapes : List ShapeClaim := [\n" + list + "]");
  return {"Shapes", title, o + "end " + ns + "\n"};
}

inline std::string source_role_tag(SourceRole r) {
  switch (r) {
    case SourceRole::kHashWord: return ".hashWord";
    case SourceRole::kHashBit: return ".hashBit";
    case SourceRole::kSelection: return ".selection";
    case SourceRole::kAWitness: return ".aWitness";
    case SourceRole::kRingSigma: return ".ringSigma";
    case SourceRole::kCarry: return ".carry";
    case SourceRole::kStmtMember: return ".stmtMember";
    case SourceRole::kInput: return ".input";
  }
  throw std::runtime_error("unknown source role");
}

// Computational roles are emitted independently of the noncomputable checker
// bundle. Honest strategies capture the classifier once, never project it
// from ProgramData.
inline ProofModule source_roles_module(const ProofModuleData &d) {
  using plan_proofs_internal::header;
  using plan_proofs_internal::theorem;
  const std::string ns = lean_namespace(d.meta, "SourceRoles");
  const std::string title = "# The source roles of `" + plan_proofs_internal::config(d.meta) + "`";
  std::string o = header(d.meta, {"GordieHoweNative.Language.RealizedProgram.SourceRoles"},
      title, {"source roles: " + std::to_string(d.source_roles.size())},
      "The application's computational source-role records and their shared lookup table. "
      "These constants contain no certificates. Placement is certified separately; "
      "application proofs give each role and slot its witness meaning.", false);
  const std::string exposed = "@[expose] public section";
  o.replace(o.find(exposed), exposed.size(), "public section");
  o += "namespace " + ns + "\n\nopen RealizedProgram\n\n";
  std::string entries;
  for (const auto &r : d.source_roles) {
    const std::string node = r.node.empty() ? "none" :
        "some ⟨" + plan_export_internal::str(r.node) + "⟩";
    entries += (entries.empty() ? "" : ",\n") + std::string("  ⟨") +
        std::to_string(r.value) + ", " + source_role_tag(r.role) + ", " + std::to_string(r.slot) +
        ", " + std::to_string(r.field) + ", " + node + "⟩";
  }
  o += theorem("**The explicit source-role assignments**, ordered by source value.",
      "@[expose] def roles : List SourceRoleEntry := [\n" + entries + "]");
  o += theorem("**The role assignments' construction equation.**",
      "theorem roles_eq : roles = [\n" + entries + "] := rfl");
  o += theorem("**The shared classifier**, constructed once from the source-role assignments.",
      "@[expose] def classifier : SourceRoleClassifier := sourceRoleClassifier roles");
  o += theorem("**The classifier's construction equation.**",
      "theorem classifier_eq : classifier = sourceRoleClassifier roles := rfl");
  return {"SourceRoles", title, o + "end " + ns + "\n"};
}

inline ProofModule source_role_facts_module(const ProofModuleData &d) {
  using plan_proofs_internal::header;
  using plan_proofs_internal::theorem;
  const auto &m = d.meta;
  const std::string root = "GordieHowe.Generated." + lean_name(m);
  const std::string ns = lean_namespace(m, "SourceRoleFacts");
  const std::string title = "# The checked source roles of `" + plan_proofs_internal::config(m) + "`";
  std::string o = header(m,
      {check_module_name(m), plan_proofs_internal::kConditionsModule,
       "GordieHowe.Language.RealizedProgram.SourceRoles"}, title, {},
      "Placement and source coverage come from the aggregate program check. "
      "Each named lookup fixes one declared tag and slot; application proofs "
      "establish its witness equations.", false);
  const std::string exposed = "@[expose] public section";
  o.replace(o.find(exposed), exposed.size(), "public section");
  o += "namespace " + ns + "\n\nopen GordieHowe RealizedProgram " + root + "\n\n";
  o += theorem("**The source-role table has checked placement and coverage.**",
      "theorem rolesOk : SourceRolesOk Program.program SourceRoles.roles :=\n"
      "  (programOk_sound data " + check_module_name(m) + ".programOk).sourceRoles.present rfl");
  for (size_t i = 0; i < d.source_roles.size(); ++i) {
    const auto &r = d.source_roles[i];
    o += theorem("**The declared role of `" + r.name + "`.**",
        "theorem " + shape_fact_name("role", r.name, "lookup") + " :\n"
        "    SourceRoles.classifier.lookup " + std::to_string(r.value) +
        " = some (" + source_role_tag(r.role) + ", " + std::to_string(r.slot) + ") := by\n"
        "  rw [SourceRoles.classifier_eq]\n"
        "  exact rolesOk.lookup_at (k := " + std::to_string(i) + ") (by rw [SourceRoles.roles_eq]; rfl)");
  }
  return {"SourceRoleFacts", title, o + "end " + ns + "\n"};
}

// The shapes' condition from the program's check (ShapesCheck: the part
// `GordieHowe.ProgramData.shapesB`, through `GordieHowe.programOk_sound`)
// and one named fact per shape claim (ShapeFacts).
inline std::vector<ProofModule> shape_check_modules(const ProofModuleData &d) {
  using plan_proofs_internal::config;
  using plan_proofs_internal::header;
  using plan_proofs_internal::theorem;
  const ExportMeta &m = d.meta;
  const std::string prog = lean_module_name(m, "Program");
  const std::string prog_ns = lean_namespace(m, "Program");
  const std::string count = "shape claims: " + std::to_string(d.shape_facts.size());
  std::vector<ProofModule> out;
  {
    const std::string ns = lean_namespace(m, "ShapesCheck");
    const std::string title = "# The shapes check of `" + config(m) + "`";
    const std::string check = check_module_name(m);
    std::string o = header(
        m, {check, plan_proofs_internal::kConditionsModule}, title, {},
        "The shapes `" + lean_namespace(m, "Shapes") + ".shapes` hold of `" + prog_ns +
            ".program` (`RealizedProgram.ShapesHold`): the part "
            "`GordieHowe.ProgramData.shapesB` of the program's check (`" + check +
            ".programOk`), through its soundness (`GordieHowe.programOk_sound`).",
        false);
    o += "namespace " + ns + "\n\nopen GordieHowe RealizedProgram\n\n";
    o += theorem("**The shapes hold** (`RealizedProgram.ShapesHold`).",
                 "theorem shapesHold : ShapesHold Program.program Shapes.shapes :=\n"
                 "  (programOk_sound data " + check + ".programOk).shapes");
    out.push_back({"ShapesCheck", title, o + "end " + ns + "\n"});
  }
  {
    const std::string ns = lean_namespace(m, "ShapeFacts");
    const std::string title = "# The shape facts of `" + config(m) + "`";
    std::string o = header(
        m, {prog, lean_module_name(m, "ShapesCheck")}, title, {count},
        "One named fact per shape claim of `" + lean_namespace(m, "Shapes") +
            ".shapes`: the shapes condition (`" + lean_namespace(m, "ShapesCheck") +
            ".shapesHold`) at the claim's position.");
    o += "namespace " + ns + "\n\nopen RealizedProgram " + prog_ns + "\n\n";
    for (size_t i = 0; i < d.shape_facts.size(); ++i) {
      const ProofModuleData::ShapeFact &f = d.shape_facts[i];
      for (size_t j = 0; j < f.parts.size(); ++j) {
        const auto &part = f.parts[j];
        o += theorem(part.doc, "theorem " + part.name + " {r : List Nat} (hr : r ∈ Shapes." +
                                   f.rows_name + ") :\n    " + part.statement +
                                   " :=\n  ShapesCheck.shapesHold.family (k := " +
                                   std::to_string(i) + ") (j := " + std::to_string(j) +
                                   ") rfl rfl hr");
      }
      if (!f.rows_name.empty()) continue;
      o += theorem(f.doc, "theorem " + f.name + " :\n    " + f.statement +
                              " :=\n  ShapesCheck.shapesHold." + f.sound + " (k := " +
                              std::to_string(i) + ") rfl");
    }
    out.push_back({"ShapeFacts", title, o + "end " + ns + "\n"});
  }
  return out;
}

// The module declaring the attribute `shape_reads`.
inline constexpr char kShapeReadsModule[] = "GordieHowe.Language.RealizedProgram.ShapeReadsAttr";

// The module Names of the export D: the instance of its application's
// naming schema (resolve_naming: the schema's V1 extension at a published
// program) at the program, one field per line in the schema's order, each
// the position of its source object (`⟨n⟩`, an index map `idxN`, a count, a
// list, a range, a family, a grid, a vector `Id.vec ![…]` or a matrix
// `Id.mat ![![…], …]`) or an embedding's data. It imports the
// schema's module and the program, and the program's Shapes where a field
// reads an embedding's data; the instance is a plain (reducible)
// `instance`, so a field read is one δ-step to a numeral. After it, in the
// simp set `shape_reads`, each field's numbers by `rfl`, read at the
// instance (`names.<field>`): a scalar's position or a count, a list's
// members (and its length where it holds a digit run or is the
// realization's predicates), a range's ends, a family's or grid's base,
// strides and counts, a vector's or matrix's entries; a range's
// membership; each list's distinctness by `decide` where its members are
// distinct; and the instance of the schema's facts class, when it has one.
// At the redraw extension the instance holds its fields too, and the facts
// marked REDRAW are stated.
inline ProofModule names_module(const ProofModuleData &d) {
  using plan_proofs_internal::config;
  using plan_proofs_internal::header;
  using plan_proofs_internal::theorem;
  const ExportMeta &m = d.meta;
  const NamingSchema &schema = d.naming.schema;
  if (d.naming.cls.empty() || d.naming.fields.empty())
    throw std::runtime_error("names: unresolved naming schema " + schema.schema);
  for (const ResolvedNamingField &f : d.naming.fields)
    if (f.term.empty())
      throw std::runtime_error("names: field '" + f.field + "' unresolved (embedding '" +
                               f.embedding + "')");
  std::vector<std::string> imports = {schema.module, kShapeReadsModule,
                                      lean_module_name(m, "Program")};
  if (d.naming.reads_shapes) imports.push_back(lean_module_name(m, "Shapes"));
  const RoleSlotGrid &slots = schema.role_slots;
  const bool has_slots = !d.naming.slots_term.empty();
  if (has_slots && slots.module != schema.module) imports.insert(imports.begin() + 1, slots.module);
  if (!schema.name_facts.empty())
    imports.insert(imports.begin() + 1, schema.fact_imports.begin(), schema.fact_imports.end());
  const std::string prog_ns = lean_namespace(m, "Program");
  const std::string ns = lean_namespace(m, "Names");
  const std::string title = "# The names of `" + config(m) + "`";
  std::string o = header(m, imports, title, {},
                         schema.description + " (`" + d.naming.cls +
                             "`) at this program: each field the position of its source "
                             "object, found by name.",
                         false);
  o += "namespace " + ns + "\n\nopen RealizedProgram " + prog_ns + "\n\n";
  std::string fields;
  for (const ResolvedNamingField &f : d.naming.fields)
    fields += "\n  " + f.field + " := " + f.term;
  o += theorem("**The names of `" + config(m) + "`.**",
               "instance names : " + d.naming.cls + " Program.program where" + fields);
  // The fields' numbers, one rewrite each, in `shape_decide`'s simp set.
  auto num = [](size_t n) { return std::to_string(n); };
  auto ids = [&](const std::vector<size_t> &xs) {
    std::string s = "[";
    for (size_t i = 0; i < xs.size(); ++i) s += (i ? ", " : "") + std::string("⟨") + num(xs[i]) + "⟩";
    return s + "]";
  };
  std::string facts;
  for (const ResolvedNamingField &f : d.naming.fields) {
    using Shape = ResolvedNamingField::Shape;
    const std::string read = "names." + f.field;
    const std::string tag = "@[shape_reads] theorem " + f.field;
    const std::vector<size_t> &x = f.numbers;
    switch (f.shape) {
      case Shape::kOther: break;
      case Shape::kScalar:
        facts += tag + "_val : (" + read + " : Nat) = " + num(x.at(0)) + " := rfl\n";
        break;
      case Shape::kList: {
        facts += tag + "_val : " + read + " = " + ids(x) + " := rfl\n";
        if (f.length || f.realization)
          facts += tag + "_length : " + read + ".length = " + num(x.size()) + " := rfl\n";
        // A list with a repeated member has no distinctness fact.
        if (std::set<size_t>(x.begin(), x.end()).size() == x.size())
          facts += "theorem " + f.field + "_nodup : (" + read +
                   ".map RealizedProgram.Id.val).Nodup := by decide\n";
        break;
      }
      case Shape::kRange:
        facts += tag + "_lo_val : (" + read + ".lo : Nat) = " + num(x.at(0)) + " := rfl\n";
        facts += tag + "_hi_val : (" + read + ".hi : Nat) = " + num(x.at(1)) + " := rfl\n";
        facts += "theorem " + f.field + "_mem_iff {k : Nat} : " + read + ".Mem k ↔ " + num(x[0]) +
                 " ≤ k ∧ k ≤ " + num(x[1]) + " := Iff.rfl\n";
        break;
      case Shape::kVector:
      case Shape::kMatrix:
        facts += tag + "_val : " + read + " = " + f.term + " := rfl\n";
        break;
      case Shape::kFamily:
      case Shape::kGrid: {
        facts += tag + "_val : (" + read + ".base : Nat) = " + num(x.at(0)) + " := rfl\n";
        const std::vector<std::string> parts = f.shape == Shape::kGrid
            ? std::vector<std::string>{"rowStride", "rows", "stride", "count"}
            : std::vector<std::string>{"stride", "count"};
        for (size_t i = 0; i < parts.size(); ++i)
          facts += tag + "_" + parts[i] + " : " + read + "." + parts[i] + " = " +
                   num(x.at(i + 1)) + " := rfl\n";
        break;
      }
    }
  }
  if (!facts.empty())
    o += "/-! The numbers of the fields, one rewrite each, in the simp set of `shape_decide` "
         "(`shape_reads`). -/\n\n" + facts + "\n";
  if (!schema.facts_class.empty()) {
    std::string body;
    for (const auto &[field, proof] : schema.facts) body += "\n  " + field + " := " + proof;
    o += theorem("**The facts about the names** (`" + schema.facts_class + "`).",
                 "instance facts : " + schema.facts_class + " Program.program where" + body);
  }
  // The facts about the names alone, each decided at the numerals.
  // `NN.` is the instance as the schema's own class (a V1 extension's parent).
  const std::string own = d.naming.cls == schema.schema
      ? "names."
      : "names.to" + schema.schema.substr(schema.schema.rfind('.') + 1) + ".";
  const bool v1 = !schema.schema_v1.empty() && d.naming.cls == schema.schema_v1;
  const bool redraw = !schema.schema_redraw.empty() && d.naming.cls == schema.schema_redraw;
  for (const NameFact &f : schema.name_facts) {
    if ((f.v1 && !v1) || (f.redraw && !redraw)) continue;
    std::string st = f.statement;
    for (size_t at = st.find("NN."); at != std::string::npos; at = st.find("NN.", at + own.size()))
      st.replace(at, 3, own);
    o += theorem(f.doc, "theorem " + f.name + " :\n    " + st + " :=\n  " + f.proof);
  }
  // The grid of source-role slots, its numbers and its facts.
  if (has_slots) {
    const std::vector<size_t> &x = d.naming.slots_numbers;
    o += theorem("**The source-role slots of `" + config(m) + "`.**",
                 "instance roleSlots : " + slots.cls + " Program.program where\n  " + slots.field +
                     " := " + d.naming.slots_term);
    const std::string read = "roleSlots." + slots.field;
    const std::string tag = "@[shape_reads] theorem " + slots.field;
    std::string nums = tag + "_val : (" + read + ".base : Nat) = " + num(x.at(0)) + " := rfl\n";
    const char *parts[] = {"rowStride", "rows", "stride", "count"};
    for (size_t i = 0; i < 4; ++i)
      nums += tag + "_" + parts[i] + " : " + read + "." + parts[i] + " = " + num(x.at(i + 1)) +
              " := rfl\n";
    o += nums + "\n";
    if (!slots.facts_class.empty()) {
      std::string body;
      for (const auto &[field, proof] : slots.facts) body += "\n  " + field + " := " + proof;
      o += theorem("**The source-role slots are a regular grid** (`" + slots.facts_class + "`).",
                   "instance roleSlotsFacts : " + slots.facts_class + " Program.program where" +
                       body);
    }
  }
  return {"Names", title, o + "end " + ns + "\n"};
}

// The module PredicateRoles of the export D, when its naming schema has the
// realization's predicates: the roles of the program's predicates and
// values, in order, as data. The check leaf of the same name proves them
// the program's.
inline std::optional<ProofModule> predicate_roles_module(const ProofModuleData &d) {
  using plan_proofs_internal::config;
  using plan_proofs_internal::data_module_text;
  using plan_proofs_internal::theorem;
  if (d.naming.predicate_roles.empty()) return std::nullopt;
  const ExportMeta &m = d.meta;
  auto list = [](const std::vector<std::string> &xs) {
    std::string s = "[";
    for (size_t i = 0; i < xs.size(); ++i) s += (i ? ", " : "") + xs[i];
    return s + "]";
  };
  const std::string title = "# The roles of `" + config(m) + "`";
  return ProofModule{
      "PredicateRoles", title,
      data_module_text(
          m, {lean_module_name(m, "Program")}, title,
          "The roles of the predicates and the values of `" + lean_namespace(m, "Program") +
              ".program`, in order, as data (the check leaf `" +
              check_module_name(m, "PredicateRoles") + "` proves them the program's).",
          lean_namespace(m, "PredicateRoles"), "RealizedProgram",
          theorem("**The roles of the program's predicates**, in order.",
                  "def predicateRoles : List PredRole :=\n  " + list(d.naming.predicate_roles)) +
              theorem("**The roles of the program's values**, in order.",
                      "def valueRoles : List ValueRole :=\n  " + list(d.naming.value_roles)))};
}

// The check leaf PredicateRoles of the export D, in the check source tree
// ROOT (the same text in both trees): the program's predicates' and values'
// roles are the lists of the module PredicateRoles, decided by the kernel
// at the program, which it imports with `import all`.
inline ProofModule predicate_roles_check_module(const ProofModuleData &d, const char *root) {
  using plan_proofs_internal::config;
  using plan_proofs_internal::data_module_text;
  using plan_proofs_internal::theorem;
  const ExportMeta &m = d.meta;
  const std::string title = "# The roles of `" + config(m) + "`, checked";
  const std::string roles = lean_namespace(m, "PredicateRoles");
  return {"PredicateRoles", title,
          plan_proofs_internal::with_import_all(
              data_module_text(
                  m, {lean_module_name(m, "PredicateRoles")}, title,
                  "The roles of the program's predicates and values are the lists `" + roles +
                      ".predicateRoles` and `" + roles +
                      ".valueRoles`, decided by the kernel in a module of its own.",
                  check_module_name(m),
                  "GordieHowe RealizedProgram GordieHowe.Generated." + lean_name(m),
                  theorem("**The predicates' roles** are `PredicateRoles.predicateRoles`.",
                          "theorem predicateRolesOk :\n    (Program.program.predicates.map "
                          "Predicate.role == PredicateRoles.predicateRoles) = true := by\n"
                          "  decide +kernel") +
                      theorem("**The values' roles** are `PredicateRoles.valueRoles`.",
                              "theorem valueRolesOk :\n    (Program.program.values.map "
                              "Value.role == PredicateRoles.valueRoles) = true := by\n"
                              "  decide +kernel")),
              {lean_module_name(m, "Program")}),
          root};
}

// The program's redraws as a Lean list of pairs, `[(1, 4), (0, 5)]`.
inline std::string redraws_term(const ResolvedNaming &n) {
  std::string s = "[";
  for (size_t i = 0; i < n.program_redraws.size(); ++i)
    s += (i ? ", (" : "(") + std::to_string(n.program_redraws[i].first) + ", " +
         std::to_string(n.program_redraws[i].second) + ")";
  return s + "]";
}

// The check leaf Redraws of the export D, where its naming holds the
// schema's redraws, in the check source tree ROOT (the same text in both
// trees): the program's redraws are the list the export read, decided by
// the kernel at the program, which it imports with `import all`.
inline ProofModule redraws_check_module(const ProofModuleData &d, const char *root) {
  using plan_proofs_internal::config;
  using plan_proofs_internal::data_module_text;
  using plan_proofs_internal::theorem;
  const ExportMeta &m = d.meta;
  const std::string title = "# The redraws of `" + config(m) + "`, checked";
  return {"Redraws", title,
          plan_proofs_internal::with_import_all(
              data_module_text(
                  m, {lean_module_name(m, "Program")}, title,
                  "The program's redraws (`RealizedProgram.redraws`: each a challenge and the "
                  "challenge of its second draw) are the list the export read, decided by the "
                  "kernel in a module of its own.",
                  check_module_name(m),
                  "GordieHowe RealizedProgram GordieHowe.Generated." + lean_name(m),
                  theorem("**The program's redraws**, in order.",
                          "theorem redrawsOk :\n    (Program.program.redraws == " +
                              redraws_term(d.naming) + ") = true := by\n  decide +kernel")),
              {lean_module_name(m, "Program")}),
          root};
}

// The module NameFacts of the export D: the facts at the names that read
// more than the program's text. The program's source challenges are the
// members of the schema's source-challenge field (from the program's
// well-formedness, the checked conditions of the module Core, and its source
// challenges' shape fact), where the export has the modules Certified and
// ShapeFacts; the realization's predicates are the members of their field
// (from the roles' check leaf), where the schema has that field. At the
// redraw extension: the program's redraws (from their check leaf), each of
// the schema's redrawn challenges drawn again as its copy, and, where the
// export has the module ShapeFacts, the copy's value its challenge in its
// field.
inline std::optional<ProofModule> name_facts_module(const ProofModuleData &d, bool certified) {
  using plan_proofs_internal::config;
  using plan_proofs_internal::header;
  using plan_proofs_internal::theorem;
  const ResolvedNamingField *sources = nullptr, *realization = nullptr;
  for (size_t i = 0; i < d.naming.schema.fields.size(); ++i)
    if (d.naming.schema.fields[i].form == NamingField::Form::kSourceChallenges && certified)
      for (const ResolvedNamingField &f : d.naming.fields)
        if (f.field == d.naming.schema.fields[i].field) sources = &f;
  for (const ResolvedNamingField &f : d.naming.fields)
    if (f.realization) realization = &f;
  const bool redraws = !d.naming.redraws.empty();
  if (sources == nullptr && realization == nullptr && !redraws) return std::nullopt;
  // The challenge fields' facts read the shape facts, where the export has them.
  const bool chals = certified && !d.chal_facts.empty();
  const ExportMeta &m = d.meta;
  const std::string ns = lean_namespace(m, "NameFacts");
  const std::string title = "# The facts at the names of `" + config(m) + "`";
  std::vector<std::string> imports = {lean_module_name(m, "Names")};
  if (sources) {
    imports.push_back(lean_module_name(m, "Core"));
    imports.push_back(lean_module_name(m, "ShapeFacts"));
  }
  if (realization) {
    imports.push_back(lean_module_name(m, "PredicateRoles"));
    imports.push_back(check_module_name(m, "PredicateRoles"));
  }
  // A redraw's value facts read the shape facts, where the export has them.
  const bool redraw_values = redraws && certified && d.redraw_facts.size() == d.naming.redraws.size();
  if (chals && !sources && !redraw_values) imports.push_back(lean_module_name(m, "ShapeFacts"));
  if (redraws) {
    if (redraw_values && !sources) imports.push_back(lean_module_name(m, "ShapeFacts"));
    if (redraw_values) imports.push_back("GordieHowe.Language.RealizedProgram.ValueShape");
    imports.push_back(check_module_name(m, "Redraws"));
  }
  std::string o = header(m, imports, title, {},
                         "The facts at the names (`" + lean_namespace(m, "Names") +
                             ".names`) that read the program's checked data.",
                         false);
  o += "namespace " + ns + "\n\nopen RealizedProgram " + lean_namespace(m, "Program") + "\n\n";
  if (sources)
    o += theorem("**The program's source challenges are the field `" + sources->field +
                     "`'s members.**",
                 "theorem isSourceChal_iff {j : Nat} :\n"
                 "    Program.program.IsSourceChal j ↔\n"
                 "      j ∈ Names.names." + sources->field + ".map RealizedProgram.Id.val := by\n"
                 "  rw [Program.program.isSourceChal_iff_mem_sourceChallengeIds checked.wellFormed,\n"
                 "    ShapeFacts.source_challenges]\n"
                 "  rfl");
  if (realization) {
    const std::string chk = check_module_name(m);
    const std::string n = std::to_string(d.naming.predicate_roles.size());
    const std::string f = "Names.names." + realization->field;
    const std::string vrole = "PredicateRoles.valueRoles.getD v (default : Value).role";
    o += theorem("**The predicates' roles** are `PredicateRoles.predicateRoles`.",
                 "theorem predicates_role :\n    Program.program.predicates.map Predicate.role = "
                 "PredicateRoles.predicateRoles :=\n  eq_of_beq " + chk + ".predicateRolesOk");
    o += theorem("**The values' roles** are `PredicateRoles.valueRoles`.",
                 "theorem values_role :\n    Program.program.values.map Value.role = "
                 "PredicateRoles.valueRoles :=\n  eq_of_beq " + chk + ".valueRolesOk");
    o += theorem("**Predicate `p`'s role**, from the table.",
                 "theorem predicate_role (p : Nat) :\n    (Program.program.predicate p).role =\n"
                 "      PredicateRoles.predicateRoles.getD p (default : Predicate).role := by\n"
                 "  rw [Program.program.predicate_eq_getD, ← List.getD_map (f := Predicate.role),\n"
                 "    predicates_role]");
    o += theorem("**Value `v`'s role**, from the table.",
                 "theorem value_role (v : Nat) :\n    (Program.program.value v).role = " + vrole +
                     " := by\n"
                     "  rw [Program.program.value_eq_getD, ← List.getD_map (f := Value.role), values_role]");
    o += theorem("**The program's number of predicates.**",
                 "theorem predicates_length : Program.program.predicates.length = " + n +
                     " := by\n  rw [← List.length_map Predicate.role, predicates_role]\n  decide +kernel");
    o += theorem("**Whether a role is the realization's**: of role realization, or the type "
                 "check of a value that is not a source value.",
                 "def realizationRole : PredRole → Bool\n"
                 "  | .realization _ => true\n"
                 "  | .type v => PredicateRoles.valueRoles.getD v (default : Value).role != .source\n"
                 "  | .source => false");
    o += theorem("`realizationRole` decides the realization's roles.",
                 "theorem realizationRole_iff (r : PredRole) :\n"
                 "    realizationRole r = true ↔\n"
                 "      (∃ q, r = .realization q) ∨ ∃ v, r = .type v ∧ " + vrole +
                     " ≠ .source := by\n"
                     "  cases r <;> simp [realizationRole]");
    o += theorem("**The realization's predicates are the field `" + realization->field +
                     "`'s members.**",
                 "theorem " + realization->field + "_mem_iff {p : Nat} :\n"
                 "    p ∈ " + f + ".map Id.val ↔\n"
                 "      p < Program.program.predicates.length ∧\n"
                 "        ((∃ q, (Program.program.predicate p).role = .realization q) ∨\n"
                 "          ∃ v, (Program.program.predicate p).role = .type v ∧\n"
                 "            (Program.program.value v).role ≠ .source) := by\n"
                 "  have h : " + f + ".map Id.val = (List.range " + n + ").filter fun p =>\n"
                 "      realizationRole (PredicateRoles.predicateRoles.getD p "
                 "(default : Predicate).role) := by\n"
                 "    decide +kernel\n"
                 "  simp only [predicates_length, predicate_role, value_role, "
                 "← realizationRole_iff, h,\n"
                 "    List.mem_filter, List.mem_range]");
  }
  if (redraws) {
    o += theorem("**The program's redraws**, from their check.",
                 "theorem redraws_eq : Program.program.redraws = " + redraws_term(d.naming) +
                     " :=\n  eq_of_beq " + check_module_name(m) + ".redrawsOk");
    for (size_t i = 0; i < d.naming.redraws.size(); ++i) {
      const ResolvedRedraw &r = d.naming.redraws[i];
      const std::string chal = "Names.names." + r.spec.chal, copy = "Names.names." + r.spec.copy;
      o += theorem("**The challenge `" + r.spec.chal + "` is drawn again as `" + r.spec.copy +
                       "`.**",
                   "theorem redrawOf_" + r.spec.chal + " :\n    Program.program.redrawOf " + chal +
                       " = some (" + copy + " : Nat) := by\n"
                       "  rw [RealizedProgram.redrawOf, redraws_eq]\n  rfl");
      if (!redraw_values || r.spec.copy_value.empty()) continue;
      const ProofModuleData::RedrawFacts &f = d.redraw_facts[i];
      const std::string value = "Names.names." + r.spec.copy_value;
      o += theorem("**The value `" + r.spec.copy_value + "` is the challenge `" + r.spec.copy +
                       "`.**",
                   "theorem " + r.spec.copy_value + "_kind :\n    (Program.program.value " + value +
                       ").kind = .challenge " + copy + " :=\n  ShapeFacts." + f.kind);
      o += theorem("**The challenge `" + r.spec.copy + "` lies in the field of its value.**",
                   "theorem " + r.spec.copy_value + "_field :\n    Program.program.chalField " +
                       copy + " = Program.program.valueField " + value + " :=\n  ShapeFacts." +
                       f.full + ".2.2.1.trans\n    (valueShape_field ShapeFacts." + f.header +
                       ".2).symm");
    }
  }
  if (chals)
    for (const ProofModuleData::ChalFacts &c : d.chal_facts) {
      const std::string chal = "(Program.program.challenge Names.names." + c.field + ")";
      o += theorem("**The challenge `" + c.field + "` has " + std::to_string(c.size) +
                       (c.size == 1 ? " coordinate.**" : " coordinates.**"),
                   "theorem " + c.field + "_size : " + chal + ".size = " +
                       std::to_string(c.size) + " :=\n  ShapeFacts." + c.full + ".2.2.2");
      o += theorem("**The challenge `" + c.field + "` is drawn from its whole field.**",
                   "theorem " + c.field + "_sampler : " + chal + ".sampler = .full :=\n  ShapeFacts." +
                       c.full + ".2.1");
      o += theorem("**The challenge `" + c.field + "` lies in field " +
                       std::to_string(c.chal_field) + ".**",
                   "theorem " + c.field + "_field :\n    Program.program.chalField Names.names." +
                       c.field + " = " + std::to_string(c.chal_field) + " :=\n  ShapeFacts." +
                       c.full + ".2.2.1");
    }
  return ProofModule{"NameFacts", title, o + "end " + ns + "\n"};
}

// The module Reads of the export D, when its naming schema names objects to
// read (naming_reads_of): one numeral-keyed rewrite per part of an object
// the frontends read, in `shape_decide`'s simp set (`shape_reads`), each
// proved from a shape fact, then the values' kind facts given `shape_reads`.
// It imports the certified program and its shape facts.
inline std::optional<ProofModule> reads_module(const ProofModuleData &d) {
  using plan_proofs_internal::config;
  using plan_proofs_internal::header;
  if (d.reads.empty()) return std::nullopt;
  const ExportMeta &m = d.meta;
  const std::string root = "GordieHowe.Generated." + lean_name(m);
  const std::string ns = lean_namespace(m, "Reads");
  const std::string title = "# The reads of `" + config(m) + "`";
  std::string o = header(m,
                         {lean_module_name(m, "Certified"), lean_module_name(m, "ShapeFacts"),
                          "GordieHowe.Language.RealizedProgram.ShapeReads"},
                         title, {},
                         "One rewrite per part of a value or predicate the frontends read, each from "
                         "a checked shape fact, keyed by the object's position. `shape_decide` "
                         "rewrites a goal over the program with them and decides the closed goal "
                         "that is left, which reads no program table.",
                         false);
  o += "namespace " + ns + "\n\nopen RealizedProgram\nopen " + root + "\nopen " + root +
       ".Program (program)\nopen ShapeFacts\n\n";
  for (const ProofModuleData::Read &r : d.reads)
    o += "@[shape_reads] theorem " + r.name + " : " + r.statement + " :=\n  " + r.proof + "\n\n";
  for (const std::string &k : d.reads_kinds) o += "attribute [shape_reads] " + k + "\n";
  if (!d.reads_kinds.empty()) o += "\n";
  return ProofModule{"Reads", title, o + "end " + ns + "\n"};
}

// The proof modules of the export D, in write order (a module imports only
// modules before it, the data modules plan_export.h and plan_program.h write,
// or the GKR modules emit_tables writes): the certificates, the structure
// records, the nodes containing `1`,
// the shapes, and the program's data and check modules
// (program_data_modules) with the shapes' condition when the library has the
// export's fields and tableaus.
inline std::vector<ProofModule> proof_modules(const ProofModuleData &d) {
  const ExportMeta &m = d.meta;
  std::vector<ProofModule> out;
  out.push_back(cert_module(d));
  out.push_back(structure_module(d));
  out.push_back(honest_nodes_module(d));
  if (!d.source_roles.empty()) out.push_back(source_roles_module(d));
  if (!d.shape_facts.empty()) out.push_back(shapes_module(d));
  if (!d.naming.schema.fields.empty()) out.push_back(names_module(d));
  // The parameters are written for every configuration whose domains have
  // opening parameters, also where the library lacks a field or a check.
  if (std::optional<ProofModule> params = params_module(d)) out.push_back(std::move(*params));
  const SystemPlan sp = system_plan(d);
  if (!sp.ok) return out;
  for (ProofModule &mod : program_data_modules(d, sp)) out.push_back(std::move(mod));
  if (!d.source_roles.empty()) out.push_back(source_role_facts_module(d));
  if (!d.shape_facts.empty())
    for (ProofModule &mod : shape_check_modules(d)) out.push_back(std::move(mod));
  // The facts at the names that read the certified program and its shapes.
  auto has = [&](const char *leaf) {
    return std::any_of(out.begin(), out.end(), [&](const ProofModule &x) { return x.leaf == leaf; });
  };
  if (has("Names")) {
    if (std::optional<ProofModule> roles = predicate_roles_module(d)) {
      out.push_back(std::move(*roles));
      out.push_back(predicate_roles_check_module(d, plan_proofs_internal::kKernelCheckRoot));
      out.push_back(predicate_roles_check_module(d, plan_proofs_internal::kNativeCheckRoot));
    }
    if (!d.naming.redraws.empty()) {
      out.push_back(redraws_check_module(d, plan_proofs_internal::kKernelCheckRoot));
      out.push_back(redraws_check_module(d, plan_proofs_internal::kNativeCheckRoot));
    }
    if (std::optional<ProofModule> facts =
            name_facts_module(d, has("Certified") && has("ShapeFacts")))
      out.push_back(std::move(*facts));
    if (has("Certified") && has("ShapeFacts"))
      if (std::optional<ProofModule> reads = reads_module(d)) out.push_back(std::move(*reads));
  }
  return out;
}

// The packing descriptors' queries of D's fields (ProofModuleData's
// packing_queries) from the compiled system CS: per field, its domains' tree
// edges, the node names of their committed cells and of their late values'
// pads (Lean `cellName` of `placeValueB`'s cells) with the degree the domain's
// tree gives each name, and their batches' (width, degree).
template <class S>
void packing_queries_of(const BasicCompiledSystem<S> &cs, ProofModuleData &d) {
  d.packing_queries.assign(d.fields.size(), {});
  auto add_unique = [](auto &v, const auto &x) {
    if (std::find(v.begin(), v.end(), x) == v.end()) v.push_back(x);
  };
  const auto &values = cs.program().values;
  for (size_t i = 0; i < d.domain_data.size(); ++i) {
    const ProofModuleData::Domain &dm = d.domain_data[i];
    if (dm.field >= d.fields.size()) continue;
    const ProofModuleData::Field &f = d.fields[dm.field];
    ProofModuleData::PackingQueries &q = d.packing_queries[dm.field];
    const bool char2 = f.characteristic == "2";
    // The tree's node of degree D, named as the packing edges name it.
    auto name_of = [&](size_t D) {
      if (D == f.degree) return f.name;
      if (char2 && D == 1) return std::string("bit");
      return std::string(char2 ? "GF(2^" : "GF(p^") + std::to_string(D) + ")";
    };
    const DomainPlan pl = cs.compiled_domain(i).plan();
    auto degree_of = [&](const std::string &name) {
      for (const auto &t : pl.tree)
        if (t.degree != 0 && name_of(t.degree) == name) return size_t(t.degree);
      return f.degree;
    };
    for (size_t k = 0; k < dm.edges.size(); ++k) {
      const std::string &e = dm.edges[k];
      add_unique(q.edges, e);
      const auto &bs = dm.edge_bases.at(k);
      bool seen = false;
      for (const auto &[e2, bs2] : q.bases)
        if (e2 == e) {
          seen = true;
          if (bs2 != bs)
            throw std::runtime_error("field " + f.name + "'s packing edge " + e +
                                     " has two stage bases in two domains");
        }
      if (!seen) q.bases.push_back({e, bs});
    }
    for (const auto &v : values) {
      if (v.domain != ir::Id(i) || v.size() == 0) continue;
      const bool cell = v.kind == ir::Value::kPriv || v.kind == ir::Value::kPadCopy ||
                        v.kind == ir::Value::kKeyPad;
      const bool late = v.kind == ir::Value::kLate && v.field == ir::kNone && v.phase >= 1;
      std::string name;
      if (cell) name = v.node;
      else if (late && !v.pad_space.full) name = v.pad_space.node;
      if (!name.empty()) add_unique(q.nodes, std::make_pair(name, degree_of(name)));
    }
    for (const auto &b : cs.program().batches)
      if (b.domain == ir::Id(i)) add_unique(q.skips, std::make_pair(b.width, b.degree));
  }
}

// The parameters module's data of the compiled system CS and its realized
// program's data P (params_module): the fields, each domain's packing and
// opening test, the hash and whether an opaque function takes arguments.
template <class S>
void params_data(const BasicCompiledSystem<S> &cs, const ProgramData &p,
                 ProofModuleData &d) {
  for (const auto &f : cs.program().fields)
    d.fields.push_back({f.name, f.characteristic, f.degree});
  for (size_t i = 0; i < cs.num_domains(); ++i) {
    const DomainPlan pl = cs.compiled_domain(i).plan();
    ProofModuleData::Domain dm;
    dm.name = cs.domain(i).name;
    dm.field = i < p.domain_fields.size() ? p.domain_fields[i] : 0;
    dm.rate = pl.rate;
    dm.t = pl.t;
    dm.block_enc = pl.block_enc;
    dm.reps = pl.ldt_reps;
    dm.r = pl.r;
    dm.N = pl.N;
    dm.k = pl.k;
    // The plan's masking `.split` (plan_export.h).
    dm.split = pl.list_radius && pl.split;
    dm.polynomial = pl.polynomial;
    dm.v2 = v2_format(cs.compiled_domain(i).v2_record());
    dm.agree = pl.agreement;
    if (pl.agreement != 0 && !pl.polynomial)
      dm.line = ligero_choice_detail::best_line_exhaustive(pl.N, pl.k, pl.agreement);
    auto codes = [](const std::vector<std::vector<uint8_t>> &v) {
      std::vector<std::string> out;
      for (const auto &b : v)
        out.push_back(program_builder_internal::BigNat::of_bytes(b.data(), b.size()).dec());
      return out;
    };
    for (const auto &t : pl.tree)
      if (t.degree != 0) {
        dm.edges.push_back(std::to_string(t.degree) + ":" +
                           std::to_string(t.parent_degree / t.degree) + ":" +
                           (t.squaring_chain ? "s" : "m"));
        dm.edge_bases.push_back({codes(t.basis), codes(t.dual)});
      }
    {
      // The packing tree's edges with the nodes' names as the plan writes
      // them (plan_export.h): the field's own name for its degree, `bit`
      // for GF(2), GF(2^D) or GF(p^D) otherwise.
      const bool char2 = cs.program().fields.at(dm.field).characteristic == "2";
      auto node = [&](size_t D) {
        if (D == pl.field_degree) return cs.domain(i).field_name();
        if (char2 && D == 1) return std::string("bit");
        return std::string(char2 ? "GF(2^" : "GF(p^") + std::to_string(D) + ")";
      };
      auto n = [](size_t x) { return std::to_string(x); };
      for (const auto &t : pl.tree)
        dm.packing.push_back(
            "{ child := " + plan_export_internal::str(node(t.degree)) + ", parent := " +
            plan_export_internal::str(node(t.parent_degree)) + ", mode := " +
            (t.squaring_chain ? ".squaringChain" : ".subfieldMasks") + ", degree := " +
            n(t.parent_degree / t.degree) + ", childDegree := " + n(t.degree) + " }");
      const V2DomainRecord v2 = cs.compiled_domain(i).v2_record();
      if (v2.eval.on) {
        // The four numbers the layout fixes; the record's others are
        // functions of them, which the export holds the plan's against.
        const auto &e = v2.eval;
        const std::string why = eval_definition_error(
            e.N, e.k, e.s, e.t, pl.block_enc, e.a, e.kappa, e.nu,
            e.first_restricted, e.blinding);
        if (!why.empty())
          plan_export_internal::export_fail("domain " + dm.name +
                                            ": the evaluation test's " + why);
        dm.eval = ".eval { N := " + n(e.N) + ", k := " + n(e.k) + ", s := " +
                  n(e.s) + ", t := " + n(e.t) + " }";
      }
    }
    for (const auto &x : pl.stream_points) {
      if (x.name == "stage:1") dm.stage_rows = x.rows;
    }
    dm.constraint_grant = pl.constraint_grant;
    d.domain_data.push_back(dm);
  }
  d.digest_bytes = S::Hash::kDigestSize;
  d.hash = plan_export_internal::hash_name<typename S::Hash>();
  for (const auto &v : p.values)
    if (v.kind == "opaque" && !v.args.empty()) d.opaque_args = true;
}

// The source challenges of CS with their error fractions' degrees (Lean
// `sourceErrors`, the figures module), in declaration order: a challenge's
// degree is the plan's charge recorded under its name, and a redraw's (the
// second challenge of a pair of the program's redraws) is 0, the Lean's
// (0, |K|): the round figure charges a redraw nothing, its gadget's error
// being the first draw's squared.
template <class S>
std::vector<ProofModuleData::SourceChallenge> source_challenges_of(
    const BasicCompiledSystem<S> &cs) {
  std::vector<ProofModuleData::SourceChallenge> out;
  const ir::Program &p = cs.program();
  for (size_t j = 0; j < p.challenges.size(); ++j) {
    const auto &c = p.challenges[j];
    if (c.role != ir::Challenge::Role::kSource) continue;
    Bound degree = 0;
    bool redraw = false;
    for (const auto &[first, second] : p.redraws)
      if (size_t(second) == j) redraw = true;
    if (!redraw)
      for (const auto &ch : cs.records().charges)
        if (ch.label == c.name) degree = ch.degree;
    out.push_back({j, size_t(c.field), bound_str(degree)});
  }
  return out;
}

// The numeral-keyed rewrites of the module Reads at program P (namespace
// ROOT of its export) for the objects the naming schema's reads name
// (NamingSchema::reads), each proved from the shape facts of the requested
// names IN (an object's first requested name): a value's index, size,
// field, type source, source-ness (a source value) and type; a shared
// expression's index and, for LEN_REFS, its length (by `shape_decide`); a
// predicate's index and source-ness (by its role) and, for BOOL_PREDS, its
// Boolean check; a value's empty node reads (committed, a bound or a bit view
// of a committed value); a full challenge's field, size and sampler; a
// domain's field; the program's numbers of shared expressions, phases (where
// requested) and predicates. Then each value's kind fact, given
// `shape_reads`. An error where an object has no requested name or a part
// has no form here, never a skipped object.
inline void naming_reads_of(const ir::Program &p, const ResolvedShapeInputs &in,
                            const ResolvedNaming &n, const std::string &root,
                            std::vector<ProofModuleData::Read> &out,
                            std::vector<std::string> &kinds) {
  using plan_export_internal::str;
  const NamingReads &spec = n.schema.reads;
  if (spec.values.empty() && spec.exprs.empty() && spec.preds.empty() && spec.chals.empty() &&
      spec.domains.empty() && spec.node_reads.empty())
    return;
  auto num = [](size_t x) { return std::to_string(x); };
  auto fail = [](const std::string &m) { throw std::runtime_error("reads: " + m); };
  // The identifiers the fields FIELDS hold, in increasing order, each once.
  auto ids_of = [&](const std::vector<std::string> &fields) {
    std::set<size_t> ids;
    for (const std::string &f : fields) {
      bool known = false;
      for (const NamingField &g : n.schema.fields) known = known || g.field == f;
      if (!known) fail("no field '" + f + "'");
      for (const ResolvedNamingField &r : n.fields)
        if (r.field == f) ids.insert(r.members.begin(), r.members.end());
    }
    return std::vector<size_t>(ids.begin(), ids.end());
  };
  // The first requested name of each object.
  auto first_names = [](const std::vector<size_t> &ids, const std::vector<std::string> &names) {
    std::map<size_t, std::string> m;
    for (size_t i = 0; i < ids.size(); ++i) m.emplace(ids[i], names.at(i));
    return m;
  };
  const auto vname = first_names(in.values, in.names.values);
  const auto pname = first_names(in.predicates, in.names.predicates);
  const auto ename = first_names(in.exprs, in.names.exprs);
  auto named = [&](const std::map<size_t, std::string> &m, size_t id, const char *kind) {
    auto it = m.find(id);
    if (it == m.end()) fail(std::string(kind) + " " + std::to_string(id) + " has no shape facts");
    return it->second;
  };
  auto vfact = [&](size_t v, const char *part) {
    return shape_fact_name("value", named(vname, v, "value"), part);
  };
  auto pfact = [&](size_t q, const char *part) {
    return shape_fact_name("predicate", named(pname, q, "predicate"), part);
  };
  auto add = [&](std::string name, std::string statement, std::string proof) {
    out.push_back({std::move(name), std::move(statement), std::move(proof)});
  };
  structure_records_internal::ivl::Mirror mirror(p);
  const std::vector<size_t> values = ids_of(spec.values);
  for (size_t v : values) {
    if (v >= p.values.size()) fail("value " + num(v) + " outside the program");
    const ir::Value &x = p.values[v];
    const std::string i = num(v), h = vfact(v, "header");
    add("lt" + i, i + " < program.values.length", h + ".1");
    add("size" + i, "(program.value " + i + ").size = " + num(x.size()),
        "valueShape_size " + h + ".2");
    add("field" + i, "program.valueField " + i + " = " + num(mirror.value_field(v)),
        "valueShape_field " + h + ".2");
    const std::string ts = x.type_source == ir::Value::TypeSource::kNode ? ".node"
        : x.type_source == ir::Value::TypeSource::kPred ? ".pred " + num(x.type_pred) : ".none";
    add("ts" + i, "(program.value " + i + ").typeSource = " + ts,
        "valueShape_typeSource " + h + ".2");
    if (x.owner == ir::kNone)
      add("src" + i, "program.IsSourceValue " + i, "valueShape_role " + h + ".2");
    const std::string type = x.type == ir::VType::kBit ? ".bit"
        : x.type == ir::VType::kSub ? ".sub " + str(x.sub) : ".field";
    add("type" + i, "(program.value " + i + ").type = " + type, vfact(v, "type") + ".2");
  }
  const std::vector<size_t> exprs = ids_of(spec.exprs);
  const std::vector<size_t> bools = ids_of(spec.bool_preds), preds = ids_of(spec.preds);
  for (size_t q : bools)
    if (std::find(preds.begin(), preds.end(), q) == preds.end())
      fail("Boolean check " + num(q) + " is no predicate read");
  for (size_t q : preds) {
    if (q >= p.predicates.size()) fail("predicate " + num(q) + " outside the program");
    const ir::Predicate &x = p.predicates[q];
    const std::string i = num(q), r = pfact(q, "role");
    add("plt" + i, i + " < program.predicates.length", r + ".1");
    const std::string st = "program.inSource (program.predicate " + i + ") = ";
    switch (x.role) {
      case ir::Predicate::Role::kSource:
        add("psrc" + i, st + "true", "program.inSource_of_source " + r + ".2");
        break;
      case ir::Predicate::Role::kRealization:
        add("psrc" + i, st + "false", "program.inSource_of_realization " + r + ".2");
        break;
      case ir::Predicate::Role::kType: {
        const bool source = p.values.at(x.owner).owner == ir::kNone;
        add("psrc" + i, st + (source ? "true" : "false"),
            std::string(source ? "program.inSource_of_type " : "program.inSource_of_type_realization ") +
                r + ".2 (valueShape_role " + vfact(x.owner, "header") + ".2)");
        break;
      }
    }
    if (std::find(bools.begin(), bools.end(), q) == bools.end()) continue;
    // Lean PredBody.boolCheck?: `.equal d (.mul (.leaf u) (.leaf u)) (.leaf u)`.
    const auto &l = p.nodes.at(x.lhs);
    const auto &rhs = p.nodes.at(x.rhs);
    if (x.body != ir::Predicate::kEqual || l.op != ir::Expr::kMul ||
        p.nodes.at(l.a).op != ir::Expr::kLeaf || p.nodes.at(l.b).op != ir::Expr::kLeaf ||
        rhs.op != ir::Expr::kLeaf || p.nodes.at(l.a).x != rhs.x || p.nodes.at(l.b).x != rhs.x)
      fail("predicate " + i + " is no Boolean check");
    add("bool" + i,
        "(program.predicate " + i + ").body.boolCheck? = some ⟨" + num(x.domain) + ", " +
            num(rhs.x) + "⟩",
        "by\n    obtain ⟨t, ht⟩ := " + pfact(q, "body") +
            "\n    rw [ht]\n    simp [PredBody.boolCheck?]");
  }
  for (size_t v : ids_of(spec.node_reads)) {
    const ir::Value &x = p.values.at(v);
    std::string proof;
    if (x.kind == ir::Value::kPriv) proof = "nodeReads_of_priv " + vfact(v, "kind") + " _";
    else if (x.kind == ir::Value::kBound) proof = "nodeReads_of_bound " + vfact(v, "kind") + " _";
    else if (x.kind == ir::Value::kBits && p.values.at(x.ref).kind == ir::Value::kPriv)
      proof = "nodeReads_of_bits_priv " + vfact(v, "kind") + " " + vfact(x.ref, "kind") + " _";
    else fail("value " + num(v) + "'s node reads have no form here");
    add("reads" + num(v), "program.nodeReads program.fuel " + num(v) + " = []", proof);
  }
  for (size_t k : exprs) {
    if (k >= p.exprs.size()) fail("shared expression " + num(k) + " outside the program");
    add("elt" + num(k), num(k) + " < program.exprs.length",
        "expr_lt_of_ne_default (by rw [" +
            shape_fact_name("expr", named(ename, k, "shared expression"), "eq") + "]; decide)");
  }
  for (size_t d : ids_of(spec.domains)) {
    if (d >= p.domains.size()) fail("domain " + num(d) + " outside the program");
    add("domainField" + num(d), "program.domainField " + num(d) + " = " + num(p.domains[d].field),
        root + ".core.fieldTable.domainField_eq " + num(d) + " (by decide)");
  }
  add("exprs_len", "program.exprs.length = " + num(p.exprs.size()), "exprs_length");
  const std::vector<size_t> chals = ids_of(spec.chals);
  for (size_t j : chals)
    if (p.challenges.at(j).sampler != ir::Challenge::Sampler::kFull)
      fail("challenge " + num(j) + " is not full");
  auto full = [&](size_t j) { return shape_fact_name("challenge", p.challenges.at(j).name, "full"); };
  for (size_t j : chals)
    add("chalField" + num(j), "program.chalField " + num(j) + " = " + num(p.challenges[j].field),
        full(j) + ".2.2.1");
  for (size_t j : chals)
    add("chalSize" + num(j), "(program.challenge " + num(j) + ").size = " + num(p.challenges[j].size),
        full(j) + ".2.2.2");
  for (size_t j : chals)
    add("chalSampler" + num(j), "(program.challenge " + num(j) + ").sampler = .full",
        full(j) + ".2.1");
  if (in.names.phase_count) add("phases", "program.phases = " + num(p.phases), "phases_count");
  add("predicates_len", "program.predicates.length = " + num(p.predicates.size()),
      "predicates_length");
  // The lengths, in the fields' order (each proof reads the reads before it).
  std::vector<size_t> lens;
  for (const std::string &f : spec.len_refs)
    for (size_t k : ids_of({f}))
      if (std::find(lens.begin(), lens.end(), k) == lens.end()) lens.push_back(k);
  for (size_t k : lens) {
    if (std::find(exprs.begin(), exprs.end(), k) == exprs.end())
      fail("the length of shared expression " + num(k) + " reads no index");
    add("lenRef" + num(k),
        "program.exprLen (.ref " + num(k) + ") = " + num(p.nodes.at(p.exprs.at(k)).n),
        "by\n    rw [exprLen_ref " + root + ".core.wellFormed.refsOrdered elt" + num(k) +
            ", " + shape_fact_name("expr", named(ename, k, "shared expression"), "eq") +
            "]\n    shape_decide");
  }
  for (size_t v : values) kinds.push_back(vfact(v, "kind"));
}

// The proof modules' data for the compiled system CS and its realized
// program P (build_program(cs, meta)); SOURCES, the programs at META's
// profile of the configurations whose parts CS declares it holds
// (append_embedding_facts).
template <class S>
ProofModuleData proof_module_data(const BasicCompiledSystem<S> &cs,
                                  const ExportMeta &meta,
                                  const ProgramData &p,
                                  const EmbeddingSources &sources = {}) {
  // The proof modules read the compile's certificates and V2 records,
  // which a runtime file does not hold: a loaded system is refused.
  if (cs.loaded())
    throw std::runtime_error(
        "proof modules export: the system was loaded from a runtime file; an "
        "export needs the system compiled");
  ProofModuleData d;
  d.meta = meta;
  const ir::Certificates certs = export_certificates(cs);
  const auto structure = build_structure(cs, p, certs);
  d.structure_ghc = ghc::structure_file(cs.program(), structure);
  d.member_values = structure.member_values;
  d.cert_ghc = ghc::program_cert_file(certs, cs.program());

  for (const ir::Predicate &q : cs.program().predicates)
    if (q.body == ir::Predicate::kMod && q.mod.form == ir::ModForm::kField) d.field_form = true;
  // Lean cellNodeInB reads a committed cell's node in its domain's field,
  // natTypedInB a subfield type in the value's field (valueField).
  auto field_of = [&](const ProgramData::Value &v) {
    return v.field != SIZE_MAX ? v.field : p.domain_fields.at(v.domain);
  };
  auto add = [&](size_t f, const std::string &node) {
    const std::pair<size_t, std::string> n{f, node};
    if (std::find(d.one_nodes.begin(), d.one_nodes.end(), n) ==
        d.one_nodes.end())
      d.one_nodes.push_back(n);
  };
  for (const auto &v : p.values) {
    if (!v.node_name.empty()) add(field_of(v), v.node_name);
    if (v.type.rfind(".sub \"", 0) == 0)
      add(field_of(v), v.type.substr(6, v.type.size() - 7));
  }
  std::stable_sort(
      d.one_nodes.begin(), d.one_nodes.end(),
      [](const auto &a, const auto &b) { return a.first < b.first; });
  // The parameters' data.
  params_data(cs, p, d);
  d.phases = cs.program().phases;
  d.sealed = cs.sealed();
  d.source_challenges = source_challenges_of(cs);
  d.challenges = cs.program().challenges.size();
  for (const auto &c : p.circuits) d.circuit_domains.push_back(c.domain);
  for (const auto &c : cs.program().circuits) d.circuit_names.push_back(c.name);
  for (const auto &q : cs.program().predicates)
    if (q.link) d.linked = true;
  d.source_roles = p.source_metadata.roles;
  d.naming = p.source_metadata.naming;
  const auto &named = p.source_metadata.shapes;
  if (!named.values.empty() || !named.predicates.empty() || !named.exprs.empty() ||
      !named.equal_headers.empty() || !named.private_field_sources.empty() ||
      !named.families.empty()) {
    d.shape_facts = named_shape_facts_of(cs.program(), named);
    std::map<std::string, std::vector<size_t>> embedding_chals;
    append_embedding_facts(meta, named.names.embeddings, cs.program(), sources, d.shape_facts,
                           &embedding_chals);
    resolve_embedding_challenges(d.naming, embedding_chals);
    if (!d.naming.cls.empty())
      naming_reads_of(cs.program(), named, d.naming, "GordieHowe.Generated." + lean_name(meta),
                      d.reads, d.reads_kinds);
    // Each scalar challenge field drawn whole: its challenge's full-sampler
    // shape fact, by the challenge's name.
    for (const ResolvedNamingField &f : d.naming.fields) {
      if (f.kind != NamingField::Kind::kChal || f.shape != ResolvedNamingField::Shape::kScalar)
        continue;
      const auto &ch = cs.program().challenges.at(f.numbers.at(0));
      if (ch.sampler != ir::Challenge::Sampler::kFull) continue;
      d.chal_facts.push_back({f.field, shape_fact_name("challenge", ch.name, "full"), ch.field,
                              ch.size});
    }
    // Each redraw's copy value's shape facts, by its requested name.
    for (const ResolvedRedraw &r : d.naming.redraws) {
      ProofModuleData::RedrawFacts f;
      if (r.copy_value != SIZE_MAX) {
        const auto at = std::find(named.values.begin(), named.values.end(), r.copy_value);
        if (at == named.values.end())
          throw std::runtime_error("names: the redraw's value " + std::to_string(r.copy_value) +
                                   " has no shape facts");
        const std::string &name = named.names.values.at(size_t(at - named.values.begin()));
        f = {shape_fact_name("value", name, "kind"), shape_fact_name("value", name, "header"),
             shape_fact_name("challenge", cs.program().challenges.at(r.copy).name, "full")};
      }
      d.redraw_facts.push_back(std::move(f));
    }
  }
  for (const auto &q : p.predicates) {
    const size_t at = q.body.find(".macConv ");
    if (at != std::string::npos && d.mac_field == SIZE_MAX) {
      size_t v = 0, i = at + 9;
      while (i < q.body.size() && std::isdigit(static_cast<unsigned char>(q.body[i])))
        v = 10 * v + size_t(q.body[i++] - '0');
      if (v < p.values.size()) d.mac_field = field_of(p.values[v]);
    }
    if (q.kind == "mod" && q.body.find("form := .field") != std::string::npos &&
        q.domain < p.domain_fields.size()) {
      const size_t f = p.domain_fields[q.domain];
      if (std::find(d.field_form_fields.begin(), d.field_form_fields.end(), f) ==
          d.field_form_fields.end())
        d.field_form_fields.push_back(f);
    }
  }
  packing_queries_of(cs, d);
  d.selections = table_selection_certs(cs.program(), cs.records().table_selections);
  return d;
}

// DIR/<module path>.lean of META's proof module MOD, as lean_module_file
// (the file's title is MOD's); a check module's below its source tree
// (DIR/Check/Native/GordieHoweCheck/<P>.lean).
inline std::string lean_proof_file(const std::string &dir,
                                   const ExportMeta &meta,
                                   const ProofModule &mod) {
  if (mod.root.empty()) return lean_module_file(dir, meta, mod.leaf, {mod.title});
  std::string l = check_module_name(meta, mod.leaf);
  std::replace(l.begin(), l.end(), '.', '/');
  return lean_file_at(dir, mod.root + "/" + l, meta, {mod.title});
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_PLAN_PROOFS_H_
