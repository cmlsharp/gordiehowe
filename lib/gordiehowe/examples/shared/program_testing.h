// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: test support for the realized-program export
// (compiler/plan_program.h), shared by the examples' plan exports and
// their ProgramExport tests:
//   write_program   the program module DIR/<lean_program_module>.lean
//   write_plan      the plan module DIR/<lean_plan_module>.lean, the
//                   program module and the proof modules
//                   (compiler/plan_proofs.h) beside it, and each
//                   emitted GKR circuit's export (compiler/emit_export.h)
//                   beside them: its binary certificate GKR/<domain>.ghc,
//                   its Lean modules GKR/<domain>.lean and GKR/<domain>/,
//                   and its certificate text GKR/<domain>.cert
//   check_v2_modules  the files of a V2 system's export: the modules whose
//                   text does not depend on the forms, and the absence of
//                   the tableaus' modules
//   program_problems  the program's structural checks and its index maps
//                   decoded against their explicit entries
//   check_program   program_problems as test failures

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_PROGRAM_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_PROGRAM_TESTING_H_

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/description_fields.h"
#include "gordiehowe/compiler/emit_export.h"
#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/plan_program.h"
#include "gordiehowe/compiler/plan_proofs.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::examples {

// The form of expression node ID of program P, without the program's
// numbering: its tree with each shared entry marked where it is read
// (`ref{..}`), a leaf by its value's name (a constant by its entries), an
// index map, a coefficient, an operator and a linear map by their contents. Two programs state an
// expression in one form (the same tree and the same sharing) exactly when
// these are equal.
inline std::string expr_form(const ir::Program &p, ir::Id id,
                             std::map<ir::Id, std::string> &memo) {
  if (id == ir::kNone || id >= p.nodes.size()) return "?";
  if (auto it = memo.find(id); it != memo.end()) return it->second;
  const ir::Expr &n = p.nodes[id];
  // A value by its name; a constant, whose name the compiler numbers, by
  // its entries.
  auto value = [&](ir::Id v) {
    if (v == ir::kNone || v >= p.values.size()) return std::string("-");
    const ir::Value &x = p.values[v];
    if (x.kind != ir::Value::kConstant) return x.name;
    std::string c = "const";
    for (const auto &e : x.entries) c += " " + std::string(e);
    return c;
  };
  auto coef = [&](ir::Id c) {
    const ir::Coef &x = p.coefs.at(c);
    return x.is_const ? std::string(x.c)
                      : value(x.v) + "@" + std::to_string(x.i);
  };
  auto sub = [&](ir::Id x) { return expr_form(p, x, memo); };
  std::string out;
  switch (n.op) {
    case ir::Expr::kLeaf:
      out = "v(" + value(ir::Id(n.x)) + ")";
      break;
    case ir::Expr::kAdd:
      out = "add(" + sub(n.a) + "," + sub(n.b) + ")";
      break;
    case ir::Expr::kSub:
      out = "sub(" + sub(n.a) + "," + sub(n.b) + ")";
      break;
    case ir::Expr::kMul:
      out = "mul(" + sub(n.a) + "," + sub(n.b) + ")";
      break;
    case ir::Expr::kConcat:
      out = "concat(" + sub(n.a) + "," + sub(n.b) + ")";
      break;
    case ir::Expr::kScale:
      out = "scale[" + coef(ir::Id(n.x)) + "](" + sub(n.a) + ")";
      break;
    case ir::Expr::kReindex: {
      std::string m;
      for (size_t i : p.index_maps.at(n.x)) m += std::to_string(i) + " ";
      out = "reindex[" + m + "](" + sub(n.a) + ")";
      break;
    }
    case ir::Expr::kLinear: {
      std::string m;
      for (const auto &row : p.linears.at(n.x)) {
        for (const auto &[col, c] : row)
          m += std::to_string(col) + ":" + coef(c) + " ";
        m += ";";
      }
      out = "linear[" + m + "](" + sub(n.a) + ")";
      break;
    }
    case ir::Expr::kProd:
      out = "prod[" + std::to_string(n.x) + "](" + sub(n.a) + ")";
      break;
    case ir::Expr::kMux:
      out = "mux(" + sub(n.a) + "," + sub(n.b) + "," + sub(n.c) + ")";
      break;
    case ir::Expr::kApply: {
      std::string m;
      for (ir::Id o = ir::Id(n.x); o != ir::kNone && o < p.ops.size();
           o = p.ops[o].inner) {
        const ir::NamedOp &op = p.ops[o];
        m += std::to_string(int(op.kind)) + "/" + value(op.value) + "/" +
             std::string(op.elt) + "/" + (op.ntt_form ? "t" : "c") +
             (op.natural_order ? "n" : "s");
        for (size_t x : op.nats) m += "," + std::to_string(x);
        for (size_t x : op.taps) m += "|" + std::to_string(x);
        m += ";";
      }
      out = "apply[" + m + "](" + sub(n.a) + ")";
      break;
    }
    case ir::Expr::kRef:
      out = "ref{" + (n.x < p.exprs.size() ? sub(p.exprs[n.x]) : "?") + "}";
      break;
    case ir::Expr::kLogic: {
      out = "logic[" + std::to_string(int(n.logic)) + "," +
            std::to_string(n.x) + "](";
      for (ir::Id x : n.args) out += sub(x) + ",";
      out += ")";
      break;
    }
  }
  out += ":" + std::to_string(n.n);
  return memo[id] = out;
}

// A second draw changes no form of its gadget's first copy: each predicate
// of PLAIN (the program without the second draws) named GADGET or
// GADGET.<..>, for the gadgets drawn twice in WITH, is a predicate of WITH
// with both sides in the same form (expr_form). Returns the predicates
// compared.
inline size_t expect_first_copies_unchanged(
    const ir::Program &plain, const ir::Program &with,
    const std::vector<std::string> &gadgets) {
  std::map<ir::Id, std::string> ma, mb;
  size_t compared = 0;
  for (const ir::Predicate &q : plain.predicates) {
    bool of_gadget = false;
    for (const std::string &g : gadgets)
      of_gadget = of_gadget || q.name == g || q.name.rfind(g + ".", 0) == 0;
    if (!of_gadget) continue;
    const ir::Predicate *r = nullptr;
    for (const ir::Predicate &x : with.predicates)
      if (x.name == q.name && x.body == q.body && x.role == q.role) r = &x;
    if (r == nullptr) {
      ADD_FAILURE() << "the predicate '" << q.name
                    << "' is not in the program with the second draws";
      continue;
    }
    ++compared;
    EXPECT_EQ(expr_form(plain, q.lhs, ma), expr_form(with, r->lhs, mb))
        << q.name << ", left side";
    EXPECT_EQ(expr_form(plain, q.rhs, ma), expr_form(with, r->rhs, mb))
        << q.name << ", right side";
  }
  return compared;
}

// The values the expression node ID of program P reads through its shared
// entries: its leaves, the coefficients' values and the named operators'
// value operands.
inline void expr_values(const ir::Program &p, ir::Id id,
                        std::set<ir::Id> &out) {
  if (id == ir::kNone) return;
  const ir::Expr &e = p.nodes.at(id);
  auto coef = [&](ir::Id c) {
    if (!p.coefs.at(c).is_const) out.insert(p.coefs.at(c).v);
  };
  switch (e.op) {
    case ir::Expr::kLeaf:
      out.insert(ir::Id(e.x));
      return;
    case ir::Expr::kScale:
      coef(ir::Id(e.x));
      break;
    case ir::Expr::kLinear:
      for (const auto &row : p.linears.at(e.x))
        for (const auto &t : row) coef(t.second);
      break;
    case ir::Expr::kApply:
      for (ir::Id o = ir::Id(e.x); o != ir::kNone;) {
        const ir::NamedOp &op = p.ops.at(o);
        if (op.value != ir::kNone) out.insert(op.value);
        o = op.kind == ir::NamedOp::kBatched ? op.inner : ir::kNone;
      }
      break;
    case ir::Expr::kRef:
      expr_values(p, p.exprs.at(e.x), out);
      return;
    default:
      break;
  }
  for (ir::Id m : {e.a, e.b, e.c}) expr_values(p, m, out);
  for (ir::Id m : e.args) expr_values(p, m, out);
}

// The modular MAC tails of program P against the program, each condition
// read from the program's records alone: per cross-field equal whose
// realization has the modular tail,
//   the cells    a committed value of the accumulator domain, the pad copy
//                of the tag's pad under the modular map, one per tag bit;
//   the message  a range message of the tag's phase sent right after the
//                tag, one per tag bit, its largest coordinate accMax / 2,
//                and the only range message after the tag; it reads no
//                range message's pad;
//   the carries  a late Bit value after the tag, one per tag bit, whose
//                type is enforced by its own predicate c c = c in the
//                accumulator domain; its reads name the range message's
//                pad (the cells it is computed from read it);
//   the rows     an affine equal of the accumulator domain, a realization
//                of the cross equal, whose left side is the MAC's
//                convolution of the chunk keys and whose right side reads
//                the cells, the carries, a public value of the range
//                message and the tag's bits in one fixed form (below), and
//                names the range message among its reads;
//   the field    the accumulator domain's characteristic is at least
//                4 (accMax / 2 + 1) + accMax - 1.
// expect_modular_tail checks the tail of cross-field equal PID;
// expect_modular_tails every tail, and returns their number.
inline void expect_modular_tail(const ir::Program &p, size_t pid) {
  auto has_read = [](const std::vector<ir::Read> &rs, ir::Read::Kind k,
                     ir::Id id) {
    for (const ir::Read &r : rs)
      if (r.kind == k && r.id == id) return true;
    return false;
  };
  {
    const ir::Predicate &c = p.predicates[pid];
    const ir::MacRealization &m = c.mac;
    const ir::MacRealization::ModularTail &t = *m.modular;
    const uint64_t acc_max = std::stoull(t.acc_max);
    const ir::Id dy = c.dy;
    SCOPED_TRACE("the modular tail of '" + c.name + "'");
    // The cells.
    ASSERT_LT(t.cells, p.values.size());
    const ir::Value &cells = p.values[t.cells];
    EXPECT_EQ(cells.kind, ir::Value::kPadCopy);
    EXPECT_EQ(cells.pad_map, ir::Value::PadMap::kModularBits);
    EXPECT_EQ(cells.ref, m.tag);
    EXPECT_EQ(cells.domain, dy);
    EXPECT_EQ(cells.size(), m.width);
    EXPECT_EQ(cells.phase, 0u);
    // The message.
    ASSERT_LT(t.message, p.range_messages.size());
    const ir::RangeMessage &rm = p.range_messages[t.message];
    ASSERT_LT(m.tag, p.values.size());
    EXPECT_EQ(p.values[m.tag].kind, ir::Value::kLate);
    EXPECT_EQ(rm.half, std::to_string(acc_max / 2));
    EXPECT_EQ(rm.size, m.width);
    EXPECT_EQ(rm.after, m.tag);
    EXPECT_EQ(rm.phase, p.values[m.tag].phase);
    size_t after_tag = 0;
    for (const ir::RangeMessage &x : p.range_messages)
      after_tag += x.after == m.tag;
    EXPECT_EQ(after_tag, 1u);
    EXPECT_TRUE(has_read(rm.reads, ir::Read::kChal, m.key));
    EXPECT_TRUE(has_read(rm.reads, ir::Read::kPad, m.tag));
    for (const ir::Read &r : rm.reads)
      EXPECT_TRUE(r.kind == ir::Read::kChal || r.kind == ir::Read::kPad);
    // The carries.
    ASSERT_LT(t.carries, p.values.size());
    const ir::Value &carry = p.values[t.carries];
    EXPECT_EQ(carry.kind, ir::Value::kLate);
    EXPECT_EQ(carry.type, ir::VType::kBit);
    EXPECT_EQ(carry.domain, dy);
    EXPECT_EQ(carry.size(), m.width);
    EXPECT_EQ(carry.phase, rm.phase);
    EXPECT_LT(m.tag, t.carries);
    EXPECT_TRUE(has_read(carry.reads, ir::Read::kRangePad, t.message));
    EXPECT_TRUE(has_read(carry.reads, ir::Read::kPad, m.tag));
    EXPECT_EQ(carry.type_source, ir::Value::TypeSource::kPred);
    if (carry.type_pred < p.predicates.size()) {
      const ir::Predicate &b = p.predicates[carry.type_pred];
      EXPECT_EQ(b.role, ir::Predicate::Role::kType);
      EXPECT_EQ(b.owner, t.carries);
      EXPECT_EQ(b.body, ir::Predicate::kEqual);
      EXPECT_EQ(b.domain, dy);
      const ir::Expr &l = p.nodes.at(b.lhs), &r = p.nodes.at(b.rhs);
      EXPECT_EQ(l.op, ir::Expr::kMul);
      EXPECT_TRUE(r.op == ir::Expr::kLeaf && r.x == t.carries);
      if (l.op == ir::Expr::kMul)
        for (ir::Id side : {l.a, l.b})
          EXPECT_TRUE(p.nodes.at(side).op == ir::Expr::kLeaf &&
                      p.nodes.at(side).x == t.carries);
    } else {
      ADD_FAILURE() << "the carries have no type predicate";
    }
    // The rows.
    ASSERT_LT(t.rows, p.predicates.size());
    const ir::Predicate &rows = p.predicates[t.rows];
    EXPECT_EQ(rows.role, ir::Predicate::Role::kRealization);
    EXPECT_EQ(rows.owner, pid);
    EXPECT_EQ(rows.body, ir::Predicate::kEqual);
    EXPECT_EQ(rows.domain, dy);
    EXPECT_EQ(rows.target.kind, ir::Target::kAffine);
    const ir::Expr &lhs = p.nodes.at(rows.lhs);
    EXPECT_EQ(lhs.op, ir::Expr::kApply);
    if (lhs.op == ir::Expr::kApply) {
      const ir::NamedOp &op = p.ops.at(lhs.x);
      EXPECT_EQ(op.kind, ir::NamedOp::kMacConv);
      EXPECT_EQ(op.nats, (std::vector<size_t>{m.width, m.chunks}));
      EXPECT_EQ(lhs.n, m.width);
      EXPECT_EQ(p.nodes.at(lhs.a).n, m.chunks * m.width);
    }
    // The right side's form, which the Lean check reads exactly:
    //   ((2 Qbar carries + bits(T)) + (p - 1) cells) + 2 M
    // as .add (.add (.add (.scale (.const 2 Qbar) (.leaf carries)) (.leaf
    // bits(T))) (.scale (.const p - 1) (.leaf cells))) (.scale (.const 2)
    // (.leaf M)), Qbar = accMax / 2 + 1 and p the accumulator domain's
    // characteristic; no node of it is a shared entry.
    {
      const std::string &chr =
          p.fields.at(p.domains.at(dy).field).characteristic;
      // p - 1 in decimal: p is odd, so its last digit is not 0.
      std::string minus_one = chr;
      ASSERT_FALSE(minus_one.empty());
      ASSERT_NE(minus_one.back(), '0');
      --minus_one.back();
      auto node = [&](ir::Id id) -> const ir::Expr & { return p.nodes.at(id); };
      auto is_leaf = [&](ir::Id id) { return node(id).op == ir::Expr::kLeaf; };
      // The leaf's value of `.scale (.const C) (.leaf v)`, kNone otherwise.
      auto scaled = [&](ir::Id id, const std::string &c) -> ir::Id {
        const ir::Expr &e = node(id);
        if (e.op != ir::Expr::kScale || !is_leaf(e.a)) return ir::kNone;
        const ir::Coef &k = p.coefs.at(e.x);
        if (!k.is_const || k.c != c) return ir::kNone;
        return ir::Id(node(e.a).x);
      };
      const ir::Expr &top = node(rows.rhs);
      ASSERT_EQ(top.op, ir::Expr::kAdd);
      const ir::Expr &mid = node(top.a);
      ASSERT_EQ(mid.op, ir::Expr::kAdd);
      const ir::Expr &low = node(mid.a);
      ASSERT_EQ(low.op, ir::Expr::kAdd);
      EXPECT_EQ(scaled(low.a, std::to_string(2 * (acc_max / 2 + 1))),
                t.carries);
      ASSERT_TRUE(is_leaf(low.b));
      const ir::Value &bits = p.values.at(node(low.b).x);
      EXPECT_EQ(bits.kind, ir::Value::kOpaque);
      EXPECT_EQ(bits.type, ir::VType::kBit);
      EXPECT_EQ(bits.size(), m.width);
      EXPECT_EQ(scaled(mid.b, minus_one), t.cells);
      const ir::Id quotient = scaled(top.b, "2");
      ASSERT_LT(quotient, p.values.size());
      EXPECT_EQ(p.values[quotient].kind, ir::Value::kRangeMessage);
      EXPECT_EQ(p.values[quotient].ref, t.message);
    }
    std::set<ir::Id> read;
    expr_values(p, rows.rhs, read);
    EXPECT_TRUE(read.count(t.cells));
    EXPECT_TRUE(read.count(t.carries));
    size_t messages = 0, others = 0;
    for (ir::Id v : read) {
      const ir::Value &x = p.values.at(v);
      if (x.kind == ir::Value::kRangeMessage) {
        EXPECT_EQ(x.ref, t.message);
        EXPECT_EQ(x.domain, dy);
        EXPECT_EQ(x.size(), m.width);
        EXPECT_EQ(x.phase, rm.phase);
        ++messages;
      } else if (v != t.cells && v != t.carries) {
        // The tag's bits: an opaque public value of the tag's message.
        EXPECT_EQ(x.kind, ir::Value::kOpaque) << x.name;
        ++others;
      }
    }
    EXPECT_EQ(messages, 1u);
    EXPECT_EQ(others, 1u);
    EXPECT_TRUE(has_read(rows.reads, ir::Read::kRange, t.message));
    EXPECT_TRUE(has_read(rows.reads, ir::Read::kRangePad, t.message));
    EXPECT_TRUE(has_read(rows.reads, ir::Read::kLate, t.carries));
    // The field.
    const std::string &ch =
        p.fields.at(p.domains.at(dy).field).characteristic;
    const std::string least =
        std::to_string(4 * (acc_max / 2 + 1) + acc_max - 1);
    EXPECT_TRUE(ch.size() > least.size() ||
                (ch.size() == least.size() && ch >= least))
        << ch << " against " << least;
  }
}
inline size_t expect_modular_tails(const ir::Program &p) {
  size_t tails = 0;
  for (size_t pid = 0; pid < p.predicates.size(); ++pid) {
    const ir::Predicate &c = p.predicates[pid];
    if (c.body != ir::Predicate::kCross || !c.mac.modular) continue;
    ++tails;
    expect_modular_tail(p, pid);
  }
  // Every range message is a modular tail's, and every value of a range
  // message names one.
  EXPECT_EQ(p.range_messages.size(), tails);
  for (const ir::Value &x : p.values)
    if (x.kind == ir::Value::kRangeMessage)
      EXPECT_LT(x.ref, p.range_messages.size()) << x.name;
  return tails;
}

// The completeness steps of the modular MAC sites of the compiled system C
// (Certificates::comp_derivs): at every cross-field equal with the modular
// tail, the rows have the one step `modularRow g rows`, the carries' type
// predicate (the one their type source names) `modularRow g carryBool`, no
// other type predicate of the carries a modular step, and a named H predicate
// `modularRow g h`, g the site's macSite record (the cross equals in
// predicate order), whose predicates are the cross equal and then the
// tail's rows; no other predicate has a modular step, none of them a
// step of another tail, and no predicate realizing the site has an empty
// derivation. Prints each site's steps (GH_MODULAR_STEPS) and returns the
// number of modular steps.
template <class C>
size_t expect_modular_steps(const C &c) {
  using CS = ir::Certificates::CStep;
  const ir::Certificates certs = compiler::export_certificates(c);
  const ir::Program &p = c.program();
  // The macSite structure records (structure_records.h), the first
  // records of the structure.
  compiler::StructureRecords sites;
  compiler::fill_mac_sites(c, compiler::ProgramData{}, sites);
  std::map<size_t, std::pair<size_t, CS::ModularRole>> want;
  size_t g = 0;
  for (size_t pid = 0; pid < p.predicates.size(); ++pid) {
    const ir::Predicate &x = p.predicates[pid];
    if (x.body != ir::Predicate::kCross) continue;
    const size_t record = g++;
    if (!x.mac.modular) continue;
    // The site's record: the cross equal, then the rows in the tail's slot.
    EXPECT_LT(record, sites.gadgets.size()) << x.name;
    if (record < sites.gadgets.size()) {
      const auto &site = sites.gadgets[record];
      EXPECT_EQ(site.kind, compiler::StructureRecords::GadgetKind::macSite) << x.name;
      EXPECT_EQ(site.preds, (std::vector<size_t>{pid, size_t(x.mac.modular->rows)}))
          << x.name;
    }
    want[x.mac.modular->rows] = {record, CS::kRows};
    if (x.mac.h_predicate != ir::kNone) want[x.mac.h_predicate] = {record, CS::kModularH};
    // The carries' Boolean check: the predicate their type source names,
    // a type predicate the carries own.
    const ir::Value &cv = p.values.at(x.mac.modular->carries);
    EXPECT_EQ(cv.type_source, ir::Value::TypeSource::kPred) << x.name;
    EXPECT_LT(cv.type_pred, p.predicates.size()) << x.name;
    if (cv.type_pred < p.predicates.size()) {
      const ir::Predicate &t = p.predicates[cv.type_pred];
      EXPECT_EQ(t.role, ir::Predicate::Role::kType) << x.name;
      EXPECT_EQ(t.owner, x.mac.modular->carries) << x.name;
      want[cv.type_pred] = {record, CS::kCarryBool};
    }
    for (size_t q = 0; q < p.predicates.size(); ++q) {
      const ir::Predicate &t = p.predicates[q];
      if (t.role == ir::Predicate::Role::kRealization && t.owner == ir::Id(pid))
        EXPECT_FALSE(certs.comp_derivs.at(q).empty()) << t.name;
    }
  }
  size_t steps = 0;
  for (size_t q = 0; q < certs.comp_derivs.size(); ++q) {
    const auto at = want.find(q);
    for (const CS &st : certs.comp_derivs[q])
      if (st.kind == CS::kModularRow) {
        ++steps;
        EXPECT_NE(at, want.end()) << p.predicates[q].name;
      }
    if (at == want.end()) continue;
    const auto &d = certs.comp_derivs[q];
    EXPECT_EQ(d.size(), 1u) << p.predicates[q].name;
    if (d.size() != 1) continue;
    EXPECT_EQ(d[0].kind, CS::kModularRow) << p.predicates[q].name;
    EXPECT_EQ(d[0].id, at->second.first) << p.predicates[q].name;
    EXPECT_EQ(d[0].modular_role, at->second.second) << p.predicates[q].name;
    static const char *const kRole[] = {"rows", "carryBool", "h"};
    std::printf("GH_MODULAR_STEPS predicate=%zu name=%s step=(.modularRow %zu .%s)\n", q,
                p.predicates[q].name.c_str(), d[0].id, kRole[d[0].modular_role]);
  }
  EXPECT_EQ(steps, want.size());
  return steps;
}

// TEXT written to PATH.
inline void write_module(const std::string &path, const std::string &text) {
  std::ofstream out(path, std::ios::binary | std::ios::trunc);
  out << text;
  out.close();
  if (!out) throw std::runtime_error("plan export: cannot write " + path);
}

// The realized program of the compiled system CS, written to
// DIR/<lean_program_module>.lean, its directories created. Returns the
// path.
template <class C>
std::string write_program(const C &cs, const std::string &dir,
                          const compiler::ExportMeta &meta) {
  const std::string path = compiler::lean_program_file(dir, meta);
  // The text first: an export that throws leaves no file behind.
  write_module(path, compiler::export_lean_program(cs, meta));
  return path;
}

// The plan export of the compiled system CS (plan_export.h), written to
// DIR/<lean_plan_module>.lean, its realized program
// (DIR/<lean_program_module>.lean), its proof modules
// (compiler::proof_modules) and the GKR export of each
// domain whose circuit was emitted here (compiler::emit_tables), beside the
// plan. Every text is built before any file is written, so an export that
// throws leaves no file behind; the program's and the parameters' record
// literals are checked first (compiler::description_errors). SOURCES are the programs at META's profile
// whose parts CS holds (compiler::append_embedding_facts). Returns the
// plan's path; SYSTEM, when given, receives the export's proof system's
// choices (compiler::system_plan: whether the program's data and check
// modules were written, and why not). EMIT: the GKR export's options
// (compiler::EmitOptions, its module budget among them).
template <class C>
std::string write_plan(const C &cs, const std::string &dir,
                       const compiler::ExportMeta &meta,
                       const compiler::EmbeddingSources &sources = {},
                       compiler::SystemPlan *system = nullptr,
                       const compiler::EmitOptions &emit = {}) {
  const std::string plan = compiler::export_lean_plan(cs, meta);
  const compiler::ProgramData program = compiler::build_program(cs, meta);
  const compiler::ProofModuleData data =
      compiler::proof_module_data(cs, meta, program, sources);
  // A program whose proof system the export cannot state (system_plan's
  // `why`) fails the export, as it would leave out the data and check
  // modules.
  const compiler::SystemPlan sp = compiler::system_plan(data);
  if (!sp.ok) throw std::runtime_error("plan export: no proof system: " + sp.why);
  if (system != nullptr) *system = sp;
  std::vector<std::pair<std::string, std::string>> modules;
  modules.emplace_back(compiler::lean_plan_file(dir, meta), plan);
  modules.emplace_back(compiler::lean_program_file(dir, meta), program.text);
  modules.emplace_back(compiler::lean_derivs_file(dir, meta), program.derivs);
  for (const auto &mod : compiler::proof_modules(data))
    modules.emplace_back(compiler::lean_proof_file(dir, meta, mod), mod.text);
  // The description's record literals are the Lean records' under the
  // fields' rules (compiler::description_errors): the program's and the
  // parameters'. A literal of no record fails the export.
  for (const auto &[path, text] : modules) {
    const std::string file = std::filesystem::path(path).filename().string();
    if (file != "Program.lean" && file != "Params.lean") continue;
    const std::vector<std::string> errors = compiler::description_errors(text);
    if (!errors.empty())
      throw std::runtime_error("plan export: " + file + ": " + errors.front());
  }
  const std::filesystem::path base =
      std::filesystem::path(modules.front().first).parent_path();
  const std::filesystem::path gkr = base / "GKR";
  modules.emplace_back((base / "Derivs.ghc").string(),
                       std::string(program.derivs_ghc.begin(), program.derivs_ghc.end()));
  if (!data.cert_ghc.empty())
    modules.emplace_back((base / "Cert.ghc").string(),
                         std::string(data.cert_ghc.begin(), data.cert_ghc.end()));
  modules.emplace_back((base / "Structure.ghc").string(),
                       std::string(data.structure_ghc.begin(), data.structure_ghc.end()));
  const auto nodes = ghc::honest_nodes_file(data.one_nodes);
  modules.emplace_back((base / "Honest" / "Nodes.ghc").string(),
                       std::string(nodes.begin(), nodes.end()));
  // Each domain's certificate text (checked against its circuit).
  for (size_t d = 0; d < cs.num_domains(); ++d) {
    std::string cert = cs.compiled_domain(d).gkr_certificate();
    if (cert.empty()) continue;
    modules.emplace_back((gkr / (cs.domain(d).name + ".cert")).string(),
                         std::move(cert));
    // A link's binary domain: its link circuit's, as <domain>Link.
    std::string lcert = cs.compiled_domain(d).link_gkr_certificate();
    if (!lcert.empty())
      modules.emplace_back((gkr / (cs.domain(d).name + "Link.cert")).string(),
                           std::move(lcert));
  }
  // The order of each single-hand GKR's assertion weights, a file of its
  // own that the Lean does not read (compiler/v2_export.h); none for a
  // domain of the published format.
  for (size_t d = 0; d < cs.num_domains(); ++d) {
    const V2DomainRecord rec = cs.compiled_domain(d).v2_record();
    std::string order = compiler::v2_assertion_order_text(cs.domain(d).name, rec.single);
    if (!order.empty())
      modules.emplace_back(
          (gkr / (cs.domain(d).name + ".assertion-order")).string(),
          std::move(order));
    // A link's binary domain: its link circuit's single-hand GKR.
    std::string lorder =
        compiler::v2_assertion_order_text(cs.domain(d).name + "Link", rec.link_single);
    if (!lorder.empty())
      modules.emplace_back(
          (gkr / (cs.domain(d).name + "Link.assertion-order")).string(),
          std::move(lorder));
  }
  // The GKR export of each emitted circuit: the binary certificate and its
  // Lean modules.
  for (auto &ex : compiler::emit_tables(cs, meta, emit)) {
    modules.emplace_back((gkr / (ex.name + ".ghc")).string(),
                         std::string(ex.ghc.begin(), ex.ghc.end()));
    for (auto &[rel, text] : ex.modules)
      modules.emplace_back((base / rel).string(), std::move(text));
    for (auto &[rel, text] : ex.check_modules)
      modules.emplace_back((std::filesystem::path(dir) / rel).string(), std::move(text));
  }
  for (const auto &[path, text] : modules) {
    std::filesystem::create_directories(
        std::filesystem::path(path).parent_path());
    write_module(path, text);
  }
  std::fprintf(stderr, "GH_DERIVS config=%s-%s predicates=%zu gaps=%zu bytes=%zu\n",
               meta.config.c_str(), meta.profile.c_str(),
               program.predicates.size(), program.deriv_gaps.size(),
               program.derivs.size());
  for (const auto &[name, why] : program.deriv_gaps)
    std::fprintf(stderr, "GH_DERIV_GAP config=%s-%s pred=%s why=%s\n",
                 meta.config.c_str(), meta.profile.c_str(), name.c_str(),
                 why.c_str());
  return modules.front().first;
}

// The modules of the export under DIR (write_plan) of a system of the V2
// proof format with the proof system's choices SP, by file: the modules a
// system of the published format gets are written (the field table with
// SP's interpretation, the data, the pending conditions, the core
// conditions and the certified program; the native check; the kernel
// leaves and their composition; with SHAPES the shapes' check and facts,
// with SOURCE_ROLES the source roles' facts; where a configuration reads
// the figures (compiler::certified_program), the honest strategy's
// Completion and the full certified program), the figures' kernel leaf at
// whether the configuration has figure inputs and the tableaus' kernel
// leaf as for any system. No module names DIR.
inline void check_v2_modules(const std::string &dir,
                             const compiler::ExportMeta &meta,
                             const compiler::SystemPlan &sp, bool shapes,
                             bool source_roles) {
  namespace fs = std::filesystem;
  ASSERT_TRUE(sp.ok) << sp.why;
  EXPECT_TRUE(sp.v2);
  auto read = [](const fs::path &path) {
    std::ifstream in(path, std::ios::binary);
    return std::string(std::istreambuf_iterator<char>(in),
                       std::istreambuf_iterator<char>());
  };
  auto has = [](const std::string &s, const std::string &x) {
    return s.find(x) != std::string::npos;
  };
  std::string name = compiler::lean_name(meta);
  std::replace(name.begin(), name.end(), '.', '/');
  const fs::path base = fs::path(dir) / "GordieHoweCerts" / "Generated" / name;
  const fs::path kernel = fs::path(dir) / "Check" / "Kernel" / "GordieHoweCheck";
  const fs::path native = fs::path(dir) / "Check" / "Native" / "GordieHoweCheck";
  std::vector<fs::path> written = {
      base / "FieldTable.lean",    base / "Data.lean",
      base / "Params.lean",        base / "Pending/Small.lean",
      base / "Pending/Model.lean", base / "Core.lean",
      base / "Certified.lean",     kernel / (name + ".lean"),
      native / (name + ".lean")};
  std::vector<fs::path> absent = {base / "Tableau.lean", base / "Figures.lean",
                                  kernel / name / "Unsealed.lean"};
  size_t leaves = 0;
  for (const compiler::CheckPart &p : compiler::check_parts()) {
    const fs::path file = kernel / name / (std::string(p.leaf) + ".lean");
    written.push_back(file);
    ++leaves;
  }
  EXPECT_EQ(leaves, 20u);
  EXPECT_TRUE(has(read(kernel / name / "Tableaus.lean"),
                  "theorem tableausFitOk : data.tableausB = true := by\n"
                  "  decide +kernel"));
  // The figure choices where the configuration has figure inputs
  // (compiler::figure_inputs): Choices beside the data, the figures the Lean
  // printer writes from them, and the checks at `true`.
  const compiler::FigureInputs *in = compiler::figure_inputs(meta.config + "-" + meta.profile);
  const bool figs = in != nullptr;
  const std::string fv = figs ? "true" : "false";
  // The honest strategy's conditions and the full certified program where a
  // configuration reads the figures.
  const bool full = figs && in->configuration;
  (full ? written : absent).push_back(base / "Completion.lean");
  EXPECT_TRUE(has(read(kernel / name / "Figures.lean"),
                  "theorem figuresPartOk : data.figuresPartB " + fv + " = true := by\n"
                  "  decide +kernel"));
  EXPECT_TRUE(has(read(kernel / name / "GKR.lean"),
                  "theorem gkrOk : data.gkrPartB = true := by\n"
                  "  apply (ProgramData.gkrPartB_iff data).2\n"));
  for (const char *leaf : {"ShapesCheck.lean", "ShapeFacts.lean"})
    (shapes ? written : absent).push_back(base / leaf);
  (source_roles ? written : absent).push_back(base / "SourceRoleFacts.lean");
  for (const fs::path &f : written) {
    EXPECT_TRUE(fs::exists(f)) << f;
    const std::string text = read(f);
    EXPECT_TRUE(has(text, "Generated by `lib/gordiehowe/compiler/plan_proofs.h`"))
        << f;
    EXPECT_TRUE(has(text, "- C++ commit: `" + meta.cpp_commit + "`")) << f;
    EXPECT_FALSE(has(text, dir)) << f;
  }
  for (const fs::path &f : absent) EXPECT_FALSE(fs::exists(f)) << f;
  const std::string mod = "public import " + compiler::lean_module_name(meta, "");
  const std::string chk = "public import " + compiler::check_module_name(meta);
  EXPECT_TRUE(has(read(base / "FieldTable.lean"),
                  "abbrev fieldTable : GordieHowe.FieldTable :=\n  { interp := " +
                      sp.interp_desc + ", domainFields := "));
  // The field table excludes field-form `mod_q`s exactly where the certified
  // program is written and the emitted program has none.
  const bool field_form = has(read(base / "Program.lean"), "form := .field,");
  EXPECT_TRUE(has(read(base / "FieldTable.lean"),
                  std::string("noFieldForm := ") +
                      (full && !field_form ? "true" : "false") + " }\n"));
  const std::string data = read(base / "Data.lean");
  EXPECT_TRUE(has(data, "\nnoncomputable abbrev data : GordieHowe.ProgramData :=\n"));
  EXPECT_TRUE(has(data, mod + "Program\n" + mod + "Params\n"));
  EXPECT_FALSE(has(data, mod + "Tableau\n"));
  EXPECT_FALSE(has(data, mod + "Plan\n"));
  EXPECT_EQ(has(data, mod + "Figures\n"), figs);
  EXPECT_EQ(has(data, mod + "Choices\n"), figs);
  EXPECT_EQ(fs::exists(base / "Choices.lean"), figs);
  EXPECT_FALSE(fs::exists(base / "Figures.lean"));
  EXPECT_TRUE(has(data, "  { program := Program.program, params := Params.params, "
                        "fieldTable := fieldTable,\n"
                        "    figures := " +
                            std::string(figs ? "some { choices := choices, figures := figures }"
                                             : "none") +
                            " }\n"))
      << data;
  EXPECT_EQ(has(data, mod + "Shapes\n"), shapes);
  EXPECT_EQ(has(data, "sourceRoles := some SourceRoles.roles"), source_roles);
  const std::string root = read(kernel / (name + ".lean"));
  for (const compiler::CheckPart &p : compiler::check_parts())
    EXPECT_TRUE(has(root, chk + "." + p.leaf + "\n")) << p.leaf;
  EXPECT_FALSE(has(root, "Unsealed")) << root;
  EXPECT_FALSE(has(root, "unsealed")) << root;
  EXPECT_TRUE(has(root, "theorem programOk : data.programOkB " + fv + " = true :=\n"
                        "  and_intro\n"));
  EXPECT_TRUE(has(root, "      gkrOk)\n    opaqueSetOk\n\nend ")) << root;
  const std::string params = read(base / "Params.lean");
  EXPECT_TRUE(has(params, "public import GordieHoweNative.Language.ProofParams\n\n" +
                              compiler::lean_format_line() + "@[expose] public section\n"));
  EXPECT_TRUE(has(params, "@[no_expose, irreducible] def params : GordieHowe.ProofParams :=\n"
                          "  { hash := "));
  EXPECT_TRUE(has(read(native / (name + ".lean")),
                  "theorem programOk : data.programOkB " + fv + " = true := by\n"
                  "  delta data\n  gh_native_check\n"));
  EXPECT_TRUE(has(read(kernel / name / "Fields.lean"),
                  "theorem fieldsOk : data.fieldsB = true := by\n"));
  EXPECT_TRUE(has(read(native / (name + ".lean")),
                  "theorem edgeBasesOk : data.fieldTable.edgeBasesB = true := by\n"
                  "  delta data\n  gh_native_check\n"));
  EXPECT_TRUE(has(read(kernel / name / "EdgeBases.lean"),
                  "theorem edgeBasesOk : data.fieldTable.edgeBasesB = true := by\n"));
  EXPECT_TRUE(has(read(base / "Pending/Small.lean"),
                  "theorem packingsShapeOk : data.PackingsShapeOk := by\n"));
  EXPECT_TRUE(has(read(base / "Pending/Model.lean"),
                  "theorem model : data.interp.Model data.params data.program [] :=\n"));
  const std::string core = read(base / "Core.lean");
  EXPECT_TRUE(has(core, "theorem checked : CheckedConditions data " + fv + " :=\n"));
  EXPECT_TRUE(has(core, "theorem packingsOk : data.PackingsOk :=\n  .of_shape ")) << core;
  EXPECT_TRUE(has(core, "  fieldTable := fieldTableOk\n\nend ")) << core;
  EXPECT_FALSE(has(core, "unsealed")) << core;
  const std::string certified = read(base / "Certified.lean");
  EXPECT_TRUE(has(certified, "abbrev interp : Interp :=\n  " + sp.interp + "\n"));
  const std::string at = full ? "conditions.toCoreConditions" : "core";
  EXPECT_TRUE(has(certified, "def proofSystem : ProofSystems :=\n"
                             "  runtimeInputs.proofSystemOf runtimeParts "
                             "(" + at + ".certs runtimeParts_eq)\n"));
  // Where a configuration reads the figures, the program's conditions, the
  // ready data and the certified data, as the published format's.
  EXPECT_EQ(has(certified, "theorem conditions : ProgramConditions data :=\n"), full);
  EXPECT_EQ(has(certified, "def certified : CertifiedProgram Params.params Program.program "
                           "interp :=\n"),
            full);
  EXPECT_EQ(has(certified, mod + "Completion\n"), full);
  if (full) {
    const std::string completion = read(base / "Completion.lean");
    EXPECT_TRUE(has(completion, chk + "\n")) << completion;
    EXPECT_TRUE(has(completion, "theorem rolesOk : data.RolesOk data.completion :=\n"));
    EXPECT_TRUE(has(completion, ".programOk).noFieldForm\n"));
  }
  // With figures, the full figures statement from the program check.
  EXPECT_EQ(has(certified, "theorem figuresOk : data.FiguresOk :=\n"
                           "  .of_descs data packingsOk checked.figures"),
            figs);
  if (shapes)
    EXPECT_TRUE(has(read(base / "ShapesCheck.lean"),
                    "theorem shapesHold : ShapesHold Program.program "
                    "Shapes.shapes :=\n"));
  if (source_roles)
    EXPECT_TRUE(has(read(base / "SourceRoleFacts.lean"),
                    "theorem rolesOk : SourceRolesOk Program.program "
                    "SourceRoles.roles :=\n"));
}

// The program's checks (program_errors, index_map_errors, module_errors,
// and its text's program definition), as messages; the maps with no run
// longer than one entry are printed.
inline std::vector<std::string> program_problems(
    const compiler::ProgramData &p) {
  std::vector<std::string> out;
  for (const auto &e : compiler::program_errors(p)) out.push_back(e);
  for (const auto &e : compiler::index_map_errors(p)) out.push_back(e);
  for (const auto &e : compiler::module_errors(p)) out.push_back(e);
  for (size_t k : compiler::maps_without_runs(p))
    std::printf("GH_MAP_WITHOUT_RUNS idx%zu length %zu\n", k,
                p.index_maps[k].size());
  if (p.text.find("def program : RealizedProgram") == std::string::npos)
    out.push_back("the program module defines no program");
  return out;
}

// The program's checks (program_problems) as test failures.
inline void check_program(const compiler::ProgramData &p) {
  for (const auto &e : program_problems(p)) ADD_FAILURE() << e;
}

}  // namespace proofs::gordiehowe::examples

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_PROGRAM_TESTING_H_
