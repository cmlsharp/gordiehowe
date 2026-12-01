// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Resolve application-declared frontend names against the actual compiled IR.
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_NAMED_SHAPES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_NAMED_SHAPES_H_
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/source_metadata.h"
#include "gordiehowe/compiler/realized_program.h"

namespace proofs::gordiehowe::compiler {
using NamedIds = std::vector<std::pair<std::string, size_t>>;

struct ResolvedShapeFamilyRow {
  std::vector<size_t> predicates, exprs, values;
};

struct ResolvedShapeFamily {
  std::string name;
  std::vector<ResolvedShapeFamilyRow> rows;
};

struct ResolvedShapeInputs {
  NamedShapeInputs names;
  std::vector<size_t> values, predicates, exprs, equal_headers, private_field_sources;
  std::vector<std::pair<size_t, size_t>> source_predicate_ranges = {};
  std::vector<ResolvedShapeFamily> families = {};
};

struct ResolvedSourceRole {
  std::string name;
  size_t value;
  SourceRole role;
  size_t slot, field;
  // Empty for a source with no packing node; otherwise offset zero, as
  // ProgramBuilder's Value.node currently represents.
  std::string node;
};

// A naming schema's field at a program: its Lean term (an identifier
// `⟨n⟩`, an index map `idxN`, a count, a list, a range, a family, a grid,
// a vector `Id.vec ![…]` or a matrix `Id.mat ![![…], …]`),
// the class declaring it (the schema's, or its V1 extension's), its shape
// and its numbers, which the module Names states: a scalar identifier its
// position; a list its members; a range its ends; a family its base,
// stride and count; a grid its base, row stride, rows, stride and count;
// a vector or matrix its entries, row-major (its term states them).
// EMBEDDING: the embedding whose challenges' images the field is (a
// family), resolved with the embedding's data (resolve_embedding_challenges);
// until then the field has no term.
// LENGTH: a list holding a digit run, whose length the module states;
// REALIZATION: the realization's predicates, whose membership the module
// NameFacts states.
// MEMBERS: the identifiers the field holds (a scalar's one, a list's, a
// range's ends, a family's or grid's every member), of the field's KIND.
struct ResolvedNamingField {
  enum class Shape { kOther, kScalar, kList, kRange, kFamily, kGrid, kVector, kMatrix };
  std::string field, term, cls = {};
  Shape shape = Shape::kOther;
  std::vector<size_t> numbers = {};
  bool length = false, realization = false;
  NamingField::Kind kind = NamingField::Kind::kCount;
  std::vector<size_t> members = {};
  std::string embedding = {};
};

// A redraw of the schema at a program (NamingRedraw), checked: the first
// draw's challenge and its redraw, the values holding them (SIZE_MAX: none)
// and the pairs of predicates (the first draw's, its copy).
struct ResolvedRedraw {
  NamingRedraw spec;
  size_t chal = 0, copy = 0, value = SIZE_MAX, copy_value = SIZE_MAX;
  std::vector<std::pair<size_t, size_t>> preds = {};
};

// A naming schema at a program: the class instantiated (the schema's V1
// extension at a published program, its redraw extension at a program
// drawing its redrawn challenges twice) and the fields it holds, in order.
struct ResolvedNaming {
  NamingSchema schema;
  std::string cls;
  std::vector<ResolvedNamingField> fields;
  // Whether a field reads the program's Shapes module (an embedding's data).
  bool reads_shapes = false;
  // The roles of the program's predicates and values (Lean `PredRole`,
  // `ValueRole` terms), in order, when a field is the realization's
  // predicates: the module PredicateRoles states them.
  std::vector<std::string> predicate_roles = {}, value_roles = {};
  // The schema's grid of source-role slots (NamingSchema::role_slots) at a
  // program with a source-role table: its term and its base, row stride,
  // rows, stride and count (empty: none).
  std::string slots_term = {};
  std::vector<size_t> slots_numbers = {};
  // At the redraw extension: the schema's redraws, checked, and the
  // program's redraws (Lean `RealizedProgram.redraws`), in order.
  std::vector<ResolvedRedraw> redraws = {};
  std::vector<std::pair<size_t, size_t>> program_redraws = {};
};

// Whether coefficients A and B of program P are equal as the program prints
// them (Lean `Coef`).
inline bool same_coef(const ir::Program &p, ir::Id a, ir::Id b) {
  if (a == b) return true;
  if (a >= p.coefs.size() || b >= p.coefs.size()) return false;
  const ir::Coef &x = p.coefs[a], &y = p.coefs[b];
  return x.is_const == y.is_const &&
         (x.is_const ? x.c == y.c : (x.v == y.v && x.i == y.i));
}

// Whether named operators A and B of program P are equal (Lean `NamedOp`).
inline bool same_op(const ir::Program &p, ir::Id a, ir::Id b) {
  if (a == b) return true;
  if (a >= p.ops.size() || b >= p.ops.size()) return false;
  const ir::NamedOp &x = p.ops[a], &y = p.ops[b];
  if (x.kind != y.kind || x.value != y.value || x.nats != y.nats || x.elt != y.elt ||
      x.ntt_form != y.ntt_form || x.natural_order != y.natural_order || x.taps != y.taps)
    return false;
  return x.kind != ir::NamedOp::kBatched || same_op(p, x.inner, y.inner);
}

// Whether linear maps A and B of program P are equal (their rows, each
// entry's column and coefficient).
inline bool same_linear(const ir::Program &p, ir::Id a, ir::Id b) {
  if (a == b) return true;
  if (a >= p.linears.size() || b >= p.linears.size()) return false;
  const ir::LinearRows &x = p.linears[a], &y = p.linears[b];
  if (x.size() != y.size()) return false;
  for (size_t r = 0; r < x.size(); ++r) {
    if (x[r].size() != y[r].size()) return false;
    for (size_t j = 0; j < x[r].size(); ++j)
      if (x[r][j].first != y[r][j].first || !same_coef(p, x[r][j].second, y[r][j].second))
        return false;
  }
  return true;
}

// Whether node B of program P is node A with the leaf of value FROM read as
// the leaf of value TO and nothing else changed (operators, their
// parameters as the program prints them, lengths and shared entries
// alike); REPLACED counts the leaves read anew. A shared entry (`.ref`) and
// an index map (`idxN`) are compared by their indices, a coefficient, a
// named operator and a linear map by their contents.
inline bool redrawn_node(const ir::Program &p, ir::Id a, ir::Id b, size_t from, size_t to,
                         size_t &replaced) {
  if (a == ir::kNone || b == ir::kNone) return a == b;
  if (a >= p.nodes.size() || b >= p.nodes.size()) return false;
  const ir::Expr &x = p.nodes[a], &y = p.nodes[b];
  if (x.op != y.op || x.logic != y.logic || x.n != y.n || x.args.size() != y.args.size())
    return false;
  if (x.op == ir::Expr::kLeaf) {
    if (x.x != from) return x.x == y.x;
    if (y.x != to) return false;
    ++replaced;
    return true;
  }
  switch (x.op) {
    case ir::Expr::kScale:
      if (!same_coef(p, ir::Id(x.x), ir::Id(y.x))) return false;
      break;
    case ir::Expr::kApply:
      if (!same_op(p, ir::Id(x.x), ir::Id(y.x))) return false;
      break;
    case ir::Expr::kLinear:
      if (!same_linear(p, ir::Id(x.x), ir::Id(y.x))) return false;
      break;
    default:
      if (x.x != y.x) return false;
  }
  if (!redrawn_node(p, x.a, y.a, from, to, replaced) ||
      !redrawn_node(p, x.b, y.b, from, to, replaced) ||
      !redrawn_node(p, x.c, y.c, from, to, replaced))
    return false;
  for (size_t i = 0; i < x.args.size(); ++i)
    if (!redrawn_node(p, x.args[i], y.args[i], from, to, replaced)) return false;
  return true;
}

// The Lean term of predicate Q's role (`RealizedProgram.PredRole`).
inline std::string predicate_role_term(const ir::Predicate &q) {
  switch (q.role) {
    case ir::Predicate::Role::kSource: return ".source";
    case ir::Predicate::Role::kRealization: return ".realization " + std::to_string(q.owner);
    case ir::Predicate::Role::kType: return ".type " + std::to_string(q.owner);
  }
  throw std::runtime_error("predicate role: unknown role");
}

// Whether predicate Q of P belongs to the realization: of role
// realization, or the type check of a value that is not a source value.
inline bool realization_predicate(const ir::Program &p, const ir::Predicate &q) {
  if (q.role == ir::Predicate::Role::kRealization) return true;
  if (q.role != ir::Predicate::Role::kType) return false;
  if (q.owner >= p.values.size())
    throw std::runtime_error("predicate role: a type check of no value");
  return p.values[q.owner].owner != ir::kNone;
}

// The digit run `<stem>.d*` in VALUES: the names `<stem>.d0`, `<stem>.d1`,
// ... VALUES holds, in digit order. An error unless `<stem>.d0` is there and
// no digit is skipped.
inline std::vector<std::string> digit_run(const std::string &what, const NamedIds &values,
                                          const std::string &stem) {
  const std::string prefix = stem + ".d";
  std::set<size_t> digits;
  for (const auto &[name, id] : values) {
    if (name.size() <= prefix.size() || name.compare(0, prefix.size(), prefix) != 0) continue;
    const std::string rest = name.substr(prefix.size());
    if (rest.find_first_not_of("0123456789") != std::string::npos) continue;
    digits.insert(std::stoul(rest));
  }
  if (digits.empty() || *digits.begin() != 0 || *digits.rbegin() + 1 != digits.size())
    throw std::runtime_error(what + ": the digit run '" + stem + ".d*' does not start at d0 " +
                             "or skips a digit");
  std::vector<std::string> out;
  for (size_t k = 0; k < digits.size(); ++k) out.push_back(prefix + std::to_string(k));
  return out;
}

struct ResolvedSourceMetadata {
  ResolvedShapeInputs shapes;
  std::vector<ResolvedSourceRole> roles;
  ResolvedNaming naming = {};
};

// Resolve declared names only. Duplicate exported names are errors even if
// they happen to point to the same object: a name identifies one declaration.
inline std::vector<size_t> resolve_shape_names(const std::string &kind,
                                   const NamedIds &available,
                                   const std::vector<std::string> &requested) {
  std::map<std::string, std::vector<size_t>> index;
  for (const auto &[name, id] : available) index[name].push_back(id);
  std::set<std::string> seen;
  std::vector<size_t> result;
  for (const auto &name : requested) {
    if (name.empty()) throw std::runtime_error(kind + ": empty name");
    if (!seen.insert(name).second)
      throw std::runtime_error(kind + ": duplicate request '" + name + "'");
    auto it = index.find(name);
    if (it == index.end())
      throw std::runtime_error(kind + ": missing name '" + name + "'");
    if (it->second.size() != 1)
      throw std::runtime_error(kind + ": ambiguous name '" + name + "'");
    result.push_back(it->second.front());
  }
  return result;
}

// Resolve a semantic predicate identity without depending on its pool order.
// Duplicate matching declarations remain an error, even with equal bodies.
inline size_t resolve_shape_predicate(const ir::Program &p,
                                      const PredicateShapeSelector &selector) {
  using Role = PredicateShapeSelector::Role;
  using Body = PredicateShapeSelector::Body;
  if (selector.name.empty()) throw std::runtime_error("predicate selector: empty name");
  auto role_matches = [&](ir::Predicate::Role role) {
    switch (selector.role) {
      case Role::kSource: return role == ir::Predicate::Role::kSource;
      case Role::kRealization: return role == ir::Predicate::Role::kRealization;
      case Role::kType: return role == ir::Predicate::Role::kType;
    }
    return false;
  };
  auto body_matches = [&](ir::Predicate::Body body) {
    switch (selector.body) {
      case Body::kEqual: return body == ir::Predicate::kEqual;
      case Body::kMem: return body == ir::Predicate::kMem;
      case Body::kMod: return body == ir::Predicate::kMod;
      case Body::kCross: return body == ir::Predicate::kCross;
    }
    return false;
  };
  size_t result = SIZE_MAX;
  for (size_t i = 0; i < p.predicates.size(); ++i) {
    const auto &q = p.predicates[i];
    if (q.name != selector.name || !role_matches(q.role) || !body_matches(q.body)) continue;
    if (result != SIZE_MAX)
      throw std::runtime_error("predicate selector '" + selector.name + "': ambiguous meaning");
    result = i;
  }
  if (result == SIZE_MAX)
    throw std::runtime_error("predicate selector '" + selector.name + "': missing meaning");
  return result;
}

// Resolve a shared-expression name from structural coordinates. Every step
// checks its constructor's arity; invalid paths never fall back to an index.
inline ir::Id resolve_shape_node(const ir::Program &p, const NamedIds &values,
                                 const NamedIds &predicates,
                                 const ShapeExprSelector &selector) {
  using Root = ShapeExprSelector::Root;
  using Edge = ShapeExprSelector::Edge;
  auto bad = [&]() -> void {
    throw std::runtime_error("expression selector '" + selector.name + "': invalid structure");
  };
  ir::Id id = ir::kNone;
  if (selector.root == Root::kValueDefinition) {
    const size_t v = resolve_shape_names("expression value", values, {selector.name}).at(0);
    if (v >= p.values.size()) bad();
    const auto &value = p.values[v];
    if (value.kind != ir::Value::kBound && value.kind != ir::Value::kPubExpr) bad();
    id = value.expr;
  } else {
    const size_t q = resolve_shape_names("expression predicate", predicates, {selector.name}).at(0);
    if (q >= p.predicates.size()) bad();
    const auto &pred = p.predicates[q];
    switch (selector.root) {
      case Root::kPredicateLeft: id = pred.lhs; break;
      case Root::kPredicateRight: id = pred.rhs; break;
      case Root::kPredicateSet:
        if (pred.body != ir::Predicate::kMem || !pred.range.empty()) bad();
        id = pred.set; break;
      default: bad();
    }
  }
  for (const auto &step : selector.path) {
    if (step.edge != Edge::kArgument && step.argument != 0) bad();
    if (id >= p.nodes.size()) bad();
    const auto &node = p.nodes[id];
    const bool binary = node.op == ir::Expr::kAdd || node.op == ir::Expr::kSub ||
        node.op == ir::Expr::kMul || node.op == ir::Expr::kConcat;
    const bool unary = node.op == ir::Expr::kScale || node.op == ir::Expr::kReindex ||
        node.op == ir::Expr::kLinear || node.op == ir::Expr::kProd || node.op == ir::Expr::kApply;
    switch (step.edge) {
      case Edge::kFirst:
        if (!binary && !unary && node.op != ir::Expr::kMux) bad();
        id = node.a; break;
      case Edge::kSecond:
        if (!binary && node.op != ir::Expr::kMux) bad();
        id = node.b; break;
      case Edge::kThird:
        if (node.op != ir::Expr::kMux) bad();
        id = node.c; break;
      case Edge::kShared:
        if (node.op != ir::Expr::kRef || node.x >= p.exprs.size()) bad();
        id = p.exprs[node.x]; break;
      case Edge::kArgument:
        if (node.op != ir::Expr::kLogic || step.argument >= node.args.size()) bad();
        id = node.args[step.argument]; break;
      default: bad();
    }
  }
  if (id >= p.nodes.size()) bad();
  return id;
}

// A shared-expression selector must end at a reference, never an inline tree.
inline size_t resolve_shape_expr(const ir::Program &p, const NamedIds &values,
                                 const NamedIds &predicates,
                                 const ShapeExprSelector &selector) {
  const auto &node = p.nodes.at(resolve_shape_node(p, values, predicates, selector));
  if (node.op != ir::Expr::kRef || node.x >= p.exprs.size())
    throw std::runtime_error("expression selector '" + selector.name + "': not a shared entry");
  return node.x;
}

// A value selector must end at a leaf, including a compiler-created constant.
inline size_t resolve_shape_value(const ir::Program &p, const NamedIds &values,
                                  const NamedIds &predicates,
                                  const ShapeExprSelector &selector) {
  const auto &node = p.nodes.at(resolve_shape_node(p, values, predicates, selector));
  if (node.op != ir::Expr::kLeaf || node.x >= p.values.size())
    throw std::runtime_error("value selector '" + selector.name + "': not a value leaf");
  return node.x;
}

inline ResolvedShapeInputs resolve_shape_inputs(const NamedShapeInputs &declared,
                                                 const NamedIds &values,
                                                 const NamedIds &predicates,
                                                 const NamedIds &exprs) {
  // The optional names the program lacks are dropped; an optional name
  // that names no value or predicate request is an error.
  NamedShapeInputs names = declared;
  auto drop_absent = [&](std::vector<std::string> &requested, const NamedIds &available) {
    std::vector<std::string> kept;
    for (const std::string &n : requested) {
      const bool optional = std::find(names.optional.begin(), names.optional.end(), n) !=
                            names.optional.end();
      const bool present = std::any_of(available.begin(), available.end(),
                                       [&](const auto &e) { return e.first == n; });
      if (!optional || present) kept.push_back(n);
    }
    requested = std::move(kept);
  };
  for (const std::string &n : names.optional)
    if (std::find(names.values.begin(), names.values.end(), n) == names.values.end() &&
        std::find(names.predicates.begin(), names.predicates.end(), n) == names.predicates.end())
      throw std::runtime_error("optional shape name '" + n + "': no value or predicate request");
  drop_absent(names.values, values);
  drop_absent(names.predicates, predicates);
  std::vector<std::pair<size_t, size_t>> ranges;
  for (const auto &[first, last] : names.source_predicate_ranges) {
    const size_t lo = resolve_shape_names("source predicate range", predicates, {first}).at(0);
    const size_t hi = resolve_shape_names("source predicate range", predicates, {last}).at(0);
    if (lo > hi) throw std::runtime_error("source predicate range: '" + first + "' after '" + last + "'");
    ranges.emplace_back(lo, hi);
  }
  std::vector<ResolvedShapeFamily> families;
  for (const auto &f : names.families) {
    ResolvedShapeFamily out{f.name, {}};
    for (const auto &row : f.rows)
      out.rows.push_back({resolve_shape_names("family predicate", predicates, row.predicates),
                          resolve_shape_names("family expression", exprs, row.exprs),
                          resolve_shape_names("family value", values, row.values)});
    families.push_back(std::move(out));
  }
  return {names, resolve_shape_names("value", values, names.values),
      resolve_shape_names("predicate", predicates, names.predicates),
      resolve_shape_names("expression", exprs, names.exprs),
      resolve_shape_names("predicate header", predicates, names.equal_headers),
      resolve_shape_names("private field source anchor", values, names.private_field_sources),
      std::move(ranges), std::move(families)};
}

inline std::string shape_fact_name(const std::string &kind, const std::string &name,
                                   const std::string &part);

// Whether program P is of the V2 proof format: a domain under the
// single-hand GKR, the product-free commitment or the evaluation test.
inline bool v2_program(const ir::Program &p) {
  for (const auto &d : p.domains)
    if (d.single_hand || d.product_free || d.eval) return true;
  return false;
}

// The base b of the bound value X's digit sum: X's expression is the
// left-nested sum `d_0 + b d_1 + b^2 d_2 + …` (Lean
// `MLDSA44.Emulated.DigitLayout.expr`, each weight a `.scale (.const b^t)`
// of a leaf, at least two digits, the digits distinct), possibly followed by
// further terms that do not continue the powers. WHAT names X in errors.
inline size_t digit_base(const ir::Program &p, const ir::Value &x, const std::string &what) {
  if (x.kind != ir::Value::kBound || x.expr >= p.nodes.size())
    throw std::runtime_error(what + " is no bound value");
  // The sum's terms, first to last.
  std::vector<ir::Id> terms;
  ir::Id e = x.expr;
  while (p.nodes.at(e).op == ir::Expr::kAdd) {
    terms.push_back(p.nodes[e].b);
    e = p.nodes[e].a;
    if (e >= p.nodes.size()) throw std::runtime_error(what + ": a term outside the nodes");
  }
  terms.push_back(e);
  std::reverse(terms.begin(), terms.end());
  // The weight of term T (a scaled leaf; 0: none, or above 2^64).
  auto leaf_of = [&](ir::Id t) -> ir::Id {
    const ir::Expr &n = p.nodes.at(t);
    if (n.op == ir::Expr::kLeaf) return ir::Id(n.x);
    if (n.op != ir::Expr::kScale || n.a >= p.nodes.size() || p.nodes[n.a].op != ir::Expr::kLeaf)
      return ir::kNone;
    return ir::Id(p.nodes[n.a].x);
  };
  auto weight_of = [&](ir::Id t) -> unsigned __int128 {
    const ir::Expr &n = p.nodes.at(t);
    if (n.op != ir::Expr::kScale || leaf_of(t) == ir::kNone || n.x >= p.coefs.size()) return 0;
    const ir::Coef &c = p.coefs[n.x];
    if (!c.is_const || c.c.empty() || c.c.size() > 20 ||
        c.c.find_first_not_of("0123456789") != std::string::npos)
      return 0;
    unsigned __int128 w = 0;
    for (char d : c.c) w = 10 * w + unsigned(d - '0');
    return w;
  };
  if (terms.size() < 2 || p.nodes.at(terms[0]).op != ir::Expr::kLeaf)
    throw std::runtime_error(what + "'s sum does not begin with a digit");
  const unsigned __int128 b = weight_of(terms[1]);
  if (b < 2 || b > UINT64_MAX)
    throw std::runtime_error(what + "'s second term is no digit weight of a base");
  std::set<ir::Id> digits{leaf_of(terms[0]), leaf_of(terms[1])};
  unsigned __int128 power = b;
  for (size_t t = 2; t < terms.size() && power <= UINT64_MAX / b; ++t) {
    if (weight_of(terms[t]) != power * b) break;
    power *= b;
    digits.insert(leaf_of(terms[t]));
  }
  size_t count = 2;
  for (unsigned __int128 q = b; q != power; q *= b) ++count;
  if (digits.size() != count) throw std::runtime_error(what + " repeats a digit");
  return size_t(b);
}

// The family (GRID false: one row) or grid of ROWS rows of the identifiers
// IDS, named NAMES, row-major: its Lean term and its numbers (base, stride
// and count; a grid's base, row stride, rows, stride and count). An error
// unless the rows are equal and nonempty and every member lies at
// base + rowStride * r + stride * i.
struct NamingGrid {
  std::string term;
  std::vector<size_t> numbers;
};

inline NamingGrid naming_grid(const std::string &what, const std::vector<size_t> &ids,
                              const std::vector<std::string> &names, size_t rows, bool grid) {
  auto num = [](size_t n) { return std::to_string(n); };
  if (!grid) rows = 1;
  if (rows == 0 || ids.empty() || ids.size() % rows != 0 || names.size() != ids.size())
    throw std::runtime_error(what + ": not " + num(rows) + " equal nonempty rows");
  const size_t count = ids.size() / rows;
  // A stride is the difference of the first two entries (0: one entry).
  auto stride_of = [&](size_t a, size_t b) {
    if (ids[b] <= ids[a]) throw std::runtime_error(what + ": the members do not increase");
    return ids[b] - ids[a];
  };
  const size_t stride = count > 1 ? stride_of(0, 1) : 0;
  const size_t row_stride = rows > 1 ? stride_of(0, count) : 0;
  for (size_t r = 0; r < rows; ++r)
    for (size_t i = 0; i < count; ++i)
      if (ids[r * count + i] != ids[0] + row_stride * r + stride * i)
        throw std::runtime_error(what + ": member '" + names[r * count + i] + "' off the stride");
  const std::string base = "⟨" + num(ids[0]) + "⟩";
  if (grid)
    return {"⟨" + base + ", " + num(row_stride) + ", " + num(rows) + ", " + num(stride) + ", " +
                num(count) + "⟩",
            {ids[0], row_stride, rows, stride, count}};
  return {"⟨" + base + ", " + num(stride) + ", " + num(count) + "⟩", {ids[0], stride, count}};
}

// The naming schema SCHEMA at program P: each field's objects found by name
// in the tables VALUES, PREDICATES and EXPRS (the program's names and the
// application's aliases, as resolve_shape_inputs reads them), the
// program's challenges, domains and fields by their names. At a program of
// the V2 format the schema's own class holds the fields not marked V1, and
// list members marked V1 are dropped; at a published program the V1
// extension (when the schema has one) holds every field; at a program
// drawing the schema's redrawn challenges twice the redraw extension holds
// the fields marked REDRAW too, and each redraw is checked (the pair is the
// program's, the values hold the two challenges, each copy is its first
// predicate read at the redraw). Every emitted
// identifier is checked against P: it lies in its table, a constant is a
// value of kind constant, an index map is a `.reindex`'s or a bit view's,
// a family's or grid's members are at their strides, a selected shared
// expression (a vector's or matrix's entry too) is a shared entry. The
// fields of an embedding's challenges' images are left for
// resolve_embedding_challenges. A missing or
// ambiguous name, a malformed field or a failed check is an error, never a
// positional fallback. EMBEDDINGS are the names of the configuration's
// embeddings, whose data an embedding field reads.
inline ResolvedNaming resolve_naming(const ir::Program &p, const NamingSchema &schema,
                                     const NamedIds &values, const NamedIds &predicates,
                                     const NamedIds &exprs,
                                     const std::vector<std::string> &embeddings = {}) {
  using Kind = NamingField::Kind;
  using Form = NamingField::Form;
  ResolvedNaming out{schema, {}, {}};
  if (schema.fields.empty()) return out;
  if (schema.schema.empty() || schema.module.empty())
    throw std::runtime_error("naming schema: no class or module");
  const bool v2 = v2_program(p);
  NamedIds chals, domains, fields;
  for (size_t i = 0; i < p.challenges.size(); ++i) chals.emplace_back(p.challenges[i].name, i);
  // The schema's redrawn challenges the program draws twice: all of them
  // (the redraw extension) or none. A redrawn challenge's field is a shared
  // one or the extension's own (resolved only where the program draws it
  // twice).
  if (schema.redraws.empty() != schema.schema_redraw.empty())
    throw std::runtime_error("naming schema: a redraw extension and its redraws go together");
  size_t drawn = 0;
  for (const NamingRedraw &r : schema.redraws) {
    const auto at = std::find_if(schema.fields.begin(), schema.fields.end(),
                                 [&](const NamingField &f) { return f.field == r.chal; });
    if (at == schema.fields.end() || at->kind != Kind::kChal || at->form != Form::kOne ||
        at->names.size() != 1 || at->v1)
      throw std::runtime_error("naming redraw '" + r.chal + "': not a single challenge field");
    const size_t j = resolve_shape_names("naming redraw", chals, at->names).at(0);
    if (std::any_of(p.redraws.begin(), p.redraws.end(),
                    [&](const auto &x) { return size_t(x.first) == j; }))
      ++drawn;
  }
  if (drawn != 0 && drawn != schema.redraws.size())
    throw std::runtime_error("naming schema: the program draws some of the schema's redrawn "
                             "challenges twice, not all");
  const bool redraws = drawn != 0;
  if (redraws && !v2 && !schema.schema_v1.empty())
    throw std::runtime_error("naming schema: a published program draws a challenge twice");
  out.cls = redraws                               ? schema.schema_redraw
            : !v2 && !schema.schema_v1.empty() ? schema.schema_v1
                                                  : schema.schema;
  for (size_t i = 0; i < p.domains.size(); ++i) domains.emplace_back(p.domains[i].name, i);
  // A field is named by a domain: that domain's field (a field's own name
  // may change with the profile).
  for (size_t i = 0; i < p.domains.size(); ++i) fields.emplace_back(p.domains[i].name, p.domains[i].field);
  auto num = [](size_t n) { return std::to_string(n); };
  auto cls_of = [&](const NamingField &f) {
    return f.v1 ? schema.schema_v1 : f.redraw ? schema.schema_redraw : schema.schema;
  };
  std::set<std::string> seen;
  for (const NamingField &f : schema.fields) {
    const std::string what = "naming field '" + f.field + "'";
    if (f.field.empty()) throw std::runtime_error("naming schema: empty field");
    if (!seen.insert(f.field).second) throw std::runtime_error(what + ": declared twice");
    if (f.v1 && schema.schema_v1.empty())
      throw std::runtime_error(what + ": a V1 field of a schema with no V1 extension");
    if (f.redraw && (schema.schema_redraw.empty() || f.v1))
      throw std::runtime_error(what + ": a redraw field of a schema with no redraw extension, "
                               "or of the V1 extension");
    if (f.v1 && v2) continue;
    if (f.redraw && !redraws) continue;
    if (f.kind == Kind::kCount) {
      if (f.form != Form::kOne || f.names.size() != 1)
        throw std::runtime_error(what + ": a count names one table");
      const std::string &t = f.names[0];
      size_t n = 0;
      if (t == "challenges") n = p.challenges.size();
      else if (t == "predicates") n = p.predicates.size();
      else if (t == "exprs") n = p.exprs.size();
      else if (t == "phases") n = p.phases;
      else throw std::runtime_error(what + ": no table '" + t + "'");
      out.fields.push_back({f.field, num(n), cls_of(f), ResolvedNamingField::Shape::kScalar, {n}});
      continue;
    }
    // A range bound: the one N of the named range predicates' `.range N`.
    if (f.kind == Kind::kBound) {
      if (f.form != Form::kOne || f.names.empty())
        throw std::runtime_error(what + ": a bound names its range predicates");
      std::string bound;
      for (const std::string &n : f.names) {
        const size_t q = resolve_shape_names(what, predicates, {n}).at(0);
        if (q >= p.predicates.size())
          throw std::runtime_error(what + ": predicate " + num(q) + " outside the program's table");
        const ir::Predicate &x = p.predicates[q];
        if (x.body != ir::Predicate::kMem || x.set != ir::kNone || x.range.empty())
          throw std::runtime_error(what + ": '" + n + "' is no lookup into a range");
        if (!bound.empty() && x.range != bound)
          throw std::runtime_error(what + ": '" + n + "' has range " + x.range + ", not " + bound);
        bound = x.range;
      }
      if (bound.find_first_not_of("0123456789") != std::string::npos)
        throw std::runtime_error(what + ": the range " + bound + " is no natural");
      out.fields.push_back({f.field, bound, cls_of(f), ResolvedNamingField::Shape::kScalar,
                            {size_t(std::stoull(bound))}, false, false, Kind::kBound});
      continue;
    }
    // A digit base: the one b of the named bound values' digit sums.
    if (f.kind == Kind::kDigitBase) {
      if (f.form != Form::kOne || f.names.empty())
        throw std::runtime_error(what + ": a digit base names its bound values");
      size_t base = 0;
      for (const std::string &n : f.names) {
        const size_t v = resolve_shape_names(what, values, {n}).at(0);
        if (v >= p.values.size())
          throw std::runtime_error(what + ": value " + num(v) + " outside the program's table");
        const size_t b = digit_base(p, p.values[v], what + ": '" + n + "'");
        if (base != 0 && b != base)
          throw std::runtime_error(what + ": '" + n + "' has base " + num(b) + ", not " +
                                   num(base));
        base = b;
      }
      out.fields.push_back({f.field, num(base), cls_of(f), ResolvedNamingField::Shape::kScalar,
                            {base}, false, false, Kind::kDigitBase});
      continue;
    }
    if (f.kind == Kind::kEmbedding) {
      if (f.form != Form::kOne || f.names.size() != 1)
        throw std::runtime_error(what + ": an embedding field names one embedding");
      if (std::count(embeddings.begin(), embeddings.end(), f.names[0]) != 1)
        throw std::runtime_error(what + ": no single embedding '" + f.names[0] + "'");
      out.fields.push_back(
          {f.field, "Shapes." + shape_fact_name("embedding", f.names[0], "data"), cls_of(f)});
      out.reads_shapes = true;
      continue;
    }
    // The images of an embedding's challenges: resolved with the
    // embedding's data (resolve_embedding_challenges).
    if (f.form == Form::kEmbeddingChallenges) {
      if (f.kind != Kind::kChal || f.names.size() != 1 || !f.selector.empty() || f.bits)
        throw std::runtime_error(what + ": an embedding's challenges name one embedding");
      if (std::count(embeddings.begin(), embeddings.end(), f.names[0]) != 1)
        throw std::runtime_error(what + ": no single embedding '" + f.names[0] + "'");
      ResolvedNamingField r{f.field, {}, cls_of(f), ResolvedNamingField::Shape::kFamily};
      r.kind = Kind::kChal;
      r.embedding = f.names[0];
      out.fields.push_back(std::move(r));
      continue;
    }
    // A shared expression or a constant by one named selector: the shared
    // entry, or the constant value's leaf, it reaches.
    if (f.form == Form::kOne && !f.selector.empty() && !f.selector[0].name.empty() &&
        (f.kind == Kind::kExpr || f.kind == Kind::kConst)) {
      if (f.selector.size() != 1 || !f.names.empty() || f.bits)
        throw std::runtime_error(what + ": a selected field has one selector and no names");
      const size_t id = f.kind == Kind::kExpr
                            ? resolve_shape_expr(p, values, predicates, f.selector[0])
                            : resolve_shape_value(p, values, predicates, f.selector[0]);
      const size_t size = f.kind == Kind::kExpr ? p.exprs.size() : p.values.size();
      if (id >= size)
        throw std::runtime_error(what + ": identifier " + num(id) + " outside the program's table");
      if (f.kind == Kind::kConst && p.values[id].kind != ir::Value::kConstant)
        throw std::runtime_error(what + ": the selected value " + num(id) + " is not a constant");
      out.fields.push_back({f.field, "⟨" + num(id) + "⟩", cls_of(f),
                            ResolvedNamingField::Shape::kScalar, {id}, false, false, f.kind,
                            {id}});
      continue;
    }
    if (f.kind == Kind::kIndexMap) {
      if (f.form != Form::kOne)
        throw std::runtime_error(what + ": an index map is one map");
      ir::Id node = ir::kNone;
      if (!f.selector.empty()) {
        if (!f.names.empty() || f.bits || f.selector.size() != 1)
          throw std::runtime_error(what + ": a selected map has one selector and no names");
        node = resolve_shape_node(p, values, predicates, f.selector[0]);
      } else if (f.names.size() != 1) {
        throw std::runtime_error(what + ": not one name");
      } else if (f.bits) {
        const size_t v = resolve_shape_names(what, values, f.names).at(0);
        const ir::Value &x = p.values.at(v);
        if (x.kind != ir::Value::kBits || x.select >= p.index_maps.size())
          throw std::runtime_error(what + ": value '" + f.names[0] + "' is not a bit view");
        out.fields.push_back({f.field, "idx" + num(x.select), cls_of(f)});
        continue;
      } else {
        const size_t e = resolve_shape_names(what, exprs, f.names).at(0);
        node = p.exprs.at(e);
      }
      const ir::Expr &n = p.nodes.at(node);
      if (n.op != ir::Expr::kReindex || n.x >= p.index_maps.size())
        throw std::runtime_error(what + ": not a reindex");
      out.fields.push_back({f.field, "idx" + num(n.x), cls_of(f)});
      continue;
    }
    // A family or grid of shared expressions may select each member from
    // the predicate its name names (one selector); a vector or matrix
    // selects its entries so (each name a row, each selector a column).
    const bool tabular = f.form == Form::kVector || f.form == Form::kMatrix;
    const bool member_selector = !f.selector.empty() &&
        (f.form == Form::kFamily || f.form == Form::kGrid || tabular) && f.kind == Kind::kExpr;
    if (tabular && !member_selector)
      throw std::runtime_error(what + ": a vector or matrix selects shared expressions");
    if (member_selector &&
        ((!tabular && f.selector.size() != 1) ||
         std::any_of(f.selector.begin(), f.selector.end(),
                     [](const ShapeExprSelector &x) { return !x.name.empty(); })))
      throw std::runtime_error(what + ": a member selector is one selector with no name");
    if (f.bits || (!f.selector.empty() && !member_selector))
      throw std::runtime_error(what + ": a selector names an index map, one shared expression or "
                               "constant, or members; a bit view an index map");
    const NamedIds *table = nullptr;
    size_t size = 0;
    switch (f.kind) {
      case Kind::kValue:
      case Kind::kConst: table = &values; size = p.values.size(); break;
      case Kind::kPred: table = &predicates; size = p.predicates.size(); break;
      case Kind::kExpr: table = &exprs; size = p.exprs.size(); break;
      case Kind::kChal: table = &chals; size = p.challenges.size(); break;
      case Kind::kDomain: table = &domains; size = p.domains.size(); break;
      case Kind::kField: table = &fields; size = p.fields.size(); break;
      default: break;
    }
    // One name's object, checked against the program.
    auto id_of = [&](const std::string &name) {
      const size_t id = resolve_shape_names(what, *table, {name}).at(0);
      if (id >= size)
        throw std::runtime_error(what + ": identifier " + num(id) + " outside the program's table");
      if (f.kind == Kind::kConst && p.values[id].kind != ir::Value::kConstant)
        throw std::runtime_error(what + ": '" + name + "' is not a constant");
      return id;
    };
    auto term = [&](size_t id) { return "⟨" + num(id) + "⟩"; };
    // The names the program has: a V1 member is dropped at V2.
    std::vector<std::string> names;
    bool runs = false;
    for (const std::string &n : f.names) {
      if (v2 && std::find(f.v1_members.begin(), f.v1_members.end(), n) != f.v1_members.end())
        continue;
      if (std::find(f.optional_members.begin(), f.optional_members.end(), n) !=
              f.optional_members.end() &&
          std::none_of(table->begin(), table->end(), [&](const auto &e) { return e.first == n; }))
        continue;
      if (n.size() > 3 && n.compare(n.size() - 3, 3, ".d*") == 0) {
        if (f.form != Form::kList || f.kind != Kind::kValue)
          throw std::runtime_error(what + ": a digit run is a list of values");
        for (std::string &d : digit_run(what, values, n.substr(0, n.size() - 3)))
          names.push_back(std::move(d));
        runs = true;
        continue;
      }
      names.push_back(n);
    }
    for (const std::string &n : f.v1_members)
      if (std::find(f.names.begin(), f.names.end(), n) == f.names.end())
        throw std::runtime_error(what + ": V1 member '" + n + "' is no member");
    for (const std::string &n : f.optional_members)
      if (std::find(f.names.begin(), f.names.end(), n) == f.names.end())
        throw std::runtime_error(what + ": optional member '" + n + "' is no member");
    if ((!f.v1_members.empty() || !f.optional_members.empty()) && f.form != Form::kList)
      throw std::runtime_error(what + ": V1 or optional members belong to a list");
    std::vector<size_t> ids;
    for (const std::string &n : names) {
      if (!member_selector) {
        ids.push_back(id_of(n));
        continue;
      }
      for (ShapeExprSelector sel : f.selector) {
        sel.name = n;
        ids.push_back(resolve_shape_expr(p, values, predicates, sel));
        if (ids.back() >= size)
          throw std::runtime_error(what + ": identifier " + num(ids.back()) +
                                   " outside the program's table");
      }
    }
    // A range ending before a named predicate takes its first name only.
    if (!f.before.empty()) {
      if (f.form != Form::kRange || f.kind != Kind::kPred || ids.size() != 1)
        throw std::runtime_error(what + ": a computed end belongs to a predicate range");
      const size_t next = id_of(f.before);
      if (next == 0) throw std::runtime_error(what + ": no predicate before '" + f.before + "'");
      ids.push_back(next - 1);
      names.push_back("(before) " + f.before);
    }
    if (!f.domain.empty()) {
      if (f.form != Form::kRange || f.kind != Kind::kPred || ids.size() != 2)
        throw std::runtime_error(what + ": a domain check belongs to a predicate range");
      const size_t dom = resolve_shape_names(what, domains, {f.domain}).at(0);
      for (size_t q = ids[0]; q <= ids[1] && q < p.predicates.size(); ++q)
        if (p.predicates[q].domain != dom)
          throw std::runtime_error(what + ": predicate " + num(q) + " is not of domain '" +
                                   f.domain + "'");
    }
    std::string text;
    using Shape = ResolvedNamingField::Shape;
    Shape shape = Shape::kList;
    std::vector<size_t> numbers = ids;
    switch (f.form) {
      case Form::kOne:
        if (ids.size() != 1) throw std::runtime_error(what + ": not one name");
        text = term(ids[0]);
        shape = Shape::kScalar;
        break;
      case Form::kList:
        text = "[";
        for (size_t i = 0; i < ids.size(); ++i) text += (i ? ", " : "") + term(ids[i]);
        text += "]";
        break;
      case Form::kRange:
        if (ids.size() != 2) throw std::runtime_error(what + ": a range is two names");
        if (ids[0] > ids[1])
          throw std::runtime_error(what + ": '" + names[0] + "' after '" + names[1] + "'");
        text = "⟨" + term(ids[0]) + ", " + term(ids[1]) + "⟩";
        shape = Shape::kRange;
        break;
      case Form::kFamily:
      case Form::kGrid: {
        NamingGrid g = naming_grid(what, ids, names, f.rows, f.form == Form::kGrid);
        text = std::move(g.term);
        numbers = std::move(g.numbers);
        shape = f.form == Form::kGrid ? Shape::kGrid : Shape::kFamily;
        break;
      }
      case Form::kRealizationPreds: {
        if (f.kind != Kind::kPred || !f.names.empty())
          throw std::runtime_error(what + ": the realization's predicates are unnamed");
        text = "[";
        numbers.clear();
        for (size_t q = 0; q < p.predicates.size(); ++q) {
          if (!realization_predicate(p, p.predicates[q])) continue;
          text += (numbers.empty() ? "" : ", ") + term(q);
          numbers.push_back(q);
        }
        text += "]";
        for (const ir::Predicate &q : p.predicates)
          out.predicate_roles.push_back(predicate_role_term(q));
        for (const ir::Value &v : p.values)
          out.value_roles.push_back(v.owner == ir::kNone ? ".source"
                                                         : ".realization " + num(v.owner));
        break;
      }
      case Form::kVector:
      case Form::kMatrix: {
        const size_t rows = names.size(), cols = f.selector.size();
        if (ids.empty() || (f.form == Form::kVector && rows != 1 && cols != 1))
          throw std::runtime_error(what + ": a vector is one name or one selector, a matrix "
                                   "nonempty");
        auto row = [&](size_t from, size_t n) {
          std::string r = "![";
          for (size_t i = 0; i < n; ++i) r += (i ? ", " : "") + num(ids[from + i]);
          return r + "]";
        };
        if (f.form == Form::kVector) {
          text = "Id.vec " + row(0, ids.size());
          shape = Shape::kVector;
          break;
        }
        text = "Id.mat ![";
        for (size_t r = 0; r < rows; ++r) text += (r ? ", " : "") + row(r * cols, cols);
        text += "]";
        shape = Shape::kMatrix;
        break;
      }
      case Form::kEmbeddingChallenges:
        throw std::runtime_error(what + ": an embedding's challenges resolve with its data");
      case Form::kSourceChallenges: {
        if (f.kind != Kind::kChal || !f.names.empty())
          throw std::runtime_error(what + ": the source challenges are challenges, unnamed");
        text = "[";
        numbers.clear();
        for (size_t j = 0; j < p.challenges.size(); ++j) {
          if (p.challenges[j].role != ir::Challenge::Role::kSource) continue;
          text += (numbers.empty() ? "" : ", ") + term(j);
          numbers.push_back(j);
        }
        text += "]";
        break;
      }
    }
    std::vector<size_t> members =
        f.form == Form::kRealizationPreds || f.form == Form::kSourceChallenges ? numbers : ids;
    out.fields.push_back({f.field, std::move(text), cls_of(f), shape, std::move(numbers),
                          runs || !f.optional_members.empty(),
                          f.form == Form::kRealizationPreds, f.kind, std::move(members)});
  }
  // A fact that its fields cover the predicates: every predicate is checked.
  auto check_cover = [&](const std::string &what, const std::vector<std::string> &fields) {
    std::vector<const ResolvedNamingField *> covers;
    for (const std::string &c : fields) {
      const ResolvedNamingField *at = nullptr;
      for (const ResolvedNamingField &r : out.fields)
        if (r.field == c) at = &r;
      if (at == nullptr || at->kind != Kind::kPred)
        throw std::runtime_error(what + ": no predicate field '" + c + "'");
      covers.push_back(at);
    }
    for (size_t q = 0; q < p.predicates.size(); ++q) {
      bool held = false;
      for (const ResolvedNamingField *r : covers)
        held = held || (r->shape == ResolvedNamingField::Shape::kRange
                            ? r->members.at(0) <= q && q <= r->members.at(1)
                            : std::count(r->members.begin(), r->members.end(), q) > 0);
      if (!held)
        throw std::runtime_error(what + ": predicate " + num(q) + " ('" + p.predicates[q].name +
                                 "') is in none of its fields");
    }
  };
  for (const NameFact &fact : schema.name_facts) {
    if (fact.covers.empty() || (fact.v1 && v2) || (fact.redraw && !redraws)) continue;
    check_cover("name fact '" + fact.name + "'", fact.covers);
  }
  if (!schema.facts_cover.empty()) {
    if (schema.facts_class.empty())
      throw std::runtime_error("naming schema: a covering fact of no facts class");
    check_cover("facts class " + schema.facts_class, schema.facts_cover);
  }
  if (!redraws) return out;
  // The redraws, each checked against the program.
  for (const auto &[a, b] : p.redraws) out.program_redraws.emplace_back(a, b);
  auto scalar = [&](const std::string &field, Kind kind) -> size_t {
    for (const ResolvedNamingField &r : out.fields)
      if (r.field == field) {
        if (r.kind != kind || r.shape != ResolvedNamingField::Shape::kScalar)
          throw std::runtime_error("naming redraw: field '" + field + "' is of another kind");
        return r.members.at(0);
      }
    throw std::runtime_error("naming redraw: no field '" + field + "' at the program");
  };
  for (const NamingRedraw &r : schema.redraws) {
    const std::string what = "naming redraw '" + r.chal + "'";
    ResolvedRedraw x{r};
    x.chal = scalar(r.chal, Kind::kChal);
    x.copy = scalar(r.copy, Kind::kChal);
    if (std::none_of(p.redraws.begin(), p.redraws.end(), [&](const auto &d) {
          return size_t(d.first) == x.chal && size_t(d.second) == x.copy;
        }))
      throw std::runtime_error(what + ": challenge " + num(x.chal) + " is not drawn again as " +
                               num(x.copy));
    if (r.value.empty() != r.copy_value.empty() || (r.value.empty() && !r.preds.empty()))
      throw std::runtime_error(what + ": copies read the values of both draws");
    if (!r.value.empty()) {
      x.value = scalar(r.value, Kind::kValue);
      x.copy_value = scalar(r.copy_value, Kind::kValue);
      for (const auto &[v, j] : {std::pair{x.value, x.chal}, std::pair{x.copy_value, x.copy}}) {
        if (p.values.at(v).kind != ir::Value::kChallenge || size_t(p.values[v].ref) != j)
          throw std::runtime_error(what + ": value " + num(v) + " is not challenge " + num(j));
        if (p.challenges.at(j).sampler != ir::Challenge::Sampler::kFull)
          throw std::runtime_error(what + ": challenge " + num(j) + " is not drawn whole");
      }
    }
    for (const auto &[first, second] : r.preds) {
      const size_t q1 = scalar(first, Kind::kPred), q2 = scalar(second, Kind::kPred);
      const ir::Predicate &a = p.predicates.at(q1), &b = p.predicates.at(q2);
      size_t replaced = 0;
      if (q1 == q2 || a.body != ir::Predicate::kEqual || b.body != ir::Predicate::kEqual ||
          a.domain != b.domain ||
          !redrawn_node(p, a.lhs, b.lhs, x.value, x.copy_value, replaced) ||
          !redrawn_node(p, a.rhs, b.rhs, x.value, x.copy_value, replaced) || replaced == 0)
        throw std::runtime_error(what + ": predicate '" + b.name + "' is not '" + a.name +
                                 "' read at the redraw");
      x.preds.emplace_back(q1, q2);
    }
    out.redraws.push_back(std::move(x));
  }
  return out;
}

// The fields of the naming N that are an embedding's challenges' images
// (ResolvedNamingField::embedding), from CHALS, each embedding's challenge
// images (Lean `EmbedData.chals`, in its source's order) by its name: each
// a family, checked regular (naming_grid). An embedding absent from CHALS
// is an error.
inline void resolve_embedding_challenges(
    ResolvedNaming &n, const std::map<std::string, std::vector<size_t>> &chals) {
  for (ResolvedNamingField &f : n.fields) {
    if (f.embedding.empty()) continue;
    const std::string what = "naming field '" + f.field + "'";
    const auto it = chals.find(f.embedding);
    if (it == chals.end())
      throw std::runtime_error(what + ": the embedding '" + f.embedding + "' has no data");
    std::vector<std::string> names;
    for (size_t j = 0; j < it->second.size(); ++j)
      names.push_back("image of the source's challenge " + std::to_string(j));
    NamingGrid g = naming_grid(what, it->second, names, 1, false);
    f.term = std::move(g.term);
    f.numbers = std::move(g.numbers);
    f.members = it->second;
  }
}

// The source-role format's name for ROLE (the role table's tag).
inline const char *source_role_name(SourceRole role) {
  switch (role) {
    case SourceRole::kHashWord: return "hashWord";
    case SourceRole::kHashBit: return "hashBit";
    case SourceRole::kSelection: return "selection";
    case SourceRole::kAWitness: return "aWitness";
    case SourceRole::kRingSigma: return "ringSigma";
    case SourceRole::kCarry: return "carry";
    case SourceRole::kStmtMember: return "stmtMember";
    case SourceRole::kInput: return "input";
  }
  return "unknown";
}

// The schema's grid of source-role slots G at a program whose source-role
// table is ROLES (by value; VALUES the program's value names), into OUT:
// each fixed slot of the table's format is checked to be the table's (the
// named value has exactly that role and slot), the grid's values' slots are
// read from the table (each of the grid's role) and checked to be a grid
// above the fixed slot G.fixed[G.above]. Nothing at a program with no
// source-role table or a schema with no grid; an error otherwise, never a
// positional fallback.
inline void resolve_role_slots(const RoleSlotGrid &g,
                               const std::vector<ResolvedSourceRole> &roles,
                               const NamedIds &values, ResolvedNaming &out) {
  if (g.cls.empty() || roles.empty()) return;
  const std::string what = "source-role slots '" + g.field + "'";
  auto num = [](size_t n) { return std::to_string(n); };
  auto role_of = [&](const std::string &name) -> const ResolvedSourceRole & {
    const size_t v = resolve_shape_names(what, values, {name}).at(0);
    for (const ResolvedSourceRole &r : roles)
      if (r.value == v) return r;
    throw std::runtime_error(what + ": value '" + name + "' has no source role");
  };
  for (const FixedSourceSlot &f : g.fixed) {
    const ResolvedSourceRole &r = role_of(f.name);
    if (r.role != f.role || r.slot != f.slot)
      throw std::runtime_error(what + ": '" + f.name + "' has role " + source_role_name(r.role) +
                               " at slot " + num(r.slot) + ", the format's `" + f.lean +
                               "` is role " + source_role_name(f.role) + " at slot " +
                               num(f.slot));
  }
  if (g.above >= g.fixed.size() || g.fixed[g.above].role != g.role)
    throw std::runtime_error(what + ": no fixed slot of the grid's role to lie above");
  std::vector<size_t> slots;
  for (const std::string &name : g.names) {
    const ResolvedSourceRole &r = role_of(name);
    if (r.role != g.role)
      throw std::runtime_error(what + ": '" + name + "' has role " + source_role_name(r.role));
    if (r.slot <= g.fixed[g.above].slot)
      throw std::runtime_error(what + ": '" + name + "''s slot " + num(r.slot) +
                               " is not above `" + g.fixed[g.above].lean + "`");
    slots.push_back(r.slot);
  }
  NamingGrid grid = naming_grid(what, slots, g.names, g.rows, true);
  out.slots_term = std::move(grid.term);
  out.slots_numbers = std::move(grid.numbers);
}

// An injective Lean identifier encoding. Escaping underscore too avoids
// collisions between a literal escape-looking name and an encoded byte.
inline std::string shape_fact_name(const std::string &kind, const std::string &name,
                             const std::string &part) {
  static const char hex[] = "0123456789abcdef";
  if (name.empty()) throw std::runtime_error(kind + ": empty name");
  std::string out = kind + "_";
  for (unsigned char c : name) {
    if ((c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
        (c >= '0' && c <= '9')) {
      out += char(c);
    } else {
      out += '_';
      out += hex[c >> 4];
      out += hex[c & 15];
    }
  }
  return out + "_" + part;
}
}  // namespace proofs::gordiehowe::compiler
#endif
