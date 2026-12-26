// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: a batch's operand maps, built from its predicates' views.
//
// A batch merges predicates of one batched form (batch_form.h): one Q, K
// affine operands per predicate, each an affine view of the domain's
// phase-0 cells, public values and constants. The instances are the
// predicates' coordinates, concatenated in declaration order. The operand
// map is built from the views themselves:
//
//   ViewDag      one predicate's operands as a DAG of affine steps (leaves,
//                constants, sums, scalings, index maps, broadcasts, sums
//                along an axis, constant factors), its leaves resolved by
//                the domain into spaces: a committed table (words of a
//                cell, or the bits of the packed run) or a public value.
//   BitViewMap   Bit operands in characteristic 2 (the bit-sliced
//                evaluator). Instances are 64-bit lanes. Predicates of one
//                structure (a loop of rounds, differing only in the cells
//                they read and in their constants) share a template: a lane
//                program compiled once, whose steps are lane rotations and
//                masks. Each predicate is a binding of the template's
//                leaves to table lanes; bindings that repeat by fixed
//                steps, in up to three nested loops, are one run
//                (Instance). Values a template reads twice (a
//                column parity, a permuted state) are lanes of their own, so
//                the host and the adjoint compute them once.
//   FieldViewMap Field-element operands (the subfield and full-field
//                evaluators): each operand coordinate's terms, the index
//                maps composed at compile time.
//
// Adjoints. Every view is applied by composing index maps; nothing is
// copied or permuted. The bit adjoint propagates, from each operand lane, a
// weight pattern (a rotation and a mask of the instance weights) through
// the lane program, and contracts a pattern with the dual basis into
// Frobenius forms on the table words where the remaining steps move whole
// words: per lane and Frobenius twist, a handful of products. The forms
// are the only buffer of the tables' size: in parallel, each chunk owns a
// range of their words and computes the blocks that start in it. A template's steps also run once symbolically at compile
// time (fold_steps): the weights are u_j eq(s, lane) and the patterns'
// contractions do not depend on the lane, so per proof each template's
// terms fold into tables with u_j taken in, and per instance the adjoint
// is one product of eq per (block, source lane, chunk). Each template
// takes the way of fewer products over the proof; both give the same
// forms.
//
// The bit phase (bit_phase.h) runs the same
// programs with one untwisted weight per entry and the basis eq(rho, b) in
// place of the dual basis (word_weights). Its prover reads them as weighted
// word references, grouped by the weight pattern over a word's bits that
// they carry (bit_phase_tables).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_VIEW_MAP_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_VIEW_MAP_H_

#include <algorithm>
#include <array>
#include <bit>
#include <cstring>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <tuple>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

#if defined(__x86_64__)
#include <immintrin.h>
#endif

#include "arrays/eqs.h"
#include "gf2k/gf2_128_x4.h"
#include "gordiehowe/compiler/batch_form.h"
#include "gordiehowe/compiler/bit_planes.h"
#include "gordiehowe/compiler/compile_times.h"
#include "gordiehowe/compiler/counting_field.h"
#include "gordiehowe/compiler/raw_bytes.h"
#include "gordiehowe/compiler/runtime_file.h"
#include "gordiehowe/compiler/test_switches.h"
#include "gordiehowe/core.h"
#include "gordiehowe/expr.h"
#include "gordiehowe/threads.h"
#include "sumcheck/boolean_skip.h"
#include "util/parallel.h"
#include "util/prover_profile.h"
#include "zk/zk_packed.h"

namespace proofs::gordiehowe::compiler {

// ------------------------------------------------------------- spaces --

// A coordinate a leaf reads: position POS of space SPACE (kZero: a zero).
struct SourceRef {
  static constexpr uint32_t kZero = ~uint32_t(0);
  uint32_t space = kZero;
  size_t pos = 0;
};

// A space a batch reads. Tables are committed: bit-sliced, the bits of a
// cell's words (or of the packed run's groups); otherwise a cell's
// coordinates. Publics are values both parties know when they prove and
// verify.
struct BatchSpace {
  enum Kind : uint8_t { kTable = 0, kPublic = 1 };
  Kind kind = kTable;
  // The cell or public node; kRun for the packed run.
  static constexpr size_t kRun = SIZE_MAX;
  size_t node = 0;
  // Positions: bits (bit-sliced) or coordinates.
  size_t size = 0;
};

// Resolves coordinates COORDS (null: all) of the node of a leaf term into
// their sources; false and WHY when the leaf is not admissible.
using LeafResolver =
    std::function<bool(size_t node, const std::vector<size_t> *coords,
                       std::vector<SourceRef> &, std::string &why)>;

// ------------------------------------------------------------ ViewDag --

// One predicate's operands as affine steps. Node kinds:
//   kLeaf       REFS (one per coordinate)
//   kConst      VALUES (a constant of the predicate, in the instance)
//   kAdd        kids[0] + kids[1]
//   kScale      K kids[0]
//   kGather     coordinate i is coordinate IDX[i] of the kids, concatenated
//   kBroadcast  kids[0] (one coordinate) repeated
//   kSum        sums of groups of W along the last axis (W = 0: all)
//   kMask       FACTOR[i] kids[0][i] (a constant factor per coordinate)
//   kNot        1 - kids[0]
template <class F>
struct ViewDag {
  using Elt = typename F::Elt;
  enum Op : uint8_t {
    kLeaf,
    kConst,
    kAdd,
    kScale,
    kGather,
    kBroadcast,
    kSum,
    kMask,
    kNot
  };
  struct Node {
    Op op = kLeaf;
    size_t n = 0;
    std::vector<uint32_t> kids;
    IndexArray idx;
    size_t w = 0;
    Elt k{};
    std::shared_ptr<const std::vector<Elt>> values;  // kConst, kMask
    std::vector<SourceRef> refs;                     // kLeaf
  };
  std::vector<Node> nodes;  // kids before parents
  std::vector<uint32_t> roots;
  // Spaces each leaf reads, in order of first use, and the position of the
  // first coordinate read from each (the leaf's binding).
  struct Binding {
    std::vector<uint32_t> space;
    std::vector<size_t> off;
  };
  std::vector<Binding> bind;  // per node (leaves only)

  // The template key: the structure, leaves by their positions relative to
  // their bindings (and, for lanes, each binding's offset mod ALIGN), and
  // constant factors by value; constants by their size. The key is the
  // bytes themselves (no digest): a leaf's coordinates as maximal runs of
  // consecutive positions in one binding, a factor of bits as a bitmap.
  std::vector<uint8_t> key(const F &f, size_t align) const {
    std::vector<uint8_t> out;
    put_u64(out, nodes.size());
    for (size_t v = 0; v < nodes.size(); ++v) {
      const Node &x = nodes[v];
      put_u64(out, x.op);
      put_u64(out, x.n);
      put_u64(out, x.kids.size());
      for (uint32_t k : x.kids) put_u64(out, k);
      put_u64(out, x.w);
      if (x.op == kGather)
        out.insert(out.end(), x.idx.digest().begin(), x.idx.digest().end());
      if (x.op == kScale) put_elt(f, out, x.k);
      if (x.op == kMask) put_values(f, out, *x.values);
      if (x.op == kLeaf) {
        const Binding &b = bind[v];
        put_u64(out, b.space.size());
        for (size_t s = 0; s < b.space.size(); ++s)
          put_u64(out, align ? b.off[s] % align : 0);
        put_refs(out, b, x.refs);
      }
    }
    put_u64(out, roots.size());
    for (uint32_t r : roots) put_u64(out, r);
    return out;
  }
  // A leaf's coordinates: each its binding's ordinal and position relative
  // to the binding (a zero coordinate: ordinal ~0), written as maximal runs
  // (ordinal, first position, length) of one ordinal and consecutive
  // positions, after the number of runs.
  static void put_refs(std::vector<uint8_t> &out, const Binding &b,
                       const std::vector<SourceRef> &refs) {
    size_t runs = 0;
    std::vector<uint8_t> body;
    uint64_t ord = 0, first = 0, len = 0;
    auto flush = [&]() {
      if (len == 0) return;
      put_u64(body, ord);
      put_u64(body, first);
      put_u64(body, len);
      ++runs;
    };
    for (const auto &r : refs) {
      uint64_t o = ~uint64_t(0), pos = 0;
      if (r.space != SourceRef::kZero) {
        const size_t s = ordinal(b, r.space);
        o = s;
        pos = uint64_t(r.pos - b.off[s]);
      }
      if (len > 0 && o == ord && pos == first + len) {
        ++len;
        continue;
      }
      flush();
      ord = o;
      first = pos;
      len = 1;
    }
    flush();
    put_u64(out, runs);
    out.insert(out.end(), body.begin(), body.end());
  }
  static size_t ordinal(const Binding &b, uint32_t space) {
    for (size_t s = 0; s < b.space.size(); ++s)
      if (b.space[s] == space) return s;
    check(false, "a leaf's binding");
    return 0;
  }
  static void put_elt(const F &f, std::vector<uint8_t> &out, const Elt &x) {
    uint8_t b[F::kBytes];
    f.to_bytes_field(b, x);
    out.insert(out.end(), b, b + F::kBytes);
  }
};

// The ViewDag of ATOMS (affine expressions of N coordinates), its leaves
// resolved by RESOLVE; BITS asks for GF(2) steps only (a scaling by 0 or 1,
// constants and factors that are bits). None, and WHY, when an atom is not
// an affine view the batch reads.
template <class F>
std::optional<ViewDag<F>> view_dag(const F &f,
                                   const std::vector<ExprPtr<F>> &atoms,
                                   const LeafResolver &resolve, bool bits,
                                   std::string &why) {
  using Elt = typename F::Elt;
  using D = ViewDag<F>;
  D g;
  std::unordered_map<const ExprNode<F> *, uint32_t> memo;
  bool ok = true;
  auto refuse = [&](std::string w) {
    if (ok) why = std::move(w);
    ok = false;
    return uint32_t(0);
  };
  auto is_bit = [&](const Elt &x) { return x == f.zero() || x == f.one(); };
  auto add = [&](typename D::Node nd) {
    g.nodes.push_back(std::move(nd));
    g.bind.emplace_back();
    return uint32_t(g.nodes.size() - 1);
  };
  // One evaluator for the constants of all atoms, so a subexpression they
  // share is computed once.
  const batch_form_internal::NoValues none;
  DirectEval<F> direct(f, none);
  // The values of a node that reads no leaf, shared with it when it is a
  // constant.
  auto konst = [&](const ExprPtr<F> &x) {
    if (x->op == ExprOp::kConst)
      return std::shared_ptr<const std::vector<Elt>>(x, &x->c);
    return std::shared_ptr<const std::vector<Elt>>(
        std::make_shared<const std::vector<Elt>>(
            batch_form_internal::constant_values<F>(x, direct)));
  };
  batch_form_internal::Affinity<F> aff;
  // A leaf node of REFS, with its binding.
  auto add_leaf = [&](std::vector<SourceRef> refs) {
    typename D::Node leaf;
    leaf.op = D::kLeaf;
    leaf.n = refs.size();
    typename D::Binding b;
    for (const auto &r : refs) {
      if (r.space == SourceRef::kZero) continue;
      if (std::find(b.space.begin(), b.space.end(), r.space) == b.space.end()) {
        b.space.push_back(r.space);
        b.off.push_back(r.pos);
      }
    }
    leaf.refs = std::move(refs);
    const uint32_t v = add(std::move(leaf));
    g.bind[v] = std::move(b);
    return v;
  };
  // A leaf read whole by one unscaled term without an operator.
  auto plain = [&](const ExprNode<F> &x) {
    return x.op == ExprOp::kLin && x.lin.terms.size() == 1 &&
           x.lin.terms[0].chain.empty() &&
           x.lin.terms[0].scale == f.one() && x.lin.terms[0].in_n == x.n;
  };
  // A view whose every path ends at a plain leaf or at a constant.
  std::unordered_map<const ExprNode<F> *, bool> lv_memo;
  std::function<bool(const ExprNode<F> &)> leaf_view =
      [&](const ExprNode<F> &x) -> bool {
    if (plain(x)) return true;
    if (!aff.of(x).second) return true;
    if (x.op != ExprOp::kGather) return false;
    auto it = lv_memo.find(&x);
    if (it != lv_memo.end()) return it->second;
    bool r = true;
    for (const auto &k : x.kids) r = r && leaf_view(*k);
    lv_memo[&x] = r;
    return r;
  };
  std::function<uint32_t(const ExprPtr<F> &)> go =
      [&](const ExprPtr<F> &xp) -> uint32_t {
    if (!ok) return 0;
    const ExprNode<F> &x = *xp;
    auto it = memo.find(&x);
    if (it != memo.end()) return it->second;
    typename D::Node nd;
    nd.n = x.n;
    const auto [is_aff, reads] = aff.of(x);
    if (!is_aff) return refuse("an operand is not affine");
    uint32_t out = 0;
    if (!reads) {
      // A constant: its values (a lifted constant shares its node's).
      nd.op = D::kConst;
      if (x.op == ExprOp::kConst)
        nd.values = std::shared_ptr<const std::vector<Elt>>(xp, &x.c);
      else
        nd.values = konst(xp);
      if (bits)
        for (const auto &c : *nd.values)
          if (!is_bit(c)) return refuse("a constant of an operand is not a bit");
      out = add(std::move(nd));
      memo[&x] = out;
      return out;
    }
    switch (x.op) {
      case ExprOp::kLin: {
        std::optional<uint32_t> sum;
        for (const auto &t : x.lin.terms) {
          if (!t.chain.empty())
            return refuse("an operand applies the operator '" +
                          t.chain[0]->name + "'");
          std::vector<SourceRef> refs;
          if (!resolve(t.node, nullptr, refs, why)) {
            ok = false;
            return 0;
          }
          if (refs.size() != x.n)
            return refuse("an operand's leaf has another size");
          uint32_t v = add_leaf(std::move(refs));
          if (t.scale != f.one()) {
            if (bits && t.scale != f.zero())
              return refuse("an operand scales a Bit by a field element");
            typename D::Node s;
            s.op = D::kScale;
            s.n = x.n;
            s.kids = {v};
            s.k = t.scale;
            v = add(std::move(s));
          }
          if (sum) {
            typename D::Node a;
            a.op = D::kAdd;
            a.n = x.n;
            a.kids = {*sum, v};
            v = add(std::move(a));
          }
          sum = v;
        }
        if (!sum) return refuse("an empty leaf");
        out = *sum;
        break;
      }
      case ExprOp::kAdd:
        nd.op = D::kAdd;
        nd.kids = {go(x.kids[0]), go(x.kids[1])};
        out = add(std::move(nd));
        break;
      case ExprOp::kScale:
        if (bits && !is_bit(x.c.at(0)))
          return refuse("an operand scales a Bit by a field element");
        nd.op = D::kScale;
        nd.k = x.c.at(0);
        nd.kids = {go(x.kids[0])};
        out = add(std::move(nd));
        break;
      case ExprOp::kGather: {
        // A view of leaves and constants (through views) is a leaf of the
        // coordinates it reads, resolved alone, plus a constant of the
        // coordinates it takes from constants: a round reads one state of a
        // call's many, a sponge block a slice of the message and the
        // padding, and their index maps compose into the leaf's.
        if (leaf_view(x)) {
          // Each coordinate's leaf and its coordinate there; a constant's
          // coordinates read a zero and enter the constant part.
          std::map<const ExprNode<F> *, size_t> leaf_of;
          std::vector<const ExprNode<F> *> leaves;
          std::vector<std::vector<size_t>> coords;
          std::vector<std::pair<size_t, size_t>> at(x.n);
          std::map<const ExprNode<F> *,
                   std::shared_ptr<const std::vector<Elt>>>
              const_of;
          std::shared_ptr<std::vector<Elt>> cpart;
          // The last coordinate's node and its leaf's index (consecutive
          // coordinates mostly read one node).
          const ExprNode<F> *last = nullptr;
          size_t last_leaf = 0;
          const std::vector<Elt> *last_const = nullptr;
          // Per depth of the walk: the view last met there, the operand
          // last taken, that operand's first coordinate, and whether that
          // operand is a view the walk continues into (consecutive
          // coordinates mostly take one path).
          struct Step {
            const ExprNode<F> *y = nullptr;
            size_t k = 0, start = 0;
            bool down = false;
          };
          std::vector<Step> path;
          for (size_t i = 0; i < x.n; ++i) {
            const ExprNode<F> *y = &x;
            const ExprPtr<F> *yp = nullptr;
            size_t j = i;
            for (size_t d = 0;; ++d) {
              if (path.size() <= d) path.emplace_back();
              Step &st = path[d];
              const size_t q = y->idx[j];
              if (st.y != y || q < st.start ||
                  q >= st.start + y->kids[st.k]->n) {
                size_t k = 0, start = 0;
                while (q >= start + y->kids[k]->n) start += y->kids[k++]->n;
                const ExprNode<F> &kid = *y->kids[k];
                st = Step{y, k, start,
                          kid.op == ExprOp::kGather && aff.of(kid).second};
              }
              yp = &y->kids[st.k];
              j = q - st.start;
              const bool down = st.down;
              y = yp->get();
              if (!down) break;
            }
            if (!plain(*y)) {
              if (y != last) {
                auto [ct, cfresh] = const_of.emplace(y, nullptr);
                if (cfresh) ct->second = konst(*yp);
                last = y;
                last_const = ct->second.get();
              }
              const Elt &c = last_const->at(j);
              if (bits && !is_bit(c))
                return refuse("a constant of an operand is not a bit");
              if (!cpart)
                cpart = std::make_shared<std::vector<Elt>>(x.n, f.zero());
              (*cpart)[i] = c;
              at[i] = {SIZE_MAX, 0};
              continue;
            }
            if (y != last) {
              auto [it, fresh] = leaf_of.emplace(y, leaves.size());
              if (fresh) {
                leaves.push_back(y);
                coords.emplace_back();
              }
              last = y;
              last_leaf = it->second;
            }
            at[i] = {last_leaf, coords[last_leaf].size()};
            coords[last_leaf].push_back(j);
          }
          std::vector<std::vector<SourceRef>> part(leaves.size());
          for (size_t k = 0; k < leaves.size(); ++k)
            if (!resolve(leaves[k]->lin.terms[0].node, &coords[k], part[k],
                         why)) {
              ok = false;
              return 0;
            }
          std::vector<SourceRef> refs(x.n);
          for (size_t i = 0; i < x.n; ++i)
            if (at[i].first != SIZE_MAX)
              refs[i] = part[at[i].first][at[i].second];
          out = add_leaf(std::move(refs));
          if (cpart) {
            typename D::Node k;
            k.op = D::kConst;
            k.n = x.n;
            k.values = std::move(cpart);
            const uint32_t kv = add(std::move(k));
            typename D::Node a;
            a.op = D::kAdd;
            a.n = x.n;
            a.kids = {out, kv};
            out = add(std::move(a));
          }
          break;
        }
        nd.op = D::kGather;
        nd.idx = x.idx;
        for (const auto &k : x.kids) nd.kids.push_back(go(k));
        out = add(std::move(nd));
        break;
      }
      case ExprOp::kBroadcast:
        nd.op = D::kBroadcast;
        nd.kids = {go(x.kids[0])};
        out = add(std::move(nd));
        break;
      case ExprOp::kSum:
        nd.op = D::kSum;
        nd.w = x.w;
        nd.kids = {go(x.kids[0])};
        out = add(std::move(nd));
        break;
      case ExprOp::kNot:
        nd.op = D::kNot;
        nd.kids = {go(x.kids[0])};
        out = add(std::move(nd));
        break;
      case ExprOp::kXor:
      case ExprOp::kMul:
      case ExprOp::kAnd:
      case ExprOp::kOr: {
        if constexpr (F::kCharacteristicTwo) {
          if (x.op == ExprOp::kXor) {
            nd.op = D::kAdd;
            nd.kids = {go(x.kids[0]), go(x.kids[1])};
            out = add(std::move(nd));
            break;
          }
        }
        // One side reads no leaf: a constant factor C. a b = C a,
        // a | b = (1 - C) a + C, a ^ b = (1 - 2 C) a + C.
        const int ks = aff.of(*x.kids[0]).second ? 1 : 0;
        const ExprPtr<F> &kx = x.kids[size_t(ks)];
        const ExprPtr<F> &ax = x.kids[size_t(1 - ks)];
        const auto c = konst(kx);
        if (c->size() != x.n) return refuse("a broadcast constant factor");
        auto factor = std::make_shared<std::vector<Elt>>(*c);
        if (x.op == ExprOp::kOr || x.op == ExprOp::kXor) {
          const Elt two = f.addf(f.one(), f.one());
          for (auto &y : *factor)
            y = f.subf(f.one(), x.op == ExprOp::kOr ? y : f.mulf(two, y));
        }
        if (bits)
          for (const auto &y : *factor)
            if (!is_bit(y))
              return refuse("an operand's constant factor is not a bit");
        nd.op = D::kMask;
        nd.values = std::move(factor);
        nd.kids = {go(ax)};
        out = add(std::move(nd));
        if (x.op != ExprOp::kMul && x.op != ExprOp::kAnd) {
          typename D::Node k;
          k.op = D::kConst;
          k.n = x.n;
          k.values = c;
          const uint32_t kv = add(std::move(k));
          typename D::Node a;
          a.op = D::kAdd;
          a.n = x.n;
          a.kids = {out, kv};
          out = add(std::move(a));
        }
        break;
      }
      case ExprOp::kApply:
        return refuse("an operand applies the operator '" + x.apply->name +
                      "'");
      default:
        return refuse("an operand is not an affine view");
    }
    memo[&x] = out;
    return out;
  };
  for (const auto &a : atoms) {
    const uint32_t r = go(a);
    if (!ok) return std::nullopt;
    g.roots.push_back(r);
  }
  return g;
}

// ----------------------------------------------------------- patterns --

// A weight pattern on a lane: bit b carries low[(b + s) mod 64] when MASK
// has bit b (low: the instance weights within an operand lane).
struct LanePattern {
  uint8_t s = 0;
  uint64_t mask = 0;
  bool operator<(const LanePattern &o) const {
    return s != o.s ? s < o.s : mask < o.mask;
  }
  bool operator==(const LanePattern &o) const {
    return s == o.s && mask == o.mask;
  }
};
inline uint64_t rotl64(uint64_t x, unsigned r) {
  r &= 63;
  return r == 0 ? x : (x << r) | (x >> (64 - r));
}
inline uint64_t rotr64(uint64_t x, unsigned r) { return rotl64(x, 64 - (r & 63)); }

// ------------------------------------------------------------- twists --

// Elementwise arithmetic on the W twists of a bit adjoint's weight, side by
// side: Y = A B and Y += X, k < W, and the transposed sum of four words
// into the forms. The products are the field's own, so each twist's value
// is the one an elementwise loop of F's mulf gives; only the instructions
// differ.
template <class F, size_t W>
struct Twists {
  using Elt = typename F::Elt;
  static void mul(const F &f, Elt *y, const Elt *a, const Elt *b) {
    for (size_t k = 0; k < W; ++k) y[k] = f.mulf(a[k], b[k]);
  }
  static void add(const F &f, Elt *y, const Elt *x) {
    for (size_t k = 0; k < W; ++k) f.add(y[k], x[k]);
  }
  // Four words of twists K0 .. K0 + 3, transposed: A[k STRIDE + c] +=
  // X[c W + k], c < 4.
  static void add_words4(const F &f, Elt *a, size_t stride, const Elt *x,
                         size_t k0) {
    for (size_t k = k0; k < k0 + 4; ++k)
      for (size_t c = 0; c < 4; ++c) f.add(a[k * stride + c], x[c * W + k]);
  }
};
// One weight per entry (the bit phase's word weights): F's own arithmetic.
template <class F>
struct OneTwist {
  using Elt = typename F::Elt;
  static void mul(const F &f, Elt *y, const Elt *a, const Elt *b) {
    y[0] = f.mulf(a[0], b[0]);
  }
  static void add(const F &f, Elt *y, const Elt *x) { f.add(y[0], x[0]); }
};
// The arithmetic of NT weights side by side.
template <class F, size_t NT>
using TwistOps = std::conditional_t<NT == 1, OneTwist<F>, Twists<F, NT>>;

#if defined(GF2_128_X4)
// GF(2^128): four twists per 512-bit register.
template <size_t kSub, size_t W>
struct Twists<GF2_128<kSub>, W> {
  static_assert(W % 4 == 0, "twists in groups of four");
  using F = GF2_128<kSub>;
  using Elt = typename F::Elt;
  static_assert(sizeof(Elt) == 16, "a GF(2^128) element is 128 bits");
  static __m512i load(const Elt *x) { return _mm512_loadu_si512(x); }
  static void store(Elt *y, __m512i v) { _mm512_storeu_si512(y, v); }
  static void mul(const F &, Elt *y, const Elt *a, const Elt *b) {
    for (size_t i = 0; i < W; i += 4)
      store(y + i, gf2_128_mul_x4(load(a + i), load(b + i)));
  }
  static void add(const F &, Elt *y, const Elt *x) {
    for (size_t i = 0; i < W; i += 4)
      store(y + i, _mm512_xor_si512(load(y + i), load(x + i)));
  }
  static void add_words4(const F &, Elt *a, size_t stride, const Elt *x,
                         size_t k0) {
    // Row c: twists K0 .. K0 + 3 of word c; a 4 x 4 transpose of 128-bit
    // lanes makes row k: words 0 .. 3 of twist K0 + k.
    const __m512i r0 = load(x + k0), r1 = load(x + W + k0);
    const __m512i r2 = load(x + 2 * W + k0), r3 = load(x + 3 * W + k0);
    const __m512i t0 = _mm512_shuffle_i64x2(r0, r1, 0x44);
    const __m512i t1 = _mm512_shuffle_i64x2(r0, r1, 0xEE);
    const __m512i t2 = _mm512_shuffle_i64x2(r2, r3, 0x44);
    const __m512i t3 = _mm512_shuffle_i64x2(r2, r3, 0xEE);
    const __m512i c[4] = {_mm512_shuffle_i64x2(t0, t2, 0x88),
                          _mm512_shuffle_i64x2(t0, t2, 0xDD),
                          _mm512_shuffle_i64x2(t1, t3, 0x88),
                          _mm512_shuffle_i64x2(t1, t3, 0xDD)};
    for (size_t k = 0; k < 4; ++k) {
      Elt *y = a + (k0 + k) * stride;
      store(y, _mm512_xor_si512(load(y), c[k]));
    }
  }
};
#endif

// The maps' field elements in a runtime file: an element as its bytes,
// and a constant (most of them 0 or 1) as 0, 1, or 2 then its bytes.
namespace view_map_internal {
// An array's element count, then its bytes as they are in memory
// (raw_bytes.h); and back, false when the input is short.
template <class T>
void put_array(std::vector<uint8_t> &out, const std::vector<T> &a) {
  compiler::put_var(out, a.size());
  compiler::put_raw(out, a.data(), a.size());
}
template <class T>
bool get_array(compiler::ByteReader &r, std::vector<T> &a) {
  const size_t n = r.var_count(sizeof(T));
  const uint8_t *p = r.bytes(n * sizeof(T));
  if (p == nullptr) return false;
  a.resize(n);
  compiler::get_raw(p, a.data(), n);
  return true;
}
template <class F>
void put_elt(const F &f, std::vector<uint8_t> &out, const typename F::Elt &x) {
  uint8_t b[F::kBytes];
  f.to_bytes_field(b, x);
  out.insert(out.end(), b, b + F::kBytes);
}
template <class F>
bool get_elt(const F &f, compiler::ByteReader &r, typename F::Elt &x) {
  const uint8_t *b = r.bytes(F::kBytes);
  if (b == nullptr) return false;
  const auto e = f.of_bytes_field(b);
  if (!e) {
    r.fail();
    return false;
  }
  x = *e;
  return true;
}
template <class F>
void put_small_elt(const F &f, std::vector<uint8_t> &out,
                   const typename F::Elt &x) {
  if (x == f.zero()) {
    out.push_back(0);
  } else if (x == f.one()) {
    out.push_back(1);
  } else {
    out.push_back(2);
    put_elt(f, out, x);
  }
}
template <class F>
bool get_small_elt(const F &f, compiler::ByteReader &r, typename F::Elt &x) {
  const uint8_t *k = r.bytes(1);
  if (k == nullptr || *k > 2) {
    r.fail();
    return false;
  }
  if (*k == 0) {
    x = f.zero();
    return true;
  }
  if (*k == 1) {
    x = f.one();
    return true;
  }
  return get_elt(f, r, x);
}
}  // namespace view_map_internal

// --------------------------------------------------------- BitViewMap --

// The bit-sliced operand map of a batch: Bit operands in characteristic 2,
// over tables of W-bit words (the bit node's parent). Instance 64 l + z of
// the batch is bit z of operand lane l.
// BitViewMap's program types, which do not depend on its field: a map over
// CountingField<F> (op_counts.h) copies a map over F.
namespace bit_view_internal {

// A source of a lane term.
enum SrcKind : uint8_t { kNode = 0, kLeaf = 1, kConst = 2, kOne = 3 };
// rotl(src lane, rot) & mask, the source a lane of an IR node (kNode),
// leaf source LEAF of the template (kLeaf, lane relative to its
// binding's base lane), constant CONST (kConst) or all ones (kOne).
// 16 bytes: the mask, the lane, and one word holding the source (its low
// 24 bits), the rotation (6 bits) and the kind (2 bits). A template's
// terms are its largest array; fits() is the range every builder and
// loader checks.
struct LaneTerm {
  uint64_t mask = 0;
  int32_t lane = 0;
  uint32_t code = 0;
  static constexpr uint32_t kSrcBits = 24;
  static constexpr uint32_t kMaxSrc = (uint32_t(1) << kSrcBits) - 1;
  static bool fits(uint64_t src, int64_t lane, uint64_t rot) {
    return src <= kMaxSrc && rot < 64 && lane >= INT32_MIN &&
           lane <= INT32_MAX;
  }
  static LaneTerm make(SrcKind kind, uint32_t src, int64_t lane, uint8_t rot,
                       uint64_t mask) {
    check(fits(src, lane, rot), "bit view map: a lane term out of range");
    LaneTerm x;
    x.mask = mask;
    x.lane = int32_t(lane);
    x.code = src | (uint32_t(rot) << kSrcBits) | (uint32_t(kind) << 30);
    return x;
  }
  SrcKind kind() const { return SrcKind(code >> 30); }
  uint32_t src() const { return code & kMaxSrc; }
  uint8_t rot() const { return uint8_t((code >> kSrcBits) & 63); }
};
static_assert(sizeof(LaneTerm) == 16, "a lane term in 16 bytes");
// An IR node: its lanes, its first lane in the forward pass's lane buffer
// (OFF; the lanes of the nodes before it), and whether it reads a public
// value or a constant (else it is zero when the tables read as zero). Its
// lanes' term ranges are the template's LANE_START (Template::start).
struct IrNode {
  uint32_t lanes = 0;
  uint32_t off = 0;
  uint32_t slot = 0;  // contractible: its first chunk slot
  bool contractible = false;
  bool konst_dep = false;
};
static_assert(sizeof(IrNode) == 16, "an IR node in 16 bytes");
// The adjoint program's steps, in order:
//   kSum       var[a] = sum of var[list]
//   kContract  target += var[a] * d[pattern] per chunk (one product for
//              every target of the same var and pattern)
//   kChunks    slot chunks of B += slot chunks of A, through the shift
//   kOut       output words of leaf LEAF, lane L += slot chunks of A
//
// A step is 24 bytes; its lists are in the template's STEP_POOL (u32s):
//   kSum       B is the list's length, AUX its first entry
//   kContract  into slot B (to_leaf false) or leaf B's lane LANE, and into
//              each of its leaves (leaf, lane: two entries each, from AUX),
//              then its blocks (one entry each, after the leaves)
//   kChunk     chunk c of A goes to chunk (c - shift) of B when bit c of
//              CHUNK_MASK
//   kOut       the same into the leaf's block, whose index is PATTERN's
//              field (a kOut reads no pattern)
// Template::list, leaf and blocks read them.
struct Step {
  enum Kind : uint8_t { kSum, kContract, kChunk, kOut };
  static constexpr size_t kMaxLeaves = 8;
  struct Leaf {
    uint32_t b;
    int32_t lane;
  };
  Kind kind = kSum;
  // Bit 0: to_leaf; bits 1-3: the leaves' count (kContract).
  uint8_t flags = 0;
  uint8_t shift = 0, chunk_mask = 0;
  uint32_t a = 0, b = 0;
  uint32_t pattern = 0;
  int32_t lane = 0;
  uint32_t aux = 0;
  bool to_leaf() const { return (flags & 1) != 0; }
  size_t nleaves() const { return size_t(flags >> 1) & 7; }
  size_t nblocks() const {
    return kind == kContract ? size_t(to_leaf()) + nleaves()
                             : kind == kOut ? 1 : 0;
  }
};
static_assert(sizeof(Step) == 24, "a step in 24 bytes");
static_assert(Step::kMaxLeaves - 1 <= 7, "a step's leaf count in 3 bits");
// A view of COUNT consecutive u32s.
struct U32Span {
  const uint32_t *p = nullptr;
  size_t n = 0;
  const uint32_t *begin() const { return p; }
  const uint32_t *end() const { return p + n; }
  size_t size() const { return n; }
  uint32_t operator[](size_t i) const { return p[i]; }
};
// A leaf lane the steps write: lane LANE of leaf source LEAF, its chunks
// CHUNK_MASK. An instance's steps add into its blocks, [block][chunk][W],
// and the blocks then into the forms' words.
struct Block {
  uint32_t leaf;
  int32_t lane;
  uint8_t chunk_mask;
  // Zero: a runtime file stores a block's bytes (raw_bytes.h).
  uint8_t pad[3] = {0, 0, 0};
};
static_assert(sizeof(Block) == 12 && std::has_unique_object_representations_v<Block>,
              "a block's bytes are its record in a runtime file");
// Leaf source: template leaf node LEAF_NODE's binding ordinal ORD.
struct LeafSource {
  uint32_t leaf_node;
  uint32_t ord;
};
struct Template {
  size_t n = 0, lanes = 0;  // instance coordinates and lanes
  std::vector<IrNode> ir;
  // Node v's lanes' term ranges: its lanes + 1 entries from OFF + v.
  std::vector<uint32_t> lane_start;
  std::vector<LaneTerm> terms;
  std::vector<uint32_t> roots;  // IR node per operand
  std::vector<LeafSource> leaves;
  std::vector<uint32_t> konst;  // DAG node of each constant source
  std::vector<Step> steps;
  std::vector<uint32_t> step_pool;
  std::vector<Block> blocks;
  // The patterns its contractions read, each once.
  std::vector<uint32_t> patterns;
  size_t vars = 0, slots = 0;
  size_t ir_lanes = 0;  // the forward pass's lanes
  bool reads_public = false;
  // Node V's lane term ranges: lane l's terms are [start(v)[l],
  // start(v)[l + 1]).
  const uint32_t *start(size_t v) const {
    return lane_start.data() + ir[v].off + v;
  }
  // A kSum's list, a kContract's i-th leaf, and the blocks of a kContract
  // or a kOut (Step).
  U32Span list(const Step &s) const {
    return {step_pool.data() + s.aux, s.b};
  }
  Step::Leaf leaf(const Step &s, size_t i) const {
    const uint32_t *x = step_pool.data() + s.aux + 2 * i;
    return {x[0], int32_t(x[1])};
  }
  U32Span blocks_of(const Step &s) const {
    if (s.kind == Step::kOut) return {&s.pattern, 1};
    return {step_pool.data() + s.aux + 2 * s.nleaves(), s.nblocks()};
  }
  // The steps folded (BitViewMap::fold_steps): block BLOCK's chunk c gains
  // eq(lane0 + SRC) times chunk c of table TABLE, for each chunk c in
  // CHUNKS. A block's entries are consecutive, in the order of SRC.
  struct FoldEntry {
    uint32_t block;
    uint32_t table;
    int32_t src;
    uint8_t chunks;
    uint8_t pad[3] = {0, 0, 0};
  };
  // A term of a folded table: its chunk C_OUT gains Frob^-k(u_J) times
  // chunk C_SRC of pattern PATTERN, per twist k.
  struct FoldTerm {
    uint32_t j;
    uint32_t pattern;
    uint8_t c_src;
    uint8_t c_out;
    uint8_t pad[2] = {0, 0};
    bool operator<(const FoldTerm &o) const {
      if (c_out != o.c_out) return c_out < o.c_out;
      if (j != o.j) return j < o.j;
      if (pattern != o.pattern) return pattern < o.pattern;
      return c_src < o.c_src;
    }
    bool operator==(const FoldTerm &o) const {
      return c_out == o.c_out && j == o.j && pattern == o.pattern &&
             c_src == o.c_src;
    }
  };
  std::vector<FoldEntry> fold;
  std::vector<std::vector<FoldTerm>> fold_tables;
  // Products of W twists: per instance by the steps (the operand lanes'
  // weights and the contractions) and by the folded entries (the eq
  // weights and the tables' chunks), and per proof and shift the folded
  // tables'.
  size_t step_products = 0, fold_products = 0, table_products = 0;
  // Its instances at shift 0 and at shift 32.
  size_t uses[2] = {0, 0};
  // The forms it holds: both where the map is built (kBoth), the steps or
  // the folded entries alone where it is loaded, the one its instances
  // take (BitViewMap::folded).
  enum Form : uint8_t { kSteps = 0, kFolded = 1, kBoth = 2 };
  Form form = kBoth;
};
static_assert(sizeof(Step) == 24 && std::has_unique_object_representations_v<Step>,
              "a step's bytes are its record in a runtime file");
static_assert(sizeof(Template::FoldEntry) == 16 &&
                  std::has_unique_object_representations_v<Template::FoldEntry>,
              "a folded entry's bytes are its record in a runtime file");
static_assert(sizeof(Template::FoldTerm) == 12 &&
                  std::has_unique_object_representations_v<Template::FoldTerm>,
              "a folded term's bytes are its record in a runtime file");
// A run: COUNT[0] x COUNT[1] x COUNT[2] instances of one template (its
// members) with the same constants, as the map holds it and a runtime file
// stores it. Member (i0, i1, i2), i_d < COUNT[d], is
//   on the lanes from lane0 + sum_d i_d lane_step[d] (its template's count);
//   with leaf source q (the map's leaf entry LEAF + q) at base lane
//     base + sum_d i_d base_step[d] of table space + i1 space_step[0] +
//     i2 space_step[1]: the members along i0 share their tables;
//   with the constants of constant set KONST;
//   at bit SHIFT of its lane: 0, or 32 for an instance of at most 32
//     coordinates that shares its lane with one at shift 0.
// A single instance is the run of counts 1. A dimension of count 1 has
// steps 0.
struct Instance {
  static constexpr size_t kDims = 3;
  uint64_t lane0 = 0;
  uint32_t lane_step[kDims] = {0, 0, 0};
  uint32_t count[kDims] = {1, 1, 1};
  uint32_t tmpl = 0;
  uint32_t leaf = 0;
  uint32_t konst = 0;
  uint8_t shift = 0;
  uint8_t pad[3] = {0, 0, 0};
  uint64_t members() const {
    return uint64_t(count[0]) * count[1] * count[2];
  }
};
static_assert(sizeof(Instance) == 48 && std::is_trivially_copyable_v<Instance>,
              "a run's bytes are its record in a runtime file");
struct InstanceLeaf {
  uint32_t space = 0;
  int32_t base = 0;
  int32_t base_step[Instance::kDims] = {0, 0, 0};
  int32_t space_step[Instance::kDims - 1] = {0, 0};
};
static_assert(sizeof(InstanceLeaf) == 28 &&
                  std::is_trivially_copyable_v<InstanceLeaf>,
              "a leaf entry's bytes are its record in a runtime file");
// The constants of instances of template TMPL: its constant source c's
// lanes are konst[konst_at[KONST + c] .. konst_at[KONST + c + 1]].
struct ConstantSet {
  uint32_t tmpl = 0;
  uint32_t konst = 0;
};
static_assert(sizeof(ConstantSet) == 8 &&
                  std::is_trivially_copyable_v<ConstantSet>,
              "a constant set's bytes are its record in a runtime file");
// The members (0 .. COUNT, i1, i2) of run RUN, member (0, i1, i2) being
// the run's member AT: they move along i0 only, so each leaf source q
// stays in table SPACE[q], member k at base lane BASE[q] + k STEP[q].
// WORD0[q] is the forms' word of member 0's base lane (kPublicWord for a
// public space) and WORD_END[q] its table's end.
struct Row {
  uint32_t tmpl = 0;
  uint32_t konst = 0;
  uint8_t shift = 0;
  size_t run = 0, at = 0, count = 0;
  size_t lane0 = 0, lane_step = 0;
  std::vector<uint32_t> space;
  std::vector<int64_t> base, step, word0;
  std::vector<size_t> word_end;
};
// A run while the map is built (BitViewMap::add, finish): its dimensions
// so far, none for one instance.
struct RunParts {
  struct Dim {
    uint32_t count = 0;
    uint32_t lane_step = 0;
    std::vector<int32_t> base_step, space_step;
    bool moves_space() const {
      return std::any_of(space_step.begin(), space_step.end(),
                         [](int32_t x) { return x != 0; });
    }
    bool operator==(const Dim &) const = default;
  };
  uint32_t tmpl = 0;
  uint32_t konst = 0;
  uint8_t shift = 0;
  uint64_t lane0 = 0;
  std::vector<uint32_t> space;
  std::vector<int32_t> base;
  std::vector<Dim> dims;
};
// A template's weight patterns while it expands (BitViewMap::expand_local):
// numbered in its order of first use, renumbered into the map's when the
// template is adopted.
struct LocalPatterns {
  struct Hash {
    size_t operator()(const LanePattern &p) const {
      uint64_t h = (p.mask ^ (uint64_t(p.s) << 58)) * 0x9E3779B97F4A7C15ULL;
      return size_t(h ^ (h >> 29));
    }
  };
  std::vector<LanePattern> list;
  std::unordered_map<LanePattern, uint32_t, Hash> of;
  uint32_t id(const LanePattern &p) {
    auto [it, fresh] = of.emplace(p, uint32_t(list.size()));
    if (fresh) list.push_back(p);
    return it->second;
  }
};
// The leaf lanes a template's IR reads: each (leaf source, lane) its terms
// read, once, in increasing order (KEYS), and per term its key's index
// (RANK; kNoKey for a term that reads no leaf). The adjoint's leaf targets
// and blocks are among them.
struct LeafKeys {
  static constexpr uint32_t kNoKey = UINT32_MAX;
  std::vector<std::pair<uint32_t, int64_t>> keys;
  std::vector<uint32_t> rank;
  // Leaf source q's keys: KEYS[FIRST[q] .. FIRST[q + 1]).
  std::vector<uint32_t> first;
  // The index of (LEAF, LANE) in KEYS, which holds it: by its offset when
  // the leaf's keys are consecutive lanes, else by search.
  uint32_t at(uint32_t leaf, int64_t lane) const {
    const uint32_t b = first.at(leaf), e = first.at(leaf + 1);
    check(b < e, "bit view map: a leaf target");
    const int64_t lo = keys[b].second;
    if (keys[e - 1].second - lo == int64_t(e - b) - 1) {
      check(lane >= lo && lane - lo < int64_t(e - b),
            "bit view map: a leaf target");
      return b + uint32_t(lane - lo);
    }
    const auto k = std::make_pair(leaf, lane);
    const auto it = std::lower_bound(keys.begin() + b, keys.begin() + e, k);
    check(it != keys.begin() + e && *it == k, "bit view map: a leaf target");
    return uint32_t(it - keys.begin());
  }
};
// Per leaf source of a template: the first and last lane (relative to
// its base) its adjoint steps write; first > last when they write none.
struct LeafLanes {
  std::vector<int64_t> first, last;
  // The end of the words they write, relative to its base's first word.
  std::vector<int64_t> word_end;
};
// A weight class of the bit phase (BitViewMap::bit_phase_tables), a lane
// wide: a folded template's (TMPL, SHIFT, table ID), or a pattern's (pattern
// ID, SHIFT) for the templates on their steps. CHUNKS: the chunks where its
// pattern is not zero.
struct PhaseClass {
  bool folded;
  uint32_t tmpl;
  uint8_t shift;
  uint32_t id;
  uint8_t chunks;
};
// A predicate as the map's digest reads it (BitViewMap::params): its
// template, shift, leaf spaces and base lanes, and constants.
struct DigestInstance {
  uint32_t tmpl = 0;
  uint8_t shift = 0;
  std::vector<uint32_t> space;
  std::vector<int64_t> base;
  std::vector<std::vector<uint64_t>> konst;
};
// A template split into lanes (BitViewMap::plan_template): lane l runs
// template TMPL[l], whose leaf source q is the split template's
// LEAF[LEAF_AT[l] + q], from OFF of it, and whose constant source c is the
// split template's KONST[KONST_AT[l] + c].
struct LaneSplit {
  std::vector<uint32_t> tmpl;
  std::vector<uint32_t> leaf_at{0}, leaf, konst_at{0}, konst;
  std::vector<int64_t> off;
};
// The bit phase's references of one template (BitViewMap::phase_refs):
// each member has one per folded entry or contraction, its weight the
// member's WEIGHT-th (a lane's, or a var's) and its word lane the member's
// LANE-th value (BitViewMap::phase_lanes: the blocks, then the slots, then
// SUMS contractions' sums). GROUPS cut REFS by class: group g ends at END
// and is of class CLS[0] in a member at shift 0, CLS[1] at shift 32.
struct PhaseRef {
  uint32_t weight = 0, lane = 0;
};
struct PhaseGroup {
  uint32_t end = 0;
  uint32_t cls[2] = {0, 0};
};
struct PhaseTemplate {
  bool folded = false;
  uint32_t sums = 0;
  std::vector<PhaseRef> refs;
  std::vector<PhaseGroup> groups;
};
// The bit phase's classes and its templates' references. VAR_OFF: per run
// on its steps, its first member's vars' offset (the members' vars follow
// one another). Part p of about equal work is the members PART[p] ..
// PART[p + 1].
struct PhaseRefs {
  static constexpr uint64_t kNoVars = ~uint64_t(0);
  std::vector<PhaseClass> classes;
  std::vector<PhaseTemplate> tmpls;
  std::vector<uint64_t> var_off;
  uint64_t nvars = 0;
  std::vector<size_t> part;
};

}  // namespace bit_view_internal

// Whether F counts its operations (CountingField, op_counts.h).
template <class F>
struct IsCountingField : std::false_type {};
template <class G>
struct IsCountingField<CountingField<G>> : std::true_type {};

template <class F, size_t W = 16>
class BitViewMap {
 public:
  using Elt = typename F::Elt;
  static constexpr size_t kChunks = 64 / W;
  static_assert(64 % W == 0, "words of a power-of-two width up to 64");
  static_assert(W % 4 == 0, "the adjoint's twists in groups of four");
  static_assert(kChunks <= 8, "a lane's chunks in a byte mask");
  // The op counts' map (op_counts.h) takes the chosen way always and runs
  // no self-check.
  static constexpr bool kCounting = IsCountingField<F>::value;

  using SrcKind = bit_view_internal::SrcKind;
  using LaneTerm = bit_view_internal::LaneTerm;
  using IrNode = bit_view_internal::IrNode;
  using Step = bit_view_internal::Step;
  using LeafSource = bit_view_internal::LeafSource;
  using Template = bit_view_internal::Template;
  using Instance = bit_view_internal::Instance;
  using InstanceLeaf = bit_view_internal::InstanceLeaf;
  using ConstantSet = bit_view_internal::ConstantSet;
  using Row = bit_view_internal::Row;
  using RunParts = bit_view_internal::RunParts;
  using Block = bit_view_internal::Block;
  using LeafLanes = bit_view_internal::LeafLanes;
  using LocalPatterns = bit_view_internal::LocalPatterns;
  using LeafKeys = bit_view_internal::LeafKeys;
  static constexpr SrcKind kNode = bit_view_internal::kNode;
  static constexpr SrcKind kLeaf = bit_view_internal::kLeaf;
  static constexpr SrcKind kConst = bit_view_internal::kConst;
  static constexpr SrcKind kOne = bit_view_internal::kOne;

  BitViewMap(const F &f, std::string name, unsigned k,
             std::vector<BatchSpace> spaces, std::vector<Elt> dual)
      : f_(f), name_(std::move(name)), K_(k), dual_(std::move(dual)) {
    check(dual_.size() == W, "bit view map: the dual basis");
    for (const auto &s : spaces) add_space(s);
  }
  // O over the field F of the same elements (CountingField<G> over G, for
  // op_counts.h): the same program, instances and dual basis.
  template <class G>
  BitViewMap(const F &f, const BitViewMap<G, W> &o)
      : f_(f), name_(o.name_), K_(o.K_), spaces_(o.spaces_),
        space_word0_(o.space_word0_), space_word_end_(o.space_word_end_),
        words_(o.words_), dual_(o.dual_), tmpls_(o.tmpls_),
        tmpl_lanes_(o.tmpl_lanes_),
        tmpl_of_(o.tmpl_of_), insts_(o.insts_), leaves_(o.leaves_),
        sets_(o.sets_), konst_at_(o.konst_at_), konst_(o.konst_),
        klanes_at_(o.klanes_at_), konst_lanes_(o.konst_lanes_),
        vfirst_(o.vfirst_), shifted_(o.shifted_), dtmpls_(o.dtmpls_),
        dinsts_(o.dinsts_), rt_of_(o.rt_of_), split_(o.split_),
        lane_tmpl_of_(o.lane_tmpl_of_), preds_(o.preds_), lanes_(o.lanes_),
        pattern_used_{o.pattern_used_[0], o.pattern_used_[1]},
        patterns_(o.patterns_), pattern_of_(o.pattern_of_) {}

  // Appends space S (a predicate added later may read it); the earlier
  // spaces' words keep their places.
  void add_space(const BatchSpace &s) {
    space_word0_.push_back(words_);
    if (s.kind == BatchSpace::kTable) words_ += (s.size + W - 1) / W;
    space_word_end_.push_back(words_);
    spaces_.push_back(s);
  }

  // Adds a predicate with operands DAG (its roots, K of them); finish()
  // ends the predicates.
  void add(const ViewDag<F> &dag, const std::string &) {
    check(insts_.empty(), "bit view map: a predicate after the last");
    check(dag.roots.size() == K_, "bit view map: operands");
    std::vector<uint8_t> key = dag.key(f_, 64);
    // Which bindings read a public space: a template's constant part and
    // its adjoint's leaf steps follow from it, so a predicate whose leaf
    // reads a public value never shares the template of one whose leaf at
    // the same place reads a table.
    for (const auto &b : dag.bind)
      for (uint32_t sp : b.space) put_u64(key, spaces_.at(sp).kind);
    auto it = tmpl_of_.find(key);
    uint32_t t;
    if (it == tmpl_of_.end()) {
      t = uint32_t(dtmpls_.size());
      std::vector<bool> public_leaf;
      Template full = compile(dag, public_leaf);
      plan_template(std::move(full), public_leaf);
      tmpl_of_[key] = t;
    } else {
      t = it->second;
    }
    ++preds_;
    const Template &dt = dtmpls_[t];
    // The predicate as the digest reads it: its template, shift, leaf
    // spaces and base lanes, and constants.
    DigestInstance di;
    di.tmpl = t;
    // Instances of at most 32 coordinates go two to a lane: the second
    // takes the upper half of the first's. A lane program's output bits
    // lie below its instance's size, so the halves do not overlap.
    const bool half = dt.lanes == 1 && dt.n <= 32;
    size_t lane0 = lanes_;
    if (half && half_open_) {
      lane0 = lanes_ - 1;
      di.shift = 32;
    }
    for (const auto &ls : dt.leaves) {
      const auto &b = dag.bind[ls.leaf_node];
      di.space.push_back(b.space[ls.ord]);
      di.base.push_back(int64_t(b.off[ls.ord] / 64));
    }
    for (uint32_t c : dt.konst) {
      const auto &x = *dag.nodes[c].values;
      std::vector<uint64_t> l((x.size() + 63) / 64, 0);
      for (size_t i = 0; i < x.size(); ++i)
        if (x[i] == f_.one()) l[i / 64] |= uint64_t(1) << (i % 64);
      di.konst.push_back(std::move(l));
    }
    // One instance: of the predicate's template, or, split, one per lane.
    std::vector<RunParts> parts;
    auto put = [&](uint32_t tmpl, size_t lane, auto &&leaf, size_t leaves,
                   std::vector<std::vector<uint64_t>> konst) {
      RunParts x;
      x.tmpl = tmpl;
      x.lane0 = lane;
      x.shift = di.shift;
      x.konst = constant_set(tmpl, std::move(konst));
      for (size_t q = 0; q < leaves; ++q) {
        const auto [sp, base] = leaf(q);
        check(base >= INT32_MIN && base <= INT32_MAX,
              "bit view map: a base lane in 32 bits");
        x.space.push_back(sp);
        x.base.push_back(int32_t(base));
      }
      parts.push_back(std::move(x));
    };
    if (rt_of_[t] >= 0) {
      put(uint32_t(rt_of_[t]), lane0,
          [&](size_t q) { return std::make_pair(di.space[q], di.base[q]); },
          di.space.size(), di.konst);
      if (di.shift == 0) lanes_ += dt.lanes;
      half_open_ = half && di.shift == 0;
    } else {
      const LaneSplit &sp = split_[t];
      for (size_t l = 0; l < dt.lanes; ++l) {
        const uint32_t *q0 = sp.leaf.data() + sp.leaf_at[l];
        const int64_t *off = sp.off.data() + sp.leaf_at[l];
        std::vector<std::vector<uint64_t>> konst;
        for (uint32_t c = sp.konst_at[l]; c < sp.konst_at[l + 1]; ++c) {
          const auto &x = di.konst[sp.konst[c]];
          konst.push_back({l < x.size() ? x[l] : uint64_t(0)});
        }
        put(sp.tmpl[l], lanes_ + l,
            [&](size_t q) {
              return std::make_pair(di.space[q0[q]], di.base[q0[q]] + off[q]);
            },
            sp.leaf_at[l + 1] - sp.leaf_at[l], std::move(konst));
      }
      lanes_ += dt.lanes;
      half_open_ = false;
    }
    join(parts);
    for (RunParts &x : parts) parts_.push_back(std::move(x));
    dinsts_.push_back(std::move(di));
  }
  // Ends the predicates: joins their instances into runs (join), until no
  // two join, and derives what the runs' readers use. A run's dimensions
  // are in the order of their lane steps, so that a slice of its members
  // is a slice of its lanes and, along a table, of its words; the first is
  // the first of them that keeps its tables. The runs are in the order of
  // their first lanes, those at shift 32 after the others.
  void finish() {
    size_t n;
    do {
      n = parts_.size();
      join(parts_);
    } while (parts_.size() < n);
    std::stable_sort(parts_.begin(), parts_.end(),
                     [](const RunParts &a, const RunParts &b) {
                       return a.shift != b.shift ? a.shift < b.shift
                                                 : a.lane0 < b.lane0;
                     });
    insts_.reserve(parts_.size());
    for (RunParts &x : parts_) {
      using Dim = RunParts::Dim;
      auto &dims = x.dims;
      std::stable_sort(dims.begin(), dims.end(),
                       [](const Dim &a, const Dim &b) {
                         return a.lane_step < b.lane_step;
                       });
      const auto first =
          std::find_if(dims.begin(), dims.end(),
                       [](const Dim &d) { return !d.moves_space(); });
      if (first == dims.end())
        dims.insert(dims.begin(), Dim{1, 0, {}, {}});
      else
        std::rotate(dims.begin(), first, first + 1);
      Instance in;
      in.lane0 = x.lane0;
      in.tmpl = x.tmpl;
      in.konst = x.konst;
      in.shift = x.shift;
      check(leaves_.size() + x.space.size() <= UINT32_MAX,
            "bit view map: 2^32 leaf entries or more");
      in.leaf = uint32_t(leaves_.size());
      for (size_t d = 0; d < dims.size(); ++d) {
        in.count[d] = dims[d].count;
        in.lane_step[d] = dims[d].lane_step;
      }
      for (size_t q = 0; q < x.space.size(); ++q) {
        InstanceLeaf l;
        l.space = x.space[q];
        l.base = x.base[q];
        for (size_t d = 0; d < dims.size(); ++d) {
          if (dims[d].count == 1) continue;
          l.base_step[d] = dims[d].base_step[q];
          if (d > 0) l.space_step[d - 1] = dims[d].space_step[q];
        }
        leaves_.push_back(l);
      }
      insts_.push_back(in);
      x = RunParts{};
    }
    std::vector<RunParts>().swap(parts_);
    std::map<std::pair<uint32_t, std::vector<std::vector<uint64_t>>>,
             uint32_t>()
        .swap(set_of_);
    leaves_.shrink_to_fit();
    check(derive(), "bit view map: a run past its lanes or tables");
  }

  std::string name() const { return name_; }
  unsigned operands() const { return K_; }
  size_t lanes() const { return lanes_; }
  size_t words() const { return words_; }
  size_t templates() const { return tmpls_.size(); }
  size_t predicates() const { return preds_; }
  const std::vector<BatchSpace> &spaces() const { return spaces_; }
  // The trace-dual basis of the words' bits the forms contract with.
  const std::vector<Elt> &dual() const { return dual_; }
  // The map's parameters for the digest: each template's structure and
  // each predicate's binding.
  std::vector<uint8_t> params() const {
    check(insts_.empty() || !dinsts_.empty(),
          "bit view map: the digest form exists only where the map is built");
    std::vector<uint8_t> out;
    put_u64(out, K_);
    put_u64(out, W);
    put_u64(out, spaces_.size());
    for (const auto &s : spaces_) {
      put_u64(out, s.kind);
      put_u64(out, s.node);
      put_u64(out, s.size);
    }
    put_u64(out, dtmpls_.size());
    for (const auto &t : dtmpls_) {
      put_u64(out, t.n);
      put_u64(out, t.ir.size());
      put_u64(out, t.terms.size());
      for (const auto &x : t.terms) {
        put_u64(out, x.kind());
        put_u64(out, x.src());
        put_u64(out, uint64_t(int64_t(x.lane)));
        put_u64(out, x.rot());
        put_u64(out, x.mask);
      }
      for (size_t v = 0; v < t.ir.size(); ++v) {
        put_u64(out, t.ir[v].lanes);
        const uint32_t *st = t.start(v);
        for (size_t i = 0; i <= t.ir[v].lanes; ++i) put_u64(out, st[i]);
      }
      for (uint32_t r : t.roots) put_u64(out, r);
    }
    put_u64(out, dinsts_.size());
    for (const auto &in : dinsts_) {
      put_u64(out, in.tmpl);
      put_u64(out, in.shift);
      for (size_t s = 0; s < in.space.size(); ++s) {
        put_u64(out, in.space[s]);
        put_u64(out, uint64_t(in.base[s]));
      }
      for (const auto &c : in.konst) {
        put_u64(out, c.size());
        for (uint64_t x : c) put_u64(out, x);
      }
    }
    return out;
  }

  // The map in a runtime file (runtime_file.h): its spaces, dual basis and
  // weight patterns; its templates, each its IR (the forward pass) and the
  // one adjoint form its instances take (folded, put_form); its runs with
  // their leaf entries and constants; and the constant sets' operand lanes.
  // load(f, R) reads it back into the map that add() builds from the same
  // predicates, nothing expanded again; null when R is malformed.
  void save(std::vector<uint8_t> &out) const {
    using compiler::put_svar;
    using compiler::put_var;
    put_str(out, name_);
    put_var(out, K_);
    put_var(out, W);
    put_var(out, spaces_.size());
    for (const auto &sp : spaces_) {
      put_var(out, sp.kind);
      put_var(out, sp.node);
      put_var(out, sp.size);
    }
    for (const Elt &x : dual_) view_map_internal::put_elt(f_, out, x);
    put_var(out, patterns_.size());
    for (const LanePattern &p : patterns_) {
      out.push_back(p.s);
      put_var(out, ~p.mask);
    }
    put_var(out, tmpls_.size());
    for (const Template &t : tmpls_) {
      put_var(out, t.n);
      put_var(out, t.lanes);
      put_var(out, t.ir_lanes);
      put_var(out, t.reads_public ? 1 : 0);
      put_var(out, t.ir.size());
      for (size_t v = 0; v < t.ir.size(); ++v) {
        const IrNode &x = t.ir[v];
        put_var(out, x.lanes);
        put_var(out, x.off);
        put_var(out, x.konst_dep ? 1 : 0);
        put_var(out, size_t(x.lanes) + 1);
        const uint32_t *st = t.start(v);
        uint32_t prev = 0;
        for (size_t i = 0; i <= x.lanes; ++i) {
          put_var(out, st[i] - prev);
          prev = st[i];
        }
      }
      put_var(out, t.terms.size());
      for (const LaneTerm &x : t.terms) {
        out.push_back(uint8_t(x.kind()));
        put_var(out, x.src());
        put_svar(out, int64_t(x.lane));
        out.push_back(x.rot());
        put_var(out, ~x.mask);
      }
      put_var(out, t.roots.size());
      for (uint32_t r : t.roots) put_var(out, r);
      put_var(out, t.leaves.size());
      put_var(out, t.konst.size());
      put_form(out, t);
    }
    // The runs and their shared arrays, each array's bytes those it has in
    // memory (little-endian).
    using view_map_internal::put_array;
    put_array(out, insts_);
    put_array(out, leaves_);
    put_array(out, sets_);
    put_array(out, konst_at_);
    put_array(out, konst_);
    put_var(out, lanes_);
    put_var(out, preds_);
    put_array(out, klanes_at_);
    put_array(out, konst_lanes_);
  }
  // T's adjoint as its instances take it (fold_rule, the test switches
  // aside): its counts, blocks and patterns, then its steps or its folded
  // entries and tables.
  static void put_form(std::vector<uint8_t> &out, const Template &t) {
    using compiler::put_var;
    using view_map_internal::put_array;
    const bool fold = fold_rule(t);
    put_var(out, fold ? Template::kFolded : Template::kSteps);
    put_var(out, t.vars);
    put_var(out, t.slots);
    put_var(out, t.step_products);
    put_var(out, t.fold_products);
    put_var(out, t.table_products);
    put_array(out, t.blocks);
    put_array(out, t.patterns);
    if (!fold) {
      put_array(out, t.steps);
      put_array(out, t.step_pool);
      return;
    }
    put_array(out, t.fold);
    put_var(out, t.fold_tables.size());
    for (const auto &x : t.fold_tables) put_array(out, x);
  }
  // T's form as put_form wrote it, into T; false when R is short or the
  // form indexes past what the template and the map hold (form_well_formed).
  bool get_form(compiler::ByteReader &r, Template &t) const {
    using view_map_internal::get_array;
    const uint64_t form = r.var();
    if (form != Template::kSteps && form != Template::kFolded) return false;
    t.form = Template::Form(form);
    t.vars = size_t(r.var());
    t.slots = size_t(r.var());
    t.step_products = size_t(r.var());
    t.fold_products = size_t(r.var());
    t.table_products = size_t(r.var());
    if (!r.ok() || !get_array(r, t.blocks) || !get_array(r, t.patterns))
      return false;
    if (t.form == Template::kSteps) {
      if (!get_array(r, t.steps) || !get_array(r, t.step_pool)) return false;
    } else {
      if (!get_array(r, t.fold)) return false;
      t.fold_tables.resize(r.var_count(1));
      for (auto &x : t.fold_tables)
        if (!get_array(r, x)) return false;
    }
    return r.ok() && form_well_formed(t);
  }
  static std::shared_ptr<BitViewMap> load(const F &f,
                                          compiler::ByteReader &r) {
    const std::string name = r.str();
    const uint64_t K = r.var();
    // K is the batch's operand count (the caller checks it against the
    // group's); here only that it is an unsigned.
    if (!r.ok() || r.var() != W || K > UINT32_MAX) return nullptr;
    std::vector<BatchSpace> spaces(r.var_count());
    for (auto &sp : spaces) {
      sp.kind = BatchSpace::Kind(r.var());
      sp.node = size_t(r.var());
      sp.size = size_t(r.var());
    }
    std::vector<Elt> dual(W);
    for (Elt &x : dual)
      if (!view_map_internal::get_elt(f, r, x)) return nullptr;
    if (!r.ok()) return nullptr;
    auto m = std::make_shared<BitViewMap>(f, name, unsigned(K),
                                          std::move(spaces), std::move(dual));
    return m->load_body(r) ? m : nullptr;
  }

  // The runs' records and leaf entries, as a runtime file stores them (tests).
  const std::vector<Instance> &instance_records() const { return insts_; }
  // Template I as the map holds it: both forms where the map is built, the
  // stored one where it is loaded (tests).
  const Template &template_record(size_t i) const { return tmpls_[i]; }
  const std::vector<InstanceLeaf> &leaf_records() const { return leaves_; }

  // The lane terms the forward pass reads over every instance (apply's
  // work; op_counts.h).
  uint64_t lane_terms() const {
    uint64_t n = 0;
    for (const auto &in : insts_)
      n += tmpls_[in.tmpl].terms.size() * in.members();
    return n;
  }

  // The operand lanes of every instance, [lane][K], from the tables'
  // host words (W bits each, per table space) and the public values. Under
  // a runner (util/parallel.h) the members run in chunks.
  std::vector<uint64_t> apply(
      const std::vector<std::vector<uint64_t>> &table_lanes,
      const std::vector<std::vector<uint64_t>> &public_lanes) const {
    std::vector<uint64_t> out;
    apply_into(table_lanes, public_lanes, out);
    return out;
  }
  // apply into OUT, which keeps its capacity.
  void apply_into(const std::vector<std::vector<uint64_t>> &table_lanes,
                  const std::vector<std::vector<uint64_t>> &public_lanes,
                  std::vector<uint64_t> &out) const {
    parallel::reserve_large(out, lanes_ * K_);
    out.assign(lanes_ * K_, 0);
    // The members at shift 32 after the others, whose lanes they share:
    // within either part every member writes lanes of its own.
    for (const auto &[b0, e0] :
         {std::pair<size_t, size_t>{0, shifted_}, {shifted_, members()}}) {
      const size_t base = b0, n = e0 - b0;
      if (n == 0) continue;
      parallel::for_chunks(
          n, parallel::grain_for(n, parallel::kChunks),
          [&](size_t b, size_t e) {
            std::vector<uint64_t> buf, v;
            for_rows(base + b, base + e, [&](const Row &in, size_t k0,
                                             size_t k1) {
              const Template &t = tmpls_[in.tmpl];
              for (size_t ka = k0; ka < k1; ka += kTile) {
                const size_t kn = std::min(kTile, k1 - ka);
                forward_tile(in, ka, kn, &table_lanes, &public_lanes, true, buf,
                             v);
                for (size_t m = 0; m < kn; ++m) {
                  const size_t lane0 = in.lane0 + (ka + m) * in.lane_step;
                  for (unsigned j = 0; j < K_; ++j)
                    for (size_t l = 0; l < t.lanes; ++l)
                      out[(lane0 + l) * K_ + j] |=
                          v[(j * t.lanes + l) * kn + m] << in.shift;
                }
              }
            });
          });
    }
  }

  // sum_j u_j L_j(r, s) = constant + sum_k Frob^k(<a_k, words>): the
  // operand claims at the skip point R (Lagrange weights LB over the w
  // skip points) and the row point S, combined by U, as W Frobenius forms
  // on the tables' words (concatenated in space order).
  BitForms<F> adjoint(unsigned width, const std::vector<Elt> &lb,
                      const std::vector<Elt> &s, const std::vector<Elt> &u,
                      const std::vector<std::vector<uint64_t>> &public_lanes)
      const {
    return adjoint_impl<W>(width, lb, s, u, public_lanes, dual_);
  }
  // The bit phase's word weights (bit_phase.h): with W_q[b] the claim's
  // coefficient on bit b of word q (sum_j u_j L_j(r, s) = constant +
  // sum_{q,b} W_q[b] t_{q,b}), alpha_q = sum_b EQ[b] W_q[b], one value per
  // word, and the same constant. The adjoint's programs with one untwisted
  // weight per entry and the basis EQ in place of the dual basis.
  BitForms<F> word_weights(unsigned width, const std::vector<Elt> &lb,
                           const std::vector<Elt> &s,
                           const std::vector<Elt> &u,
                           const std::vector<std::vector<uint64_t>> &public_lanes,
                           const std::vector<Elt> &eq) const {
    return adjoint_impl<1>(width, lb, s, u, public_lanes, eq);
  }

  // The bit phase's word references (bit_phase.h), which only the prover
  // reads: built once (by one thread) at a prover's load
  // (BatchKernel::prepare_prover) or else on the first bit_phase_tables,
  // so a verifier never builds them.
  void prepare_bit_phase() const {
    std::call_once(phase_once_, [&] {
      GH_COMPILE_REGION("phase refs");
      phase_ = std::make_unique<const PhaseRefs>(phase_refs());
    });
  }
  // The prover's tables of the bit phase: the claim's coefficients as
  // W_q[b] = sum_kappa lambda_{kappa,q} sigma_kappa[b] over weight classes
  // kappa, each class a public pattern sigma_kappa over a word's W bits and
  // a list of references (lambda, words) with public weights lambda.
  //   - A folded template's class is (template, shift, table, chunk): sigma
  //     is the chunk of its folded table untwisted, sum over its terms of
  //     u_j pattern[c_src][b], and a reference is an instance's fold entry
  //     with lambda = eq(s, lane0 + src), its word the entry's block word.
  //   - A template on its steps has a class per (pattern, chunk, shift):
  //     sigma is the pattern's chunk, and a reference is a contraction's
  //     chunk with lambda its var (a sum of u_j eq(s, lane)), its words
  //     every word the steps route the product to.
  // SIGMA[kappa W + b] = sigma_kappa[b] and G[kappa W + b] = sum over the
  // class's references of lambda times bit b of the XOR of their words'
  // host values HOST (W bits each, in the forms' word order). The XORs are
  // the steps' transpose on the host words (phase_lanes), a lane of kChunks
  // words at a time.
  void bit_phase_tables(unsigned width, const std::vector<Elt> &lb,
                        const std::vector<Elt> &s, const std::vector<Elt> &u,
                        const std::vector<uint64_t> &host,
                        std::vector<Elt> &sigma, std::vector<Elt> &g) const {
    bit_phase_tables(width, lb, s, u, host.data(), host.size(), sigma, g);
  }
  // The same on the NHOST host words at HOST. Its working arrays are
  // Buffers (util/parallel.h): under the prover's workspace they take its
  // storage, which the phases after it write again, in place of heap the
  // allocator may keep after they are freed.
  void bit_phase_tables(unsigned width, const std::vector<Elt> &lb,
                        const std::vector<Elt> &s, const std::vector<Elt> &u,
                        const uint64_t *host, size_t nhost,
                        std::vector<Elt> &sigma, std::vector<Elt> &g) const {
    const F &f = f_;
    check(nhost == words_, "bit phase: the tables' host words");
    prepare_bit_phase();
    const PhaseRefs &pr = *phase_;
    size_t nchunk = 64 / width, lgchunk = 0;
    while ((size_t(1) << lgchunk) < nchunk) ++lgchunk;
    check(s.size() >= lgchunk, "operand claim dimensions");
    const size_t lglane = s.size() - lgchunk;
    Eqs<F> eql(lgchunk, nchunk, s.data(), f);
    std::array<Elt, 64> low;
    for (size_t z = 0; z < 64; ++z)
      low[z] = f.mulf(eql.at(z / width), lb[z % width]);
    // The weights: eq(s, lane) for every lane, then the steps instances'
    // vars (W = 1).
    auto wscope = std::make_unique<profiling::Scope>("batch.bitphase.weights");
    parallel::Buffer<Elt> lam(lanes_ + pr.nvars, f.zero());
    {
      // eq(s, l) = lo[l mod 2^h] hi[l >> h], h = lglane / 2, in chunks of
      // lanes under a runner (field products are exact: Eqs' elements).
      const size_t h = lglane / 2, nlo = size_t(1) << h;
      const size_t nhi = std::max<size_t>((lanes_ + nlo - 1) >> h, 1);
      const Eqs<F> elo(h, nlo, s.data() + lgchunk, f);
      const Eqs<F> ehi(lglane - h, nhi, s.data() + lgchunk + h, f);
      parallel::for_chunks(lanes_, parallel::grain_for(lanes_, parallel::kChunks),
                           [&](size_t b, size_t e) {
                             for (size_t l = b; l < e; ++l)
                               lam[l] = f.mulf(elo.at(l & (nlo - 1)), ehi.at(l >> h));
                           });
    }
    parallel::for_chunks(
        members(), parallel::grain_for(members(), parallel::kChunks),
        [&](size_t b, size_t e) {
          // A run's members' vars are consecutive: member m's at the
          // first's + m vars.
          for_rows(b, e, [&](const Row &in, size_t k0, size_t k1) {
            if (pr.var_off[in.run] == kNoVars) return;
            const Template &t = tmpls_[in.tmpl];
            Elt *var0 =
                &lam[lanes_ + pr.var_off[in.run] + (in.at + k0) * t.vars];
            for (size_t m = 0; m < k1 - k0; ++m) {
              Elt *var = var0 + m * t.vars;
              const size_t lane0 = in.lane0 + (k0 + m) * in.lane_step;
              for (unsigned j = 0; j < K_; ++j)
                for (size_t l = 0; l < t.lanes; ++l)
                  var[j * t.lanes + l] = f.mulf(u[j], lam[lane0 + l]);
            }
            for (const Step &st : t.steps) {
              if (st.kind != Step::kSum) continue;
              const auto list = t.list(st);
              for (size_t m = 0; m < k1 - k0; ++m) {
                Elt *var = var0 + m * t.vars;
                Elt v = var[list[0]];
                for (size_t q = 1; q < list.size(); ++q)
                  f.add(v, var[list[q]]);
                var[st.a] = v;
              }
            }
          });
        });
    wscope.reset();
    // The classes' patterns.
    // Class k's chunks are the classes kappa from KAPPA[k].
    const size_t nc = pr.classes.size();
    std::vector<size_t> kappa(nc + 1, 0);
    for (size_t k = 0; k < nc; ++k)
      kappa[k + 1] =
          kappa[k] + size_t(std::popcount(unsigned(pr.classes[k].chunks)));
    const size_t nk = kappa[nc];
    parallel::reserve_large(sigma, nk * W);
    sigma.assign(nk * W, f.zero());
    auto pat = [&](uint32_t p, size_t c, size_t shift, size_t b) {
      const LanePattern &pt = patterns_[p];
      const size_t z = W * c + b;
      if (((pt.mask >> z) & 1) == 0) return f.zero();
      return low[(z + pt.s + shift) % 64];
    };
    for (size_t k = 0; k < nc; ++k) {
      const PhaseClass &cl = pr.classes[k];
      std::array<Elt *, kChunks> sg{};
      for (size_t c = 0, at = kappa[k]; c < kChunks; ++c)
        if ((cl.chunks >> c) & 1) sg[c] = &sigma[at++ * W];
      if (cl.folded) {
        for (const auto &x : tmpls_[cl.tmpl].fold_tables[cl.id])
          for (size_t b = 0; b < W; ++b)
            f.add(sg[x.c_out][b],
                  f.mulf(u[x.j], pat(x.pattern, x.c_src, cl.shift, b)));
      } else {
        for (size_t c = 0; c < kChunks; ++c)
          for (size_t b = 0; sg[c] != nullptr && b < W; ++b)
            sg[c][b] = pat(cl.id, c, cl.shift, b);
      }
    }
    // G per class: each reference's weight and word lane, into bit-plane
    // sums (bit_planes.h) of the lane's chunks that the class has. A row's members go in tiles: their word lanes, then their
    // references, which wait in their class's rows (ROWS of them) and are
    // added when these are full, so a class of few references per row adds
    // no short tiles. Each running part has its own rows and sums, which
    // add (XOR, the sums' states being GF(2)-linear) after the last part.
    // Field sums are exact and XOR is commutative, so G depends neither on
    // the order nor on which part ends first. Every index, count and bound
    // is public; the host values are data.
    profiling::Scope gscope("batch.bitphase.accumulate");
    parallel::reserve_large(g, nk * W);
    g.assign(nk * W, f.zero());
    constexpr size_t kRows = 128;
    static_assert(W % 8 == 0, "the bit phase's chunks are whole bytes");
    // Per number of chunks, its sums; per class, its state's offset.
    auto sums = [&] {
      std::vector<BitPlaneSums<F>> v;
      for (size_t c = 1; c <= kChunks; ++c)
        v.emplace_back(f, unsigned(W * c));
      return v;
    };
    std::vector<size_t> at(nc + 1, 0);
    {
      const auto one = sums();
      for (size_t k = 0; k < nc; ++k) {
        const size_t c = kappa[k + 1] - kappa[k];
        at[k + 1] = at[k] + (c == 0 ? 0 : one[c - 1].state_words());
      }
    }
    struct Work {
      std::vector<BitPlaneSums<F>> acc;
      parallel::Buffer<uint64_t> state, word;
      std::vector<uint64_t> lanes;
      parallel::Buffer<Elt> weight;
      std::vector<uint32_t> rows;
      std::vector<size_t> first;
    };
    auto flush = [&](Work &w, size_t k) {
      if (w.rows[k] == 0) return;
      BitPlaneSums<F> &acc = w.acc[kappa[k + 1] - kappa[k] - 1];
      std::array<uint8_t, 8> bytes{};
      size_t nb = 0;
      for (size_t y = 0; y < 8; ++y)
        if ((pr.classes[k].chunks >> (8 * y / W)) & 1) bytes[nb++] = uint8_t(y);
      acc.load(&w.state[at[k]]);
      acc.add(&w.weight[k * kRows], &w.word[k * kRows], w.rows[k],
              bytes.data());
      acc.store(&w.state[at[k]]);
      w.rows[k] = 0;
    };
    std::mutex lock;
    std::vector<std::unique_ptr<Work>> idle;
    parallel::for_chunks(pr.part.size() - 1, 1, [&](size_t p0, size_t p1) {
      std::unique_ptr<Work> w;
      {
        std::lock_guard<std::mutex> hold(lock);
        if (!idle.empty()) {
          w = std::move(idle.back());
          idle.pop_back();
        }
      }
      if (w == nullptr) {
        w = std::make_unique<Work>();
        w->acc = sums();
        w->state.assign(at[nc], 0);
        w->word.resize(nc * kRows);
        w->weight.resize(nc * kRows);
        w->rows.assign(nc, 0);
      }
      for_rows(pr.part[p0], pr.part[p1], [&](const Row &in, size_t k0,
                                             size_t k1) {
        const Template &t = tmpls_[in.tmpl];
        const PhaseTemplate &pt = pr.tmpls[in.tmpl];
        const size_t sh = in.shift == 0 ? 0 : 1;
        const size_t step = pt.folded ? in.lane_step : t.vars;
        const Elt *row = pt.folded
                             ? &lam[in.lane0]
                             : &lam[lanes_ + pr.var_off[in.run] + in.at * step];
        place(t, in, w->first);
        for (size_t ka = k0; ka < k1; ka += kTile) {
          const size_t kn = std::min(kTile, k1 - ka);
          if (kn == 1)
            phase_lanes<1>(t, pt, in, w->first, ka, 1, host, w->lanes);
          else
            phase_lanes<0>(t, pt, in, w->first, ka, kn, host, w->lanes);
          const Elt *l0 = row + ka * step;
          size_t r = 0;
          for (const auto &gr : pt.groups) {
            const size_t k = gr.cls[sh];
            if (pr.classes[k].chunks == 0) {
              r = gr.end;
              continue;
            }
            Elt *weight = &w->weight[k * kRows];
            uint64_t *word = &w->word[k * kRows];
            size_t n = w->rows[k];
            for (; r < gr.end; ++r) {
              const Elt *l = l0 + pt.refs[r].weight;
              const uint64_t *x = &w->lanes[size_t(pt.refs[r].lane) * kn];
              for (size_t m = 0; m < kn; ++m) {
                weight[n] = l[m * step];
                word[n] = x[m];
                if (++n < kRows) continue;
                w->rows[k] = uint32_t(n);
                flush(*w, k);
                n = 0;
              }
            }
            w->rows[k] = uint32_t(n);
          }
        }
      });
      std::lock_guard<std::mutex> hold(lock);
      idle.push_back(std::move(w));
    });
    if (idle.empty()) return;
    for (auto &w : idle)
      for (size_t k = 0; k < nc; ++k) flush(*w, k);
    auto &state = idle[0]->state;
    for (size_t i = 1; i < idle.size(); ++i)
      for (size_t j = 0; j < state.size(); ++j) state[j] ^= idle[i]->state[j];
    for (size_t k = 0; k < nc; ++k) {
      const size_t c = kappa[k + 1] - kappa[k];
      if (c == 0) continue;
      BitPlaneSums<F> &acc = idle[0]->acc[c - 1];
      acc.load(&state[at[k]]);
      for (size_t b = 0; b < c * W; ++b)
        g[kappa[k] * W + b] = acc.get(unsigned(b));
    }
  }

  // The adjoint with NT weights per entry: NT = W the Frobenius twists
  // k < W, NT = 1 the untwisted weight. Each pattern chunk is contracted
  // with BASIS (W elements): d[p][c][k] = sum_b Frob^-k(low[...]) basis_b.
  template <size_t NT>
  BitForms<F> adjoint_impl(
      unsigned width, const std::vector<Elt> &lb, const std::vector<Elt> &s,
      const std::vector<Elt> &u,
      const std::vector<std::vector<uint64_t>> &public_lanes,
      const std::vector<Elt> &basis) const {
    static_assert(NT == W || NT == 1, "the twists of a bit adjoint");
    const F &f = f_;
    check(basis.size() == W, "bit view map: the contraction basis");
    size_t nchunk = 64 / width, lgchunk = 0;
    while ((size_t(1) << lgchunk) < nchunk) ++lgchunk;
    check(s.size() >= lgchunk, "operand claim dimensions");
    const size_t lglane = s.size() - lgchunk, nlane = size_t(1) << lglane;
    check(nlane >= lanes_, "operand claim lane dimension");
    Eqs<F> eql(lgchunk, nchunk, s.data(), f);
    std::array<Elt, 64> low;
    for (size_t z = 0; z < 64; ++z)
      low[z] = f.mulf(eql.at(z / width), lb[z % width]);
    // The phase timers (util/prover_profile.h).
    auto fill_scope = std::make_unique<profiling::Scope>("batch.forms.fill");
    // W words per table word, about 90 MB in the post-quantum mDL's hash
    // domain: a parallel::Buffer, on huge pages (or the verification's
    // workspace).
    BitForms<F> out{parallel::Buffer<Elt>(NT * words_, f.zero()), f.zero(),
                    words_};
    fill_scope.reset();
    auto const_scope =
        std::make_unique<profiling::Scope>("batch.forms.constant");
    out.constant = constant(low, s, u, lglane, lgchunk, public_lanes);
    const_scope.reset();
    auto tab_scope = std::make_unique<profiling::Scope>("batch.forms.tables");
    // Every x^(2^-k), k < NT, of the point, u and low.
    std::vector<Elt> tw(lglane * NT), uk(K_ * NT), lk(64 * NT);
    for (size_t i = 0; i < lglane; ++i)
      inverse_frobenius_powers(s[lgchunk + i], NT, &tw[i * NT], f);
    for (unsigned j = 0; j < K_; ++j)
      inverse_frobenius_powers(u[j], NT, &uk[j * NT], f);
    for (size_t z = 0; z < 64; ++z)
      inverse_frobenius_powers(low[z], NT, &lk[z * NT], f);
    // The NT twists side by side: every weight below is NT elements, one
    // per k, so each step of the lane programs is decoded once for all of
    // them. eq(Frob^-k(s), l) = lo[l mod 2^h][k] hi[l >> h][k], h = lglane
    // / 2: two tables of about sqrt(lanes) entries per twist in place of
    // one of the lanes per twist.
    const size_t h = lglane / 2, nlo = size_t(1) << h;
    const size_t nhi = std::max<size_t>((lanes_ + nlo - 1) >> h, 1);
    std::vector<Elt> lo(nlo * NT), hi(nhi * NT);
    {
      std::vector<Elt> twisted(lglane);
      for (size_t k = 0; k < NT; ++k) {
        for (size_t i = 0; i < lglane; ++i) twisted[i] = tw[i * NT + k];
        Eqs<F> elo(h, nlo, twisted.data(), f);
        Eqs<F> ehi(lglane - h, nhi, twisted.data() + h, f);
        for (size_t l = 0; l < nlo; ++l) lo[l * NT + k] = elo.at(l);
        for (size_t l = 0; l < nhi; ++l) hi[l * NT + k] = ehi.at(l);
      }
    }
    // d[p][c][k] = sum_b Frob^-k(low[(W c + b + s_p + shift) mod 64])
    // [mask_p bit W c + b] basis_b, for the instances at bit SHIFT of their
    // lane (0, and 32 for those in an upper half), for the patterns USED at
    // that shift (the others stay zero; no step reads them).
    auto d_table = [&](size_t shift, const std::vector<bool> &used) {
      std::vector<Elt> d(patterns_.size() * kChunks * NT, f.zero());
      for (size_t p = 0; p < patterns_.size(); ++p) {
        if (p >= used.size() || !used[p]) continue;
        const LanePattern &pt = patterns_[p];
        for (size_t c = 0; c < kChunks; ++c)
          for (size_t k = 0; k < NT; ++k) {
            typename F::Accum acc{};
            bool any = false;
            for (size_t b = 0; b < W; ++b) {
              const size_t z = W * c + b;
              if (((pt.mask >> z) & 1) == 0) continue;
              f.mac(acc, lk[((z + pt.s + shift) % 64) * NT + k], basis[b]);
              any = true;
            }
            d[(p * kChunks + c) * NT + k] = any ? f.reduce(acc) : f.zero();
          }
      }
      return d;
    };
    const std::vector<Elt> d = d_table(0, pattern_used_[0]);
    const std::vector<Elt> d32 = pattern_used_[1].empty()
                                     ? std::vector<Elt>{}
                                     : d_table(32, pattern_used_[1]);
    // Per template: whether its instances take the folded products
    // (folded), and whether they also run the steps, for the test-only
    // self-check (test_switches.h). Both follow from the public shape only.
    // A loaded template holds one form: its load checked it against its
    // expansion (stored_forms_check) in place of this.
    const bool self_check =
        !kCounting && test_switches().adjoint_check &&
        std::all_of(tmpls_.begin(), tmpls_.end(), [](const Template &t) {
          return t.form == Template::kBoth;
        });
    std::vector<uint8_t> use_fold(tmpls_.size());
    bool any_steps = self_check;
    for (size_t ti = 0; ti < tmpls_.size(); ++ti) {
      use_fold[ti] = folded(tmpls_[ti]);
      if (!use_fold[ti]) any_steps = true;
    }
    using Tw = TwistOps<F, NT>;
    // The folded tables of each template at each shift its instances take:
    // chunk c of table q is the sum over its terms of Frob^-k(u_j) d[p]
    // [c_src], per twist k, into [tables][chunks][NT].
    std::vector<std::array<std::vector<Elt>, 2>> ftab(tmpls_.size());
    {
      std::array<Elt, NT> pr;
      for (size_t ti = 0; ti < tmpls_.size(); ++ti) {
        const Template &t = tmpls_[ti];
        if (!use_fold[ti] && !self_check) continue;
        for (size_t sh = 0; sh < 2; ++sh) {
          if (t.uses[sh] == 0) continue;
          const std::vector<Elt> &dd = sh == 0 ? d : d32;
          auto &tab = ftab[ti][sh];
          tab.assign(t.fold_tables.size() * kChunks * NT, f.zero());
          for (size_t q = 0; q < t.fold_tables.size(); ++q)
            for (const auto &x : t.fold_tables[q]) {
              Tw::mul(f, pr.data(), &uk[size_t(x.j) * NT],
                      &dd[(size_t(x.pattern) * kChunks + x.c_src) * NT]);
              Tw::add(f, &tab[(q * kChunks + x.c_out) * NT], pr.data());
            }
        }
      }
    }
    tab_scope.reset();
    profiling::Scope steps_scope("batch.forms.steps");
    // u_j eq(Frob^-k(s), hi part), per hi entry: an operand lane's weight
    // is then one product with its lo part, u_j hi lo = u_j eq.
    std::vector<Elt> uh;
    if (any_steps) {
      uh.resize(nhi * K_ * NT);
      for (size_t x = 0; x < nhi; ++x)
        for (unsigned j = 0; j < K_; ++j)
          Tw::mul(f, &uh[(x * K_ + j) * NT], &uk[j * NT], &hi[x * NT]);
    }
    // The members' folded products or steps into the forms' words [WB, WE):
    // every block that starts there, and no other, so chunks over disjoint
    // words never write one word (a table's blocks lie on one grid of
    // kChunks words, within the table). A row's members go in tiles, each
    // step or table entry decoded once for the tile, every weight buffer
    // member-major; the self-check takes one member at a time.
    const std::vector<Hull> hulls = leaf_hulls();
    auto fill = [&](size_t wb, size_t we) {
      std::vector<Elt> eq, var, slot, loc, buf, chk;
      std::vector<BlockMembers> at, own;
      Row in;
      for (size_t i = 0; i < insts_.size(); ++i) {
        const Instance &run = insts_[i];
        const Template &t = tmpls_[run.tmpl];
        const Hull *hull = hulls.data() + run.leaf;
        const size_t nq = t.leaves.size(), nb = t.blocks.size();
        if (std::none_of(hull, hull + nq,
                         [&](const Hull &x) { return x.meets(wb, we); }))
          continue;
        const bool fold = use_fold[run.tmpl] != 0;
        const size_t ls = nb * kChunks * NT;
        const size_t vs = t.vars * NT, ss = t.slots * kChunks * NT;
        const size_t tile = self_check ? 1 : NT == 1 ? kTile : kTile / 4;
        const size_t nrows = size_t(run.count[1]) * run.count[2];
        for (size_t j = 0; j < nrows; ++j) {
          if (nrows > 1 && !row_meets(run, j, wb, we)) continue;
          load_row(i, j, in);
          // Per block, its members that start in [WB, WE); all of them lie
          // in [U0, U1).
          size_t u0 = in.count, u1 = 0;
          at.resize(nb);
          for (size_t b = 0; b < nb; ++b) {
            at[b] = block_members(t.blocks[b], in, wb, we);
            if (at[b].begin >= at[b].end) continue;
            u0 = std::min(u0, at[b].begin);
            u1 = std::max(u1, at[b].end);
          }
          const std::vector<Elt> &tab = ftab[run.tmpl][in.shift == 0 ? 0 : 1];
          for (size_t ka = u0; ka < u1; ka += tile) {
            const size_t kn = std::min(tile, u1 - ka);
            if (fold || self_check) {
              // eq(lane0 + l) of each member: [lanes][KN][NT].
              eq.resize(t.lanes * kn * NT);
              for (size_t l = 0; l < t.lanes; ++l)
                for (size_t kk = 0; kk < kn; ++kk) {
                  const size_t g = in.lane0 + (ka + kk) * in.lane_step + l;
                  Tw::mul(f, &eq[(l * kn + kk) * NT],
                          &lo[(g & (nlo - 1)) * NT], &hi[(g >> h) * NT]);
                }
            }
            if (fold && !self_check) {
              run_fold<NT>(t, tab, eq.data(), ka, kn, at, buf, out.a.data(),
                           words_);
              continue;
            }
            // Every var is written (an operand lane's weight or a sum)
            // before it is read; slots and blocks accumulate (flush zeros
            // the blocks).
            if (loc.size() < kn * ls) loc.resize(kn * ls, f.zero());
            if (var.size() < kn * vs) var.resize(kn * vs);
            slot.assign(kn * ss, f.zero());
            for (size_t kk = 0; kk < kn; ++kk) {
              Elt *vk = &var[kk * vs];
              const size_t lane0 = in.lane0 + (ka + kk) * in.lane_step;
              for (size_t l = 0; l < t.lanes; ++l) {
                const size_t g = lane0 + l;
                const Elt *el = &lo[(g & (nlo - 1)) * NT];
                const Elt *ul = &uh[(g >> h) * K_ * NT];
                for (unsigned j2 = 0; j2 < K_; ++j2)
                  Tw::mul(f, &vk[(j2 * t.lanes + l) * NT], &ul[j2 * NT], el);
              }
            }
            const std::vector<Elt> &ds = in.shift == 0 ? d : d32;
            if (kn == 1)
              run_steps<NT, 1>(t, ds, var.data(), vs, slot.data(), ss,
                               loc.data(), ls, 1);
            else
              run_steps<NT, 0>(t, ds, var.data(), vs, slot.data(), ss,
                               loc.data(), ls, kn);
            if (self_check) {
              // The folded products into forms of the blocks' own words.
              const size_t nw = nb * kChunks;
              chk.assign(nw * NT, f.zero());
              own.resize(nb);
              for (size_t b = 0; b < nb; ++b)
                own[b] = {int64_t(b * kChunks), 0, ka, ka + 1};
              run_fold<NT>(t, tab, eq.data(), ka, 1, own, buf, chk.data(), nw);
              for (size_t w = 0; w < nw; ++w)
                for (size_t k = 0; k < NT; ++k)
                  check(chk[k * nw + w] == loc[w * NT + k],
                        "bit view map: the folded adjoint differs from the "
                        "steps");
            }
            for (size_t kk = 0; kk < kn; ++kk)
              flush<NT>(t, &loc[kk * ls], at, ka + kk, out.a.data(), words_);
          }
        }
      }
    };
    // Under a runner, chunks of the forms' words (util/parallel.h), of
    // about equal work. A member of leaves in several chunks computes its
    // products in each, so without a runner there is one chunk.
    const size_t nc = parallel::current == nullptr
                          ? 1
                          : parallel::chunks(words_, parallel::grain_for(
                                                 words_, parallel::kChunks));
    if (nc < 2) {
      fill(0, words_);
      return out;
    }
    const std::vector<size_t> cut = word_cuts(nc, use_fold, hulls);
    parallel::for_each(nc, 1, [&](size_t c) {
      if (cut[c] < cut[c + 1]) fill(cut[c], cut[c + 1]);
    });
    return out;
  }

 private:
  using PhaseClass = bit_view_internal::PhaseClass;
  using PhaseRef = bit_view_internal::PhaseRef;
  using PhaseTemplate = bit_view_internal::PhaseTemplate;
  using PhaseRefs = bit_view_internal::PhaseRefs;
  static constexpr uint64_t kNoVars = bit_view_internal::PhaseRefs::kNoVars;

  // The bit phase's classes and references (bit_phase_tables), from the
  // public templates and bindings only.
  PhaseRefs phase_refs() const {
    constexpr uint32_t kNone = UINT32_MAX;
    constexpr uint64_t kFull = W == 64 ? ~uint64_t(0) : (uint64_t(1) << W) - 1;
    PhaseRefs pr;
    pr.tmpls.resize(tmpls_.size());
    std::vector<uint32_t> class_of[2], group_of(patterns_.size(), 0), next;
    for (auto &x : class_of) x.assign(patterns_.size(), kNone);
    std::vector<uint8_t> read;
    for (size_t ti = 0; ti < tmpls_.size(); ++ti) {
      const Template &t = tmpls_[ti];
      PhaseTemplate &pt = pr.tmpls[ti];
      if (t.uses[0] + t.uses[1] == 0) continue;
      pt.folded = folded(t);
      // The groups: a table's entries, or a pattern's contractions. Their
      // sizes, then their ends, then their references in order (NEXT).
      pt.groups.resize(pt.folded ? t.fold_tables.size() : t.patterns.size());
      if (pt.folded) {
        for (const auto &x : t.fold) ++pt.groups[x.table].end;
      } else {
        for (size_t g = 0; g < t.patterns.size(); ++g)
          group_of[t.patterns[g]] = uint32_t(g);
        for (const Step &s : t.steps)
          if (s.kind == Step::kContract) ++pt.groups[group_of[s.pattern]].end;
      }
      next.clear();
      uint32_t n = 0;
      for (auto &g : pt.groups) {
        next.push_back(n);
        g.end = n += g.end;
      }
      pt.refs.resize(n);
      if (pt.folded) {
        for (const auto &x : t.fold)
          pt.refs[next[x.table]++] = {uint32_t(x.src), x.block};
      } else {
        // A contraction into one block or one slot takes that value as it
        // is, any other a sum (phase_lanes). A slot is read (kChunk, kOut)
        // only after every product into it, so its value there is its last;
        // and a step never moves a slot into itself.
        const uint32_t nb = uint32_t(t.blocks.size());
        read.assign(t.slots, 0);
        for (const Step &s : t.steps) {
          if (s.kind == Step::kSum) continue;
          if (s.kind != Step::kOut && (s.kind == Step::kChunk || !s.to_leaf()))
            check(!read[s.b], "bit phase: a slot written after it is read");
          if (s.kind != Step::kContract) {
            read[s.a] = 1;
            check(s.kind == Step::kOut || s.a != s.b,
                  "bit phase: a slot moved into itself");
            continue;
          }
          const auto blocks = t.blocks_of(s);
          uint32_t lane = 0;
          if (s.to_leaf() && blocks.size() == 1)
            lane = blocks[0];
          else if (!s.to_leaf() && blocks.size() == 0)
            lane = nb + s.b;
          else
            lane = nb + uint32_t(t.slots) + pt.sums++;
          pt.refs[next[group_of[s.pattern]]++] = {s.a, lane};
        }
      }
      for (size_t sh = 0; sh < 2; ++sh) {
        if (t.uses[sh] == 0) continue;
        const uint8_t shift = sh == 0 ? 0 : 32;
        for (size_t g = 0; g < pt.groups.size(); ++g) {
          uint8_t chunks = 0;
          if (pt.folded) {
            for (const auto &x : t.fold_tables[g])
              chunks |= uint8_t(1u << x.c_out);
            pt.groups[g].cls[sh] = uint32_t(pr.classes.size());
            pr.classes.push_back(
                {true, uint32_t(ti), shift, uint32_t(g), chunks});
            continue;
          }
          const uint32_t p = t.patterns[g];
          if (class_of[sh][p] == kNone) {
            for (size_t c = 0; c < kChunks; ++c)
              if ((patterns_[p].mask >> (W * c)) & kFull)
                chunks |= uint8_t(1u << c);
            class_of[sh][p] = uint32_t(pr.classes.size());
            pr.classes.push_back({false, 0, shift, p, chunks});
          }
          pt.groups[g].cls[sh] = class_of[sh][p];
        }
      }
    }
    pr.var_off.assign(insts_.size(), kNoVars);
    // A member's work, by its references, blocks and steps.
    auto work = [&](const Instance &in) {
      const Template &t = tmpls_[in.tmpl];
      const PhaseTemplate &pt = pr.tmpls[in.tmpl];
      return uint64_t(1 + pt.refs.size() + t.blocks.size() +
                      (pt.folded ? 0 : t.steps.size()));
    };
    uint64_t total = 0;
    for (size_t i = 0; i < insts_.size(); ++i) {
      const Instance &in = insts_[i];
      total += in.members() * work(in);
      if (pr.tmpls[in.tmpl].folded) continue;
      pr.var_off[i] = pr.nvars;
      pr.nvars += uint64_t(tmpls_[in.tmpl].vars) * in.members();
    }
    const size_t np = std::min(size_t(parallel::kChunks), members());
    pr.part.push_back(0);
    uint64_t done = 0;
    for (size_t i = 0; i < insts_.size(); ++i) {
      const uint64_t each = work(insts_[i]), n = insts_[i].members();
      while (pr.part.size() < np) {
        const uint64_t end = total * pr.part.size() / np;
        if (end > done + n * each) break;
        pr.part.push_back(size_t(vfirst_[i] + (end - done + each - 1) / each));
      }
      done += n * each;
    }
    pr.part.push_back(members());
    return pr;
  }

  // The word lanes that T's references PT read, for the members KA .. KA +
  // MEMBERS of row IN: value v of member m is OUT[v MEMBERS + m]. The
  // values are T's blocks as HOST has them (chunk c the word c after the
  // block's first; FIRST from place()), then its slots, then the sums of
  // the contractions that need one. The steps move products into slots and
  // blocks; run in reverse and transposed, they gather into each slot the
  // XOR of the words that a product in it reaches. KN1: as in run_steps.
  template <size_t KN1>
  void phase_lanes(const Template &t, const PhaseTemplate &pt, const Row &in,
                   const std::vector<size_t> &first, size_t ka, size_t members,
                   const uint64_t *host,
                   std::vector<uint64_t> &out) const {
    constexpr uint64_t kFull = W == 64 ? ~uint64_t(0) : (uint64_t(1) << W) - 1;
    const size_t kn = KN1 != 0 ? KN1 : members;
    const size_t nb = t.blocks.size();
    out.assign((nb + (pt.folded ? 0 : t.slots + pt.sums)) * kn, 0);
    for (size_t b = 0; b < nb; ++b) {
      if (first[b] == SIZE_MAX) continue;
      const Block &bl = t.blocks[b];
      const int64_t step = in.step[bl.leaf] * int64_t(kChunks);
      const uint64_t *h =
          host + (int64_t(first[b]) + int64_t(ka) * step);
      uint64_t *v = &out[b * kn];
      for (size_t c = 0; c < kChunks; ++c) {
        if (((bl.chunk_mask >> c) & 1) == 0) continue;
        for (size_t m = 0; m < kn; ++m)
          v[m] |= h[int64_t(m) * step + int64_t(c)] << (W * c);
      }
    }
    if (pt.folded) return;
    uint64_t *slot = out.data() + nb * kn;
    uint64_t *sum = slot + (t.slots + pt.sums) * kn;
    for (size_t i = t.steps.size(); i-- > 0;) {
      const Step &s = t.steps[i];
      if (s.kind == Step::kSum) continue;
      if (s.kind == Step::kContract) {
        const auto blocks = t.blocks_of(s);
        if (size_t(!s.to_leaf()) + blocks.size() == 1) continue;
        sum -= kn;
        if (!s.to_leaf())
          for (size_t m = 0; m < kn; ++m) sum[m] = slot[s.b * kn + m];
        for (uint32_t b : blocks)
          for (size_t m = 0; m < kn; ++m) sum[m] ^= out[b * kn + m];
        continue;
      }
      // Chunk c of A had gone to chunk c - SHIFT.
      const uint64_t *y =
          s.kind == Step::kOut ? &out[s.pattern * kn] : slot + s.b * kn;
      uint64_t *x = slot + s.a * kn;
      const int rot = int(W * s.shift % 64);
      uint64_t mask = 0;
      for (size_t c = 0; c < kChunks; ++c)
        if ((s.chunk_mask >> c) & 1) mask |= kFull << (W * c);
      for (size_t m = 0; m < kn; ++m) x[m] ^= std::rotl(y[m], rot) & mask;
    }
  }

  // The adjoint's constant: sum_j u_j eq(s, l) <low, constant lane>,
  // untwisted, from the instance weights LOW within a lane and the lane
  // variables of S (LGLANE of them after LGCHUNK).
  Elt constant(const std::array<Elt, 64> &low, const std::vector<Elt> &s,
               const std::vector<Elt> &u, size_t lglane, size_t lgchunk,
               const std::vector<std::vector<uint64_t>> &public_lanes) const {
    const F &f = f_;
    Elt out = f.zero();
    // Sums of low over each byte's set bits.
    std::vector<std::array<Elt, 256>> lowbyte(8);
    for (size_t b = 0; b < 8; ++b) {
      lowbyte[b][0] = f.zero();
      for (size_t v = 1; v < 256; ++v) {
        const size_t z = size_t(__builtin_ctz(unsigned(v)));
        lowbyte[b][v] = f.addf(lowbyte[b][v & (v - 1)], low[8 * b + z]);
      }
    }
    // eq(s, l) = lo[l mod 2^h] hi[l >> h], h = lglane / 2: two tables of
    // about sqrt(lanes) entries (field products are exact, so the same
    // element as one table of the lanes).
    const size_t h = lglane / 2, nlo = size_t(1) << h;
    const size_t nhi = std::max<size_t>((lanes_ + nlo - 1) >> h, 1);
    const Eqs<F> elo(h, nlo, s.data() + lgchunk, f);
    const Eqs<F> ehi(lglane - h, nhi, s.data() + lgchunk + h, f);
    // The instances in chunks under a runner (util/parallel.h), each
    // chunk's sum added in chunk order. Every value here is public.
    const size_t ni = members();
    const size_t grain = parallel::grain_for(ni, parallel::kChunks);
    std::vector<Elt> part(parallel::chunks(ni, grain), f.zero());
    parallel::for_chunks(ni, grain, [&](size_t i0, size_t i1) {
      Elt acc = f.zero();
      std::vector<uint64_t> cl, buf;
      // A run's members share their constant lanes unless they read a
      // public value: then a tile of members at a time, each its own.
      for_rows(i0, i1, [&](const Row &in, size_t k0, size_t k1) {
        const Template &t = tmpls_[in.tmpl];
        const bool pub = t.reads_public;
        const uint64_t *shared = pub ? nullptr : konst_lanes_of(in);
        if (in.count == 1) {
          // No run: per lane, sum_j u_j <low, constant lane j> times its eq
          // weight.
          if (pub) {
            forward_tile(in, 0, 1, nullptr, &public_lanes, false, buf, cl);
            shared = cl.data();
          }
          for (size_t l = 0; l < t.lanes; ++l) {
            Elt x = f.zero();
            bool any = false;
            for (unsigned j = 0; j < K_; ++j) {
              const uint64_t c = shared[j * t.lanes + l] << in.shift;
              if (c == 0) continue;
              Elt v = f.zero();
              for (size_t b = 0; b < 8; ++b)
                f.add(v, lowbyte[b][(c >> (8 * b)) & 255]);
              f.add(x, f.mulf(u[j], v));
              any = true;
            }
            if (!any) continue;
            const size_t g = in.lane0 + l;
            f.add(acc, f.mulf(f.mulf(elo.at(g & (nlo - 1)), ehi.at(g >> h)), x));
          }
          return;
        }
        const size_t tile = pub ? kTile : k1 - k0;
        for (size_t ka = k0; ka < k1; ka += tile) {
          const size_t kn = std::min(tile, k1 - ka);
          if (pub)
            forward_tile(in, ka, kn, nullptr, &public_lanes, false, buf, cl);
          // Per lane: sum_j u_j <low, constant lane j>, then its eq weights
          // (every member's, for shared constants).
          for (size_t l = 0; l < t.lanes; ++l)
            for (size_t m = 0; m < (pub ? kn : 1); ++m) {
              Elt x = f.zero();
              bool any = false;
              for (unsigned j = 0; j < K_; ++j) {
                const uint64_t c = (pub ? cl[(j * t.lanes + l) * kn + m]
                                        : shared[j * t.lanes + l])
                                   << in.shift;
                if (c == 0) continue;
                Elt v = f.zero();
                for (size_t b = 0; b < 8; ++b)
                  f.add(v, lowbyte[b][(c >> (8 * b)) & 255]);
                f.add(x, f.mulf(u[j], v));
                any = true;
              }
              if (!any) continue;
              Elt w = f.zero();
              for (size_t mm = pub ? m : 0; mm < (pub ? m + 1 : kn); ++mm) {
                const size_t g = in.lane0 + (ka + mm) * in.lane_step + l;
                f.add(w, f.mulf(elo.at(g & (nlo - 1)), ehi.at(g >> h)));
              }
              f.add(acc, f.mulf(w, x));
            }
        }
      });
      part[i0 / grain] = acc;
    });
    for (const Elt &x : part) f.add(out, x);
    return out;
  }

  // The lane program of DAG, with its adjoint steps.
  Template compile(const ViewDag<F> &dag, std::vector<bool> &public_leaf) {
    using D = ViewDag<F>;
    Template t;
    const size_t nv = dag.nodes.size();
    t.n = dag.nodes[dag.roots[0]].n;
    for (uint32_t r : dag.roots)
      check(dag.nodes[r].n == t.n, "bit view map: operand sizes");
    t.lanes = (t.n + 63) / 64;
    // Materialized nodes: the operands, values read twice, and sums.
    std::vector<size_t> parents(nv, 0);
    for (const auto &x : dag.nodes)
      for (uint32_t k : x.kids) ++parents[k];
    std::vector<int64_t> ir_of(nv, -1);
    std::vector<uint32_t> ir_dag;
    auto is_source = [&](size_t v) {
      return dag.nodes[v].op == D::kLeaf || dag.nodes[v].op == D::kConst;
    };
    std::vector<bool> root(nv, false);
    for (uint32_t r : dag.roots) root[r] = true;
    for (size_t v = 0; v < nv; ++v) {
      if (is_source(v) && !root[v]) continue;
      if (root[v] || parents[v] >= 2 || dag.nodes[v].op == D::kSum) {
        ir_of[v] = int64_t(ir_dag.size());
        ir_dag.push_back(uint32_t(v));
      }
    }
    // Leaf sources and constant sources, numbered on first use.
    std::map<std::pair<uint32_t, uint32_t>, uint32_t> leaf_src;
    std::map<uint32_t, uint32_t> const_src;
    auto leaf_id = [&](uint32_t v, uint32_t ord) {
      auto [it, fresh] = leaf_src.emplace(std::make_pair(v, ord),
                                          uint32_t(t.leaves.size()));
      if (fresh) t.leaves.push_back({v, ord});
      return it->second;
    };
    auto const_id = [&](uint32_t v) {
      auto [it, fresh] = const_src.emplace(v, uint32_t(t.konst.size()));
      if (fresh) t.konst.push_back(v);
      return it->second;
    };
    struct Src {
      SrcKind kind;
      uint32_t id;
      size_t pos;
      bool operator<(const Src &o) const {
        return std::tie(kind, id, pos) < std::tie(o.kind, o.id, o.pos);
      }
      bool operator==(const Src &o) const {
        return kind == o.kind && id == o.id && pos == o.pos;
      }
    };
    // The sources of coordinate I of node V, read from inside the IR node
    // SELF.
    std::function<void(uint32_t, size_t, uint32_t, std::vector<Src> &)> exp =
        [&](uint32_t v, size_t i, uint32_t self, std::vector<Src> &out) {
          const auto &x = dag.nodes[v];
          if (v != self && ir_of[v] >= 0) {
            out.push_back({kNode, uint32_t(ir_of[v]), i});
            return;
          }
          switch (x.op) {
            case D::kLeaf: {
              const SourceRef &r = x.refs[i];
              if (r.space == SourceRef::kZero) return;
              const uint32_t ord =
                  uint32_t(D::ordinal(dag.bind[v], r.space));
              out.push_back({kLeaf, leaf_id(v, ord), r.pos});
              return;
            }
            case D::kConst:
              out.push_back({kConst, const_id(v), i});
              return;
            case D::kAdd:
              exp(x.kids[0], i, self, out);
              exp(x.kids[1], i, self, out);
              return;
            case D::kScale:
              if (x.k == f_.one()) exp(x.kids[0], i, self, out);
              return;
            case D::kGather: {
              size_t j = x.idx[i];
              for (uint32_t k : x.kids) {
                if (j < dag.nodes[k].n) {
                  exp(k, j, self, out);
                  return;
                }
                j -= dag.nodes[k].n;
              }
              check(false, "a gather's index");
              return;
            }
            case D::kBroadcast:
              exp(x.kids[0], 0, self, out);
              return;
            case D::kSum: {
              const size_t m = dag.nodes[x.kids[0]].n;
              const size_t w = x.w == 0 ? m : x.w;
              for (size_t j = 0; j < w; ++j)
                exp(x.kids[0], (x.w == 0 ? 0 : i * w) + j, self, out);
              return;
            }
            case D::kMask:
              if ((*x.values)[i] == f_.one()) exp(x.kids[0], i, self, out);
              return;
            case D::kNot:
              exp(x.kids[0], i, self, out);
              out.push_back({kOne, 0, i});
              return;
          }
        };
    // Each IR node's lanes: per coordinate its sources (pairs cancel),
    // grouped by (source, source lane, rotation) into masks.
    for (uint32_t v : ir_dag) {
      IrNode node;
      const size_t n = dag.nodes[v].n;
      check((n + 63) / 64 <= UINT32_MAX - t.ir_lanes,
            "bit view map: a template's lanes in 32 bits");
      node.lanes = uint32_t((n + 63) / 64);
      node.off = uint32_t(t.ir_lanes);
      t.ir_lanes += node.lanes;
      t.lane_start.push_back(uint32_t(t.terms.size()));
      std::vector<Src> src;
      for (size_t l = 0; l < node.lanes; ++l) {
        std::map<std::tuple<SrcKind, uint32_t, int64_t, uint8_t>, uint64_t> by;
        for (size_t z = 0; z < 64 && 64 * l + z < n; ++z) {
          src.clear();
          exp(v, 64 * l + z, v, src);
          std::sort(src.begin(), src.end());
          for (size_t a = 0; a < src.size();) {
            size_t b = a;
            while (b < src.size() && src[b] == src[a]) ++b;
            if ((b - a) % 2 == 1) {
              const Src &x = src[a];
              int64_t lane = 0;
              size_t p = 0;
              if (x.kind == kLeaf) {
                // Relative to the binding's base lane.
                const auto &ls = t.leaves[x.id];
                const size_t off = dag.bind[ls.leaf_node].off[ls.ord];
                lane = int64_t(x.pos / 64) - int64_t(off / 64);
                p = x.pos % 64;
              } else if (x.kind == kOne) {
                lane = 0;
                p = z;
              } else {
                lane = int64_t(x.pos / 64);
                p = x.pos % 64;
              }
              const uint8_t rot = uint8_t((z + 64 - p) % 64);
              by[{x.kind, x.id, lane, rot}] ^= uint64_t(1) << z;
            }
            a = b;
          }
        }
        for (const auto &[k, m] : by) {
          if (m == 0) continue;
          t.terms.push_back(LaneTerm::make(std::get<0>(k), std::get<1>(k),
                                           std::get<2>(k), std::get<3>(k), m));
        }
        check(t.terms.size() <= UINT32_MAX, "bit view map: terms in 32 bits");
        t.lane_start.push_back(uint32_t(t.terms.size()));
      }
      t.ir.push_back(node);
    }
    t.terms.shrink_to_fit();
    t.lane_start.shrink_to_fit();
    t.ir.shrink_to_fit();
    for (uint32_t r : dag.roots) t.roots.push_back(uint32_t(ir_of[r]));
    public_leaf.assign(t.leaves.size(), false);
    for (size_t q = 0; q < t.leaves.size(); ++q) {
      const auto &ls = t.leaves[q];
      if (spaces_[dag.bind[ls.leaf_node].space[ls.ord]].kind ==
          BatchSpace::kPublic) {
        t.reads_public = true;
        public_leaf[q] = true;
      }
    }
    for (size_t v = 0; v < t.ir.size(); ++v) {
      IrNode &x = t.ir[v];
      const uint32_t *st = t.start(v);
      for (uint32_t q = st[0]; q < st[x.lanes]; ++q) {
        const LaneTerm &term = t.terms[q];
        if (term.kind() == kConst || term.kind() == kOne ||
            (term.kind() == kLeaf && public_leaf[term.src()]) ||
            (term.kind() == kNode && t.ir[term.src()].konst_dep))
          x.konst_dep = true;
      }
    }
    return t;
  }
  // Plans digest template FULL (its IR, just compiled; PUBLIC_LEAF: which
  // leaf sources read a public space). Split when lane-separable: at
  // least two lanes, every IR node over all of them, and each lane reading
  // only its own lane of the nodes and constants. Its lanes then become
  // one-lane templates, equal lanes sharing one, each leaf's lanes taken
  // relative to the first its lane reads; otherwise it is a runtime
  // template as it is.
  void plan_template(Template full, const std::vector<bool> &public_leaf) {
    const size_t L = full.lanes, nq = full.leaves.size();
    bool sep = L >= 2;
    for (size_t v = 0; v < full.ir.size() && sep; ++v) {
      const IrNode &x = full.ir[v];
      if (x.lanes != L) {
        sep = false;
        break;
      }
      const uint32_t *st = full.start(v);
      for (size_t l = 0; l < L && sep; ++l)
        for (uint32_t q = st[l]; q < st[l + 1]; ++q) {
          const LaneTerm &term = full.terms[q];
          if ((term.kind() == kNode || term.kind() == kConst) &&
              term.lane != int32_t(l)) {
            sep = false;
            break;
          }
        }
    }
    if (!sep) {
      rt_of_.push_back(int64_t(tmpls_.size()));
      split_.emplace_back();
      Template rt = full;
      expand(rt);
      tmpl_lanes_.push_back(out_lanes(rt));
      tmpls_.push_back(std::move(rt));
      dtmpls_.push_back(std::move(full));
      return;
    }
    LaneSplit sp;
    for (size_t l = 0; l < L; ++l) {
      // The leaves and constants the lane reads, numbered in the order it
      // reads them, each leaf from its lowest lane (OFF).
      constexpr uint32_t kUnread = UINT32_MAX;
      std::vector<uint32_t> leaf_id(nq, kUnread);
      std::vector<uint32_t> konst_id(full.konst.size(), kUnread);
      std::vector<int64_t> off(nq, INT64_MAX);
      Template lt;
      for (size_t v = 0; v < full.ir.size(); ++v) {
        const uint32_t *st = full.start(v);
        for (uint32_t q = st[l]; q < st[l + 1]; ++q) {
          const LaneTerm &term = full.terms[q];
          const uint32_t src = term.src();
          if (term.kind() == kLeaf) {
            if (leaf_id[src] == kUnread) {
              leaf_id[src] = uint32_t(lt.leaves.size());
              lt.leaves.push_back(full.leaves[src]);
              sp.leaf.push_back(src);
            }
            off[src] = std::min<int64_t>(off[src], term.lane);
          } else if (term.kind() == kConst && konst_id[src] == kUnread) {
            konst_id[src] = uint32_t(lt.konst.size());
            lt.konst.push_back(full.konst[src]);
            sp.konst.push_back(src);
          }
        }
      }
      for (size_t q = sp.leaf_at.back(); q < sp.leaf.size(); ++q)
        sp.off.push_back(off[sp.leaf[q]]);
      const uint32_t leaf0 = sp.leaf_at.back();
      sp.leaf_at.push_back(uint32_t(sp.leaf.size()));
      sp.konst_at.push_back(uint32_t(sp.konst.size()));
      lt.n = std::min<size_t>(64, full.n - 64 * l);
      lt.lanes = 1;
      lt.ir_lanes = full.ir.size();
      std::vector<uint8_t> key;
      put_u64(key, lt.n);
      put_u64(key, lt.leaves.size());
      for (size_t q = leaf0; q < sp.leaf.size(); ++q)
        put_u64(key, public_leaf[sp.leaf[q]] ? 1 : 0);
      put_u64(key, lt.konst.size());
      for (uint32_t r : full.roots) put_u64(key, r);
      for (size_t v = 0; v < full.ir.size(); ++v) {
        const uint32_t *st = full.start(v);
        IrNode x;
        x.lanes = 1;
        x.off = uint32_t(v);
        lt.lane_start.push_back(uint32_t(lt.terms.size()));
        for (uint32_t q = st[l]; q < st[l + 1]; ++q) {
          const LaneTerm &term = full.terms[q];
          int64_t lane = term.lane;
          uint32_t src = term.src();
          if (term.kind() == kNode || term.kind() == kConst) lane = 0;
          if (term.kind() == kConst) src = konst_id[src];
          if (term.kind() == kLeaf) {
            lane -= off[src];
            src = leaf_id[src];
          }
          lt.terms.push_back(
              LaneTerm::make(term.kind(), src, lane, term.rot(), term.mask));
          if (term.kind() == kLeaf && public_leaf[term.src()])
            lt.reads_public = true;
          if (term.kind() == kConst || term.kind() == kOne ||
              (term.kind() == kLeaf && public_leaf[term.src()]) ||
              (term.kind() == kNode && lt.ir[term.src()].konst_dep))
            x.konst_dep = true;
        }
        lt.lane_start.push_back(uint32_t(lt.terms.size()));
        put_u64(key, st[l + 1] - st[l]);
        for (uint32_t q = lt.lane_start[2 * v]; q < lt.terms.size(); ++q) {
          const LaneTerm &term = lt.terms[q];
          put_u64(key, term.code);
          put_u64(key, uint64_t(int64_t(term.lane)));
          put_u64(key, term.mask);
        }
        lt.ir.push_back(x);
      }
      lt.roots = full.roots;
      auto [it, fresh] =
          lane_tmpl_of_.emplace(std::move(key), uint32_t(tmpls_.size()));
      if (fresh) {
        expand(lt);
        tmpl_lanes_.push_back(out_lanes(lt));
        tmpls_.push_back(std::move(lt));
      }
      sp.tmpl.push_back(it->second);
    }
    rt_of_.push_back(-1);
    split_.push_back(std::move(sp));
    dtmpls_.push_back(std::move(full));
  }
  // T's expansion from its IR (its forward program, leaves and constants),
  // where the map is built: the adjoint steps, the leaf blocks, the folded
  // steps and the patterns its contractions read. A template expands on its
  // own (expand_local, its patterns numbered in its order of first use);
  // adopt then numbers its patterns in the map's order (the patterns
  // numbered as they first appear). A loaded map holds the form its
  // templates take (save) and expands none.
  void expand(Template &t) {
    LocalPatterns pats;
    expand_local(t, pats);
    adopt(t, pats);
  }
  void expand_local(Template &t, LocalPatterns &pats) const {
    const LeafKeys keys = leaf_keys(t);
    std::vector<PendingLeaf> leaves;
    adjoint_steps(t, pats, keys, leaves);
    leaf_blocks(t, pats, keys, leaves);
    fold_steps(t, pats);
  }
  // T's patterns in the map's numbering: its contractions' and its folded
  // tables' (each table's terms sorted again), and the patterns it reads.
  void adopt(Template &t, const LocalPatterns &pats) {
    adopt_with(t, pats, [&](const LanePattern &p) { return pattern_id(p); });
  }
  // adopt with ID_OF numbering the patterns.
  template <class Id>
  static void adopt_with(Template &t, const LocalPatterns &pats, Id id_of) {
    std::vector<uint32_t> id(pats.list.size());
    for (size_t k = 0; k < pats.list.size(); ++k)
      id[k] = id_of(pats.list[k]);
    for (Step &st : t.steps)
      if (st.kind == Step::kContract) {
        st.pattern = id[st.pattern];
        t.patterns.push_back(st.pattern);
      }
    for (auto &tab : t.fold_tables) {
      for (auto &x : tab) x.pattern = id[x.pattern];
      std::sort(tab.begin(), tab.end());
    }
    std::sort(t.patterns.begin(), t.patterns.end());
    t.patterns.erase(std::unique(t.patterns.begin(), t.patterns.end()),
                     t.patterns.end());
  }
  // The rest of load(): the templates, each its stored form, and the
  // instances.
  bool load_body(compiler::ByteReader &r) {
    std::optional<compiler::CompileRegion> region;
    region.emplace(compiler::compile_times_on() ? "templates" : "");
    patterns_.resize(r.var_count(2));
    for (LanePattern &p : patterns_) {
      const uint8_t *s = r.bytes(1);
      const uint64_t mask = ~r.var();
      if (s == nullptr || *s >= 64 || mask == 0) return false;
      p = LanePattern{*s, mask};
    }
    const size_t nt = r.var_count();
    std::vector<Template> ts(r.ok() ? nt : 0);
    for (Template &t : ts) {
      t.n = size_t(r.var());
      t.lanes = size_t(r.var());
      t.ir_lanes = size_t(r.var());
      t.reads_public = r.var() != 0;
      t.ir.resize(r.var_count());
      // Each node's lanes + 1 term starts, appended to LANE_START (its
      // OFF must be the lanes before it, template_well_formed).
      uint64_t off = 0;
      for (IrNode &x : t.ir) {
        const uint64_t lanes = r.var(), xoff = r.var();
        x.konst_dep = r.var() != 0;
        const uint64_t ns = r.var_count();
        if (lanes > UINT32_MAX || xoff != off || ns != lanes + 1 ||
            off + lanes > UINT32_MAX) {
          r.fail();
          break;
        }
        x.lanes = uint32_t(lanes);
        x.off = uint32_t(xoff);
        off += lanes;
        uint64_t q = 0;
        for (uint64_t i = 0; i < ns && r.ok(); ++i) {
          q += r.var();
          if (q > UINT32_MAX) r.fail();
          t.lane_start.push_back(uint32_t(q));
        }
        if (!r.ok()) break;
      }
      if (!r.ok()) return false;
      t.lane_start.shrink_to_fit();
      t.terms.resize(r.var_count(4));
      for (LaneTerm &x : t.terms) {
        const uint8_t *k = r.bytes(1);
        const uint64_t kind = k == nullptr ? 0 : *k;
        const uint64_t src = r.var();
        const int64_t lane = r.svar();
        const uint8_t *rot = r.bytes(1);
        const uint64_t rt = rot == nullptr ? 0 : *rot;
        const uint64_t mask = ~r.var();
        if (kind > kOne || !LaneTerm::fits(src, lane, rt)) {
          r.fail();
          break;
        }
        x = LaneTerm::make(SrcKind(kind), uint32_t(src), lane, uint8_t(rt),
                           mask);
      }
      t.roots.resize(r.var_count());
      for (uint32_t &x : t.roots) x = uint32_t(r.var());
      // Their DAG nodes are read only where the map is built.
      const uint64_t nleaves = r.var(), nkonst = r.var();
      if (nleaves > LaneTerm::kMaxSrc + 1 || nkonst > LaneTerm::kMaxSrc + 1)
        return false;
      t.leaves.resize(nleaves);
      t.konst.resize(nkonst);
      if (!r.ok() || !template_well_formed(t) || !get_form(r, t))
        return false;
    }
    for (Template &t : ts) {
      tmpl_lanes_.push_back(out_lanes(t));
      tmpls_.push_back(std::move(t));
    }
    region.reset();
    region.emplace(compiler::compile_times_on() ? "instances" : "");
    using view_map_internal::get_array;
    if (!get_array(r, insts_) || !get_array(r, leaves_) ||
        !get_array(r, sets_) || !get_array(r, konst_at_) ||
        !get_array(r, konst_))
      return false;
    lanes_ = size_t(r.var());
    preds_ = size_t(r.var());
    if (!r.ok() || lanes_ > UINT32_MAX || !get_array(r, klanes_at_) ||
        !get_array(r, konst_lanes_))
      return false;
    region.reset();
    region.emplace(compiler::compile_times_on() ? "derive" : "");
    if (!runs_well_formed() || !derive(/*stored_lanes=*/true)) return false;
    // Under stored_forms_check a load refuses a stored form that is not its
    // template's expansion.
    if constexpr (!kCounting) {
      if (test_switches().stored_forms_check && !forms_are_expansion())
        return false;
    }
    return true;
  }
  // Whether the loaded templates' stored forms, counts and the map's
  // patterns are, byte for byte, what expanding their IR in order gives
  // where the map is built (expand), each the form fold_rule picks
  // (stored_forms_check).
  bool forms_are_expansion() const {
    auto same = [](const auto &a, const auto &b) {
      using T = typename std::decay_t<decltype(a)>::value_type;
      return a.size() == b.size() &&
             (a.empty() ||
              std::memcmp(a.data(), b.data(), a.size() * sizeof(T)) == 0);
    };
    std::vector<LanePattern> list;
    std::map<LanePattern, uint32_t> of;
    for (const Template &t : tmpls_) {
      Template e;
      e.n = t.n;
      e.lanes = t.lanes;
      e.ir_lanes = t.ir_lanes;
      e.reads_public = t.reads_public;
      e.ir = t.ir;
      e.lane_start = t.lane_start;
      e.terms = t.terms;
      e.roots = t.roots;
      e.leaves = t.leaves;
      e.konst = t.konst;
      LocalPatterns pats;
      expand_local(e, pats);
      adopt_with(e, pats, [&](const LanePattern &p) {
        auto [it, fresh] = of.emplace(p, uint32_t(list.size()));
        if (fresh) list.push_back(p);
        return it->second;
      });
      e.uses[0] = t.uses[0];
      e.uses[1] = t.uses[1];
      const bool fold = fold_rule(e);
      if (t.form != (fold ? Template::kFolded : Template::kSteps) ||
          t.vars != e.vars || t.slots != e.slots ||
          t.step_products != e.step_products ||
          t.fold_products != e.fold_products ||
          t.table_products != e.table_products || !same(t.blocks, e.blocks) ||
          !same(t.patterns, e.patterns))
        return false;
      if (fold) {
        if (!same(t.fold, e.fold) ||
            t.fold_tables.size() != e.fold_tables.size())
          return false;
        for (size_t q = 0; q < t.fold_tables.size(); ++q)
          if (!same(t.fold_tables[q], e.fold_tables[q])) return false;
      } else if (!same(t.steps, e.steps) || !same(t.step_pool, e.step_pool)) {
        return false;
      }
    }
    if (list.size() != patterns_.size()) return false;
    for (size_t i = 0; i < list.size(); ++i)
      if (!(list[i] == patterns_[i])) return false;
    return true;
  }
  // Whether loaded template T's form (get_form) indexes only what T and
  // the map hold: each step's vars, slots, leaves, blocks, patterns and
  // pool lists (a sum's list reads earlier vars, its own the next), each
  // folded entry's block, table and root lane, in block order, each folded
  // term's operand, pattern and chunks; its blocks' leaves and chunks, its
  // patterns ascending; the padding zero.
  bool form_well_formed(const Template &t) const {
    const size_t npat = patterns_.size(), nleaf = t.leaves.size(),
                 nb = t.blocks.size();
    constexpr unsigned kAllChunks = (1u << kChunks) - 1;
    for (const Block &b : t.blocks)
      if (b.leaf >= nleaf || (b.chunk_mask & ~kAllChunks) != 0 ||
          b.pad[0] != 0 || b.pad[1] != 0 || b.pad[2] != 0)
        return false;
    for (size_t i = 0; i < t.patterns.size(); ++i)
      if (t.patterns[i] >= npat ||
          (i > 0 && t.patterns[i] <= t.patterns[i - 1]))
        return false;
    if (t.form == Template::kFolded) {
      if (!t.steps.empty() || !t.step_pool.empty()) return false;
      uint32_t last = 0;
      for (const auto &x : t.fold)
        if (x.block >= nb || x.block < last ||
            x.table >= t.fold_tables.size() || x.src < 0 ||
            size_t(x.src) >= t.lanes || (x.chunks & ~kAllChunks) != 0 ||
            x.pad[0] != 0 || x.pad[1] != 0 || x.pad[2] != 0)
          return false;
        else
          last = x.block;
      for (const auto &tab : t.fold_tables)
        for (const auto &x : tab)
          if (x.j >= K_ || x.pattern >= npat || x.c_src >= kChunks ||
              x.c_out >= kChunks || x.pad[0] != 0 || x.pad[1] != 0)
            return false;
      return true;
    }
    if (!t.fold.empty() || !t.fold_tables.empty()) return false;
    const size_t pool = t.step_pool.size();
    uint64_t vars = uint64_t(K_) * t.lanes;
    for (const Step &s : t.steps) {
      if (s.shift >= kChunks || (s.chunk_mask & ~kAllChunks) != 0)
        return false;
      switch (s.kind) {
        case Step::kSum:
          if (s.a != vars || s.b < 2 || uint64_t(s.aux) + s.b > pool)
            return false;
          for (uint32_t v : t.list(s))
            if (v >= s.a) return false;
          ++vars;
          break;
        case Step::kContract: {
          if (s.a >= vars || s.pattern >= npat ||
              (s.to_leaf() ? s.b >= nleaf : s.b >= t.slots) ||
              s.nleaves() >= Step::kMaxLeaves ||
              uint64_t(s.aux) + 2 * s.nleaves() + s.nblocks() > pool)
            return false;
          for (size_t i = 0; i < s.nleaves(); ++i)
            if (t.leaf(s, i).b >= nleaf) return false;
          for (uint32_t b : t.blocks_of(s))
            if (b >= nb) return false;
          break;
        }
        case Step::kChunk:
          if (s.a >= t.slots || s.b >= t.slots) return false;
          break;
        case Step::kOut:
          if (s.a >= t.slots || s.b >= nleaf || s.pattern >= nb) return false;
          break;
        default:
          return false;
      }
    }
    return vars == t.vars;
  }
  // Whether the runs' records index only what the map holds: templates,
  // leaf entries (each run's after the one before's), constant sets and
  // their constants (the lists in order), the runs at shift 0 first.
  // Their lanes and tables: derive().
  bool runs_well_formed() const {
    if (konst_at_.empty() || konst_at_[0] != 0 ||
        konst_at_.back() != konst_.size())
      return false;
    for (size_t c = 0; c + 1 < konst_at_.size(); ++c)
      if (konst_at_[c] > konst_at_[c + 1]) return false;
    size_t konst = 0;
    for (const ConstantSet &x : sets_) {
      if (x.tmpl >= tmpls_.size() || x.konst != konst) return false;
      konst += tmpls_[x.tmpl].konst.size();
    }
    if (konst != konst_at_.size() - 1) return false;
    size_t leaf = 0;
    uint8_t shift = 0;
    for (const Instance &in : insts_) {
      if (in.tmpl >= tmpls_.size() || in.leaf != leaf ||
          in.konst >= sets_.size() || sets_[in.konst].tmpl != in.tmpl ||
          (in.shift != 0 && in.shift != 32) || in.shift < shift ||
          in.pad[0] != 0 || in.pad[1] != 0 || in.pad[2] != 0)
        return false;
      shift = in.shift;
      leaf += tmpls_[in.tmpl].leaves.size();
      if (leaf > leaves_.size()) return false;
    }
    return leaf == leaves_.size();
  }
  // Whether template T's IR reads only its own nodes, leaves and
  // constants, kids before parents (a loaded template, before expansion).
  bool template_well_formed(const Template &t) const {
    if (t.roots.size() != K_ || t.lanes != (t.n + 63) / 64) return false;
    size_t lanes = 0;
    if (t.lane_start.size() != t.ir_lanes + t.ir.size()) return false;
    for (size_t v = 0; v < t.ir.size(); ++v) {
      const IrNode &x = t.ir[v];
      if (x.off != lanes) return false;
      const uint32_t *st = t.start(v);
      if (st[x.lanes] > t.terms.size()) return false;
      for (size_t i = 0; i < x.lanes; ++i)
        if (st[i] > st[i + 1]) return false;
      lanes += x.lanes;
      for (uint32_t q = st[0]; q < st[x.lanes]; ++q) {
        const LaneTerm &term = t.terms[q];
        if ((term.kind() == kNode &&
             (term.src() >= v || term.lane < 0 ||
              size_t(term.lane) >= t.ir[term.src()].lanes)) ||
            (term.kind() == kLeaf && term.src() >= t.leaves.size()) ||
            (term.kind() == kConst && term.src() >= t.konst.size()))
          return false;
      }
    }
    if (lanes != t.ir_lanes) return false;
    for (uint32_t x : t.roots)
      if (x >= t.ir.size() || t.ir[x].lanes != t.lanes) return false;
    return true;
  }

  // Whether a term moves whole words: a rotation by whole words and a mask
  // of whole words. Then CHUNK_MASK has bit c for each word c it keeps.
  static bool whole_words(const LaneTerm &x, uint8_t &chunk_mask) {
    if (x.rot() % W != 0) return false;
    chunk_mask = 0;
    const uint64_t full = W == 64 ? ~uint64_t(0) : (uint64_t(1) << W) - 1;
    for (size_t c = 0; c < kChunks; ++c) {
      const uint64_t part = (x.mask >> (W * c)) & full;
      if (part == full) {
        chunk_mask |= uint8_t(1) << c;
      } else if (part != 0) {
        return false;
      }
    }
    return true;
  }
  uint32_t pattern_id(const LanePattern &p) {
    auto [it, fresh] = pattern_of_.emplace(p, uint32_t(patterns_.size()));
    if (fresh) patterns_.push_back(p);
    return it->second;
  }

  // The (leaf source, lane) keys of T's leaf terms.
  static LeafKeys leaf_keys(const Template &t) {
    struct KeyHash {
      size_t operator()(const std::pair<uint32_t, int64_t> &k) const {
        uint64_t h = (uint64_t(k.first) * 0x9E3779B97F4A7C15ULL) ^
                     (uint64_t(k.second) * 0xC2B2AE3D27D4EB4FULL);
        return size_t(h ^ (h >> 31));
      }
    };
    LeafKeys out;
    out.rank.assign(t.terms.size(), LeafKeys::kNoKey);
    // Each key numbered on first appearance, then ranked.
    std::unordered_map<std::pair<uint32_t, int64_t>, uint32_t, KeyHash> id;
    std::pair<uint32_t, int64_t> last{UINT32_MAX, 0};
    uint32_t last_id = 0;
    for (size_t q = 0; q < t.terms.size(); ++q) {
      const LaneTerm &x = t.terms[q];
      if (x.kind() != kLeaf) continue;
      const auto k = std::make_pair(x.src(), int64_t(x.lane));
      if (k != last) {
        auto [it, fresh] = id.emplace(k, uint32_t(out.keys.size()));
        if (fresh) out.keys.push_back(k);
        last = k;
        last_id = it->second;
      }
      out.rank[q] = last_id;
    }
    std::vector<uint32_t> order(out.keys.size()), rank(out.keys.size());
    for (size_t i = 0; i < order.size(); ++i) order[i] = uint32_t(i);
    std::sort(order.begin(), order.end(), [&](uint32_t a, uint32_t b) {
      return out.keys[a] < out.keys[b];
    });
    std::vector<std::pair<uint32_t, int64_t>> sorted(order.size());
    for (size_t i = 0; i < order.size(); ++i) {
      rank[order[i]] = uint32_t(i);
      sorted[i] = out.keys[order[i]];
    }
    out.keys = std::move(sorted);
    for (uint32_t &r : out.rank)
      if (r != LeafKeys::kNoKey) r = rank[r];
    out.first.assign(t.leaves.size() + 1, 0);
    for (const auto &k : out.keys) ++out.first[k.first + 1];
    for (size_t q = 0; q < t.leaves.size(); ++q)
      out.first[q + 1] += out.first[q];
    return out;
  }

  // The adjoint steps of T: weight patterns from the operand lanes
  // backwards, contracted where the rest moves whole words. PATS numbers
  // the patterns; KEYS are T's leaf keys.
  // A leaf target a kContract step gains after it is made: step STEP's
  // next leaf (leaf_blocks writes them to the step pool, in order).
  struct PendingLeaf {
    uint32_t step;
    Step::Leaf leaf;
  };
  void adjoint_steps(Template &t, LocalPatterns &pats, const LeafKeys &keys,
                     std::vector<PendingLeaf> &leaves) const {
    const size_t nir = t.ir.size();
    // Contractible: every term of every lane moves whole words, from a
    // contractible node or a leaf. Kids come first in t.ir.
    for (size_t v = 0; v < nir; ++v) {
      bool ok = true;
      const IrNode &x = t.ir[v];
      const uint32_t *st = t.start(v);
      for (uint32_t q = st[0]; q < st[x.lanes] && ok; ++q) {
        const LaneTerm &term = t.terms[q];
        if (term.kind() == kConst || term.kind() == kOne) continue;
        uint8_t cm;
        if (!whole_words(term, cm)) ok = false;
        if (term.kind() == kNode && !t.ir[term.src()].contractible) ok = false;
      }
      t.ir[v].contractible = ok;
      if (ok) {
        check(t.slots + x.lanes <= UINT32_MAX,
              "bit view map: a template's slots in 32 bits");
        t.ir[v].slot = uint32_t(t.slots);
        t.slots += x.lanes;
      }
    }
    // Entries: per node, and per leaf key, its (lane, pattern, var)
    // triples. A lane's pairs sorted by pattern, then var, read as the map
    // from each pattern to its vars.
    struct Entry {
      LanePattern p;
      uint32_t var;
    };
    auto entry_less = [](const Entry &a, const Entry &b) {
      if (a.p.s != b.p.s) return a.p.s < b.p.s;
      if (a.p.mask != b.p.mask) return a.p.mask < b.p.mask;
      return a.var < b.var;
    };
    // An entry of lane (or leaf key) AT.
    struct Placed {
      uint32_t at;
      Entry e;
    };
    std::vector<std::vector<Placed>> at(nir);
    std::vector<Placed> leaf_at;
    t.vars = K_ * t.lanes;
    for (unsigned j = 0; j < K_; ++j)
      for (size_t l = 0; l < t.lanes; ++l)
        at[t.roots[j]].push_back(
            {uint32_t(l), {LanePattern{0, ~uint64_t(0)}, uint32_t(j * t.lanes + l)}});
    // PLACED's entries in order of their lane (a counting sort over N
    // lanes) into SORTED, lane l's from START[l]; each lane's sorted.
    std::vector<Entry> sorted;
    std::vector<size_t> start;
    auto by_lane = [&](const std::vector<Placed> &placed, size_t n) {
      start.assign(n + 1, 0);
      for (const Placed &x : placed) ++start[x.at + 1];
      for (size_t l = 0; l < n; ++l) start[l + 1] += start[l];
      sorted.resize(placed.size());
      std::vector<size_t> next(start.begin(), start.end() - 1);
      for (const Placed &x : placed) sorted[next[x.at]++] = x.e;
      for (size_t l = 0; l < n; ++l)
        std::sort(sorted.begin() + start[l], sorted.begin() + start[l + 1],
                  entry_less);
    };
    // The var of one pattern's vars E[0 .. N), in increasing order: pairs
    // cancel (a weight reached twice adds to zero in characteristic 2);
    // several make a sum.
    std::vector<uint32_t> odd;
    auto resolve = [&](const Entry *e, size_t n) -> std::optional<uint32_t> {
      odd.clear();
      for (size_t a = 0; a < n;) {
        size_t b = a;
        while (b < n && e[b].var == e[a].var) ++b;
        if ((b - a) % 2 == 1) odd.push_back(e[a].var);
        a = b;
      }
      if (odd.empty()) return std::nullopt;
      if (odd.size() == 1) return odd[0];
      check(t.vars < UINT32_MAX && t.step_pool.size() + odd.size() <= UINT32_MAX,
            "bit view map: a template's vars and lists in 32 bits");
      Step s;
      s.kind = Step::kSum;
      s.a = uint32_t(t.vars++);
      s.b = uint32_t(odd.size());
      s.aux = uint32_t(t.step_pool.size());
      t.step_pool.insert(t.step_pool.end(), odd.begin(), odd.end());
      t.steps.push_back(s);
      return s.a;
    };
    // The end of the pattern group that starts at E[A], within E[0 .. N).
    auto group_end = [](const Entry *e, size_t a, size_t n) {
      size_t b = a + 1;
      while (b < n && e[b].p == e[a].p) ++b;
      return b;
    };
    // The contraction of each (var, pattern), whose product later leaf
    // targets reuse.
    std::unordered_map<uint64_t, size_t> contracted;
    auto contract = [&](uint32_t var, const LanePattern &p, bool to_leaf,
                        uint32_t target, int64_t lane) {
      const uint32_t pid = pats.id(p);
      const uint64_t key = (uint64_t(var) << 32) | pid;
      const auto it = contracted.find(key);
      // At most kMaxLeaves leaf targets per product.
      if (to_leaf && it != contracted.end() &&
          t.steps[it->second].nleaves() + 1 < Step::kMaxLeaves) {
        Step &x = t.steps[it->second];
        x.flags = uint8_t((x.flags & 1) | ((x.nleaves() + 1) << 1));
        leaves.push_back({uint32_t(it->second), {target, int32_t(lane)}});
        return;
      }
      check(t.steps.size() < UINT32_MAX, "bit view map: steps in 32 bits");
      contracted[key] = t.steps.size();
      Step s;
      s.kind = Step::kContract;
      s.a = var;
      s.pattern = pid;
      s.flags = to_leaf ? 1 : 0;
      s.b = target;
      s.lane = int32_t(lane);
      t.steps.push_back(s);
    };
    for (size_t v = nir; v-- > 0;) {
      const IrNode &x = t.ir[v];
      const uint32_t *st = t.start(v);
      // Every entry of node v is placed (its parents come after it).
      by_lane(at[v], x.lanes);
      std::vector<Placed>().swap(at[v]);
      for (size_t l = 0; l < x.lanes; ++l) {
        const Entry *here = sorted.data() + start[l];
        const size_t n = start[l + 1] - start[l];
        for (size_t a = 0; a < n;) {
          const size_t b = group_end(here, a, n);
          const LanePattern p = here[a].p;
          const auto var = resolve(here + a, b - a);
          a = b;
          if (!var) continue;
          if (x.contractible) {
            contract(*var, p, false, uint32_t(x.slot + l), 0);
            continue;
          }
          for (uint32_t q = st[l]; q < st[l + 1]; ++q) {
            const LaneTerm &term = t.terms[q];
            if (term.kind() == kConst || term.kind() == kOne) continue;
            // Through rotl(src, rot) & mask: s' = s + rot, mask' =
            // rotr(mask & term mask, rot).
            const LanePattern q2{uint8_t((p.s + term.rot()) % 64),
                                 rotr64(p.mask & term.mask, term.rot())};
            if (q2.mask == 0) continue;
            if (term.kind() == kNode) {
              at[term.src()].push_back({uint32_t(term.lane), {q2, *var}});
            } else {
              leaf_at.push_back({keys.rank[q], {q2, *var}});
            }
          }
        }
        if (!x.contractible) continue;
        // Whole words onward: the slot's chunks to each source.
        for (uint32_t q = st[l]; q < st[l + 1]; ++q) {
          const LaneTerm &term = t.terms[q];
          if (term.kind() == kConst || term.kind() == kOne) continue;
          uint8_t cm = 0;
          check(whole_words(term, cm), "a contractible node's term");
          Step s;
          s.kind = term.kind() == kNode ? Step::kChunk : Step::kOut;
          s.a = uint32_t(x.slot + l);
          s.b = term.kind() == kNode
                    ? uint32_t(t.ir[term.src()].slot + size_t(term.lane))
                    : term.src();
          s.lane = term.lane;
          s.shift = uint8_t(term.rot() / W);
          s.chunk_mask = cm;
          t.steps.push_back(s);
        }
      }
    }
    // The leaf targets in (leaf, lane) order, each its patterns in order.
    by_lane(leaf_at, keys.keys.size());
    for (size_t k = 0; k < keys.keys.size(); ++k) {
      const Entry *here = sorted.data() + start[k];
      const size_t n = start[k + 1] - start[k];
      for (size_t a = 0; a < n;) {
        const size_t b = group_end(here, a, n);
        const auto var = resolve(here + a, b - a);
        if (var)
          contract(*var, here[a].p, true, keys.keys[k].first,
                   keys.keys[k].second);
        a = b;
      }
    }
  }

  // The blocks of T's leaf targets, each (leaf, lane) once in the order the
  // steps first write it, with the chunks its steps write. PATS numbers the
  // patterns; KEYS are T's leaf keys, among which the targets are.
  // Each kContract's leaves (LEAVES, from adjoint_steps) then blocks go to
  // the step pool, and each kOut's block to its PATTERN field; the
  // program's arrays then take their exact sizes.
  void leaf_blocks(Template &t, const LocalPatterns &pats,
                   const LeafKeys &keys,
                   std::vector<PendingLeaf> &leaves) const {
    constexpr uint64_t kFull = W == 64 ? ~uint64_t(0) : (uint64_t(1) << W) - 1;
    std::vector<uint32_t> id(keys.keys.size(), UINT32_MAX);
    auto block = [&](uint32_t leaf, int64_t lane, uint8_t chunks) {
      uint32_t &b = id[keys.at(leaf, lane)];
      if (b == UINT32_MAX) {
        b = uint32_t(t.blocks.size());
        t.blocks.push_back({leaf, int32_t(lane), 0});
      }
      t.blocks[b].chunk_mask |= chunks;
      return b;
    };
    // The pending leaves by step, each step's in the order they came (a
    // stable counting sort).
    std::vector<uint32_t> from(t.steps.size() + 1, 0);
    for (const PendingLeaf &x : leaves) ++from[x.step + 1];
    for (size_t i = 0; i < t.steps.size(); ++i) from[i + 1] += from[i];
    std::vector<Step::Leaf> by_step(leaves.size());
    {
      std::vector<uint32_t> next(from.begin(), from.end() - 1);
      for (const PendingLeaf &x : leaves) by_step[next[x.step]++] = x.leaf;
    }
    std::vector<PendingLeaf>().swap(leaves);
    for (size_t si = 0; si < t.steps.size(); ++si) {
      Step &s = t.steps[si];
      uint8_t chunks = 0;
      if (s.kind == Step::kContract) {
        const uint64_t mask = pats.list[s.pattern].mask;
        for (size_t c = 0; c < kChunks; ++c)
          if (((mask >> (W * c)) & kFull) != 0) chunks |= uint8_t(1) << c;
        check(from[si + 1] - from[si] == s.nleaves(), "a step's leaves");
        check(t.step_pool.size() + 3 * s.nleaves() + 1 <= UINT32_MAX,
              "bit view map: a template's step pool in 32 bits");
        s.aux = uint32_t(t.step_pool.size());
        for (uint32_t i = from[si]; i < from[si + 1]; ++i) {
          t.step_pool.push_back(by_step[i].b);
          t.step_pool.push_back(uint32_t(by_step[i].lane));
        }
        if (s.to_leaf()) t.step_pool.push_back(block(s.b, s.lane, chunks));
        for (uint32_t i = from[si]; i < from[si + 1]; ++i)
          t.step_pool.push_back(block(by_step[i].b, by_step[i].lane, chunks));
      } else if (s.kind == Step::kOut) {
        for (size_t c = 0; c < kChunks; ++c)
          if ((s.chunk_mask >> c) & 1)
            chunks |= uint8_t(1) << ((c + kChunks - s.shift) % kChunks);
        s.pattern = block(s.b, s.lane, chunks);
      }
    }
    t.steps.shrink_to_fit();
    t.step_pool.shrink_to_fit();
    t.blocks.shrink_to_fit();
  }

  // T's steps run symbolically. Every var is a sum of root vars (operand
  // j's lane l weight u_j eq(lane0 + l), var j lanes + l); every product
  // of a contraction is a var times a pattern's chunk; the chunk steps only
  // route products. So each chunk of a block is a sum of terms (root var,
  // pattern, source chunk), pairs cancelling in characteristic 2. A
  // block's terms group by their root's lane l into one table per (block,
  // l), which takes u_j in once per proof: per instance, one product of
  // eq(lane0 + l) per (block, l, chunk). Tables of the same terms are one.
  // Also T's product counts per instance, the steps' and the folded
  // entries', and the tables' per proof.
  void fold_steps(Template &t, const LocalPatterns &pats) const {
    using FoldTerm = typename Template::FoldTerm;
    constexpr uint64_t kFull = W == 64 ? ~uint64_t(0) : (uint64_t(1) << W) - 1;
    const size_t nroot = K_ * t.lanes;
    // X sorted, each value kept once if it appears an odd number of times.
    auto cancel = [](auto &x) {
      std::sort(x.begin(), x.end());
      size_t n = 0;
      for (size_t a = 0; a < x.size();) {
        size_t b = a;
        while (b < x.size() && x[b] == x[a]) ++b;
        if ((b - a) % 2 == 1) x[n++] = x[a];
        a = b;
      }
      x.resize(n);
    };
    // The root vars of each var.
    std::vector<std::vector<uint32_t>> roots(t.vars);
    for (size_t v = 0; v < nroot; ++v) roots[v] = {uint32_t(v)};
    // A routed product: root var R times chunk C of pattern P.
    struct Prod {
      uint32_t r, p;
      uint8_t c;
    };
    // A product reaching chunk C_OUT of block BLOCK.
    struct BlockProd {
      uint32_t block;
      uint8_t c_out;
      Prod pr;
    };
    std::vector<std::vector<Prod>> slot(t.slots * kChunks);
    std::vector<BlockProd> blk;
    t.step_products = nroot;
    for (const Step &s : t.steps) {
      switch (s.kind) {
        case Step::kSum: {
          std::vector<uint32_t> x;
          for (uint32_t v : t.list(s))
            x.insert(x.end(), roots[v].begin(), roots[v].end());
          cancel(x);
          roots[s.a] = std::move(x);
          break;
        }
        case Step::kContract: {
          const uint64_t mask = pats.list[s.pattern].mask;
          for (size_t c = 0; c < kChunks; ++c) {
            if (((mask >> (W * c)) & kFull) == 0) continue;
            ++t.step_products;
            for (uint32_t r : roots[s.a]) {
              const Prod pr{r, s.pattern, uint8_t(c)};
              if (!s.to_leaf()) slot[s.b * kChunks + c].push_back(pr);
              for (uint32_t b : t.blocks_of(s))
                blk.push_back({b, uint8_t(c), pr});
            }
          }
          break;
        }
        case Step::kChunk:
        case Step::kOut:
          for (size_t c = 0; c < kChunks; ++c) {
            if (((s.chunk_mask >> c) & 1) == 0) continue;
            const size_t c2 = (c + kChunks - s.shift) % kChunks;
            const std::vector<Prod> &src = slot[s.a * kChunks + c];
            if (s.kind == Step::kOut) {
              for (const Prod &pr : src)
                blk.push_back({s.pattern, uint8_t(c2), pr});
              continue;
            }
            std::vector<Prod> &dst = slot[s.b * kChunks + c2];
            if (&dst == &src) {
              // The target is the source: its products twice.
              const size_t n = src.size();
              dst.reserve(2 * n);
              for (size_t i = 0; i < n; ++i) dst.push_back(dst[i]);
            } else {
              dst.insert(dst.end(), src.begin(), src.end());
            }
          }
          break;
      }
    }
    // Per (block, root lane), in that order: its terms, sorted, pairs
    // cancelled. The products go to their blocks in order (a counting
    // sort), then each block's sort by (lane, term).
    struct Keyed {
      int64_t lane;
      FoldTerm x;
    };
    std::vector<size_t> at(t.blocks.size() + 1, 0);
    for (const BlockProd &b : blk) ++at[b.block + 1];
    for (size_t b = 0; b < t.blocks.size(); ++b) at[b + 1] += at[b];
    std::vector<Keyed> keyed(blk.size());
    {
      std::vector<size_t> next(at.begin(), at.end() - 1);
      for (const BlockProd &b : blk)
        keyed[next[b.block]++] = {int64_t(b.pr.r % t.lanes),
                                  {uint32_t(b.pr.r / t.lanes), b.pr.p, b.pr.c,
                                   b.c_out}};
    }
    std::vector<BlockProd>().swap(blk);
    // The tables, each found by its terms' hash.
    std::unordered_multimap<uint64_t, uint32_t> table_of;
    auto table_id = [&](std::vector<FoldTerm> &terms) {
      uint64_t h = terms.size();
      for (const FoldTerm &x : terms) {
        const uint64_t w = (uint64_t(x.j) << 40) ^ (uint64_t(x.pattern) << 16) ^
                           (uint64_t(x.c_src) << 8) ^ x.c_out;
        h = (h ^ w) * 0x100000001b3ULL;
        h ^= h >> 29;
      }
      const auto range = table_of.equal_range(h);
      for (auto it = range.first; it != range.second; ++it)
        if (t.fold_tables[it->second] == terms) return it->second;
      const uint32_t id = uint32_t(t.fold_tables.size());
      table_of.emplace(h, id);
      t.fold_tables.push_back(terms);
      return id;
    };
    t.fold.clear();
    t.fold_tables.clear();
    std::vector<FoldTerm> terms;
    for (size_t b = 0; b < t.blocks.size(); ++b) {
      Keyed *k0 = keyed.data() + at[b], *k1 = keyed.data() + at[b + 1];
      std::sort(k0, k1, [](const Keyed &x, const Keyed &y) {
        return x.lane != y.lane ? x.lane < y.lane : x.x < y.x;
      });
      for (Keyed *a = k0; a < k1;) {
        Keyed *e = a;
        terms.clear();
        while (e < k1 && e->lane == a->lane) {
          Keyed *f = e;
          while (f < k1 && f->lane == a->lane && f->x == e->x) ++f;
          if ((f - e) % 2 == 1) terms.push_back(e->x);
          e = f;
        }
        if (!terms.empty()) {
          uint8_t chunks = 0;
          for (const FoldTerm &x : terms) chunks |= uint8_t(1) << x.c_out;
          t.fold.push_back(
              {uint32_t(b), table_id(terms), int32_t(a->lane), chunks});
        }
        a = e;
      }
    }
    t.fold_products = t.lanes;
    for (const auto &x : t.fold)
      t.fold_products += size_t(__builtin_popcount(x.chunks));
    t.table_products = 0;
    for (const auto &x : t.fold_tables) t.table_products += x.size();
    t.fold.shrink_to_fit();
    t.fold_tables.shrink_to_fit();
  }
  // Whether T's instances take the folded products: when, over a proof,
  // they cost fewer products than the steps, the tables included (or as
  // a test sets, test_switches.h).
  // A loaded template holds one form, the one this rule chose when the map
  // was built: a test that sets the other path compiles its system (a
  // loaded map refuses it).
  bool folded(const Template &t) const {
    if constexpr (!kCounting) {
      const AdjointPath p = test_switches().adjoint_path;
      if (t.form != Template::kBoth) {
        check(!(p == AdjointPath::kSteps && t.form == Template::kFolded) &&
                  !(p == AdjointPath::kFolded && t.form == Template::kSteps),
              "bit view map: a loaded template holds one adjoint form; a test "
              "that sets the other compiles its system");
        return t.form == Template::kFolded;
      }
      if (p == AdjointPath::kSteps) return false;
      if (p == AdjointPath::kFolded) return true;
    }
    return fold_rule(t);
  }
  // The rule itself: whether the folded products cost fewer than the
  // steps', over a proof, the tables included.
  static bool fold_rule(const Template &t) {
    if (t.form != Template::kBoth) return t.form == Template::kFolded;
    const size_t n = t.uses[0] + t.uses[1];
    const size_t shifts = size_t(t.uses[0] > 0) + size_t(t.uses[1] > 0);
    return n * t.fold_products + shifts * t.table_products <
           n * t.step_products;
  }
  // A block over a row's members: member k's words start at FIRST + k
  // STEP, and those of the members [BEGIN, END) in the words a chunk of
  // the adjoint owns.
  struct BlockMembers {
    int64_t first = 0, step = 0;
    size_t begin = 0, end = 0;
  };
  BlockMembers block_members(const Block &b, const Row &in, size_t wb,
                             size_t we) const {
    if (in.word0[b.leaf] == kPublicWord) return {};
    BlockMembers x;
    x.first = in.word0[b.leaf] + int64_t(b.lane) * int64_t(kChunks);
    x.step = in.step[b.leaf] * int64_t(kChunks);
    const int64_t n = int64_t(in.count), lo = int64_t(wb), hi = int64_t(we);
    const int64_t last = x.first + (n - 1) * x.step;
    if (std::min(x.first, last) >= lo && std::max(x.first, last) < hi) {
      x.end = in.count;
      return x;
    }
    if (std::max(x.first, last) < lo || std::min(x.first, last) >= hi)
      return x;
    // The least k at or past word W along the steps (STEP is not 0 here).
    auto past = [&](int64_t dist, int64_t step) {
      return dist <= 0 ? int64_t(0) : (dist + step - 1) / step;
    };
    const int64_t b0 = x.step > 0 ? past(lo - x.first, x.step)
                                  : past(x.first - hi + 1, -x.step);
    const int64_t e0 = x.step > 0 ? past(hi - x.first, x.step)
                                  : past(x.first - lo + 1, -x.step);
    x.begin = size_t(std::min(b0, n));
    x.end = size_t(std::min(e0, n));
    return x;
  }
  // The words [LO, HI] in which a leaf of a run starts its blocks (none
  // when LO > HI).
  struct Hull {
    int64_t lo = 1, hi = 0;
    bool meets(size_t wb, size_t we) const {
      return lo <= hi && lo < int64_t(we) && hi >= int64_t(wb);
    }
  };
  // Per leaf entry, its hull over the run's members: where the run moves
  // the leaf's table, all words from the first table to the last.
  std::vector<Hull> leaf_hulls() const {
    std::vector<Hull> out(leaves_.size());
    for (const Instance &in : insts_) {
      const LeafLanes &ll = tmpl_lanes_[in.tmpl];
      for (size_t q = 0; q < tmpls_[in.tmpl].leaves.size(); ++q) {
        const InstanceLeaf &l = leaves_[in.leaf + q];
        if (spaces_[l.space].kind != BatchSpace::kTable ||
            ll.first[q] > ll.last[q])
          continue;
        int64_t lo = l.base + ll.first[q], hi = l.base + ll.last[q];
        int64_t s0 = l.space, s1 = l.space;
        for (size_t d = 0; d < Instance::kDims; ++d) {
          const int64_t r = int64_t(in.count[d] - 1) * l.base_step[d];
          (r < 0 ? lo : hi) += r;
          if (d == 0) continue;
          const int64_t m = int64_t(in.count[d] - 1) * l.space_step[d - 1];
          (m < 0 ? s0 : s1) += m;
        }
        Hull &x = out[in.leaf + q];
        const int64_t w0 = int64_t(space_word0_[size_t(s0)]);
        if (s0 == s1)
          x = {w0 + lo * int64_t(kChunks), w0 + hi * int64_t(kChunks)};
        else
          x = {w0, int64_t(space_word_end_[size_t(s1)]) - 1};
      }
    }
    return out;
  }
  // Whether row J of run IN starts a block in the words [WB, WE).
  bool row_meets(const Instance &in, size_t j, size_t wb, size_t we) const {
    const LeafLanes &ll = tmpl_lanes_[in.tmpl];
    const int64_t i1 = int64_t(j % in.count[1]), i2 = int64_t(j / in.count[1]);
    const InstanceLeaf *l = leaves_.data() + in.leaf;
    for (size_t q = 0; q < ll.first.size(); ++q, ++l) {
      const size_t sp = size_t(int64_t(l->space) + i1 * l->space_step[0] +
                               i2 * l->space_step[1]);
      if (spaces_[sp].kind != BatchSpace::kTable || ll.first[q] > ll.last[q])
        continue;
      const int64_t base =
          int64_t(l->base) + i1 * l->base_step[1] + i2 * l->base_step[2];
      const int64_t r = int64_t(in.count[0] - 1) * l->base_step[0];
      const int64_t w0 = int64_t(space_word0_[sp]);
      const int64_t lo = base + ll.first[q] + std::min<int64_t>(r, 0);
      const int64_t hi = base + ll.last[q] + std::max<int64_t>(r, 0);
      const Hull x{w0 + lo * int64_t(kChunks), w0 + hi * int64_t(kChunks)};
      if (x.meets(wb, we)) return true;
    }
    return false;
  }
  // The forms' words cut into NC ranges of about equal work, CUT[c] ..
  // CUT[c + 1]: a leaf's work is its blocks' (or its share of the steps)
  // times the members, spread evenly over its hull (public shape only).
  std::vector<size_t> word_cuts(size_t nc, const std::vector<uint8_t> &use_fold,
                                const std::vector<Hull> &hulls) const {
    constexpr size_t kBuckets = 4096;
    const size_t bw = std::max<size_t>(1, (words_ + kBuckets - 1) / kBuckets);
    std::vector<double> work((words_ + bw - 1) / bw + 1, 0.0);
    std::vector<size_t> blocks;
    for (const Instance &in : insts_) {
      const Template &t = tmpls_[in.tmpl];
      const size_t nq = t.leaves.size();
      blocks.assign(nq, 0);
      for (const Block &b : t.blocks) ++blocks[b.leaf];
      const double each =
          use_fold[in.tmpl] ? 1.0 : double(t.steps.size()) / double(nq);
      for (size_t q = 0; q < nq; ++q) {
        const Hull &x = hulls[in.leaf + q];
        if (x.lo > x.hi) continue;
        const size_t b0 = size_t(x.lo) / bw, b1 = size_t(x.hi) / bw;
        const double w = double(in.members()) * (each + double(blocks[q])) /
                         double(b1 - b0 + 1);
        work[b0] += w;
        work[b1 + 1] -= w;
      }
    }
    double total = 0, at = 0;
    for (double &x : work) total += (at += x), x = at;
    std::vector<size_t> cut(nc + 1, words_);
    cut[0] = 0;
    size_t c = 1;
    at = 0;
    for (size_t b = 0; b < work.size() && c < nc; ++b) {
      at += work[b];
      while (c < nc && at >= total * double(c) / double(nc))
        cut[c++] = std::min(words_, (b + 1) * bw);
    }
    return cut;
  }
  // T's folded products for the members KA .. KA + KN of a row into the
  // forms A [NT][STRIDE], each block's (AT) for its own members: from its
  // shift's tables TAB and the members' EQ [lanes][KN][NT]. BUF: a buffer.
  template <size_t NT>
  void run_fold(const Template &t, const std::vector<Elt> &tab, const Elt *eq,
                size_t ka, size_t kn, const std::vector<BlockMembers> &at,
                std::vector<Elt> &buf, Elt *a, size_t stride) const {
    const F &f = f_;
    using Tw = TwistOps<F, NT>;
    constexpr size_t kB = kChunks * NT;
    if (NT > 1 && buf.size() < kn * kB) buf.resize(kn * kB);
    for (size_t q = 0; q < t.fold.size();) {
      const uint32_t b = t.fold[q].block;
      const size_t q0 = q;
      while (q < t.fold.size() && t.fold[q].block == b) ++q;
      const size_t k0 = std::max(at[b].begin, ka);
      const size_t k1 = std::min(at[b].end, ka + kn);
      if (k0 >= k1) continue;
      auto column = [&](size_t k) {
        return size_t(at[b].first + int64_t(k) * at[b].step);
      };
      uint8_t set = 0;
      for (size_t e = q0; e < q; ++e) {
        const auto &x = t.fold[e];
        const Elt *w = eq + size_t(x.src) * kn * NT;
        for (size_t c = 0; c < kChunks; ++c) {
          if (((x.chunks >> c) & 1) == 0) continue;
          const Elt *tb = &tab[(size_t(x.table) * kChunks + c) * NT];
          if constexpr (NT == 1) {
            const Elt tv = tb[0];
            for (size_t k = k0; k < k1; ++k)
              f.add(a[column(k) + c], f.mulf(w[k - ka], tv));
          } else if ((set >> c) & 1) {
            std::array<Elt, NT> pr;
            for (size_t k = k0; k < k1; ++k) {
              Tw::mul(f, pr.data(), w + (k - ka) * NT, tb);
              Tw::add(f, &buf[(k - k0) * kB + c * NT], pr.data());
            }
          } else {
            for (size_t k = k0; k < k1; ++k)
              Tw::mul(f, &buf[(k - k0) * kB + c * NT], w + (k - ka) * NT, tb);
          }
        }
        set |= x.chunks;
      }
      if constexpr (NT > 1)
        for (size_t v = 0; v < NT; v += 4)
          for (size_t k = k0; k < k1; ++k)
            add_block<NT>(set, &buf[(k - k0) * kB], v, a + column(k), stride);
    }
  }
  // Twists V .. V + 3 of the chunks CHUNKS of block X [kChunks][NT] into
  // the forms A [NT][STRIDE] at the block's column.
  template <size_t NT>
  void add_block(uint8_t chunks, const Elt *x, size_t v, Elt *a,
                 size_t stride) const {
    if (kChunks == 4 && chunks == 0xF) {
      Twists<F, NT>::add_words4(f_, a, stride, x, v);
      return;
    }
    for (size_t k = v; k < v + 4; ++k)
      for (size_t c = 0; c < kChunks; ++c)
        if ((chunks >> c) & 1) f_.add(a[k * stride + c], x[c * NT + k]);
  }

  static constexpr int64_t kPublicWord = INT64_MIN;
  // The runs' members, numbered run by run, i0 fastest and i2 slowest.
  size_t members() const { return size_t(vfirst_.back()); }
  size_t instance_of(size_t v) const {
    return size_t(std::upper_bound(vfirst_.begin(), vfirst_.end(),
                                   uint64_t(v)) -
                  vfirst_.begin()) -
           1;
  }
  // A row's members per tile of the inner loops.
  static constexpr size_t kTile = 64;
  // The members B .. E, a row at a time: FN(row, first member, end member
  // of the row).
  template <class Fn>
  void for_rows(size_t b, size_t e, Fn &&fn) const {
    if (b >= e) return;
    Row row;
    size_t i = instance_of(b);
    for (size_t v = b; v < e; ++i) {
      const size_t n0 = insts_[i].count[0];
      const size_t end = std::min<size_t>(vfirst_[i + 1], e) - vfirst_[i];
      for (size_t k = v - vfirst_[i]; k < end;) {
        const size_t k0 = k % n0, k1 = std::min(n0, k0 + (end - k));
        load_row(i, k / n0, row);
        fn(row, k0, k1);
        k += k1 - k0;
      }
      v = size_t(vfirst_[i]) + end;
    }
  }
  // Row J of run I: its members (0 .. count[0], j mod count[1],
  // j div count[1]).
  void load_row(size_t i, size_t j, Row &row) const {
    const Instance &in = insts_[i];
    const size_t i1 = j % in.count[1], i2 = j / in.count[1];
    row.tmpl = in.tmpl;
    row.konst = in.konst;
    row.shift = in.shift;
    row.run = i;
    row.at = j * in.count[0];
    row.count = in.count[0];
    row.lane0 = size_t(in.lane0) + i1 * in.lane_step[1] + i2 * in.lane_step[2];
    row.lane_step = in.lane_step[0];
    const size_t nq = tmpls_[in.tmpl].leaves.size();
    row.space.resize(nq);
    row.base.resize(nq);
    row.step.resize(nq);
    row.word0.resize(nq);
    row.word_end.resize(nq);
    const InstanceLeaf *l = leaves_.data() + in.leaf;
    for (size_t q = 0; q < nq; ++q, ++l) {
      const uint32_t sp = uint32_t(int64_t(l->space) +
                                   int64_t(i1) * l->space_step[0] +
                                   int64_t(i2) * l->space_step[1]);
      const int64_t base = int64_t(l->base) + int64_t(i1) * l->base_step[1] +
                           int64_t(i2) * l->base_step[2];
      row.space[q] = sp;
      row.base[q] = base;
      row.step[q] = l->base_step[0];
      const bool table = spaces_[sp].kind == BatchSpace::kTable;
      row.word0[q] = table ? int64_t(space_word0_[sp]) + base * int64_t(kChunks)
                           : kPublicWord;
      row.word_end[q] = space_word_end_[sp];
    }
  }
  // What the runs' readers use beside the records: each run's first member,
  // the patterns each shift's d table needs, the templates' uses, and the
  // constant sets' operand lanes. False when a member leaves the map's
  // lanes or a leaf its tables (run_fits).
  // STORED_LANES: the constant sets' operand lanes were loaded with the map
  // (save), each checked here to fit, not run forward again.
  bool derive(bool stored_lanes = false) {
    vfirst_.reserve(insts_.size() + 1);
    if (stored_lanes) {
      if (klanes_at_.size() != sets_.size()) return false;
    } else {
      klanes_at_.assign(sets_.size(), kNoLanes);
    }
    Row row;
    for (size_t i = 0; i < insts_.size(); ++i) {
      const Instance &in = insts_[i];
      if (!run_fits(in)) return false;
      Template &tp = tmpls_[in.tmpl];
      const size_t sh = in.shift == 0 ? 0 : 1;
      auto &used = pattern_used_[sh];
      if (tp.uses[sh] == 0)
        for (uint32_t q : tp.patterns) {
          if (used.size() <= q) used.resize(q + 1, false);
          used[q] = true;
        }
      tp.uses[sh] += in.members();
      vfirst_.push_back(vfirst_.back() + in.members());
      if (sh == 0) shifted_ = size_t(vfirst_.back());
      if (stored_lanes) {
        const uint64_t at = klanes_at_[in.konst];
        if (!tp.reads_public &&
            (at == kNoLanes || at > konst_lanes_.size() ||
             konst_lanes_.size() - at < uint64_t(K_) * tp.lanes))
          return false;
      } else if (!tp.reads_public && klanes_at_[in.konst] == kNoLanes) {
        klanes_at_[in.konst] = konst_lanes_.size();
        load_row(i, 0, row);
        const std::vector<uint64_t> kl =
            forward(row, nullptr, nullptr, /*leaves=*/false);
        konst_lanes_.insert(konst_lanes_.end(), kl.begin(), kl.end());
      }
    }
    return true;
  }
  // Whether every member of IN lies on the map's lanes, every leaf in one
  // of its spaces, all of them tables or all public, and every word its
  // adjoint steps write within the leaf's table. A coordinate that moves
  // by fixed steps takes its extremes at corners of the box of members:
  // the sum of its negative reaches, and of its positive ones. A table's
  // bounds are its own, so where the dimensions i1, i2 move the space, each
  // space is checked with the corners of the other dimensions.
  bool run_fits(const Instance &in) const {
    using I = __int128;
    const Template &tp = tmpls_[in.tmpl];
    const LeafLanes &ll = tmpl_lanes_[in.tmpl];
    I members = 1, lane = I(in.lane0) + tp.lanes;
    for (size_t d = 0; d < Instance::kDims; ++d) {
      if (in.count[d] == 0 || (in.count[d] == 1 && in.lane_step[d] != 0))
        return false;
      members *= in.count[d];
      lane += I(in.count[d] - 1) * in.lane_step[d];
    }
    if (lane > I(lanes_) || members > I(lanes_)) return false;
    for (size_t q = 0; q < tp.leaves.size(); ++q) {
      const InstanceLeaf &l = leaves_[in.leaf + q];
      uint32_t n[Instance::kDims - 1] = {1, 1};
      I lo = l.base, hi = l.base;
      auto reach = [&](size_t d) {
        const I r = I(in.count[d] - 1) * l.base_step[d];
        (r < 0 ? lo : hi) += r;
      };
      for (size_t d = 0; d < Instance::kDims; ++d) {
        if (in.count[d] == 1 && l.base_step[d] != 0) return false;
        if (d > 0 && l.space_step[d - 1] != 0) {
          if (in.count[d] == 1) return false;
          n[d - 1] = in.count[d];
        } else {
          reach(d);
        }
      }
      if (l.space >= spaces_.size()) return false;
      const auto kind = spaces_[l.space].kind;
      for (uint32_t i2 = 0; i2 < n[1]; ++i2)
        for (uint32_t i1 = 0; i1 < n[0]; ++i1) {
          const int64_t sp = int64_t(l.space) + int64_t(i1) * l.space_step[0] +
                             int64_t(i2) * l.space_step[1];
          if (sp < 0 || size_t(sp) >= spaces_.size() ||
              spaces_[size_t(sp)].kind != kind)
            return false;
          if (kind != BatchSpace::kTable || ll.first[q] > ll.last[q]) continue;
          const I move = I(n[0] > 1 ? int64_t(i1) * l.base_step[1] : 0) +
                         I(n[1] > 1 ? int64_t(i2) * l.base_step[2] : 0);
          const size_t s = size_t(sp);
          if (lo + move + ll.first[q] < 0 ||
              (hi + move) * I(kChunks) + ll.word_end[q] >
                  I(space_word_end_[s] - space_word0_[s]))
            return false;
        }
    }
    return true;
  }
  // PARTS with consecutive runs joined: runs of one template, shift and
  // constants, in PARTS' order, of equal dimensions and one fixed step from
  // each to the next, become one run with one more dimension, while the
  // dimensions and those that move the tables fit a record.
  static void join(std::vector<RunParts> &parts) {
    using Dim = RunParts::Dim;
    std::vector<uint32_t> order(parts.size());
    for (size_t i = 0; i < order.size(); ++i) order[i] = uint32_t(i);
    auto key = [&](uint32_t i) {
      return std::make_tuple(parts[i].tmpl, parts[i].shift, parts[i].konst);
    };
    std::stable_sort(order.begin(), order.end(),
                     [&](uint32_t a, uint32_t b) { return key(a) < key(b); });
    // The step from run A to run B, none when they do not join.
    auto step = [&](uint32_t a, uint32_t b) -> std::optional<Dim> {
      const RunParts &x = parts[a], &y = parts[b];
      if (key(a) != key(b) || x.dims != y.dims || y.lane0 < x.lane0 ||
          y.lane0 - x.lane0 > UINT32_MAX)
        return std::nullopt;
      Dim d;
      d.lane_step = uint32_t(y.lane0 - x.lane0);
      for (size_t q = 0; q < x.space.size(); ++q) {
        const int64_t db = int64_t(y.base[q]) - x.base[q];
        const int64_t ds = int64_t(y.space[q]) - x.space[q];
        if (db < INT32_MIN || db > INT32_MAX || ds < INT32_MIN ||
            ds > INT32_MAX)
          return std::nullopt;
        d.base_step.push_back(int32_t(db));
        d.space_step.push_back(int32_t(ds));
      }
      return d;
    };
    auto room = [](const RunParts &x, const Dim &d) {
      size_t moving = d.moves_space() ? 1 : 0;
      for (const Dim &y : x.dims) moving += y.moves_space() ? 1 : 0;
      return x.dims.size() < Instance::kDims && moving < Instance::kDims;
    };
    std::vector<RunParts> out;
    for (size_t i = 0; i < order.size();) {
      size_t e = i + 1;
      std::optional<Dim> d;
      if (e < order.size()) d = step(order[i], order[e]);
      if (d && room(parts[order[i]], *d)) {
        do {
          ++e;
        } while (e < order.size() && step(order[e - 1], order[e]) == d);
        d->count = uint32_t(e - i);
        parts[order[i]].dims.push_back(std::move(*d));
      }
      out.push_back(std::move(parts[order[i]]));
      i = e;
    }
    parts = std::move(out);
  }
  // The constant set of template TMPL's instances with constants KONST.
  uint32_t constant_set(uint32_t tmpl,
                        std::vector<std::vector<uint64_t>> konst) {
    check(konst.size() == tmpls_[tmpl].konst.size() &&
              konst_at_.size() + konst.size() <= UINT32_MAX,
          "bit view map: an instance's constants");
    auto [it, fresh] = set_of_.try_emplace(
        std::make_pair(tmpl, std::move(konst)), uint32_t(sets_.size()));
    if (fresh) {
      sets_.push_back({tmpl, uint32_t(konst_at_.size() - 1)});
      for (const auto &c : it->first.second) {
        konst_.insert(konst_.end(), c.begin(), c.end());
        konst_at_.push_back(konst_.size());
      }
    }
    return it->second;
  }
  // Constant source C's lanes: [first, end).
  std::pair<const uint64_t *, const uint64_t *> konst_of(const Row &in,
                                                         size_t c) const {
    const uint64_t *k = konst_.data();
    const size_t at = sets_[in.konst].konst + c;
    return {k + konst_at_[at], k + konst_at_[at + 1]};
  }
  // The operand lanes' constant parts ([K][lanes]) of a row that reads no
  // public value.
  const uint64_t *konst_lanes_of(const Row &in) const {
    return konst_lanes_.data() + klanes_at_[in.konst];
  }

  // The lanes each leaf source of T's adjoint writes: its blocks, one per
  // (leaf, lane) a step writes (leaf_blocks), in either form.
  static LeafLanes out_lanes(const Template &t) {
    LeafLanes out;
    out.first.assign(t.leaves.size(), INT64_MAX);
    out.last.assign(t.leaves.size(), INT64_MIN);
    out.word_end.assign(t.leaves.size(), INT64_MIN);
    for (const Block &b : t.blocks) {
      out.first[b.leaf] = std::min<int64_t>(out.first[b.leaf], b.lane);
      out.last[b.leaf] = std::max<int64_t>(out.last[b.leaf], b.lane);
      if (b.chunk_mask != 0)
        out.word_end[b.leaf] = std::max<int64_t>(
            out.word_end[b.leaf], int64_t(b.lane) * int64_t(kChunks) +
                                      std::bit_width(b.chunk_mask));
    }
    return out;
  }
  // The steps of T for KN members side by side, every weight NT elements
  // wide (one per twist k): member m's VAR [vars][NT] at VAR + m VS, SLOT
  // [slots][chunks][NT] at SLOT + m SS and blocks [blocks][chunks][NT] at
  // LOC + m LS (flush adds them to the forms); D [patterns][chunks][NT].
  // Each step is decoded once for the KN members. KN1 is KN as a constant
  // where it is 1 (most steps rows of some maps), else 0: the member loops
  // then cost nothing.
  template <size_t NT, size_t KN1>
  void run_steps(const Template &t, const std::vector<Elt> &d, Elt *var,
                 size_t vs, Elt *slot, size_t ss, Elt *loc, size_t ls,
                 size_t members) const {
    const size_t kn = KN1 != 0 ? KN1 : members;
    const F &f = f_;
    using Tw = TwistOps<F, NT>;
    constexpr uint64_t kFull = W == 64 ? ~uint64_t(0) : (uint64_t(1) << W) - 1;
    for (const Step &s : t.steps) {
      switch (s.kind) {
        case Step::kSum: {
          const auto list = t.list(s);
          for (size_t m = 0; m < kn; ++m) {
            Elt *vm = var + m * vs;
            Elt *v = &vm[size_t(s.a) * NT];
            const Elt *x0 = &vm[size_t(list[0]) * NT];
            for (size_t k = 0; k < NT; ++k) v[k] = x0[k];
            for (size_t i = 1; i < list.size(); ++i)
              Tw::add(f, v, &vm[size_t(list[i]) * NT]);
          }
          break;
        }
        case Step::kContract: {
          // The step's fields and D's address are read once: the products
          // are stored through pointers the compiler cannot tell apart from
          // them.
          const uint64_t mask = patterns_[s.pattern].mask;
          const auto blocks = t.blocks_of(s);
          const Elt *const x = var + size_t(s.a) * NT;
          const Elt *const dp = d.data() + size_t(s.pattern) * kChunks * NT;
          Elt *const sb =
              s.to_leaf() ? nullptr : slot + size_t(s.b) * kChunks * NT;
          std::array<Elt, NT> prod;
          for (size_t c = 0; c < kChunks; ++c) {
            if (((mask >> (W * c)) & kFull) == 0) continue;
            for (size_t m = 0; m < kn; ++m) {
              Tw::mul(f, prod.data(), x + m * vs, dp + c * NT);
              if (sb != nullptr) Tw::add(f, sb + m * ss + c * NT, prod.data());
              // Most steps have one block: the first is added outside the
              // loop over the others.
              Elt *const lm = loc + m * ls + c * NT;
              if (blocks.size() == 0) continue;
              Tw::add(f, lm + size_t(blocks[0]) * kChunks * NT, prod.data());
              for (size_t i = 1; i < blocks.size(); ++i)
                Tw::add(f, lm + size_t(blocks[i]) * kChunks * NT, prod.data());
            }
          }
          break;
        }
        case Step::kChunk:
        case Step::kOut: {
          for (size_t c = 0; c < kChunks; ++c) {
            if (((s.chunk_mask >> c) & 1) == 0) continue;
            const size_t c2 = (c + kChunks - s.shift) % kChunks;
            const size_t xi = (size_t(s.a) * kChunks + c) * NT;
            const size_t oi = s.kind == Step::kChunk
                                  ? (size_t(s.b) * kChunks + c2) * NT
                                  : (size_t(s.pattern) * kChunks + c2) * NT;
            for (size_t m = 0; m < kn; ++m) {
              const Elt *x = slot + m * ss + xi;
              Elt *o = s.kind == Step::kChunk ? slot + m * ss + oi
                                              : loc + m * ls + oi;
              Tw::add(f, o, x);
            }
          }
          break;
        }
      }
    }
  }

  // The forms' first word of each of T's blocks for a row's first member,
  // into FIRST (SIZE_MAX: a public space).
  void place(const Template &t, const Row &in,
             std::vector<size_t> &first) const {
    const size_t nb = t.blocks.size();
    first.resize(nb);
    for (size_t b = 0; b < nb; ++b) {
      const Block &bl = t.blocks[b];
      const int64_t w0 = in.word0[bl.leaf];
      first[b] = w0 == kPublicWord
                     ? SIZE_MAX
                     : size_t(w0 + int64_t(bl.lane) * int64_t(kChunks));
    }
  }

  // Adds T's blocks LOC of a row's member K to the forms A [NT][STRIDE],
  // those whose members (AT) hold K, and zeros LOC. Four twists at a time:
  // the blocks of a leaf are consecutive lanes, so each pass writes four
  // forms in runs of consecutive words. One weight (NT = 1): word by word.
  template <size_t NT>
  void flush(const Template &t, Elt *loc, const std::vector<BlockMembers> &at,
             size_t k, Elt *a, size_t stride) const {
    const size_t nb = t.blocks.size();
    for (size_t v = 0; v < NT; v += 4)
      for (size_t b = 0; b < nb; ++b) {
        if (k < at[b].begin || k >= at[b].end) continue;
        const uint8_t cm = t.blocks[b].chunk_mask;
        const Elt *x = &loc[b * kChunks * NT];
        Elt *y = a + size_t(at[b].first + int64_t(k) * at[b].step);
        if constexpr (NT == 1) {
          for (size_t c = 0; c < kChunks; ++c)
            if ((cm >> c) & 1) f_.add(y[c], x[c]);
        } else {
          add_block<NT>(cm, x, v, y, stride);
        }
      }
    std::fill(loc, loc + nb * kChunks * NT, f_.zero());
  }

  // The lanes of every IR node of IN, the operands' first: [K][lanes].
  // LEAVES false: the leaves of tables read as zero (the constant parts);
  // TABLES null with LEAVES false. PUBLICS null: publics zero. K: the
  // member of a run.
  std::vector<uint64_t> forward(
      const Row &in, const std::vector<std::vector<uint64_t>> *tables,
      const std::vector<std::vector<uint64_t>> *publics, bool leaves,
      size_t k = 0) const {
    std::vector<uint64_t> v, out;
    forward_tile(in, k, 1, tables, publics, leaves, v, out);
    return out;
  }
  // forward for members K0 .. K0 + KN of IN side by side, into OUT
  // [K][lanes][KN], V the IR lanes' buffer [lanes][KN] (both keep their
  // capacity). Each term is decoded once for the KN members.
  void forward_tile(const Row &in, size_t k0, size_t kn,
                    const std::vector<std::vector<uint64_t>> *tables,
                    const std::vector<std::vector<uint64_t>> *publics,
                    bool leaves, std::vector<uint64_t> &v,
                    std::vector<uint64_t> &out) const {
    if (kn == 1)
      forward_members<1>(in, k0, 1, tables, publics, leaves, v, out);
    else
      forward_members<0>(in, k0, kn, tables, publics, leaves, v, out);
  }
  // KN1 as in run_steps: the members as a constant where there is one.
  template <size_t KN1>
  void forward_members(const Row &in, size_t k0, size_t members,
                       const std::vector<std::vector<uint64_t>> *tables,
                       const std::vector<std::vector<uint64_t>> *publics,
                       bool leaves, std::vector<uint64_t> &v,
                       std::vector<uint64_t> &out) const {
    const size_t kn = KN1 != 0 ? KN1 : members;
    const Template &t = tmpls_[in.tmpl];
    // Every IR node's lanes in one buffer; with LEAVES false, a node that
    // reads no public value or constant stays zero.
    v.assign(t.ir_lanes * kn, 0);
    auto lane_of = [](const std::vector<uint64_t> &x, int64_t l) {
      return l >= 0 && size_t(l) < x.size() ? x[size_t(l)] : uint64_t(0);
    };
    for (size_t q = 0; q < t.ir.size(); ++q) {
      const IrNode &x = t.ir[q];
      if (!leaves && !x.konst_dep) continue;
      const uint32_t *st = t.start(q);
      for (size_t l = 0; l < x.lanes; ++l) {
        uint64_t *r = &v[(x.off + l) * kn];
        for (uint32_t i = st[l]; i < st[l + 1]; ++i) {
          const LaneTerm &term = t.terms[i];
          const unsigned rot = term.rot();
          const uint64_t mask = term.mask;
          switch (term.kind()) {
            case kNode: {
              const IrNode &y = t.ir[term.src()];
              if (term.lane < 0 || size_t(term.lane) >= y.lanes) break;
              const uint64_t *ys = &v[(y.off + size_t(term.lane)) * kn];
              for (size_t m = 0; m < kn; ++m) r[m] ^= rotl64(ys[m], rot) & mask;
              break;
            }
            case kLeaf: {
              const uint32_t src = term.src();
              const uint32_t sp = in.space[src];
              const std::vector<uint64_t> *x = nullptr;
              if (spaces_[sp].kind == BatchSpace::kPublic) {
                if (publics != nullptr) x = &(*publics)[sp];
              } else if (leaves) {
                x = &(*tables)[sp];
              }
              if (x == nullptr) break;
              const int64_t abs =
                  in.base[src] + term.lane + int64_t(k0) * in.step[src];
              for (size_t m = 0; m < kn; ++m)
                r[m] ^= rotl64(lane_of(*x, abs + int64_t(m) * in.step[src]),
                               rot) &
                        mask;
              break;
            }
            case kConst: {
              const auto [k0p, k1p] = konst_of(in, term.src());
              const int64_t kl = term.lane;
              const uint64_t c =
                  rotl64(kl >= 0 && kl < k1p - k0p ? k0p[kl] : uint64_t(0),
                         rot) &
                  mask;
              for (size_t m = 0; m < kn; ++m) r[m] ^= c;
              break;
            }
            case kOne: {
              const uint64_t c = rotl64(~uint64_t(0), rot) & mask;
              for (size_t m = 0; m < kn; ++m) r[m] ^= c;
              break;
            }
          }
        }
      }
    }
    out.resize(K_ * t.lanes * kn);
    for (unsigned j = 0; j < K_; ++j)
      for (size_t l = 0; l < t.lanes; ++l)
        std::copy_n(&v[(t.ir[t.roots[j]].off + l) * kn], kn,
                    &out[(j * t.lanes + l) * kn]);
  }

  template <class, size_t>
  friend class BitViewMap;
  const F &f_;
  std::string name_;
  unsigned K_;
  std::vector<BatchSpace> spaces_;
  std::vector<size_t> space_word0_, space_word_end_;
  size_t words_ = 0;
  std::vector<Elt> dual_;
  std::vector<Template> tmpls_;
  // Per template and per instance: the lanes and the words their adjoint
  // steps write (the adjoint's chunks).
  std::vector<LeafLanes> tmpl_lanes_;
  std::map<std::vector<uint8_t>, uint32_t> tmpl_of_;
  std::vector<Instance> insts_;
  // The runs' leaf entries and constant sets, and the sets' constants
  // (konst_at_: per constant source its first lane in konst_).
  std::vector<InstanceLeaf> leaves_;
  std::vector<ConstantSet> sets_;
  std::vector<uint64_t> konst_at_{0};
  std::vector<uint64_t> konst_;
  // Derived where the map is loaded or built (derive): per constant set the
  // offset in konst_lanes_ of its operand lanes' constant parts (kNoLanes
  // for a template that reads public values); per run its first member, run
  // i's members being VFIRST[i] .. VFIRST[i + 1]; and the first member at
  // shift 32.
  static constexpr uint64_t kNoLanes = ~uint64_t(0);
  std::vector<uint64_t> klanes_at_, konst_lanes_;
  std::vector<uint64_t> vfirst_{0};
  size_t shifted_ = 0;
  // Where the map is built (add to finish): the runs so far, and the
  // constant sets by their template and constants.
  std::vector<RunParts> parts_;
  std::map<std::pair<uint32_t, std::vector<std::vector<uint64_t>>>, uint32_t>
      set_of_;
  // Where the map is built (add), the form the digest reads (params): the
  // predicates' templates (their IR) and bindings. Per digest template:
  // its runtime template, or -1 when split into lane templates (split_).
  using DigestInstance = bit_view_internal::DigestInstance;
  using LaneSplit = bit_view_internal::LaneSplit;
  std::vector<Template> dtmpls_;
  std::vector<DigestInstance> dinsts_;
  std::vector<int64_t> rt_of_;
  std::vector<LaneSplit> split_;
  std::map<std::vector<uint8_t>, uint32_t> lane_tmpl_of_;
  size_t preds_ = 0;
  size_t lanes_ = 0;
  // Whether the last lane holds one instance of at most 32 coordinates in
  // its lower half, so the next such instance may take the upper half.
  bool half_open_ = false;
  // Per shift (0, 32): the patterns its instances' templates read.
  std::vector<bool> pattern_used_[2];
  std::vector<LanePattern> patterns_;
  std::map<LanePattern, uint32_t> pattern_of_;
  // The bit phase's references (prepare_bit_phase).
  mutable std::once_flag phase_once_;
  mutable std::unique_ptr<const PhaseRefs> phase_;
};

// ------------------------------------------------------- FieldViewMap --

// The field-element operand map of a batch: operand j of instance t is
// constant_{j,t} + sum over its terms k W_space[pos], the views composed at
// compile time. Tables are cells (their coordinates); publics enter the
// constants when the parties prove and verify.
template <class F>
class FieldViewMap {
 public:
  using Elt = typename F::Elt;
  struct Term {
    uint32_t space;
    uint32_t coeff;  // into coeffs
    size_t pos;
  };

  FieldViewMap(const F &f, std::string name, unsigned k,
               std::vector<BatchSpace> spaces)
      : f_(f), name_(std::move(name)), K_(k) {
    for (const auto &s : spaces) add_space(s);
    start_.assign(K_, {0});
    terms_.resize(K_);
    konst_.resize(K_);
  }

  // O over the field F of the same elements (CountingField<G> over G, for
  // op_counts.h): the same terms, constants and coefficients.
  template <class G>
  FieldViewMap(const F &f, const FieldViewMap<G> &o)
      : f_(f), name_(o.name_), K_(o.K_), spaces_(o.spaces_),
        space_word0_(o.space_word0_), words_(o.words_),
        instances_(o.instances_), start_(o.start_), konst_(o.konst_),
        coeffs_(o.coeffs_), names_(o.names_), reads_public_(o.reads_public_) {
    terms_.resize(o.terms_.size());
    for (size_t j = 0; j < o.terms_.size(); ++j)
      for (const auto &t : o.terms_[j])
        terms_[j].push_back({t.space, t.coeff, t.pos});
  }

  // Appends space S (a predicate added later may read it); the earlier
  // spaces' words keep their places.
  void add_space(const BatchSpace &s) {
    space_word0_.push_back(words_);
    if (s.kind == BatchSpace::kTable) words_ += s.size;
    spaces_.push_back(s);
  }

  // Adds predicate NAME with operands DAG.
  void add(const ViewDag<F> &dag, std::string name) {
    using D = ViewDag<F>;
    check(dag.roots.size() == K_, "field view map: operands");
    const size_t n = dag.nodes[dag.roots[0]].n;
    // Coordinate I of node V times K: its terms and constant.
    std::vector<std::pair<std::pair<uint32_t, size_t>, Elt>> terms;
    Elt c;
    std::function<void(uint32_t, size_t, const Elt &)> exp =
        [&](uint32_t v, size_t i, const Elt &k) {
          if (k == f_.zero()) return;
          const auto &x = dag.nodes[v];
          switch (x.op) {
            case D::kLeaf: {
              const SourceRef &r = x.refs[i];
              if (r.space != SourceRef::kZero)
                terms.push_back({{r.space, r.pos}, k});
              return;
            }
            case D::kConst:
              f_.add(c, f_.mulf(k, (*x.values)[i]));
              return;
            case D::kAdd:
              exp(x.kids[0], i, k);
              exp(x.kids[1], i, k);
              return;
            case D::kScale:
              exp(x.kids[0], i, f_.mulf(k, x.k));
              return;
            case D::kGather: {
              size_t j = x.idx[i];
              for (uint32_t kid : x.kids) {
                if (j < dag.nodes[kid].n) {
                  exp(kid, j, k);
                  return;
                }
                j -= dag.nodes[kid].n;
              }
              check(false, "a gather's index");
              return;
            }
            case D::kBroadcast:
              exp(x.kids[0], 0, k);
              return;
            case D::kSum: {
              const size_t m = dag.nodes[x.kids[0]].n;
              const size_t w = x.w == 0 ? m : x.w;
              for (size_t j = 0; j < w; ++j)
                exp(x.kids[0], (x.w == 0 ? 0 : i * w) + j, k);
              return;
            }
            case D::kMask:
              exp(x.kids[0], i, f_.mulf(k, (*x.values)[i]));
              return;
            case D::kNot:
              f_.add(c, k);
              exp(x.kids[0], i, f_.negf(k));
              return;
          }
        };
    for (unsigned j = 0; j < K_; ++j)
      for (size_t i = 0; i < n; ++i) {
        terms.clear();
        c = f_.zero();
        exp(dag.roots[j], i, f_.one());
        std::sort(terms.begin(), terms.end(),
                  [](const auto &a, const auto &b) { return a.first < b.first; });
        for (size_t a = 0; a < terms.size();) {
          Elt k = f_.zero();
          size_t b = a;
          for (; b < terms.size() && terms[b].first == terms[a].first; ++b)
            f_.add(k, terms[b].second);
          if (k != f_.zero())
            terms_[j].push_back({terms[a].first.first, coeff_id(k),
                                 terms[a].first.second});
          if (spaces_[terms[a].first.first].kind == BatchSpace::kPublic)
            reads_public_ = true;
          a = b;
        }
        start_[j].push_back(terms_[j].size());
        konst_[j].push_back(c);
      }
    instances_ += n;
    names_.push_back(std::move(name));
  }

  std::string name() const { return name_; }
  unsigned operands() const { return K_; }
  size_t instances() const { return instances_; }
  size_t words() const { return words_; }
  size_t predicates() const { return names_.size(); }
  const std::vector<BatchSpace> &spaces() const { return spaces_; }
  std::vector<uint8_t> params() const {
    std::vector<uint8_t> out;
    put_u64(out, K_);
    put_u64(out, spaces_.size());
    for (const auto &s : spaces_) {
      put_u64(out, s.kind);
      put_u64(out, s.node);
      put_u64(out, s.size);
    }
    put_u64(out, instances_);
    for (unsigned j = 0; j < K_; ++j) {
      for (size_t x : start_[j]) put_u64(out, x);
      for (const auto &c : konst_[j]) put_elt(out, c);
    }
    for (const auto &tj : terms_)
      for (const auto &t : tj) {
        put_u64(out, t.space);
        put_u64(out, t.pos);
        put_elt(out, coeffs_[t.coeff]);
      }
    return out;
  }

  // The map in a runtime file (runtime_file.h): its spaces, coefficients,
  // predicates' names and per operand its instances' term counts,
  // constants and terms as columns, each position a delta from the
  // previous term's (form 2). load(f, R) reads it back into the map that
  // add() builds from the same predicates; null when R is malformed.
  void save(std::vector<uint8_t> &out) const {
    using compiler::put_svar;
    using compiler::put_var;
    put_str(out, name_);
    put_var(out, K_);
    put_var(out, spaces_.size());
    for (const auto &sp : spaces_) {
      put_var(out, sp.kind);
      put_var(out, sp.node);
      put_var(out, sp.size);
    }
    put_var(out, instances_);
    put_var(out, reads_public_ ? 1 : 0);
    put_var(out, coeffs_.size());
    for (const Elt &x : coeffs_) view_map_internal::put_elt(f_, out, x);
    put_var(out, names_.size());
    for (const auto &x : names_) put_str(out, x);
    for (unsigned j = 0; j < K_; ++j) {
      for (size_t t = 0; t < instances_; ++t)
        put_var(out, start_[j][t + 1] - start_[j][t]);
      for (const Elt &c : konst_[j]) view_map_internal::put_small_elt(f_, out, c);
      for (const Term &x : terms_[j]) put_var(out, x.space);
      for (const Term &x : terms_[j]) put_var(out, x.coeff);
      int64_t pos = 0;
      for (const Term &x : terms_[j]) {
        put_svar(out, int64_t(x.pos) - pos);
        pos = int64_t(x.pos);
      }
    }
  }
  static std::shared_ptr<FieldViewMap> load(const F &f,
                                            compiler::ByteReader &r) {
    GH_COMPILE_REGION("field map");
    const std::string name = r.str();
    const uint64_t K = r.var();
    // K is the batch's operand count (the caller checks it against the
    // group's); every operand takes at least a byte below.
    if (!r.ok() || K > r.left()) return nullptr;
    std::vector<BatchSpace> spaces(r.var_count());
    for (auto &sp : spaces) {
      sp.kind = BatchSpace::Kind(r.var());
      sp.node = size_t(r.var());
      sp.size = size_t(r.var());
    }
    if (!r.ok()) return nullptr;
    auto m = std::make_shared<FieldViewMap>(f, name, unsigned(K),
                                            std::move(spaces));
    m->instances_ = r.var_count();
    m->reads_public_ = r.var() != 0;
    m->coeffs_.resize(r.var_count());
    for (Elt &x : m->coeffs_)
      if (!view_map_internal::get_elt(f, r, x)) return nullptr;
    m->names_.resize(r.var_count());
    for (auto &x : m->names_) x = r.str();
    for (unsigned j = 0; j < K && r.ok(); ++j) {
      auto &st = m->start_[j];
      st.reserve(m->instances_ + 1);
      for (size_t t = 0; t < m->instances_ && r.ok(); ++t)
        st.push_back(st.back() + size_t(r.var()));
      auto &kj = m->konst_[j];
      kj.resize(m->instances_);
      for (Elt &c : kj)
        if (!view_map_internal::get_small_elt(f, r, c)) return nullptr;
      if (!r.ok() || st.back() > r.left()) return nullptr;
      auto &tj = m->terms_[j];
      tj.resize(st.back());
      for (Term &x : tj) x.space = uint32_t(r.var());
      for (Term &x : tj) x.coeff = uint32_t(r.var());
      int64_t pos = 0;
      for (Term &x : tj) {
        pos += r.svar();
        if (pos < 0 || x.space >= m->spaces_.size() ||
            x.coeff >= m->coeffs_.size() ||
            size_t(pos) >= m->spaces_[x.space].size)
          return nullptr;
        x.pos = size_t(pos);
      }
    }
    return r.ok() ? m : nullptr;
  }

  // The operands of every instance, [t][j], from the tables' words (in
  // space order, tables only) and the public values (by space).
  std::vector<std::vector<Elt>> apply(
      const std::vector<Elt> &words,
      const std::vector<const std::vector<Elt> *> &publics) const {
    std::vector<std::vector<Elt>> out(instances_, std::vector<Elt>(K_));
    for (unsigned j = 0; j < K_; ++j)
      for (size_t t = 0; t < instances_; ++t) {
        Elt v = konst_[j][t];
        for (size_t q = start_[j][t]; q < start_[j][t + 1]; ++q) {
          const Term &x = terms_[j][q];
          f_.add(v, f_.mulf(coeffs_[x.coeff], value(x, words, publics)));
        }
        out[t][j] = v;
      }
    return out;
  }
  // sum_t weight_t sum_j u_j L_j(t) = constant + sum_c a_c W_c.
  void adjoint(const parallel::Buffer<Elt> &weight, const std::vector<Elt> &u,
               const std::vector<const std::vector<Elt> *> &publics,
               parallel::Buffer<Elt> &a, Elt &constant) const {
    a.assign(words_, f_.zero());
    constant = f_.zero();
    for (unsigned j = 0; j < K_; ++j)
      for (size_t t = 0; t < instances_; ++t) {
        const Elt w = f_.mulf(weight[t], u[j]);
        f_.add(constant, f_.mulf(w, konst_[j][t]));
        for (size_t q = start_[j][t]; q < start_[j][t + 1]; ++q) {
          const Term &x = terms_[j][q];
          const Elt c = f_.mulf(w, coeffs_[x.coeff]);
          if (spaces_[x.space].kind == BatchSpace::kPublic) {
            f_.add(constant, f_.mulf(c, (*publics.at(x.space))[x.pos]));
          } else {
            f_.add(a[space_word0_[x.space] + x.pos], c);
          }
        }
      }
  }

 private:
  Elt value(const Term &x, const std::vector<Elt> &words,
            const std::vector<const std::vector<Elt> *> &publics) const {
    if (spaces_[x.space].kind == BatchSpace::kPublic)
      return (*publics.at(x.space))[x.pos];
    return words[space_word0_[x.space] + x.pos];
  }
  uint32_t coeff_id(const Elt &k) {
    for (size_t i = 0; i < coeffs_.size(); ++i)
      if (coeffs_[i] == k) return uint32_t(i);
    coeffs_.push_back(k);
    return uint32_t(coeffs_.size() - 1);
  }
  void put_elt(std::vector<uint8_t> &out, const Elt &x) const {
    uint8_t b[F::kBytes];
    f_.to_bytes_field(b, x);
    out.insert(out.end(), b, b + F::kBytes);
  }

  template <class>
  friend class FieldViewMap;
  const F &f_;
  std::string name_;
  unsigned K_;
  std::vector<BatchSpace> spaces_;
  std::vector<size_t> space_word0_;
  size_t words_ = 0, instances_ = 0;
  std::vector<std::vector<size_t>> start_;
  std::vector<std::vector<Elt>> konst_;
  std::vector<std::vector<Term>> terms_;  // per operand
  std::vector<Elt> coeffs_;
  std::vector<std::string> names_;
  bool reads_public_ = false;
};

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_VIEW_MAP_H_
