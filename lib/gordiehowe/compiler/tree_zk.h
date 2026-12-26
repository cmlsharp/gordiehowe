// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: a domain's proof over its packing tree (tree.h, stage.h).
//
// The commitment is the root's region; every other node's region is packed
// into its parent's. Claims are linear rows over the logical coordinates L:
//
//   L = [root own: full inputs, GKR pads, squaring-chain masks
//        | prefix: subfield masks (S0 coordinates)
//        | each non-root node's region: its children's words, its own
//          values]
//
// A bit node's region is the packed bit run of the circuit inputs; its
// groups are words of its parent's region, or (bit views) the parent's own
// values they alias. A bit view of a word higher on the path (composed) is
// decoded stage by stage: its groups alias uncommitted coordinates of the
// word in the regions between, and the top level's alias the word
// (TreeLayout::View, ComposedBits). A word claim in Frobenius form whose
// degree exceeds the stage it reaches (a bit batch's on GF(2^32) words over
// a GF(2^16) bit stage) leaves each measurement row a smaller such claim,
// which the stage above opens (TreeRows::Formed): every claim joins one
// measurement per edge.
//
// The protocol, after the batched relations: GKR (zk_common.h's layer rows,
// then the input row, whose packed bits are an eq-structured part); then
// each non-root node from the deepest up runs its stage on the rows that
// touch its region (one row as it is, several combined by fresh challenges),
// revealing [parent : node] masked measurements (ring switching, stage.h);
// then the root combines every row with fresh challenges and runs each root
// child's stage (zk_extension_packed.h's ExtensionForms), and Ligero opens
// the measurement rows and the combined row. A root without children hands
// the rows to Ligero directly. A squaring-chain-masks stage's masks and squaring chains
// are root own cells, at the root as below it; a subfield-masks stage's
// masks are prefix cells.
//
// A domain without GKR (TreePlan::gkr false, a circuit without layers)
// skips GKR and its input row: its rows are the domain's own, and the
// stages, the root and Ligero run on them alone.
//
// For the trees bits < GF(2^16) < K and S0 < K the
// layout, masks, transcript and rows are ZkProver's, so the proofs are its
// proofs.
//
// Test-only ablation (DomainProfile::unpacked_s0): a root child of degree
// S0 may instead be flat, Longfellow's layout. Its coordinates are
// committed one per cell in the subfield rows after the prefix masks, it
// runs no stage and has no masks, and the root's combined row reads its
// coordinates directly. Its membership in S0 is the prefix test's
// (packing.h), whose rows then hold these cells too.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_TREE_ZK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_TREE_ZK_H_

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <deque>
#include <functional>
#include <limits>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

#include "arrays/dense.h"
#include "arrays/eqs.h"
#include "gordiehowe/compiler/bit_phase.h"
#include "gordiehowe/compiler/bit_planes.h"
#include "gordiehowe/compiler/index_map.h"
#include "gordiehowe/compiler/prover_scratch.h"
#include "gordiehowe/compiler/stage.h"
#include "gordiehowe/compiler/test_switches.h"
#include "gordiehowe/subfield.h"
#include "gordiehowe/compiler/tree.h"
#include "ligero/ligero_param.h"
#include "ligero/ligero_prover.h"
#include "ligero/ligero_verifier.h"
#include "random/random.h"
#include "random/transcript.h"
#include "sumcheck/circuit.h"
#include "sumcheck/input_weights.h"
#include "sumcheck/prover_layers.h"
#include "sumcheck/transcript_sumcheck.h"
#include "util/panic.h"
#include "util/parallel.h"
#include "util/prover_profile.h"
#include "zk/zk_common.h"
#include "zk/zk_proof.h"
#include "zk/zk_single_hand.h"

namespace proofs::gordiehowe::compiler {

// The phase-timer key of a packing sub-phase (util/prover_profile.h):
// "bin.<name>" in characteristic 2, "odd.<name>" otherwise.
#define GH_TREE_KEY(F, name) ((F::kCharacteristicTwo) ? "bin." name : "odd." name)

// Test seams of a domain's row reductions (prover and verifier alike),
// which a test sets through CompiledDomainBase::tree_test_hooks.
// ZERO_INPUTS, when set, lists circuit inputs whose coefficient in the GKR
// input row is zero (a valid row when their values are zero); STAGE_DRAWS,
// when set, receives each stage's number of weights. A cheating prover
// under the Frobenius response (TreeRows::frobenius): WRONG_CHAIN, when not
// SIZE_MAX, is the squaring-chain relation (TreeLayout::chain_relations)
// whose committed square is changed; WRONG_RESPONSE changes the response
// before it is absorbed (the first response row fails); WRONG_SQUARE
// changes the committed square b of the mask r (only the second response
// row fails).
struct TreeTestHooks {
  const std::vector<size_t> *zero_inputs = nullptr;
  std::vector<size_t> *stage_draws = nullptr;
  size_t wrong_chain = SIZE_MAX;
  bool wrong_response = false;
  bool wrong_square = false;
};

// The rows a domain adds after GKR (affine rows and batch rows), over L.
template <class F>
struct ExtraRows {
  using Elt = typename F::Elt;
  size_t n = 0;
  std::vector<LigeroLinearConstraint<F>> a;  // sparse terms, rows 0..n-1
  std::vector<Elt> b;                        // right-hand sides
  // coeff[l] += sum_r weights[r] row_r[l], the dense part of the rows.
  std::function<void(Elt *coeff, const Elt *weights)> accumulate;
  // Per row, the tree nodes (bit i: node i) the row reads.
  std::vector<uint64_t> nodes;
  // Rows whose part on the bit node is a claim on the bits of words at
  // WORD_AT (L positions in the bit node's parent region): sum_k
  // Frob^k(<a_k, words>), a_k FORMS's form k (a bit batch's terminal claim),
  // or with the bit phase the claim PRODUCT in product form, a_k[q] = D_k
  // Frob^-k(alpha_q) (bit_phase.h), FORMS then null. WORD_AT is the batch
  // plan's, which outlives the proof.
  struct Claim {
    size_t row;
    std::shared_ptr<const BitForms<F>> forms;
    const IndexMap *word_at = nullptr;
    std::shared_ptr<const ProductClaim<F>> product = nullptr;
  };
  std::vector<Claim> claims;
};

// Where a domain's circuit inputs lie in the tree.
struct TreeInputs {
  // Each input's node (kNoIndex: public; the bit node for the packed run),
  // in runs of one node (step 0).
  IndexMap nodes;
  // From each input's node, -1 for a public one.
  void set_nodes(const std::vector<int> &node_of_input) {
    nodes = {};
    for (int x : node_of_input) nodes.push(x < 0 ? kNoIndex : uint32_t(x), 1, 0);
  }
  // FN(first, n, node) for the runs of the private inputs FROM <= i outside
  // the packed run, in input order.
  template <class Fn>
  void each_run(size_t from, Fn &&fn) const {
    auto part = [&](size_t b, size_t e) {
      nodes.each(b, e, [&](size_t i, uint32_t x, size_t n, int32_t) {
        fn(i, n, x == kNoIndex ? -1 : int(x));
      });
    };
    part(from, std::min(run_begin, nodes.size()));
    part(std::max(from, run_end), nodes.size());
  }
  size_t run_begin = 0, run_end = 0;  // the packed bit run
  // The aliased groups of the packed run, ascending, and the input whose
  // canonical bits each one reads.
  IndexMap alias_group, alias_target;
  // From Circuit::packed_input_aliases, for groups of D inputs.
  void set_aliases(const std::vector<std::pair<size_t, size_t>> &aliases,
                   size_t d) {
    std::vector<uint32_t> group, target;
    for (const auto &[first, x] : aliases) {
      check(first >= run_begin && first + d <= run_end &&
                (first - run_begin) % d == 0,
            "alias of a run group");
      check(first < kNoIndex && x < kNoIndex, "an alias past 2^32 - 1 inputs");
      group.push_back(uint32_t((first - run_begin) / d));
      target.push_back(uint32_t(x));
    }
    alias_group = IndexMap::of(std::move(group));
    alias_target = IndexMap::of(std::move(target));
  }
  // FN(g, x, n) for the aliases in order: groups g .. g + n - 1 read inputs
  // x .. x + n - 1.
  template <class Fn>
  void each_alias(Fn &&fn) const {
    alias_group.each([&](size_t i, uint32_t g, size_t n, int32_t gstep) {
      alias_target.each(i, i + n, [&](size_t j, uint32_t x, size_t m,
                                      int32_t xstep) {
        const int64_t at = int64_t(g) + int64_t(j - i) * gstep;
        if (gstep == 1 && xstep == 1) {
          fn(size_t(at), size_t(x), m);
          return;
        }
        for (int64_t k = 0; k < int64_t(m); ++k)
          fn(size_t(at + k * gstep), size_t(int64_t(x) + k * xstep), size_t(1));
      });
    });
  }
  // Composed bit views: DEGREE run inputs from FIRST (whole groups) are the
  // canonical bits of the GF(2^DEGREE) word at input TARGET, whose node
  // lies above the bit node's parent (ComposedBits).
  struct Composed {
    size_t first, target, degree;
  };
  std::vector<Composed> composed;

  // Why these are not the inputs of a circuit of NINPUTS inputs, NPUB of
  // them public, over the tree T ("" when they are). A runtime file's are
  // refused by it before a layout is made of them.
  std::string malformed(const PackingTree &t, size_t ninputs,
                        size_t npub) const {
    const size_t N = t.nodes.size();
    if (N == 0) return "a packing tree without a root";
    if (nodes.size() != ninputs || npub > ninputs)
      return "its inputs' nodes are not one per input";
    if (run_begin > run_end || run_end > ninputs ||
        (run_begin < run_end && run_begin < npub))
      return "its packed run lies outside its private inputs";
    std::string why;
    nodes.each([&](size_t i, uint32_t x, size_t n, int32_t step) {
      if (step != 0) why = "a run of inputs over several nodes";
      if (x == kNoIndex ? i + n > npub : x >= N)
        why = "a private input in no node of the packing tree";
    });
    if (!why.empty()) return why;
    if (alias_group.size() != alias_target.size())
      return "its aliases' groups and inputs differ in number";
    if (run_begin == run_end)
      return alias_group.empty() && composed.empty()
                 ? ""
                 : "a bit view without a packed run";
    // The packed run's node, and the inputs a group holds.
    const auto &bit = t.nodes[nodes[run_begin]];
    if (bit.degree != 1 || bit.parent < 0 || size_t(bit.parent) >= N)
      return "its packed run's node is not the bit node";
    const size_t d = t.nodes[size_t(bit.parent)].degree;
    if (d == 0 || run_begin % d != 0 || run_end % d != 0)
      return "its packed run is not whole words";
    const size_t groups = (run_end - run_begin) / d;
    // Whether inputs X .. X + N - 1 are private and outside the packed run.
    auto words = [&](size_t x, size_t n) {
      return x >= npub && x + n <= ninputs &&
             (x + n <= run_begin || x >= run_end);
    };
    // The groups each view reads; the aliases' ascend.
    std::vector<std::pair<size_t, size_t>> viewed;
    size_t next = 0;
    each_alias([&](size_t g, size_t x, size_t n) {
      if (g < next || g + n > groups) why = "an alias of no group in order";
      if (!words(x, n)) why = "an alias of no private word";
      next = g + n;
      viewed.push_back({g, n});
    });
    for (const Composed &c : composed) {
      if (c.degree == 0 || c.degree % d != 0 || c.first < run_begin ||
          c.first > run_end || c.degree > run_end - c.first ||
          (c.first - run_begin) % d != 0 || !words(c.target, 1))
        return "a composed bit view outside the packed run";
      viewed.push_back({(c.first - run_begin) / d, c.degree / d});
    }
    std::sort(viewed.begin(), viewed.end());
    for (size_t i = 1; i < viewed.size(); ++i)
      if (viewed[i].first < viewed[i - 1].first + viewed[i - 1].second)
        why = "two bit views of one group";
    return why;
  }
};

template <class F>
class TreeLayout {
 public:
  using Elt = typename F::Elt;
  static constexpr size_t kNone = kNoIndex;
  struct Region {
    size_t off = 0, n = 0;           // L range
    size_t groups = 0;               // words of [parent : node] coordinates
    IndexMap group_at;               // L position (non-root parent), or
                                     // committed index (root parent)
    // The groups that alias, as ascending ranges, a gap between any two.
    struct Groups {
      size_t first, n;
      size_t end() const { return first + n; }
    };
    std::vector<Groups> alias;
    size_t words = 0;                // groups that are words (not aliases)
    // Sets ALIAS and WORDS from the ranges V in any order, no group in two.
    void set_alias(std::vector<Groups> v) {
      std::sort(v.begin(), v.end(), [](const Groups &a, const Groups &b) {
        return a.first < b.first;
      });
      alias.clear();
      words = groups;
      for (const Groups &a : v) {
        const size_t last = alias.empty() ? 0 : alias.back().end();
        check(a.first >= last && a.end() <= groups, "a region's aliased groups");
        words -= a.n;
        if (!alias.empty() && a.first == last)
          alias.back().n += a.n;
        else
          alias.push_back(a);
      }
    }
    // FN(g, at, n) for the runs of the words among the groups B <= g < E:
    // groups g .. g + n - 1 are words at AT .. AT + n - 1.
    template <class Fn>
    void each_word(size_t b, size_t e, Fn &&fn) const {
      auto a = std::partition_point(
          alias.begin(), alias.end(),
          [&](const Groups &x) { return x.end() <= b; });
      for (; b < e && a != alias.end() && a->first < e; ++a) {
        Positions(group_at).each(b, a->first, fn);
        b = a->end();
      }
      Positions(group_at).each(b, e, fn);
    }
  };
  const PackingTree *tree = nullptr;
  // The row reductions' test seams.
  mutable TreeTestHooks test_hooks;
  std::vector<PackingStage<F>> stages;  // per node (index 0 unused)
  std::vector<Region> region;           // per node (index 0: root own)
  IndexMap input_L;                     // circuit input -> L
  size_t L = 0;
  size_t own = 0;                       // root own size
  size_t pad_L = 0;                     // GKR pads
  std::vector<size_t> mask_L;           // per node: first mask (L)
  size_t prefix_L = 0, prefix = 0, prefix_padded = 0;
  size_t words_at = 0;                  // committed index of the first word
  std::vector<size_t> word_at;          // per root child: first word
  // Test-only ablation (DomainProfile::unpacked_s0): a root child of
  // degree S0 whose coordinates are committed one per subfield cell, after
  // the prefix masks and in the same subfield rows, in place of its words
  // of [K : S0] coordinates; it runs no stage and has no masks. FLAT_AT is
  // its first committed index.
  std::vector<bool> flat;               // per node
  std::vector<size_t> flat_at;          // per node
  size_t nflat = 0;                     // flat coordinates
  size_t nw = 0;                        // committed size
  int bits = -1;                        // the bit node, if any
  size_t nquad = 0;                     // the squaring chains' relations
  // The Frobenius response's cells (root own, after the squaring chains'):
  // r at FROB_L and b, an honest prover's r^2, after it; kNone without the
  // response.
  size_t frob_L = kNone;
  bool frobenius() const { return frob_L != kNone; }
  // A composed bit view of one word: its first bit group, and its virtual
  // coordinates. PATH holds the nodes from the bit node's parent up to
  // below the word's node; AT[m] is the L position of the word's first
  // virtual coordinate in PATH[m]'s region: D / deg(PATH[m]) of them, the
  // word's coordinates over PATH[m] in the tower basis (ComposedBits),
  // never committed. PATH[m]'s groups of them alias the next level's
  // coordinates, the top level's the word itself.
  struct View {
    size_t group = 0, degree = 0, target = 0;
    std::vector<int> path;
    std::vector<size_t> at;
  };
  std::vector<View> views;
  std::map<size_t, ComposedBits<F>> bases;  // per composed word degree

  // FROBENIUS: the squaring chains are checked by the Frobenius response
  // (TreeRows::frobenius), whose two cells the root then owns. TABLES: a
  // layout of the same tree and inputs at another W, whose stages and bases,
  // which do not depend on W, this one takes over.
  TreeLayout(const F &f, const PackingTree &t, const TreeInputs &in,
             size_t ninputs, size_t npub, size_t gkr_pads, size_t w,
             bool unpacked_s0 = false, bool frobenius = false,
             TreeLayout *tables = nullptr)
      : tree(&t) {
    const size_t N = t.nodes.size();
    flat.assign(N, false);
    flat_at.assign(N, kNone);
    if (unpacked_s0)
      for (int c : t.nodes[0].children)
        if (t.nodes[size_t(c)].degree == t.s0) flat[size_t(c)] = true;
    if (tables != nullptr) {
      stages = std::move(tables->stages);
      bases = std::move(tables->bases);
      check(stages.size() == N, "a layout's tables are its tree's");
    } else {
      stages.resize(N);
      for (size_t i = 1; i < N; ++i)
        stages[i] = PackingStage<F>(
            f, t.nodes[i].degree, t.nodes[size_t(t.nodes[i].parent)].degree);
    }
    for (size_t i = 1; i < N; ++i)
      if (t.nodes[i].degree == 1 && t.squaring_chain(int(i)) &&
          in.run_end > in.run_begin)
        bits = int(i);
    // Composed views: the path from the bit node up to the word's node, and
    // the virtual coordinates each path node holds.
    std::vector<size_t> nvirt(N, 0);
    for (const auto &cv : in.composed) {
      check(bits >= 0, "a composed bit view without a bit node");
      const size_t d = stages[size_t(bits)].d;
      check(cv.first >= in.run_begin && cv.first + cv.degree <= in.run_end &&
                (cv.first - in.run_begin) % d == 0,
            "a composed bit view lies in whole groups of the run");
      View v;
      v.group = (cv.first - in.run_begin) / d;
      v.degree = cv.degree;
      v.target = cv.target;
      for (int u = t.nodes[size_t(bits)].parent;;
           u = t.nodes[size_t(u)].parent) {
        check(u > 0, "a composed bit view's word lies above the bit node, "
                     "below K");
        if (t.nodes[size_t(u)].degree == cv.degree) break;
        v.path.push_back(u);
      }
      check(!v.path.empty(), "a composed bit view passes an intermediate");
      if (!bases.count(cv.degree)) {
        std::vector<const PackingStage<F> *> lin;
        for (int u : v.path) lin.push_back(&stages[size_t(u)]);
        bases.emplace(cv.degree,
                      ComposedBits<F>(f, stages[size_t(bits)], lin));
      }
      for (int u : v.path) nvirt[size_t(u)] += cv.degree / t.nodes[size_t(u)].degree;
      views.push_back(std::move(v));
    }
    std::vector<size_t> vfirst(N, 0);  // region index of the first virtual
    region.resize(N);
    mask_L.assign(N, kNone);
    check(in.nodes.size() == ninputs, "the tree's inputs are the circuit's");
    // Own inputs per node, in input order, as runs of (first input, count);
    // and every placed run of inputs, with its first L position.
    struct Placed {
      size_t first, n, at;
    };
    std::vector<std::vector<std::pair<size_t, size_t>>> owns(N);
    std::vector<size_t> nown(N, 0);
    std::vector<Placed> placed;
    in.each_run(npub, [&](size_t first, size_t n, int nd) {
      check(nd >= 0 && size_t(nd) < N, "tree input node");
      owns[size_t(nd)].push_back({first, n});
      nown[size_t(nd)] += n;
    });
    auto place = [&](size_t x, size_t &to) {
      for (const auto &[first, n] : owns[x]) {
        placed.push_back({first, n, to});
        to += n;
      }
    };
    // Root own: inputs, GKR pads, squaring-chain masks.
    size_t at = 0;
    place(0, at);
    pad_L = at;
    at += gkr_pads;
    const auto order = t.bottom_up();
    for (int x : order)
      if (stages[size_t(x)].squaring_chain()) {
        mask_L[size_t(x)] = at;
        at += stages[size_t(x)].mask_cells();
        nquad += stages[size_t(x)].chain_cells();
      }
    if (frobenius && nquad > 0) {
      frob_L = at;
      at += 2;
    }
    own = at;
    // Prefix: the root children's subfield masks first, then the others.
    prefix_L = at;
    for (int c : t.nodes[0].children)
      if (!stages[size_t(c)].squaring_chain() && !flat[size_t(c)]) {
        mask_L[size_t(c)] = at;
        at += stages[size_t(c)].mask_cells();
      }
    for (int x : order)
      if (!stages[size_t(x)].squaring_chain() && !flat[size_t(x)] &&
          mask_L[size_t(x)] == kNone) {
        mask_L[size_t(x)] = at;
        at += stages[size_t(x)].mask_cells();
      }
    prefix = at - prefix_L;
    // Region sizes, bottom-up: words of the children, compatibility zeros,
    // own values.
    std::vector<size_t> nzero(N, 0);
    for (int x : order) {
      Region &r = region[size_t(x)];
      const size_t d = stages[size_t(x)].d;
      std::vector<typename Region::Groups> alias;
      if (x == bits) {
        check(in.run_begin % d == 0 && in.run_end % d == 0,
              "packed bit run is not aligned to its words");
        r.n = in.run_end - in.run_begin;
        r.groups = r.n / d;
        in.each_alias(
            [&](size_t g, size_t, size_t n) { alias.push_back({g, n}); });
        for (const auto &v : views) alias.push_back({v.group, v.degree / d});
      } else {
        size_t n = 0;
        for (int c : t.nodes[size_t(x)].children) n += region[size_t(c)].words;
        // ZkProver's PackedLayout zeros: the bit words and the unpacked
        // subfield inputs fill whole rows of a root child.
        if (bits >= 0 && t.nodes[size_t(bits)].parent == x &&
            t.nodes[size_t(x)].parent == 0 && w > 0) {
          const size_t npacked = region[size_t(bits)].words;
          const size_t nsub = nown[size_t(x)];
          size_t need = ceildiv(npacked, w) * w;
          if (!in.alias_group.empty()) need = ceildiv(npacked + nsub, w) * w;
          if (npacked + nsub < need) nzero[size_t(x)] = need - (npacked + nsub);
        }
        n += nzero[size_t(x)] + nown[size_t(x)];
        // Composed views' virtual coordinates, in whole groups after the
        // rest.
        if (nvirt[size_t(x)] > 0) {
          vfirst[size_t(x)] = ceildiv(n, d) * d;
          n = vfirst[size_t(x)] + nvirt[size_t(x)];
        }
        r.n = n;
        r.groups = ceildiv(n, d);
        if (nvirt[size_t(x)] > 0)
          alias.push_back({vfirst[size_t(x)] / d,
                           r.groups - vfirst[size_t(x)] / d});
      }
      r.set_alias(std::move(alias));
    }
    // The subfield rows: the prefix masks, then the flat coordinates.
    for (int c : t.nodes[0].children)
      if (flat[size_t(c)]) {
        flat_at[size_t(c)] = prefix + nflat;
        nflat += region[size_t(c)].n;
      }
    prefix_padded = w ? ceildiv(prefix + nflat, w) * w : prefix + nflat;
    // L offsets of the regions, in bottom-up order after the prefix.
    for (int x : order) {
      region[size_t(x)].off = at;
      at += region[size_t(x)].n;
    }
    L = at;
    // Entries: the children's words, zeros, own values. FIRST_AT is the
    // position of each node's first word, TARGET the positions its aliased
    // groups read.
    std::vector<size_t> first_at(N, kNone);
    std::vector<std::vector<Target>> target(N);
    for (int x : order) {
      const Region &r = region[size_t(x)];
      if (x == bits) {
        placed.push_back({in.run_begin, in.run_end - in.run_begin, r.off});
        continue;
      }
      size_t e = r.off;
      for (int c : t.nodes[size_t(x)].children) {
        first_at[size_t(c)] = e;
        e += region[size_t(c)].words;
      }
      e += nzero[size_t(x)];
      place(size_t(x), e);
    }
    std::sort(placed.begin(), placed.end(),
              [](const Placed &a, const Placed &b) { return a.first < b.first; });
    for (const Placed &p : placed) {
      push_positions(input_L, kNone, p.first - input_L.size());
      push_positions(input_L, p.at, p.n);
    }
    push_positions(input_L, kNone, ninputs - input_L.size());
    // Alias groups read their parent's own values; under the root every
    // group is a word of its own.
    if (bits >= 0 && t.nodes[size_t(bits)].parent != 0)
      in.each_alias([&](size_t g, size_t x, size_t n) {
        Positions(input_L, x, x + n).each([&](size_t y, size_t pos, size_t m) {
          check(pos != kNone, "alias target");
          target[size_t(bits)].push_back({g + y, pos, m});
        });
      });
    // Committed: [prefix | root children's words | root own].
    words_at = prefix_padded;
    size_t cw = words_at;
    word_at.assign(N, kNone);
    for (int c : t.nodes[0].children) {
      if (flat[size_t(c)]) continue;
      word_at[size_t(c)] = cw;
      first_at[size_t(c)] = cw;
      cw += region[size_t(c)].groups;
    }
    // Composed views: the bit groups read the first level's virtual
    // coordinates, each level's groups the next level's, the top level's
    // the word.
    {
      std::vector<size_t> next(N, 0);
      for (auto &v : views) {
        for (int u : v.path) {
          v.at.push_back(region[size_t(u)].off + vfirst[size_t(u)] +
                         next[size_t(u)]);
          next[size_t(u)] += v.degree / t.nodes[size_t(u)].degree;
        }
        target[size_t(bits)].push_back(
            {v.group, v.at[0], v.degree / stages[size_t(bits)].d});
        for (size_t m = 0; m < v.path.size(); ++m) {
          const int u = v.path[m];
          const Region &ru = region[size_t(u)];
          const size_t du = stages[size_t(u)].d;
          const size_t ngroups = v.degree / t.nodes[size_t(u)].degree / du;
          const bool top = m + 1 == v.path.size();
          check(!top || ngroups == 1, "a composed bit view's top level");
          target[size_t(u)].push_back(
              {(v.at[m] - ru.off) / du,
               top ? size_t(input_L[v.target]) : v.at[m + 1], ngroups});
        }
      }
    }
    for (size_t x = 1; x < N; ++x)
      if (first_at[x] != kNone)
        place_groups(region[x], first_at[x], t.nodes[x].parent == 0, target[x]);
    nw = cw + own;
    region[0].off = 0;
    region[0].n = own;
  }

  // The aliased groups GROUP .. GROUP + N - 1 read the positions from AT on.
  struct Target {
    size_t group, at, n;
  };
  // R's group positions: its words from AT on, in group order, and an
  // aliased group at its TARGET, at most one. Under the root (EVERY) an aliased group has a place among the words too,
  // which it keeps without a target.
  static void place_groups(Region &r, size_t at, bool every,
                           std::vector<Target> &target) {
    std::sort(target.begin(), target.end(), [](const auto &a, const auto &b) {
      return a.group < b.group;
    });
    size_t g = 0;
    auto t = target.begin();
    // The groups from G up to E, at their own places when OWN, or none.
    auto to = [&](size_t e, bool own) {
      push_positions(r.group_at, own ? at : kNone, e - g);
      at += own ? e - g : 0;
      g = e;
    };
    for (const auto &a : r.alias) {
      to(a.first, true);
      for (; t != target.end() && t->group < a.end(); ++t) {
        check(t->group >= g && t->group + t->n <= a.end(),
              "a target of an aliased group");
        to(t->group, every);
        push_positions(r.group_at, t->at, t->n);
        at += every ? t->n : 0;
        g += t->n;
      }
      to(a.end(), every);
    }
    check(t == target.end(), "a target of an aliased group");
    to(r.groups, true);
  }

  // The squaring chains' relations y = x^2 as pairs of L positions (x, y),
  // stage by stage bottom-up: s_{k,j} = s_{k,j-1}^2 with s_{k,0} = sigma_k.
  std::vector<std::pair<size_t, size_t>> chain_relations() const {
    std::vector<std::pair<size_t, size_t>> out;
    for (int x : tree->bottom_up()) {
      const auto &st = stages[size_t(x)];
      if (!st.squaring_chain()) continue;
      const size_t base = mask_L[size_t(x)];
      for (size_t k = 1; k < st.d; ++k)
        for (size_t j = 1; j <= st.squarings(k); ++j)
          out.push_back(
              {base + (j == 1 ? st.sigma(k) : st.chain_cell(k, j - 1)),
               base + st.chain_cell(k, j)});
    }
    return out;
  }

  // The tree node an L position lies in (0: root own or prefix).
  int node_of(size_t l) const {
    if (l < prefix_L + prefix) return 0;
    for (size_t x = 1; x < region.size(); ++x)
      if (l >= region[x].off && l < region[x].off + region[x].n) return int(x);
    check(false, "L position");
    return 0;
  }
  // The committed index of an L position of the root (own or prefix).
  size_t committed(size_t l) const {
    if (l < own) return nw - own + l;
    for (size_t x = 1; nflat > 0 && x < region.size(); ++x)
      if (flat[x] && l >= region[x].off && l < region[x].off + region[x].n)
        return flat_at[x] + (l - region[x].off);
    check(l < prefix_L + prefix, "committed position of a packed value");
    return l - prefix_L;
  }
  // The coordinate of L position L in ZkProver's committed order before
  // relative packing ([the root child's region | root own]), for the system
  // description of the trees bits < GF(2^16) < K and S0 < K; L itself
  // otherwise.
  size_t legacy_coord(size_t l) const {
    const auto &ch = tree->nodes[0].children;
    if (ch.size() != 1) return l;
    const Region &r = region[size_t(ch[0])];
    if (l >= r.off && l < r.off + r.n) return l - r.off;
    if (l < own) return r.n + l;
    return l;
  }
  bool legacy_root() const {
    const auto &ch = tree->nodes[0].children;
    return ch.size() == 1 && stages[size_t(ch[0])].legacy_root && nflat == 0;
  }
  // The root children that run the root's stage (all but the flat ones).
  std::vector<int> packed_children() const {
    std::vector<int> v;
    for (int c : tree->nodes[0].children)
      if (!flat[size_t(c)]) v.push_back(c);
    return v;
  }
  // The commitment's binding: zk_extension_packed.h's for a root with one
  // child, the designated subfield; the tree otherwise.
  template <class Hash>
  void bind(BasicTranscript<Hash> &ts) const {
    const auto &ch = tree->nodes[0].children;
    if (ch.empty()) return;
    if (legacy_root()) {
      static const char tag[] = "experimental/relative-input-packing/v1";
      ts.write(reinterpret_cast<const uint8_t *>(tag), sizeof(tag));
      uint8_t dims[32];
      const size_t sub = region[size_t(ch[0])].n;
      u64_to_le(dims, stages[size_t(ch[0])].d);
      u64_to_le(dims + 8, sub + own);
      u64_to_le(dims + 16, sub);
      u64_to_le(dims + 24, prefix_padded);
      ts.write(dims, sizeof(dims));
      return;
    }
    static const char tag[] = "gordiehowe/packing-tree/v1";
    static const char tag_flat[] = "gordiehowe/packing-tree-unpacked-s0/v1";
    if (nflat > 0)
      ts.write(reinterpret_cast<const uint8_t *>(tag_flat), sizeof(tag_flat));
    else
      ts.write(reinterpret_cast<const uint8_t *>(tag), sizeof(tag));
    std::vector<uint8_t> b(8 * (3 + (nflat > 0 ? 1 : 0) + 3 * tree->nodes.size()));
    size_t o = 0;
    auto put = [&](size_t v) {
      u64_to_le(&b[o], v);
      o += 8;
    };
    put(tree->nodes.size());
    put(own);
    put(prefix_padded);
    if (nflat > 0) put(nflat);
    for (size_t i = 0; i < tree->nodes.size(); ++i) {
      put(tree->nodes[i].degree);
      put(size_t(tree->nodes[i].parent + 1));
      put(region[i].n);
    }
    ts.write(b.data(), b.size());
  }

  static size_t ceildiv(size_t a, size_t b) { return (a + b - 1) / b; }
};

// The prover's values by L position, for the commitment and the reductions
// after it. COMMITTED is the committed vector: it holds the root's own cells
// (its inputs, the GKR pads, the squaring-chain masks, the Frobenius
// response's cells) and the prefix masks. A region's values lie in pieces of
// consecutive positions: a circuit input's in the witness row W, which
// outlives the proof, and every other coordinate's (the children's words,
// zeros, virtual coordinates) in STORE_. The pieces follow from the public
// layout.
template <class F>
class TreeValues {
 public:
  using Elt = typename F::Elt;
  // The values at the L positions of one part of COMMITTED: [L] for a
  // position L there.
  template <class T>
  struct View {
    T *v = nullptr;
    size_t shift = 0;  // V's index less the L position, mod 2^64
    T &operator[](size_t l) const { return v[l + shift]; }
  };

  std::vector<Elt> committed;

  // The circuit inputs' values W, and zeroes for the rest. L and W outlive
  // them.
  void assign(const TreeLayout<F> &l, const Elt *w, const F &f) {
    l_ = &l;
    parallel::reserve_large(committed, l.nw);
    committed.assign(l.nw, f.zero());
    pieces_.clear();
    Positions(l.input_L).each([&](size_t i, size_t at, size_t n) {
      if (at != TreeLayout<F>::kNone) pieces_.push_back({at, n, w + i, 0});
    });
    auto by_at = [](const Piece &a, const Piece &b) { return a.at < b.at; };
    std::sort(pieces_.begin(), pieces_.end(), by_at);
    // The regions' positions, [first, L), that no input has.
    size_t at = l.L, n = 0;
    for (size_t x = 1; x < l.region.size(); ++x)
      at = std::min(at, l.region[x].off);
    const size_t inputs = pieces_.size();
    for (size_t k = 0; k <= inputs; ++k) {
      const size_t next = k < inputs ? pieces_[k].at : l.L;
      if (at < next) {
        pieces_.push_back({at, next - at, nullptr, n});
        n += next - at;
      }
      if (k < inputs) at = std::max(at, next + pieces_[k].n);
    }
    parallel::reserve_large(store_, n);
    store_.assign(n, f.zero());
    for (size_t k = inputs; k < pieces_.size(); ++k)
      pieces_[k].v = store_.data() + pieces_[k].stored;
    std::sort(pieces_.begin(), pieces_.end(), by_at);
  }
  // The root's own cells.
  View<Elt> own() { return {committed.data(), l_->nw - l_->own}; }
  View<const Elt> own() const {
    return {committed.data(), l_->nw - l_->own};
  }
  // The prefix masks.
  View<Elt> prefix() { return {committed.data(), size_t(0) - l_->prefix_L}; }
  View<const Elt> prefix() const {
    return {committed.data(), size_t(0) - l_->prefix_L};
  }
  // FN(k, v, m) for the pieces of the positions AT .. AT + N - 1, of regions
  // or of the root's inputs, in order: the values at AT + k .. AT + k + m - 1
  // are V[0 .. M).
  template <class Fn>
  void each(size_t at, size_t n, Fn &&fn) const {
    size_t p = n > 0 ? piece_of(at) : 0;
    for (size_t k = 0; k < n; ++p) {
      const size_t o = at + k - pieces_[p].at;
      const size_t m = std::min(n - k, pieces_[p].n - o);
      fn(k, pieces_[p].v + o, m);
      k += m;
      check(k == n || (p + 1 < pieces_.size() && pieces_[p + 1].at == at + k),
            "positions with a value");
    }
  }
  // The same for the positions AT[y], B <= y < E: FN(y, v, m).
  template <class Fn>
  void each(const Positions &at, size_t b, size_t e, Fn &&fn) const {
    at.each(b, e, [&](size_t y, size_t pos, size_t n) {
      each(pos, n, [&](size_t k, const Elt *v, size_t m) { fn(y + k, v, m); });
    });
  }
  // The N values at AT, ...: in place when one piece holds them, else
  // copied to BUF. PIECE is the caller's guess of the first one's piece,
  // updated.
  const Elt *read(size_t at, size_t n, Elt *buf, size_t &piece) const {
    if (piece >= pieces_.size() || at - pieces_[piece].at >= pieces_[piece].n)
      piece = piece_of(at);
    const Piece &p = pieces_[piece];
    if (at - p.at + n <= p.n) return p.v + (at - p.at);
    each(at, n, [&](size_t k, const Elt *v, size_t m) {
      std::copy_n(v, m, buf + k);
    });
    return buf;
  }
  // The N values at AT, ..., not of inputs, for writing.
  Elt *stored(size_t at, size_t n) {
    const Piece &p = pieces_[piece_of(at)];
    check(p.at + p.n - at >= n && p.v == store_.data() + p.stored,
          "coordinates the prover stores");
    return store_.data() + p.stored + (at - p.at);
  }

 private:
  // Positions AT .. AT + N - 1, their values at V; a piece of STORE_ from
  // STORED on, or of the witness row.
  struct Piece {
    size_t at, n;
    const Elt *v;
    size_t stored;
  };
  size_t piece_of(size_t at) const {
    const auto it = std::upper_bound(
        pieces_.begin(), pieces_.end(), at,
        [](size_t x, const Piece &p) { return x < p.at; });
    check(it != pieces_.begin() && at < it[-1].at + it[-1].n,
          "a position with a value");
    return size_t(it - pieces_.begin()) - 1;
  }

  const TreeLayout<F> *l_ = nullptr;
  std::vector<Piece> pieces_;  // by position
  std::vector<Elt> store_;
};

// The rows of one domain's proof, in Ligero order, and the stage
// reductions over them. Shared by prover and verifier: the prover passes
// its values (VALS) and receives the measurements, the verifier passes
// the measurements from the proof.
template <class F>
class TreeRows {
 public:
  using Elt = typename F::Elt;
  using Llc = LigeroLinearConstraint<F>;
  // A stage's coefficients on its region, kept by the verifier in place of
  // its forms (stage): form k of group g is a_k[g] over C (add_forms), at
  // the group's word AT[g].
  struct Coefs {
    const PackingStage<F> *st;
    parallel::Buffer<Elt> c;
    size_t groups;
    Positions at;
  };
  // SCALE * a[y] at positions AT[y]: a word claim's form in a measurement
  // row, kept structured (it has as many terms as the batch has words). A
  // weights part (W set, A null) is SCALE * W[W0 + y] at AT[y]: a GKR input
  // row's weights (InputWeights) at its inputs' positions (add_inputs). A
  // product part (ALPHA set, A null) is the form of a claim in product
  // form (bit_phase.h): SCALE * Frob^-TWIST(alpha[y]), SCALE holding D_k.
  // A coefficient part (COEFS set, A null) is SCALE * a_TWIST[g] of a
  // stage's kept coefficients (Coefs), AT its group words.
  struct Part {
    Positions at;
    const Elt *a;
    Elt scale;
    const Elt *alpha = nullptr;
    size_t twist = 0;
    const Coefs *coefs = nullptr;
    const InputWeights<F> *w = nullptr;
    size_t w0 = 0;
  };
  // A claim on words W at AT in Frobenius form, sum_{k<e} phi^k(c_k <a_k,
  // W>) with phi = x^(p^BASE), from a word claim whose degree exceeds the
  // stages below it: the stage of the node of degree BASE opens it.
  struct Formed {
    Positions at;
    std::vector<const Elt *> a;
    std::vector<Elt> c;
    size_t base;
  };
  struct Row {
    std::vector<std::pair<size_t, Elt>> terms;
    Elt rhs;
    bool eq = false;  // the GKR input row's packed bits
    std::vector<Part> parts;
    std::vector<Formed> formed;
    // Nodes the row reads beyond its terms (bit i: node i): a remainder's,
    // the nodes the rows it combines read and the regions holding a
    // nonzero coefficient of DENSE.
    uint64_t nodes = 0;
    // A remainder's coefficients by position, besides its terms: DENSE[pos]
    // at position pos < L, when nonzero at more than half of L (then
    // smaller than their terms); else empty.
    parallel::Buffer<Elt> dense;
    // A GKR input row's weights, one per circuit input, which its parts
    // point to (a move of the row keeps them in place).
    std::unique_ptr<InputWeights<F>> weights;
    // The inputs FIRST .. LAST - 1 of the GKR input row, input i's weight at
    // the L position INPUT_L[i].
    void add_inputs(const IndexMap &input_L, size_t first, size_t last,
                    const Elt &scale) {
      check(weights != nullptr && last <= weights->size(),
            "a GKR input row's weights");
      if (first < last) {
        Part p{Positions(input_L, first, last), nullptr, scale};
        p.w = weights.get();
        p.w0 = first;
        parts.push_back(p);
      }
    }
  };
  struct Item {
    bool extra;
    size_t idx;
    bool disabled = false;
  };
  struct Eq {
    size_t logv = 0;
    const Elt *g0 = nullptr, *g1 = nullptr;
    Elt alpha;
  };

  // The rows' storage goes back to the scratch, when set.
  ~TreeRows() {
    for (auto &r : rows) retire(r);
  }
  TreeRows(const TreeRows &) = delete;
  TreeRows &operator=(const TreeRows &) = delete;
  TreeRows(const F &f, const TreeLayout<F> &l) : f_(f), l_(l) {
    // The bit stage's measurement by bit planes, for a GF(2) < GF(2^16)
    // stage where the target has the kernel (bit_planes.h).
    if (l.bits >= 0) {
      const auto &st = l.stages[size_t(l.bits)];
      if (st.b == 1 && st.d == BitPlaneDots<F>::kBits &&
          BitPlaneDots<F>::kBytes != 0) {
        planes_ = BitPlaneDots<F>(f, st.beta);
        // Frob^k(gamma_j), the measurement of a claim in product form.
        constexpr size_t kB = BitPlaneDots<F>::kBits;
        gamma_twist_.resize(kB * kB);
        for (size_t k = 0; k < kB; ++k)
          for (size_t j = 0; j < kB; ++j)
            gamma_twist_[k * kB + j] = frobenius_power(f, planes_.gamma(j), k);
      }
    }
  }

  std::vector<Row> rows;
  std::vector<Item> order;
  Eq eq;
  const ExtraRows<F> *extra = nullptr;
  // Per node, the rows its stage combines by the plan (TreePlan::routed),
  // checked against the routing on every stage.
  const std::vector<size_t> *routed = nullptr;
  // The working buffers of the proof or verification (prover_scratch.h),
  // when set: the stages' and the root's combination buffers, the GKR
  // input row's weights and the rows' term lists.
  DomainScratch<F> *scratch = nullptr;

  void add_sparse(const std::vector<Llc> &a, const std::vector<Elt> &b,
                  size_t first) {
    // Rows first .. first + b.size() - 1 of the sparse list A.
    const size_t base = rows.size();
    for (size_t r = 0; r < b.size(); ++r) {
      rows.push_back(Row{{}, b[r], false});
      order.push_back(Item{false, base + r});
    }
    for (const auto &t : a)
      if (t.c >= first && t.c < first + b.size())
        rows[base + t.c - first].terms.push_back({t.w, t.k});
  }
  void add_extra(const ExtraRows<F> &x) {
    extra = &x;
    for (size_t r = 0; r < x.n; ++r) order.push_back(Item{true, r});
  }

  // The stage of node X (non-root): combines the rows reading its region,
  // reveals M (prover: from VALS), and replaces them by the remainder and
  // the measurement rows. Returns false when no row reads the region.
  template <class Hash>
  bool stage(int x, BasicTranscript<Hash> &ts, const TreeValues<F> *vals,
             std::vector<Elt> &m) {
    const auto &st = l_.stages[size_t(x)];
    const auto &rg = l_.region[size_t(x)];
    auto route = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "stage.route"));
    std::vector<size_t> touching;
    for (size_t o = 0; o < order.size(); ++o)
      if (!order[o].disabled && reads(order[o], x)) touching.push_back(o);
    if (touching.empty()) return false;
    if (routed != nullptr)
      check(touching.size() == routed->at(size_t(x)),
            "a stage combines the rows its plan routes to it");
    // A lone row runs as it is: no label, no weight. Several are combined
    // with one weight per routed row, from a point extended by the row
    // slots so far (stream_points): every slot of ORDER, the routed ones
    // and the rest, a count the plan fixes.
    std::vector<Elt> w(touching.size(), f_.one());
    if (touching.size() > 1) {
      const std::string label = "gordiehowe.stage:" + st.transcript_label();
      ts.write(reinterpret_cast<const uint8_t *>(label.data()), label.size());
      ts.extend_point_budget_for(order.size(), f_);
      for (auto &v : w) v = ts.elt(f_);
    }
    if (l_.test_hooks.stage_draws != nullptr)
      l_.test_hooks.stage_draws->push_back(touching.size() > 1 ? w.size() : 0);
    // The nodes other than X that the routed rows read: the remainder's.
    uint64_t rem_nodes = 0;
    for (size_t y = 1; y < l_.region.size(); ++y) {
      if (int(y) == x) continue;
      for (size_t t : touching)
        if (reads(order[t], int(y))) {
          rem_nodes |= uint64_t(1) << y;
          break;
        }
    }
    route.reset();
    auto phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "stage.combine"));
    // The combination, split into the region's coordinates and the rest,
    // over L positions: written in chunks under a runner (util/parallel.h's
    // Buffer), so each chunk's thread first touches its own pages.
    parallel::Buffer<Elt> rest_own;
    parallel::Buffer<Elt> &rest =
        scratch != nullptr ? scratch->combination : rest_own;
    parallel::fill(rest, size_t(l_.L), f_.zero());
    Elt rhs = f_.zero();
    bool any_extra = false, eq_part = false;
    Elt eq_scale = f_.zero();
    std::vector<Elt> xw;
    const size_t d = st.d, n = field_degree<F>();
    // Word claims in Frobenius form that this stage opens, weighted:
    //   w sum_k phi^k(c_k <a_k, W>) = sum_k phi^k(phi^-k(w) c_k <a_k, W>).
    // Of degree d, a part of measurement row k (Scaled). Of degree e = d e'
    // (words above the stage's top field T), with k = k0 + d k' and
    // phi^d = phi_T, x^(|T|):
    //   sum_{k0} phi^k0( sum_{k'} phi_T^k'(phi_T^-k'(phi^-k0(w)) c_k
    //                                       <a_k, W>) ),
    // so measurement row k0 carries a claim of degree e' in phi_T, which
    // the stage of T opens (Formed).
    // A claim in product form (PROD set, A empty) has a_k = D_k
    // Frob^-k(alpha) (bit_phase.h).
    struct Scaled {
      Positions at;
      std::vector<const Elt *> a;  // per k
      std::vector<Elt> c;          // per k
      const ProductClaim<F> *prod = nullptr;
    };
    std::vector<Scaled> words;
    std::vector<std::vector<Formed>> lifted(d);
    std::vector<Formed> kept;  // claims for other stages, into the remainder
    auto take = [&](const Positions &at,
                    const std::vector<const Elt *> &fa, const Elt *c,
                    const Elt &wt) {
      const size_t e = fa.size();
      check(e % d == 0, "a word claim's degree is a multiple of its stage's");
      if (e == d) {
        Scaled sc{at, fa, {}};
        for (size_t k = 0; k < d; ++k) {
          Elt ck = st.phi_inv(f_, wt, k);
          if (c != nullptr) f_.mul(ck, c[k]);
          sc.c.push_back(ck);
        }
        words.push_back(std::move(sc));
        return;
      }
      for (size_t k0 = 0; k0 < d; ++k0) {
        Formed fm{at, {}, {}, st.t};
        const Elt s = st.phi_inv(f_, wt, k0);
        for (size_t kp = 0; kp < e / d; ++kp) {
          const size_t k = k0 + d * kp;
          fm.a.push_back(fa[k]);
          Elt ck = frobenius_power(f_, s, (n - (st.t * kp) % n) % n);
          if (c != nullptr) f_.mul(ck, c[k]);
          fm.c.push_back(ck);
        }
        lifted[k0].push_back(std::move(fm));
      }
    };
    // The routed rows' product parts, by claim (position list and alpha):
    // each part's twist and scale times its row's weight.
    struct ProdParts {
      Positions at;
      const Elt *alpha;
      std::vector<std::pair<size_t, Elt>> terms;
    };
    std::vector<ProdParts> prod_parts;
    // The routed rows' coefficient parts and their scales (add_coefs).
    std::vector<const Part *> coef_parts;
    std::vector<Elt> coef_scales;
    for (size_t i = 0; i < touching.size(); ++i) {
      const Item &it = order[touching[i]];
      if (it.extra) {
        for (const auto &cl : extra->claims) {
          if (cl.row != it.idx) continue;
          if (cl.product) {
            // A claim in product form on words of the stage's top field.
            check(st.squaring_chain() && st.b == 1 &&
                      cl.product->base == st.b && cl.product->d.size() == d &&
                      cl.product->alpha.size() == cl.word_at->size(),
                  "a product-form word-bits claim on the bit node's stage");
            Scaled sc{*cl.word_at, {}, {}, cl.product.get()};
            for (size_t k = 0; k < d; ++k) sc.c.push_back(st.phi_inv(f_, w[i], k));
            words.push_back(std::move(sc));
            continue;
          }
          check(st.squaring_chain() && st.b == 1 &&
                    cl.forms->a.size() % cl.forms->stride == 0,
                "a word-bits claim on the bit node's stage");
          std::vector<const Elt *> fa;
          for (size_t k = 0; k < cl.forms->a.size() / cl.forms->stride; ++k)
            fa.push_back(cl.forms->a.data() + k * cl.forms->stride);
          take(*cl.word_at, fa, nullptr, w[i]);
        }
        if (!any_extra) xw.assign(extra->n, f_.zero());
        any_extra = true;
        xw[it.idx] = w[i];
        f_.add(rhs, f_.mulf(w[i], extra->b[it.idx]));
        for (const auto &t : extra->a)
          if (t.c == it.idx) f_.add(rest[t.w], f_.mulf(w[i], t.k));
        continue;
      }
      const Row &r = rows[it.idx];
      f_.add(rhs, f_.mulf(w[i], r.rhs));
      // A lone row's weight is one: the unit optimization adds its terms
      // (and a part of scale one) without the multiplication.
      const bool unit = test_switches().stage_opt_on(StageOpt::kUnit);
      if (unit && w[i] == f_.one()) {
        for (const auto &[pos, k] : r.terms) f_.add(rest[pos], k);
      } else {
        for (const auto &[pos, k] : r.terms) f_.add(rest[pos], f_.mulf(w[i], k));
      }
      add_dense(rest.data(), r.dense,
                unit && w[i] == f_.one() ? nullptr : &w[i]);
      for (const auto &pt : r.parts) {
        const Elt c = f_.mulf(w[i], pt.scale);
        if (pt.coefs != nullptr) {
          coef_parts.push_back(&pt);
          coef_scales.push_back(c);
          continue;
        }
        if (pt.alpha != nullptr) {
          size_t q = 0;
          while (q < prod_parts.size() && !(prod_parts[q].at == pt.at &&
                                             prod_parts[q].alpha == pt.alpha))
            ++q;
          if (q == prod_parts.size()) prod_parts.push_back({pt.at, pt.alpha, {}});
          prod_parts[q].terms.push_back({pt.twist, c});
          continue;
        }
        const Elt *const cc = unit && c == f_.one() ? nullptr : &c;
        if (pt.w != nullptr)
          add_weights(rest.data(), pt, cc);
        else
          add_at(rest.data(), pt.at, pt.a, cc);
      }
      for (const auto &fm : r.formed) {
        if (fm.base == st.b) {
          take(fm.at, fm.a, fm.c.data(), w[i]);
          continue;
        }
        Formed kf = fm;
        for (size_t k = 0; k < kf.c.size(); ++k)
          f_.mul(kf.c[k], frobenius_power(f_, w[i], (n - (fm.base * k) % n) % n));
        kept.push_back(std::move(kf));
      }
      if (r.eq) {
        eq_part = true;
        eq_scale = w[i];
      }
    }
    // The routed rows' product parts (bit_phase.h) of one claim: their sum
    // C_j Frob^-k_j(alpha[y]) is one GF(2)-linear map of alpha[y]
    // (twist_sum), applied once per word into one buffer for all the
    // claims, on whole huge pages when large (parallel::Buffer).
    parallel::Buffer<Elt> v;
    for (const auto &pp : prod_parts) {
      const LinearMap<F> lm = twist_sum(f_, pp.terms);
      const size_t ny = pp.at.size();
      v.resize(ny);
      parallel::for_chunks(ny, parallel::grain_for(ny, parallel::kChunks),
                           [&](size_t b, size_t e) {
                             lm.apply(pp.alpha + b, v.data() + b, e - b);
                           });
      add_at(rest.data(), pp.at, v.data(), nullptr);
    }
    add_coefs(rest.data(), coef_parts, coef_scales);
    if (any_extra) extra->accumulate(rest.data(), xw.data());
    // The routed rows are in the combination: their storage goes back.
    for (size_t t : touching)
      if (!order[t].extra) retire(rows[order[t].idx]);
    // The verifier (which measures nothing) keeps the region's coefficients
    // in place of their forms, when its stage has add_coefficients and the
    // measurement rows hold parts: the stage combining the rows applies
    // add_coefficients (add_coefs).
    const bool parts = test_switches().stage_opt_on(StageOpt::kParts);
    const bool keep = vals == nullptr && parts && PackingStage<F>::kCoefficients;
    // The region's coordinates CX: when kept, moved to their own buffer,
    // which the stage keeps, in chunks; else read in place in REST, whose
    // region is zeroed once its forms are made, before anything else reads
    // REST.
    parallel::Buffer<Elt> kept_cx;
    Elt *cx = rest.data() + rg.off;
    if (keep) {
      kept_cx.resize(rg.n);
      parallel::for_chunks(rg.n, parallel::grain_for(rg.n, parallel::kChunks),
                           [&](size_t b, size_t e) {
                             for (size_t i = b; i < e; ++i) {
                               kept_cx[i] = rest[rg.off + i];
                               rest[rg.off + i] = f_.zero();
                             }
                           });
      cx = kept_cx.data();
    }
    phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "stage.forms"));
    // Forms over the groups. A composed view's coefficients take its basis
    // change (ComposedBits).
    std::vector<Elt> a;
    if (x == l_.bits)
      for (const auto &v : l_.views) {
        const size_t lo = v.group * d;
        bool any = false;
        for (size_t i = 0; i < v.degree; ++i) any = any || cx[lo + i] != f_.zero();
        if (!any) continue;
        l_.bases.at(v.degree).add_forms(f_, st, &cx[lo], rg.groups, v.group, a);
        for (size_t i = 0; i < v.degree; ++i) cx[lo + i] = f_.zero();
      }
    const Coefs *kept_coefs = nullptr;
    if (keep) {
      coefs_.push_back({&st, std::move(kept_cx), rg.groups, rg.group_at});
      kept_coefs = &coefs_.back();
      if (eq_part && x == l_.bits) a.resize(d * rg.groups, f_.zero());
    } else {
      st.add_forms(f_, cx, rg.n, rg.groups, a);
      parallel::for_chunks(rg.n, parallel::grain_for(rg.n, parallel::kChunks),
                           [&](size_t b, size_t e) {
                             for (size_t i = b; i < e; ++i) cx[i] = f_.zero();
                           });
    }
    if (eq_part && x == l_.bits) {
      // The eq forms index absolute input groups; take the run's.
      std::vector<Elt> ae;
      const size_t g0 = run_begin / d;
      std::vector<typename PackingStage<F>::Block> blocks;
      for (const auto &v : l_.views) {
        const auto &cb = l_.bases.at(v.degree);
        blocks.push_back({g0 + v.group, cb.r, cb.tau.data()});
      }
      st.add_eq_forms(f_, eq.logv, g0 + rg.groups, eq.g0, eq.g1, eq.alpha,
                      eq_scale, ae, blocks);
      const size_t ng = g0 + rg.groups;
      for (size_t k = 0; k < d; ++k)
        for (size_t g = 0; g < rg.groups; ++g)
          f_.add(a[k * rg.groups + g], ae[k * ng + g0 + g]);
    }
    // The bit stage's words by bit planes (bit_planes.h): the pivot bits
    // of the groups' words and of each word claim's words, once per
    // position list, in chunks under a runner.
    const bool by_planes =
        vals != nullptr && x == l_.bits && planes_.has_kernel();
    std::vector<Positions> plane_at;
    std::vector<std::vector<uint8_t>> plane_piv;
    std::vector<size_t> word_list;
    if (by_planes) {
      phase = std::make_unique<profiling::Scope>(
          GH_TREE_KEY(F, "stage.pivots"));
      auto list_of = [&](const Positions &at) {
        size_t i = 0;
        while (i < plane_at.size() && !(plane_at[i] == at)) ++i;
        if (i == plane_at.size()) plane_at.push_back(at);
        return i;
      };
      list_of(rg.group_at);
      for (const auto &sc : words) word_list.push_back(list_of(sc.at));
      plane_piv.resize(plane_at.size());
      for (size_t i = 0; i < plane_at.size(); ++i) {
        const Positions &at = plane_at[i];
        plane_piv[i].resize(2 * at.size());
        uint8_t *out = plane_piv[i].data();
        parallel::for_chunks(
            at.size(), parallel::grain_for(at.size(), parallel::kChunks),
            [&](size_t lo, size_t hi) {
              vals->each(at, lo, hi, [&](size_t y, const Elt *v, size_t n) {
                planes_.pivots(v, y, y + n, at.size(), out);
              });
            });
      }
    }
    phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "stage.measure"));
    // A claim in product form, a_k[q] = D_k Frob^-k(alpha_q) (bit_phase.h):
    //   z_k = sum_q a_k[q] y_q = D_k Frob^-k(sum_q alpha_q Frob^k(y_q))
    //       = D_k Frob^-k(sum_i Frob^k(gamma_i) G_i),
    // with y_q = sum_i gamma_i g_{q,i} by its pivot bits and G_i = sum_q
    // alpha_q g_{q,i}: one bit-plane pass for all k. Without the kernel its
    // forms are materialized (product_forms) and measured as the others.
    std::vector<std::array<Elt, BitPlaneDots<F>::kBits>> prod_g(words.size());
    std::deque<BitForms<F>> prod_forms;
    std::vector<std::vector<const Elt *>> prod_a(words.size());
    if (vals != nullptr)
      for (size_t i = 0; i < words.size(); ++i) {
        const auto &sc = words[i];
        if (sc.prod == nullptr) continue;
        if (by_planes) {
          // In chunks of words under a runner, each chunk's sums added in
          // chunk order (sums of field elements are exact).
          constexpr size_t kB = BitPlaneDots<F>::kBits;
          const size_t ny = sc.at.size();
          const size_t grain = parallel::grain_for(ny, parallel::kChunks);
          std::vector<std::array<Elt, kB>> part(parallel::chunks(ny, grain));
          const Elt *alpha = sc.prod->alpha.data();
          const uint8_t *piv = plane_piv[word_list[i]].data();
          parallel::for_chunks(ny, grain, [&](size_t b, size_t e) {
            planes_.sums(f_, alpha, piv, ny, b, e, part[b / grain].data());
          });
          prod_g[i].fill(f_.zero());
          for (const auto &pc : part)
            for (size_t j = 0; j < kB; ++j) f_.add(prod_g[i][j], pc[j]);
          continue;
        }
        prod_forms.push_back(product_forms(f_, *sc.prod));
        for (size_t k = 0; k < d; ++k)
          prod_a[i].push_back(prod_forms.back().a.data() + k * sc.at.size());
      }
    // Masked measurements, each its own task under a runner
    // (util/parallel.h).
    if (vals != nullptr) {
      m.assign(d, f_.zero());
      parallel::for_each(d, parallel::grain_for(d, parallel::kChunks),
                         [&](size_t k) {
        Elt z = f_.zero();
        if (by_planes) {
          if (rg.groups > 0)
            f_.add(z, planes_.dot(f_, &a[k * rg.groups], plane_piv[0].data(),
                                  rg.groups));
          for (size_t i = 0; i < words.size(); ++i) {
            const auto &sc = words[i];
            if (sc.at.empty()) continue;
            if (sc.prod != nullptr) {
              Elt s = f_.zero();
              for (size_t j = 0; j < BitPlaneDots<F>::kBits; ++j)
                f_.add(s, f_.mulf(gamma_twist_[k * BitPlaneDots<F>::kBits + j],
                                  prod_g[i][j]));
              // S is a witness value: frobenius_power_ct.
              s = frobenius_power_ct(f_, s, (n - k % n) % n);
              f_.add(z, f_.mulf(f_.mulf(sc.c[k], sc.prod->d[k]), s));
              continue;
            }
            const Elt s = planes_.dot(f_, sc.a[k],
                                      plane_piv[word_list[i]].data(),
                                      sc.at.size());
            f_.add(z, f_.mulf(sc.c[k], s));
          }
        } else {
          f_.add(z, dot(rg.group_at, a.data() + k * rg.groups, *vals));
          for (size_t i = 0; i < words.size(); ++i) {
            const auto &sc = words[i];
            const Elt *ak = sc.prod != nullptr ? prod_a[i][k] : sc.a[k];
            f_.add(z, f_.mulf(sc.c[k], dot(sc.at, ak, *vals)));
          }
        }
        for (const auto &fm : lifted[k]) f_.add(z, formed_value(fm, *vals));
        f_.add(z, mask_value(x, k, *vals));
        m[k] = z;
      });
    }
    check(m.size() == d, "stage measurement count");
    ts.write(m.data(), 1, d, f_);
    phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "stage.rows"));
    // The remainder row: its nonzero coefficients (public values), counted
    // in chunks of positions under a runner. At more than half of L they
    // stay in place as the row's dense coefficients (REST moves into the
    // row), with the regions holding one of them in its nodes; else they
    // become terms in position order, each chunk writing its own at its
    // place among the earlier chunks'.
    Row rem{{}, rhs, false};
    const size_t nl = l_.L;
    const size_t grain = parallel::grain_for(nl, parallel::kChunks);
    std::vector<size_t> at(parallel::chunks(nl, grain) + 1, 0);
    parallel::for_chunks(nl, grain, [&](size_t b, size_t e) {
      size_t k = 0;
      for (size_t pos = b; pos < e; ++pos) k += rest[pos] != f_.zero();
      at[b / grain + 1] = k;
    });
    for (size_t c = 1; c < at.size(); ++c) at[c] += at[c - 1];
    if (2 * at.back() > nl) {
      for (size_t y = 1; y < l_.region.size(); ++y) {
        const auto &ry = l_.region[y];
        bool any = false;
        for (size_t pos = ry.off; pos < ry.off + ry.n && !any; ++pos)
          any = rest[pos] != f_.zero();
        if (any) rem_nodes |= uint64_t(1) << y;
      }
      rem.dense = std::move(rest);
      if (scratch != nullptr) rest = scratch->take_dense();
    } else {
      if (scratch != nullptr) rem.terms = scratch->take_terms();
      parallel::reserve_large(rem.terms, at.back());
      rem.terms.resize(at.back());
      parallel::for_chunks(nl, grain, [&](size_t b, size_t e) {
        auto *out = rem.terms.data() + at[b / grain];
        for (size_t pos = b; pos < e; ++pos)
          if (rest[pos] != f_.zero()) *out++ = {pos, rest[pos]};
      });
    }
    for (size_t k = 0; k < d; ++k) {
      f_.sub(rem.rhs, st.phi(f_, m[k], k));
      add_mask_twist(x, k, rem.terms);
    }
    rem.formed = std::move(kept);
    rem.nodes = rem_nodes;
    phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "stage.meas_rows"));
    const Elt *stored = nullptr;
    if (parts && !a.empty()) {
      forms_.push_back(std::move(a));
      stored = forms_.back().data();
    }
    std::vector<Item> out;
    for (size_t o = 0; o < order.size(); ++o) {
      if (o == touching[0]) {
        rows.push_back(std::move(rem));
        out.push_back(Item{false, rows.size() - 1});
        for (size_t k = 0; k < d; ++k) {
          Row mr{{}, m[k], false};
          // Every group, a zero coefficient's included: the row's
          // routing is structural. The parts optimization keeps them as
          // one part of scale one over the forms, which it stores.
          if (kept_coefs != nullptr)
            mr.parts.push_back({rg.group_at, nullptr, f_.one(), nullptr, k,
                                kept_coefs});
          if (stored != nullptr) {
            mr.parts.push_back({rg.group_at, stored + k * rg.groups, f_.one()});
          } else if (!parts) {
            Positions(rg.group_at).each([&](size_t g, size_t pos, size_t n) {
              for (size_t i = 0; i < n; ++i)
                mr.terms.push_back({pos + i, a[k * rg.groups + g + i]});
            });
          }
          for (const auto &sc : words) {
            if (sc.prod != nullptr) {
              mr.parts.push_back({sc.at, nullptr,
                                  f_.mulf(sc.c[k], sc.prod->d[k]),
                                  sc.prod->alpha.data(), k});
              continue;
            }
            mr.parts.push_back({sc.at, sc.a[k], sc.c[k]});
          }
          mr.formed = std::move(lifted[k]);
          add_mask(x, k, mr.terms);
          rows.push_back(std::move(mr));
          out.push_back(Item{false, rows.size() - 1});
        }
        continue;
      }
      Item it = order[o];
      for (size_t t : touching)
        if (t == o) it.disabled = true;
      out.push_back(it);
    }
    order = std::move(out);
    // REST and CX stay in the scratch, even in its first proof: the next
    // stage and the root take them (a buffer of L elements each time,
    // which glibc's default malloc would otherwise map and fault afresh).
    return true;
  }

  // The Frobenius response (DomainProfile::product_free), after every
  // stage, the root's included: one check of every squaring-chain relation
  // y_i = x_i^2 of the layout, in place of a quadratic constraint each.
  // With r and b the response's committed cells (b an honest prover's
  // r^2, under no constraint), the verifier draws delta_i, the prover
  // sends RESP = r + sum_i delta_i x_i (from VALS), and two rows go to the
  // opening test as linear rows of their own after the root's, over the
  // committed cells (the chain cells, r and b are root-own: TreeLayout's
  // mask_L and frob_L), their right-hand sides appended to B:
  //     r + sum_i delta_i x_i = RESP,
  //     b + sum_i delta_i^2 y_i = RESP^2.
  // The rows' coefficients enter the opening test's combination through
  // frobenius_accumulate (dense, like the root's), not as sparse terms.
  // In characteristic 2 the first gives RESP^2 = r^2 + sum_i delta_i^2
  // x_i^2, so the second says (r^2 - b) + sum_i delta_i^2 (x_i^2 - y_i) =
  // 0: an affine condition on the delta_i^2, which a wrong chain passes
  // for a fraction 1/|K| of the challenges (the committed values are fixed
  // before them, and squaring permutes K). RESP is masked by r.
  struct FrobeniusRows {
    std::vector<std::pair<size_t, size_t>> rel;  // chain_relations()
    std::vector<Elt> delta;
  };
  template <class Hash>
  FrobeniusRows frobenius(BasicTranscript<Hash> &ts,
                          const TreeValues<F> *vals, Elt &resp,
                          std::vector<Elt> &b) const {
    static_assert(F::kCharacteristicTwo,
                  "the Frobenius response checks squarings in "
                  "characteristic 2");
    check(l_.frobenius(), "a Frobenius response without its cells");
    FrobeniusRows fr{l_.chain_relations(), {}};
    const auto &rel = fr.rel;
    check(l_.frob_L + 1 < l_.own, "the Frobenius response's cells are root-own");
    for (const auto &[x, y] : rel)
      check(x < l_.own && y < l_.own, "the squaring chains' cells are root-own");
    static const char label[] = "gordiehowe.frobenius";
    ts.write(reinterpret_cast<const uint8_t *>(label), sizeof(label) - 1);
    ts.extend_point_budget_for(rel.size(), f_);
    fr.delta.resize(rel.size());
    auto &delta = fr.delta;
    for (auto &d : delta) d = ts.elt(f_);
    if (vals != nullptr) {
      const auto own = vals->own();
      resp = own[l_.frob_L];
      for (size_t i = 0; i < rel.size(); ++i)
        f_.add(resp, f_.mulf(delta[i], own[rel[i].first]));
      if (l_.test_hooks.wrong_response) f_.add(resp, f_.one());
    }
    ts.write(resp, f_);
    b.push_back(resp);
    b.push_back(f_.mulf(resp, resp));
    return fr;
  }

  // The Frobenius response's two rows (FR, from frobenius) combined with
  // the opening test's ALPHA[0] and ALPHA[1], added to OUT over the
  // committed cells: ALPHA[0] (r + sum_i delta_i x_i) + ALPHA[1] (b + sum_i
  // delta_i^2 y_i).
  void frobenius_accumulate(const FrobeniusRows &fr, Elt *out,
                            const Elt *alpha) const {
    const Elt a0 = alpha[0], a1 = alpha[1];
    f_.add(out[l_.committed(l_.frob_L)], a0);
    f_.add(out[l_.committed(l_.frob_L + 1)], a1);
    for (size_t i = 0; i < fr.rel.size(); ++i) {
      const Elt &d = fr.delta[i];
      f_.add(out[l_.committed(fr.rel[i].first)], f_.mulf(a0, d));
      f_.add(out[l_.committed(fr.rel[i].second)], f_.mulf(a1, f_.mulf(d, d)));
    }
  }

  // The root: every row combined with fresh challenges, then each root
  // child's measurements; the Ligero rows' right-hand sides and their
  // accumulator. The prover passes the committed vector W.
  struct Root {
    // Over L, written in chunks (util/parallel.h's Buffer).
    parallel::Buffer<Elt> coeff;
    Elt target;
    // Per root child: d * groups, or none when the child's Ligero
    // coefficients come without them (the verifier, add_coefficients).
    std::vector<std::vector<Elt>> forms;
    std::vector<int> children;
    // Per root child without forms: the product parts (bit_phase.h) on its
    // region, by claim, kept out of COEFF (root_accumulate).
    struct Products {
      Positions at;
      const Elt *alpha;
      std::vector<std::pair<size_t, Elt>> terms;  // (twist, scale)
    };
    std::vector<std::vector<Products>> products;
  };
  // With FORMS false (the verifier, which measures nothing), a root child
  // whose stage has add_coefficients gets no forms; root_accumulate then
  // computes its coefficients from COEFF and from the product parts on its
  // region, which stay out of COEFF.
  //
  // The first row that reaches the root with dense coefficients (a
  // remainder's, over L) gives them up: they become COEFF, scaled in place
  // by the row's challenge, and the rows' other contributions add to them.
  // So the root holds no second array of L elements beside the
  // remainder's, which nothing reads after the root. Without such a row,
  // COEFF is the scratch's combination buffer, cleared.
  template <class Hash>
  Root root(BasicTranscript<Hash> &ts, bool forms = true) {
    static const char tag[] = "relative-pack/linear-batch/v1";
    ts.write(reinterpret_cast<const uint8_t *>(tag), sizeof(tag));
    std::vector<Elt> alpha(order.size());
    ts.extend_point_budget_for(alpha.size(), f_);
    for (auto &x : alpha) x = ts.elt(f_);
    auto phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "root.combine"));
    Root r;
    size_t lent = order.size();
    for (size_t o = 0; o < order.size() && lent == order.size(); ++o) {
      const Item &it = order[o];
      if (!it.disabled && !it.extra && !rows[it.idx].dense.empty()) lent = o;
    }
    if (lent < order.size()) {
      r.coeff.swap(rows[order[lent].idx].dense);
      check(r.coeff.size() == size_t(l_.L), "a remainder's dense coefficients");
      const Elt a = alpha[lent];
      Elt *c = r.coeff.data();
      const size_t nl = r.coeff.size();
      parallel::for_chunks(nl, parallel::grain_for(nl, parallel::kChunks),
                           [&](size_t b, size_t e) {
                             for (size_t pos = b; pos < e; ++pos) f_.mul(c[pos], a);
                           });
      // The scratch's combination buffer, unused here, is a spare for the
      // next proof's stages (DomainScratch::give_dense), or goes back.
      if (scratch != nullptr) {
        scratch->give_dense(std::move(scratch->combination));
        release(scratch->combination);
      }
    } else {
      if (scratch != nullptr) r.coeff = std::move(scratch->combination);
      parallel::fill(r.coeff, size_t(l_.L), f_.zero());
    }
    r.target = f_.zero();
    std::vector<Elt> xw;
    if (extra) xw.assign(extra->n, f_.zero());
    // The rows' parts and their scales, added after the loop (add_parts).
    std::vector<const Part *> parts;
    std::vector<Elt> scales;
    auto sub_phase =
        std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "root.combine.rows"));
    for (size_t o = 0; o < order.size(); ++o) {
      const Item &it = order[o];
      if (it.disabled) continue;
      if (it.extra) {
        for (const auto &cl : extra->claims)
          check(cl.row != it.idx, "a word-bits claim reaches the root");
        xw[it.idx] = alpha[o];
        f_.add(r.target, f_.mulf(alpha[o], extra->b[it.idx]));
        continue;
      }
      const Row &row = rows[it.idx];
      check(!row.eq, "the input row's packed bits reach the root");
      check(row.formed.empty(), "a word claim in Frobenius form reaches the root");
      f_.add(r.target, f_.mulf(alpha[o], row.rhs));
      for (const auto &[pos, k] : row.terms)
        f_.add(r.coeff[pos], f_.mulf(alpha[o], k));
      add_dense(r.coeff.data(), row.dense, &alpha[o]);
      for (const auto &pt : row.parts) {
        parts.push_back(&pt);
        scales.push_back(f_.mulf(alpha[o], pt.scale));
      }
    }
    sub_phase =
        std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "root.combine.parts"));
    add_coefs(r.coeff.data(), parts, scales);
    r.children = l_.packed_children();
    r.products.resize(r.children.size());
    if constexpr (F::kCharacteristicTwo && PackingStage<F>::kCoefficients) {
      if (!forms) defer_products(r, parts, scales);
    }
    add_parts(r.coeff.data(), parts, scales);
    sub_phase =
        std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "root.combine.extra"));
    if (extra) {
      for (const auto &t : extra->a)
        f_.add(r.coeff[t.w], f_.mulf(xw[t.c], t.k));
      if (extra->accumulate) extra->accumulate(r.coeff.data(), xw.data());
    }
    sub_phase.reset();
    phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "root.forms"));
    for (int c : r.children) {
      const auto &rg = l_.region[size_t(c)];
      std::vector<Elt> a;
      if (!forms && PackingStage<F>::kCoefficients) {
        r.forms.push_back(std::move(a));
        continue;
      }
      l_.stages[size_t(c)].add_forms(f_, r.coeff.data() + rg.off, rg.n,
                                     rg.groups, a);
      r.forms.push_back(std::move(a));
    }
    phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "root.check"));
    // No coordinate of a deeper region is left.
    for (size_t x = 1; x < l_.region.size(); ++x) {
      if (l_.tree->nodes[x].parent == 0) continue;
      const auto &rg = l_.region[x];
      for (size_t i = 0; i < rg.n; ++i)
        check(r.coeff[rg.off + i] == f_.zero(),
              "a claim on a packed region reaches the root");
    }
    return r;
  }
  // The root's measurements from the committed vector W.
  void root_measure(const Root &r, const std::vector<Elt> &W,
                    std::vector<Elt> &m) const {
    m.clear();
    for (size_t ci = 0; ci < r.children.size(); ++ci) {
      const int c = r.children[ci];
      const auto &st = l_.stages[size_t(c)];
      const auto &rg = l_.region[size_t(c)];
      const size_t mask = l_.mask_L[size_t(c)];
      // The groups' sums per k, in chunks of groups under a runner
      // (util/parallel.h), each chunk's partial sums added in chunk order;
      // field sums are exact, so the measurements are the same elements.
      const size_t grain = parallel::grain_for(rg.groups, parallel::kChunks);
      const size_t nc = parallel::chunks(rg.groups, grain);
      std::vector<Elt> part(nc * st.d, f_.zero());
      parallel::for_chunks(rg.groups, grain, [&](size_t b, size_t e) {
        Elt *pz = &part[(b / grain) * st.d];
        for (size_t k = 0; k < st.d; ++k) {
          const Elt *fk = &r.forms[ci][k * rg.groups];
          Positions(rg.group_at).each(b, e, [&](size_t g, size_t at, size_t n) {
            for (size_t i = 0; i < n; ++i)
              f_.add(pz[k], f_.mulf(fk[g + i], W[at + i]));
          });
        }
      });
      for (size_t k = 0; k < st.d; ++k) {
        Elt z = f_.zero();
        for (size_t q = 0; q < nc; ++q) f_.add(z, part[q * st.d + k]);
        if (st.squaring_chain())
          f_.add(z, W[l_.committed(mask + st.sigma(k))]);
        for (size_t i = 0; i < st.m; ++i)
          f_.add(z, f_.mulf(st.gamma[i], W[l_.committed(mask + k * st.m + i)]));
        m.push_back(z);
      }
    }
  }
  size_t root_measurements() const {
    size_t n = 0;
    for (int c : l_.packed_children()) n += l_.stages[size_t(c)].d;
    return n;
  }
  // Right-hand sides of the root's Ligero rows.
  std::vector<Elt> root_rhs(const Root &r, const std::vector<Elt> &m) const {
    auto out = m;
    Elt last = r.target;
    size_t at = 0;
    for (int c : r.children) {
      const auto &st = l_.stages[size_t(c)];
      for (size_t k = 0; k < st.d; ++k) f_.sub(last, st.phi(f_, m[at++], k));
    }
    out.push_back(last);
    return out;
  }
  // The root's Ligero rows into A, by Ligero's challenges ALPHA.
  void root_accumulate(const Root &r, Elt *out, const Elt *alpha) const {
    const size_t last = root_measurements();
    size_t row = 0;
    // One buffer of group coefficients for every child, cleared or written
    // in full for each (on whole huge pages when large, parallel::Buffer).
    parallel::Buffer<Elt> v;
    for (size_t ci = 0; ci < r.children.size(); ++ci) {
      const int c = r.children[ci];
      const auto &st = l_.stages[size_t(c)];
      const auto &rg = l_.region[size_t(c)];
      // Each group's coefficient sum_k alpha_k forms_k[g], in chunks of
      // groups under a runner (util/parallel.h), then added at its word
      // in group order (aliased groups share a word); field sums are
      // exact, so OUT is the same. Without forms (the verifier), the
      // stage's add_coefficients gives the same coefficients from the
      // root's coefficients on the child's region.
      if (r.forms[ci].empty()) {
        if constexpr (PackingStage<F>::kCoefficients) {
          v.clear();
          parallel::fill(v, rg.groups, f_.zero());
          auto phase = std::make_unique<profiling::Scope>(
              GH_TREE_KEY(F, "root.accumulate.coefficients"));
          const StageCoefficients<F> sc(f_, st, &alpha[row]);
          sc.add(r.coeff.data() + rg.off, rg.n, rg.groups, v.data());
          if constexpr (F::kCharacteristicTwo) {
            phase = std::make_unique<profiling::Scope>(
                GH_TREE_KEY(F, "root.accumulate.products"));
            for (const auto &pp : r.products[ci])
              add_products(sc, st, rg, pp, v.data());
          }
          phase.reset();
          add_at(out, rg.group_at, v.data(), nullptr);
        }
      } else {
        // Written in full below, a zero first at each group.
        v.clear();
        v.resize(rg.groups);
        parallel::for_chunks(
            rg.groups, parallel::grain_for(rg.groups, parallel::kChunks),
            [&](size_t b, size_t e) {
              for (size_t g = b; g < e; ++g) v[g] = f_.zero();
              for (size_t k = 0; k < st.d; ++k) {
                const Elt a = alpha[row + k];
                const Elt *fk = &r.forms[ci][k * rg.groups];
                for (size_t g = b; g < e; ++g) f_.add(v[g], f_.mulf(a, fk[g]));
              }
            });
        add_at(out, rg.group_at, v.data(), nullptr);
      }
      for (size_t k = 0; k < st.d; ++k, ++row) {
        // A squaring-chain-masks child: sigma_k in row k, its twist
        // -phi^k(sigma_k) = -s_{k,bk} in the last.
        if (st.squaring_chain()) {
          const size_t mask = l_.mask_L[size_t(c)];
          f_.add(out[l_.committed(mask + st.sigma(k))], alpha[row]);
          f_.sub(out[l_.committed(mask + st.twist(k))], alpha[last]);
        }
        for (size_t i = 0; i < st.m; ++i) {
          const size_t at =
              l_.committed(l_.mask_L[size_t(c)] + k * st.m + i);
          f_.add(out[at], f_.mulf(alpha[row], st.gamma[i]));
          f_.sub(out[at], f_.mulf(alpha[last], st.gamma_phi[k * st.m + i]));
        }
      }
    }
    // Root own coordinates, then the other stages' prefix masks.
    for (size_t l = 0; l < l_.own; ++l)
      f_.add(out[l_.committed(l)], f_.mulf(alpha[last], r.coeff[l]));
    for (size_t l = l_.prefix_L; l < l_.prefix_L + l_.prefix; ++l)
      if (r.coeff[l] != f_.zero())
        f_.add(out[l_.committed(l)], f_.mulf(alpha[last], r.coeff[l]));
    // Flat root children: their coordinates are committed cells.
    for (size_t x = 1; x < l_.region.size(); ++x) {
      if (!l_.flat[x]) continue;
      const auto &rg = l_.region[x];
      for (size_t i = 0; i < rg.n; ++i)
        if (r.coeff[rg.off + i] != f_.zero())
          f_.add(out[l_.flat_at[x] + i], f_.mulf(alpha[last], r.coeff[rg.off + i]));
    }
  }

  // A root without children: the rows as Ligero's, over committed indices.
  void flat(std::vector<Llc> &a, std::vector<Elt> &b, size_t &extra_base) const {
    extra_base = 0;
    size_t ci = 0;
    bool seen_extra = false;
    for (const Item &it : order) {
      check(!it.disabled, "flat rows");
      if (it.extra) {
        if (!seen_extra) extra_base = ci;
        seen_extra = true;
        b.push_back(extra->b[it.idx]);
        ++ci;
        continue;
      }
      check(!seen_extra, "flat rows: the extra rows come last");
      const Row &row = rows[it.idx];
      check(row.formed.empty(), "flat rows: a word claim in Frobenius form");
      for (size_t pos = 0; pos < row.dense.size(); ++pos)
        if (row.dense[pos] != f_.zero())
          a.push_back(Llc{ci, pos, row.dense[pos]});
      for (const auto &[pos, k] : row.terms) a.push_back(Llc{ci, pos, k});
      for (const auto &pt : row.parts) {
        if (pt.coefs != nullptr) {
          // Its form TWIST alone: add_coefficients at the unit weight.
          if constexpr (PackingStage<F>::kCoefficients) {
            const Coefs &cf = *pt.coefs;
            std::vector<Elt> w(cf.st->d, f_.zero()), v(cf.groups, f_.zero());
            w[pt.twist] = pt.scale;
            cf.st->add_coefficients(f_, w.data(), cf.c.data(), cf.c.size(),
                                    cf.groups, v.data());
            cf.at.each([&](size_t g, size_t at, size_t n) {
              for (size_t i = 0; i < n; ++i)
                a.push_back(Llc{ci, at + i, v[g + i]});
            });
          }
          continue;
        }
        if (pt.alpha != nullptr) {
          const auto v = product_part(pt, pt.scale);
          pt.at.each([&](size_t y, size_t at, size_t n) {
            for (size_t i = 0; i < n; ++i)
              a.push_back(Llc{ci, at + i, v[y + i]});
          });
          continue;
        }
        if (pt.w != nullptr) {
          std::vector<Elt> v;
          pt.at.each([&](size_t y, size_t at, size_t n) {
            v.assign(n, f_.zero());
            pt.w->add(v.data(), pt.w0 + y, pt.w0 + y + n, &pt.scale, f_);
            for (size_t i = 0; i < n; ++i) a.push_back(Llc{ci, at + i, v[i]});
          });
          continue;
        }
        pt.at.each([&](size_t y, size_t at, size_t n) {
          for (size_t i = 0; i < n; ++i)
            a.push_back(Llc{ci, at + i, f_.mulf(pt.scale, pt.a[y + i])});
        });
      }
      b.push_back(row.rhs);
      ++ci;
    }
    if (!seen_extra) extra_base = ci;
    if (extra)
      for (const auto &t : extra->a) a.push_back(Llc{extra_base + t.c, t.w, t.k});
  }

  size_t run_begin = 0;

 private:
  // R's storage back to the scratch, when set, once nothing reads the row.
  void retire(Row &r) {
    if (scratch != nullptr) {
      scratch->give_terms(std::move(r.terms));
      scratch->give_dense(std::move(r.dense));
    }
    r = Row{};
  }
  // Whether a row reads node X's region, by structure alone: a term's
  // position, never its coefficient's value, so the routing is a function
  // of the plan.
  bool reads(const Item &it, int x) const {
    if (it.extra) return (extra->nodes.at(it.idx) >> x) & 1;
    const Row &r = rows[it.idx];
    if (r.eq && x == l_.bits) return true;
    if ((r.nodes >> x) & 1) return true;
    const auto &rg = l_.region[size_t(x)];
    for (const auto &[pos, k] : r.terms)
      if (pos >= rg.off && pos < rg.off + rg.n) return true;
    for (const auto &pt : r.parts)
      if (pt.at.meets(rg.off, rg.off + rg.n)) return true;
    for (const auto &fm : r.formed)
      if (fm.base == l_.stages[size_t(x)].b) return true;
    return false;
  }
  // TO[at[y]] += C W[w0 + y] (W[w0 + y] when C is null) over the entries
  // of PT's positions, W its input weights (InputWeights::add).
  void add_weights(Elt *to, const Part &pt, const Elt *c) const {
    typename InputWeights<F>::Cursor cur(c);
    pt.at.each([&](size_t y, size_t pos, size_t n) {
      pt.w->add(to + pos, pt.w0 + y, pt.w0 + y + n, cur, f_);
    });
  }
  // TO[at[y]] += C a[y] (a[y] when C is null) over AT's entries. Each run
  // through local pointers: an element store may alias anything (its
  // vector type), which would reload the captured pointers at each entry.
  void add_at(Elt *to, const Positions &at, const Elt *a, const Elt *c) const {
    const F &f = f_;
    at.each([&](size_t y, size_t pos, size_t n) {
      Elt *const t = to + pos;
      const Elt *const s = a + y;
      if (c == nullptr) {
        for (size_t i = 0; i < n; ++i) f.add(t[i], s[i]);
      } else {
        const Elt k = *c;
        for (size_t i = 0; i < n; ++i) f.add(t[i], f.mulf(k, s[i]));
      }
    });
  }
  // COEFF[at[y]] += C_i a_i[y] over the parts PS (scales CS), the parts of
  // one position list fused: per y one unreduced sum of the list's
  // products and one reduction. Under a runner (util/parallel.h) a list
  // runs in chunks by position range (Positions::cuts), so no coefficient
  // is written by two chunks. The chunks follow from the public layout
  // only. Field sums are exact, so COEFF is the same in both modes, and the
  // same as the parts added one at a time.
  void add_parts(Elt *coeff, const std::vector<const Part *> &ps,
                 const std::vector<Elt> &cs) const {
    // The parts' position lists in their first part's order.
    std::vector<std::pair<Positions, std::vector<size_t>>> lists;
    for (size_t i = 0; i < ps.size(); ++i) {
      size_t l = 0;
      while (l < lists.size() && !(lists[l].first == ps[i]->at)) ++l;
      if (l == lists.size()) lists.push_back({ps[i]->at, {}});
      lists[l].second.push_back(i);
    }
    for (const auto &[positions, idx] : lists) {
      const Positions &at = positions;
      const size_t ny = at.size();
      std::vector<const Elt *> a;
      std::vector<Elt> c;
      // Weights parts (a GKR input row's), each added from its tables.
      std::vector<std::pair<const Part *, const Elt *>> ws;
      // Product parts (bit_phase.h) of one alpha: their sum C_j
      // Frob^-k_j(alpha[y]) is one GF(2)-linear map of alpha[y]
      // (twist_sum), materialized once and fused as a part of scale one.
      std::vector<std::pair<const Elt *, std::vector<std::pair<size_t, Elt>>>>
          prods;
      for (size_t j : idx) {
        const Part &p = *ps[j];
        if (p.w != nullptr) {
          ws.push_back({&p, &cs[j]});
          continue;
        }
        if (p.alpha == nullptr) {
          a.push_back(p.a);
          c.push_back(cs[j]);
          continue;
        }
        size_t q = 0;
        while (q < prods.size() && prods[q].first != p.alpha) ++q;
        if (q == prods.size()) prods.push_back({p.alpha, {}});
        prods[q].second.push_back({p.twist, cs[j]});
      }
      // Each written in its chunks (util/parallel.h's Buffer).
      std::deque<parallel::Buffer<Elt>> mats;
      for (const auto &[alpha, terms] : prods) {
        const LinearMap<F> lm = twist_sum(f_, terms);
        mats.emplace_back(ny);
        Elt *v = mats.back().data();
        parallel::for_chunks(ny, parallel::grain_for(ny, parallel::kChunks),
                             [&](size_t b, size_t e) {
                               lm.apply(alpha + b, v + b, e - b);
                             });
        a.push_back(v);
        c.push_back(f_.one());
      }
      const size_t np = a.size();
      // A lone part has one product per y.
      // The weights parts over the positions [LO, HI), each with a cursor
      // of its own (InputWeights::Cursor).
      auto add_ws = [&](size_t lo, size_t hi) {
        for (const auto &[p, cp] : ws) {
          typename InputWeights<F>::Cursor cur(cp);
          at.each_in(lo, hi, [&](size_t y, size_t pos, size_t n) {
            p->w->add(coeff + pos, p->w0 + y, p->w0 + y + n, cur, f_);
          });
        }
      };
      auto add_run = [&](size_t y, size_t pos, size_t n) {
        if (np == 0) return;
        if (np == 1) {
          for (size_t i = 0; i < n; ++i)
            f_.add(coeff[pos + i], f_.mulf(c[0], a[0][y + i]));
          return;
        }
        for (size_t i = 0; i < n; ++i) {
          typename F::Accum acc{};
          for (size_t j = 0; j < np; ++j) f_.mac(acc, c[j], a[j][y + i]);
          f_.add(coeff[pos + i], f_.reduce(acc));
        }
      };
      const size_t nq =
          parallel::chunks(ny, parallel::grain_for(ny, parallel::kChunks));
      if (nq < 2) {
        at.each(add_run);
        add_ws(0, std::numeric_limits<size_t>::max());
        continue;
      }
      const std::vector<size_t> cut = at.cuts(nq);
      parallel::for_each(nq, 1, [&](size_t q) {
        at.each_in(cut[q], cut[q + 1], add_run);
        add_ws(cut[q], cut[q + 1]);
      });
    }
  }
  // The coefficient parts among PS (scales CS) into COEFF, removed from PS:
  // per kept stage (Coefs) the weight w_k of its form k, the sum of its
  // parts' scales, then sum_k w_k a_k[g] by add_coefficients
  // (StageCoefficients) at its group words.
  void add_coefs(Elt *coeff, std::vector<const Part *> &ps,
                 std::vector<Elt> &cs) const {
    if constexpr (PackingStage<F>::kCoefficients) {
      std::vector<std::pair<const Coefs *, std::vector<Elt>>> ws;
      size_t kept = 0;
      for (size_t i = 0; i < ps.size(); ++i) {
        const Part &p = *ps[i];
        if (p.coefs == nullptr) {
          ps[kept] = ps[i];
          cs[kept] = cs[i];
          ++kept;
          continue;
        }
        size_t q = 0;
        while (q < ws.size() && ws[q].first != p.coefs) ++q;
        if (q == ws.size())
          ws.push_back({p.coefs, std::vector<Elt>(p.coefs->st->d, f_.zero())});
        f_.add(ws[q].second[p.twist], cs[i]);
      }
      ps.resize(kept);
      cs.resize(kept);
      // One buffer for every kept stage, cleared for each (on whole huge
      // pages when large, parallel::Buffer).
      parallel::Buffer<Elt> v;
      for (const auto &[cf, w] : ws) {
        v.clear();
        parallel::fill(v, cf->groups, f_.zero());
        cf->st->add_coefficients(f_, w.data(), cf->c.data(), cf->c.size(),
                                 cf->groups, v.data());
        add_at(coeff, cf->at, v.data(), nullptr);
      }
    } else {
      check(ps.empty() || std::none_of(ps.begin(), ps.end(),
                                       [](const Part *p) { return p->coefs; }),
            "coefficient parts without add_coefficients");
    }
  }
  // The verifier's product parts whose positions all lie in one root
  // child's region: moved from PS (scales CS) into R.products, by claim.
  void defer_products(Root &r, std::vector<const Part *> &ps,
                      std::vector<Elt> &cs) const {
    const size_t none = r.children.size();
    // Each position list's root child, or NONE.
    std::vector<std::pair<Positions, size_t>> child_of;
    size_t kept = 0;
    for (size_t i = 0; i < ps.size(); ++i) {
      const Part &p = *ps[i];
      size_t ci = none;
      if (p.alpha != nullptr && p.at.size() > 0) {
        size_t q = 0;
        while (q < child_of.size() && !(child_of[q].first == p.at)) ++q;
        if (q == child_of.size()) {
          size_t c = none;
          for (size_t k = 0; k < none; ++k) {
            const auto &rg = l_.region[size_t(r.children[k])];
            if (p.at.within(rg.off, rg.off + rg.n)) c = k;
          }
          child_of.push_back({p.at, c});
        }
        ci = child_of[q].second;
      }
      if (ci == none) {
        ps[kept] = ps[i];
        cs[kept] = cs[i];
        ++kept;
        continue;
      }
      auto &list = r.products[ci];
      size_t q = 0;
      while (q < list.size() &&
             !(list[q].at == p.at && list[q].alpha == p.alpha))
        ++q;
      if (q == list.size()) list.push_back({p.at, p.alpha, {}});
      list[q].terms.push_back({p.twist, cs[i]});
    }
    ps.resize(kept);
    cs.resize(kept);
  }
  // A root child's product parts PP of one claim into its Ligero
  // coefficients V (characteristic 2). Word y at coordinate i = at[y] - off
  // (group i / d, position j = i % d) adds M_j(T(alpha[y])), with T = sum C
  // Frob^-k (twist_sum) its coefficient and M_j the stage's map
  // (StageCoefficients): one composed GF(2)-linear map per word, in place
  // of T into the root's coefficients and M_j after. Field sums are exact,
  // so V is the same.
  void add_products(const StageCoefficients<F> &sc, const PackingStage<F> &st,
                    const typename TreeLayout<F>::Region &rg,
                    const typename Root::Products &pp, Elt *v) const {
    const size_t d = st.d;
    // The composed maps' columns: M_j of T's.
    const std::vector<Elt> tc = twist_columns(f_, pp.terms);
    std::vector<Elt> col(tc.size());
    std::vector<LinearMap<F>> m;
    m.reserve(d);
    for (size_t j = 0; j < d; ++j) {
      sc.map(j).apply(tc.data(), col.data(), tc.size());
      m.push_back(LinearMap<F>::of_columns(f_, col.data()));
    }
    add_word_maps(f_, m, rg.off, pp.at, pp.alpha, v);
  }
  // A product part's coefficients times C: C Frob^-twist(alpha[y]).
  std::vector<Elt> product_part(const Part &pt, const Elt &c) const {
    const size_t ny = pt.at.size();
    std::vector<Elt> v(ny);
    const LinearMap<F> lm = twist_sum(f_, {{pt.twist, c}});
    parallel::for_chunks(ny, parallel::grain_for(ny, parallel::kChunks),
                         [&](size_t b, size_t e) {
                           lm.apply(pt.alpha + b, v.data() + b, e - b);
                         });
    return v;
  }
  // <a, W> on the prover's values.
  Elt dot(const Positions &at, const Elt *a,
          const TreeValues<F> &vals) const {
    typename F::Accum acc{};
    vals.each(at, 0, at.size(), [&](size_t y, const Elt *v, size_t n) {
      for (size_t i = 0; i < n; ++i) f_.mac(acc, a[y + i], v[i]);
    });
    return f_.reduce(acc);
  }
  // A Frobenius-form claim's value on the prover's values.
  Elt formed_value(const Formed &fm, const TreeValues<F> &vals) const {
    Elt z = f_.zero();
    for (size_t k = 0; k < fm.a.size(); ++k)
      f_.add(z, frobenius_power_ct(f_, f_.mulf(fm.c[k], dot(fm.at, fm.a[k], vals)),
                                   fm.base * k));
    return z;
  }
  Elt mask_value(int x, size_t k, const TreeValues<F> &vals) const {
    const auto &st = l_.stages[size_t(x)];
    const size_t at = l_.mask_L[size_t(x)];
    if (st.squaring_chain()) return vals.own()[at + st.sigma(k)];
    const auto mask = vals.prefix();
    Elt s = f_.zero();
    for (size_t i = 0; i < st.m; ++i)
      f_.add(s, f_.mulf(st.gamma[i], mask[at + k * st.m + i]));
    return s;
  }
  // sigma_k's terms in the measurement row.
  void add_mask(int x, size_t k,
                std::vector<std::pair<size_t, Elt>> &terms) const {
    const auto &st = l_.stages[size_t(x)];
    const size_t at = l_.mask_L[size_t(x)];
    if (st.squaring_chain()) {
      terms.push_back({at + st.sigma(k), f_.one()});
      return;
    }
    for (size_t i = 0; i < st.m; ++i)
      terms.push_back({at + k * st.m + i, st.gamma[i]});
  }
  // TO[pos] += C DENSE[pos] (DENSE[pos] when C is null) over DENSE's
  // positions, in chunks under a runner.
  void add_dense(Elt *to, const parallel::Buffer<Elt> &dense,
                 const Elt *c) const {
    const size_t n = dense.size();
    parallel::for_chunks(n, parallel::grain_for(n, parallel::kChunks),
                         [&](size_t b, size_t e) {
                           if (c == nullptr) {
                             for (size_t pos = b; pos < e; ++pos)
                               f_.add(to[pos], dense[pos]);
                           } else {
                             for (size_t pos = b; pos < e; ++pos)
                               f_.add(to[pos], f_.mulf(*c, dense[pos]));
                           }
                         });
  }
  // The mask's twist -phi^k(sigma_k): its terms in the remainder row.
  void add_mask_twist(int x, size_t k,
                      std::vector<std::pair<size_t, Elt>> &terms) const {
    const auto &st = l_.stages[size_t(x)];
    const size_t at = l_.mask_L[size_t(x)];
    if (st.squaring_chain()) {
      terms.push_back({at + st.twist(k), f_.one()});  // characteristic 2
      return;
    }
    for (size_t i = 0; i < st.m; ++i)
      terms.push_back({at + k * st.m + i, f_.negf(st.gamma_phi[k * st.m + i])});
  }

  const F &f_;
  const TreeLayout<F> &l_;
  BitPlaneDots<F> planes_;
  std::vector<Elt> gamma_twist_;  // [k * 16 + j] = Frob^k(gamma_j)
  // The parts optimization's stored forms, which measurement rows point
  // into (a deque: its elements never move).
  std::deque<std::vector<Elt>> forms_;
  // The verifier's kept stage coefficients, which coefficient parts point
  // into (a deque likewise).
  std::deque<Coefs> coefs_;
};

// The front end's form (DomainProfile::single_hand, ::product_free):
//   single_hand   GKR is the single-hand sumcheck with a linear terminal
//                 (sumcheck/single_hand.h): 2 logw + 4 pads per layer and
//                 no product constraint;
//   product_free  no constraint of the domain is a product.
struct FrontEnd {
  bool single_hand = false;
  bool product_free = false;
};

// The pads of a circuit's GKR in the form FE.
template <class F>
size_t gkr_pad_size(const Circuit<F> &c, const FrontEnd &fe) {
  return fe.single_hand ? SingleHand<F>::pad_size(c)
                        : ZkCommon<F>::pad_size(c);
}

// One domain's circuit, layout and Ligero parameters, shared by its prover
// and verifier.
template <class F, class Hash>
struct TreePlan {
  using Elt = typename F::Elt;
  const Circuit<F> *c = nullptr;
  const PackingTree *tree = nullptr;
  TreeInputs in;
  size_t rate = 0, nreq = 0, block_enc = 0;
  std::unique_ptr<TreeLayout<F>> layout;
  std::unique_ptr<LigeroParam<F, Hash>> param;
  std::vector<LigeroQuadraticConstraint> lqc;  // committed indices
  size_t nq = 0;
  // Whether the domain runs GKR; without it the circuit has no layers and
  // no input row is proved.
  bool gkr = true;
  // The front end's form, and with the single-hand sumcheck the circuit's
  // decoded terms.
  FrontEnd fe;
  std::unique_ptr<typename SingleHand<F>::Index> single;
  // A second GKR instance of the domain (the circuit of a link in the
  // exponent on its binary domain, link.h), whose rows follow the first
  // instance's and precede the domain's own rows after GKR: SECOND_LAYERS
  // layer rows, which read the root's pads, and one input row, which reads
  // the nodes SECOND_INPUT (bit i: node i) beside them. Set before route.
  bool second = false;
  size_t second_layers = 0;
  uint64_t second_input = 0;

  TreePlan(const F &f, const Circuit<F> &circ, const PackingTree &t,
           TreeInputs inputs, size_t r, size_t queries, size_t be,
           LigeroMode mode = {}, bool unpacked_s0 = false, bool with_gkr = true,
           FrontEnd front = {},
           std::unique_ptr<typename SingleHand<F>::Index> stored = nullptr)
      : c(&circ), tree(&t), in(std::move(inputs)), rate(r), nreq(queries),
        gkr(with_gkr), fe(front) {
    check(gkr || circ.nl == 0, "a domain without GKR has a layerless circuit");
    // With the single-hand sumcheck, the circuit's index: STORED, a loaded
    // runtime file's, or built from the circuit's terms.
    if (fe.single_hand && gkr && stored != nullptr) {
      single = std::move(stored);
    } else if (fe.single_hand && gkr) {
      // A circuit of a provisional pass has its layers' shapes and no
      // terms: its plan proves nothing.
      bool terms = true;
      for (const auto &layer : circ.l) terms = terms && layer.quad != nullptr;
      if (terms) single = SingleHand<F>::index(circ, f);
    }
    const size_t gkr_pads = gkr_pad_size(circ, fe);
    // The layout with its rows unaligned, which sizes them.
    layout = std::make_unique<TreeLayout<F>>(f, t, in, circ.ninputs,
                                             circ.npub_in, gkr_pads, 0,
                                             unpacked_s0, fe.product_free);
    // Quadratic constraints: one per layer (none with the single-hand
    // sumcheck), the squaring chains (none under the Frobenius response),
    // the input products.
    const size_t layer_products = fe.single_hand ? 0 : circ.nl;
    const size_t chain_products = layout->frobenius() ? 0 : layout->nquad;
    nq = layer_products + chain_products + circ.input_products.size();
    auto mk = [&](size_t nw, size_t b) {
      return b == 0 ? LigeroParam<F, Hash>(nw, nq, rate, nreq, mode)
                    : LigeroParam<F, Hash>(nw, nq, rate, nreq, b, mode);
    };
    if (t.nodes[0].children.empty()) {
      param = std::make_unique<LigeroParam<F, Hash>>(mk(layout->nw, be));
    } else {
      const auto p0 = mk(layout->nw, be);
      layout = std::make_unique<TreeLayout<F>>(
          f, t, in, circ.ninputs, circ.npub_in, gkr_pads, p0.w, unpacked_s0,
          fe.product_free, layout.get());
      param = std::make_unique<LigeroParam<F, Hash>>(mk(layout->nw, p0.block_enc));
    }
    block_enc = param->block_enc;
    // Quadratic constraints: layers, squaring chains (bottom-up), input
    // products.
    const TreeLayout<F> &l = *layout;
    std::vector<LigeroQuadraticConstraint> q(nq);
    if (!fe.single_hand) ZkCommon<F>::setup_lqc(circ, q, l.pad_L);
    size_t at = layer_products;
    if (!l.frobenius())
      for (const auto &[x0, y0] : l.chain_relations())
        q.at(at++) = {x0, x0, y0};
    for (const auto &p : circ.input_products) {
      for (size_t i : p)
        check(i >= circ.npub_in && l.input_L[i] != TreeLayout<F>::kNone &&
                  l.node_of(l.input_L[i]) == 0 && l.input_L[i] < l.own,
              "an input product reads a packed input");
      q.at(at++) = {l.input_L[p[0]], l.input_L[p[1]], l.input_L[p[2]]};
    }
    check(at == nq, "quadratic constraint count");
    for (auto &x : q) {
      x.x = l.committed(x.x);
      x.y = l.committed(x.y);
      x.z = l.committed(x.z);
    }
    lqc = std::move(q);
  }
  // Per node, the rows its stage combines (index 0 unused), by the
  // routing's structure (TreeRows::reads), from the nodes each of the
  // domain's rows after GKR reads (EXTRA_NODES, ExtraRows::nodes). The GKR
  // rows read the root's pads; the input row reads its private inputs'
  // nodes and, with packed bits, the bit node; a domain without GKR has
  // neither. A stage replaces the rows reading its node by the remainder,
  // which reads every other node they read, and its d measurement rows,
  // which read its parent's region (the groups) and nodes whose stages
  // have run.
  std::vector<size_t> routed;
  void route(const std::vector<uint64_t> &extra_nodes) {
    const TreeLayout<F> &l = *layout;
    std::vector<uint64_t> live(c->nl, uint64_t(1));
    if (gkr) {
      uint64_t input = 1;
      in.each_run(c->npub_in, [&](size_t, size_t, int node) {
        input |= uint64_t(1) << node;
      });
      if (l.bits >= 0) input |= uint64_t(1) << l.bits;
      live.push_back(input);
    }
    if (second) {
      live.insert(live.end(), second_layers, uint64_t(1));
      live.push_back(second_input | uint64_t(1));
    }
    live.insert(live.end(), extra_nodes.begin(), extra_nodes.end());
    routed.assign(tree->nodes.size(), 0);
    for (int x : tree->inner()) {
      const uint64_t bx = uint64_t(1) << x;
      std::vector<uint64_t> next;
      uint64_t rem = 0;
      for (uint64_t r : live) {
        if ((r & bx) == 0) {
          next.push_back(r);
          continue;
        }
        rem |= r;
        ++routed[size_t(x)];
      }
      if (routed[size_t(x)] == 0) continue;
      next.push_back(rem & ~bx);
      const uint64_t meas =
          uint64_t(1) | (uint64_t(1) << tree->nodes[size_t(x)].parent);
      next.insert(next.end(), l.stages[size_t(x)].d, meas);
      live = std::move(next);
    }
  }
  // The points whose stream a proof over this plan extends, in transcript
  // order, with the row slots each is extended by, after EXTRA rows of the
  // domain's own: the slots start at the GKR rows (one per layer), the
  // input row (both absent without GKR), a second instance's rows
  // (SECOND) and EXTRA; a stage that combines
  // rows (two or more routed, ROUTED) draws one weight per routed slot, and every stage replaces its
  // first by the remainder and d measurement rows (d more slots); the root
  // draws one weight per slot; the Frobenius response, after the root, one
  // per squaring-chain relation; Ligero's linear test, one per row (the
  // root's measurements, its combined row and the Frobenius response's two
  // rows, or every slot when the root has no children).
  // Under the polynomial opening test the first point is its batching
  // challenge (ligero.batch, on the main transcript after the roots), which
  // draws POLY_S + 1 elements per batched row and repetition.
  std::vector<std::pair<std::string, size_t>> stream_rows(size_t extra) const {
    std::vector<std::pair<std::string, size_t>> out;
    if (param->mode.polynomial())
      out.push_back({"ligero.batch", param->mode.ldt_reps * param->nldt *
                                         (param->mode.poly_s + 1)});
    size_t slots =
        c->nl + (gkr ? 1 : 0) + (second ? second_layers + 1 : 0) + extra;
    for (int x : tree->inner()) {
      if (routed.at(size_t(x)) > 1)
        out.push_back({"stage:" + std::to_string(x), slots});
      slots += layout->stages[size_t(x)].d;
    }
    // The evaluation test (LigeroMode::poly_evaluation) draws gamma, one
    // element per witness row (LigeroParam::ngamma), with alphal; its rho
    // and rounds' challenges are points of one element.
    const size_t with_alphal = param->ngamma();
    // The Frobenius response, after the root: one challenge per
    // squaring-chain relation, and two rows of the linear test of their
    // own.
    const size_t frob = layout->frobenius() ? 2 : 0;
    if (tree->nodes[0].children.empty()) {
      check(frob == 0, "a Frobenius response without a packing stage");
      out.push_back({"ligero.alphal", slots + with_alphal});
    } else {
      out.push_back({"root", slots});
      if (frob != 0) out.push_back({"frobenius", layout->nquad});
      out.push_back({"ligero.alphal", root_m() + 1 + frob + with_alphal});
    }
    return out;
  }
  size_t prefix_rows() const {
    return param->w ? layout->prefix_padded / param->w : 0;
  }
  // The stages' measurements below the root, then the Frobenius response.
  size_t packed_m() const {
    size_t n = layout->frobenius() ? 1 : 0;
    for (int x : tree->inner()) n += layout->stages[size_t(x)].d;
    return n;
  }
  size_t root_m() const {
    size_t n = 0;
    for (int c : layout->packed_children()) n += layout->stages[size_t(c)].d;
    return n;
  }
};

// sum_i W[i] pub[i] over the inputs B <= i < E outside [SKIP_BEGIN,
// SKIP_END) (a link's uncommitted inputs), W formed in runs.
template <class F>
typename F::Elt input_binding(const InputWeights<F> &w, const Dense<F> &pub,
                              size_t b, size_t e, size_t skip_begin,
                              size_t skip_end, const F &f) {
  constexpr size_t kRun = 1024;
  std::vector<typename F::Elt> v(std::min(kRun, e > b ? e - b : 0));
  typename F::Elt s = f.zero();
  for (size_t i = b; i < e; i += kRun) {
    const size_t n = std::min(kRun, e - i);
    w.fill(i, i + n, v.data(), f);
    for (size_t j = 0; j < n; ++j)
      if (i + j < skip_begin || i + j >= skip_end)
        f.add(s, f.mulf(v[j], pub.at(i + j)));
  }
  return s;
}

// The input row's weights that a test sets to zero (TreeTestHooks).
template <class F>
void zero_input_weights(const TreeLayout<F> &l, InputWeights<F> &weights,
                        const F &f) {
  if (l.test_hooks.zero_inputs == nullptr) return;
  for (size_t z : *l.test_hooks.zero_inputs) weights.zero(z, f);
}

// The GKR rows (zk_common.h) and the input row over L.
template <class F, class Hash>
void gkr_rows(const TreePlan<F, Hash> &plan, const Dense<F> &pub,
              const Proof<F> &proof, const ProofAux<F> *aux,
              BasicTranscript<Hash> &ts, Challenge<F> &ch, TreeRows<F> &rows,
              const F &f) {
  using Llc = LigeroLinearConstraint<F>;
  const Circuit<F> &c = *plan.c;
  const TreeLayout<F> &l = *plan.layout;
  std::vector<Llc> a;
  std::vector<typename F::Elt> b;
  size_t ci = 0;
  GkrTrace trace(F::kCharacteristicTwo ? "bin" : "odd");
  std::optional<typename ZkCommon<F>::InputClaim> in_claim;
  trace.step("rows.layers", 0, 0, -1, c.nl, [&] {
    in_claim.emplace(ZkCommon<F>::layer_constraints(c, proof, aux, a, b, ts,
                                                    l.pad_L, f, ch, ci));
    rows.add_sparse(a, b, 0);
  });
  const auto &in = *in_claim;
  // The input row, on the private inputs outside the packed run. Its
  // weights eq0 + alpha eq1 are two tensors (InputWeights), eq1's high
  // table scaled by alpha.
  typename TreeRows<F>::Row row;
  using IW = InputWeights<F>;
  row.weights = std::make_unique<IW>(c.ninputs, IW::split(in.logv));
  trace.step("rows.eq", 0, 0, -1, c.ninputs, [&] {
    if (c.ninputs == 0) return;
    row.weights->add_tensor(IW::eq_tables(in.g[0], in.logv, c.ninputs, f));
    typename IW::Tensor t1 = IW::eq_tables(in.g[1], in.logv, c.ninputs, f);
    for (auto &x : t1.hi) f.mul(x, in.alpha);
    row.weights->add_tensor(std::move(t1));
  });
  zero_input_weights(l, *row.weights, f);
  const size_t rb = std::max(plan.in.run_begin, c.npub_in),
               re = std::max(plan.in.run_end, rb);
  row.add_inputs(l.input_L, c.npub_in, std::min(rb, c.ninputs), f.one());
  row.add_inputs(l.input_L, re, c.ninputs, f.one());
  const typename F::Elt pub_binding =
      input_binding(*row.weights, pub, 0, c.npub_in, 0, 0, f);
  const size_t claim_pad_m1 = in.pi - 3;  // PadLayout(0).ovp_poly_pad(0, 0)
  row.terms.push_back({claim_pad_m1 + 0, f.mone()});
  row.terms.push_back({claim_pad_m1 + 1, f.negf(in.alpha)});
  row.rhs = f.subf(in.got, pub_binding);
  row.eq = plan.in.run_end > plan.in.run_begin;
  rows.eq.logv = in.logv;
  rows.eq.g0 = in.g[0];
  rows.eq.g1 = in.g[1];
  rows.eq.alpha = in.alpha;
  rows.run_begin = plan.in.run_begin;
  rows.rows.push_back(std::move(row));
  rows.order.push_back({false, rows.rows.size() - 1});
}

// The step of a link in the exponent (link.h) after its odd domain's
// single-hand sumcheck: the circuit's inputs [BEGIN, BEGIN + N), which
// the domain does not commit (they lie among the circuit's public inputs,
// with no public value), the L position MASK_L of the mask R, and RUN,
// which on the transcript after the sumcheck and the inputs' weights w_s
// draws eta, absorbs the prover's message mu = eta <w_s, s> + R and the
// rest of the link's messages, and returns (eta, mu). The input row is
// then eta <w_u, u> + eta <w_pads, pads> - R = eta known - mu.
template <class F, class Hash>
struct LinkStep {
  using Elt = typename F::Elt;
  size_t begin = 0, n = 0;
  size_t mask_L = 0;
  std::function<std::pair<Elt, Elt>(BasicTranscript<Hash> &,
                                    const std::vector<Elt> &)>
      run;
};

// The rows of the single-hand sumcheck (zk_single_hand.h) and the input
// row over L, on the messages MSG. The input row weighs every private
// input, the packed bits among them, at its L position (the bit node's
// stage forms them as it does any row's), by the replay's input weights or
// AUX, the prover's (InputWeights), which the row takes. CUT: the
// verifier's GKR rounds segment (SingleHand::replay).
template <class F, class Hash>
void gkr_rows_single(const TreePlan<F, Hash> &plan, const Dense<F> &pub,
                     const std::vector<typename F::Elt> &msg,
                     InputWeights<F> *aux,
                     BasicTranscript<Hash> &ts, TreeRows<F> &rows,
                     const F &f, const LinkStep<F, Hash> *link = nullptr,
                     IssuedRounds *cut = nullptr) {
  using Llc = LigeroLinearConstraint<F>;
  const Circuit<F> &c = *plan.c;
  const TreeLayout<F> &l = *plan.layout;
  check(plan.single != nullptr, "single-hand GKR without its index");
  check(msg.size() == SingleHand<F>::message_size(c),
        "single-hand GKR messages");
  std::vector<Llc> a;
  std::vector<typename F::Elt> b;
  size_t ci = 0;
  GkrTrace trace(F::kCharacteristicTwo ? "bin" : "odd");
  // The replay's working vectors are the scratch's when set
  // (prover_scratch.h).
  DomainScratch<F> *const scratch = rows.scratch;
  std::optional<typename ZkSingleHand<F>::InputClaim> in_claim;
  trace.step("rows.layers", 0, 0, -1, c.nl, [&] {
    in_claim.emplace(ZkSingleHand<F>::constraints(
        c, *plan.single, msg.data(), aux, a, b, ts, l.pad_L, f, ci,
        scratch != nullptr ? &scratch->gkr : nullptr, cut));
    rows.add_sparse(a, b, 0);
  });
  auto &in = *in_claim;
  typename TreeRows<F>::Row row;
  row.weights = std::make_unique<InputWeights<F>>(
      std::move(aux != nullptr ? *aux : in.weights));
  // The working vectors (the prover's rounds' and the replay's): kept from
  // the scratch's second use on; in its first, every one goes.
  if (scratch != nullptr && !scratch->keep()) scratch->gkr = {};
  check(row.weights->size() >= c.ninputs, "single-hand GKR input weights");
  zero_input_weights(l, *row.weights, f);
  // A link's uncommitted inputs enter through its message.
  const typename F::Elt pub_binding = input_binding(
      *row.weights, pub, 0, c.npub_in, link != nullptr ? link->begin : 0,
      link != nullptr ? link->begin + link->n : 0, f);
  row.terms = std::move(in.pads);
  row.rhs = f.subf(in.known, pub_binding);
  typename F::Elt scale = f.one();
  if (link != nullptr) {
    check(link->begin + link->n <= c.npub_in, "a link's inputs are uncommitted");
    std::vector<typename F::Elt> ws(link->n);
    row.weights->fill(link->begin, link->begin + link->n, ws.data(), f);
    const auto [eta, mu] = link->run(ts, ws);
    scale = eta;
    for (auto &t : row.terms) f.mul(t.second, eta);
    row.terms.push_back({link->mask_L, f.mone()});
    row.rhs = f.subf(f.mulf(eta, row.rhs), mu);
  }
  row.add_inputs(l.input_L, c.npub_in, c.ninputs, scale);
  row.eq = false;
  rows.run_begin = plan.in.run_begin;
  rows.rows.push_back(std::move(row));
  rows.order.push_back({false, rows.rows.size() - 1});
}

// The rows of a second single-hand GKR instance of a domain (TreePlan::
// second; a link's circuit, link.h) on the messages MSG: the circuit C with
// its index IX, whose pads lie at the L positions PAD_L on (in SingleHand's
// layout) and whose private input i lies at the L position INPUT_L[i]; PUB
// holds its public inputs' values. The layer rows go to (A, B), rows 0 on,
// over L; the input row is returned, its weights the replay's or AUX, the
// prover's input weights (InputWeights).
template <class F, class Hash>
typename TreeRows<F>::Row second_gkr_rows(
    const Circuit<F> &c, const typename SingleHand<F>::Index &ix, size_t pad_L,
    const IndexMap &input_L, const Dense<F> &pub,
    const std::vector<typename F::Elt> &msg,
    InputWeights<F> *aux, BasicTranscript<Hash> &ts,
    std::vector<LigeroLinearConstraint<F>> &a, std::vector<typename F::Elt> &b,
    const F &f) {
  check(msg.size() == SingleHand<F>::message_size(c),
        "a second GKR instance's messages");
  check(input_L.size() >= c.ninputs, "a second GKR instance's inputs");
  size_t ci = 0;
  auto in = ZkSingleHand<F>::constraints(c, ix, msg.data(), aux, a, b, ts,
                                         pad_L, f, ci);
  typename TreeRows<F>::Row row;
  row.weights = std::make_unique<InputWeights<F>>(
      std::move(aux != nullptr ? *aux : in.weights));
  check(row.weights->size() >= c.ninputs, "single-hand GKR input weights");
  const typename F::Elt pub_binding =
      input_binding(*row.weights, pub, 0, c.npub_in, 0, 0, f);
  row.terms = std::move(in.pads);
  row.add_inputs(input_L, c.npub_in, c.ninputs, f.one());
  row.rhs = f.subf(in.known, pub_binding);
  row.eq = false;
  return row;
}

// The rows of one proof or verification and the GKR challenges they point
// into (the input row's eq tables read them), kept alive together from GKR
// to the opening.
template <class F>
struct ProofRows {
  ProofRows(const F &f, const TreeLayout<F> &l, size_t nl) : rows(f, l), ch(nl) {}
  TreeRows<F> rows;
  Challenge<F> ch;
};

template <class F, class RSF, class Hash>
class TreeProver : public ProverLayers<F> {
  using super = ProverLayers<F>;
  using typename super::bindings;
  using typename super::inputs;
  using Elt = typename F::Elt;

 public:
  TreeProver(const TreePlan<F, Hash> &plan, const F &f, const RSF &rsf)
      : ProverLayers<F>(f), plan_(plan), c_(*plan.c), f_(f), rsf_(rsf),
        pad_(c_.nl) {}

  void commit(ZkProof<F, Hash> &zkp, const Dense<F> &W,
              BasicTranscript<Hash> &tp, RandomEngine &rng) {
    commit_compute(zkp, W, rng);
    commit_write(zkp, tp);
  }
  // The commitment's computation (the words, the tableau, the Merkle tree),
  // which touches no transcript.
  void commit_compute(ZkProof<F, Hash> &zkp, const Dense<F> &W,
                      RandomEngine &rng) {
    fill_committed(W, rng);
    check(values_.committed.size() == zkp.param.nw, "committed witness size");
    if (scratch != nullptr) {
      lp_ = std::make_unique<LigeroProver<F, RSF, Hash>>(
          zkp.param, std::move(scratch->tableau));
      lp_->a_buffer = &scratch->region;
    } else {
      lp_ = std::make_unique<LigeroProver<F, RSF, Hash>>(zkp.param);
    }
    lp_->commit_compute(zkp.com, values_.committed.data(),
                        plan_.layout->prefix_padded, plan_.lqc.data(), rsf_,
                        rng, f_);
  }
  // The commitment's transcript writes: the layout's binding, then the root.
  void commit_write(ZkProof<F, Hash> &zkp, BasicTranscript<Hash> &tp) {
    check(lp_ != nullptr, "must run commit_compute before commit_write");
    plan_.layout->bind(tp);
    lp_->commit_write(zkp.com, tp);
  }

  // List-radius Ligero: the low-degree round of this commitment, after
  // every commitment (zk_prover.h's ldt_commit).
  void ldt_commit(ZkProof<F, Hash> &zkp, BasicTranscript<Hash> &tp) {
    check(lp_ != nullptr, "must run commit before ldt_commit");
    lp_->ldt_commit(zkp.com_proof, tp, f_);
  }

  bool prove(ZkProof<F, Hash> &zkp, const Dense<F> &W,
             BasicTranscript<Hash> &tsp, const ExtraRows<F> &extra) {
    auto rows = new_rows();
    if (!prove_gkr(zkp, W, tsp, *rows)) return false;
    return prove_rest(zkp, tsp, extra, *rows);
  }
  // The rows of one proof (prove_gkr's, then prove_rest's).
  std::unique_ptr<ProofRows<F>> new_rows() const {
    auto rows = std::make_unique<ProofRows<F>>(f_, *plan_.layout, c_.nl);
    rows->rows.routed = &plan_.routed;
    return rows;
  }
  // GKR on TST and its rows into ROWS; nothing without GKR. False when the
  // circuit is unsatisfied and require_satisfied holds.
  bool prove_gkr(ZkProof<F, Hash> &zkp, const Dense<F> &W,
                 BasicTranscript<Hash> &tsp, ProofRows<F> &pr) {
    check(lp_ != nullptr, "must run commit before prove");
    if (!plan_.gkr) return true;
    Challenge<F> &ch = pr.ch;
    TreeRows<F> &rows = pr.rows;
    ZkCommon<F>::initialize_sumcheck_fiat_shamir(tsp, c_, f_);
    BasicTranscript<Hash> tst = tsp.clone();
    inputs in;
    auto gkr = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.gkr.eval" : "odd.gkr.eval");
    // The single-hand sumcheck only reads its layers, so it evaluates on W
    // itself; the two-hand prover's rounds write the input layer, so it
    // evaluates on a copy.
    auto V = plan_.fe.single_hand
                 ? super::eval_circuit(&in, &c_, W, f_)
                 : super::eval_circuit(&in, &c_, W.clone(), f_);
    if (V == nullptr) return false;
    for (size_t i = 0; this->require_satisfied && i < V->n1_; ++i)
      if (V->v_[i] != f_.zero()) return false;
    gkr = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.gkr.sumcheck" : "odd.gkr.sumcheck");
    if (plan_.fe.single_hand) {
      // The single-hand sumcheck on W, masked by the committed pads, then
      // its rows on TSP under the prover's input weights. Its working
      // vectors are the scratch's when set (prover_scratch.h).
      InputWeights<F> weights;
      SingleHand<F>::prove(c_, *plan_.single, in,
                           &values_.own()[plan_.layout->pad_L],
                           zkp.single_hand, weights, tst, f_,
                           this->require_satisfied, &W,
                           scratch != nullptr ? &scratch->gkr : nullptr);
      gkr = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.gkr.rows" : "odd.gkr.rows");
      gkr_rows_single(plan_, W, zkp.single_hand, &weights, tsp, rows, f_,
                      link_step);
      return true;
    }
    check(link_step == nullptr, "a link needs the single-hand sumcheck");
    bindings bnd;
    ProofAux<F> aux(c_.nl);
    TranscriptSumcheck<F, Hash> tsts(tst, f_);
    super::prove(&zkp.proof, &pad_, &c_, in, &aux, bnd, tsts, f_);
    gkr = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.gkr.rows" : "odd.gkr.rows");
    gkr_rows(plan_, W, zkp.proof, &aux, tsp, ch, rows, f_);
    return true;
  }
  // The domain's own rows, the packing stages, the root and the Ligero
  // opening, on TSP.
  bool prove_rest(ZkProof<F, Hash> &zkp, BasicTranscript<Hash> &tsp,
                  const ExtraRows<F> &extra, ProofRows<F> &pr) {
    check(lp_ != nullptr, "must run commit before prove");
    TreeRows<F> &rows = pr.rows;
    const TreeLayout<F> &l = *plan_.layout;
    rows.add_extra(extra);
    zkp.packed_m.clear();
    auto pack = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.pack.stages" : "odd.pack.stages");
    for (int x : plan_.tree->inner()) {
      std::vector<Elt> m;
      if (rows.stage(x, tsp, &values_, m))
        zkp.packed_m.insert(zkp.packed_m.end(), m.begin(), m.end());
    }
    pack.reset();
    if (plan_.tree->nodes[0].children.empty()) {
      check(!l.frobenius(), "a Frobenius response without a packing stage");
      std::vector<LigeroLinearConstraint<F>> a;
      std::vector<Elt> b;
      size_t base = 0;
      rows.flat(a, b, base);
      // L and committed indices agree without a prefix or words.
      for (auto &t : a) t.w = l.committed(t.w);
      typename LigeroProver<F, RSF, Hash>::Accumulator acc =
          [&](Elt *A, const Elt *alphal) {
            if (!extra.accumulate) return;
            std::vector<Elt> tmp(l.L, f_.zero());
            extra.accumulate(tmp.data(), alphal + base);
            for (size_t i = 0; i < l.L; ++i)
              if (tmp[i] != f_.zero()) f_.add(A[l.committed(i)], tmp[i]);
          };
      lp_->prove(zkp.com_proof, tsp, b.size(), a.size(), a.data(),
                 plan_.lqc.data(), rsf_, f_, &acc);
      keep_tableau();
      if (scratch != nullptr && !scratch->keep()) release(scratch->region);
      return true;
    }
    pack = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.pack.root" : "odd.pack.root");
    auto r = rows.root(tsp);
    auto measure =
        std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "root.measure"));
    rows.root_measure(r, values_.committed, zkp.extension_m);
    measure.reset();
    pack.reset();
    tsp.write(zkp.extension_m.data(), 1, zkp.extension_m.size(), f_);
    // The Frobenius response after the root: its two rows are linear rows
    // of the opening test after the root's.
    const size_t first = zkp.extension_m.size() + 1;
    typename TreeRows<F>::FrobeniusRows fr;
    std::vector<Elt> fb;
    if (l.frobenius()) {
      if constexpr (F::kCharacteristicTwo) {
        Elt resp;
        fr = rows.frobenius(tsp, &values_, resp, fb);
        zkp.packed_m.push_back(resp);
      } else {
        // The Frobenius response is characteristic 2's: an odd domain's
        // squaring chains keep their product constraints.
        check(false, "a Frobenius response in an odd-characteristic domain");
      }
    }
    typename LigeroProver<F, RSF, Hash>::Accumulator acc =
        [&](Elt *out, const Elt *alpha) {
          rows.root_accumulate(r, out, alpha);
          if (!fb.empty()) rows.frobenius_accumulate(fr, out, alpha + first);
        };
    lp_->prove(zkp.com_proof, tsp, first + fb.size(), 0, nullptr,
               plan_.lqc.data(), rsf_, f_, &acc);
    keep_tableau();
    if (scratch != nullptr && scratch->keep())
      scratch->combination = std::move(r.coeff);
    if (scratch != nullptr && !scratch->keep()) release(scratch->region);
    return true;
  }

  // The prover's working buffers (prover_scratch.h), when set: the Ligero
  // inner-product vector and tableau, and the single-hand sumcheck's
  // working vectors and input weights.
  DomainScratch<F> *scratch = nullptr;
  // The step of the domain's link in the exponent, when it has one.
  const LinkStep<F, Hash> *link_step = nullptr;

 private:
  // The Ligero tableau's memory back to the scratch once the proof is done
  // with it, from the scratch's second proof on (DomainScratch::keep).
  void keep_tableau() {
    if (scratch != nullptr && scratch->keep())
      scratch->tableau = lp_->release_tableau();
  }
  // The committed vector and the words that a proof reads after it, from
  // the circuit's inputs W and the masks and pads drawn from RNG (VALUES_).
  void fill_committed(const Dense<F> &W, RandomEngine &rng) {
    const TreeLayout<F> &l = *plan_.layout;
    // The phase timers (util/prover_profile.h): the words'
    // layout and packing until the Ligero commitment.
    auto pack = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.pack.witness" : "odd.pack.witness");
    auto sub_phase =
        std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "pack.w.inputs"));
    const Elt *const w = W.v_.data();
    values_.assign(l, w, f_);
    const auto own = values_.own();
    // The root's own inputs, into its cells.
    parallel::for_chunks(
        l.pad_L, parallel::grain_for(l.pad_L, parallel::kChunks),
        [&](size_t b, size_t e) {
          values_.each(b, e - b, [&](size_t k, const Elt *v, size_t n) {
            std::copy_n(v, n, &own[b + k]);
          });
        });
    // The witness checks accumulate bits and fail once (ct.h), in chunks
    // under a runner (util/parallel.h), each chunk's verdict combined in
    // chunk order.
    uint64_t bits_ok = 1, sub_ok = 1;
    {
      const size_t rb = plan_.in.run_begin, n = plan_.in.run_end - rb;
      const size_t grain = parallel::grain_for(n, parallel::kChunks);
      std::vector<uint64_t> ok(parallel::chunks(n, grain), 1);
      parallel::for_chunks(n, grain, [&, w](size_t b, size_t e) {
        uint64_t c = 1;
        for (size_t i = b; i < e; ++i) c &= ct::is_bit(f_, w[rb + i]);
        ok[b / grain] = c;
      });
      for (uint64_t c : ok) bits_ok &= c;
    }
    check(bits_ok != 0, "packed input is not a bit");
    sub_phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "pack.w.masks"));
    fill_pad(rng, l.pad_L);
    // Squaring-chain masks (bottom-up), then subfield masks (prefix
    // order).
    for (int x : plan_.tree->bottom_up()) {
      const auto &st = l.stages[size_t(x)];
      if (!st.squaring_chain()) continue;
      const size_t base = l.mask_L[size_t(x)];
      for (size_t k = 0; k < st.d; ++k) own[base + st.sigma(k)] = rng.elt(f_);
      for (size_t k = 1; k < st.d; ++k) {
        Elt s = own[base + st.sigma(k)];
        for (size_t j = 1; j <= st.squarings(k); ++j) {
          s = f_.mulf(s, s);
          own[base + st.chain_cell(k, j)] = s;
        }
      }
    }
    if (l.frobenius()) {
      const Elt r = rng.elt(f_);
      own[l.frob_L] = r;
      own[l.frob_L + 1] = f_.mulf(r, r);
      if (l.test_hooks.wrong_square) f_.add(own[l.frob_L + 1], f_.one());
    }
    if (l.test_hooks.wrong_chain != SIZE_MAX)
      f_.add(own[l.chain_relations().at(l.test_hooks.wrong_chain).second],
             f_.one());
    const auto prefix = values_.prefix();
    for (size_t i = 0; i < l.prefix; ++i)
      prefix[l.prefix_L + i] = rng.subfield_elt(f_);
    // Composed views' virtual coordinates, top-down from the word.
    sub_phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "pack.w.views"));
    for (const auto &v : l.views)
      for (size_t m = v.path.size(); m-- > 0;) {
        const auto &st = l.stages[size_t(v.path[m])];
        const size_t n = v.degree / st.t;
        Elt *const to = values_.stored(v.at[m], n * st.d);
        const Elt *const from =
            m + 1 < v.path.size() ? values_.stored(v.at[m + 1], n) : nullptr;
        for (size_t q = 0; q < n; ++q) {
          const Elt p = from != nullptr ? from[q] : w[v.target];
          st.coordinates(f_, p, to + q * st.d);
        }
      }
    // Words, bottom-up; the root children's into the commitment.
    sub_phase.reset();
    for (int x : plan_.tree->bottom_up()) {
      const auto &st = l.stages[size_t(x)];
      const auto &rg = l.region[size_t(x)];
      const auto &sub = SubfieldInfo<F>::get(f_, st.b);
      const bool bit = x == l.bits;
      auto phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "pack.w.check"));
      // An intermediate node's region holds only its children's words
      // (and zeros), in its subfield by construction: the check
      // optimization skips it. The check guards the honest witness only,
      // which the proof does not need: a test-only self-check
      // (test_switches.h), in chunks under a runner, each chunk's verdict
      // combined in chunk order.
      const bool skip = !plan_.tree->nodes[size_t(x)].declared &&
                        test_switches().stage_opt_on(StageOpt::kCheck);
      if (!bit && !skip && test_switches().subfield_check) {
        const size_t grain = parallel::grain_for(rg.n, parallel::kChunks);
        std::vector<uint64_t> ok(parallel::chunks(rg.n, grain), 1);
        parallel::for_chunks(rg.n, grain, [&](size_t b, size_t e) {
          uint64_t c = 1;
          values_.each(rg.off + b, e - b,
                       [&](size_t, const Elt *v, size_t n) {
                         for (size_t i = 0; i < n; ++i)
                           c &= sub.contains_bit(f_, v[i]);
                       });
          ok[b / grain] = c;
        });
        for (uint64_t c : ok) sub_ok &= c;
      }
      phase = std::make_unique<profiling::Scope>(GH_TREE_KEY(F, "pack.w.words"));
      check(sub_ok != 0, "a packed value lies outside its subfield");
      const bool top = plan_.tree->nodes[size_t(x)].parent == 0;
      if (top && l.flat[size_t(x)]) {
        Elt *const to = values_.committed.data() + l.flat_at[size_t(x)];
        values_.each(rg.off, rg.n, [&](size_t k, const Elt *v, size_t n) {
          std::copy_n(v, n, to + k);
        });
        continue;
      }
      // The groups in chunks under a runner (util/parallel.h): a group
      // reads its node's region and writes its word, in the parent's region
      // or the commitment, and the unaliased groups' words are distinct.
      const bool legacy = top && st.legacy_root;
      const bool checked = test_switches().stage_opt_on(StageOpt::kPack);
      if (legacy) (void)ExtensionBasis<F>::get(f_);
      parallel::for_chunks(
          rg.groups, parallel::grain_for(rg.groups, parallel::kChunks),
          [&](size_t g0, size_t g1) {
            std::vector<Elt> buf(st.d);
            size_t piece = 0;
            auto word = [&](size_t g) {
              const size_t lo = g * st.d;
              const size_t n = std::min(st.d, rg.n - lo);
              const Elt *const src =
                  values_.read(rg.off + lo, n, buf.data(), piece);
              Elt p;
              if (legacy) {
                const auto &eb = ExtensionBasis<F>::get(f_);
                p = f_.zero();
                for (size_t j = 0; j < n; ++j)
                  eb.pack_coordinate(p, j, src[j], f_);
              } else if (checked) {
                p = st.pack_checked(f_, src, n);
              } else {
                p = st.pack(f_, src, n);
              }
              return p;
            };
            rg.each_word(g0, g1, [&](size_t g, size_t at, size_t n) {
              Elt *const to = top ? values_.committed.data() + at
                                  : values_.stored(at, n);
              for (size_t i = 0; i < n; ++i) to[i] = word(g + i);
            });
          });
    }
  }
  // zk_prover.h's fill_pad, writing the pads at L position AT. With the
  // single-hand sumcheck: per layer the rounds' pads, p_A and p_B uniform,
  // p_AB their product and p_D uniform.
  void fill_pad(RandomEngine &rng, size_t at) {
    const auto own = values_.own();
    if (plan_.fe.single_hand) {
      using SH = SingleHand<F>;
      for (size_t i = 0; i < c_.nl; ++i) {
        const size_t logw = c_.l[i].logw;
        for (size_t j = 0; j < SH::pad_ab(logw); ++j)
          own[at + j] = rng.elt(f_);
        own[at + SH::pad_ab(logw)] = f_.mulf(own[at + SH::pad_a(logw)],
                                             own[at + SH::pad_b(logw)]);
        own[at + SH::pad_d(logw)] = rng.elt(f_);
        at += SH::pads(logw);
      }
      return;
    }
    for (size_t i = 0; i < c_.nl; ++i) {
      for (size_t j = 0; j < c_.logc; ++j)
        for (size_t k = 0; k < 4; ++k) {
          if (k != 1) {
            Elt r = rng.elt(f_);
            pad_.l[i].cp[j].t_[k] = r;
            own[at++] = r;
          } else {
            pad_.l[i].cp[j].t_[k] = f_.zero();
          }
        }
      for (size_t j = 0; j < c_.l[i].logw; ++j)
        for (size_t h = 0; h < 2; ++h)
          for (size_t k = 0; k < 3; ++k) {
            if (k != 1) {
              Elt r = rng.elt(f_);
              pad_.l[i].hp[h][j].t_[k] = r;
              own[at++] = r;
            } else {
              pad_.l[i].hp[h][j].t_[k] = f_.zero();
            }
          }
      for (size_t k = 0; k < 2; ++k) {
        Elt r = rng.elt(f_);
        pad_.l[i].wc[k] = r;
        own[at++] = r;
      }
      own[at++] = f_.mulf(pad_.l[i].wc[0], pad_.l[i].wc[1]);
    }
  }

  const TreePlan<F, Hash> &plan_;
  const Circuit<F> &c_;
  const F &f_;
  const RSF &rsf_;
  Proof<F> pad_;
  TreeValues<F> values_;
  std::unique_ptr<LigeroProver<F, RSF, Hash>> lp_;
};

template <class F, class RSF, class Hash>
class TreeVerifier {
  using Elt = typename F::Elt;

 public:
  TreeVerifier(const TreePlan<F, Hash> &plan, const RSF &rsf, const F &f)
      : plan_(plan), rsf_(rsf), f_(f) {}
  // The step of the domain's link in the exponent, when it has one.
  const LinkStep<F, Hash> *link_step = nullptr;

  void recv_commitment(const ZkProof<F, Hash> &zk,
                       BasicTranscript<Hash> &t) const {
    plan_.layout->bind(t);
    LigeroVerifier<F, RSF, Hash>::receive_commitment(zk.com, t);
  }

  // List-radius Ligero: the low-degree round (zk_verifier.h's recv_ldt).
  // TRACE, when set, as LigeroVerifier::receive_ldt's.
  void recv_ldt(const ZkProof<F, Hash> &zk, BasicTranscript<Hash> &t,
                LigeroTrace<Hash> *trace = nullptr) {
    LigeroVerifier<F, RSF, Hash>::receive_ldt(*plan_.param, zk.com_proof, t,
                                              u_ldt_, f_, trace);
    have_ldt_ = true;
  }

  bool verify(const ZkProof<F, Hash> &zk, const Dense<F> &pub,
              BasicTranscript<Hash> &tv, const ExtraRows<F> &extra) const {
    auto rows = new_rows();
    verify_gkr(zk, pub, tv, *rows);
    return verify_rest(zk, tv, extra, *rows);
  }
  std::unique_ptr<ProofRows<F>> new_rows() const {
    auto rows = std::make_unique<ProofRows<F>>(f_, *plan_.layout, plan_.c->nl);
    rows->rows.routed = &plan_.routed;
    return rows;
  }
  // GKR's rows on TV into ROWS; nothing without GKR. ZEROS, when set,
  // receives the record of the sumcheck preamble's zero run
  // (ZkCommon::initialize_sumcheck_fiat_shamir). ROUNDS, when set, the
  // single-hand rounds' segment (SingleHand::replay's cut).
  void verify_gkr(const ZkProof<F, Hash> &zk, const Dense<F> &pub,
                  BasicTranscript<Hash> &tv, ProofRows<F> &pr,
                  ZeroRunRecord *zeros = nullptr,
                  IssuedRounds *rounds = nullptr) const {
    if (!plan_.gkr) return;
    const Circuit<F> &c = *plan_.c;
    Challenge<F> &ch = pr.ch;
    TreeRows<F> &rows = pr.rows;
    profiling::Scope sc(F::kCharacteristicTwo ? "bin.v.gkr" : "odd.v.gkr");
    ZkCommon<F>::initialize_sumcheck_fiat_shamir(tv, c, f_, zeros);
    if (plan_.fe.single_hand) {
      gkr_rows_single(plan_, pub, zk.single_hand,
                      static_cast<InputWeights<F> *>(nullptr),
                      tv, rows, f_, link_step, rounds);
      return;
    }
    check(rounds == nullptr, "a rounds segment needs the single-hand sumcheck");
    check(link_step == nullptr, "a link needs the single-hand sumcheck");
    gkr_rows(plan_, pub, zk.proof,
             static_cast<const ProofAux<F> *>(nullptr), tv, ch, rows, f_);
  }
  // The domain's own rows, the packing stages, the root and the Ligero
  // check, on TV. TRACE, when set, as LigeroVerifier::verify's.
  bool verify_rest(const ZkProof<F, Hash> &zk, BasicTranscript<Hash> &tv,
                   const ExtraRows<F> &extra, ProofRows<F> &pr,
                   LigeroTrace<Hash> *trace = nullptr) const {
    TreeRows<F> &rows = pr.rows;
    const TreeLayout<F> &l = *plan_.layout;
    if (zk.packed_m.size() != plan_.packed_m() ||
        zk.extension_m.size() != plan_.root_m())
      return false;
    rows.add_extra(extra);
    size_t at = 0;
    auto pack = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.v.pack.stages" : "odd.v.pack.stages");
    for (int x : plan_.tree->inner()) {
      const size_t d = l.stages[size_t(x)].d;
      std::vector<Elt> m(zk.packed_m.begin() + long(at),
                         zk.packed_m.begin() + long(at + d));
      if (rows.stage(x, tv, nullptr, m)) at += d;
    }
    // The Frobenius response comes after the root (its element is the
    // packed measurements' last).
    const size_t frob_at = at;
    if (l.frobenius()) {
      if (at >= zk.packed_m.size()) return false;
      ++at;
    }
    pack.reset();
    if (at != zk.packed_m.size()) return false;
    const char *why = "";
    if (plan_.tree->nodes[0].children.empty()) {
      std::vector<LigeroLinearConstraint<F>> a;
      std::vector<Elt> b;
      size_t base = 0;
      rows.flat(a, b, base);
      for (auto &t : a) t.w = l.committed(t.w);
      typename LigeroVerifier<F, RSF, Hash>::Accumulator acc =
          [&](Elt *A, const Elt *alphal) {
            if (!extra.accumulate) return;
            std::vector<Elt> tmp(l.L, f_.zero());
            extra.accumulate(tmp.data(), alphal + base);
            for (size_t i = 0; i < l.L; ++i)
              if (tmp[i] != f_.zero()) f_.add(A[l.committed(i)], tmp[i]);
          };
      check(linear_rows(extra.n) == b.size(), "the linear test's rows");
      const bool ok = LigeroVerifier<F, RSF, Hash>::verify(
          &why, *plan_.param, zk.com, zk.com_proof, tv, b.size(), a.size(),
          a.data(), b.data(), plan_.lqc.data(), rsf_, f_, &acc, 0, ldt(),
          trace, ligero_a(rows));
      return ok;
    }
    pack = std::make_unique<profiling::Scope>(F::kCharacteristicTwo ? "bin.v.pack.root" : "odd.v.pack.root");
    // The verifier measures nothing: the root children's coefficients come
    // without their forms (root_accumulate).
    const auto r = rows.root(tv, false);
    tv.write(zk.extension_m.data(), 1, zk.extension_m.size(), f_);
    auto rhs = rows.root_rhs(r, zk.extension_m);
    // The Frobenius response after the root: its two rows are linear rows
    // of the opening test after the root's.
    const size_t first = rhs.size();
    typename TreeRows<F>::FrobeniusRows fr;
    if (l.frobenius()) {
      if constexpr (F::kCharacteristicTwo) {
        Elt resp = zk.packed_m[frob_at];
        fr = rows.frobenius(tv, nullptr, resp, rhs);
      } else {
        // As the prover's: no odd-characteristic layout has the response.
        check(false, "a Frobenius response in an odd-characteristic domain");
      }
    }
    pack.reset();
    const bool frob = rhs.size() > first;
    typename LigeroVerifier<F, RSF, Hash>::Accumulator acc =
        [&](Elt *out, const Elt *alpha) {
          rows.root_accumulate(r, out, alpha);
          if (frob) rows.frobenius_accumulate(fr, out, alpha + first);
        };
    check(linear_rows(extra.n) == rhs.size(), "the linear test's rows");
    const bool ok = LigeroVerifier<F, RSF, Hash>::verify(
        &why, *plan_.param, zk.com, zk.com_proof, tv, rhs.size(), 0, nullptr,
        rhs.data(), plan_.lqc.data(), rsf_, f_, &acc, 0, ldt(), trace,
        ligero_a(rows));
    return ok;
  }

 private:
  // The Ligero inner-product vector's storage: the scratch's region
  // buffer, which no stage uses once the stages are done (as the prover's,
  // LigeroProver::a_buffer); none without a scratch.
  static parallel::Buffer<Elt> *ligero_a(TreeRows<F> &rows) {
    return rows.scratch != nullptr ? &rows.scratch->region : nullptr;
  }
  const std::vector<Elt> *ldt() const { return have_ldt_ ? &u_ldt_ : nullptr; }
  // The linear rows the plan fixes for Ligero's constraint point
  // (TreePlan::stream_rows' ligero.alphal, gamma's rows left out) after
  // EXTRA rows of the domain's own: the verifier's rows are these, so the
  // grant the compiler exports (DomainPlan::constraint_grant) is the one
  // the verifier's point has.
  size_t linear_rows(size_t extra) const {
    for (const auto &[nm, n] : plan_.stream_rows(extra))
      if (nm == "ligero.alphal") return n - plan_.param->ngamma();
    return SIZE_MAX;
  }
  const TreePlan<F, Hash> &plan_;
  const RSF &rsf_;
  const F &f_;
  std::vector<Elt> u_ldt_;
  bool have_ldt_ = false;
};

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_TREE_ZK_H_
