// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the work of a batch, counted by its kernels; the placement cost
// prices the counts at the field's measured rates.
//
// A batch's prover and verifier work per proof is its BatchKernel's
// reduce:
//   - the masked skip (field_skip.h): its first round (field operands, or
//     the bit-sliced kernels on the operand lanes), its rounds and terminal
//     values, and the verifier's rows, instance weights and opening row;
//   - the operand map (view_map.h, batch.h): the prover's operands from the
//     table words and the verifier's forms on them (BatchOperands::
//     map_work).
// Both are counted by running the code over CountingField<F>
// (counting_field.h), so the counts follow it. The map runs once, at its
// size. The skip's work is a function of the relation, the width and the
// instances only, exactly a sum of terms (skip_terms), each the trip count
// of one of its loops: the instances, the live rows (the first round's,
// ceil(n / w)), 2^logs, the round pairs (each round's sums and folds stop
// at the live rows) and the logs rounds, the verifier's round claims
// growing a round at a time, and the prover's eq weights in two factors
// (sumcheck/eq_weights.h): the factors' entries, the one table's entries,
// the halvings' sums, the first round's blocks or products, and the
// rounds' blocks. skip_ops runs it at small sizes (and small eq blocks,
// so that they reach two factors), solves for the terms'
// parts, checks them on every size, and evaluates them at the batch's
// instances. The bit-sliced
// kernels' byte-lane steps, which no field operation counts, come from
// their loops' trip counts (BatchOperands::lane_work).
//
// The counts are part of the compiler's input: the placement prices them,
// so a change to a counted kernel's mix of field operations (a product
// reduced once instead of per term, a mac in place of a mul and an add)
// changes the placements, and with them the programs and the proofs. A
// counted kernel may change its operations only with its counts following
// it (exactly, here) and the programs shown unchanged against the
// kernel's previous counts; a cheaper implementation of one operation
// belongs in the field, below the count.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_OP_COUNTS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_OP_COUNTS_H_

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/batch.h"
#include "gordiehowe/compiler/bit_skip.h"
#include "gordiehowe/compiler/counting_field.h"
#include "gordiehowe/compiler/field_skip.h"
#include "random/transcript.h"
#include "sumcheck/boolean_skip.h"
#include "util/panic.h"

namespace proofs::gordiehowe::compiler {

namespace op_counts_internal {

// The rounds of the skip of UNITS (instances; bit-sliced: 64-bit lanes,
// 64 instances each) at WIDTH.
inline size_t logs_of(size_t units, SkipKind kind, unsigned width) {
  const size_t rows = kind == SkipKind::kField ? units : units * 64;
  size_t n = 1, logs = 0;
  while (n * width < rows) {
    n *= 2;
    ++logs;
  }
  return logs;
}

// The shapes the eq weights' loops follow: EqWeights<F>::kMinBlock, the
// first round's tile when the operands bind ranges of rows
// (MaskedFieldSkip<F>::kBindTile), and whether they do
// (SkipOperands::binds_rows).
struct SkipShape {
  size_t min_block;
  size_t bind_tile;
  bool binds_rows;
};

// The terms the skip's work at UNITS is a sum of, each times a constant
// of the relation and the width: 1, the instances, the live rows (the
// first round's), 2^logs, the round pairs (each round's sums and folds,
// MaskedFieldSkip::prove's pairs), logs and logs^2; and the eq weights'
// loops (sumcheck/eq_weights.h), as EqWeights and MaskedFieldSkip::prove
// run them: the factors' entries, 2^h + 2^(logs - h), h = ceil(logs / 2)
// (Eqs: a product and a difference per entry but the first); the one
// table's entries, a product each (flatten: at the start when lo has
// fewer than min_block entries, else at the halving that takes it there);
// the halvings' sums, an addition each; while two factors, the first
// round's blocks, ceil(live / lo), each block's sum per point times its
// factor (eq_blocks: the field operands, the runtime bit skip's portable
// kernel), or a product per live row (the chi skip's kernels, eq_span);
// and the rounds' blocks while two factors, ceil(half / lo) a round
// (MaskedFieldSkip::block_sums), the bound first round's tiles splitting
// blocks longer than bind_tile.
// Two gaps between these counts and the kernels that run. The runtime bit
// skip's NEON kernel (bit_skip.h, ARM) takes the first round's weights as
// products per row (eq_span) where its portable kernel, which skip_at
// counts, takes a product per block. And skip_at runs without a runner
// (util/parallel.h), one chunk per loop: under a runner the chunks also
// split blocks, a product or a block's reduce and mac more per split.
inline std::vector<double> skip_terms(size_t units, SkipKind kind,
                                      unsigned width, const SkipShape &sh) {
  const size_t instances = kind == SkipKind::kField ? units : units * 64;
  const size_t logs = logs_of(units, kind, width);
  const size_t live = (instances + width - 1) / width;
  size_t pairs = 0;
  for (size_t m = size_t(1) << logs, l = live; m > 1; m /= 2) {
    const size_t half = std::min(m / 2, (l + 1) / 2);
    pairs += half;
    l = half;
  }
  // The eq weights: lo's entries, 0 once one table; hi's; the table's.
  const size_t h = (logs + 1) / 2;
  size_t lo = size_t(1) << h, hi = size_t(1) << (logs - h), flat = 0;
  const double factors = double(lo + hi);
  double table = 0, halvings = 0, first = 0, blocks = 0;
  auto flatten = [&] {
    flat = lo * hi;
    table += double(flat);
    lo = 0;
  };
  auto halve = [&] {
    size_t &v = flat != 0 ? flat : lo;
    v /= 2;
    halvings += double(v);
    if (flat == 0 && lo < sh.min_block) flatten();
  };
  auto ceil_div = [](size_t a, size_t b) { return (a + b - 1) / b; };
  if (lo < sh.min_block) flatten();
  const size_t n = size_t(1) << logs;
  const size_t live0 = std::min(n, live);
  if (flat == 0)
    first = kind == SkipKind::kBitChi ? double(live0)
                                      : double(ceil_div(live0, lo));
  size_t m = n, l = live0;
  if (m > 1) halve();
  bool bound = m > 1 && sh.binds_rows;
  while (m > 1) {
    const size_t half = std::min(m / 2, (l + 1) / 2);
    if (flat == 0)
      blocks += double(
          ceil_div(half, bound ? std::min(lo, sh.bind_tile) : lo));
    bound = false;
    if (m >= 4) halve();
    l = half;
    m /= 2;
  }
  return {1.0, double(instances), double(live), std::ldexp(1.0, int(logs)),
          double(pairs), double(logs), double(logs) * double(logs),
          factors, table, halvings, first, blocks};
}

// The skip's field operations at UNITS, run over CF on zero operands, at
// least MIN_BLOCK eq weights per block (EqWeights).
template <class F, class Hash>
OpCounts skip_at(const CountingField<F> &cf,
                 const FieldRelation<CountingField<F>> &rel, SkipKind kind,
                 size_t units, unsigned width,
                 size_t min_block = EqWeights<CountingField<F>>::kMinBlock) {
  using CF = CountingField<F>;
  using Elt = typename F::Elt;
  const size_t instances = kind == SkipKind::kField ? units : units * 64;
  MaskedFieldSkip<CF> sk(cf, rel, instances, width);
  sk.eq_min_block = min_block;
  // The pads' values do not change the counts: nonzero values below 256,
  // which every field holds (a form of many monomials has more pads than a
  // small prime has elements).
  std::vector<Elt> pads(sk.layout.count);
  for (size_t i = 0; i < pads.size(); ++i)
    pads[i] = cf.of_scalar(i % 255 + 1);
  static const uint8_t kLabel[] = "gordiehowe.op-counts";
  const BasicProofSeed<Hash> seed{};
  BasicTranscript<Hash> tp(kLabel, sizeof(kLabel) - 1, seed);
  BasicTranscript<Hash> tv(kLabel, sizeof(kLabel) - 1, seed);
  // The kernels' constructions (skip domains, tables) are not per proof.
  if constexpr (!F::kCharacteristicTwo) {
    check(kind == SkipKind::kField, "batch op counts: a bit skip off GF(2^k)");
    const FieldSkipOperands<CF> first(std::vector<std::vector<Elt>>(
        instances, std::vector<Elt>(rel.operands, cf.zero())));
    cf.counts() = OpCounts{};
    const auto proof = sk.prove(first, tp, pads.data());
    auto ctx = sk.rows_of(proof, tv, 0);
    (void)sk.instance_weights(ctx);
    sk.opening_row(ctx, cf.zero(), 0);
  } else {
    std::unique_ptr<SkipOperands<CF>> first;
    std::unique_ptr<RuntimeBooleanSkip<CF>> run;
    std::unique_ptr<BasicBooleanSkip<CF, SkipChi>> chi;
    if (kind == SkipKind::kField) {
      first = std::make_unique<FieldSkipOperands<CF>>(
          std::vector<std::vector<Elt>>(
              instances, std::vector<Elt>(rel.operands, cf.zero())));
    } else if (kind == SkipKind::kBitChi) {
      chi = std::make_unique<BasicBooleanSkip<CF, SkipChi>>(cf, width);
    } else {
      std::vector<std::vector<unsigned>> monos;
      for (const auto &m : rel.monomials) monos.push_back(m.ops);
      run = std::make_unique<RuntimeBooleanSkip<CF>>(cf, rel.operands, monos,
                                                     width);
    }
    cf.counts() = OpCounts{};
    if (chi) {
      first = std::make_unique<BitSkipOperands<CF, SkipChi>>(
          *chi, chi->rows(std::vector<SkipWord>(units, SkipWord{0, 0, 0})));
    } else if (run) {
      size_t n = 0;
      auto rows =
          run->rows(std::vector<uint64_t>(units * rel.operands, 0), n);
      first = std::make_unique<RuntimeBitSkipOperands<CF>>(
          *run, std::move(rows), n);
    }
    const auto proof = sk.prove(*first, tp, pads.data());
    auto ctx = sk.rows_of(proof, tv, 0);
    (void)sk.instance_weights(ctx);
    if (chi) (void)chi->bit_basis(ctx.r);
    if (run) (void)run->bit_basis(ctx.r);
    sk.opening_row(ctx, cf.zero(), 0);
  }
  return cf.counts();
}

// The rank of ROWS (whole numbers below 2^53) modulo 2^61 - 1.
inline size_t terms_rank(const std::vector<std::vector<double>> &rows) {
  constexpr uint64_t p = (uint64_t(1) << 61) - 1;
  auto mul = [](uint64_t a, uint64_t b) {
    const unsigned __int128 x = (unsigned __int128)a * b;
    const uint64_t r = uint64_t(x & p) + uint64_t(x >> 61);
    return r >= p ? r - p : r;
  };
  std::vector<std::vector<uint64_t>> m;
  for (const auto &r : rows) {
    m.emplace_back();
    for (double x : r) m.back().push_back(uint64_t(x) % p);
  }
  size_t rank = 0;
  for (size_t c = 0; !m.empty() && c < m[0].size(); ++c) {
    size_t q = rank;
    while (q < m.size() && m[q][c] == 0) ++q;
    if (q == m.size()) continue;
    std::swap(m[rank], m[q]);
    // The pivot's inverse, x^(p - 2).
    uint64_t inv = 1, b = m[rank][c];
    for (uint64_t e = p - 2; e != 0; e >>= 1, b = mul(b, b))
      if (e & 1) inv = mul(inv, b);
    for (size_t i = rank + 1; i < m.size(); ++i) {
      const uint64_t k = mul(m[i][c], inv);
      for (size_t j = c; j < m[i].size(); ++j)
        m[i][j] = (m[i][j] + p - mul(k, m[rank][j])) % p;
    }
    ++rank;
  }
  return rank;
}

}  // namespace op_counts_internal

// The masked skip's field operations at UNITS (instances; bit-sliced:
// lanes): the parts of skip_terms (the verifier's round claims grow by D
// terms a round, so logs^2), solved by least squares from runs at small
// sizes and checked exactly on every one of them (a mismatch fails the
// compile: the kernel's work is then not of that form).
template <class F, class Hash>
OpCounts skip_ops(const CountingField<F> &cf,
                  const FieldRelation<CountingField<F>> &rel, SkipKind kind,
                  size_t units, unsigned width) {
  using op_counts_internal::skip_at;
  using op_counts_internal::skip_terms;
  using CF = CountingField<F>;
  // The operands skip_at counts: only the runtime bit skip binds ranges of
  // rows, on its portable kernels (RuntimeBitSkipOperands::binds_rows),
  // and only in characteristic 2.
  bool binds = false;
  if constexpr (F::kCharacteristicTwo)
    binds = kind == SkipKind::kBitRuntime &&
            RuntimeBooleanSkip<CF>::kNeonBytes == 0;
  auto shape = [&](size_t min_block) {
    return op_counts_internal::SkipShape{
        min_block, MaskedFieldSkip<CF>::kBindTile, binds};
  };
  // The most units at LOGS rounds.
  auto at = [&](size_t logs) {
    return kind == SkipKind::kField
               ? size_t(width) << logs
               : std::max<size_t>((size_t(width) << logs) / 64, 1);
  };
  // The candidate samples by rounds l from 0 to 12: at blocks of at least
  // 4 weights (small sizes reach two factors; a block's work does not
  // depend on the limit) full, a unit short, 3/4 and just over 1/2 full,
  // and full at 8 and 16. The samples: the smallest candidates that raise
  // the terms' rank (exact, modulo 2^61 - 1) to its value over all
  // candidates and kMinBlock, then the four smallest others, which check
  // the fit.
  using Sizes = std::vector<std::pair<size_t, size_t>>;
  Sizes cand;
  for (size_t l = 0; l <= 12; ++l)
    for (const auto &s : Sizes{{at(l), 4}, {at(l) - 1, 4}, {at(l) / 4 * 3, 4},
                               {at(l) / 2 + 1, 4}, {at(l), 8}, {at(l), 16}})
      if (s.first >= 1 && std::find(cand.begin(), cand.end(), s) == cand.end())
        cand.push_back(s);
  std::sort(cand.begin(), cand.end());
  auto terms = [&](const Sizes &ss) {
    std::vector<std::vector<double>> r;
    for (const auto &[u, b] : ss)
      r.push_back(skip_terms(u, kind, width, shape(b)));
    return r;
  };
  Sizes all = cand;
  for (size_t l = 0; l <= 12; ++l)
    all.push_back({at(l), EqWeights<CF>::kMinBlock});
  const size_t full = op_counts_internal::terms_rank(terms(all));
  Sizes sizes, rest;
  for (const auto &s : cand) {
    if (sizes.size() < full) {
      sizes.push_back(s);
      if (op_counts_internal::terms_rank(terms(sizes)) == sizes.size())
        continue;
      sizes.pop_back();
    }
    rest.push_back(s);
  }
  check(sizes.size() == full && rest.size() >= 4,
        "batch op counts: the samples miss a term");
  sizes.insert(sizes.end(), rest.begin(), rest.begin() + 4);
  std::vector<OpCounts> c;
  for (const auto &[u, b] : sizes)
    c.push_back(skip_at<F, Hash>(cf, rel, kind, u, width, b));
  // The terms' columns that vary independently over the samples: a term
  // that is a combination of earlier ones (the instances of a bit-sliced
  // batch, 64 / w live rows each, or of width 1) joins them.
  const std::vector<std::vector<double>> rows = terms(sizes);
  std::vector<size_t> cols;
  for (size_t t = 0; t < rows[0].size(); ++t) {
    std::vector<std::vector<double>> sub(rows.size());
    for (size_t i = 0; i < rows.size(); ++i) {
      for (size_t k : cols) sub[i].push_back(rows[i][k]);
      sub[i].push_back(rows[i][t]);
    }
    if (op_counts_internal::terms_rank(sub) > cols.size()) cols.push_back(t);
  }
  // Least squares by the normal equations, in long double.
  auto solve = [&](auto get) {
    const size_t k = cols.size();
    std::vector<std::vector<long double>> m(k,
                                            std::vector<long double>(k + 1));
    for (size_t i = 0; i < rows.size(); ++i)
      for (size_t a = 0; a < k; ++a) {
        for (size_t b = 0; b < k; ++b)
          m[a][b] += (long double)rows[i][cols[a]] * rows[i][cols[b]];
        m[a][k] += (long double)rows[i][cols[a]] * (long double)get(c[i]);
      }
    for (size_t i = 0; i < k; ++i) {
      size_t piv = i;
      for (size_t r = i + 1; r < k; ++r)
        if (std::fabs(m[r][i]) > std::fabs(m[piv][i])) piv = r;
      std::swap(m[i], m[piv]);
      check(m[i][i] != 0, "batch op counts: singular skip fit");
      for (size_t r = 0; r < k; ++r) {
        if (r == i) continue;
        const long double q = m[r][i] / m[i][i];
        for (size_t b = i; b <= k; ++b) m[r][b] -= q * m[i][b];
      }
    }
    std::vector<long double> p(k);
    for (size_t i = 0; i < k; ++i) p[i] = m[i][k] / m[i][i];
    return p;
  };
  auto eval = [&](const std::vector<long double> &p, size_t u,
                  const op_counts_internal::SkipShape &shape) {
    const auto t = skip_terms(u, kind, width, shape);
    long double v = 0;
    for (size_t i = 0; i < cols.size(); ++i) v += p[i] * t[cols[i]];
    return std::llround(v);
  };
  OpCounts out;
  auto part = [&](auto get, uint64_t &dst, const char *name) {
    const auto p = solve(get);
    for (size_t i = 0; i < sizes.size(); ++i)
      check(eval(p, sizes[i].first, shape(sizes[i].second)) ==
                (long long)get(c[i]),
            (std::string("batch op counts: the skip's ") + name +
             " count is not a sum of skip_terms")
                .c_str());
    dst = uint64_t(eval(p, units, shape(EqWeights<CF>::kMinBlock)));
  };
  part([](const OpCounts &x) { return x.mul; }, out.mul, "mul");
  part([](const OpCounts &x) { return x.add; }, out.add, "add");
  part([](const OpCounts &x) { return x.mac; }, out.mac, "mac");
  part([](const OpCounts &x) { return x.reduce; }, out.reduce, "reduce");
  part([](const OpCounts &x) { return x.inv; }, out.inv, "inv");
  return out;
}

// The work of one proof of the batch OPS (over CountingField<F>) at skip
// WIDTH: the skip's field operations (skip_ops, its first round of
// BatchOperands::skip_kind),
// the operand map's (BatchOperands::map_work, run once), the byte-lane
// steps (BatchOperands::lane_work) and the opening row's table words.
template <class F, class Hash>
OpCounts batch_ops(const CountingField<F> &cf,
                   std::shared_ptr<const BatchOperands<CountingField<F>>> ops,
                   unsigned width) {
  using CF = CountingField<F>;
  const SkipKind kind = ops->skip_kind();
  FieldRelation<CF> rel = ops->relation(cf.one());
  if (kind == SkipKind::kBitChi) {
    rel.operands = 3;
    rel.monomials = {{cf.one(), {0, 1}}, {cf.one(), {2}}};
    rel.part.clear();
    rel.part_scale.clear();
  }
  const size_t units =
      kind == SkipKind::kField ? ops->instances() : ops->instances() / 64;
  OpCounts c = skip_ops<F, Hash>(cf, rel, kind, units, width);
  cf.counts() = OpCounts{};
  ops->map_work(width);
  const OpCounts m = cf.counts();
  c.mul += m.mul;
  c.add += m.add;
  c.mac += m.mac;
  c.reduce += m.reduce;
  c.inv += m.inv;
  c.map_mul = m.mul;
  c.map_add = m.add;
  c.map_mac = m.mac;
  const OpCounts lanes = ops->lane_work(width);
  c.lane_lookup = lanes.lane_lookup;
  c.lane_mul = lanes.lane_mul;
  c.lane_term = lanes.lane_term;
  c.lin = ops->words();
  return c;
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_OP_COUNTS_H_
