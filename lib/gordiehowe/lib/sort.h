// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: rows sorted by a private key, and the same exchanges applied
// to other rows or undone, as library functions over the core.
//
//   sort_by_key(D, nm, rows, key_bits)   the rows [n, w] in ascending order
//                                         of their first KEY_BITS columns
//                                         (a key, least significant bit
//                                         first), with their route
//   route(D, nm, r, x)                   rows X permuted as the sort permuted
//                                         its rows
//   unroute(D, nm, r, x)                 rows X of the sorted order returned
//                                         to the original one
//
// The sort is Batcher's bitonic network over L = 2^ceil(log2 n) rows (the
// rows past n are padding: key all ones, the rest zero), log2 L (log2 L +
// 1) / 2 stages of L / 2 disjoint comparators each. A comparator of rows
// (lo, hi) exchanges them when key(lo) > key(hi); its direction is public
// (the network's), so which rows meet and in which order is fixed and no
// control flow reads the witness. A stage is three committed values for
// all of its comparators at once:
//
//   NM.s<t>.swap  [L / 2]   swap_c = key(lo_c) > key(hi_c), the sum over
//                           key columns j of lo_j ~hi_j times the
//                           equality of the columns above j (degree
//                           2 KEY_BITS, greater below);
//   NM.s<t>       [L / 2, w] the exchange delta_c = swap_c (lo_c + hi_c)
//                           (XOR; degree 2); the rows after the stage are
//                           the view lo_c + delta_c, hi_c + delta_c;
//   NM.s<t>.key   [L, KEY_BITS] the key columns of those rows, committed
//                           so that the next stage's comparisons read
//                           committed bits (their degree and operands do
//                           not grow with the stages).
//
// Rows no wider than 2 KEY_BITS are committed whole instead, as NM.s<t>
// [L, w] (no more bits than the delta and the key).
//
// A route keeps the comparators and their committed swap bits. route()
// applies its stages in order to other rows and unroute() in reverse (an
// exchange is its own inverse), one committed delta [L / 2, w'] per stage.
// Between stages the rows are views (a column is its input column plus one
// delta per stage). The rows a sort returns are committed once more, as
// NM.rows (an affine predicate), so that what reads them reads committed
// bits; the rows a route or unroute returns stay views, for the caller to
// commit where its use needs committed bits. Cost: per stage L / 2 swap
// bits and, for the sort, min(L w / 2 + L KEY_BITS, L w) bits, then L w
// bits of rows; for a route or unroute L w' / 2 bits per stage.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_SORT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_SORT_H_

#include <bit>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

#include "gordiehowe/core.h"
#include "gordiehowe/domain.h"
#include "gordiehowe/expr.h"

namespace proofs::gordiehowe::lib::sort {

// One stage of a sorting network: comparator c exchanges rows LO[c] and
// HI[c] when SWAP[c] is 1.
template <class F>
struct Stage {
  std::vector<size_t> lo, hi;
  Ref<F, Bit, Committed> swap;
};
// The exchanges a sort made: ROWS rows padded to LANES, its stages in
// order.
template <class F>
struct Route {
  size_t rows = 0, lanes = 0;
  std::vector<Stage<F>> stages;
};
// Rows sorted by key: ROWS [lanes, w], the padding last among equal keys
// only by the network's order, and the route.
template <class F>
struct Sorted {
  Expr<F, Bit> rows;
  Route<F> route;
};

namespace sort_internal {

// X ([n, w] Bit) with zero rows, or rows PAD, appended to LANES rows.
template <class F>
Expr<F, Bit> padded(const Domain<F> &D, const Expr<F, Bit> &x, size_t lanes,
                    const std::vector<uint64_t> &pad_row) {
  const auto d = x.dims();
  if (d.size() != 2) fail("sort: the rows are not [n, w]");
  const size_t n = d[0], w = d[1];
  if (n > lanes) fail("sort: more rows than the route's");
  if (n == lanes) return x;
  std::vector<uint64_t> bits;
  for (size_t r = n; r < lanes; ++r)
    bits.insert(bits.end(), pad_row.begin(), pad_row.end());
  const Expr<F, Bit> pads = D.constant(Bit{}, bits, Shape{lanes - n, w});
  return concat(std::vector<Expr<F, Bit>>{x, pads}, 0);
}

// key(A) > key(B) for rows A and B ([m, w], key the first K columns, least
// significant first), coordinatewise, as NM: the sum over j of a_j ~b_j
// times the equality of the columns above j. The terms are exclusive, so
// their field sum is 0 or 1 (an unchecked bit, bit_from_unchecked), and
// its degree is 2 K: the equalities above j are one product per j, shared
// from the top column down.
template <class F>
Ref<F, Bit, CircuitOnly> greater(Domain<F> &D, const std::string &nm,
                                 const Expr<F, Bit> &a, const Expr<F, Bit> &b,
                                 size_t k) {
  const size_t m = a.dims()[0];
  std::vector<Expr<F, Bit>> terms(k);
  std::optional<Expr<F, Bit>> above;
  for (size_t j = k; j-- > 0;) {
    const Expr<F, Bit> aj = a.at(1, j), bj = b.at(1, j);
    Expr<F, Bit> t = aj & ~bj;
    if (above) t = t & *above;
    terms[j] = Expr<F, Bit>(t.reshape(Shape{m, 1}));
    const Expr<F, Bit> eq = ~(aj ^ bj);
    above = above ? Expr<F, Bit>(*above & eq) : eq;
  }
  return D.bit_from_unchecked(nm, concat(terms, 1).sum(1));
}

// X ([L, w]) after the exchanges of stage S: the delta committed as NM,
// the rows a view of X and the delta, their first KEY columns committed as
// NM.key (none for KEY = 0). Rows no wider than twice their key are
// committed whole as NM instead (L w bits, no more than the delta's and
// the key's), the choice made on the public widths.
template <class F>
Expr<F, Bit> exchange(Domain<F> &D, const std::string &nm,
                      const Expr<F, Bit> &x, const Stage<F> &s,
                      size_t key = 0) {
  const size_t lanes = x.dims()[0], w = x.dims()[1], m = s.lo.size();
  const Expr<F, Bit> lo = x.reindex(s.lo, 0), hi = x.reindex(s.hi, 0);
  // Swap bit c on every column of row c.
  std::vector<size_t> spread(m * w);
  for (size_t c = 0; c < m; ++c)
    for (size_t j = 0; j < w; ++j) spread[c * w + j] = c;
  const Expr<F, Bit> sw =
      Expr<F, Bit>(Expr<F, Bit>(s.swap).reindex(spread)).reshape(Shape{m, w});
  const bool whole = key > 0 && w <= 2 * key;
  const Expr<F, Bit> change = sw & (lo ^ hi);
  const Expr<F, Bit> delta = whole ? change : Expr<F, Bit>(D.priv(nm, change));
  // Rows lo_c then hi_c, returned to their places.
  std::vector<size_t> back(lanes);
  for (size_t c = 0; c < m; ++c) {
    back[s.lo[c]] = c;
    back[s.hi[c]] = m + c;
  }
  const Expr<F, Bit> both = concat(
      std::vector<Expr<F, Bit>>{Expr<F, Bit>(lo ^ delta),
                                Expr<F, Bit>(hi ^ delta)},
      0);
  const Expr<F, Bit> rows = both.reindex(back, 0);
  if (whole) return Expr<F, Bit>(D.priv(nm, rows));
  if (key == 0) return rows;
  const Expr<F, Bit> keys(D.priv(nm + ".key", Expr<F, Bit>(rows.slice(0, key, 1))));
  if (key == w) return keys;
  return concat(std::vector<Expr<F, Bit>>{keys, Expr<F, Bit>(rows.slice(key, w, 1))}, 1);
}

}  // namespace sort_internal

// ROWS ([n, w] Bit) in ascending order of their first KEY_BITS columns,
// exchanged stage by stage as NM.s<t> (above), padded to a power of two,
// committed as NM.rows.
template <class F>
Sorted<F> sort_by_key(Domain<F> &D, const std::string &nm,
                      const Expr<F, Bit> &rows, size_t key_bits) {
  const auto d = rows.dims();
  if (d.size() != 2 || key_bits == 0 || key_bits > d[1])
    fail("sort_by_key '" + nm + "': the rows are not [n, w] with a key");
  const size_t n = d[0], w = d[1], lanes = std::bit_ceil(n);
  std::vector<uint64_t> pad(w, 0);
  for (size_t j = 0; j < key_bits; ++j) pad[j] = 1;
  Sorted<F> out;
  out.route.rows = n;
  out.route.lanes = lanes;
  Expr<F, Bit> x = sort_internal::padded(D, rows, lanes, pad);
  size_t t = 0;
  for (size_t width = 2; width <= lanes; width *= 2)
    for (size_t stride = width / 2; stride > 0; stride /= 2, ++t) {
      Stage<F> s;
      for (size_t i = 0; i < lanes; ++i) {
        const size_t j = i ^ stride;
        if (j <= i) continue;
        // Ascending where bit WIDTH of i is clear, descending elsewhere:
        // the larger key goes to HI.
        const bool up = (i & width) == 0;
        s.lo.push_back(up ? i : j);
        s.hi.push_back(up ? j : i);
      }
      const std::string st = nm + ".s" + std::to_string(t);
      s.swap = D.priv(st + ".swap",
                      Expr<F, Bit>(sort_internal::greater(
                          D, st + ".gt", x.reindex(s.lo, 0),
                          x.reindex(s.hi, 0), key_bits)));
      x = sort_internal::exchange(D, st, x, s, key_bits);
      out.route.stages.push_back(std::move(s));
    }
  // Rows committed whole at each stage, or never exchanged, are not
  // committed again.
  out.rows = t > 0 && 2 * key_bits < w ? Expr<F, Bit>(D.priv(nm + ".rows", x)) : x;
  return out;
}

// X ([n, w'] or [L, w'] Bit, zero rows appended) permuted as route R's
// sort permuted its rows: [L, w'], exchanged stage by stage as NM.s<t> (a
// view of the deltas).
template <class F>
Expr<F, Bit> route(Domain<F> &D, const std::string &nm, const Route<F> &r,
                   const Expr<F, Bit> &x) {
  Expr<F, Bit> y = sort_internal::padded(
      D, x, r.lanes, std::vector<uint64_t>(x.dims().at(1), 0));
  for (size_t t = 0; t < r.stages.size(); ++t)
    y = sort_internal::exchange(D, nm + ".s" + std::to_string(t), y,
                                r.stages[t]);
  return y;
}
// X ([L, w'] Bit, in the order route R's sort produced) returned to the
// original order, its first R.rows rows: [n, w'], exchanged stage by stage
// as NM.s<t> (a view of the deltas).
template <class F>
Expr<F, Bit> unroute(Domain<F> &D, const std::string &nm, const Route<F> &r,
                     const Expr<F, Bit> &x) {
  if (x.dims().size() != 2 || x.dims()[0] != r.lanes)
    fail("unroute '" + nm + "': the rows are not the route's");
  Expr<F, Bit> y = x;
  for (size_t t = r.stages.size(); t-- > 0;)
    y = sort_internal::exchange(D, nm + ".s" + std::to_string(t), y,
                                r.stages[t]);
  return y.slice(0, r.rows, 0);
}

}  // namespace proofs::gordiehowe::lib::sort

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_LIB_SORT_H_
