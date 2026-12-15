// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include "gordiehowe/examples/qruov/packed_map.h"
#include "gordiehowe/examples/sigpop/upper.h"
#include "gordiehowe/examples/snova/snova.h"

#include <algorithm>
#include <cstdint>
#include <memory>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

#include "gtest/gtest.h"

namespace proofs::gordiehowe::examples::sigpop {
namespace {

// Compare both directions on unrestricted field inputs. In particular,
// transpose_apply must work on arbitrary verifier weights.
template <class F>
void compare_dense(const F &f, const LinearOperator<F> &op,
                   const std::vector<typename F::Elt> &dense) {
  using E = typename F::Elt;
  const size_t r = op.rows(), n = op.cols();
  ASSERT_EQ(dense.size(), r * n);
  std::mt19937_64 rng(127);
  auto draw = [&]() {
    return f.sample([&](size_t len, uint8_t *b) {
      for (size_t i = 0; i < len; ++i) b[i] = uint8_t(rng());
    });
  };
  std::vector<E> x(n), y(r), mx(r), mty(n);
  for (auto &v : x) v = draw();
  for (auto &v : y) v = draw();
  op.apply(x.data(), mx.data());
  op.transpose_apply(y.data(), mty.data());
  std::vector<E> forward(r, f.zero()), backward(n, f.zero());
  for (size_t i = 0; i < r; ++i)
    for (size_t j = 0; j < n; ++j) {
      const E &c = dense[i * n + j];
      f.add(forward[i], f.mulf(c, x[j]));
      f.add(backward[j], f.mulf(c, y[i]));
    }
  EXPECT_EQ(mx, forward);
  EXPECT_EQ(mty, backward);
}

// The compiler's description should share one row layout across both
// groups. A structural zero reads the extra zero after the six entries.
TEST(SigPopPackedMap, SharedMatrixLayout) {
  using P = param_sets::V2Params;
  using F = P::HashField;
  using Sys = ConstraintSystem<P::ProtocolHash, F>;
  HashEnv<P> env;
  Sys sys("upper-layout");
  auto &h = sys.domain(hash_profile<P>(env), "H");
  const auto m = h.pub(Field{}, "m", Shape{2, 6});
  const auto x = h.priv(Field{}, "x", 3);
  const auto y = h.pub(Field{}, "y", 6);
  sys.affine("y = M x", y - upper_dot(m, 2, 3)(x));
  const auto compiled = compile(sys, mac_profile<P>("upper-layout"));
  const auto &p = compiled->program();
  for (const auto &pred : p.predicates)
    EXPECT_TRUE(pred.unmodeled.empty()) << pred.unmodeled;
  const std::vector<size_t> layout{0, 1, 2, 6, 3, 4, 6, 6, 5};
  EXPECT_EQ(std::count(p.index_maps.begin(), p.index_maps.end(), layout), 1);
  size_t uses = 0;
  for (const auto &node : p.nodes)
    if (node.op == ir::Expr::kReindex && p.index_maps.at(node.x) == layout)
      ++uses;
  EXPECT_EQ(uses, 2);
}

TEST(SigPopPackedMap, InvalidMatrixIndexPreventsExport) {
  using P = param_sets::V2Params;
  using F = P::HashField;
  using Sys = ConstraintSystem<P::ProtocolHash, F>;
  HashEnv<P> env;
  Sys sys("bad-upper-layout");
  auto &h = sys.domain(hash_profile<P>(env), "H");
  const auto m = h.pub(Field{}, "m", Shape{2, 6});
  const auto x = h.priv(Field{}, "x", 3);
  const auto y = h.pub(Field{}, "y", 6);
  auto malformed = std::make_shared<OpSpec<F>>(*upper_dot(m, 2, 3).spec);
  malformed->matrix_indices = [] { return std::vector<size_t>(9, 6); };
  sys.affine("y = M x", y - Op<F>{malformed}(x));
  // The backend uses the concrete operator. An invalid description
  // leaves a diagnostic on the predicate and blocks its export.
  const auto compiled = compile(sys, mac_profile<P>("bad-upper-layout"));
  const auto &preds = compiled->program().predicates;
  EXPECT_TRUE(std::any_of(preds.begin(), preds.end(), [](const auto &pred) {
    return pred.unmodeled.find("packed matrix index out of range") !=
           std::string::npos;
  }));
}

template <class F>
void check_qruov(qruov::Params p) {
  using Map = qruov::PackedMap<F>;
  using E = typename F::Elt;
  const F f;
  const auto &basis = ExtensionBasis<F>::get(f);
  constexpr size_t d = ExtensionTraits<F>::degree;
  // Include P1, P2 and nonzero P3, and an incomplete final group.
  p.v = 4 * p.l;
  p.m = 3 * p.l;
  const size_t n = p.n();
  const typename Map::Layout shape(p);
  ByteVec key(p.pk_bytes(), 1);
  key.back() = 0;
  const auto p3 = qruov::host::load_p3(p, key);
  const auto coeff = Map::pack(p, key);
  const Map map(shape, coeff.data());
  std::vector<E> dense(shape.groups * n * n, f.zero());
  for (size_t e = 0; e < p.m; ++e) {
    const auto q = qruov::host::quadratic_form(
        p, qruov::host::expand_equation(p, key.data(), e), p3.data(), e);
    for (size_t i = 0; i < n; ++i)
      for (size_t j = 0; j < n; ++j) {
        if (i / p.l > j / p.l) continue;
        unsigned c = q[i * n + j];
        if (i / p.l != j / p.l) c += q[j * n + i];
        f.add(dense[((e / d) * n + i) * n + j],
              f.mulf(basis.beta[e % d], f.of_scalar(c)));
      }
  }
  compare_dense(f, map, dense);
  key[qruov::kSeedBytes] = 127;
  EXPECT_THROW(Map::pack(p, key), std::invalid_argument);
}

TEST(SigPopPackedMap, QruovDense) {
  for (auto p : {qruov::k1L3Aes, qruov::k1L10Aes, qruov::k1L3Shake}) {
    check_qruov<Fp64G2>(p);
    check_qruov<Fp64G4>(p);
  }
}

TEST(SigPopPackedMap, QruovQuotientBounds) {
  for (auto p : {qruov::k1L3Aes, qruov::k3L3Aes, qruov::k5L3Aes,
                 qruov::k1L10Aes}) {
    const uint64_t n = p.n(), limit = uint64_t{1} << qruov::quotient_bits(n);
    const uint64_t max = n * n * 126 * 126 * 126;
    EXPECT_GE(max / 127, limit / 2);
    EXPECT_LT(max / 127, limit);
    EXPECT_LT(127 * (limit - 1) + 126, Fp64G::kP);
  }
  EXPECT_EQ(qruov::quotient_bits(600), 33u);
}

template <class P>
void check_snova() {
  using Pop = snova::Pop<P>;
  using F = typename Pop::F;
  using E = typename F::Elt;
  const F f;
  // Odd lengths exercise both the partial lookup batch and the last tile.
  constexpr snova::Params p{"test", 3, 1, 3, 3, 3, false};
  constexpr size_t groups = 2, n = p.n(), lr = p.lr(), N = p.vars();
  constexpr size_t l2 = p.l * p.l, terms = p.m1 * l2;
  snova::host::Expanded ex;
  ex.p.resize(n * n * terms);
  std::mt19937_64 rng(16);
  for (auto &v : ex.p) v = rng() & 15;
  std::vector<E> table(groups * terms * 4 * lr * lr);
  for (auto &v : table) v = f.of_scalar(rng() & 65535);
  const auto upper = Pop::pack_key(f, p, groups, table, ex);
  const UpperOperator<F> map(f, upper.data(), groups, N);

  // Reference contraction by individual bits of each asymmetric block.
  std::vector<E> dense(groups * N * N, f.zero());
  for (size_t g = 0; g < groups; ++g)
    for (size_t i = 0; i < N; ++i)
      for (size_t j = 0; j < N; ++j) {
        const size_t row = g * N + std::min(i, j), col = std::max(i, j);
        for (size_t u = 0; u < terms; ++u) {
          const size_t at = ((u / l2 * n + i / lr) * n + j / lr) * l2 + u % l2;
          for (size_t b = 0; b < 4; ++b)
            if (ex.p[at] & (1 << b))
              f.add(dense[row * N + col],
                    table[(((g * terms + u) * 4 + b) * lr + i % lr) * lr +
                          j % lr]);
        }
      }
  compare_dense(f, map, dense);
}

TEST(SigPopPackedMap, SnovaDenseV2) { check_snova<param_sets::V2Params>(); }
TEST(SigPopPackedMap, SnovaDenseV2Q) { check_snova<param_sets::V2QParams>(); }

}  // namespace
}  // namespace proofs::gordiehowe::examples::sigpop
