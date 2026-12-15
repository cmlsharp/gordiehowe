// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Public upper triangular linear maps for the binary signature proofs.
// Each group stores only the entries (i, j) with i <= j, in row order.
// The relations still commit both the linear forms and their products.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_UPPER_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_UPPER_H_

#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <vector>

#include "gordiehowe/linear.h"
#include "util/parallel.h"

namespace proofs::gordiehowe::examples::sigpop {

constexpr size_t triangle(size_t n) { return n * (n + 1) / 2; }

constexpr size_t upper_index(size_t n, size_t g, size_t i, size_t j) {
  return (g + 1) * triangle(n) - triangle(n - i) + (j - i);
}

template <class F>
class UpperOperator final : public LinearOperator<F> {
  using E = typename F::Elt;

 public:
  UpperOperator(const F &f, const E *upper, size_t groups, size_t n)
      : f_(f), upper_(upper), groups_(groups), n_(n) {}
  size_t rows() const override { return groups_ * n_; }
  size_t cols() const override { return n_; }

  void apply(const E *x, E *y) const override {
    parallel::for_each(rows(), parallel::grain_for(rows(), parallel::kChunks),
                       [&](size_t row) {
                         const size_t i = row % n_;
                         const E *c = upper_ + upper_index(n_, row / n_, i, i);
                         typename F::Accum sum{};
                         for (size_t j = i; j < n_; ++j)
                           f_.mac(sum, c[j - i], x[j]);
                         y[row] = f_.reduce(sum);
                       });
  }
  void transpose_apply(const E *y, E *x) const override {
    std::vector<typename F::Accum> sums(n_);
    const E *c = upper_;
    for (size_t g = 0; g < groups_; ++g)
      for (size_t i = 0; i < n_; ++i)
        for (size_t j = i; j < n_; ++j)
          f_.mac(sums[j], *c++, y[g * n_ + i]);
    for (size_t j = 0; j < n_; ++j) x[j] = f_.reduce(sums[j]);
  }

 private:
  const F &f_;
  const E *upper_;
  size_t groups_, n_;
};

template <class F, class T, class P>
Op<F> upper_dot(Ref<F, T, P> matrix, size_t groups, size_t n) {
  check_operator_parameter<P>();
  if (!groups || !n || matrix.n != groups * triangle(n))
    fail("upper_dot: wrong matrix size");
  std::vector<uint8_t> params;
  put_u64(params, groups);
  put_u64(params, n);
  return linear_operator<F>({
      .name = "sigpop_upper_dot",
      .params = std::move(params),
      .rows = groups * n,
      .cols = n,
      .deps = depends_on(Ref<F>(matrix)),
      .make = [groups, n](const F &f, const std::vector<typename F::Elt> &v) {
        return std::make_shared<UpperOperator<F>>(f, v.data(), groups, n);
      },
      .matrix_indices = [n] {
        std::vector<size_t> layout(n * n, kZeroCoordinate);
        for (size_t i = 0; i < n; ++i)
          for (size_t j = i; j < n; ++j)
            layout[i * n + j] = upper_index(n, 0, i, j);
        return layout;
      },
  });
}

}  // namespace proofs::gordiehowe::examples::sigpop

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_UPPER_H_
