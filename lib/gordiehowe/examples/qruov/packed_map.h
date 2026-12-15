// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// QR-UOV's packed public linear map. Within each l by l block the entry
// (k, k') depends only on k + k'. Keep the 2l-1 anti-diagonals, and store
// only the upper block triangle. Double the off-diagonal blocks over the
// integers AFTER reducing each original coefficient to [0,126]. Thus the
// quadratic evaluation, including its integer quotient, is unchanged.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_QRUOV_PACKED_MAP_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_QRUOV_PACKED_MAP_H_

#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <vector>

#include "algebra/fp_goldilocks.h"
#include "algebra/fp_goldilocks4.h"
#include "gordiehowe/examples/qruov/qruov_host.h"
#include "gordiehowe/linear.h"
#include "zk/zk_extension_packed.h"

namespace proofs::gordiehowe::examples::qruov {

constexpr unsigned quotient_bits(size_t n) {
  constexpr uint64_t a = kQ - 1;
  return std::bit_width(a * a * a * n * n / kQ);
}

template <class F>
class PackedMap final : public LinearOperator<F> {
  static_assert(std::is_same_v<F, Fp64G2> || std::is_same_v<F, Fp64G4>);
  using E = typename F::Elt;
  static constexpr size_t kD = ExtensionTraits<F>::degree;
  using Wide = unsigned __int128;
  using Sum = std::array<Wide, kD>;

  // ExtensionBasis for these fields is 1, X, ..., X^(D-1), X^D = 7.
  template <class T>
  static auto &coord(T &x, size_t i) {
    if constexpr (kD == 2)
      return i == 0 ? x.re.n : x.im.n;
    else
      return x.e[i].n;
  }

 public:
  struct Layout {
    size_t groups, n, l;
    explicit Layout(const Params &p)
        : groups((p.m + kD - 1) / kD), n(p.n()), l(p.l) {
      if (!l || l > 10 || !p.fe || p.fe >= l || !p.m || p.m > 105 ||
          p.v > 600 || n > 600 || p.v % l || p.m % l)
        throw std::invalid_argument("unsupported QR-UOV dimensions");
    }
    size_t stride() const {
      const size_t N = n / l;
      return N * (N + 1) / 2 * (2 * l - 1);
    }
  };

  static std::vector<E> pack(const Params &p, const ByteVec &pk) {
    const Layout layout(p);
    const auto p3 = host::load_p3(p, pk);
    const size_t l = p.l, V = p.V(), M = p.M(), N = p.N();
    // r[d] = [X^perm0] X^d modulo X^l - fc X^fe - fc0.
    std::vector<unsigned> r(3 * l - 2);
    r[p.perm0()] = 1;
    for (size_t d = l; d < r.size(); ++d)
      r[d] = (p.fc * r[d - l + p.fe] + p.fc0 * r[d - l]) % kQ;

    std::vector<E> out(layout.groups * layout.stride());
    for (size_t e = 0; e < p.m; ++e) {
      const auto blk = host::expand_equation(p, pk.data(), e);
      const uint8_t *oil = p3.data() + e * p.p3_eq();
      E *dst = out.data() + (e / kD) * layout.stride();
      for (size_t i = 0; i < N; ++i)
        for (size_t j = i; j < N; ++j) {
          // P3 already occurs in upper triangular order.
          const uint8_t *c;
          if (j < V) {
            c = &blk.p1[(i * V + j) * l];
          } else if (i < V) {
            c = &blk.p2[(i * M + j - V) * l];
          } else {
            c = oil;
            oil += l;
          }
          for (size_t h = 0; h < 2 * l - 1; ++h) {
            unsigned a = 0;
            for (size_t z = 0; z < l; ++z) a += c[z] * r[h + z];
            coord(*dst++, e % kD) = (i == j ? 1 : 2) * (a % kQ);
          }
        }
    }
    return out;
  }

  PackedMap(Layout layout, const E *coeff) : shape_(layout), coeff_(coeff) {}
  size_t rows() const override { return shape_.groups * shape_.n; }
  size_t cols() const override { return shape_.n; }
  void apply(const E *x, E *y) const override { multiply<false>(x, y); }
  void transpose_apply(const E *y, E *x) const override { multiply<true>(y, x); }

  template <class T, class P>
  static Op<F> op(Ref<F, T, P> matrix, Layout s) {
    check_operator_parameter<P>();
    if (matrix.n != s.groups * s.stride()) fail("QR-UOV: wrong map size");
    std::vector<uint8_t> params;
    put_u64(params, s.groups);
    put_u64(params, s.n);
    put_u64(params, s.l);
    return linear_operator<F>({
        .name = "qruov_block_dot",
        .params = std::move(params),
        .rows = s.groups * s.n,
        .cols = s.n,
        .deps = depends_on(Ref<F>(matrix)),
        .make = [s](const F &, const std::vector<E> &c) {
          return std::make_shared<PackedMap>(s, c.data());
        },
        .matrix_indices = [s] {
          Layout one = s;
          one.groups = 1;
          std::vector<size_t> layout(s.n * s.n, kZeroCoordinate);
          blocks(one, [&](size_t row, size_t col, size_t at) {
            for (size_t i = 0; i < s.l; ++i)
              for (size_t j = 0; j < s.l; ++j)
                layout[(row + i) * s.n + col + j] = at + i + j;
          });
          return layout;
        },
    });
  }

 private:
  Layout shape_;
  const E *coeff_;

  template <class Visit>
  static void blocks(Layout s, Visit visit) {
    size_t at = 0;
    for (size_t g = 0; g < s.groups; ++g)
      for (size_t i = 0; i < s.n; i += s.l)
        for (size_t j = i; j < s.n; j += s.l) {
          visit(g * s.n + i, j, at);
          at += 2 * s.l - 1;
        }
  }

  // Every coefficient coordinate is at most 252 by construction. Even
  // for arbitrary extension-field inputs and the transpose, each sum is
  // below 53 * 600 * 4 * 252 * 7 * 2^64 < 2^92. Reduce only at the end.
  static void mac(Sum &sum, const E &x, const E &c) {
    for (size_t i = 0; i < kD; ++i)
      for (size_t j = 0; j < kD; ++j) {
        const uint64_t w = coord(c, j) * (i + j < kD ? 1 : 7);
        sum[(i + j) % kD] += Wide(coord(x, i)) * w;
      }
  }

  template <bool Transpose>
  void multiply(const E *in, E *out) const {
    std::vector<Sum> sums(Transpose ? cols() : rows());
    blocks(shape_, [&](size_t row, size_t col, size_t at) {
      // Each block is symmetric even though the block matrix is not.
      const E *x = in + (Transpose ? row : col);
      Sum *dst = sums.data() + (Transpose ? col : row);
      for (size_t i = 0; i < shape_.l; ++i)
        for (size_t j = 0; j < shape_.l; ++j)
          mac(dst[i], x[j], coeff_[at + i + j]);
    });
    for (size_t i = 0; i < sums.size(); ++i)
      for (size_t j = 0; j < kD; ++j)
        coord(out[i], j) = Fp64G::reduce128(sums[i][j]);
  }
};

}  // namespace proofs::gordiehowe::examples::qruov

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_QRUOV_PACKED_MAP_H_
