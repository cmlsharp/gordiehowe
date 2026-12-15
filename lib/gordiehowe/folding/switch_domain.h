// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SWITCH_DOMAIN_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SWITCH_DOMAIN_H_

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <span>
#include <utility>
#include <vector>

#include "algebra/fp_goldilocks4.h"
#include "gf2k/gf2_256.h"
#include "gf2k/lch14.h"
#include "gordiehowe/lib/ring_core.h"
#include "util/parallel.h"

namespace proofs::gordiehowe::folding {

inline constexpr size_t kSwitchRows = 16;
inline constexpr size_t kMaxSwitchRows = 128;

struct SwitchDomainSize {
  size_t k, n;
  size_t rows = kSwitchRows;
  bool packed = false;  // Transposed source with a subfield RS grid.

  size_t cells() const { return k * rows; }

  // The packed source lays consecutive tape cells along a row. Concentrate
  // the few extension-valued inputs in as few RS polynomials as possible.
  template <class E>
  void interleave(std::span<const E> tape, std::span<E> out) const {
    check(tape.size() == cells() && out.size() >= cells(), "invalid switch tape dimensions");
    if (!packed) {
      std::copy(tape.begin(), tape.end(), out.begin());
      return;
    }
    for (size_t j = 0; j < rows; ++j)
      for (size_t q = 0; q < k; ++q) out[q*rows+j] = tape[j*k+q];
  }

  template <class E>
  void interleave(std::vector<E>& tape) const {
    if (!packed) return;
    std::vector<E> out(cells());
    interleave<E>(tape, out);
    tape.swap(out);
  }

  template <class F>
  bool valid() const {
    return k > 0 && k <= n && std::has_single_bit(n) &&
           std::has_single_bit(rows) && rows >= 4 && rows <= kMaxSwitchRows &&
           n <= std::numeric_limits<size_t>::max() / (rows * F::kBytes) &&
           (!packed || k <= n/2) &&
           ((F::kCharacteristicTwo && !packed) || n <= (uint64_t{1} << 32));
  }
};

// Given the inverse nodal derivatives 1/P'(x_i), compute all L_i(z).
// Prefix and suffix products also handle a query on an interpolation node.
template <class F, class Node>
std::vector<typename F::Elt> lagrange_weights(const F& f, Node node,
    std::span<const typename F::Elt> inverse, const typename F::Elt& z) {
  using E = typename F::Elt;
  std::vector<E> weights(inverse.size());
  auto product = f.one();
  for (size_t i = 0; i < inverse.size(); ++i) {
    weights[i] = f.mulf(product, inverse[i]);
    f.mul(product, f.subf(z, node(i)));
  }
  product = f.one();
  for (size_t i = inverse.size(); i-- > 0;) {
    f.mul(weights[i], product);
    f.mul(product, f.subf(z, node(i)));
  }
  return weights;
}

// The original grid enumerates polynomial-basis bit patterns. The packed
// source uses the smallest of two additive subfield grids covering n. Both
// live in the same GF(2^256) and only the evaluation points change.
inline const GF2_256<5>& switch_binary32() {
  static const GF2_256<5> grid;
  return grid;
}

inline GF2_256<>::Elt switch_binary_point(const GF2_256<>& f, SwitchDomainSize grid, size_t i) {
  if (!grid.packed) return f.of_scalar_field(i);
  if (grid.n <= 65536) return f.of_scalar(i);
  return GF2_256<>::Elt(switch_binary32().of_scalar(i).n);
}

template <size_t Bits>
class OuterBinaryBasis {
 public:
  using F = GF2_256<>;
  using Elt = F::Elt;
  static constexpr bool kCharacteristicTwo = true;
  static constexpr size_t kSubFieldBits = Bits;
  OuterBinaryBasis(const F& f, SwitchDomainSize size) : f_(f), size_(size) {}
  Elt beta(size_t j) const { return switch_binary_point(f_, size_, uint64_t{1} << j); }
  Elt zero() const { return f_.zero(); }
  Elt addf(Elt a, Elt b) const { return f_.addf(a, b); }
  Elt mulf(Elt a, Elt b) const { return f_.mulf(a, b); }
  Elt invertf(Elt a) const { return f_.invertf(a); }
  void add(Elt& a, Elt b) const { f_.add(a, b); }
  void sub(Elt& a, Elt b) const { f_.sub(a, b); }

 private:
  const F& f_;
  SwitchDomainSize size_;
};

template <class F> class SwitchDomain;

template <> class SwitchDomain<GF2_256<>> {
 public:
  using F = GF2_256<>;
  using E = F::Elt;
  SwitchDomain(const F& f, SwitchDomainSize size)
      : f_(f), size_(size), inverse_(derivatives(shifts_)) {}

  E point(size_t i) const { return switch_binary_point(f_, size_, i); }

  std::vector<E> weights(size_t pos) const {
    return lagrange_weights(f_, [this](size_t i) { return point(i); },
                            inverse_, point(pos));
  }

  template <class Visitor>
  void visit_weights(size_t pos, Visitor visit) const {
    if (pos < size_.k) {
      visit(pos, f_.one());
      return;
    }
    const auto row = weights(pos);
    for (size_t i = 0; i < row.size(); ++i) visit(i, row[i]);
  }

  // Add the weighted sum of queried interpolation rows. Outside the
  // systematic prefix L_j(x) = P(x) / ((x - x_j) P'(x_j)). In the binary
  // grid the denominator x - x_j is point(pos XOR j). All queries in one
  // aligned coset use permutations of the same table of reciprocals.
  void add_query_weights(std::span<const size_t> positions, std::span<const E> scales,
                         std::span<E> out) const {
    const size_t k = size_.k, width = std::bit_ceil(k);
    std::vector<E> sum(k, f_.zero()), reciprocals;
    size_t base = size_.n;
    for (size_t i = 0; i < positions.size(); ++i) {
      const size_t pos = positions[i];
      if (pos < k) {
        f_.add(out[pos], scales[i]);
        continue;
      }
      const size_t offset = pos & (width-1);
      if (pos - offset != base) {
        base = pos - offset;
        std::vector<E> points(width);
        for (size_t j = 0; j < width; ++j) points[j] = point(base+j);
        // The zero difference is unreachable here because pos >= k > j.
        if (!base) points[0] = f_.one();
        reciprocals = batch_invert(f_, points);
      }
      const auto scale = f_.mulf(scales[i], nodal_product(pos));
      for (size_t j = 0; j < k; ++j)
        f_.add(sum[j], f_.mulf(scale, reciprocals[offset ^ j]));
    }
    for (size_t j = 0; j < k; ++j) f_.add(out[j], f_.mulf(sum[j], inverse_[j]));
  }

  // As in LCH14ReedSolomon, the bidirectional transform gives both the
  // coefficients and the missing first-coset values. Here n is a power
  // of two, so we can stream whole cosets into the interleaved table with
  // O(k) scratch per worker, independent of the expansion factor.
  std::vector<E> encode(std::span<const E> message) const {
    // LCH14 precomputes the entire declared basis, including unused bits.
    if (!size_.packed) return encode_grid<std::numeric_limits<size_t>::digits - 1>(message);
    if (size_.n <= 65536) return encode_grid<16>(message);
    return encode_grid<32>(message);
  }

 private:
  template <size_t Bits>
  std::vector<E> encode_grid(std::span<const E> message) const {
    OuterBinaryBasis<Bits> basis(f_, size_);
    const LCH14<OuterBinaryBasis<Bits>> fft(basis);
    const size_t k = size_.k, n = size_.n;
    const size_t width = std::bit_ceil(k), bits = std::bit_width(k-1);
    std::vector<E> result(size_.rows * n);
    size_.interleave<E>(message, result);
    const auto grain = parallel::grain_for(size_.rows, parallel::kChunks);
    parallel::for_chunks(size_.rows, grain, [&](size_t begin, size_t end) {
      std::vector<E> coeff(width), work(width);
      for (size_t j = begin; j < end; ++j) {
        for (size_t q = 0; q < k; ++q) coeff[q] = result[size_.rows*q+j];
        fft.BidirectionalFFT(bits, k, coeff.data());
        for (size_t q = k; q < width; ++q) result[size_.rows*q+j] = coeff[q];
        std::fill(coeff.begin()+k, coeff.end(), f_.zero());
        for (size_t base = width; base < n; base += width) {
          work = coeff;
          fft.FFT(bits, base, work.data());
          for (size_t q = 0; q < width; ++q) result[size_.rows*(base+q)+j] = work[q];
        }
      }
    });
    return result;
  }

  // At level a, v = L_a(point(pos XOR k)). If bit a of k is set, the
  // corresponding coset starts at k with bits 0..a cleared. L_a kills the
  // lower bits and clearing bit a adds the stored L_a(beta_a).
  E nodal_product(size_t pos) const {
    E v = point(pos ^ size_.k), product = f_.one();
    for (size_t a = 0; a < shifts_.size(); ++a) {
      const E shifted = f_.addf(v, shifts_[a]);
      if ((size_.k >> a) & 1) f_.mul(product, shifted);
      f_.mul(v, shifted);
    }
    return product;
  }

  // Decompose the first k nodes into aligned additive cosets. A whole
  // coset contributes L_a(x-offset) to P(x), or the constant derivative
  // L'_a when x belongs to it. L_{a+1}=L_a*(L_a+L_a(beta_a)).
  std::vector<E> derivatives(std::vector<E>& shifts) const {
    const size_t k = size_.k;
    const size_t bits = std::bit_width(k);
    std::vector<E> basis(bits), values(k), den(k, f_.one());
    for (size_t j = 0; j < bits; ++j) basis[j] = point(size_t{1} << j);
    E slope = f_.one();
    for (size_t a = 0; a < bits; ++a) {
      const size_t width = size_t{1} << a;
      if (k & width) {
        const size_t start = k & ~(2 * width - 1);
        values[0] = f_.zero();
        for (size_t i = 1; i < k; ++i)
          values[i] = f_.addf(values[i & (i - 1)], basis[std::countr_zero(i)]);
        for (size_t i = 0; i < k; ++i) {
          const bool in_coset = i >= start && i - start < width;
          f_.mul(den[i], in_coset ? slope : f_.addf(values[i], values[start]));
        }
      }
      const E at_basis = basis[a];
      shifts.push_back(at_basis);
      f_.mul(slope, at_basis);
      for (auto& v : basis) v = f_.mulf(v, f_.addf(v, at_basis));
    }
    return batch_invert(f_, den);
  }

  const F& f_;
  SwitchDomainSize size_;
  std::vector<E> shifts_;
  std::vector<E> inverse_;
};

template <> class SwitchDomain<Fp64G4> {
 public:
  using F = Fp64G4;
  using E = F::Elt;
  using B = Fp64G::Elt;

  SwitchDomain(const F& f, SwitchDomainSize size) : f_(f), size_(size),
      b_(f.base_field()), omega_(b_.powf(goldilocks_root_2_32(),
          (uint64_t{1} << 32) / size.n)), nodes_(size.k), inverse_(size.k) {
    B scale = b_.one(), power = b_.one();
    std::vector<B> factorial(size.k, b_.one()), den(size.k);
    for (size_t i = 0; i < size.k; ++i) {
      nodes_[i] = power;
      if (i) factorial[i] = b_.mulf(factorial[i - 1], b_.subf(b_.one(), power));
      b_.mul(power, omega_);
    }
    // D_i=(-1)^i w^{i(k-1)-i(i+1)/2} (w;w)_i (w;w)_{k-1-i}.
    B step = size.k > 1 ? nodes_[size.k - 2] : b_.one();
    const B inverse_root = b_.invertf(omega_);
    for (size_t i = 0; i < size.k; ++i) {
      den[i] = b_.mulf(scale, b_.mulf(factorial[i], factorial[size.k - 1 - i]));
      scale = b_.negf(b_.mulf(scale, step));
      b_.mul(step, inverse_root);
    }
    inverse_ = batch_invert(b_, den);
  }

  E point(size_t i) const { return f_.of_scalar(b_.powf(omega_, i)); }

  // The interpolation nodes and all public row weights lie in the base
  // field. A systematic query selects one coordinate directly.
  template <class Visitor>
  void visit_weights(size_t pos, Visitor visit) const {
    if (pos < size_.k) {
      visit(pos, b_.one());
      return;
    }
    const auto row = lagrange_weights(b_, [this](size_t i) { return nodes_[i]; },
                                      inverse_, b_.powf(omega_, pos));
    for (size_t i = 0; i < row.size(); ++i) visit(i, row[i]);
  }

  std::vector<E> weights(size_t pos) const {
    std::vector<E> out(size_.k, f_.zero());
    visit_weights(pos, [&](size_t i, B w) { out[i] = f_.of_scalar(w); });
    return out;
  }

  void add_query_weights(std::span<const size_t> positions, std::span<const E> scales,
                         std::span<E> out) const {
    const size_t k = size_.k, n = size_.n;
    // Keep verification space linear in k even on very sparse grids.
    if (n > 32*k || positions.size() < 2*(n/k)) {
      for (size_t i = 0; i < positions.size(); ++i)
        visit_weights(positions[i], [&](size_t j, B weight) {
          f_.add(out[j], f_.mulf(scales[i], weight));
        });
      return;
    }
    const auto [kernel, product, coeff] = factors(b_.one());
    std::vector<E> sum(k, f_.zero());
    for (size_t i = 0; i < positions.size(); ++i) {
      const size_t pos = positions[i];
      if (pos < k) {
        f_.add(out[pos], scales[i]);
        continue;
      }
      const E scale = f_.mulf(scales[i], product[pos-k]);
      for (size_t j = 0; j < k; ++j) f_.add(sum[j], f_.mulf(scale, kernel[pos-j]));
    }
    for (size_t j = 0; j < k; ++j) f_.add(out[j], f_.mulf(sum[j], coeff[j]));
  }

  // Base-field source. The systematics are already in row-major order.
  // Only four workers need FFT scratch even with a larger caller pool.
  std::vector<B> encode_base(std::span<const B> words) const {
    const size_t n = size_.n, k = size_.k;
    check(words.size() == size_.cells() && k < n, "bad base source");
    std::vector<B> out(n * size_.rows);
    auto [kernel, product, coeff] = factors(b_.invertf(b_.of_scalar(n)));
    const auto forward = twiddles(omega_), backward = twiddles(b_.invertf(omega_));
    transform(kernel, n, forward);
    parallel::for_chunks(size_.rows, parallel::grain_for(size_.rows, 4),
                         [&](size_t begin, size_t end) {
      std::vector<B> work(n);
      for (size_t row = begin; row < end; ++row) {
        for (size_t i = 0; i < k; ++i) {
          out[i * size_.rows + row] = words[row * k + i];
          work[i] = b_.mulf(coeff[i], words[row * k + i]);
        }
        transform(work, k, forward);
        for (size_t j = 0; j < n; ++j) b_.mul(work[j], kernel[j]);
        inverse_transform(work, backward);
        for (size_t j = k; j < n; ++j)
          out[j * size_.rows + row] = b_.mulf(work[j], product[j - k]);
      }
    });
    return out;
  }

  // At z=w^j outside the systematic prefix, 1/(z-w^i) equals
  // w^{-i}/(w^{j-i}-1). Barycentric evaluation is one cyclic convolution
  // per base-field coordinate, followed by multiplication by P(z).
  std::vector<E> encode(std::span<const E> message) const {
    const size_t n = size_.n, k = size_.k;
    std::vector<E> out(size_.rows * n);
    size_.interleave<E>(message, out);
    if (k == n) return out;

    auto [kernel, product, coeff] = factors(b_.invertf(b_.of_scalar(n)));
    const auto forward = twiddles(omega_), backward = twiddles(b_.invertf(omega_));
    transform(kernel, n, forward);
    const auto grain = parallel::grain_for(size_.rows, parallel::kChunks);
    parallel::for_chunks(size_.rows, grain, [&](size_t begin, size_t end) {
      std::vector<B> work(n);
      for (size_t index = 4*begin; index < 4*end; ++index) {
        const size_t row = index / 4, limb = index % 4;
        for (size_t i = 0; i < k; ++i)
          work[i] = b_.mulf(coeff[i], out[size_.rows * i + row].e[limb]);
        // Wallet bits and quadratic-subfield endpoints leave whole base
        // coordinates zero. Their linear codeword is already zero in out.
        if (std::all_of(work.begin(), work.begin() + k, [&](B x) { return x == b_.zero(); }))
          continue;
        transform(work, k, forward);
        for (size_t j = 0; j < n; ++j) b_.mul(work[j], kernel[j]);
        inverse_transform(work, backward);
        for (size_t j = k; j < n; ++j)
          out[size_.rows * j + row].e[limb] = b_.mulf(work[j], product[j-k]);
      }
    });
    return out;
  }

 private:
  struct Factors {
    std::vector<B> kernel, product, coeff;
  };

  // For j >= k, L_i(w^j) = product[j-k] * kernel[j-i] * coeff[i]
  // up to the requested normalization. One reverse pass over the prefix
  // products gives both the reciprocal differences and P(w^j).
  Factors factors(B normalization) const {
    const size_t k = size_.k, n = size_.n;
    std::vector<B> kernel(n), factorial(n, b_.one()), product(n-k), coeff(k);
    B power = omega_;
    for (size_t j = 1; j < n; ++j) {
      kernel[j] = b_.subf(power, b_.one());
      factorial[j] = b_.mulf(factorial[j-1], kernel[j]);
      b_.mul(power, omega_);
    }
    for (const auto& x : nodes_) b_.mul(normalization, x);
    B inv = b_.invertf(factorial.back());
    for (size_t j = n; j-- > 0;) {
      if (j < n-k) product[j] = b_.mulf(normalization, b_.mulf(factorial[j+k], inv));
      if (j) {
        const auto step = kernel[j];
        kernel[j] = b_.mulf(factorial[j-1], inv);
        b_.mul(inv, step);
      }
    }
    power = b_.one();
    const B inv_w = b_.invertf(omega_);
    for (size_t i = 0; i < k; ++i) {
      coeff[i] = b_.mulf(inverse_[i], power);
      b_.mul(power, inv_w);
    }
    return {std::move(kernel), std::move(product), std::move(coeff)};
  }

  // One twiddle per butterfly group, in bit-reversed order. Both forward
  // transforms produce the same permutation, which the inverse consumes
  // directly. The kernel and all rows share the two tables.
  std::vector<B> twiddles(B root) const {
    const size_t n = size_.n;
    std::vector<B> table(n/2, b_.one());
    for (size_t width = 1; width < n/2; width *= 2) {
      const B step = b_.powf(root, n / (4*width));
      for (size_t j = 0; j < width; ++j) table[width+j] = b_.mulf(table[j], step);
    }
    return table;
  }

  void transform(std::span<B> v, size_t count, std::span<const B> roots) const {
    // With a zero-padded input, the first stages only duplicate the
    // nonzero prefix. Start butterflies at the first overlapping stage.
    const size_t width = std::bit_ceil(count);
    std::fill(v.begin()+count, v.begin()+width, b_.zero());
    for (size_t i = width; i < v.size(); i += width)
      std::copy_n(v.begin(), width, v.begin()+i);
    for (size_t half = width/2; half; half /= 2) {
      for (size_t i = 0, g = 0; i < v.size(); i += 2*half, ++g) {
        const auto root = roots[g];
        for (size_t j = i; j < i+half; ++j) {
          const B a = v[j], b = b_.mulf(v[j+half], root);
          v[j] = b_.addf(a, b);
          v[j+half] = b_.subf(a, b);
        }
      }
    }
  }

  // Unnormalized inverse. The factor 1/n is already in product[].
  void inverse_transform(std::span<B> v, std::span<const B> roots) const {
    for (size_t half = 1; half < v.size(); half *= 2) {
      for (size_t i = 0, g = 0; i < v.size(); i += 2*half, ++g) {
        const auto root = roots[g];
        for (size_t j = i; j < i+half; ++j) {
          const B a = v[j], b = v[j+half];
          v[j] = b_.addf(a, b);
          v[j+half] = b_.mulf(b_.subf(a, b), root);
        }
      }
    }
  }

  const F& f_;
  SwitchDomainSize size_;
  const Fp64G& b_;
  B omega_;
  std::vector<B> nodes_;
  std::vector<B> inverse_;
};

}  // namespace proofs::gordiehowe::folding
#endif
