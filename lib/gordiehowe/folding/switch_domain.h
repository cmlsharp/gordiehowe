// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SWITCH_DOMAIN_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SWITCH_DOMAIN_H_

#include <algorithm>
#include <bit>
#include <cstddef>
#include <limits>
#include <span>
#include <vector>

#include "algebra/fft.h"
#include "algebra/fp_goldilocks4.h"
#include "gf2k/gf2_256.h"
#include "gf2k/lch14_reed_solomon.h"
#include "gordiehowe/lib/ring_core.h"
#include "gpu/gpu_backend.h"
#include "util/parallel.h"
#include "util/prover_profile.h"

namespace proofs::gordiehowe::folding {

struct SwitchDomainSize {
  size_t k, n;

  template <class F>
  bool valid() const {
    return k > 0 && k <= n && std::has_single_bit(n) &&
           n <= std::numeric_limits<size_t>::max() / (16 * F::kBytes) &&
           (F::kCharacteristicTwo || n <= (uint64_t{1} << 32));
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

// The outer binary grid enumerates polynomial-basis bit patterns, including
// points beyond the wallet encoder's 16-bit subfield.
class OuterBinaryBasis {
 public:
  using F = GF2_256<>;
  using Elt = F::Elt;
  static constexpr bool kCharacteristicTwo = true;
  static constexpr size_t kSubFieldBits = std::numeric_limits<size_t>::digits - 1;
  explicit OuterBinaryBasis(const F& f) : f_(f) {}
  Elt beta(size_t j) const { return f_.of_scalar_field(uint64_t{1} << j); }
  Elt zero() const { return f_.zero(); }
  Elt addf(Elt a, Elt b) const { return f_.addf(a, b); }
  Elt mulf(Elt a, Elt b) const { return f_.mulf(a, b); }
  Elt invertf(Elt a) const { return f_.invertf(a); }
  void add(Elt& a, Elt b) const { f_.add(a, b); }
  void sub(Elt& a, Elt b) const { f_.sub(a, b); }

 private:
  const F& f_;
};

template <class F> class SwitchDomain;

template <> class SwitchDomain<GF2_256<>> {
 public:
  using F = GF2_256<>;
  using E = F::Elt;
  SwitchDomain(const F& f, SwitchDomainSize size)
      : f_(f), size_(size), inverse_(derivatives()) {}

  E point(size_t i) const { return f_.of_scalar_field(i); }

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

  // Input is column-major with sixteen interleaved rows. Every element of
  // the result is written below, so its storage is not initialized first.
  parallel::Buffer<E> encode(std::span<const E> message) const {
    OuterBinaryBasis basis(f_);
    LCH14ReedSolomon<OuterBinaryBasis> rs(size_.k, size_.n, basis);
    parallel::Buffer<E> result(16 * size_.n);
    std::vector<E> row(parallel::current == nullptr ? size_.n : size_.k);
    // On the device backend where its binary arithmetic pays
    // (gpu/gpu_backend.h, binary_coset_fft): the host computes each row's
    // first block and its coefficients, the device every later coset of the
    // sixteen rows at once.
    const size_t fftn = rs.fft_size();
    if (fftn < size_.n && gpu::use_for_binary(16 * (size_.n - fftn), false)) {
      row.resize(size_.n);
      const size_t nc = size_.n / fftn - 1, L = sizeof(E) / 4;
      std::vector<E> coeffs(16 * fftn), out(16 * nc * fftn);
      for (size_t j = 0; j < 16; ++j) {
        for (size_t q = 0; q < size_.k; ++q) row[q] = message[16 * q + j];
        rs.first_block(row.data(), &coeffs[j * fftn]);
        for (size_t q = 0; q < fftn; ++q) result[16 * q + j] = row[q];
      }
      gpu::BinaryCode code;
      code.limbs = L;
      code.l = rs.log_size();
      code.first = 1;
      code.nc = nc;
      code.bits = static_cast<unsigned>(std::bit_width(size_.n - 1));
      const std::vector<E> what = rs.device_table(code.bits);
      code.what = reinterpret_cast<const uint32_t*>(what.data());
      gpu::binary_coset_fft(code, reinterpret_cast<const uint32_t*>(coeffs.data()),
                            fftn * L, 16, reinterpret_cast<uint32_t*>(out.data()),
                            nc * fftn * L);
      for (size_t j = 0; j < 16; ++j)
        for (size_t q = fftn; q < size_.n; ++q)
          result[16 * q + j] = out[j * nc * fftn + (q - fftn)];
      return result;
    }
    if (parallel::current == nullptr) {
      for (size_t j = 0; j < 16; ++j) {
        for (size_t q = 0; q < size_.k; ++q) row[q] = message[16 * q + j];
        rs.interpolate(row.data());
        for (size_t q = 0; q < size_.n; ++q) result[16 * q + j] = row[q];
      }
      return result;
    }
    // On a runner the sixteen rows are independent codewords: each is
    // encoded into its own row of a row-major scratch table, and the table
    // is then interleaved in chunks of columns. (Sixteen threads writing
    // their rows straight into the interleaved table would share every
    // cache line.)
    // A row's first block (its coefficients) and each of its later cosets
    // are separate tasks, as in LCH14ReedSolomon::interpolate: sixteen
    // whole rows would be too few tasks for a pool of unequal cores.
    const size_t n = size_.n;
    parallel::Buffer<E> rows(16 * n);
    if (fftn >= n) {
      parallel::for_each(16, 1, [&](size_t j) {
        E* r = &rows[j * n];
        for (size_t q = 0; q < size_.k; ++q) r[q] = message[16 * q + j];
        rs.interpolate(r);
      });
    } else {
      const LCH14<OuterBinaryBasis> fft(basis);
      const size_t cosets = n / fftn - 1, l = rs.log_size();
      parallel::Buffer<E> coeffs(16 * fftn);
      profiling::measure("outer.bin.encode.first", [&] {
        parallel::for_each(16, 1, [&](size_t j) {
          E* r = &rows[j * n];
          for (size_t q = 0; q < size_.k; ++q) r[q] = message[16 * q + j];
          rs.first_block(r, &coeffs[j * fftn]);
        });
      });
      profiling::Scope scope("outer.bin.encode.cosets");
      parallel::for_each(16 * cosets, 1, [&](size_t t) {
        const size_t j = t / cosets, b = (1 + t % cosets) * fftn;
        E* out = &rows[j * n + b];
        std::copy_n(&coeffs[j * fftn], fftn, out);
        fft.FFT(l, b, out);
      });
    }
    profiling::Scope scope("outer.bin.encode.interleave");
    parallel::for_chunks(n, parallel::grain_for(n, 4 * parallel::kChunks), [&](size_t b, size_t e) {
      for (size_t q = b; q < e; ++q)
        for (size_t j = 0; j < 16; ++j) result[16 * q + j] = rows[j * n + q];
    });
    return result;
  }

 private:
  // Decompose the first k nodes into aligned additive cosets. A whole
  // coset contributes L_a(x-offset) to P(x), or the constant derivative
  // L'_a when x belongs to it. L_{a+1}=L_a*(L_a+L_a(beta_a)).
  std::vector<E> derivatives() const {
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
      f_.mul(slope, at_basis);
      for (auto& v : basis) v = f_.mulf(v, f_.addf(v, at_basis));
    }
    return batch_invert(f_, den);
  }

  const F& f_;
  SwitchDomainSize size_;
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

  // At z=w^j outside the systematic prefix, 1/(z-w^i) equals
  // w^{-i}/(w^{j-i}-1). Barycentric evaluation is one cyclic convolution
  // per base-field coordinate, followed by multiplication by P(z).
  parallel::Buffer<E> encode(std::span<const E> message) const {
    const size_t n = size_.n, k = size_.k;
    auto out = parallel::filled<E>(16 * n, f_.zero());
    std::copy(message.begin(), message.end(), out.begin());
    if (k == n) return out;

    std::vector<B> steps(n, b_.one()), factorial(n, b_.one());
    B power = omega_;
    for (size_t j = 1; j < n; ++j) {
      steps[j] = b_.subf(power, b_.one());
      factorial[j] = b_.mulf(factorial[j - 1], steps[j]);
      b_.mul(power, omega_);
    }
    auto kernel = batch_invert(b_, steps);
    kernel[0] = b_.zero();
    FFT<Fp64G>::fftf(kernel.data(), n, omega_, n, b_);
    const auto inv_fac = batch_invert(b_, factorial);
    B node_product = b_.one();
    for (const auto& x : nodes_) b_.mul(node_product, x);
    const B inv_n = b_.invertf(b_.of_scalar(n));
    b_.mul(node_product, inv_n);
    std::vector<B> product(n - k);
    for (size_t j = k; j < n; ++j)
      product[j-k] = b_.mulf(node_product, b_.mulf(factorial[j], inv_fac[j-k]));

    std::vector<B> coeff(k), work(n);
    power = b_.one();
    const B inv_w = b_.invertf(omega_);
    for (size_t i = 0; i < k; ++i) {
      coeff[i] = b_.mulf(inverse_[i], power);
      b_.mul(power, inv_w);
    }
    for (size_t row = 0; row < 16; ++row) {
      for (size_t limb = 0; limb < 4; ++limb) {
        for (size_t i = 0; i < k; ++i)
          work[i] = b_.mulf(coeff[i], message[16 * i + row].e[limb]);
        // Wallet bits and quadratic-subfield endpoints leave whole base
        // coordinates zero. Their linear codeword is already zero in out.
        if (std::all_of(work.begin(), work.begin() + k, [&](B x) { return x == b_.zero(); }))
          continue;
        std::fill(work.begin() + k, work.end(), b_.zero());
        FFT<Fp64G>::fftf(work.data(), n, omega_, n, b_);
        for (size_t j = 0; j < n; ++j) b_.mul(work[j], kernel[j]);
        FFT<Fp64G>::fftb(work.data(), n, omega_, n, b_);
        for (size_t j = k; j < n; ++j)
          out[16 * j + row].e[limb] = b_.mulf(work[j], product[j-k]);
      }
    }
    return out;
  }

 private:
  const F& f_;
  SwitchDomainSize size_;
  const Fp64G& b_;
  B omega_;
  std::vector<B> nodes_;
  std::vector<B> inverse_;
};

}  // namespace proofs::gordiehowe::folding
#endif
