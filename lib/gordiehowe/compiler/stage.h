// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: one packing stage B ⊂ T of a domain's field K
// (the formalization's
// PackedClaim and RelativePacking).
//
// A T-value p holds d = [T:B] coordinates over B in a fixed basis beta_j of
// T/B: p = sum_j beta_j x_j and x_j = Tr_{T/B}(beta*_j p), where beta*_j is
// the trace-dual basis and Tr_{T/B}(y) = sum_{k<d} phi^k(y) for the
// Frobenius phi(y) = y^|B| of K. A claim sum_{g,j} c_{g,j} x_{g,j} with
// coefficients in K on the B-coordinates of T-values p_g is
//
//     sum_k phi^k(z_k),   z_k = sum_g a_{k,g} p_g,
//     a_{k,g} = phi^-k( sum_j phi^k(beta*_j) c_{g,j} ),
//
// since phi is a field automorphism; phi^k(y) is the k-th Frobenius twist of
// y (Hashcaster). This reduction of a claim on B-coordinates to d forms on
// the T-values is ring switching (Diamond-Posen, ePrint 2024/504, section
// 1.2) in its Frobenius-twist form. The prover reveals M_k = z_k + sigma_k
// for masks sigma_k uniform in K, and the claim becomes
//
//     sum_g a_{k,g} p_g + sigma_k = M_k                     (d rows)
//     rest + sum_k phi^k(sigma_k) = rhs - sum_k phi^k(M_k)  (the claim)
//
// in characteristic 2, and with -phi^k(sigma_k) otherwise. The mode says how
// the masks' twists phi^k(sigma_k) are functions of committed values (both
// names are descriptive coinages):
//   squaring-chain masks
//           B = GF(2^b) in characteristic 2, phi = x^(2^b) the b-th
//           power of the squaring: sigma_k and its squaring chain
//           s_{k,j} = sigma_k^(2^j), 1 <= j <= b k, are committed in K,
//           with b d(d-1)/2 quadratic constraints, and
//           phi^k(sigma_k) = s_{k,bk}. For B = GF(2) (b = 1) this is
//           zk_packed.h's stage. The planner uses it for GF(2) and for
//           every base the prefix-row test does not cover (tree.h);
//   subfield masks
//           sigma_k = sum_i gamma_i s_{k,i} with gamma_i the basis of K over
//           the domain's designated subfield S0 (ExtensionBasis) and s_{k,i}
//           in S0, committed in the prefix rows; when S0 ⊆ B, phi fixes
//           S0, so phi^k(sigma_k) = sum_i phi^k(gamma_i) s_{k,i} is linear
//           (zk_extension_packed.h). The prefix-row test in S0 covers every
//           subfield-masks stage.
// For T = K and B = S0 this is zk_extension_packed.h's stage (ExtensionBasis
// and its D^2 masks), and for B = GF(2), T = GF(2^16) zk_packed.h's bit
// stage; the bases and masks are theirs, so the proofs are too.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_STAGE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_STAGE_H_

#include <algorithm>
#include <cstddef>
#include <array>
#include <cstdint>
#include <string>
#include <tuple>
#include <type_traits>
#include <utility>
#include <vector>

#include "arrays/eqs.h"
#include "gordiehowe/compiler/bit_planes.h"
#include "gordiehowe/compiler/index_map.h"
#include "gordiehowe/compiler/test_switches.h"
#include "gordiehowe/subfield.h"
#include "util/panic.h"
#include "util/parallel.h"
#include "zk/zk_extension_packed.h"

namespace proofs::gordiehowe::compiler {

enum class StageMode : uint8_t { kSquaringChain = 0, kSubfieldMasks = 1 };

// Whether F multiplies an element by a prime-field scalar, its Elt's
// first coordinate (the native extension fields).
template <class F, class = void>
struct has_scalar_mul : std::false_type {};
template <class F>
struct has_scalar_mul<
    F, std::void_t<decltype(std::declval<const F &>().mulf(
           std::declval<typename F::Elt>(),
           std::declval<typename F::Elt>().e[0]))>> : std::true_type {};

// The coordinates of an odd-characteristic K over its prime field F_p: an
// element's N residues in [0, p) as stored (the native fields' e[i],
// Goldilocks^2's re and im). Every F_p-linear map of K is an N x N matrix
// on them: an element of stored residues x_i is sum_i x_i u_i, u_i the
// element whose residue i is 1 and the others 0, in any representation
// whose residues are a fixed F_p-multiple of the value's coordinates.
// Wide sums of products of residues: Acc, reduced once (mod p).
template <class F, class = void>
struct PrimeCoordinates {
  static constexpr bool kSupported = false;
};
template <class F>
struct PrimeCoordinates<
    F, std::enable_if_t<!F::kCharacteristicTwo &&
                        !std::is_same_v<F, Fp64G2> &&
                        std::is_same_v<typename F::Scalar,
                                       typename F::BaseField::Elt>,
                        std::void_t<decltype(std::declval<typename F::Elt>()
                                                 .e[0]
                                                 .n)>>> {
  using Elt = typename F::Elt;
  static constexpr bool kSupported = true;
  static constexpr size_t N = std::tuple_size_v<decltype(Elt{}.e)>;
  static constexpr bool kWide = std::is_same_v<typename F::BaseField, Fp64G>;
  static uint64_t get(const Elt &x, size_t i) { return x.e[i].n; }
  static void set(Elt &x, size_t i, uint64_t v) {
    x.e[i].n = decltype(x.e[i].n)(v);
  }
  static uint64_t modulus() {
    if constexpr (kWide) {
      return Fp64G::kP;
    } else {
      return F::BaseField::m_;
    }
  }
  // Residues below 2^32 (Fp14, Fp24): products below 2^64 / 2^18, so a
  // 64-bit sum of up to 2^18 of them is exact. Goldilocks: 128 bits and a
  // carry count (Fp64G::reduce192).
  struct WideAcc {
    unsigned __int128 lo = 0;
    uint64_t top = 0;
  };
  struct NarrowAcc {
    uint64_t lo = 0;
  };
  using Acc = std::conditional_t<kWide, WideAcc, NarrowAcc>;
  static void mac(Acc &a, uint64_t m, uint64_t x) {
    if constexpr (kWide) {
      const unsigned __int128 p = (unsigned __int128)m * x;
      a.lo += p;
      a.top += uint64_t(a.lo < p);
    } else {
      a.lo += m * x;
    }
  }
  static uint64_t reduce(const Acc &a) {
    if constexpr (kWide) {
      return Fp64G::reduce192(a.lo, a.top);
    } else {
      return a.lo % modulus();
    }
  }
};
template <>
struct PrimeCoordinates<Fp64G2> {
  using Elt = Fp64G2::Elt;
  static constexpr bool kSupported = true;
  static constexpr size_t N = 2;
  static uint64_t get(const Elt &x, size_t i) { return i == 0 ? x.re.n : x.im.n; }
  static void set(Elt &x, size_t i, uint64_t v) { (i == 0 ? x.re : x.im).n = v; }
  static uint64_t modulus() { return Fp64G::kP; }
  using Acc = PrimeCoordinates<Fp64G4>::Acc;
  static void mac(Acc &a, uint64_t m, uint64_t x) {
    PrimeCoordinates<Fp64G4>::mac(a, m, x);
  }
  static uint64_t reduce(const Acc &a) { return PrimeCoordinates<Fp64G4>::reduce(a); }
};

template <class F>
class PackingStage {
 public:
  using Elt = typename F::Elt;
  size_t b = 0, t = 0, d = 0;  // degrees of B and T over the prime field
  StageMode mode = StageMode::kSubfieldMasks;
  bool root = false;           // T = K
  bool legacy_root = false;    // T = K, B = S0: ExtensionBasis's stage
  std::vector<Elt> beta, dual;       // T over B
  std::vector<Elt> twisted_dual;     // [k * d + j] = phi^k(beta*_j)
  size_t m = 0;                      // subfield masks: [K : S0]
  std::vector<Elt> gamma;            // subfield masks: K over S0
  std::vector<Elt> gamma_phi;        // subfield masks: [k * m + i] = phi^k(gamma_i)

  PackingStage() = default;
  PackingStage(const F &f, size_t base, size_t top)
      : b(base), t(top), d(top / base) {
    check(top % base == 0 && d >= 2, "packing stage degrees");
    root = top == field_degree<F>();
    mode = (F::kCharacteristicTwo &&
            (base == 1 || base % designated_degree<F>() != 0))
               ? StageMode::kSquaringChain
               : StageMode::kSubfieldMasks;
    if (mode == StageMode::kSquaringChain && base == 1) {
      bit_basis(f);
    } else if (mode == StageMode::kSquaringChain) {
      power_basis(f);
    } else {
      check(base % designated_degree<F>() == 0,
            "a subfield-masks stage's base contains the designated subfield");
      const auto &eb = ExtensionBasis<F>::get(f);
      m = ExtensionTraits<F>::degree;
      gamma.assign(eb.beta.begin(), eb.beta.end());
      legacy_root = root && base == designated_degree<F>();
      if (legacy_root) {
        beta.assign(eb.beta.begin(), eb.beta.end());
        dual.assign(eb.dual.begin(), eb.dual.end());
      } else {
        power_basis(f);
      }
      gamma_phi.resize(d * m);
      for (size_t k = 0; k < d; ++k)
        for (size_t i = 0; i < m; ++i)
          gamma_phi[k * m + i] =
              legacy_root ? eb.beta_phi[k][i] : phi(f, gamma[i], k);
    }
    twisted_dual.resize(d * d);
    for (size_t k = 0; k < d; ++k)
      for (size_t j = 0; j < d; ++j) twisted_dual[k * d + j] = phi(f, dual[j], k);
    monomial_forms(f);
    if constexpr (F::kCharacteristicTwo) {
      constexpr size_t kCols = 8 * sizeof(Elt);
      phi_inv_columns.resize(d * kCols);
      for (size_t c = 0; c < kCols; ++c) {
        // From k = d - 1 down: phi^-(k - 1) = phi(phi^-k).
        const Elt u = LinearMap<F>::unit(c);
        Elt x = phi_inv(f, u, d - 1);
        for (size_t k = d - 1; k >= 1; --k) {
          phi_inv_columns[k * kCols + c] = x;
          if (k > 1) x = phi(f, x, 1);
        }
        phi_inv_columns[c] = u;
      }
      if constexpr (kTwistMaps)
        for (size_t k = 1; k < d; ++k)
          inv_map_.push_back(
              LinearMap<F>::of_columns(f, &phi_inv_columns[k * kCols]));
    }
  }
  // Characteristic 2: [k * 8 sizeof(Elt) + c] = phi^-k of memory bit c
  // (LinearMap::unit), the columns of phi^-k.
  std::vector<Elt> phi_inv_columns;

  bool squaring_chain() const { return mode == StageMode::kSquaringChain; }
  // The Frobenius twists phi^k and phi^-k on K.
  Elt phi(const F &f, const Elt &x, size_t k) const {
    return frobenius_power(f, x, b * k);
  }
  Elt phi_inv(const F &f, const Elt &x, size_t k) const {
    const size_t n = field_degree<F>();
    return frobenius_power(f, x, (n - (b * k) % n) % n);
  }

  // Committed mask cells: squaring-chain masks, in K (sigma_k, then
  // s_{k,j}); subfield masks, in the prefix (d * m coordinates in S0).
  size_t mask_cells() const {
    return squaring_chain() ? d + chain_cells() : d * m;
  }
  size_t chain_cells() const {
    return squaring_chain() ? b * d * (d - 1) / 2 : 0;
  }
  // The squarings of sigma_k's chain: phi^k = x^(2^(b k)).
  size_t squarings(size_t k) const { return b * k; }
  // Offsets of sigma_k, s_{k,j} (1 <= j <= squarings(k)) and its twist
  // phi^k(sigma_k) (squaring-chain masks) among the mask cells.
  size_t sigma(size_t k) const { return k; }
  size_t chain_cell(size_t k, size_t j) const {
    return d + b * k * (k - 1) / 2 + (j - 1);
  }
  size_t twist(size_t k) const {
    return k == 0 ? sigma(0) : chain_cell(k, squarings(k));
  }

  // The forms a_k (k < d) over N groups from coefficients C on their
  // B-coordinates (c[g * d + j]; a short last group is zero-padded): adds
  // into a[k * ng + g].
  void add_forms(const F &f, const Elt *c, size_t ncoord, size_t ng,
                 std::vector<Elt> &a) const {
    parallel::reserve_large(a, d * ng);
    a.resize(d * ng, f.zero());
    if (!F::kCharacteristicTwo && legacy_root) {
      if (!mono_out_.empty()) {
        add_monomial_forms(f, c, ncoord, ng, a);
        return;
      }
      // zk_extension_packed.h's odd path: dual multiplication through the
      // native basis maps.
      const auto &eb = ExtensionBasis<F>::get(f);
      for (size_t k = 0; k < d; ++k)
        for (size_t i = 0; i < ncoord; ++i) {
          if (c[i] == f.zero()) continue;
          f.add(a[k * ng + i / d],
                eb.mul_dual(i % d, eb.phi_public(c[i], d - k, f), f));
        }
      return;
    }
    // The twists by the stage's linear maps, a chunk of groups at a time per
    // k: the sums of the groups with a nonzero coefficient first, then
    // phi^-k on all of them (inv_map_). C is public.
    if (!inv_map_.empty() && test_switches().stage_opt_on(StageOpt::kTwist)) {
      parallel::for_chunks(
          ng, parallel::grain_for(ng, parallel::kChunks),
          [&](size_t g0, size_t g1) {
            std::vector<size_t> live;
            for (size_t g = g0; g < g1; ++g)
              for (size_t j = 0; j < d && g * d + j < ncoord; ++j)
                if (c[g * d + j] != f.zero()) {
                  live.push_back(g);
                  break;
                }
            std::vector<Elt> x(live.size());
            for (size_t k = 0; k < d; ++k) {
              for (size_t i = 0; i < live.size(); ++i) {
                const size_t g = live[i];
                typename F::Accum sum{};
                for (size_t j = 0; j < d && g * d + j < ncoord; ++j)
                  f.mac(sum, twisted_dual[k * d + j], c[g * d + j]);
                x[i] = f.reduce(sum);
              }
              if (k != 0) inv_map_[k - 1].apply(x.data(), x.data(), x.size());
              for (size_t i = 0; i < live.size(); ++i)
                f.add(a[k * ng + live[i]], x[i]);
            }
          });
      return;
    }
    // Each (k, g) adds into its own a[k * ng + g]: under a runner
    // (util/parallel.h) the groups run in chunks.
    parallel::for_chunks(
        ng, parallel::grain_for(ng, parallel::kChunks),
        [&](size_t g0, size_t g1) {
          for (size_t k = 0; k < d; ++k)
            for (size_t g = g0; g < g1; ++g) {
              typename F::Accum sum{};
              bool any = false;
              for (size_t j = 0; j < d && g * d + j < ncoord; ++j) {
                if (c[g * d + j] == f.zero()) continue;
                f.mac(sum, twisted_dual[k * d + j], c[g * d + j]);
                any = true;
              }
              if (!any) continue;
              f.add(a[k * ng + g], phi_inv(f, f.reduce(sum), k));
            }
        });
  }

  // Whether add_coefficients serves the stage: phi^-k is GF(2)-linear in
  // characteristic 2, and F_p-linear on K's prime coordinates otherwise
  // (PrimeCoordinates).
  static constexpr bool kCoefficients =
      F::kCharacteristicTwo || PrimeCoordinates<F>::kSupported;

  // Adds into v[g] (g < ng) the coefficient sum_k w_k a_k[g] of the forms
  // add_forms builds from C, without building them (StageCoefficients).
  void add_coefficients(const F &f, const Elt *w, const Elt *c, size_t ncoord,
                        size_t ng, Elt *v) const;

  // The forms of a GKR input claim on bits packed d to a group (the bit
  // stage, zk_packed.h's PackedForms over d-bit groups): the claim is
  // sum_x (eq(g0, x) + alpha eq(g1, x)) w_x over the circuit inputs, input
  // d Y + j bit j of group Y. Adds SCALE times the claim into a[k * ng + Y]
  // for Y < ng.
  //
  // A block of groups holding a composed view's bits (Block) takes the
  // view's basis change: its D canonical bits l lie in groups Y0 + l / d,
  // and group Y0 + i's form k is phi^-k(sum_l E(d Y0 + l) tau_{k,i,l})
  // (ComposedBits), with E the claim's coefficient on input d Y0 + l. Since
  // E(d Y + j) splits as eq(lo, j) eq(hi, Y), that form is
  //   sum_{i'} e0(Y0 + i') D0_{k,i,i'} + e1(Y0 + i') D1_{k,i,i'},
  //   D0_{k,i,i'} = phi^-k(scale sum_j eq(g0 lo, j) tau_{k,i,d i' + j}),
  // and D1 likewise with alpha: the eq structure is kept.
  struct Block {
    size_t group;            // first group (absolute)
    size_t r;                // groups per word
    const Elt *tau;          // [(k * r + i) * (r d) + l]
  };
  void add_eq_forms(const F &f, size_t logv, size_t ng, const Elt *g0,
                    const Elt *g1, const Elt &alpha, const Elt &scale,
                    std::vector<Elt> &a,
                    const std::vector<Block> &blocks = {}) const {
    check(squaring_chain() && b == 1, "eq forms of the bit stage");
    size_t logd = 0;
    while ((size_t(1) << logd) < d) ++logd;
    check((size_t(1) << logd) == d && logv >= logd, "eq forms: group size");
    parallel::reserve_large(a, d * ng);
    a.resize(d * ng, f.zero());
    const size_t loghi = logv - logd;
    Eqs<F> e0lo(logd, d, g0, f);
    Eqs<F> e1lo(logd, d, g1, f);
    std::vector<Elt> h0(loghi), h1(loghi);
    std::vector<bool> in_block;
    if (!blocks.empty()) {
      in_block.assign(ng, false);
      for (const auto &b : blocks)
        for (size_t i = 0; i < b.r; ++i) in_block.at(b.group + i) = true;
    }
    for (size_t k = 0; k < d; ++k) {
      Elt d0 = f.zero(), d1 = f.zero();
      for (size_t i = 0; i < d; ++i) {
        f.add(d0, f.mulf(e0lo.at(i), twisted_dual[k * d + i]));
        f.add(d1, f.mulf(e1lo.at(i), twisted_dual[k * d + i]));
      }
      f.mul(d1, alpha);
      f.mul(d0, scale);
      f.mul(d1, scale);
      const Elt D0 = phi_inv(f, d0, k), D1 = phi_inv(f, d1, k);
      for (size_t j = 0; j < loghi; ++j) {
        h0[j] = phi_inv(f, g0[logd + j], k);
        h1[j] = phi_inv(f, g1[logd + j], k);
      }
      Eqs<F> e0(loghi, ng, h0.data(), f);
      Eqs<F> e1(loghi, ng, h1.data(), f);
      for (size_t Y = 0; Y < ng; ++Y) {
        if (!in_block.empty() && in_block[Y]) continue;
        f.add(a[k * ng + Y], f.addf(f.mulf(e0.at(Y), D0), f.mulf(e1.at(Y), D1)));
      }
      // The blocks' mixing matrices, per distinct basis.
      const Elt *tau_seen = nullptr;
      std::vector<Elt> M0, M1;
      for (const auto &b : blocks) {
        const size_t D = b.r * d;
        if (b.tau != tau_seen) {
          tau_seen = b.tau;
          M0.assign(b.r * b.r, f.zero());
          M1.assign(b.r * b.r, f.zero());
          for (size_t i = 0; i < b.r; ++i)
            for (size_t ip = 0; ip < b.r; ++ip) {
              const Elt *t = b.tau + (k * b.r + i) * D + d * ip;
              Elt c0 = f.zero(), c1 = f.zero();
              for (size_t j = 0; j < d; ++j) {
                f.add(c0, f.mulf(e0lo.at(j), t[j]));
                f.add(c1, f.mulf(e1lo.at(j), t[j]));
              }
              f.mul(c1, alpha);
              f.mul(c0, scale);
              f.mul(c1, scale);
              M0[i * b.r + ip] = phi_inv(f, c0, k);
              M1[i * b.r + ip] = phi_inv(f, c1, k);
            }
        }
        for (size_t i = 0; i < b.r; ++i) {
          Elt s = f.zero();
          for (size_t ip = 0; ip < b.r; ++ip) {
            f.add(s, f.mulf(e0.at(b.group + ip), M0[i * b.r + ip]));
            f.add(s, f.mulf(e1.at(b.group + ip), M1[i * b.r + ip]));
          }
          f.add(a[k * ng + b.group + i], s);
        }
      }
    }
  }

  // The T-value of d B-coordinates (the prover's packing).
  Elt pack(const F &f, const Elt *x, size_t n) const {
    Elt p = f.zero();
    for (size_t j = 0; j < d && j < n; ++j) f.add(p, f.mulf(beta[j], x[j]));
    return p;
  }
  // pack() on coordinates the prover has checked to lie in B: in odd
  // characteristic over the prime subfield (b = 1), whose elements are
  // their first coordinate, by scalar multiplications; the same value.
  Elt pack_checked(const F &f, const Elt *x, size_t n) const {
    if constexpr (!F::kCharacteristicTwo && has_scalar_mul<F>::value) {
      if (b == 1) {
        Elt p = f.zero();
        for (size_t j = 0; j < d && j < n; ++j)
          f.add(p, f.mulf(beta[j], x[j].e[0]));
        return p;
      }
    }
    return pack(f, x, n);
  }
  // The d B-coordinates of a T-value P (the prover's unpacking):
  // x_j = Tr_{T/B}(beta*_j p) = sum_k phi^k(beta*_j) phi^k(p).
  void coordinates(const F &f, const Elt &p, Elt *x) const {
    std::vector<Elt> pk(d);
    pk[0] = p;
    // P is a witness value: frobenius_power_ct.
    for (size_t k = 1; k < d; ++k) pk[k] = frobenius_power_ct(f, p, b * k);
    for (size_t j = 0; j < d; ++j) {
      Elt s = f.zero();
      for (size_t k = 0; k < d; ++k)
        f.add(s, f.mulf(twisted_dual[k * d + j], pk[k]));
      x[j] = s;
    }
  }

  // The stage's transcript label (tree_zk.h, gordiehowe.stage:<label>). The
  // proof binds these bytes, so the mode tags keep their original spelling:
  // "chain" for squaring-chain masks, "linear" for subfield masks.
  std::string transcript_label() const {
    return "GF(p^" + std::to_string(b) + ") < GF(p^" + std::to_string(t) +
           ") " + (squaring_chain() ? "chain" : "linear");
  }

 private:
  static constexpr bool kTwistMaps =
      std::is_same_v<F, GF2_128<>> || std::is_same_v<F, GF2_256<>>;
  // phi^-k, 0 < k < d, as linear maps (add_forms).
  std::vector<LinearMap<F>> inv_map_;
  // An odd legacy root stage over a native field, whose phi^-k and
  // multiplication by beta*_j are scaled permutations of the prime
  // coordinates (ExtensionBasis::Native): their composition x -> beta*_j
  // phi^-k(x), the term of coordinate j in form k, sends residue i to
  // residue mono_out_[(k d + j) N + i] times mono_scale_ of the same index.
  // Each form's residue then gets one wide sum of d products and one
  // reduction (PrimeCoordinates) in place of 2 d reduced products per
  // coordinate. Found by evaluation on the prime units; empty when a
  // composition is not monomial.
  std::vector<uint32_t> mono_out_;
  std::vector<uint64_t> mono_scale_;
  void monomial_forms(const F &f) {
    if constexpr (!F::kCharacteristicTwo && PrimeCoordinates<F>::kSupported &&
                  ExtensionBasis<F>::Native) {
      if (!legacy_root) return;
      using PC = PrimeCoordinates<F>;
      constexpr size_t N = PC::N;
      if (N != d) return;
      const auto &eb = ExtensionBasis<F>::get(f);
      std::vector<uint32_t> out(d * d * N);
      std::vector<uint64_t> sc(d * d * N);
      for (size_t k = 0; k < d; ++k)
        for (size_t j = 0; j < d; ++j)
          for (size_t i = 0; i < N; ++i) {
            Elt u = f.zero();
            PC::set(u, i, 1);
            const Elt y = eb.mul_dual(j, eb.phi_public(u, d - k, f), f);
            size_t nz = 0;
            for (size_t o = 0; o < N; ++o)
              if (PC::get(y, o) != 0) {
                ++nz;
                out[(k * d + j) * N + i] = uint32_t(o);
                sc[(k * d + j) * N + i] = PC::get(y, o);
              }
            if (nz != 1) return;
          }
      mono_out_ = std::move(out);
      mono_scale_ = std::move(sc);
    }
  }
  void add_monomial_forms(const F &f, const Elt *c, size_t ncoord, size_t ng,
                          std::vector<Elt> &a) const {
    if constexpr (!F::kCharacteristicTwo && PrimeCoordinates<F>::kSupported) {
      using PC = PrimeCoordinates<F>;
      constexpr size_t N = PC::N;
      // Each (k, g) adds into its own a[k * ng + g]: under a runner the
      // groups run in chunks.
      parallel::for_chunks(
          ng, parallel::grain_for(ng, parallel::kChunks),
          [&](size_t g0, size_t g1) {
            for (size_t g = g0; g < g1; ++g) {
              const size_t nj = std::min(d, ncoord - std::min(ncoord, g * d));
              bool any = false;
              for (size_t j = 0; j < nj; ++j)
                any = any || c[g * d + j] != f.zero();
              if (!any) continue;
              for (size_t k = 0; k < d; ++k) {
                typename PC::Acc acc[N];
                for (size_t j = 0; j < nj; ++j) {
                  const Elt &x = c[g * d + j];
                  const size_t at = (k * d + j) * N;
                  for (size_t i = 0; i < N; ++i)
                    PC::mac(acc[mono_out_[at + i]], mono_scale_[at + i],
                            PC::get(x, i));
                }
                Elt y = f.zero();
                for (size_t o = 0; o < N; ++o) PC::set(y, o, PC::reduce(acc[o]));
                f.add(a[k * ng + g], y);
              }
            }
          });
    }
  }
  // GF(2) in T: T's prime basis and its dual for Tr_{T/GF(2)} (PackedBasis).
  void bit_basis(const F &f) {
    const auto &s = SubfieldInfo<F>::get(f, t);
    check(d <= 64, "bit stage of degree above 64");
    beta = s.basis;
    std::vector<uint64_t> T(d, 0), inv(d, 0);
    for (size_t i = 0; i < d; ++i)
      for (size_t j = 0; j < d; ++j) {
        const Elt tr = trace2(f, f.mulf(beta[i], beta[j]));
        if (tr == f.one()) {
          T[i] |= uint64_t(1) << j;
        } else {
          check(tr == f.zero(), "trace of a subfield element outside GF(2)");
        }
      }
    for (size_t i = 0; i < d; ++i) inv[i] = uint64_t(1) << i;
    for (size_t c = 0; c < d; ++c) {
      size_t p = c;
      while (p < d && !((T[p] >> c) & 1)) ++p;
      check(p < d, "trace form is degenerate");
      std::swap(T[c], T[p]);
      std::swap(inv[c], inv[p]);
      for (size_t r = 0; r < d; ++r)
        if (r != c && ((T[r] >> c) & 1)) {
          T[r] ^= T[c];
          inv[r] ^= inv[c];
        }
    }
    dual.assign(d, f.zero());
    for (size_t i = 0; i < d; ++i)
      for (size_t j = 0; j < d; ++j)
        if ((inv[i] >> j) & 1) f.add(dual[i], beta[j]);
  }
  Elt trace2(const F &f, Elt x) const {
    Elt s = f.zero();
    for (size_t k = 0; k < t; ++k) {
      f.add(s, x);
      x = f.mulf(x, x);
    }
    return s;
  }
  // A power basis 1, g, ..., g^(d-1) of T over B, g of degree d over B, and
  // its dual for Tr_{T/B} (subfield-masks stages, and squaring-chain-masks
  // stages over B > GF(2)). In characteristic 2, g is T's generator
  // g_t = x^((2^n - 1)/(2^t - 1)) (SubfieldInfo::generator), the element
  // whose powers are SubfieldInfo(t)'s basis; it has degree t over GF(2), so
  // degree d over B.
  void power_basis(const F &f) {
    Elt g = f.zero();
    bool found = false;
    if constexpr (F::kCharacteristicTwo) {
      g = SubfieldInfo<F>::generator(f, t);
      found = true;
      for (size_t k = 1; k < d && found; ++k)
        if (phi(f, g, k) == g) found = false;
    } else {
      // Candidates: T's prime basis, or K's basis over S0 for T = K.
      std::vector<Elt> cand;
      if (root) {
        const auto &eb = ExtensionBasis<F>::get(f);
        cand.assign(eb.beta.begin(), eb.beta.end());
      } else {
        cand = SubfieldInfo<F>::get(f, t).basis;
      }
      for (size_t i = 0; i < cand.size() && !found; ++i)
        for (size_t j = i; j < cand.size() && !found; ++j) {
          g = i == j ? cand[i] : f.addf(cand[i], cand[j]);
          found = true;
          for (size_t k = 1; k < d && found; ++k)
            if (phi(f, g, k) == g) found = false;
        }
    }
    check(found, "no generator of the stage's top field");
    beta.assign(d, f.one());
    for (size_t i = 1; i < d; ++i) beta[i] = f.mulf(beta[i - 1], g);
    // Tr_{T/B}(beta_i beta_j), inverted by Gauss-Jordan in K.
    std::vector<std::vector<Elt>> M(d, std::vector<Elt>(2 * d, f.zero()));
    for (size_t i = 0; i < d; ++i) {
      for (size_t j = 0; j < d; ++j) {
        const Elt x = f.mulf(beta[i], beta[j]);
        Elt tr = f.zero();
        for (size_t k = 0; k < d; ++k) f.add(tr, phi(f, x, k));
        M[i][j] = tr;
      }
      M[i][d + i] = f.one();
    }
    for (size_t c = 0; c < d; ++c) {
      size_t p = c;
      while (p < d && M[p][c] == f.zero()) ++p;
      check(p < d, "relative trace form nonsingular");
      std::swap(M[p], M[c]);
      const Elt inv = f.invertf(M[c][c]);
      for (auto &x : M[c]) f.mul(x, inv);
      for (size_t r = 0; r < d; ++r)
        if (r != c) {
          const Elt a = M[r][c];
          for (size_t j = 0; j < 2 * d; ++j) f.sub(M[r][j], f.mulf(a, M[c][j]));
        }
    }
    dual.assign(d, f.zero());
    for (size_t i = 0; i < d; ++i)
      for (size_t j = 0; j < d; ++j) f.add(dual[i], f.mulf(M[i][d + j], beta[j]));
  }
};

// A stage's Ligero coefficients without its forms: the combination
// sum_k w_k a_k[g] of the forms add_forms builds from coefficients C on
// the groups' B-coordinates. Since phi^-k(phi^k(beta*_j)) = beta*_j,
//
//     a_k[g] = sum_j beta*_j phi^-k(c_{g,j}),
//     sum_k w_k a_k[g] = sum_j M_j(c_{g,j}),  M_j(x) = beta*_j R(x),
//     R = sum_k w_k phi^-k,
//
// and each M_j is linear over the prime field: in characteristic 2 one
// GF(2)-linear map (LinearMap), otherwise an N x N matrix on the prime
// coordinates (PrimeCoordinates). So a coordinate costs one map in place
// of the forms' d products and twists per group and the combination's d
// products. W and C are public, so the maps' tables are no leak.
template <class F>
class StageCoefficients {
 public:
  using Elt = typename F::Elt;
  StageCoefficients(const F &f, const PackingStage<F> &st, const Elt *w)
      : f_(f), d_(st.d) {
    static_assert(PackingStage<F>::kCoefficients,
                  "coefficients without forms: a linear twist");
    if constexpr (F::kCharacteristicTwo) {
      // R's columns from phi^-k's, then M_j's.
      constexpr size_t kCols = 8 * sizeof(Elt);
      std::vector<Elt> r(kCols), col(kCols);
      for (size_t c = 0; c < kCols; ++c) {
        typename F::Accum sum{};
        for (size_t k = 0; k < d_; ++k)
          f.mac(sum, w[k], st.phi_inv_columns[k * kCols + c]);
        r[c] = f.reduce(sum);
      }
      maps_.reserve(d_);
      for (size_t j = 0; j < d_; ++j) {
        for (size_t c = 0; c < kCols; ++c) col[c] = f.mulf(st.dual[j], r[c]);
        maps_.push_back(LinearMap<F>::of_columns(f, col.data()));
      }
    } else {
      // m_[(j N + i) N + o]: residue o of M_j(u_i), from R(u_i).
      constexpr size_t N = PC::N;
      m_.assign(d_ * N * N, 0);
      for (size_t i = 0; i < N; ++i) {
        Elt u = f.zero();
        PC::set(u, i, 1);
        Elt ru = f.mulf(w[0], u);
        for (size_t k = 1; k < d_; ++k)
          f.add(ru, f.mulf(w[k], st.phi_inv(f, u, k)));
        for (size_t j = 0; j < d_; ++j) {
          const Elt y = f.mulf(st.dual[j], ru);
          for (size_t o = 0; o < N; ++o)
            m_[(j * N + i) * N + o] = PC::get(y, o);
        }
      }
    }
  }

  // Characteristic 2: M_j as a map.
  const LinearMap<F> &map(size_t j) const { return maps_[j]; }

  // v[g] += sum_j M_j(c_{g,j}) for g < NG, C over NCOORD coordinates (a
  // short last group's missing ones zero). Groups whose coordinates are
  // all zero add nothing and are skipped. Under a runner the groups run in
  // chunks, each adding into its own v[g].
  void add(const Elt *c, size_t ncoord, size_t ng, Elt *v) const {
    const size_t d = d_;
    parallel::for_chunks(
        ng, parallel::grain_for(ng, parallel::kChunks),
        [&](size_t g0, size_t g1) {
          if constexpr (F::kCharacteristicTwo) {
            // A block's groups with a nonzero coordinate, then per j their
            // coordinates j through M_j.
            constexpr size_t kBlock = 128;
            Elt x[kBlock];
            size_t live[kBlock];
            for (size_t b = g0; b < g1; b += kBlock) {
              const size_t e = std::min(g1, b + kBlock);
              size_t nl = 0;
              for (size_t g = b; g < e; ++g) {
                bool any = false;
                for (size_t j = 0; j < d && g * d + j < ncoord; ++j)
                  any = any || c[g * d + j] != f_.zero();
                if (any) live[nl++] = g;
              }
              if (nl == 0) continue;
              for (size_t j = 0; j < d; ++j) {
                for (size_t t = 0; t < nl; ++t) {
                  const size_t i = live[t] * d + j;
                  x[t] = i < ncoord ? c[i] : f_.zero();
                }
                maps_[j].apply(x, x, nl);
                for (size_t t = 0; t < nl; ++t) f_.add(v[live[t]], x[t]);
              }
            }
          } else {
            constexpr size_t N = PC::N;
            for (size_t g = g0; g < g1; ++g) {
              const size_t nj = std::min(d, ncoord - std::min(ncoord, g * d));
              bool any = false;
              for (size_t j = 0; j < nj; ++j)
                any = any || c[g * d + j] != f_.zero();
              if (!any) continue;
              typename PC::Acc acc[N];
              for (size_t j = 0; j < nj; ++j) {
                const Elt &x = c[g * d + j];
                const uint64_t *mj = &m_[j * N * N];
                for (size_t i = 0; i < N; ++i) {
                  const uint64_t xi = PC::get(x, i);
                  for (size_t o = 0; o < N; ++o) PC::mac(acc[o], mj[i * N + o], xi);
                }
              }
              Elt y = f_.zero();
              for (size_t o = 0; o < N; ++o) PC::set(y, o, PC::reduce(acc[o]));
              f_.add(v[g], y);
            }
          }
        });
  }

 private:
  using PC = PrimeCoordinates<F>;
  const F &f_;
  size_t d_;
  std::vector<LinearMap<F>> maps_;
  std::vector<uint64_t> m_;
};

// add_word_maps' chunks when AT does not decrease: NC + 1 word cuts, the
// inner ones at multiples of GRAIN moved forward to the next group's first
// word, so that no group (AT[y] - OFF) / D has words in two chunks.
inline std::vector<size_t> word_cuts(const Positions &at, size_t nc,
                                     size_t grain, size_t off, size_t d) {
  const size_t ny = at.size();
  std::vector<size_t> cut(nc + 1, ny);
  cut[0] = 0;
  for (size_t c = 1; c < nc; ++c) {
    size_t y = std::min(ny, std::max(c * grain, cut[c - 1]));
    while (y < ny && y > 0 && (at[y] - off) / d == (at[y - 1] - off) / d) ++y;
    cut[c] = y;
  }
  return cut;
}

// add_word_maps' chunks otherwise: NC + 1 position cuts, Positions::cuts
// with the inner ones moved up to a group's first position OFF + k D (D a
// power of two) and the outer ones taking every position, so that no
// group's positions fall in two chunks. Chunk c takes the positions in
// [cut[c], cut[c + 1]).
inline std::vector<size_t> group_cuts(const Positions &at, size_t nc,
                                      size_t off, size_t d) {
  std::vector<size_t> cut = at.cuts(nc);
  cut.front() = off;
  cut.back() = SIZE_MAX;
  for (size_t c = 1; c < nc; ++c)
    cut[c] = std::max(cut[c - 1], cut[c] <= off
                                      ? off
                                      : off + ((cut[c] - off + d - 1) & ~(d - 1)));
  return cut;
}

// v[g] += M_j(alpha[y]) for each word y < AT.size() at coordinate
// i = AT[y] - OFF of a characteristic-2 stage's region, group g = i / d and
// position j = i % d, with M the stage's d maps (d a power of two): the
// root's product parts (tree_zk.h's add_products). Words of one group may
// come in any order. Under a runner the words go in chunks, each adding
// into its own groups of V: when AT does not decrease (the common layout),
// chunks of words cut at group boundaries; otherwise chunks of positions
// cut at group boundaries, each taking the words at its positions. Field
// sums are exact, so V is the same either way.
template <class F>
void add_word_maps(const F &f, const std::vector<LinearMap<F>> &m, size_t off,
                   const Positions &at, const typename F::Elt *alpha,
                   typename F::Elt *v) {
  using Elt = typename F::Elt;
  const size_t d = m.size(), ny = at.size();
  // Group and position by a shift and a mask.
  size_t log_d = 0;
  while ((size_t(1) << log_d) < d) ++log_d;
  check((size_t(1) << log_d) == d, "word maps: a power of two");
  // The words WALK gives (runs as Positions::each gives them) through
  // their maps, SINK(g, value) for a word of group G. A group's d words at
  // consecutive positions (the common layout) join a tile of 8 groups,
  // which takes each M_j once on 8 words; other words go by position j into
  // blocks of their own.
  auto run = [&](auto &&walk, auto &&sink) {
    constexpr size_t kTile = 8, kBlock = 128;
    std::vector<Elt> tile(d * kTile), buf(d * kBlock);
    // Each tile's group or first word, and each block word's group or word.
    std::vector<size_t> first(kTile), to(d * kBlock), cnt(d, 0);
    size_t nt = 0, nb = 0;
    auto flush_tile = [&] {
      for (size_t j = 0; j < d; ++j) {
        Elt *z = &tile[j * kTile];
        m[j].apply(z, z, nt);
        for (size_t t = 0; t < nt; ++t) sink(first[t], z[t]);
      }
      nt = 0;
    };
    auto flush_block = [&] {
      for (size_t j = 0; j < d; ++j) {
        Elt *z = &buf[j * kBlock];
        m[j].apply(z, z, cnt[j]);
        for (size_t q = 0; q < cnt[j]; ++q) sink(to[j * kBlock + q], z[q]);
        cnt[j] = 0;
      }
      nb = 0;
    };
    walk([&](size_t y, size_t pos, size_t n) {
      for (size_t k = 0; k < n;) {
        const size_t i = pos + k - off;
        if ((i & (d - 1)) == 0 && k + d <= n) {
          // Through local pointers: an element store may alias anything
          // (its vector type), which would reload the tile's pointer and
          // count at each word.
          Elt *const z = tile.data() + nt;
          const Elt *const a = alpha + y + k;
          for (size_t j = 0; j < d; ++j) z[j * kTile] = a[j];
          first[nt++] = i >> log_d;
          if (nt == kTile) flush_tile();
          k += d;
          continue;
        }
        const size_t j = i & (d - 1);
        buf[j * kBlock + cnt[j]] = alpha[y + k];
        to[j * kBlock + cnt[j]++] = i >> log_d;
        // A block holds kBlock words of each position: flush before one
        // could overflow.
        if (cnt[j] == kBlock) flush_block();
        ++nb;
        ++k;
      }
    });
    if (nt != 0) flush_tile();
    if (nb != 0) flush_block();
  };
  const size_t grain = parallel::grain_for(ny, parallel::kChunks);
  if (parallel::chunks(ny, grain) < 2) {
    run([&](auto &&fn) { at.each(fn); },
        [&](size_t g, const Elt &x) { f.add(v[g], x); });
    return;
  }
  // Under a runner, with AT not decreasing: the chunks' first words
  // moved forward to the next group's first word, so that no group's words
  // fall in two chunks and each chunk adds into its own groups of V. No
  // buffer of NY values is allocated, written and freed per call (a fresh
  // allocation of that size faults on every page, on the calling thread).
  // The cuts depend on the public positions only.
  if (at.nondecreasing()) {
    const std::vector<size_t> cut =
        word_cuts(at, parallel::chunks(ny, grain), grain, off, d);
    const size_t nc = cut.size() - 1;
    parallel::for_chunks(nc, 1, [&](size_t b, size_t e) {
      for (size_t c = b; c < e; ++c)
        run([&](auto &&fn) { at.each(cut[c], cut[c + 1], fn); },
            [&](size_t g, const Elt &x) { f.add(v[g], x); });
    });
    return;
  }
  // Otherwise chunks of positions (Positions::cuts) moved up to group
  // boundaries, so that no group's positions fall in two chunks: each chunk
  // takes the words at its positions (Positions::each_in, one walk of AT's
  // runs per chunk) and adds into its own groups of V. No buffer of NY
  // values is allocated, written and freed per call.
  const std::vector<size_t> cut =
      group_cuts(at, parallel::chunks(ny, grain), off, d);
  const size_t nc = cut.size() - 1;
  parallel::for_chunks(nc, 1, [&](size_t b, size_t e) {
    for (size_t c = b; c < e; ++c)
      if (cut[c] < cut[c + 1])
        run([&](auto &&fn) { at.each_in(cut[c], cut[c + 1], fn); },
            [&](size_t g, const Elt &x) { f.add(v[g], x); });
  });
}

template <class F>
void PackingStage<F>::add_coefficients(const F &f, const Elt *w, const Elt *c,
                                       size_t ncoord, size_t ng, Elt *v) const {
  StageCoefficients<F>(f, *this, w).add(c, ncoord, ng, v);
}

// The bits of GF(2^D) words viewed through the packing tree's path
// GF(2) < N_1 < N_2 < ... < GF(2^D): the bit stage GF(2) < N_1 and the
// stages above it, in either mode (the reduction above, applied stage by
// stage; only their bases enter).
//
// A word w is decoded top-down: its coordinates over each N_m in the basis
// delta^(m) of N_(m+1)/N_m, down to r = D / [N_1 : GF(2)] values y_i of N_1,
// each of which the bit stage decodes into d bits b_{i,j}. So
//   w = sum_{i,j} t_{i,j} b_{i,j},  t_{i,j} = beta_j delta^(1)_{i_1}
//       delta^(2)_{i_2} ...,  i = i_1 + d_1 (i_2 + d_2 (...)),
// with d_m = [N_(m+1) : N_m]: the tower basis, tower bit i d + j.
//
// The view's bit l is the word's canonical bit c_l (the coefficient of
// SubfieldInfo<F>(D)'s basis element l), the order the circuit reads, and
// c_l = sum_m P_{l,m} b_m with P_{l,m} the canonical coordinate l of the
// tower element m: a fixed GF(2)-linear map, which the system description
// records. A claim sum_l v_l c_l is sum_m (P^T v)_m b_m, so the bit
// stage's form k of group i is
//   phi^-k(sum_j phi^k(beta*_j) (P^T v)_{i d + j})
//     = phi^-k(sum_l v_l tau_{k,i,l}),
//   tau_{k,i,l} = phi^k(rho_{i,l}),  rho_{i,l} = sum_j P_{l, i d + j} beta*_j,
// since phi is additive and P has entries 0 and 1. The basis change sits
// in the forms' coefficients and adds no witness.
template <class F>
struct ComposedBits {
  using Elt = typename F::Elt;
  size_t D = 0, d = 0, r = 0;  // word degree, bit-stage degree, groups per word
  std::vector<uint64_t> P;     // P[l], bit m: canonical coordinate l of t_m
  std::vector<Elt> tau;        // [(k * r + i) * D + l]

  ComposedBits() = default;
  // BITS: GF(2) < N_1. UPPER: N_1 < N_2, ..., up to GF(2^D), in either
  // mode.
  ComposedBits(const F &f, const PackingStage<F> &bits,
               const std::vector<const PackingStage<F> *> &upper) {
    check(bits.squaring_chain() && bits.b == 1,
          "composed bits: the bit stage first");
    d = bits.d;
    D = d;
    size_t below = bits.t;
    for (const auto *s : upper) {
      check(s->b == below, "composed bits: a path of stages");
      below = s->t;
      D *= s->d;
    }
    check(D == below && D <= 64, "composed bits: words of at most 64 bits");
    r = D / d;
    P.assign(D, 0);
    if constexpr (F::kCharacteristicTwo) {
      const auto &canon = SubfieldInfo<F>::get(f, D);
      for (size_t i = 0; i < r; ++i) {
        Elt delta = f.one();
        size_t rest = i;
        for (const auto *s : upper) {
          delta = f.mulf(delta, s->beta[rest % s->d]);
          rest /= s->d;
        }
        for (size_t j = 0; j < d; ++j) {
          const uint64_t u = canon.bits(f, f.mulf(delta, bits.beta[j]));
          for (size_t l = 0; l < D; ++l)
            if ((u >> l) & 1) P[l] |= uint64_t(1) << (i * d + j);
        }
      }
    }
    tau.assign(d * r * D, f.zero());
    for (size_t i = 0; i < r; ++i)
      for (size_t l = 0; l < D; ++l) {
        Elt rho = f.zero();
        for (size_t j = 0; j < d; ++j)
          if ((P[l] >> (i * d + j)) & 1) f.add(rho, bits.dual[j]);
        for (size_t k = 0; k < d; ++k)
          tau[(k * r + i) * D + l] = bits.phi(f, rho, k);
      }
  }

  // The bit stage's forms of a claim with coefficients V on the D
  // canonical bits of a word whose groups are G0 .. G0 + r - 1 of NG: adds
  // into a[k * ng + g0 + i].
  void add_forms(const F &f, const PackingStage<F> &bits, const Elt *v,
                 size_t ng, size_t g0, std::vector<Elt> &a) const {
    parallel::reserve_large(a, d * ng);
    a.resize(d * ng, f.zero());
    for (size_t k = 0; k < d; ++k)
      for (size_t i = 0; i < r; ++i) {
        typename F::Accum sum{};
        const Elt *t = &tau[(k * r + i) * D];
        for (size_t l = 0; l < D; ++l) f.mac(sum, t[l], v[l]);
        f.add(a[k * ng + g0 + i], bits.phi_inv(f, f.reduce(sum), k));
      }
  }
};

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_STAGE_H_
