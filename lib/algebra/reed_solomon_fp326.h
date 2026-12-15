// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// As for P-256, the polynomial and the codeword are over the prime
// field. Only the FFT convolution uses the quadratic extension.

#ifndef PRIVACY_PROOFS_ZK_LIB_ALGEBRA_REED_SOLOMON_FP326_H_
#define PRIVACY_PROOFS_ZK_LIB_ALGEBRA_REED_SOLOMON_FP326_H_

#include "algebra/convolution.h"
#include "algebra/fp2.h"
#include "algebra/fp326.h"
#include "algebra/reed_solomon.h"

namespace proofs {

class Fp326ReedSolomon {
 public:
  using F2 = Fp2<Fp326>;
  using Convolution = FFTExtConvolutionFactory<Fp326, F2>;
  using Factory = ReedSolomonFactory<Fp326, Convolution>;

  // (2 + i)^((p^2 - 1) / 2^31), where i^2 = -1. Its 2^30-th power is -1.
  static F2::Elt root(const F2 &f) {
    return f.of_string(
        "514543940403240683413796767671042523581420514119685677811088388338"
        "28125825811267332657194034068014",
        "398363218966519018685467732364011900829616071099394568855963694947"
        "28289260861698466926009508624921");
  }

  explicit Fp326ReedSolomon(const Fp326 &f)
      : f2_(f), conv_(f, f2_, root(f2_), 1ull << 31), rsf_(conv_, f) {}
  const Factory &factory() const { return rsf_; }

 private:
  F2 f2_;
  Convolution conv_;
  Factory rsf_;
};

}  // namespace proofs

#endif  // PRIVACY_PROOFS_ZK_LIB_ALGEBRA_REED_SOLOMON_FP326_H_
