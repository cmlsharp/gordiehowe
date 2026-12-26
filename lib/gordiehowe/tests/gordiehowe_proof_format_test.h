// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests of a parameter set's proof format
// (params/param_sets.h's ProofFormat): small systems at a parameter set P,
// compiled under the compile profile the examples use (setup.h's
// mac_profile<P>), and a serialized proof's components by offset.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_GORDIEHOWE_PROOF_FORMAT_TEST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_GORDIEHOWE_PROOF_FORMAT_TEST_H_

#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/instances.h"
#include "gordiehowe/proof_bytes.h"
#include "gordiehowe/system.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe::format_testing {

// Whether PREP rejects PROOF (a parse failure may throw).
template <class Prep>
bool rejects(const Prep &prep, const std::vector<uint8_t> &proof,
             bool multithreaded = false) {
  try {
    return !prep.verify(proof, nullptr, multithreaded);
  } catch (const std::runtime_error &) {
    return true;
  }
}

// One component of a serialized proof: its name (<domain>.<component> in
// a domain's section), its domain's index (-1 outside the sections), and
// where it lies.
struct Part {
  std::string name;
  int domain;
  size_t offset, length;
};

// The components of the proof PB counts, in the proof's order. The opened
// columns' elements and run lengths interleave: one part, <D>.columns. The
// seal, when the proof has one, is the last part.
inline std::vector<Part> parts_of(const ProofBytes &pb) {
  std::vector<Part> parts;
  size_t at = 0;
  auto part = [&](const std::string &name, int domain, size_t n) {
    parts.push_back({name, domain, at, n});
    at += n;
  };
  part("seed", -1, pb.seed);
  for (size_t k = 1; k < pb.grind.size(); ++k)
    part("grind_p" + std::to_string(k), -1, pb.grind[k]);
  for (size_t k = 1; k < pb.late.size(); ++k)
    part("late_p" + std::to_string(k), -1, pb.late[k]);
  for (size_t d = 0; d < pb.domains.size(); ++d) {
    const DomainProofBytes &db = pb.domains[d];
    const ZkProofBytes &z = db.zk;
    const int i = static_cast<int>(d);
    part(db.name + ".batch", i, db.batch);
    part(db.name + ".root", i, z.root);
    part(db.name + ".gkr", i, z.sumcheck);
    part(db.name + ".stage", i, z.packed_m);
    part(db.name + ".root_m", i, z.extension_m);
    part(db.name + ".ldt", i, z.y_ldt);
    part(db.name + ".linear", i, z.y_dot);
    part(db.name + ".quad0", i, z.y_quad_0);
    part(db.name + ".quad2", i, z.y_quad_2);
    part(db.name + ".grind", i, z.grind);
    part(db.name + ".salts", i, z.nonces);
    part(db.name + ".columns", i, z.columns + z.column_runs);
    part(db.name + ".path_count", i, z.path_count);
    part(db.name + ".path", i, z.path);
  }
  if (pb.seal != 0) part("seal", -1, pb.seal);
  return parts;
}

// The part NAME of PARTS.
inline const Part &part_named(const std::vector<Part> &parts,
                              const std::string &name) {
  for (const Part &p : parts)
    if (p.name == name) return p;
  throw std::logic_error("no part " + name);
}

// One domain at the parameter set P, H over P's hash field: N Bit cells
// with two committed expressions of them. No late message.
template <class P>
struct OneDomain {
  using Hash = typename P::ProtocolHash;
  using Env = examples::HashEnv<P>;
  using HF = typename Env::HF;
  using Sys = ConstraintSystem<typename P::ProtocolHash, HF>;
  using HV = std::vector<typename HF::Elt>;
  Env env;
  Sys cs{"gh-proof-format-one"};
  Ref<HF, Bit, Committed> xh;
  size_t len;
  std::unique_ptr<typename Sys::Compiled> c;
  explicit OneDomain(size_t n)
      : OneDomain(n, examples::mac_profile<P>("gh-proof-format-test")) {}
  OneDomain(size_t n, const CompileProfile &cp) : len(n) {
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    xh = H.priv(Bit{}, "xh", n);
    H.priv("lin", xh + xh.rotate(1, 0));
    H.priv("quad", xh & xh.rotate(3, 0));
    c = compile(cs, cp);
  }
  typename Sys::Assignment witness() const {
    HV v;
    for (size_t i = 0; i < len; ++i)
      v.push_back((i * 37) % 5 < 2 ? env.hf.one() : env.hf.zero());
    typename Sys::Assignment w;
    w.set(xh, v);
    return w;
  }
};

// Two domains at the parameter set P, H over P's hash field and A over its
// emulated field (a Goldilocks extension): N Bit cells of H with two
// committed expressions of them, Bit advice of A copying them, and one
// equality between the two (a polynomial MAC, whose tag is a late message).
template <class P>
struct TwoDomains {
  using Hash = typename P::ProtocolHash;
  using Env = examples::mldsa::emulated::Env<P>;
  using HF = typename Env::HF;
  using AF = typename Env::AF;
  using Sys = typename Env::Sys;
  using HV = std::vector<typename HF::Elt>;
  using AV = std::vector<typename AF::Elt>;
  Env env;
  Sys cs{"gh-proof-format-two"};
  Ref<HF, Bit, Committed> xh;
  Ref<AF, Bit, Committed> xa;
  size_t len;
  std::unique_ptr<typename Sys::Compiled> c;
  explicit TwoDomains(size_t n)
      : TwoDomains(n, examples::mac_profile<P>("gh-proof-format-test")) {}
  TwoDomains(size_t n, const CompileProfile &cp) : len(n) {
    auto &H = cs.domain(examples::published_profile<P>(env.hf, env.rsh), "H");
    auto &A =
        cs.domain(examples::published_profile<P>(env.af, env.rsa.factory()), "A");
    xh = H.priv(Bit{}, "xh", n);
    H.priv("lin", xh + xh.rotate(1, 0));
    H.priv("quad", xh & xh.rotate(3, 0));
    const AF *pa = &env.af;
    const HF *ph = &env.hf;
    xa = A.priv(Bit{}, "xa", n, depends_on(xh), [pa, ph](const HV &b) {
      AV out;
      for (const auto &x : b)
        out.push_back(x == ph->one() ? pa->one() : pa->zero());
      return out;
    });
    assert_same_bits(xh, xa);
    c = compile(cs, cp);
  }
  typename Sys::Assignment witness() const {
    HV v;
    for (size_t i = 0; i < len; ++i)
      v.push_back((i * 37) % 5 < 2 ? env.hf.one() : env.hf.zero());
    typename Sys::Assignment w;
    w.set(xh, v);
    return w;
  }
  // FN(f) for the field f of the domain NAME.
  template <class Fn>
  void with_domain_field(const std::string &name, Fn &&fn) const {
    if (name == "H")
      fn(env.hf);
    else
      fn(env.af);
  }
};

// Three domains at the parameter set P, the composite signature's fields:
// H over P's hash field, A over F_p256 and B over P's ML-DSA native field.
// N Bit cells of H with two committed expressions of them, Bit advice of A
// and of B copying them, and an equality of H's cells with each copy (two
// polynomial MACs, each with a late tag).
template <class P>
struct ThreeDomains {
  using Hash = typename P::ProtocolHash;
  using Env = examples::composite::Env<P>;
  using HF = typename Env::HF;
  using PF = examples::composite::PF;
  using BF = typename Env::BF;
  using Sys = typename Env::Sys;
  using HV = std::vector<typename HF::Elt>;
  Env env;
  Sys cs{"gh-proof-format-three"};
  Ref<HF, Bit, Committed> xh;
  Ref<PF, Bit, Committed> xa;
  Ref<BF, Bit, Committed> xb;
  size_t len;
  std::unique_ptr<typename Sys::Compiled> c;
  explicit ThreeDomains(size_t n)
      : ThreeDomains(n, examples::mac_profile<P>("gh-proof-format-test")) {}
  ThreeDomains(size_t n, const CompileProfile &cp) : len(n) {
    auto &H = cs.domain(examples::composite::h_profile(env), "H");
    auto &A = cs.domain(examples::composite::a_profile(env), "A");
    auto &B = cs.domain(examples::composite::b_profile(env), "B");
    xh = H.priv(Bit{}, "xh", n);
    H.priv("lin", xh + xh.rotate(1, 0));
    H.priv("quad", xh & xh.rotate(3, 0));
    const HF *ph = &env.hf;
    const BF *pb = &env.bf;
    xa = A.priv(Bit{}, "xa", n, depends_on(xh), [ph](const HV &b) {
      std::vector<typename PF::Elt> out;
      for (const auto &x : b)
        out.push_back(x == ph->one() ? p256_base.one() : p256_base.zero());
      return out;
    });
    xb = B.priv(Bit{}, "xb", n, depends_on(xh), [ph, pb](const HV &b) {
      std::vector<typename BF::Elt> out;
      for (const auto &x : b)
        out.push_back(x == ph->one() ? pb->one() : pb->zero());
      return out;
    });
    assert_same_bits(xh, xa);
    assert_same_bits(xh, xb);
    c = compile(cs, cp);
  }
  typename Sys::Assignment witness() const {
    HV v;
    for (size_t i = 0; i < len; ++i)
      v.push_back((i * 37) % 5 < 2 ? env.hf.one() : env.hf.zero());
    typename Sys::Assignment w;
    w.set(xh, v);
    return w;
  }
};

}  // namespace proofs::gordiehowe::format_testing

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_GORDIEHOWE_PROOF_FORMAT_TEST_H_
