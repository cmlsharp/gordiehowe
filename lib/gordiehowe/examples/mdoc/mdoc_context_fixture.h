// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The context's tests of mdoc's domain H (mdoc_context_test.cc,
// mdoc_namespace_test.cc): a case's context, the test system of domain H
// alone per attribute count and checks, and whether a witness has an
// accepted proof. Each file has its own copy (anonymous namespace).

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_CONTEXT_FIXTURE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_CONTEXT_FIXTURE_H_

#include <cstddef>
#include <cstdint>
#include <exception>
#include <functional>
#include <map>
#include <memory>
#include <vector>

#include "gordiehowe/examples/mdoc/mdoc_hash_testing.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples::mdoc::testing {
namespace {

using examples::mdoc::MdocChecks;
using examples::mdoc::MdocHashData;

// The case's context: the response's document type and the attributes'
// namespace.
struct Context {
  std::vector<uint8_t> doc_type, name_space;
  MdocChecks checks() const {
    return examples::mdoc::context_checks(doc_type.size(), name_space.size());
  }
};
Context context_of(const Case &c) {
  const MdocTests &t = mdoc_tests[c.doc];
  ParsedMdoc pm;
  check(pm.parse_device_response(t.mdoc_size, t.mdoc) == MDOC_PROVER_SUCCESS,
        "mdoc test vector: parse");
  Context x;
  x.doc_type = pm.doc_type_;
  x.name_space.assign(c.attrs[0].namespace_id,
                      c.attrs[0].namespace_id + c.attrs[0].namespace_len);
  return x;
}

// A compiled system for N attributes and CHECKS, built once.
struct Compiled {
  std::unique_ptr<MdocHashSystem> sys;
  const Sys::Compiled *c = nullptr;
};
Compiled &compiled(size_t n, const MdocChecks &checks) {
  static std::map<std::vector<size_t>, std::unique_ptr<Compiled>> cache;
  auto &slot =
      cache[{n, checks.doc_type, checks.name_space, checks.walk_steps}];
  if (!slot) {
    slot = std::make_unique<Compiled>();
    slot->sys = std::make_unique<MdocHashSystem>(profile(), n, checks);
    slot->c = &slot->sys->compiled();
  }
  return *slot;
}

// Whether the proof of witness data D against STATEMENT verifies (the
// prover does not require D to satisfy the system), with the prover's
// values changed by TAMPER when given.
bool accepts(const Compiled &x, const Assignment &statement,
             const MdocHashData &d,
             const std::function<void(size_t, Sys::Value &)> &tamper = {}) {
  auto prep = x.c->prepare(statement);
  Sys::ProveOptions opt;
  opt.require_satisfied = false;
  opt.tamper = tamper;
  SecureRandomEngine rng;
  try {
    return prep.verify(prep.prove(x.sys->witness(d), rng, opt));
  } catch (const std::exception &) {
    return false;
  }
}
// The statement of case C and witness W with the context CTX.
Assignment statement_of(const Compiled &x, const Case &c, const Witness &w,
                        const Context &ctx) {
  return x.sys->statement(c, w, nullptr, ctx.doc_type, ctx.name_space);
}

// W's digest restated as its (changed) buffer's.
void rehash(Witness &w) {
  SHA256 h;
  h.Update(w.data.buffer.data(), w.data.length);
  h.DigestData(w.e.data());
}
// The offsets' indices of the context's windows in a witness of N
// attributes.
size_t doc_type_window(size_t n) { return examples::mdoc::kFixedWindows + n; }
size_t name_space_window(size_t n) {
  return examples::mdoc::kFixedWindows + n + 1;
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::mdoc::testing

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_CONTEXT_FIXTURE_H_
