// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the context's checks of mdoc's domain H (mdoc_hash.h's
// MdocContext: the document type and the namespace) on Longfellow's mdoc
// test vectors, in the test system of domain H alone (mdoc_hash_testing.h).
//
//   MdocContext.Honest                 the vectors prove with their own
//                                      document type and namespace
//   MdocContext.WrongDocumentType      another document type of the same
//                                      length in the statement is rejected
//   MdocContext.DocumentTypeOfAnotherLength
//                                      the relation of a shorter document
//                                      type has no accepted proof for the
//                                      vector
//   MdocContext.DocTypeOffsetElsewhere the docType window one byte later,
//                                      or at the validFrom key, is rejected
//   MdocContext.WrongNamespace         another namespace of the same length
//                                      is rejected, and the namespace's
//                                      window one byte later
// The namespace's binding to the digests is mdoc_namespace_test.cc's.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <utility>
#include <vector>

#include "gordiehowe/examples/mdoc/mdoc_context_fixture.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::examples::mdoc::testing {
namespace {

// Case C's witness with the context's windows located.
Witness located(const Case &c, const Context &ctx) {
  Witness w = witness_of(c);
  check(examples::mdoc::locate_context(w.data, ctx.checks(), ctx.doc_type,
                                       ctx.name_space),
        "the vector's MSO does not hold its context");
  return w;
}

void expect_honest(const Case &c) {
  const Context ctx = context_of(c);
  const Witness w = located(c, ctx);
  Compiled &x = compiled(c.attrs.size(), ctx.checks());
  auto prep = x.c->prepare(
      x.sys->statement(c, w, nullptr, ctx.doc_type, ctx.name_space));
  SecureRandomEngine rng;
  const auto proof = prep.prove(x.sys->witness(w.data), rng);
  EXPECT_TRUE(prep.verify(proof))
      << "doc " << c.doc << ", " << c.attrs.size() << " attributes";
}

TEST(MdocContext, Honest) {
  expect_honest(bench_case(0, 1));
  expect_honest(bench_case(3, 1));
  expect_honest(bench_case(3, 2));
  // The context's windows are where the vector holds them: the docType
  // entry, and the namespace between the valueDigests key and the digest.
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  const Witness w = located(c, ctx);
  ASSERT_EQ(w.data.offsets.size(), examples::mdoc::kFixedWindows + 3);
  EXPECT_LT(w.data.offsets[3], w.data.offsets[name_space_window(1)]);
  EXPECT_LT(w.data.offsets[name_space_window(1)],
            w.data.offsets[examples::mdoc::kFixedWindows]);
}

TEST(MdocContext, WrongDocumentType) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  const Witness w = located(c, ctx);
  Compiled &x = compiled(1, ctx.checks());
  EXPECT_TRUE(accepts(
      x, x.sys->statement(c, w, nullptr, ctx.doc_type, ctx.name_space),
      w.data));
  for (size_t at : {size_t(0), ctx.doc_type.size() - 1}) {
    std::vector<uint8_t> other = ctx.doc_type;
    other[at] ^= 0x01;
    EXPECT_FALSE(accepts(
        x, x.sys->statement(c, w, nullptr, other, ctx.name_space), w.data))
        << "byte " << at;
  }
}

// The relation of a document type one byte shorter (the vector's without
// its last byte): its docType window has another text header and one byte
// fewer, and no offset places it in the vector's MSO.
TEST(MdocContext, DocumentTypeOfAnotherLength) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  const Witness w = located(c, ctx);
  Context cut = ctx;
  cut.doc_type.pop_back();
  Compiled &x = compiled(1, cut.checks());
  const Assignment st =
      x.sys->statement(c, w, nullptr, cut.doc_type, cut.name_space);
  EXPECT_FALSE(accepts(x, st, w.data)) << "at the entry's offset";
  auto d = w.data;
  d.offsets[doc_type_window(1)] += 1;
  EXPECT_FALSE(accepts(x, st, d)) << "one byte later";
}

TEST(MdocContext, DocTypeOffsetElsewhere) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  const Witness w = located(c, ctx);
  Compiled &x = compiled(1, ctx.checks());
  const Assignment st =
      x.sys->statement(c, w, nullptr, ctx.doc_type, ctx.name_space);
  {
    auto d = w.data;
    d.offsets[doc_type_window(1)] += 1;
    EXPECT_FALSE(accepts(x, st, d)) << "one byte later";
  }
  {
    // At the validFrom key.
    auto d = w.data;
    d.offsets[doc_type_window(1)] = d.offsets[0];
    EXPECT_FALSE(accepts(x, st, d)) << "the validFrom key";
  }
  {
    // At the namespace's text.
    auto d = w.data;
    d.offsets[doc_type_window(1)] = d.offsets[name_space_window(1)];
    EXPECT_FALSE(accepts(x, st, d)) << "the namespace's text";
  }
}

TEST(MdocContext, WrongNamespace) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  const Witness w = located(c, ctx);
  Compiled &x = compiled(1, ctx.checks());
  for (size_t at : {size_t(0), ctx.name_space.size() - 1}) {
    std::vector<uint8_t> other = ctx.name_space;
    other[at] ^= 0x01;
    EXPECT_FALSE(accepts(
        x, x.sys->statement(c, w, nullptr, ctx.doc_type, other), w.data))
        << "byte " << at;
  }
  {
    auto d = w.data;
    d.offsets[name_space_window(1)] += 1;
    EXPECT_FALSE(accepts(
        x, x.sys->statement(c, w, nullptr, ctx.doc_type, ctx.name_space), d))
        << "the namespace window one byte later";
  }
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::mdoc::testing
