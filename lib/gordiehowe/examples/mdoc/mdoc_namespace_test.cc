// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the namespace of a disclosed digest in mdoc's domain H
// (mdoc_digest_walk.h), on MSOs whose valueDigests map the test arranges
// (mdoc_mso_testing.h: test document 3's MSO, its digests in namespaces
// and at digest IDs of the test's choice).
//
// Accepted:
//   MdocNamespace.TargetFirstMiddleLast  three namespaces, the public one
//                                        first, second and third
//   MdocNamespace.DigestFirstAndLast     the digest the first and the last
//                                        entry of its map
//   MdocNamespace.DigestIdWidths         digest IDs of 1, 2, 3, 5 and 9
//                                        bytes before the digest, and its
//                                        own
//   MdocNamespace.LongNames              namespaces of 24 bytes and more
//                                        (a two-byte text head), another's
//                                        and the public one
//   MdocNamespace.TwoAttributes          two digests of one map, one walk
// Rejected:
//   MdocNamespace.LaterNamespaceDigest   the public namespace first, the
//                                        digest in the next namespace's map
//   MdocNamespace.EarlierNamespaceDigest the public namespace second, the
//                                        digest in the first one's map
//   MdocNamespace.TextThatIsNoKey        the namespace's text inside a
//                                        digest's bytes, and no such key
//   MdocNamespace.TamperedWalk           an honest walk with one cell
//                                        changed: a position, a byte read,
//                                        the last step dropped, the flag
//                                        "past the key" set early or never
//   MdocNamespace.StepLimit              the relation of fewer steps than
//                                        the document needs
// Each rejection has its control, accepted.

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <string>
#include <variant>
#include <vector>

#include "gordiehowe/examples/mdoc/mdoc_context_fixture.h"
#include "gordiehowe/examples/mdoc/mdoc_mso_testing.h"
#include "gordiehowe/lib/select.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::examples::mdoc::testing {
namespace {

namespace mt = examples::mdoc::mso_testing;

const char kOther[] = "org.iso.18013.5.1.aamva";

std::string text_of(const std::vector<uint8_t> &v) {
  return std::string(v.begin(), v.end());
}

// The document's digests without the disclosed ones (items 0 .. n - 1),
// which DISCLOSED receives.
std::vector<mt::DigestEntry> other_entries(
    const Witness &w, std::vector<mt::DigestEntry> &disclosed) {
  std::vector<mt::DigestEntry> rest =
      mt::all_entries(mt::value_digests_of(w.data));
  disclosed.resize(w.data.items.size());
  for (size_t a = 0; a < w.data.items.size(); ++a)
    rest = mt::without(rest, mt::item_digest_of(w.data, a), disclosed[a]);
  return rest;
}
// W with its valueDigests value MAPS.
void arrange(Witness &w, const std::vector<mt::DigestMap> &maps) {
  mt::set_value_digests(w.data, maps);
  rehash(w);
}
// W with the context's windows located, or false.
bool locate(Witness &w, const Context &ctx) {
  return examples::mdoc::locate_context(w.data, ctx.checks(), ctx.doc_type,
                                        ctx.name_space);
}
// Whether W, its context located, has an accepted proof for CTX.
bool proves(const Case &c, Witness w, const Context &ctx) {
  if (!locate(w, ctx)) return false;
  Compiled &x = compiled(c.attrs.size(), ctx.checks());
  return accepts(x, statement_of(x, c, w, ctx), w.data);
}
// W with the context's offsets set by hand: the docType entry's, and the
// namespace's text at KEY_TEXT.
void place(Witness &w, const Context &ctx, size_t key_text) {
  w.data.offsets.push_back(*examples::mdoc::find_window(
      w.data, examples::mdoc::doc_type_entry(ctx.doc_type), 0,
      w.data.length));
  w.data.offsets.push_back(key_text);
}
// The offset of the text of the key NAME in W's MSO (its one occurrence
// as CBOR text).
size_t key_text_offset(const Witness &w, const std::string &name) {
  std::vector<uint8_t> key;
  mt::put_head(key, 3, name.size());
  const size_t head = key.size();
  key.insert(key.end(), name.begin(), name.end());
  return mt::offset_of(mt::mso_map(w.data), key, "the key") + head;
}

// Case C's witness with two namespaces, the target (CTX's) first or
// second, and item 0's digest in the target's map or the other's.
Witness two_namespaces(const Case &c, const Context &ctx, bool target_first,
                       bool digest_in_target) {
  Witness w = witness_of(c);
  mt::set_two_namespaces(w.data, text_of(ctx.name_space), kOther,
                         target_first, digest_in_target);
  rehash(w);
  return w;
}

TEST(MdocNamespace, TargetFirstMiddleLast) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  for (size_t at = 0; at < 3; ++at) {
    Witness w = witness_of(c);
    std::vector<mt::DigestEntry> disclosed;
    const auto rest = other_entries(w, disclosed);
    const size_t third = rest.size() / 3;
    mt::DigestMap target{text_of(ctx.name_space), {}};
    target.entries.assign(rest.begin(), rest.begin() + long(third));
    target.entries.insert(target.entries.begin() + 4, disclosed[0]);
    mt::DigestMap one{"com.example.one", {}}, two{kOther, {}};
    one.entries.assign(rest.begin() + long(third),
                       rest.begin() + long(2 * third));
    two.entries.assign(rest.begin() + long(2 * third), rest.end());
    std::vector<mt::DigestMap> maps = {one, two};
    maps.insert(maps.begin() + long(at), target);
    arrange(w, maps);
    EXPECT_TRUE(proves(c, w, ctx)) << "the target at " << at;
  }
}

TEST(MdocNamespace, DigestFirstAndLast) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  for (const bool first : {true, false}) {
    Witness w = witness_of(c);
    std::vector<mt::DigestEntry> disclosed;
    const auto rest = other_entries(w, disclosed);
    mt::DigestMap other{kOther, {}}, target{text_of(ctx.name_space), {}};
    other.entries.assign(rest.begin(), rest.begin() + 9);
    target.entries.assign(rest.begin() + 9, rest.end());
    target.entries.insert(first ? target.entries.begin()
                                : target.entries.end(),
                          disclosed[0]);
    arrange(w, {other, target});
    EXPECT_TRUE(proves(c, w, ctx)) << (first ? "first" : "last");
  }
}

// Digest IDs of every encoded width: below 24 (1 byte), 24 to 255 (2),
// 256 to 65535 (3), up to 2^32 - 1 (5), and above (9).
TEST(MdocNamespace, DigestIdWidths) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  const std::vector<uint64_t> ids = {7,           23,         24,
                                     255,         256,        65535,
                                     65536,       0xffffffff, 0x100000000,
                                     0xfedcba9876543210};
  for (size_t own = 0; own < ids.size(); own += 3) {
    Witness w = witness_of(c);
    std::vector<mt::DigestEntry> disclosed;
    auto rest = other_entries(w, disclosed);
    mt::DigestMap other{kOther, {}}, target{text_of(ctx.name_space), {}};
    for (size_t i = 0; i < ids.size(); ++i) {
      rest[i].id = ids[i];
      rest[10 + i].id = ids[ids.size() - 1 - i] ^ 1;
    }
    other.entries.assign(rest.begin(), rest.begin() + long(ids.size()));
    target.entries.assign(rest.begin() + long(ids.size()),
                          rest.begin() + long(2 * ids.size()));
    disclosed[0].id = ids[own] ^ 2;
    target.entries.push_back(disclosed[0]);
    target.entries.insert(target.entries.end(),
                          rest.begin() + long(2 * ids.size()), rest.end());
    arrange(w, {other, target});
    EXPECT_TRUE(proves(c, w, ctx)) << "the digest's ID " << disclosed[0].id;
  }
}

TEST(MdocNamespace, LongNames) {
  const Case c = bench_case(3, 1);
  Context ctx = context_of(c);
  const std::string long_other = "com.example.a.namespace.of.thirty.four";
  const std::string exactly_24 = "org.example.twentyfour.1";
  ASSERT_EQ(exactly_24.size(), 24u);
  auto arranged = [&](const std::string &target_name) {
    Witness w = witness_of(c);
    std::vector<mt::DigestEntry> disclosed;
    const auto rest = other_entries(w, disclosed);
    mt::DigestMap other{long_other, {}}, target{target_name, {}};
    other.entries.assign(rest.begin(), rest.begin() + 5);
    target.entries.assign(rest.begin() + 5, rest.begin() + 9);
    target.entries.push_back(disclosed[0]);
    arrange(w, {other, target});
    return w;
  };
  EXPECT_TRUE(proves(c, arranged(text_of(ctx.name_space)), ctx))
      << "a long namespace before the target";
  for (const std::string &name :
       {exactly_24, std::string("org.example.a.namespace.of.more.than."
                                "twenty.four.bytes.1")}) {
    ctx.name_space.assign(name.begin(), name.end());
    EXPECT_TRUE(proves(c, arranged(name), ctx))
        << "a target of " << name.size() << " bytes";
    // Another text of the same length as the public namespace.
    Context wrong = ctx;
    wrong.name_space.back() ^= 0x01;
    Witness w = arranged(name);
    ASSERT_TRUE(locate(w, ctx));
    Compiled &x = compiled(1, ctx.checks());
    EXPECT_FALSE(accepts(x, statement_of(x, c, w, wrong), w.data));
  }
}

TEST(MdocNamespace, TwoAttributes) {
  const Case c = bench_case(3, 2);
  const Context ctx = context_of(c);
  Witness w = witness_of(c);
  std::vector<mt::DigestEntry> disclosed;
  const auto rest = other_entries(w, disclosed);
  mt::DigestMap other{kOther, {}}, target{text_of(ctx.name_space), {}};
  other.entries.assign(rest.begin(), rest.begin() + 6);
  target.entries.assign(rest.begin() + 6, rest.end());
  // The second attribute's digest before the first's.
  target.entries.insert(target.entries.begin() + 3, disclosed[1]);
  target.entries.insert(target.entries.begin() + 20, disclosed[0]);
  arrange(w, {other, target});
  EXPECT_TRUE(proves(c, w, ctx));
  // One of the two digests in the other namespace's map.
  Witness v = witness_of(c);
  other.entries.push_back(disclosed[1]);
  target.entries.erase(target.entries.begin() + 3);
  arrange(v, {other, target});
  EXPECT_FALSE(proves(c, v, ctx));
}

// The target first: the digest of the other namespace's map lies after
// the target's key. The walk cannot pass the other namespace's key.
TEST(MdocNamespace, LaterNamespaceDigest) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  EXPECT_TRUE(proves(c, two_namespaces(c, ctx, true, true), ctx))
      << "the digest in the target's map";
  Witness w = two_namespaces(c, ctx, true, false);
  // The prover's walk meets the target's key and runs on to the digest.
  ASSERT_TRUE(locate(w, ctx));
  Compiled &x = compiled(1, ctx.checks());
  EXPECT_FALSE(accepts(x, statement_of(x, c, w, ctx), w.data))
      << "the digest in the other namespace's map";
}

// The target second: the digest of the other namespace's map lies before
// the target's key.
TEST(MdocNamespace, EarlierNamespaceDigest) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  EXPECT_TRUE(proves(c, two_namespaces(c, ctx, false, true), ctx))
      << "the digest in the target's map";
  Witness w = two_namespaces(c, ctx, false, false);
  // The prover's walk reaches the digest before any key of the target.
  EXPECT_FALSE(locate(w, ctx));
  // With the namespace window at the target's key.
  place(w, ctx, key_text_offset(w, text_of(ctx.name_space)));
  Compiled &x = compiled(1, ctx.checks());
  EXPECT_FALSE(accepts(x, statement_of(x, c, w, ctx), w.data))
      << "the digest in the other namespace's map";
}

// An MSO with one namespace, another's, in which a digest before the
// disclosed one holds the public namespace as CBOR text among its 32
// bytes: the text occurs after the valueDigests key and before the digest,
// and is no key. The control: the same MSO with the public namespace as
// the map's key.
TEST(MdocNamespace, TextThatIsNoKey) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  const auto text = examples::mdoc::name_space_text(ctx.name_space);
  ASSERT_LE(text.size(), 32u);
  auto arranged = [&](const std::string &key) {
    Witness w = witness_of(c);
    std::vector<mt::DigestEntry> disclosed;
    auto rest = other_entries(w, disclosed);
    std::copy(text.begin(), text.end(), rest[2].digest.begin() + 5);
    mt::DigestMap only{key, {}};
    only.entries.assign(rest.begin(), rest.begin() + 8);
    only.entries.push_back(disclosed[0]);
    arrange(w, {only});
    return w;
  };
  EXPECT_TRUE(proves(c, arranged(text_of(ctx.name_space)), ctx));
  Witness w = arranged(kOther);
  EXPECT_FALSE(locate(w, ctx));
  // With the namespace window at the text inside the digest.
  const auto at = examples::mdoc::find_window(
      w.data, text, 0, w.data.offsets[examples::mdoc::kFixedWindows]);
  ASSERT_TRUE(at.has_value());
  place(w, ctx, *at + 1);
  Compiled &x = compiled(1, ctx.checks());
  EXPECT_FALSE(accepts(x, statement_of(x, c, w, ctx), w.data));
}

// An honest walk with one of the prover's cells changed.
TEST(MdocNamespace, TamperedWalk) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  Witness w = two_namespaces(c, ctx, false, true);
  ASSERT_TRUE(locate(w, ctx));
  Compiled &x = compiled(1, ctx.checks());
  const Assignment st = statement_of(x, c, w, ctx);
  ASSERT_TRUE(accepts(x, st, w.data));
  ASSERT_TRUE(x.sys->walk.has_value());
  const auto &walk = *x.sys->walk;
  const auto key = examples::mdoc::find_namespace_key(
      w.data, ctx.name_space, w.data.offsets[examples::mdoc::kFixedWindows]);
  ASSERT_TRUE(key.has_value());
  const size_t steps = key->steps;
  ASSERT_GT(steps, 12u);
  ASSERT_LT(steps, walk.steps);
  using Vec = std::vector<Elt>;
  const Elt g = lib::select::subfield_generator(hf());
  auto rejected = [&](size_t id, const std::function<void(Vec &)> &change,
                      const char *what) {
    EXPECT_FALSE(accepts(x, st, w.data,
                         [id, change](size_t at, Sys::Value &v) {
                           if (at == id) change(std::get<Vec>(v));
                         }))
        << what;
  };
  // A position one byte on (a wrong entry length).
  rejected(walk.at.id, [&](Vec &v) { v[6] = hf().mulf(v[6], g); },
           "a position");
  // Every position from step 6 one entry on (an entry skipped).
  rejected(
      walk.at.id,
      [&](Vec &v) {
        for (size_t j = 6; j + 1 < v.size(); ++j) v[j] = v[j + 1];
      },
      "an entry skipped");
  // A byte read with its lowest bit changed.
  rejected(walk.bytes.id, [&](Vec &v) { hf().add(v[8 * 6], hf().one()); },
           "a byte");
  // The last step, the digest's entry's, dropped.
  rejected(walk.active.id, [&](Vec &v) { v[steps - 1] = hf().zero(); },
           "the last step");
  // Past the key from step 1 on: every step is inside the target's map.
  rejected(
      walk.past.id,
      [&](Vec &v) {
        for (size_t j = 1; j < v.size(); ++j) v[j] = hf().one();
      },
      "past the key from the start");
  // Never past the key.
  rejected(
      walk.past.id,
      [&](Vec &v) {
        for (Elt &e : v) e = hf().zero();
      },
      "never past the key");
}

// A relation of fewer steps than the document's walk has no proof, and one
// of exactly its steps has.
TEST(MdocNamespace, StepLimit) {
  const Case c = bench_case(3, 1);
  const Context ctx = context_of(c);
  Witness w = witness_of(c);
  std::vector<mt::DigestEntry> disclosed;
  const auto rest = other_entries(w, disclosed);
  mt::DigestMap other{kOther, {}}, target{text_of(ctx.name_space), {}};
  other.entries.assign(rest.begin(), rest.begin() + 3);
  target.entries.assign(rest.begin() + 3, rest.begin() + 5);
  target.entries.push_back(disclosed[0]);
  arrange(w, {other, target});
  // The outer map's head; a key, a map's head and 3 entries; a key, a
  // map's head and 3 entries.
  const size_t needed = 1 + (2 + 3) + (2 + 3);
  const auto key = examples::mdoc::find_namespace_key(
      w.data, ctx.name_space, w.data.offsets[examples::mdoc::kFixedWindows]);
  ASSERT_TRUE(key.has_value());
  EXPECT_EQ(key->steps, needed);
  for (const size_t steps : {needed, needed - 1}) {
    MdocChecks checks = ctx.checks();
    checks.walk_steps = steps;
    Witness v = w;
    const bool located = examples::mdoc::locate_context(
        v.data, checks, ctx.doc_type, ctx.name_space);
    EXPECT_EQ(located, steps == needed);
    if (!located) place(v, ctx, key->text_offset);
    Compiled &x = compiled(1, checks);
    EXPECT_EQ(accepts(x, statement_of(x, c, v, ctx), v.data),
              steps == needed)
        << steps << " steps";
  }
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::mdoc::testing
