// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the host's values of mdoc_hash.h's domain H, shared by both
// mDLs: the requested attributes as v7 lays them out, the prover's MSO
// buffer, window offsets and items, and the functions that write them
// into a statement or a witness.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_HASH_BUILDERS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_HASH_BUILDERS_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <vector>

#include "gordiehowe/examples/mdoc/mdoc_hash.h"
#include "util/panic.h"

namespace proofs::gordiehowe::examples::mdoc {

// One requested attribute, as v7's fill_attribute lays it out.
struct MdocAttributeStatement {
  // "<text header><identifier>", zeros
  std::array<uint8_t, 32> id{};
  // the CBOR value, zeros
  std::array<uint8_t, 64> value{};
  // 1 + 17 + 1 + |id|
  uint8_t id_len = 0;
  // |value| + 13
  uint8_t value_len = 0;
};
// Domain H's prover inputs (Longfellow's MdocHashWitness holds them).
struct MdocHashData {
  // kPrefixBytes + the witness's MSO length (kBufBytes at v7's 40
  // blocks): prefix, message, padding, zeros
  std::vector<uint8_t> buffer;
  // L
  size_t length = 0;
  // kFixedWindows + n, v7's CborIndex values
  std::vector<size_t> offsets;
  struct Item {
    // the padded 2-block item
    std::array<uint8_t, kItemBytes> bytes{};
    size_t length = 0;
    size_t i1 = 0, i2 = 0, i3 = 0, l[4] = {0, 0, 0, 0}, perm = 0;
  };
  std::vector<Item> items;
};

// Domain H's members of a statement ST: NOW (20 bytes) and ATTRS.
template <class St>
void set_hash_statement(St &st, const std::vector<uint8_t> &now,
                        const std::vector<MdocAttributeStatement> &attrs) {
  check(now.size() == kDateBytes, "set_hash_statement: now");
  std::copy(now.begin(), now.end(), st.now.begin());
  st.attr.id.clear();
  st.attr.value.clear();
  st.attr.id_len.clear();
  st.attr.value_len.clear();
  for (const auto &a : attrs) {
    st.attr.id.push_back(a.id);
    st.attr.value.push_back(a.value);
    st.attr.id_len.push_back(a.id_len);
    st.attr.value_len.push_back(a.value_len);
  }
}
// The window offsets, the message length L and the items of a witness W
// (its members offsets, mso_length, items, item_lengths and salted): the
// items' SaltedHash fields as i1 i2 i3 l0..l3 in kIndexBits bits each,
// then perm, least significant bit first.
template <class W>
void set_items_witness(W &w, size_t length, const std::vector<size_t> &offsets,
                       const std::vector<MdocHashData::Item> &items) {
  // The context's windows' offsets follow the attributes'.
  check(offsets.size() >= kFixedWindows + items.size(),
        "set_items_witness: the offsets");
  w.mso_length = uint16_t(length);
  w.offsets.assign(offsets.begin(), offsets.end());
  w.items.clear();
  w.item_lengths.clear();
  w.salted.clear();
  for (const auto &it : items) {
    w.items.push_back(it.bytes);
    w.item_lengths.push_back(uint8_t(it.length));
    std::array<bool, kSaltedBits> sb{};
    size_t at = 0;
    for (size_t v : {it.i1, it.i2, it.i3, it.l[0], it.l[1], it.l[2], it.l[3]})
      for (size_t j = 0; j < kIndexBits; ++j) sb[at++] = (v >> j) & 1;
    for (size_t j = 0; j < 8; ++j) sb[at++] = (it.perm >> j) & 1;
    w.salted.push_back(sb);
  }
}
// Domain H's members of a witness W from D (W's MSO holds the
// buffer after the prefix).
template <class W>
void set_hash_witness(W &w, const MdocHashData &d) {
  check(d.buffer.size() == kPrefixBytes + w.mso.size(),
        "set_hash_witness: the buffer");
  std::copy(d.buffer.begin() + kPrefixBytes, d.buffer.end(), w.mso.begin());
  set_items_witness(w, d.length, d.offsets, d.items);
}

// The context of a statement ST of a relation with CHECKS: the document
// type DOC_TYPE and the namespace NAME_SPACE (their texts' bytes), each
// written when the relation checks it, and then of the relation's length.
template <class St>
void set_context(St &st, const MdocChecks &checks,
                 const std::vector<uint8_t> &doc_type,
                 const std::vector<uint8_t> &name_space) {
  st.ctx.doc_type.clear();
  st.ctx.name_space.clear();
  if (checks.doc_type != 0) {
    check(doc_type.size() == checks.doc_type,
          "set_context: the document type's length is not the relation's");
    st.ctx.doc_type = doc_type;
  }
  if (checks.name_space != 0) {
    check(name_space.size() == checks.name_space,
          "set_context: the namespace's length is not the relation's");
    st.ctx.name_space = name_space;
  }
}

// The prover's search of its own MSO, not constant-time (as the parser
// that gives the other offsets): the offset k of the last occurrence of
// PATTERN in D's message that starts at offset FROM or later and ends at
// offset TO or earlier (a window of offset k covers buffer bytes
// kPrefixBytes + kWindowFirst + k ..), or none.
inline std::optional<size_t> find_window(const MdocHashData &d,
                                         const std::vector<uint8_t> &pattern,
                                         size_t from, size_t to) {
  const size_t base = kPrefixBytes + kWindowFirst;
  std::optional<size_t> found;
  for (size_t k = from; k + pattern.size() <= to &&
                        base + k + pattern.size() <= d.length;
       ++k)
    if (std::equal(pattern.begin(), pattern.end(),
                   d.buffer.begin() + base + k))
      found = k;
  return found;
}
// The docType entry of the document type DOC_TYPE, and the namespace
// NAME_SPACE as CBOR text: the bytes of the context's windows.
inline std::vector<uint8_t> doc_type_entry(
    const std::vector<uint8_t> &doc_type) {
  std::vector<uint8_t> e = doc_type_key();
  const auto h = cbor_text_header(doc_type.size());
  e.insert(e.end(), h.begin(), h.end());
  e.insert(e.end(), doc_type.begin(), doc_type.end());
  return e;
}
inline std::vector<uint8_t> name_space_text(
    const std::vector<uint8_t> &name_space) {
  std::vector<uint8_t> e = cbor_text_header(name_space.size());
  e.insert(e.end(), name_space.begin(), name_space.end());
  return e;
}
// The prover's walk of its own MSO's valueDigests value, by
// mdoc_digest_walk.h's steps (not constant-time, as the search above): the
// offset of the text of the key NAME_SPACE and the number of steps to the
// entry whose digest window is at the offset LAST. None when the walk
// meets no such key before LAST.
struct NamespaceKey {
  size_t text_offset = 0, steps = 0;
};
inline std::optional<NamespaceKey> find_namespace_key(
    const MdocHashData &d, const std::vector<uint8_t> &name_space,
    size_t last) {
  const size_t base = kPrefixBytes + kWindowFirst;
  size_t pos = d.offsets.at(3) + value_digests_key().size();
  uint64_t is_long = 0;
  std::optional<size_t> key;
  size_t steps = 0;
  while (pos < last && base + pos < d.length && steps < 65536) {
    const uint64_t b = d.buffer[base + pos];
    const bool head = name_space.size() < 24
                          ? is_long == 0 && b == 0x60 + name_space.size()
                          : is_long == 1 && b == name_space.size();
    if (head && !key && base + pos + 1 + name_space.size() <= d.length &&
        std::equal(name_space.begin(), name_space.end(),
                   d.buffer.begin() + long(base + pos + 1)))
      key = pos + 1;
    const uint64_t next_long =
        is_long == 0 && (b >> 5) == 3 && (b & 31) == 24 ? 1 : 0;
    pos += digest_walk::host::advance(b, is_long);
    is_long = next_long;
    ++steps;
  }
  if (!key) return std::nullopt;
  return NamespaceKey{*key, steps};
}

// D's offsets with the context's windows' appended, for a relation with
// CHECKS: the docType entry's (its last occurrence in the message) and the
// namespace's text's (the text of the key the walk meets). False, with D
// unchanged, when the MSO does not hold one of them there, or when the
// walk to the last disclosed digest takes more than CHECKS's steps.
inline bool locate_context(MdocHashData &d, const MdocChecks &checks,
                           const std::vector<uint8_t> &doc_type,
                           const std::vector<uint8_t> &name_space) {
  check(d.offsets.size() == kFixedWindows + d.items.size(),
        "locate_context: the offsets");
  std::vector<size_t> extra;
  if (checks.doc_type != 0) {
    const auto k = find_window(d, doc_type_entry(doc_type), 0, d.length);
    if (!k) return false;
    extra.push_back(*k);
  }
  if (checks.name_space != 0) {
    size_t last = 0;
    for (size_t a = 0; a < d.items.size(); ++a)
      last = std::max(last, d.offsets[kFixedWindows + a]);
    const auto k = find_namespace_key(d, name_space, last);
    if (!k || k->steps > checks.walk_steps) return false;
    extra.push_back(k->text_offset);
  }
  d.offsets.insert(d.offsets.end(), extra.begin(), extra.end());
  return true;
}
}  // namespace proofs::gordiehowe::examples::mdoc

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_HASH_BUILDERS_H_
