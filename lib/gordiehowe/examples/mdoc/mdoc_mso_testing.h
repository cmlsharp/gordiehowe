// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: test MSOs with a chosen valueDigests map. A test vector's MSO
// (mdoc_hash_testing.h's witness_of) with the value of its valueDigests
// entry rebuilt from a list of namespaces, each a list of (digest ID,
// digest) entries: the bytes an issuer would sign for that map, with the
// message's two length fields and its SHA-256 padding redone and the
// windows' offsets found again. The digests are the vector's, so its items
// open them. Test data, not constant-time.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_MSO_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_MSO_TESTING_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

#include "gordiehowe/examples/mdoc/mdoc_hash.h"
#include "gordiehowe/examples/mdoc/mdoc_hash_builders.h"
#include "util/crypto.h"
#include "util/panic.h"

namespace proofs::gordiehowe::examples::mdoc::mso_testing {

// One entry of a namespace's digest map, and one namespace.
struct DigestEntry {
  uint64_t id = 0;
  std::array<uint8_t, 32> digest{};
};
struct DigestMap {
  std::string name;
  std::vector<DigestEntry> entries;
};

// The CBOR head of major type MAJOR with the argument V, in its shortest
// form.
inline void put_head(std::vector<uint8_t> &out, unsigned major, uint64_t v) {
  const uint8_t m = uint8_t(major << 5);
  size_t n = 0;
  if (v < 24) {
    out.push_back(m | uint8_t(v));
    return;
  }
  if (v < 256) {
    out.push_back(m | 24);
    n = 1;
  } else if (v < 65536) {
    out.push_back(m | 25);
    n = 2;
  } else if (v < (uint64_t(1) << 32)) {
    out.push_back(m | 26);
    n = 4;
  } else {
    out.push_back(m | 27);
    n = 8;
  }
  for (size_t i = n; i-- > 0;) out.push_back(uint8_t(v >> (8 * i)));
}
// The head at B[AT]: its major type and argument; AT moves past it.
inline uint64_t get_head(const std::vector<uint8_t> &b, size_t &at,
                         unsigned &major) {
  major = b.at(at) >> 5;
  const unsigned info = b.at(at) & 31;
  ++at;
  if (info < 24) return info;
  check(info <= 27, "get_head: an indefinite or reserved head");
  const size_t n = size_t(1) << (info - 24);
  uint64_t v = 0;
  for (size_t i = 0; i < n; ++i) v = (v << 8) | b.at(at++);
  return v;
}

// The value of a valueDigests entry for MAPS: the outer map, and per
// namespace its text key and its map of digest ID to 32-byte digest.
inline std::vector<uint8_t> encode_value_digests(
    const std::vector<DigestMap> &maps) {
  std::vector<uint8_t> out;
  put_head(out, 5, maps.size());
  for (const DigestMap &m : maps) {
    put_head(out, 3, m.name.size());
    out.insert(out.end(), m.name.begin(), m.name.end());
    put_head(out, 5, m.entries.size());
    for (const DigestEntry &e : m.entries) {
      put_head(out, 0, e.id);
      put_head(out, 2, 32);
      out.insert(out.end(), e.digest.begin(), e.digest.end());
    }
  }
  return out;
}
// The maps of the valueDigests value at B[AT]; AT moves past the value.
inline std::vector<DigestMap> decode_value_digests(
    const std::vector<uint8_t> &b, size_t &at) {
  unsigned major = 0;
  const uint64_t outer = get_head(b, at, major);
  check(major == 5, "decode_value_digests: the outer map");
  std::vector<DigestMap> maps(outer);
  for (DigestMap &m : maps) {
    const uint64_t len = get_head(b, at, major);
    check(major == 3, "decode_value_digests: a namespace");
    m.name.assign(b.begin() + long(at), b.begin() + long(at + len));
    at += len;
    const uint64_t count = get_head(b, at, major);
    check(major == 5, "decode_value_digests: a digest map");
    m.entries.resize(count);
    for (DigestEntry &e : m.entries) {
      e.id = get_head(b, at, major);
      check(major == 0, "decode_value_digests: a digest ID");
      check(get_head(b, at, major) == 32 && major == 2,
            "decode_value_digests: a digest");
      std::copy(b.begin() + long(at), b.begin() + long(at + 32),
                e.digest.begin());
      at += 32;
    }
  }
  return maps;
}

// The MSO map's bytes of D (the buffer from byte kPrefixBytes +
// kWindowFirst to the message's end): a window's offset is an index into
// them.
inline std::vector<uint8_t> mso_map(const MdocHashData &d) {
  const size_t base = kPrefixBytes + kWindowFirst;
  return std::vector<uint8_t>(d.buffer.begin() + long(base),
                              d.buffer.begin() + long(d.length));
}
// The maps of D's valueDigests value.
inline std::vector<DigestMap> value_digests_of(const MdocHashData &d) {
  const std::vector<uint8_t> m = mso_map(d);
  size_t at = d.offsets.at(3) + value_digests_key().size();
  return decode_value_digests(m, at);
}
// The offset of the one occurrence of PATTERN in the MSO map M.
inline size_t offset_of(const std::vector<uint8_t> &m,
                        const std::vector<uint8_t> &pattern,
                        const char *what) {
  const auto at = std::search(m.begin(), m.end(), pattern.begin(),
                              pattern.end());
  check(at != m.end(), what);
  check(std::search(at + 1, m.end(), pattern.begin(), pattern.end()) ==
            m.end(),
        what);
  return size_t(at - m.begin());
}
// The SHA-256 digest of D's item A.
inline std::array<uint8_t, 32> item_digest_of(const MdocHashData &d,
                                              size_t a) {
  std::array<uint8_t, 32> out{};
  SHA256 h;
  h.Update(d.items.at(a).bytes.data(), d.items.at(a).length);
  h.DigestData(out.data());
  return out;
}

// D with its valueDigests value replaced by MAPS': the MSO map's bytes
// before and after the value kept, the lengths of the byte string and of
// the tagged item rewritten (the buffer's bytes 18, 19 and 23, 24), the
// SHA-256 padding redone, and the offsets of the four fixed windows and of
// each item's digest found again (offsets past them, a context's, are
// dropped). Every item's digest must occur once in MAPS.
inline void set_value_digests(MdocHashData &d,
                              const std::vector<DigestMap> &maps) {
  const size_t base = kPrefixBytes + kWindowFirst;
  const std::vector<uint8_t> old = mso_map(d);
  const size_t vstart = d.offsets.at(3) + value_digests_key().size();
  size_t vend = vstart;
  decode_value_digests(old, vend);
  std::vector<uint8_t> m(old.begin(), old.begin() + long(vstart));
  const std::vector<uint8_t> value = encode_value_digests(maps);
  m.insert(m.end(), value.begin(), value.end());
  m.insert(m.end(), old.begin() + long(vend), old.end());
  const size_t length = base + m.size();
  check(length + 9 <= d.buffer.size() && m.size() + 5 < 65536,
        "set_value_digests: the MSO does not fit the buffer");
  std::fill(d.buffer.begin() + long(kPrefixBytes), d.buffer.end(), 0);
  // The byte string's length (the tagged item), then d8 18 59 and the MSO
  // map's length.
  const size_t tagged = m.size() + 5;
  d.buffer[kPrefixBytes] = uint8_t(tagged >> 8);
  d.buffer[kPrefixBytes + 1] = uint8_t(tagged);
  d.buffer[kPrefixBytes + 2] = 0xD8;
  d.buffer[kPrefixBytes + 3] = 0x18;
  d.buffer[kPrefixBytes + 4] = 0x59;
  d.buffer[kPrefixBytes + 5] = uint8_t(m.size() >> 8);
  d.buffer[kPrefixBytes + 6] = uint8_t(m.size());
  std::copy(m.begin(), m.end(), d.buffer.begin() + long(base));
  // SHA-256's padding: 0x80, zeros, and the bit length in the last eight
  // bytes of the message's last block.
  d.buffer[length] = 0x80;
  const size_t blocks = (length + 9 + 63) / 64;
  const uint64_t bits = uint64_t(length) * 8;
  for (size_t i = 0; i < 8; ++i)
    d.buffer[64 * blocks - 1 - i] = uint8_t(bits >> (8 * i));
  d.length = length;
  std::vector<size_t> offsets = {
      offset_of(m, valid_from_key(), "set_value_digests: validFrom"),
      offset_of(m, valid_until_key(), "set_value_digests: validUntil"),
      offset_of(m, device_key_info_key(), "set_value_digests: deviceKeyInfo"),
      offset_of(m, value_digests_key(), "set_value_digests: valueDigests")};
  for (size_t a = 0; a < d.items.size(); ++a) {
    std::vector<uint8_t> pattern = digest_key();
    const auto dg = item_digest_of(d, a);
    pattern.insert(pattern.end(), dg.begin(), dg.end());
    offsets.push_back(
        offset_of(m, pattern, "set_value_digests: an item's digest"));
  }
  d.offsets = offsets;
}

// The entries of MAPS as one list, in order.
inline std::vector<DigestEntry> all_entries(
    const std::vector<DigestMap> &maps) {
  std::vector<DigestEntry> out;
  for (const DigestMap &m : maps)
    out.insert(out.end(), m.entries.begin(), m.entries.end());
  return out;
}
// ENTRIES without the entry of digest DG, which is returned in OUT.
inline std::vector<DigestEntry> without(std::vector<DigestEntry> entries,
                                        const std::array<uint8_t, 32> &dg,
                                        DigestEntry &out) {
  const auto at = std::find_if(
      entries.begin(), entries.end(),
      [&dg](const DigestEntry &e) { return e.digest == dg; });
  check(at != entries.end(), "without: the digest is not an entry");
  out = *at;
  entries.erase(at);
  return entries;
}

// D's valueDigests rebuilt as two namespaces, TARGET first or second and
// OTHER, each with half of the document's other digests, and the digest of
// item 0 in the middle of TARGET's map or of OTHER's.
inline void set_two_namespaces(MdocHashData &d, const std::string &target,
                               const std::string &other, bool target_first,
                               bool digest_in_target) {
  DigestEntry disclosed;
  const std::vector<DigestEntry> rest = without(
      all_entries(value_digests_of(d)), item_digest_of(d, 0), disclosed);
  DigestMap t{target, {}}, o{other, {}};
  const size_t half = rest.size() / 2;
  t.entries.assign(rest.begin(), rest.begin() + long(half));
  o.entries.assign(rest.begin() + long(half), rest.end());
  DigestMap &home = digest_in_target ? t : o;
  home.entries.insert(home.entries.begin() + long(home.entries.size() / 2),
                      disclosed);
  set_value_digests(d, target_first ? std::vector<DigestMap>{t, o}
                                    : std::vector<DigestMap>{o, t});
}

}  // namespace proofs::gordiehowe::examples::mdoc::mso_testing

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_MSO_TESTING_H_
