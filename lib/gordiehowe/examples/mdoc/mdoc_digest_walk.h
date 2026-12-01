// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the walk that binds a disclosed digest to the public
// namespace in mdoc's domain H. It proves that each attribute's digest
// window, 58 20 <digest>, is the value of an entry of the inner map that
// is the value of the key equal to the public namespace in the MSO's
// valueDigests map,
//
//   valueDigests: { namespace (text): { digest ID (uint): digest (bytes) } }
//
// by a chain of positions from the byte after the valueDigests key, each
// the first byte of a CBOR item, each step reading that byte and advancing
// by the length it determines (g of order 2^16 - 1 in GF(2^16); a position
// p is the cell z = g^p, as a window's):
//
//   kind                    byte                           advance
//   M  a map's head         major type 5, information      1, 2, 3
//                           below 24, 24, 25
//   T  a text's head        major type 3, information      1 + the length
//      (a namespace)        below 24
//   T  long                 78                             1; the next
//                                                          step is L
//   L  a text's length      any                            1 + its value
//   E  an entry's head      major type 0, information      34 + 1, 2, 3,
//      (a digest ID)        below 24, 24, 25, 26, 27       5, 9
//
// The kind is forced: step 0 is M (the outer map's head); after T (short)
// or L the step is M; after T (long) it is L; after M or E it is E or T by
// the byte's major type. An entry's advance covers its digest ID and the
// 34 bytes of its digest.
//
// Cells, per step j < STEPS (walk_cells; one generator fills them from the
// committed MSO and the offsets, with no branch on either):
//   at       z_j, GF(2^16)
//   bytes    the byte read, 8 bits
//   active   the step reads (a prefix of the steps)
//   long     the step is L
//   past     the public namespace's key lies before the step
// and text_active, the window match's activity flags (lib/windows.h's
// ByteProbes: the active steps are probes of the match, so each byte read
// is the MSO's byte at that position).
//
// Predicates (assert_walk), with A_j = g^advance_j when active, else 1:
//   start     z_0 = z_valueDigests g^13
//   chain     z_(j+1) = z_j A_j
//   kinds     the rule above on every active step, and the information
//             bits valid for the kind
//   prefix    active_(j+1) implies active_j
//   past      past_0 = 0; past_j implies past_(j+1); where it rises after
//             step j, the step is active and completes a text head of the
//             namespace's length (T with byte 60 + |ns|, or L with value
//             |ns|), and z_j g is the position of the window that holds
//             the namespace's text
//   inside    no active step with past set is T
//   digest_a  prod_j (z_digest_a - past_j active_j E_j z_j g^idlen_j) = 0:
//             attribute a's digest window starts after the digest ID of an
//             entry the walk stands on with past set
//
// Soundness, limits and the assumptions on issuer-produced MSOs are in the
// design note (C17): given a well-formed MSO whose valueDigests entry has
// the type above with 32-byte digests, every active position inside the
// valueDigests value is an item's first byte; the public text is a key at
// which past rises; the walk cannot pass a key with past set; so each
// digest is an entry of that key's map. A document that needs more than
// STEPS steps has no witness.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_DIGEST_WALK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_DIGEST_WALK_H_

#include <array>
#include <cstddef>
#include <cstdint>
#include <string>
#include <tuple>
#include <vector>

#include "gordiehowe/ct.h"
#include "gordiehowe/expr.h"
#include "gordiehowe/lib/windows.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/system.h"

namespace proofs::gordiehowe::examples::mdoc::digest_walk {

// The bytes of a digest ID's value: 58 20 and the digest.
constexpr size_t kDigestBytes = 34;
// The bytes of the valueDigests key, 6c "valueDigests".
constexpr size_t kKeyBytes = 13;

// Which windows of a match the walk reads: the valueDigests key's, each
// attribute's digest's, and the namespace's text's (of NS_LEN bytes).
struct WalkWindows {
  size_t value_digests = 0;
  std::vector<size_t> digests;
  size_t name_space = 0;
  size_t ns_len = 0;
};

namespace host {

// One step of the walk as the honest prover computes it.
struct Step {
  uint64_t pos = 0, byte = 0, active = 0, is_long = 0, past = 0;
};
// The advance of a step that reads BYTE, L when IS_LONG is 1 (the table
// above), with no branch on either.
inline uint64_t advance(uint64_t byte, uint64_t is_long) {
  const uint64_t major = byte >> 5, info = byte & 31;
  const uint64_t i24 = ct::eq(info, 24), i25 = ct::eq(info, 25);
  const uint64_t i26 = ct::eq(info, 26), i27 = ct::eq(info, 27);
  const uint64_t entry = kDigestBytes + 1 + i24 + 2 * i25 + 4 * i26 + 8 * i27;
  const uint64_t text = ct::select(ct::mask(i24), 1, 1 + info);
  const uint64_t map = 1 + i24 + 2 * i25;
  const uint64_t item =
      ct::select(ct::mask(ct::eq(major, 0)), entry,
                 ct::select(ct::mask(ct::eq(major, 3)), text, map));
  return ct::select(ct::mask(is_long), 1 + byte, item);
}
// The walk over the text bytes BYTE from position START: STEPS steps, a
// step active while its position is below STOP, past set after the step
// that completes a text head of NS_LEN bytes one byte before KEY_TEXT.
// MARKS (a 0 or 1 per text byte from FIRST) gets a 1 at every byte an
// active step reads. No branch on a byte or a position: each read is a
// masked scan of the text.
inline std::vector<Step> walk(const std::vector<uint64_t> &byte,
                              uint64_t start, uint64_t stop,
                              uint64_t key_text, size_t ns_len, size_t steps,
                              size_t first, std::vector<uint64_t> &marks) {
  std::vector<Step> out(steps);
  uint64_t pos = start, is_long = 0, past = 0;
  const size_t n = byte.size();
  for (size_t j = 0; j < steps; ++j) {
    const uint64_t active = ct::lt(pos, stop);
    const uint64_t on = uint64_t(0) - active;
    uint64_t b = 0;
    for (size_t i = 0; i < n; ++i) {
      // All ones when i = pos.
      const uint64_t d = uint64_t(i) ^ pos;
      const uint64_t here = ((d | (uint64_t(0) - d)) >> 63) - 1;
      b |= byte[i] & here;
      if (i >= first && i - first < marks.size())
        marks[i - first] |= here & on & 1;
    }
    out[j] = {pos, b, active, is_long, past};
    const uint64_t info = b & 31;
    const uint64_t completes =
        ns_len < 24 ? (is_long ^ 1) & ct::eq(b, 0x60 + ns_len)
                    : is_long & ct::eq(b, ns_len);
    past |= active & completes & ct::eq(pos + 1, key_text);
    const uint64_t next_long =
        (is_long ^ 1) & ct::eq(b >> 5, 3) & ct::eq(info, 24);
    pos = ct::select(on, pos + advance(b, is_long), pos);
    is_long = ct::select(on, next_long, is_long);
  }
  return out;
}

}  // namespace host

// The walk's cells (above).
template <class F>
struct Walk {
  Ref<F, Subfield<>, Committed> at;
  Ref<F, Bit, Committed> bytes, active, is_long, past, text_active;
  size_t steps = 0;
  // The walk's steps as the probes of a window match.
  lib::windows::ByteProbes<F> probes() const {
    return {at, bytes, active, text_active};
  }
};

// The walk's cells in scope S of H, named NAME.*: STEPS steps over TEXT
// for the windows W of a match whose windows have the lengths LENS at the
// offsets OFFSETS (bytes that only generators read). The walk runs to the
// entry of the farthest digest window.
template <class F, class Off>
Walk<F> walk_cells(const Scope &s, Domain<F> &H, const std::string &name,
                   const lib::windows::WindowText<F> &text,
                   const Off &offsets, const std::vector<size_t> &lens,
                   const WalkWindows &w, size_t steps) {
  static_assert(F::kCharacteristicTwo,
                "walk_cells: positions are powers of g in GF(2^16)");
  using Elt = typename F::Elt;
  namespace wi = lib::windows::windows_internal;
  if (steps < 2 || w.ns_len == 0 || w.ns_len > 255 || w.digests.empty())
    fail("walk_cells '" + s.scoped(name) + "': the steps, the namespace's "
         "length or the digests");
  const F *pf = &H.field();
  const wi::Encoding<F> enc(H.field());
  const size_t n = text.size(), first = text.first, count = text.end - first;
  Walk<F> out;
  out.steps = steps;
  std::tie(out.at, out.bytes, out.active, out.is_long, out.past,
           out.text_active) = s.advice_record(
      depends_on(text.bytes, offsets),
      [pf, enc, n, first, count, lens, w, steps](
          const Tensor<Elt> &bits, const std::vector<uint8_t> &off,
          std::vector<Elt> &at, std::vector<Elt> &bytes,
          std::vector<Elt> &active, std::vector<Elt> &is_long,
          std::vector<Elt> &past, std::vector<Elt> &text_active) {
        const F &f = *pf;
        std::vector<uint64_t> byte(n, 0);
        for (size_t i = 0; i < n; ++i)
          for (size_t t = 0; t < 8; ++t)
            byte[i] |= ct::bit_of(f, bits[8 * i + t]) << t;
        uint64_t stop = 0;
        for (size_t d : w.digests) {
          const uint64_t k = wi::offset(off, d);
          stop = ct::select(ct::mask(ct::lt(stop, k)), k, stop);
        }
        std::vector<uint64_t> marks = wi::window_marks(off, lens, count);
        const std::vector<host::Step> st = host::walk(
            byte, first + wi::offset(off, w.value_digests) + kKeyBytes,
            first + stop, first + wi::offset(off, w.name_space), w.ns_len,
            steps, first, marks);
        for (size_t j = 0; j < steps; ++j) {
          at[j] = enc.position(st[j].pos);
          for (size_t t = 0; t < 8; ++t)
            bytes[8 * j + t] = ct::bit_elt(f, st[j].byte >> t);
          active[j] = ct::bit_elt(f, st[j].active);
          is_long[j] = ct::bit_elt(f, st[j].is_long);
          past[j] = ct::bit_elt(f, st[j].past);
        }
        for (size_t i = 0; i < count; ++i)
          text_active[i] = ct::bit_elt(f, marks[i]);
      },
      s[H].slot(Subfield{}, name + ".at", Shape(steps)),
      s[H].slot(Bit{}, name + ".bytes", Shape(8 * steps)),
      s[H].slot(Bit{}, name + ".active", Shape(steps)),
      s[H].slot(Bit{}, name + ".long", Shape(steps)),
      s[H].slot(Bit{}, name + ".past", Shape(steps)),
      s[H].slot(Bit{}, name + ".text_active", Shape(count)));
  return out;
}

// The walk's predicates (above) on the cells WALK, for the windows W of
// the match M (whose probes are WALK's), named NAME.*.
template <class F>
void assert_walk(const Scope &s, Domain<F> &H, const std::string &name,
                 const Walk<F> &walk, const lib::windows::WindowMatch<F> &m,
                 const WalkWindows &w) {
  static_assert(F::kCharacteristicTwo,
                "assert_walk: positions are powers of g in GF(2^16)");
  using B = Expr<F, Bit>;
  using E = Expr<F>;
  namespace wi = lib::windows::windows_internal;
  const F &f = H.field();
  const wi::Encoding<F> enc(f);
  const size_t M = walk.steps;
  // g^k.
  auto gp = [&enc](size_t k) { return enc.position(k); };
  // The views: a step's bit t, steps 0 .. M - 2 (a step) against steps
  // 1 .. M - 1 (its successor), and a scalar at every step.
  auto col = [&](size_t t) {
    std::vector<size_t> idx(M);
    for (size_t j = 0; j < M; ++j) idx[j] = 8 * j + t;
    return B(B(walk.bytes).reindex(idx));
  };
  std::vector<size_t> lo(M - 1), hi(M - 1);
  for (size_t j = 0; j + 1 < M; ++j) {
    lo[j] = j;
    hi[j] = j + 1;
  }
  auto prev = [&lo](const B &x) { return B(x.reindex(lo)); };
  auto next = [&hi](const B &x) { return B(x.reindex(hi)); };
  auto head = [](const B &x) { return B(x.reindex(std::vector<size_t>{0})); };
  auto spread = [](const E &x, size_t k) {
    return E(x.reindex(std::vector<size_t>(k, 0)));
  };

  const std::array<B, 8> c = {col(0), col(1), col(2), col(3),
                              col(4), col(5), col(6), col(7)};
  const B a = walk.active, lng = walk.is_long, past = walk.past;
  // The information's classes: below 24, and 24 to 27.
  const B top = c[3] & c[4];
  const B lt24 = ~top;
  const B q = top & ~c[2];
  const B i24 = q & ~c[1] & ~c[0], i25 = q & ~c[1] & c[0];
  const B i26 = q & c[1] & ~c[0], i27 = q & c[1] & c[0];
  // The kinds, by the major type (0, 3, 5) of a step that is not L.
  const B is_e = ~lng & ~c[5] & ~c[6] & ~c[7];
  const B is_t = ~lng & c[5] & c[6] & ~c[7];
  const B is_m = ~lng & c[5] & ~c[6] & c[7];
  const B ok_e = is_e & (lt24 | q);
  const B ok_t = is_t & (lt24 | i24);
  const B ok_m = is_m & (lt24 | i24 | i25);

  // kinds: step 0 is M; a successor's kind is its predecessor's rule.
  assert_zero(head(a) & ~head(ok_m), s.name(name + ".kind0"));
  const B want_long = prev(is_t & i24);
  const B want_map = prev(lng | (is_t & lt24));
  const B want_item = prev(is_e | is_m);
  assert_zero(next(a) & (next(lng) ^ want_long), s.name(name + ".long"));
  assert_zero(next(a) & want_map & ~next(ok_m), s.name(name + ".map"));
  assert_zero(next(a) & want_item & ~next(ok_e | ok_t),
              s.name(name + ".item"));
  // prefix.
  assert_zero(next(a) & ~prev(a), s.name(name + ".prefix"));

  // The advance g^advance per kind, and A.
  const E entry = gp(kDigestBytes + 1) * E(lt24) +
                  gp(kDigestBytes + 2) * E(i24) +
                  gp(kDigestBytes + 3) * E(i25) +
                  gp(kDigestBytes + 5) * E(i26) +
                  gp(kDigestBytes + 9) * E(i27);
  // g^v for the value v of the low bits: prod_t (1 + c_t (g^(2^t) + 1)).
  auto power_of_bits = [&](size_t from, size_t to) {
    E p = f.addf(gp(size_t(1) << from), f.one()) * E(c[from]) + 1;
    for (size_t t = from + 1; t < to; ++t)
      p = p * (f.addf(gp(size_t(1) << t), f.one()) * E(c[t]) + 1);
    return p;
  };
  const E p5 = power_of_bits(0, 5);
  const E p8 = p5 * power_of_bits(5, 8);
  const E text = gp(1) * E(i24) + E(lt24) * (gp(1) * p5);
  const E map = gp(1) * E(lt24) + gp(2) * E(i24) + gp(3) * E(i25);
  const E advance = E(lng) * (gp(1) * p8) + E(is_e) * entry +
                    E(is_t) * text + E(is_m) * map;
  const E A = E(a) * (advance + 1) + 1;

  // start and chain.
  const E z = walk.at;
  const E z_vd = m.kappa.slice(w.value_digests, w.value_digests + 1);
  assert_equal(E(z.reindex(std::vector<size_t>{0})), gp(kKeyBytes) * z_vd,
               s.name(name + ".start"));
  assert_equal(E(z.reindex(hi)), E(z.reindex(lo)) * E(A.reindex(lo)),
               s.name(name + ".chain"));

  // past: it rises after a step that completes the namespace's text head,
  // one byte before the namespace's window.
  auto byte_is = [&c](uint64_t v) {
    B e = (v & 1) ? c[0] : B(~c[0]);
    for (size_t t = 1; t < 8; ++t)
      e = e & (((v >> t) & 1) ? c[t] : B(~c[t]));
    return e;
  };
  const B completes = w.ns_len < 24 ? B(~lng & byte_is(0x60 + w.ns_len))
                                    : B(lng & byte_is(w.ns_len));
  assert_zero(head(past), s.name(name + ".past0"));
  assert_zero(prev(past) & ~next(past), s.name(name + ".past"));
  const B rise = prev(past) ^ next(past);
  assert_zero(rise & ~prev(a & completes), s.name(name + ".key"));
  const E z_ns = m.kappa.slice(w.name_space, w.name_space + 1);
  assert_zero(E(rise) * (spread(z_ns, M - 1) + gp(1) * E(z.reindex(lo))),
              s.name(name + ".key_at"));
  // inside.
  assert_zero(past & a & is_t, s.name(name + ".inside"));

  // digest_a.
  const E id_end = gp(1) * E(lt24) + gp(2) * E(i24) + gp(3) * E(i25) +
                   gp(5) * E(i26) + gp(9) * E(i27);
  const E value_at = E(past & a & is_e) * (z * id_end);
  for (size_t d = 0; d < w.digests.size(); ++d) {
    const E z_d = m.kappa.slice(w.digests[d], w.digests[d] + 1);
    assert_zero(E((spread(z_d, M) + value_at).prod()),
                s.name(name + ".digest" + std::to_string(d)));
  }
}

}  // namespace proofs::gordiehowe::examples::mdoc::digest_walk

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_MDOC_MDOC_DIGEST_WALK_H_
