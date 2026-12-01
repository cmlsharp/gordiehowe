// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The run coding of the opened columns (zk/zk_proof.h's ColumnRuns) and
// its two readers (ColumnCoding), over GF(2^128) and GF(2^256) (subfield
// GF(2^16)), Goldilocks^2 and Goldilocks^4 (subfield the prime field) and
// F_p256 (a prime field: every element is in the subfield):
//   - the writer's encoding is read back by both readers at every largest
//     run length, runs of exactly that length included, and holds no longer
//     run;
//   - for every sequence of up to five elements, each in the subfield or
//     not, and every encoding of it the published reader accepts (every
//     split into alternating runs, empty runs and subfield values in
//     full-field runs included, up to a bound on the number of runs), the
//     canonical reader accepts the encoding iff it is the writer's;
//   - both readers reject a run longer than the largest, a run past the
//     last element and a truncated encoding;
//   - an element's bytes are canonical: decoding and encoding returns the
//     bytes, at the field's width and at the subfield's, and a value read
//     at the subfield's width is in the subfield;
//   - the canonical reader's subfield test (gf2k/subfield_parity.h) agrees
//     with the field's in_subfield: on uniform elements, on subfield
//     elements and their sums, and on subfield elements with one bit
//     changed, at every bit.

#include <cstddef>
#include <cstdint>
#include <random>
#include <string>
#include <vector>

#include "algebra/fp_goldilocks.h"
#include "algebra/fp_goldilocks4.h"
#include "ec/p256.h"
#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gf2k/subfield_parity.h"
#include "gtest/gtest.h"
#include "util/readbuffer.h"
#include "zk/zk_proof.h"

namespace proofs {
namespace {

// The largest run is one below the reader's bound: the writer emits no run
// the reader rejects.
static_assert(ZkProof<GF2_128<>>::kMaxRun + 1 == ZkProof<GF2_128<>>::kMaxRunLen);
static_assert(ZkProof<GF2_128<>>::kMaxRun == (size_t{1} << 25) - 1);

void put_u32(std::vector<uint8_t> &buf, size_t g) {
  for (size_t i = 0; i < 4; ++i) {
    buf.push_back(static_cast<uint8_t>(g & 0xff));
    g >>= 8;
  }
}

template <class F>
struct Coding {
  using Elt = typename F::Elt;
  const F &f;
  std::mt19937_64 g{20261113};

  Elt sample(bool subfield) {
    auto fill = [&](size_t n, uint8_t buf[]) {
      for (size_t i = 0; i < n; ++i) buf[i] = uint8_t(g());
    };
    if (subfield) return f.sample_subfield(fill);
    for (;;) {
      const Elt e = f.sample(fill);
      if (!f.in_subfield(e)) return e;
    }
  }

  // Whether every element of the field is in its subfield (a prime field).
  bool prime() {
    auto fill = [&](size_t n, uint8_t buf[]) {
      for (size_t i = 0; i < n; ++i) buf[i] = uint8_t(g());
    };
    return f.in_subfield(f.sample(fill));
  }

  // The encoding of X in the runs RUNS (alternating, the first full-field).
  std::vector<uint8_t> encode(const std::vector<Elt> &x,
                              const std::vector<size_t> &runs) {
    std::vector<uint8_t> buf;
    size_t ci = 0;
    bool sub = false;
    for (size_t r : runs) {
      put_u32(buf, r);
      for (size_t i = ci; i < ci + r; ++i) {
        if (sub) {
          uint8_t tmp[F::kSubFieldBytes];
          f.to_bytes_subfield(tmp, x[i]);
          buf.insert(buf.end(), tmp, tmp + F::kSubFieldBytes);
        } else {
          uint8_t tmp[F::kBytes];
          f.to_bytes_field(tmp, x[i]);
          buf.insert(buf.end(), tmp, tmp + F::kBytes);
        }
      }
      ci += r;
      sub = !sub;
    }
    return buf;
  }

  // Whether the reader CODING takes all of BUF as N elements, and they are
  // X.
  bool reads(const std::vector<uint8_t> &buf, const std::vector<Elt> &x,
             size_t max_run, ColumnCoding coding) {
    std::vector<Elt> y(x.size(), f.zero());
    ReadBuffer rb(buf);
    if (!ColumnRuns<F>::read(y.data(), y.size(), f, rb, max_run, coding))
      return false;
    EXPECT_EQ(rb.remaining(), 0u);
    for (size_t i = 0; i < x.size(); ++i) EXPECT_TRUE(y[i] == x[i]);
    return rb.remaining() == 0;
  }

  // Every run sequence of X the published reader accepts with at most
  // MAX_RUNS runs: RUNS so far cover the first CI elements.
  void sequences(const std::vector<Elt> &x, size_t max_run, size_t max_runs,
                 std::vector<size_t> &runs, size_t ci,
                 std::vector<std::vector<size_t>> &out) {
    if (ci == x.size()) {
      out.push_back(runs);
      return;
    }
    if (runs.size() == max_runs) return;
    const bool sub = runs.size() % 2 == 1;
    for (size_t r = 0; r <= max_run && ci + r <= x.size(); ++r) {
      // A subfield run holds subfield values only.
      if (sub && r > 0 && !f.in_subfield(x[ci + r - 1])) break;
      runs.push_back(r);
      sequences(x, max_run, max_runs, runs, ci + r, out);
      runs.pop_back();
    }
  }

  void exhaustive() {
    const bool pf = prime();
    size_t encodings = 0, canonical = 0;
    for (size_t n = 0; n <= 5; ++n)
      for (size_t kinds = 0; kinds < (size_t{1} << n); ++kinds) {
        // Bit i of KINDS: element i is in the subfield.
        if (pf && kinds + 1 != (size_t{1} << n)) continue;
        std::vector<Elt> x;
        for (size_t i = 0; i < n; ++i) x.push_back(sample((kinds >> i) & 1));
        for (size_t max_run : {size_t{1}, size_t{2}, size_t{3}, size_t{7}}) {
          SCOPED_TRACE("n=" + std::to_string(n) + " kinds=" +
                       std::to_string(kinds) + " max_run=" +
                       std::to_string(max_run));
          std::vector<uint8_t> w;
          size_t run_bytes = 0, elt_bytes = 0;
          ColumnRuns<F>::write(x.data(), n, f, w, max_run, &run_bytes,
                               &elt_bytes);
          EXPECT_EQ(run_bytes + elt_bytes, w.size());
          EXPECT_EQ(run_bytes % 4, 0u);
          // The writer's encoding: read back by both readers.
          EXPECT_TRUE(reads(w, x, max_run, ColumnCoding::kPublished));
          EXPECT_TRUE(reads(w, x, max_run, ColumnCoding::kCanonical));
          // Every accepted encoding of at most 2 n + 2 runs (the writer's has
          // at most 2 n, at the largest run length 1).
          std::vector<std::vector<size_t>> seqs;
          std::vector<size_t> runs;
          sequences(x, max_run, 2 * n + 2, runs, 0, seqs);
          size_t taken = 0;
          for (const auto &s : seqs) {
            const std::vector<uint8_t> e = encode(x, s);
            ++encodings;
            EXPECT_TRUE(reads(e, x, max_run, ColumnCoding::kPublished));
            const bool c = reads(e, x, max_run, ColumnCoding::kCanonical);
            EXPECT_EQ(c, e == w);
            taken += c;
          }
          // The writer's is among them, once.
          EXPECT_EQ(taken, 1u);
          canonical += taken;
        }
      }
    EXPECT_GT(encodings, canonical);
  }

  void rejections() {
    const size_t max_run = 4;
    std::vector<Elt> x;
    for (size_t i = 0; i < 5; ++i) x.push_back(sample(true));
    for (const ColumnCoding coding :
         {ColumnCoding::kPublished, ColumnCoding::kCanonical}) {
      // A run of the largest length is taken, a longer one is not.
      std::vector<Elt> four(x.begin(), x.begin() + 4);
      EXPECT_TRUE(reads(encode(four, {0, 4}), four, max_run, coding));
      EXPECT_FALSE(reads(encode(x, {0, 5}), x, max_run, coding));
      // The writer splits it: no run above the largest.
      std::vector<uint8_t> w;
      ColumnRuns<F>::write(x.data(), x.size(), f, w, max_run);
      EXPECT_TRUE(w == encode(x, {0, 4, 0, 1}));
      EXPECT_TRUE(reads(w, x, max_run, coding));
      // A run past the last element.
      std::vector<uint8_t> past = encode(four, {0, 4});
      past[4] = 5;
      EXPECT_FALSE(reads(past, four, 7, coding));
      // Truncated: every proper prefix.
      for (size_t len = 0; len < w.size(); ++len) {
        const std::vector<uint8_t> cut(w.begin(), w.begin() + len);
        std::vector<Elt> y(x.size(), f.zero());
        ReadBuffer rb(cut);
        EXPECT_FALSE(ColumnRuns<F>::read(y.data(), y.size(), f, rb, max_run,
                                         coding))
            << len;
      }
    }
  }

  void element_bytes() {
    for (size_t t = 0; t < 2000; ++t) {
      uint8_t in[F::kBytes], out[F::kBytes];
      for (auto &b : in) b = uint8_t(g());
      // A few high bytes cleared, so that fields with a modulus decode
      // some of the trials.
      if (t % 2 == 1)
        for (size_t i = F::kBytes - (t % 5); i < F::kBytes; ++i) in[i] = 0;
      if (auto e = f.of_bytes_field(in)) {
        f.to_bytes_field(out, *e);
        EXPECT_TRUE(std::equal(in, in + F::kBytes, out));
      }
      uint8_t sin[F::kSubFieldBytes], sout[F::kSubFieldBytes];
      for (auto &b : sin) b = uint8_t(g());
      if (t % 2 == 1)
        for (size_t i = F::kSubFieldBytes - (t % 3) % F::kSubFieldBytes;
             i < F::kSubFieldBytes; ++i)
          sin[i] = 0;
      if (auto e = f.of_bytes_subfield(sin)) {
        EXPECT_TRUE(f.in_subfield(*e));
        f.to_bytes_subfield(sout, *e);
        EXPECT_TRUE(std::equal(sin, sin + F::kSubFieldBytes, sout));
      }
    }
  }

  void subfield_test() {
    const SubfieldTest<F> test(f);
    auto fill = [&](size_t n, uint8_t buf[]) {
      for (size_t i = 0; i < n; ++i) buf[i] = uint8_t(g());
    };
    EXPECT_TRUE(test(f.zero()));
    EXPECT_TRUE(test(f.one()));
    for (size_t t = 0; t < 2000; ++t) {
      const Elt e = f.sample(fill);
      EXPECT_EQ(test(e), f.in_subfield(e));
      const Elt s = f.sample_subfield(fill), s2 = f.sample_subfield(fill);
      EXPECT_TRUE(f.in_subfield(s));
      EXPECT_TRUE(test(s));
      EXPECT_TRUE(test(f.addf(s, s2)));
      EXPECT_TRUE(test(f.mulf(s, s2)));
    }
    // One bit of a subfield element's encoding changed, at every bit.
    for (size_t t = 0; t < 8; ++t) {
      const Elt s = f.sample_subfield(fill);
      uint8_t b[F::kBytes];
      f.to_bytes_field(b, s);
      for (size_t i = 0; i < 8 * F::kBytes; ++i) {
        b[i / 8] ^= uint8_t(1u << (i % 8));
        if (auto e = f.of_bytes_field(b)) EXPECT_EQ(test(*e), f.in_subfield(*e));
        b[i / 8] ^= uint8_t(1u << (i % 8));
      }
    }
  }

  void all() {
    exhaustive();
    rejections();
    element_bytes();
    subfield_test();
  }
};

TEST(ColumnRuns, Gf2_128) {
  const GF2_128<> f;
  Coding<GF2_128<>>{f}.all();
}
TEST(ColumnRuns, Gf2_256) {
  const GF2_256<> f;
  Coding<GF2_256<>>{f}.all();
}
TEST(ColumnRuns, Goldilocks2) {
  const Fp64G2 f;
  Coding<Fp64G2>{f}.all();
}
TEST(ColumnRuns, Goldilocks4) {
  const Fp64G4 f;
  Coding<Fp64G4>{f}.all();
}
TEST(ColumnRuns, P256) { Coding<Fp256Base>{p256_base}.all(); }

// A prime field's canonical encoding: an empty full-field run, then the
// elements in one subfield run.
TEST(ColumnRuns, PrimeFieldCanonicalForm) {
  Coding<Fp256Base> c{p256_base};
  std::vector<Fp256Base::Elt> x;
  for (size_t i = 0; i < 9; ++i) x.push_back(c.sample(true));
  std::vector<uint8_t> w;
  ColumnRuns<Fp256Base>::write(x.data(), x.size(), p256_base, w, 100);
  EXPECT_TRUE(w == c.encode(x, {0, 9}));
  EXPECT_TRUE(c.reads(c.encode(x, {9}), x, 100, ColumnCoding::kPublished));
  EXPECT_FALSE(c.reads(c.encode(x, {9}), x, 100, ColumnCoding::kCanonical));
}

}  // namespace
}  // namespace proofs
