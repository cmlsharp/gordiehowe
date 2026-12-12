// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#include <map>
#include "gordiehowe/folding/aggregate_wiring.h"
#include "gordiehowe/folding/quadratic_aggregate.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe::folding {
namespace {

template <class F>
AggregateFieldProgram<F> example_program(const F& f) {
  AggregateFieldProgram<F> p;
  p.schedule = {{33, 512}, {3, 32}, {1, 16}};
  p.zero_pad = 527;
  p.equations = 1;
  // The first projected residual reads a common two-lane linear map.
  // The local equation asserts that two dedicated cells multiply to nine.
  p.corners = {{0, 513, 514, f.one()}, {0, 515, 0, f.negf(f.one())}};
  p.maps = {{{f.zero(), {{512, f.one()}, {513, f.negf(f.one())}}},
             {f.zero(), {{515, f.one()}, {516, f.negf(f.one())}}}}};
  for (size_t z = 0; z < 512; ++z) p.bit_cells.push_back(z);
  return p;
}

template <class F>
std::vector<typename F::Elt> example_message(const F& f) {
  std::vector<typename F::Elt> w(528, f.zero());
  // Ordered two-packet tape, each with a one-byte payload, followed by zeros.
  std::array<uint8_t, 64> bytes{};
  bytes[0] = 1; bytes[8] = 0xb2;
  bytes[9] = 1; bytes[17] = 0x27;
  for (size_t z = 0; z < 512; ++z)
    if ((bytes[z/8] >> (z%8)) & 1) w[z] = f.one();
  w[512] = w[513] = f.of_scalar_field(3);
  w[514] = f.mulf(w[512], w[513]);
  w[515] = w[516] = f.of_scalar_field(7);
  return w;
}

class QuadraticAggregate : public testing::Test {
 protected:
  Fp64G4 a;
  GF2_256<> h;
  AggregateProgram program{65536, example_program(a), example_program(h)};
  AggregationBlock block{2, {}, program.pin(), 64, {{0x15}, {0x63}}, {}, {}};
  AggregateAssignment w{example_message(a), example_message(h)};
};

TEST_F(QuadraticAggregate, BothFieldsAndTwoSwitchStages) {
  const auto proof = prove_quadratic_aggregate(block, program, w);
  ASSERT_TRUE(proof);
  EXPECT_TRUE(verify_quadratic_aggregate(block, program, *proof));
  auto wire = *proof;
  for (size_t z : {size_t{0}, size_t{32}, size_t{64}, size_t{1088}, wire.size()/2, wire.size()-1}) {
    wire[z] ^= 0x40;
    EXPECT_FALSE(verify_quadratic_aggregate(block, program, wire)) << z;
    wire[z] ^= 0x40;
  }
  wire[67] = 0xff;  // First count exceeds the entire 512-bit tape.
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, wire));
  wire = *proof;
  wire.push_back(0);
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, wire));
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, std::span(*proof).first(1000)));
  std::swap(block.statements[0], block.statements[1]);
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, *proof));
}

TEST_F(QuadraticAggregate, OmitsOneCoordinatePerTerminalQuery) {
  constexpr auto encoding = TerminalEncoding::kOmitCoordinate;
  const auto full = prove_quadratic_aggregate(block, program, w);
  const auto shorter = prove_quadratic_aggregate(block, program, w, encoding);
  ASSERT_TRUE(full);
  ASSERT_TRUE(shorter);
  // Both final domains have 32 columns. All of them are queried.
  EXPECT_EQ(full->size() - shorter->size(), 2 * 32 * 32);
  EXPECT_TRUE(verify_quadratic_aggregate(block, program, *shorter, nullptr, encoding));
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, *shorter));
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, *full, nullptr, encoding));
  auto damaged = *shorter;
  damaged.back() ^= 1;
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, damaged, nullptr, encoding));
  damaged = *shorter;
  damaged.push_back(0);
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, damaged, nullptr, encoding));
}

TEST_F(QuadraticAggregate, TerminalPivotHasInvertibleWeightAtBooleanPoints) {
  auto check_field = []<class F>(const F& f) {
    for (size_t bits = 0; bits < 16; ++bits) {
      std::array<typename F::Elt, 4> point;
      for (size_t j = 0; j < 4; ++j)
        point[j] = bits & (8 >> j) ? f.one() : f.zero();
      auto [index, inverse] = switch_terminal_pivot(f, point);
      EXPECT_EQ(index, bits);
      EXPECT_TRUE(inverse == f.one());
      // Non-Boolean low factors give the same pivot and a nontrivial weight.
      for (auto& x : point)
        if (x == f.zero()) x = f.of_scalar_field(2);
      std::tie(index, inverse) = switch_terminal_pivot(f, point);
      ASSERT_EQ(index, bits);
      std::array<typename F::Elt, 16> indicator;
      indicator.fill(f.zero());
      indicator[index] = f.one();
      EXPECT_TRUE(f.mulf(inverse, switch_mle(f, indicator, point)) == f.one());
    }
  };
  check_field(a);
  check_field(h);
}

TEST_F(QuadraticAggregate, DistinguishesCommittedTapes) {
  // The differing bit lies in a second packed word, and in neither field
  // appears in the quadratic circuit or the independent local map.
  w.binary[271] = h.one();
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, w));
}

TEST_F(QuadraticAggregate, DisclosesLargerTerminalChildren) {
  auto original = prove_quadratic_aggregate(block, program, w);
  ASSERT_TRUE(original);
  program.odd.schedule.pop_back();
  program.binary.schedule.pop_back();
  block.outer_pin = program.pin();
  auto shorter = prove_quadratic_aggregate(block, program, w);
  ASSERT_TRUE(shorter);
  EXPECT_LT(shorter->size(), original->size());
  EXPECT_TRUE(verify_quadratic_aggregate(block, program, *shorter));
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, *original));
  shorter->back() ^= 1;
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, *shorter));
}

TEST_F(QuadraticAggregate, EnforcesBooleanLocalAndProjectedConstraints) {
  auto altered = w;
  altered.odd[0] = a.of_scalar(2);
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, altered));
  altered = w;
  altered.binary[514] = h.one();
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, altered));
  altered = w;
  altered.binary[516] = h.one();
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, altered));
}

TEST_F(QuadraticAggregate, PinsPublicGeometryAndSupportsZeroWords) {
  const auto first = program.pin();
  program.odd.maps[0][0].constant = a.one();
  EXPECT_FALSE(program.pin() == first);
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, w));
  program.odd.maps[0][0].constant = a.zero();
  program.odd.bit_cells.clear();
  program.binary.bit_cells.clear();
  block.outer_pin = program.pin();
  block.capacity = 0;
  auto proof = prove_quadratic_aggregate(block, program, w);
  ASSERT_TRUE(proof);
  EXPECT_TRUE(verify_quadratic_aggregate(block, program, *proof));
}

template <class F>
void add_two_output_map(const F& f, AggregateFieldProgram<F>& p, std::vector<typename F::Elt>& w) {
  AggregateLinearSite<F> site;
  site.rows = {{{0, f.of_scalar_field(3)}, {1, f.one()}},
               {{0, f.one()}, {1, f.of_scalar_field(7)}}};
  site.inputs.resize(2);
  site.outputs.resize(2);
  for (size_t lane = 0; lane < 2; ++lane) {
    for (size_t i = 0; i < 2; ++i) {
      const size_t cell = 517 + 2 * lane + i;
      w[cell] = f.of_scalar_field(13 + 3 * cell);
      site.inputs[i].push_back({f.of_scalar_field(i + 1), {{cell, f.one()}}});
    }
    for (size_t j = 0; j < 2; ++j) {
      const size_t cell = 521 + 2 * lane + j;
      auto value = f.zero();
      for (const auto& [i, weight] : site.rows[j]) {
        const auto& form = site.inputs[i][lane];
        f.add(value, f.mulf(weight, f.addf(form.constant, w[form.terms[0].first])));
      }
      const auto offset = f.of_scalar_field(9 + j);
      w[cell] = f.subf(value, offset);
      site.outputs[j].push_back({offset, {{cell, f.one()}}});
    }
  }
  p.sites.push_back(std::move(site));
}

TEST_F(QuadraticAggregate, SharedMatrixOnTwoWalletsInBothFields) {
  add_two_output_map(a, program.odd, w.odd);
  add_two_output_map(h, program.binary, w.binary);
  block.outer_pin = program.pin();
  const auto proof = prove_quadratic_aggregate(block, program, w);
  ASSERT_TRUE(proof);
  EXPECT_TRUE(verify_quadratic_aggregate(block, program, *proof));
  auto other = w;
  a.add(other.odd[524], a.one());
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, other));
  other = w;
  h.add(other.binary[519], h.one());
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, other));
  std::swap(program.binary.sites[0].rows[0], program.binary.sites[0].rows[1]);
  block.outer_pin = program.pin();
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, *proof));
  program.odd.sites[0].rows[0][0].first = 2;
  EXPECT_FALSE(program.valid(block));
}

Fp64G2::Elt sample_wallet(const Fp64G2& f, size_t i) {
  const auto& base = f.base_field();
  return {base.of_scalar(11*i+5), base.of_scalar(7*i*i+19)};
}

GF2_128<>::Elt sample_wallet(const GF2_128<>& f, size_t i) {
  return f.of_scalar_field({0xb24c178d526432bfULL*(i+1), 0xe375b902cd681993ULL*(i+3)});
}

Fp64G4::Elt sample_outer(const Fp64G4& f, size_t i) {
  auto w = wallet_lift(f, sample_wallet(Fp64G2{}, i));
  w.e[1] = f.base_field().of_scalar(i*i+13);
  w.e[3] = f.base_field().of_scalar(9*i+5);
  return w;
}

GF2_256<>::Elt sample_outer(const GF2_256<>& f, size_t i) {
  return f.of_scalar_field({5*i+1, 13*i+3, i*i+17, 0xbe4372ad837cd869ULL*(i+1)});
}

void wallet_encode(const GF2_128<>& f, size_t k, std::vector<GF2_128<>::Elt>& values) {
  LCH14ReedSolomon<GF2_128<>>(k, values.size(), f).interpolate(values.data());
}

void wallet_encode(const Fp64G2& f, size_t k, std::vector<Fp64G2::Elt>& values) {
  BasicFpReedSolomon<Fp64G2>(f).factory().make(k, values.size())->interpolate(values.data());
}

template <class Outer, class Inner>
void check_wallet_adjoint(const Outer& f, const Inner& inner, size_t k, size_t n) {
  std::vector<typename Inner::Elt> y(n, inner.zero());
  std::vector<typename Outer::Elt> u(n);
  for (size_t i = 0; i < k; ++i) y[i] = sample_wallet(inner, i);
  for (size_t j = 0; j < n; ++j) u[j] = sample_outer(f, j);
  wallet_encode(inner, k, y);
  const auto v = wallet_interpolation_transpose(f, k, u);
  auto lhs = f.zero(), rhs = f.zero();
  for (size_t j = 0; j < n; ++j) f.add(lhs, f.mulf(u[j], wallet_lift(f, y[j])));
  for (size_t i = 0; i < k; ++i) f.add(rhs, f.mulf(v[i], wallet_lift(f, y[i])));
  EXPECT_TRUE(lhs == rhs) << k << " inputs, " << n << " outputs";
}

TEST(WalletInterpolation, TransposeMatchesSignedWalletEncoders) {
  const GF2_128<> h;
  const GF2_256<> wide;
  const Fp64G2 a;
  const Fp64G4 quartic;
  check_wallet_adjoint(wide, h, 653, 9795);
  check_wallet_adjoint(wide, h, 1305, 9795);
  check_wallet_adjoint(quartic, a, 512, 3584);
  check_wallet_adjoint(quartic, a, 1023, 3584);
  check_wallet_adjoint(wide, h, 1, 1);
  check_wallet_adjoint(quartic, a, 3, 5);
}

TEST(WalletInterpolation, SplitAndJoinEveryBinaryBasisBit) {
  const GF2_128<> inner;
  const GF2_256<> f;
  for (size_t i = 0; i < 256; ++i) {
    std::array<uint64_t, 4> bits{};
    bits[i/64] = uint64_t{1} << (i%64);
    const auto w = f.of_scalar_field(bits);
    auto [a,b] = wallet_split(f, inner, w);
    EXPECT_TRUE(wallet_join(f, a, b) == w) << i;
  }
}

template <class F>
void check_wiring_folds(const F& f) {
  using Term = AggregateWiringTerm<typename F::Elt>;
  std::vector<Term> terms;
  for (size_t i = 0; i < 89; ++i)
    terms.push_back({(7*i+11) % 32, (i*i + 3*i) % 32, sample_outer(f, i)});
  auto literal = terms;
  std::sort(terms.begin(), terms.end(), aggregate_wiring_order<typename F::Elt>);
  for (size_t round = 0; round < 5; ++round) {
    const auto l = sample_outer(f, 2*round+1), r = sample_outer(f, 2*round+2);
    aggregate_fold_wiring(f, terms, 0, l);
    aggregate_fold_wiring(f, terms, 1, r);
    std::map<std::pair<size_t,size_t>, typename F::Elt> sums;
    for (auto& t : literal) {
      f.mul(t.weight, (t.left & 1) ? l : f.subf(f.one(),l));
      f.mul(t.weight, (t.right & 1) ? r : f.subf(f.one(),r));
      t.left >>= 1;
      t.right >>= 1;
      auto cell = sums.try_emplace({t.left, t.right}, f.zero()).first;
      f.add(cell->second, t.weight);
    }
    ASSERT_EQ(terms.size(), sums.size());
    for (const auto& t : terms) {
      EXPECT_TRUE(t.weight == sums.at({t.left,t.right}));
      sums.erase({t.left,t.right});
    }
  }
}

// The keyed sort and the chunked merge against the comparison sort and the
// single-chunk merge, on enough terms to split into chunks, with many equal
// addresses and runs that cross chunk boundaries.
template <class F>
void check_wiring_on_a_pool(const F& f) {
  using Term = AggregateWiringTerm<typename F::Elt>;
  constexpr size_t kTerms = 150000;
  std::vector<Term> terms;
  uint64_t x = 0x9e3779b97f4a7c15ull;
  for (size_t i = 0; i < kTerms; ++i) {
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    // A long run of one address, then addresses over a few hundred slots.
    const bool run = i % 7 < 3;
    terms.push_back({run ? 5 : (x >> 8) % 300, run ? 9 : (x >> 24) % 300,
                     sample_outer(f, i)});
  }
  auto want = terms;
  std::stable_sort(want.begin(), want.end(), aggregate_wiring_order<typename F::Elt>);
  const auto equal = [](const std::vector<Term>& a, const std::vector<Term>& b) {
    if (a.size() != b.size()) return false;
    for (size_t i = 0; i < a.size(); ++i)
      if (a[i].left != b[i].left || a[i].right != b[i].right ||
          !(a[i].weight == b[i].weight)) return false;
    return true;
  };
  {
    auto alone = terms;
    aggregate_sort_wiring(alone, 9);
    EXPECT_TRUE(equal(alone, want));
  }
  internal::TaskPool pool(3);
  auto pooled = terms;
  {
    const parallel::Scope scope(&pool);
    aggregate_sort_wiring(pooled, 9);
  }
  ASSERT_TRUE(equal(pooled, want));
  for (size_t round = 0; round < 4; ++round) {
    const auto l = sample_outer(f, 2*round+1), r = sample_outer(f, 2*round+2);
    aggregate_fold_wiring(f, want, 0, l);
    aggregate_fold_wiring(f, want, 1, r);
    {
      const parallel::Scope scope(&pool);
      aggregate_fold_wiring(f, pooled, 0, l);
      aggregate_fold_wiring(f, pooled, 1, r);
    }
    ASSERT_TRUE(equal(pooled, want)) << "round " << round;
  }
}

TEST(QuadraticWiring, SortsAndMergesTheSameOnAPool) {
  check_wiring_on_a_pool(Fp64G4{});
  check_wiring_on_a_pool(GF2_256<>{});
}

TEST(QuadraticWiring, MergesEqualRemainingMonomialsInBothFields) {
  check_wiring_folds(Fp64G4{});
  check_wiring_folds(GF2_256<>{});
}

template <class Outer, class Inner>
void add_wallet_rs_site(const Outer& f, const Inner& inner, AggregateFieldProgram<Outer>& p,
                        std::vector<typename Outer::Elt>& w) {
  AggregateLinearSite<Outer> site;
  site.wallet_rs = true;
  site.inputs.resize(2);
  site.outputs.resize(3);
  for (size_t lane = 0; lane < 2; ++lane) {
    std::vector<typename Inner::Elt> y{sample_wallet(inner, 2*lane),
                                      sample_wallet(inner, 2*lane+1), inner.zero()};
    wallet_encode(inner, 2, y);
    for (size_t j = 0; j < 3; ++j) {
      const size_t cell = 517+3*lane+j;
      w[cell] = wallet_lift(f, y[j]);
      site.outputs[j].push_back({f.zero(), {{cell, f.one()}}});
      if (j < 2) site.inputs[j].push_back(site.outputs[j].back());
    }
  }
  p.sites.push_back(std::move(site));
}

TEST_F(QuadraticAggregate, ProvesWalletInterpolationOnBothGrids) {
  add_wallet_rs_site(a, Fp64G2{}, program.odd, w.odd);
  add_wallet_rs_site(h, GF2_128<>{}, program.binary, w.binary);
  block.outer_pin = program.pin();
  const auto proof = prove_quadratic_aggregate(block, program, w);
  ASSERT_TRUE(proof);
  EXPECT_TRUE(verify_quadratic_aggregate(block, program, *proof));
  auto bad = w;
  a.add(bad.odd[522], a.one());
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, bad));
  bad = w;
  h.add(bad.binary[519], h.one());
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, bad));
  program.binary.sites[0].wallet_rs = false;
  program.binary.sites[0].rows.resize(3);
  block.outer_pin = program.pin();
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, *proof));
}

template <class F>
void replace_systematic_site(const F& f, AggregateFieldProgram<F>& p) {
  const std::array<typename F::Elt, 3> u{
    sample_outer(f, 8), sample_outer(f, 9), sample_outer(f, 10)};
  const std::array<typename F::Elt, 2> lanes{sample_outer(f, 11), sample_outer(f, 12)};
  SwitchClaim<F> sparse{std::vector<typename F::Elt>(p.cells(), f.zero()), f.zero()};
  auto contiguous = sparse;
  AggregateWalletCodewords range{2, 3, {517, 520}};
  aggregate_linear_site(f, p.sites.back(), lanes, u, sparse);
  aggregate_codewords(f, range, lanes, u, contiguous);
  EXPECT_TRUE(contiguous.weights == sparse.weights);
  EXPECT_TRUE(contiguous.target == sparse.target);
  p.sites.pop_back();
  p.codewords.push_back(std::move(range));
}

TEST_F(QuadraticAggregate, CommittedSystematicCodewords) {
  add_wallet_rs_site(a, Fp64G2{}, program.odd, w.odd);
  add_wallet_rs_site(h, GF2_128<>{}, program.binary, w.binary);
  replace_systematic_site(a, program.odd);
  replace_systematic_site(h, program.binary);
  block.outer_pin = program.pin();
  const auto proof = prove_quadratic_aggregate(block, program, w);
  ASSERT_TRUE(proof);
  const auto ad = program.odd.schedule.front(), hd = program.binary.schedule.front();
  std::array<AggregateDigest, 2> roots{
    SwitchCommitment<Fp64G4>(a, ad, w.odd, SwitchDomain<Fp64G4>(a, ad)).root(),
    SwitchCommitment<GF2_256<>>(h, hd, w.binary, SwitchDomain<GF2_256<>>(h, hd)).root()};
  EXPECT_TRUE(verify_quadratic_aggregate(block, program, *proof, &roots));
  roots[0].data[31] ^= 1;
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, *proof, &roots));
  auto bad = w;
  a.add(bad.odd[522], a.one());
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, bad));
  std::swap(program.binary.codewords.front().lane_offsets[0],
            program.binary.codewords.front().lane_offsets[1]);
  block.outer_pin = program.pin();
  EXPECT_FALSE(verify_quadratic_aggregate(block, program, *proof));
  program.binary.codewords.front().lane_offsets[1] = SIZE_MAX;
  block.outer_pin = program.pin();
  EXPECT_FALSE(program.valid(block));
  program.binary.codewords.front().lane_offsets.pop_back();
  block.outer_pin = program.pin();
  EXPECT_FALSE(program.valid(block));
}

}  // namespace
}  // namespace proofs::gordiehowe::folding
