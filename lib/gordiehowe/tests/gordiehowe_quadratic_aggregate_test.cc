// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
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

TEST_F(QuadraticAggregate, DistinguishesCommittedTapes) {
  // The differing bit lies in a second packed word, and in neither field
  // appears in the quadratic circuit or the independent local map.
  w.binary[271] = h.one();
  EXPECT_FALSE(prove_quadratic_aggregate(block, program, w));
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

}  // namespace
}  // namespace proofs::gordiehowe::folding
