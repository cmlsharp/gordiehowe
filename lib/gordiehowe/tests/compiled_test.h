// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The fixture of a suite whose tests read what only a compile holds (the
// realized program, its certificates, the V2 record), as every export does.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_COMPILED_TEST_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_COMPILED_TEST_H_

#include "gordiehowe/compiler/test_switches.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe {

// The test's systems are compiled, not loaded from their runtime files,
// under the round-trip switch (compiler/test_switches.h) too.
class CompiledTest : public ::testing::Test {
 private:
  const compiler::RuntimeRoundtripOff compiled_;
};

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_COMPILED_TEST_H_
