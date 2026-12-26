// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The directory a test process writes its files in, for gordiehowe's tests
// and its examples' tests.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_SCRATCH_DIR_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_SCRATCH_DIR_H_

#include <unistd.h>

#include <filesystem>
#include <string>
#include <system_error>

#include "gtest/gtest.h"

namespace proofs::gordiehowe {

// This process's own directory under the test's temporary directory, with
// a trailing slash: ctest runs each test in its own process, and several
// builds' tests may run on one host at once, so a fixed name would be
// shared. Empty at the first call, removed as the process exits.
inline const std::string &scratch_dir() {
  struct Dir {
    std::string path =
        ::testing::TempDir() + "gh_test_" + std::to_string(::getpid()) + "/";
    Dir() {
      std::filesystem::remove_all(path);
      std::filesystem::create_directories(path);
    }
    ~Dir() {
      std::error_code ec;
      std::filesystem::remove_all(path, ec);
    }
  };
  static const Dir dir;
  return dir.path;
}

}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_TESTS_SCRATCH_DIR_H_
