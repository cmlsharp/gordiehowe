// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: test support for a verification's workspace (util/
// parallel.h's Workspace; system.h), shared by the shipped V2 programs'
// tests:
//   expect_workspace_holds_arrays  an honest proof verifies with one thread
//                                  and under the pool, a proof with a byte
//                                  changed is rejected, the honest proof
//                                  then verifies again, and no
//                                  verification's arrays take storage
//                                  outside its workspace, on any thread
//   expect_concurrent_verifications
//                                  two verifications at once from two
//                                  threads, and verifications inside the
//                                  tasks of a caller's own pool, each
//                                  with its verdict and inside its own
//                                  workspace

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_VERIFY_WORKSPACE_TESTING_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_VERIFY_WORKSPACE_TESTING_H_

#include <cstddef>
#include <thread>
#include <vector>

#include "gtest/gtest.h"
#include "random/secure_random_engine.h"
#include "gordiehowe/threads.h"
#include "util/parallel.h"

namespace proofs::gordiehowe::examples {

// PREP proves WITNESS. With one thread and then under the pool: the proof
// verifies, the proof with its middle byte changed is rejected, and the
// proof verifies again, on the workspace the earlier verifications used;
// no Buffer of any of them asks the workspace for more room than it has
// (parallel::Workspace::spills): the workspace's size, from the domains'
// lists of arrays (CompiledDomain::verify_workspace), holds every array
// that is live at once; and none is made without the workspace
// (parallel::Workspace::unscoped), on the calling thread or on a pool
// thread running one of its tasks. A rejected verification gives its
// ranges back too: a range still out at the end of a lease aborts
// (util/parallel.h).
template <class Prep, class Witness>
void expect_workspace_holds_arrays(const Prep &prep, const Witness &witness) {
  SecureRandomEngine rng;
  const auto proof = prep.prove(witness, rng);
  auto bad = proof;
  bad[bad.size() / 2] ^= 1;
  for (const bool multithreaded : {false, true}) {
    const char *how = multithreaded ? "under the pool" : "with one thread";
    const size_t spills = parallel::Workspace::spills();
    const size_t unscoped = parallel::Workspace::unscoped();
    EXPECT_TRUE(prep.verify(proof, nullptr, multithreaded)) << how;
    EXPECT_FALSE(prep.verify(bad, nullptr, multithreaded)) << how;
    EXPECT_TRUE(prep.verify(proof, nullptr, multithreaded)) << how;
    EXPECT_EQ(parallel::Workspace::spills(), spills) << how;
    EXPECT_EQ(parallel::Workspace::unscoped(), unscoped) << how;
  }
}

// PREP proves WITNESS. Two threads verify at once, one the proof and one
// the proof with its middle byte changed, with one thread each and under
// a pool each, several times; then the tasks of a caller's own pool
// (internal::TaskPool, its runner set) verify, half of them the changed
// proof, with one thread and under a pool of their own. Each verification
// leases a workspace of its own (system.h), so each verdict is its proof's
// and no Buffer spills or is made without a workspace.
template <class Prep, class Witness>
void expect_concurrent_verifications(const Prep &prep, const Witness &witness) {
  SecureRandomEngine rng;
  const auto proof = prep.prove(witness, rng);
  auto bad = proof;
  bad[bad.size() / 2] ^= 1;
  const size_t spills = parallel::Workspace::spills();
  const size_t unscoped = parallel::Workspace::unscoped();
  for (const bool multithreaded : {false, true})
    for (int round = 0; round < 3; ++round) {
      bool good_ok = false, bad_ok = true;
      std::thread a([&] { good_ok = prep.verify(proof, nullptr, multithreaded); });
      std::thread b([&] { bad_ok = prep.verify(bad, nullptr, multithreaded); });
      a.join();
      b.join();
      EXPECT_TRUE(good_ok) << multithreaded << " round " << round;
      EXPECT_FALSE(bad_ok) << multithreaded << " round " << round;
    }
  {
    internal::TaskPool pool(3);
    parallel::Scope runner(&pool);
    constexpr size_t kTasks = 8;
    std::vector<int> ok(kTasks, -1);
    internal::run_tasks(&pool, kTasks, [&](size_t i) {
      ok[i] = prep.verify(i % 2 == 0 ? proof : bad, nullptr, i < kTasks / 2)
                  ? 1
                  : 0;
    });
    for (size_t i = 0; i < kTasks; ++i)
      EXPECT_EQ(ok[i], i % 2 == 0 ? 1 : 0) << "task " << i;
  }
  EXPECT_EQ(parallel::Workspace::spills(), spills);
  EXPECT_EQ(parallel::Workspace::unscoped(), unscoped);
}

}  // namespace proofs::gordiehowe::examples

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SHARED_VERIFY_WORKSPACE_TESTING_H_
