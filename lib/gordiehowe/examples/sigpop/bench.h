// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the measurement every proof of possession of sigpop/ shares.
//
// A proof-of-possession system POP has a ConstraintSystem `sys`, the
// assignments statement(pk, msg) and witness(msg, sig), and the type
// aliases Sys and Assignment. measure() compiles it, proves and verifies
// REPS times after one warm-up, and returns medians. With CHECK it first
// runs the negative cases: a changed key, a changed public message, a
// changed proof, and a changed signature or hidden message must all be
// rejected.
//
// Timed regions, as the repository's other benches report them:
//   prove   the statement's preparation, witness generation, commitment
//           and proving;
//   verify  the statement's preparation and verification, from the public
//           inputs alone.
// The first preparation of a key runs the key's public computations (its
// expansion); it is reported apart, as `key`, and later preparations read
// the cache.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_BENCH_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_BENCH_H_

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

#if defined(__GLIBC__)
#include <malloc.h>
#endif

#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/system.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples::sigpop {

using Clock = std::chrono::steady_clock;
inline double ms_since(Clock::time_point t0) {
  return std::chrono::duration<double, std::milli>(Clock::now() - t0).count();
}
inline double median(std::vector<double> v) {
  if (v.empty()) return 0;
  std::sort(v.begin(), v.end());
  return v.size() % 2 ? v[v.size() / 2]
                      : (v[v.size() / 2 - 1] + v[v.size() / 2]) / 2;
}

// The process's resident memory, from /proc/self/status (Linux; 0 where it
// cannot be read). The kernel's high-water mark covers the whole life of
// the process, and compiling a system needs several times the memory of
// proving with it, so a phase's peak is read after restart().
struct Resident {
  static uint64_t field(const char *name) {
#if defined(__linux__)
    std::ifstream f("/proc/self/status");
    std::string line;
    const size_t len = std::strlen(name);
    while (std::getline(f, line))
      if (line.compare(0, len, name) == 0)
        return std::strtoull(line.c_str() + len, nullptr, 10);
#else
    (void)name;
#endif
    return 0;
  }
  // Resident now, and the high-water mark since the last restart, in KiB.
  static uint64_t now_kb() { return field("VmRSS:"); }
  static uint64_t peak_kb() { return field("VmHWM:"); }
  // Returns freed heap to the system and restarts the high-water mark at
  // the current resident size. False when the mark could not be restarted
  // (then a later peak would still be an earlier phase's).
  static bool restart() {
#if defined(__GLIBC__)
    malloc_trim(0);
#endif
#if defined(__linux__)
    { std::ofstream("/proc/self/clear_refs") << "5"; }
    const uint64_t now = now_kb(), peak = peak_kb();
    return now != 0 && peak <= now + now / 64 + 1024;
#else
    return false;
#endif
  }
};

// Tells glibc's malloc to keep freed memory: no block is mapped on its own
// and the heap's top is not returned to the system. By default a block
// above the mmap threshold is unmapped when freed, so a prover that
// allocates gigabytes per proof faults every page in again on the next
// one. Measured on SDitH (one thread of an AMD EPYC 9754, a process of its
// own): 6.8 to 5.1 s to prove and 3.0 to 1.4 s to verify, for 4% more
// peak memory. A no-op without glibc. Returns whether it was applied.
inline bool retain_freed_memory() {
#if defined(__GLIBC__)
  return mallopt(M_MMAP_MAX, 0) == 1 &&
         mallopt(M_TRIM_THRESHOLD, 1 << 30) == 1 &&
         mallopt(M_TOP_PAD, 1 << 28) == 1;
#else
  return false;
#endif
}

struct Options {
  size_t reps = 5;
  bool check = false;
  bool multithreaded = false;
  bool report = false;  // print the compile report
  // With check: signatures that the scheme's verifier rejects for a reason
  // the bit flips do not reach (a noncanonical encoding of a valid
  // signature); a prover with any of them must fail.
  std::vector<ByteVec> invalid_signatures;
  // Additional signatures the scheme accepts for the same statement.
  std::vector<ByteVec> valid_signatures;
  // With check: statements ("public keys") besides the first and last bit
  // flips under which the honest proof must not verify.
  std::vector<ByteVec> changed_keys;
  // Whether malloc keeps freed memory (retain_freed_memory), for the record.
  bool retained = false;
};

// One measured configuration.
struct Result {
  std::string scheme, relation, profile;
  size_t pk_bytes = 0, sig_bytes = 0, msg_bytes = 0;
  size_t proof_bytes = 0, proof_min = 0, proof_max = 0;
  double build_ms = 0, compile_ms = 0, key_ms = 0;
  double prove_ms = 0, verify_ms = 0;
  // Resident memory in KiB (0: not measured, see Resident): the peak while
  // building and compiling the system; the size with the system loaded and
  // nothing running (the compiled system, and the source system the
  // harness keeps for statements and witnesses); and the peaks over one
  // proof and over one verification, the loaded system included.
  uint64_t compile_peak_kb = 0, loaded_kb = 0;
  uint64_t prove_peak_kb = 0, verify_peak_kb = 0;
  // What building the source system added to the resident size, in KiB:
  // the part of loaded_kb that a prover holding only the compiled system
  // would not need.
  uint64_t source_kb = 0;
  bool retained = false;
  size_t reps = 0;
  bool threads = false;
  bool checked = false;

  void print() const {
    std::printf(
        "GH_SIGPOP scheme=%s relation=%s profile=%s threads=%s pk=%zu sig=%zu "
        "msg=%zu proof=%zu proof_min=%zu proof_max=%zu prove_ms=%.3f "
        "verify_ms=%.3f key_ms=%.3f build_ms=%.1f compile_ms=%.1f "
        "malloc=%s source_mb=%llu compile_peak_mb=%llu loaded_mb=%llu "
        "prove_peak_mb=%llu verify_peak_mb=%llu reps=%zu negatives=%s\n",
        scheme.c_str(), relation.c_str(), profile.c_str(),
        threads ? "multi" : "single", pk_bytes, sig_bytes, msg_bytes,
        proof_bytes, proof_min, proof_max, prove_ms, verify_ms, key_ms,
        build_ms, compile_ms, retained ? "retain" : "default",
        static_cast<unsigned long long>(source_kb >> 10),
        static_cast<unsigned long long>(compile_peak_kb >> 10),
        static_cast<unsigned long long>(loaded_kb >> 10),
        static_cast<unsigned long long>(prove_peak_kb >> 10),
        static_cast<unsigned long long>(verify_peak_kb >> 10), reps,
        checked ? "passed" : "skipped");
    std::fflush(stdout);
  }
};

// POP's witness for the key PK, the message MSG and the signature SIG. A
// system whose witness reads the statement (HQC's re-encryption) defines
// witness_for(pk, msg, sig).
template <class Pop>
auto witness_of(const Pop &pop, const ByteVec &pk, const ByteVec &msg,
                const ByteVec &sig) {
  if constexpr (requires { pop.witness_for(pk, msg, sig); }) {
    return pop.witness_for(pk, msg, sig);
  } else {
    return pop.witness(msg, sig);
  }
}

// The byte string X with bit AT flipped.
inline ByteVec flipped(ByteVec x, size_t at) {
  x.at(at / 8) ^= uint8_t(1u << (at % 8));
  return x;
}

// Builds the system with MAKE (so that its construction is timed), then
// measures it on the fixture FX.
template <class P, class Make>
Result measure(const std::string &scheme, Message mode, const Fixture &fx,
               const Options &o, Make make) {
  Result r;
  r.scheme = scheme;
  r.relation = message_name(mode);
  r.profile = P::kId;
  r.pk_bytes = fx.pk.size();
  r.sig_bytes = fx.sig.size();
  r.msg_bytes = fx.msg.size();
  r.threads = o.multithreaded;
  r.reps = o.reps;

  r.retained = o.retained;
  const bool resident = Resident::restart();
  const uint64_t before_kb = Resident::now_kb();
  auto t0 = Clock::now();
  auto pop = make();
  r.build_ms = ms_since(t0);
  if (resident) {
    const uint64_t built_kb = Resident::now_kb();
    r.source_kb = built_kb > before_kb ? built_kb - before_kb : 0;
  }
  using Pop = std::decay_t<decltype(*pop)>;
  using Sys = typename Pop::Sys;
  t0 = Clock::now();
  const auto compiled = compile(
      pop->sys, mac_profile<P>(std::string("gh-sigpop-") + scheme + "-" +
                               message_name(mode)));
  r.compile_ms = ms_since(t0);
  if (resident) r.compile_peak_kb = Resident::peak_kb();
  if (o.report) std::printf("%s\n", compiled->report().c_str());

  typename Sys::ProveOptions opts;
  opts.multithreaded = o.multithreaded;
  SecureRandomEngine rng;

  // The key's public computations, once.
  t0 = Clock::now();
  { auto warm = compiled->prepare(pop->statement(fx.pk, fx.msg)); }
  r.key_ms = ms_since(t0);

  std::vector<double> prove, verify;
  std::vector<size_t> sizes;
  std::vector<uint8_t> proof;
  for (size_t rep = 0; rep <= o.reps; ++rep) {
    t0 = Clock::now();
    auto prover = compiled->prepare(pop->statement(fx.pk, fx.msg));
    proof = prover.prove(witness_of(*pop, fx.pk, fx.msg, fx.sig), rng, opts);
    const double p_ms = ms_since(t0);
    t0 = Clock::now();
    auto verifier = compiled->prepare(pop->statement(fx.pk, fx.msg));
    const bool ok = verifier.verify(proof, nullptr, o.multithreaded);
    const double v_ms = ms_since(t0);
    if (!ok) throw std::runtime_error(scheme + ": an honest proof rejected");
    if (rep == 0) continue;  // warm-up
    prove.push_back(p_ms);
    verify.push_back(v_ms);
    sizes.push_back(proof.size());
  }
  r.prove_ms = median(prove);
  r.verify_ms = median(verify);
  if (!sizes.empty()) {
    std::sort(sizes.begin(), sizes.end());
    r.proof_bytes = sizes[sizes.size() / 2];
    r.proof_min = sizes.front();
    r.proof_max = sizes.back();
  }

  // Memory, on one more proof and verification after the timed ones (so
  // that returning the heap does not disturb the times): each phase's peak
  // from a restarted high-water mark.
  if (Resident::restart()) {
    r.loaded_kb = Resident::now_kb();
    {
      auto prover = compiled->prepare(pop->statement(fx.pk, fx.msg));
      const auto pf =
          prover.prove(witness_of(*pop, fx.pk, fx.msg, fx.sig), rng, opts);
      r.prove_peak_kb = Resident::peak_kb();
    }
    if (Resident::restart()) {
      auto verifier = compiled->prepare(pop->statement(fx.pk, fx.msg));
      if (!verifier.verify(proof, nullptr, o.multithreaded))
        throw std::runtime_error(scheme + ": an honest proof rejected");
      r.verify_peak_kb = Resident::peak_kb();
    }
  }

  if (o.check) {
    auto rejects = [&](const ByteVec &pk, const ByteVec &msg) {
      try {
        return !compiled->prepare(pop->statement(pk, msg))
                    .verify(proof, nullptr, o.multithreaded);
      } catch (const StatementRefused &) {
        return true;
      }
    };
    // A changed key: its first and its last byte.
    if (!rejects(flipped(fx.pk, 0), fx.msg) ||
        !rejects(flipped(fx.pk, 8 * fx.pk.size() - 1), fx.msg))
      throw std::runtime_error(scheme + ": a changed key accepted");
    for (const ByteVec &other : o.changed_keys)
      if (!rejects(other, fx.msg))
        throw std::runtime_error(scheme + ": a changed statement accepted");
    if (mode == Message::kPublic && !fx.msg.empty() &&
        (!rejects(fx.pk, flipped(fx.msg, 0)) ||
         !rejects(fx.pk, flipped(fx.msg, 8 * fx.msg.size() - 1))))
      throw std::runtime_error(scheme + ": a changed message accepted");
    {
      std::vector<uint8_t> bad = proof;
      bad[bad.size() / 2] ^= 1;
      if (compiled->prepare(pop->statement(fx.pk, fx.msg))
              .verify(bad, nullptr, o.multithreaded))
        throw std::runtime_error(scheme + ": a changed proof accepted");
    }
    for (const auto &sig : o.valid_signatures) {
      auto prep = compiled->prepare(pop->statement(fx.pk, fx.msg));
      const auto pf = prep.prove(witness_of(*pop, fx.pk, fx.msg, sig), rng, opts);
      if (!prep.verify(pf, nullptr, o.multithreaded))
        throw std::runtime_error(scheme + ": a valid signature rejected");
    }
    // A cheating prover: a changed signature (several positions) and, when
    // the message is hidden, a changed message.
    auto cheats = [&](const ByteVec &msg, const ByteVec &sig) {
      typename Sys::ProveOptions bad = opts;
      bad.require_satisfied = false;
      try {
        auto prep = compiled->prepare(pop->statement(fx.pk, fx.msg));
        const auto pf = prep.prove(witness_of(*pop, fx.pk, msg, sig), rng, bad);
        return prep.verify(pf, nullptr, o.multithreaded);
      } catch (const std::runtime_error &) {
        return false;
      }
    };
    const size_t sb = 8 * fx.sig.size();
    for (size_t at : {size_t{0}, sb / 3, sb / 2, sb - 1})
      if (cheats(fx.msg, flipped(fx.sig, at)))
        throw std::runtime_error(scheme + ": a changed signature accepted");
    for (const ByteVec &bad : o.invalid_signatures)
      if (cheats(fx.msg, bad))
        throw std::runtime_error(scheme + ": an invalid signature accepted");
    if (mode == Message::kHidden && !fx.msg.empty() &&
        cheats(flipped(fx.msg, 3), fx.sig))
      throw std::runtime_error(scheme + ": a changed hidden message accepted");
    r.checked = true;
  }
  return r;
}

}  // namespace proofs::gordiehowe::examples::sigpop

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SIGPOP_BENCH_H_
