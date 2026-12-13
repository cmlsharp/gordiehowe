// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Measurements of the gadgets of the FAEST proof of possession on their
// own (faest.h): the scaling of the compiler, the prover and the verifier
// in the number of AES keys and blocks.
//
//   faest_lab aes --keys K --blocks B [--profile ID] [--reps N]
//   faest_lab keccak --calls N --bytes B [--profile ID] [--reps N]
//   faest_lab tamper --fixture FILE --set NAME [--relation R] [--profile ID]
//
// aes proves K B AES-128 encryptions under K private keys against public
// ciphertexts, keccak N SHAKE128 calls; each prints one GH_FAEST_LAB record
// with the times and the peak resident set size. tamper compiles the proof
// of possession of the set NAME (faest-em-128f, faest-128f), proves the
// fixture's signature, and then runs a prover on witnesses in which one
// committed value of the verifier's trace is changed at a time (a mark, the
// count of opened nodes, a node key, a leaf commitment, a bit of Q, a gate
// label, ...): each must fail. With --bound it compiles the system with the
// opening bound one below the fixture's count, which the honest witness
// must fail, and with --bound-equal at the count, which it passes.
// --max-bytes sets a hidden message's bound above the fixture's length.

#include <sys/resource.h>

#include <chrono>
#include <functional>
#include <cstdio>
#include <memory>
#include <string>
#include <vector>

#include "bench/cli.h"
#include "gordiehowe/examples/faest/aes_keys.h"
#include "gordiehowe/examples/faest/faest.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/examples/sigpop/bench.h"
#include "gordiehowe/examples/sigpop/common.h"
#include "gordiehowe/lib/keccak.h"
#include "gordiehowe/system.h"
#include "gordiehowe/threads.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"
#include "util/log.h"

namespace proofs::gordiehowe::examples::faest {
namespace {

using sigpop::Clock;
using sigpop::ms_since;

double peak_gb() {
  struct rusage u;
  getrusage(RUSAGE_SELF, &u);
#ifdef __APPLE__
  return double(u.ru_maxrss) / (1024.0 * 1024.0 * 1024.0);
#else
  return double(u.ru_maxrss) / (1024.0 * 1024.0);
#endif
}

template <class P>
struct AesLab {
  using F = typename P::HashField;
  using E = typename F::Elt;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;
  using Val = Expr<F, Field>;
  using Block = sigpop::aes::Block;

  size_t K, B;
  HashEnv<P> env;
  sigpop::Embedding<F> k256;
  Sys sys;
  Ref<F, Subfield<>, Committed> key, in;
  Ref<F, Field, Public> ct;
  AesKeys<F> aes;
  std::vector<Block> hkey, hin;

  AesLab(size_t keys, size_t blocks)
      : K(keys), B(blocks), k256(env.hf, sigpop::kGF256), sys("gh-faest-lab-aes-v1") {
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    key = h.priv(Subfield<>{}, "key", Shape{K, 16});
    in = h.priv(Subfield<>{}, "in", Shape{K, B, 16});
    ct = h.pub(Field{}, "ct", Shape{K, B, 16});
    aes = AesKeys<F>(h, "aes", k256, Val(key), Val(in));
    assert_zero(aes.ct - Val(ct), "ct").pin(Placement::kCircuit);
    uint64_t x = 0x9e3779b97f4a7c15ull;
    auto next = [&x] {
      x ^= x << 13;
      x ^= x >> 7;
      x ^= x << 17;
      return uint8_t(x >> 32);
    };
    hkey.resize(K);
    hin.resize(K * B);
    for (auto &k : hkey)
      for (auto &v : k) v = next();
    for (auto &k : hin)
      for (auto &v : k) v = next();
  }
  std::vector<E> cells(const std::vector<Block> &b) const {
    std::vector<E> out;
    out.reserve(16 * b.size());
    for (const Block &x : b)
      for (uint8_t v : x) out.push_back(k256.embed[v]);
    return out;
  }
  Assignment statement() const {
    std::vector<Block> c(K * B);
    for (size_t k = 0; k < K; ++k) {
      const auto rk = sigpop::aes::expand(hkey[k]);
      for (size_t j = 0; j < B; ++j)
        c[k * B + j] = sigpop::aes::encrypt(rk, hin[k * B + j]);
    }
    Assignment st;
    st.set(ct, cells(c));
    return st;
  }
  Assignment witness() const {
    Assignment w;
    w.set(key, cells(hkey));
    w.set(in, cells(hin));
    aes.assign(w, env.hf, k256, hkey, hin);
    return w;
  }
};

// CALLS SHAKE128 calls on private inputs of BYTES bytes each, squeezed to
// two bytes, their outputs public.
template <class P>
struct KeccakLab {
  using F = typename P::HashField;
  using E = typename F::Elt;
  using Sys = ConstraintSystem<typename P::ProtocolHash, F>;
  using Assignment = typename Sys::Assignment;
  using Bits = Expr<F, Bit>;

  size_t calls, bytes;
  HashEnv<P> env;
  Sys sys;
  Ref<F, Bit, Committed> in;
  Ref<F, Bit, Public> out;

  KeccakLab(size_t n, size_t b) : calls(n), bytes(b), sys("gh-faest-lab-keccak-v1") {
    using namespace lib::keccak;
    auto &h = sys.domain(sigpop::hash_profile<P>(env), "H");
    in = h.priv(Bit{}, "in", Shape{calls, 8 * bytes});
    out = h.pub(Bit{}, "out", Shape{calls, 16});
    const auto batch = keccak_batch(h, "keccak");
    for (size_t i = 0; i < calls; ++i) {
      const auto call = shake128(batch, "h" + std::to_string(i),
                                 sponge_input(Bits(in).at(0, i)), 2);
      assert_zero(Bits(call.out) + Bits(out).at(0, i), "out" + std::to_string(i));
    }
  }
  sigpop::ByteVec input(size_t i) const {
    sigpop::ByteVec m(bytes);
    for (size_t j = 0; j < bytes; ++j) m[j] = uint8_t(i * 131 + j * 7 + 1);
    return m;
  }
  Assignment statement() const {
    sigpop::ByteVec o;
    for (size_t i = 0; i < calls; ++i) {
      const auto d = sigpop::shake128(input(i), 2);
      o.insert(o.end(), d.begin(), d.end());
    }
    Assignment st;
    st.set(out, sigpop::byte_bits(env.hf, o));
    return st;
  }
  Assignment witness() const {
    sigpop::ByteVec m;
    for (size_t i = 0; i < calls; ++i) {
      const auto x = input(i);
      m.insert(m.end(), x.begin(), x.end());
    }
    Assignment w;
    w.set(in, sigpop::byte_bits(env.hf, m));
    return w;
  }
};

// Builds a lab system with MAKE, compiles it, proves and verifies REPS
// times and prints one record.
template <class P, class Make>
int measure_lab(const char *gadget, const std::string &what, size_t reps,
                bool report, Make make) {
  const bool mt = default_multithreaded();
  auto t0 = Clock::now();
  auto lab = make();
  using Lab = std::decay_t<decltype(*lab)>;
  const double build_ms = ms_since(t0);
  t0 = Clock::now();
  const auto compiled =
      compile(lab->sys, mac_profile<P>(std::string("gh-faest-lab-") + gadget));
  const double compile_ms = ms_since(t0), compile_gb = peak_gb();
  if (report) std::printf("%s\n", compiled->report().c_str());
  typename Lab::Sys::ProveOptions opts;
  opts.multithreaded = mt;
  SecureRandomEngine rng;
  std::vector<double> prove, verify;
  size_t bytes = 0;
  for (size_t rep = 0; rep <= reps; ++rep) {
    t0 = Clock::now();
    auto prover = compiled->prepare(lab->statement());
    const auto proof = prover.prove(lab->witness(), rng, opts);
    const double p_ms = ms_since(t0);
    t0 = Clock::now();
    auto verifier = compiled->prepare(lab->statement());
    const bool ok = verifier.verify(proof, nullptr, mt);
    const double v_ms = ms_since(t0);
    if (!ok) throw std::runtime_error("faest_lab: an honest proof rejected");
    bytes = proof.size();
    if (rep == 0 && reps > 0) continue;
    prove.push_back(p_ms);
    verify.push_back(v_ms);
  }
  std::printf(
      "GH_FAEST_LAB gadget=%s profile=%s %s proof=%zu prove_ms=%.1f "
      "verify_ms=%.1f build_ms=%.1f compile_ms=%.1f compile_gb=%.2f "
      "peak_gb=%.2f\n",
      gadget, P::kId, what.c_str(), bytes, sigpop::median(prove),
      sigpop::median(verify), build_ms, compile_ms, compile_gb, peak_gb());
  return 0;
}

int run_keccak(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  const size_t n = f.num("calls"), b = f.num("bytes"), reps = f.num("reps");
  const bool report = f.on("report");
  return param_sets::with_profile(profile, [&](auto p) {
    using P = decltype(p);
    return measure_lab<P>("keccak",
                          "calls=" + std::to_string(n) + " bytes=" +
                              std::to_string(b),
                          reps, report,
                          [&] { return std::make_unique<KeccakLab<P>>(n, b); });
  });
}

// One change to the verifier's trace that a sound system refuses.
struct Tamper {
  std::string name;
  std::function<void(host::Trace &)> apply;
};

std::vector<Tamper> tampers(const Params &p, const host::Trace &honest) {
  const size_t L = p.L();
  // The hidden leaf of vector 0, an opened leaf under an unmarked parent,
  // and an unmarked internal node under an unmarked parent.
  const size_t hidden = p.pos_in_tree(0, honest.delta[0]);
  size_t opened = 0, inner = 0;
  for (size_t n = 2 * L - 2; n >= L - 1; --n)
    if (!honest.mark[n] && !honest.mark[(n - 1) / 2]) opened = n;
  for (size_t n = L - 2; n > 0; --n)
    if (!honest.mark[n] && !honest.mark[(n - 1) / 2]) inner = n;
  std::vector<Tamper> out = {
      {"opened count + 1", [](host::Trace &t) { ++t.opened; }},
      {"opened count - 1", [](host::Trace &t) { --t.opened; }},
      {"an opened leaf marked",
       [opened](host::Trace &t) { t.mark[opened] = 1; }},
      {"the hidden leaf unmarked",
       [hidden](host::Trace &t) { t.mark[hidden] = 0; }},
      {"a hidden path's node unmarked",
       [hidden](host::Trace &t) { t.mark[(hidden - 1) / 2] = 0; }},
      {"an inner node's key", [inner](host::Trace &t) { t.key[inner][0] ^= 1; }},
      {"an opened leaf's key",
       [opened](host::Trace &t) { t.key[opened][15] ^= 0x80; }},
      {"an opened leaf's commitment",
       [opened, L](host::Trace &t) { t.com[opened - (L - 1)][3] ^= 4; }},
      {"the hidden leaf's commitment",
       [hidden, L](host::Trace &t) { t.com[hidden - (L - 1)][0] ^= 1; }},
      {"a witness row's bit of Q", [](host::Trace &t) { t.q[5][3] ^= 4; }},
      {"a mask row's bit of Q",
       [&p](host::Trace &t) { t.q[17][p.ell() / 8 + 1] ^= 2; }},
      {"a gate's label", [](host::Trace &t) { t.label[7][2] ^= 1; }},
      {"a gate's gamma", [](host::Trace &t) { t.gamma[9] ^= 1; }},
      {"D", [](host::Trace &t) { t.d[1].lo ^= 2; }},
      {"a VOLE-hash Horner value", [](host::Trace &t) { t.rows[3].lo ^= 1; }},
      {"a ZK-hash Horner value",
       [](host::Trace &t) { t.constraint[100].lo ^= 1; }},
      {"a~_0", [](host::Trace &t) { t.a0.hi ^= 1; }},
  };
  if (!p.em)
    out.push_back({"a leaf hash's quotient", [opened, L](host::Trace &t) {
                     t.quotient[opened - (L - 1)][0] ^= 1;
                   }});
  return out;
}

int run_tamper(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  const sigpop::Fixture fx = sigpop::Fixture::read(f.str("fixture"));
  const std::string name = f.str("set");
  const Params *set = nullptr;
  for (const Params *p : {&kEm128f, &k128f, &kEm128s, &k128s})
    if (name == p->name) set = p;
  if (set == nullptr) throw bench::UsageError("no set named " + name);
  const sigpop::Message mode = f.str("relation") == "hidden"
                                   ? sigpop::Message::kHidden
                                   : sigpop::Message::kPublic;
  const bool bound = f.on("bound"), equal = f.on("bound-equal");
  const bool mt = default_multithreaded();
  const host::Trace honest = host::trace(*set, fx.pk, fx.msg, fx.sig);
  if (!honest.ok()) throw std::runtime_error("the fixture does not verify");
  if (!sigpop::sbox_circuit_matches_aes())
    throw std::runtime_error("the S-box circuit is not the AES S-box");
  return param_sets::with_profile(profile, [&](auto pr) {
    using P = decltype(pr);
    using Sys = typename Pop<P>::Sys;
    const size_t max_bytes =
        f.num("max-bytes") == 0 ? fx.msg.size() : f.num("max-bytes");
    auto pop = std::make_unique<Pop<P>>(
        *set, mode, max_bytes,
        bound ? honest.opened - 1 : equal ? honest.opened : 0);
    const auto compiled = compile(
        pop->sys, mac_profile<P>(std::string("gh-faest-lab-") + set->name));
    typename Sys::ProveOptions opts;
    opts.multithreaded = mt;
    opts.require_satisfied = false;
    SecureRandomEngine rng;
    size_t failures = 0;
    auto accepted = [&](const host::Trace &t) {
      try {
        auto prep = compiled->prepare(pop->statement(fx.pk, fx.msg));
        const auto proof =
            prep.prove(pop->witness_of(t, fx.msg, fx.sig), rng, opts);
        return prep.verify(proof, nullptr, mt);
      } catch (const std::runtime_error &) {
        return false;
      }
    };
    const bool ok = accepted(honest);
    std::printf("GH_FAEST_TAMPER set=%s profile=%s case=\"the honest "
                "witness%s\" accepted=%d\n",
                set->name, P::kId,
                bound ? ", bound = opened - 1" : equal ? ", bound = opened" : "",
                ok);
    std::fflush(stdout);
    failures += ok == bound;
    for (const Tamper &tm : bound || equal || f.on("honest-only")
                                ? std::vector<Tamper>{}
                                : tampers(*set, honest)) {
      host::Trace t = honest;
      tm.apply(t);
      const bool got = accepted(t);
      std::printf("GH_FAEST_TAMPER set=%s profile=%s case=\"%s\" accepted=%d\n",
                  set->name, P::kId, tm.name.c_str(), got);
      std::fflush(stdout);
      failures += got;
    }
    std::printf("GH_FAEST_TAMPER set=%s %s\n", set->name,
                failures == 0 ? "PASS" : "FAIL");
    return failures == 0 ? 0 : 1;
  });
}

int run_aes(const bench::Flags &f) {
  const std::string profile = bench::apply_common_flags(f);
  const size_t K = f.num("keys"), B = f.num("blocks"), reps = f.num("reps");
  const bool report = f.on("report");
  const bool mt = default_multithreaded();
  return param_sets::with_profile(profile, [&](auto p) {
    using P = decltype(p);
    using Lab = AesLab<P>;
    auto t0 = Clock::now();
    auto lab = std::make_unique<Lab>(K, B);
    const double build_ms = ms_since(t0), build_gb = peak_gb();
    t0 = Clock::now();
    const auto compiled = compile(lab->sys, mac_profile<P>("gh-faest-lab-aes"));
    const double compile_ms = ms_since(t0), compile_gb = peak_gb();
    if (report) std::printf("%s\n", compiled->report().c_str());
    typename Lab::Sys::ProveOptions opts;
    opts.multithreaded = mt;
    SecureRandomEngine rng;
    std::vector<double> prove, verify;
    size_t bytes = 0;
    for (size_t rep = 0; rep <= reps; ++rep) {
      t0 = Clock::now();
      auto prover = compiled->prepare(lab->statement());
      const auto proof = prover.prove(lab->witness(), rng, opts);
      const double p_ms = ms_since(t0);
      t0 = Clock::now();
      auto verifier = compiled->prepare(lab->statement());
      const bool ok = verifier.verify(proof, nullptr, mt);
      const double v_ms = ms_since(t0);
      if (!ok) throw std::runtime_error("faest_lab: an honest proof rejected");
      bytes = proof.size();
      if (rep == 0 && reps > 0) continue;
      prove.push_back(p_ms);
      verify.push_back(v_ms);
    }
    std::printf(
        "GH_FAEST_LAB gadget=aes profile=%s keys=%zu blocks=%zu sboxes=%zu "
        "proof=%zu prove_ms=%.1f verify_ms=%.1f build_ms=%.1f compile_ms=%.1f "
        "build_gb=%.2f compile_gb=%.2f peak_gb=%.2f\n",
        P::kId, K, B, K * (40 + 160 * B), bytes, sigpop::median(prove),
        sigpop::median(verify), build_ms, compile_ms, build_gb, compile_gb,
        peak_gb());
    return 0;
  });
}

}  // namespace
}  // namespace proofs::gordiehowe::examples::faest

int main(int argc, char **argv) {
  using namespace proofs;
  namespace fl = gordiehowe::examples::faest;
  set_log_level(ERROR);
  return bench::run_commands(
      argc, argv, "Measurements of the FAEST proof of possession's gadgets.",
      {{"aes", "AES-128 under many private keys",
        [](bench::Flags &f) {
          bench::add_common_flags(f);
          f.flag("keys", "16", "the number of keys")
              .flag("blocks", "2", "the blocks per key")
              .flag("reps", "1", "the proofs to time, after one warm-up")
              .toggle("report", "print the compile report");
        },
        fl::run_aes},
       {"keccak", "SHAKE128 calls on private inputs",
        [](bench::Flags &f) {
          bench::add_common_flags(f);
          f.flag("calls", "16", "the number of calls")
              .flag("bytes", "37", "the bytes of each input")
              .flag("reps", "1", "the proofs to time, after one warm-up")
              .toggle("report", "print the compile report");
        },
        fl::run_keccak},
       {"tamper", "provers with one changed value of the verifier's trace",
        [](bench::Flags &f) {
          bench::add_common_flags(f);
          f.flag("fixture", "", "the fixture's file")
              .flag("set", "faest-em-128f", "the parameter set")
              .flag("relation", "public", "public or hidden")
              .flag("max-bytes", "0", "a hidden message's bound (default: "
                                      "the fixture's message length)")
              .toggle("honest-only", "prove the fixture alone")
              .toggle("bound", "the opening bound one below the fixture's "
                               "count, instead of the changed values")
              .toggle("bound-equal", "the opening bound at the fixture's "
                                     "count: the honest witness passes");
        },
        fl::run_tamper}});
}
