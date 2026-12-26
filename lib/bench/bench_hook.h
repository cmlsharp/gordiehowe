// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The bench hook: a GordieHowe example system as a report_bench worker
// (serve(), the protocol of bench/harness.h) or timed alone (run()). Each
// application's bench executable (lib/gordiehowe/examples/*_bench.cc)
// calls one of them from its serve or bench command, with the hook's
// options (add_hook_flags: --params, --commit, --report).
//
// Once per statement, outside every timer, the worker prints
//   GH_SETUP config=C profile=P R=R build=MS compile=MS prepare=MS setup=MS
//            runtime=compiled|loaded runtime_bytes=N seal=0|1
//            target=<domain>:N[f],...
// (build: the relation's graph; compile: its lowering and compile(), which
// the relation runs once as it is built; prepare: the statement's
// prepare, of which setup is the cached public computation, the ring's
// decode; runtime: whether the system was compiled or loaded from a
// runtime file (system.h's load), and runtime_bytes that file's size, 0
// without one; seal: whether the system's proofs end with the seal; target:
// the per-round target each domain was compiled at, in half bits (246:
// 2^-123), with an f where it is a published set's fallback; the split
// stages' compile line has seal and target too), then the system's protocol
// hash (its field profile's)
//   PQ_HASH {"config":C,"profile":P,"ring":R,"hash":{"name":"SHA-256",
//            "digest_bytes":32,"proof_salt_bytes":32,"leaf_salt_bytes":64,
//            "fs_stream_extra_bytes":206848}}
// and, with --params, one line per domain
//   PQ_PARAMS {json}
// with the domain's field, Ligero tableau and circuit sizes (DomainPlan,
// domain.h) and the hash record. run_bench.sh checks every PQ_HASH line
// against its profile before timing (benchmarks/hash_check.py).
// After GH_SETUP, one line names each domain's field (DomainProfile's
// field_name), in domain order:
//   GH_DOMAINS <domain>=<field> ...        e.g. GH_DOMAINS A=Fp128 H=GF(2^128)
// Under the per-chunk MAC ablation (CompileProfile::unsound_per_chunk_mac),
// one line per per-chunk MAC follows (print_per_chunk_macs):
//   GH_PER_CHUNK_MAC config=C profile=P mac=NAME H=D A=D w=W nch=N
//                    product=gkr
// Each "run" is one proof:
//   GH_RUN witness=MS assemble=MS late=MS bytes=N setup_p=MS setup_v=MS
//          verify_parse=MS <domain>_bytes=N ... [split]
// precedes the protocol's PQ_RESULT (PQ_WARMUP for a warm-up of the bench
// command, run below), and after it one line gives the
// proof's bytes by component (gordiehowe/proof_bytes.h, which lists its
// terms):
//   GH_PROOF_BYTES bytes=N seed=N late=N late_p<k>=N ... seal=N other=0
//                  <domain>_bytes=N <domain>_root=N ...
// (printed by the prover itself under the proof_bytes diagnostic switch,
// by the hook otherwise). witness is the witness generation from
// the instance: assemble, the private inputs' assignment from the
// example's instance (its witness() call), plus the phase-0 generators
// (ProveTimes::witness). late is the later phases' generators (LogUp values
// and MAC tags, ProveTimes::late), inside prove. The prover time P is
// witness + PQ_RESULT's commit + prove. Per-statement work counts in the
// prover's and the verifier's times: each proof forgets the statement's
// memoized public computations (forget_setup) and prepares the statement
// twice, once for the prover and once for the verifier (fresh_prepare).
// setup_p and setup_v are those prepares (ML-DSA's ExpandA, tr and
// pkDecode, a ring's decode). PQ_RESULT's commit is setup_p plus
// ProveTimes::commit (with phase 0's public computations, which the
// verifier computes inside verify), its prove is ProveTimes::prove (with
// the later phases' generators), and its verify is setup_v plus the
// verify() call. verify_parse is the verify() call's proof parsing (VerifyTimes::
// parse: the seed, the phase messages and every domain's section decoded),
// inside verify.
//
// The per-domain split (domain_split): a single-threaded proof's GH_RUN
// ends with, per domain in domain order and then once,
//   <domain>_prover=MS <domain>_verify=MS ... shared_prover=MS shared_verify=MS
// <domain>_prover is the domain's commitment and low-degree test plus its
// reductions and opening after the transcript fork
// (ProveTimes::domain_commit + domain_prove); <domain>_verify is its
// commitment receipt and low-degree test plus its work after the fork
// (VerifyTimes::domain). shared_prover and shared_verify are the rest of
// PQ_RESULT's commit + prove and verify, less verify_parse: the statement,
// pads, phase challenges and messages and the fork, the verifier's domain
// verifiers' construction, and the prepares (setup_p, setup_v). So the
// domains' terms, verify_parse and the shared term are the totals. A
// multi-threaded proof (GH_THREADS=multi) prints no split: the domains run
// concurrently on the pool, their wall times add up to more than the
// proof's, and no remainder is the shared work. RSA's GH_RSA_RUN, the
// post-quantum mDL's PQMDOC_RUN and the composite's GH_COMPOSITE_RUN time
// the prepares the same way (fresh_prepare) and carry the same split and
// GH_DOMAINS lines.
//
// The ring split: a ring's bench (Setup::ring_split set) prints after each
// GH_RUN line
//   GH_RING_SPLIT ring_p=MS message_p=MS proof_p=MS ring_v=MS message_v=MS
//                 proof_v=MS prover=MS verify=MS
// prover is P (witness + PQ_RESULT's commit + prove) and verify PQ_RESULT's
// verify; each is split into the work that depends on the ring's keys
// alone (ring_*: a statement that keeps the ring reuses it for every
// proof), the work that also reads the message (message_*: reused only by
// proofs of the same message) and the rest (proof_*), so ring + message +
// proof is the total. A public value's class follows its dependencies
// (ring < message < proof, the largest of its dependencies'): the
// statement is the ring's, and the application names the public values
// that read a message member (RingSplit::message: ML-DSA's mu) or a member
// that changes with every signature (RingSplit::proof: Falcon's challenge
// c, which hashes the signature's salt). Constants and public values that
// read no statement member are the relation's and count with the ring's;
// challenges and every private value count per proof. The ring's
// parts are the prepare (setup_p, setup_v: the statement's packing and
// codecs, which the message member's few bytes share, and its cached
// public computations, BasicPrepared::setup_node_ms), less any cached
// computation of another class, plus phase 0's uncached public
// computations of the ring's class (ProveTimes::public0, inside commit;
// VerifyTimes::public0, inside the verify() call); the message's parts are
// the cached and phase-0 computations of the message's class.

#ifndef PRIVACY_PROOFS_ZK_LIB_BENCH_BENCH_HOOK_H_
#define PRIVACY_PROOFS_ZK_LIB_BENCH_BENCH_HOOK_H_

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <filesystem>
#include <functional>
#include <memory>
#include <optional>
#include <regex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>


#include "bench/affinity.h"
#include "bench/cli.h"
#include "bench/harness.h"
#include "bench/hook_flags.h"
#include "bench/memory.h"
#include "bench/timing.h"
#include "params/param_sets.h"
#include "gordiehowe/system.h"
#include "merkle/merkle_commitment.h"
#include "random/transcript.h"
#include "random/secure_random_engine.h"
#include "util/optimization_options.h"

namespace proofs::gordiehowe::examples::bench_hook {

using bench::Clock;
using bench::ms_since;

// The implementation policy of every GordieHowe system: the optimized
// preset (the systems construct their Reed-Solomon factories and domains
// with OptimizationOptions::optimized()), as the PQ_OPTIMIZATIONS line and
// the PQ_PARAMS records state it.
inline constexpr OptimizationOptions kOptimizations =
    OptimizationOptions::optimized();

// The time (ms) the relation of the example system T took to lower and
// compile (RelationOf::compile_ms), inside its construction.
template <class T>
double relation_compile_ms(const T &t) {
  return t.rel.template typed<typename T::Sys>().compile_ms();
}

// A ring's public values that read a message member (MESSAGE) or a
// statement member that changes with every signature (PROOF), by node
// name: the roots of the ring split's classes (see the header).
struct RingSplit {
  std::vector<std::string> message, proof;
};

// The per-statement figures the worker reports once.
struct Setup {
  const char *config = "";
  const char *profile = "";
  size_t ring = 0;
  double build = 0, compile = 0;
  // Where the split stages' load starts: after the example (the signature,
  // keys or credential to prove) is prepared, before the first step of the
  // system's construction. Every WITH_SYSTEM of split_commands sets it.
  Clock::time_point load_start{};
  // Set for a ring: each run prints its GH_RING_SPLIT line.
  std::optional<RingSplit> ring_split;
};

// A JSON object of numbers, strings, booleans and nested objects, keys in
// insertion order. Every string here is an identifier, a commit, a profile
// name or a fixed reason, so nothing needs escaping.
class Obj {
 public:
  Obj &num(const char *k, uint64_t v) { return raw(k, std::to_string(v)); }
  // A number of bits in steps of 1/2 (108, 113.5).
  Obj &bits(const char *k, double v) {
    char buf[32];
    std::snprintf(buf, sizeof(buf), "%g", v);
    return raw(k, buf);
  }
  Obj &str(const char *k, const std::string &v) {
    return raw(k, "\"" + v + "\"");
  }
  Obj &boolean(const char *k, bool v) { return raw(k, v ? "true" : "false"); }
  Obj &null(const char *k) { return raw(k, "null"); }
  Obj &obj(const char *k, const Obj &v) { return raw(k, v.dump()); }
  // An array of objects.
  Obj &objs(const char *k, const std::vector<Obj> &v) {
    std::string a = "[";
    for (size_t i = 0; i < v.size(); ++i) a += (i ? "," : "") + v[i].dump();
    return raw(k, a + "]");
  }
  std::string dump() const { return "{" + body_ + "}"; }

 private:
  Obj &raw(const char *k, const std::string &v) {
    body_ += (body_.empty() ? "\"" : ",\"") + std::string(k) + "\":" + v;
    return *this;
  }
  std::string body_;
};

// The protocol hash HASH as a run records it: its name, digest bytes, the
// proof's salt (its seed, random/transcript.h), each Merkle leaf's salt
// (merkle/merkle_commitment.h) and the stream bytes e a challenge point may
// read beyond the first k (kFSStreamExtraBytes, random/transcript.h).
// LEAF_SALT_BYTES is the commitments' salt length (DomainPlan::
// leaf_salt_bytes), two digests by default.
template <class Hash>
Obj hash_record(size_t leaf_salt_bytes = BasicMerkleNonce<Hash>::kLength) {
  Obj h;
  h.str("name", Hash::kName)
      .num("digest_bytes", Hash::kDigestSize)
      .num("proof_salt_bytes", BasicProofSeed<Hash>::kLength)
      .num("leaf_salt_bytes", leaf_salt_bytes)
      .num("fs_stream_extra_bytes", kFSStreamExtraBytes);
  return h;
}

// The PQ_HASH line of the system CONFIG (ring size RING, 0 outside a ring)
// in the field profile PROFILE, whose protocol hash is HASH.
template <class Hash>
void print_hash(const std::string &config, const char *profile,
                size_t ring = 0,
                size_t leaf_salt_bytes = BasicMerkleNonce<Hash>::kLength) {
  Obj e;
  e.str("config", config)
      .str("profile", profile)
      .num("ring", ring)
      .obj("hash", hash_record<Hash>(leaf_salt_bytes));
  std::printf("PQ_HASH %s\n", e.dump().c_str());
  std::fflush(stdout);
}

// One domain's PQ_PARAMS entry, with the fields a DomainPlan carries.
// The schema's transcript, mac, application and skip objects are null, with
// their reasons. The options object records kOptimizations and the
// extension packing the records have always named, "both".
// SYSTEM_REACH_HALF is the least of the domains' reach_half (report only:
// the highest per-round target the system reaches under its policy).
inline std::string params_entry(const DomainPlan &p, const std::string &half,
                                const Setup &su, const Obj &hash,
                                const Options &opts,
                                size_t system_reach_half = 0) {
  const OptimizationOptions o = kOptimizations;
  Obj options, field, ligero, circuit, half_params, reasons, e;
  options.str("preset", o.preset_name())
      .boolean("unit_coefficients", o.unit_coefficients)
      .boolean("subfield_encoding", o.subfield_encoding)
      .boolean("native_ntt", o.native_ntt);
  if (p.characteristic != 0) {
    field.str("name", "GF(" + std::to_string(p.characteristic) + "^" +
                          std::to_string(p.protocol_degree) + ")")
        .num("characteristic", p.characteristic)
        .num("degree", p.protocol_degree);
  } else {
    field.null("name").null("characteristic").null("degree");
    reasons.str("half_params.field", "the field has no protocol field id");
  }
  field.num("bytes", p.field_bytes)
      .num("packing_degree", p.field_degree)
      .num("s0", p.s0);
  ligero.num("rate", p.rate)
      .num("block", p.k)
      .num("k", p.k)
      .num("block_enc", p.block_enc)
      .num("N", p.N)
      .num("nreq", p.t)
      .num("t", p.t)
      .num("r", p.r)
      .num("nrow", p.nrow)
      .num("nw", p.nw)
      .num("nq", p.nq)
      .boolean("list_radius", p.list_radius)
      .str("masking",
           p.polynomial ? "polynomial" : p.split ? "split" : "standard")
      .num("ldt_reps", p.ldt_reps)
      .bits("target", p.target)
      .boolean("target_fallback", p.target_fallback)
      .num("target_num", p.target_num)
      .num("A", p.agreement)
      .num("exceptions", p.exceptions);
  // The polynomial opening test: the batching degree, the bound on the
  // systems of capacity at least the cutoff A, and the rounds' bits.
  // Under the evaluation test (evaluation_test true) no bound on the
  // systems enters (systems 0), batching_bits is the rank term alone and
  // constraint_bits is the round of gamma and alphal, 2 / |K|.
  if (p.polynomial)
    ligero.num("s", p.batch_degree)
        .num("systems", p.systems)
        .boolean("evaluation_test", p.evaluation)
        .num("eval_rounds", p.eval_rounds)
        .num("eval_cube", p.evaluation ? p.k - p.t : 0)
        .boolean("eval_first_restricted", p.eval_first_restricted)
        .bits("batching_bits", p.commit_bits)
        .bits("constraint_bits", p.test_bits)
        .bits("column_bits", p.column_bits)
        .num("column_grind_bits", p.column_grind_bits);
  // The evaluation test's rounds between the batching and the columns,
  // each a verifier message of its own: beta with alphal (2 / |K|), rho
  // (1 / |K|), the first sumcheck round (2 / (|K| - 1) when
  // eval_first_restricted, else 2 / |K|; constraint_bits) and the other
  // eval_rounds - 1 rounds (2 / |K| each).
  if (p.polynomial && p.evaluation) {
    const double lq = p.eval_first_restricted
                          ? p.test_bits + 1 +
                                std::log2(1 + std::exp2(-(p.test_bits + 1)))
                          : p.test_bits + 1;
    ligero.bits("beta_alphal_bits", lq - 1)
        .bits("rho_bits", lq)
        .bits("first_round_bits", p.test_bits)
        .bits("sumcheck_round_bits", lq - 1);
  }
  circuit.num("ninputs", p.ninputs)
      .num("npub_in", p.npub)
      .num("committed", p.ninputs - p.npub)
      .num("layers", p.layers)
      .num("wires", p.wires)
      .num("nterms", p.quad_terms)
      .num("nquadratic", p.quad_triples)
      .num("batches", p.batches.size());
  half_params.obj("field", field).obj("ligero", ligero).obj("circuit", circuit);
  // The V2 parameters' front end: the domain's own rounds besides the
  // opening test's (DomainPlan::own_rounds), COUNT rounds of error NUM /
  // |K| + NONZERO / (|K| - 1) each. The published parameters' records have
  // no such object.
  if (p.single_hand || p.product_free) {
    std::vector<Obj> rounds;
    for (const auto &r : p.own_rounds) {
      Obj o;
      o.str("name", r.name)
          .num("count", r.count)
          .num("num", r.num)
          .num("nonzero", r.nonzero)
          .num("grind", r.grind);
      rounds.push_back(o);
    }
    // The round target's record (DomainPlan::round_target_num): the
    // target's numerator over |K| (0: none); round_target, the target as
    // an exact number (half_bits: the rung 2^-(half_bits / 2) when num is
    // 0; else num / den, den in decimal, the last rung) with the numerator
    // it allows a round over |K| (over_field) and over |K| - 1
    // (over_nonzero); each bounded challenge with
    // its phase and numerator, each MAC keyed
    // in the domain with its key form, and each batch's degree, skip width,
    // zerocheck variables and point form.
    std::vector<Obj> challenges, macs, batches;
    for (const auto &c : p.challenges) {
      Obj o;
      o.str("label", c.label)
          .num("phase", c.phase)
          .num("num", c.num)
          .num("excluded", c.excluded);
      challenges.push_back(o);
    }
    for (const auto &m : p.mac_keys) {
      Obj o;
      o.str("name", m.name)
          .num("nch", m.nch)
          .boolean("independent_keys", m.independent);
      macs.push_back(o);
    }
    for (const auto &b : p.batches) {
      Obj o;
      o.str("name", b.name)
          .num("degree", b.degree)
          .num("width", b.width)
          .num("rounds", b.rounds)
          .num("parts", b.parts.size())
          .num("bit_phase", b.bit_phase)
          .boolean("linear_terminal", b.linear_terminal)
          .boolean("coordinate_points", b.coordinate_points)
          .boolean("selector_free", b.selector_free);
      batches.push_back(o);
    }
    // The evaluation test's rounds between the batching and the columns
    // (DomainPlan::opening_rounds), in the own rounds' form; none under
    // another opening test.
    std::vector<Obj> opening;
    for (const auto &r : p.opening_rounds) {
      Obj o;
      o.str("name", r.name)
          .num("count", r.count)
          .num("num", r.num)
          .num("nonzero", r.nonzero);
      opening.push_back(o);
    }
    Obj fe;
    fe.boolean("single_hand", p.single_hand)
        .boolean("product_free", p.product_free)
        .boolean("frobenius", p.frobenius)
        .objs("own_rounds", rounds)
        .objs("opening_rounds", opening)
        .obj("policy", Obj().num("min_skip_width", p.min_skip_width))
        .obj("reachable", Obj()
                              .num("half_bits", p.reach_half)
                              .num("num", p.reach_num)
                              .str("round", p.reach_round)
                              .boolean("restricted", p.reach_restricted)
                              .num("system_half_bits", system_reach_half))
        .num("round_target_num", p.round_target_num)
        .obj("round_target",
             Obj()
                 .num("half_bits", p.round_target_half)
                 .num("num", p.round_target_set_num)
                 .str("den", p.round_target_den)
                 .num("over_field", p.round_target_num)
                 .num("over_nonzero", p.round_target_nonzero))
        .objs("challenges", challenges)
        .objs("macs", macs)
        .objs("batches", batches);
    // The link in the exponent, on the domains that are a side of one
    // (DomainPlan::link).
    if (p.link.odd || p.link.binary)
      fe.obj("link",
             Obj()
                 .str("role", p.link.odd ? "odd" : "binary")
                 .boolean("exact", p.link.exact)
                 .num("shared_bits", p.link.shared)
                 .num("trees", p.link.trees)
                 .num("mask_bits", p.link.mask_bits)
                 .num("quotient_bits", p.link.qbits)
                 .num("circuit_inputs", p.link.circuit_inputs)
                 .num("circuit_public", p.link.circuit_public)
                 .num("circuit_layers", p.link.layers)
                 .num("circuit_rounds", p.link.rounds)
                 .num("circuit_pads", p.link.pads)
                 .num("circuit_messages", p.link.messages)
                 .num("circuit_terms", p.link.terms));
    half_params.obj("front_end", fe);
  }
  if (opts.commit.empty()) reasons.str("commit", "PQ_COMMIT unset");
  for (const char *k : {"transcript", "mac", "application", "skip"})
    reasons.str(k, "not dumped by the GordieHowe bench hook");
  if (!opts.commit.empty())
    e.str("commit", opts.commit);
  else
    e.null("commit");
  e.str("construction", "gordiehowe")
      .str("profile", su.profile)
      .str("profile_name", param_sets::profile_name(su.profile))
      .str("config", su.config)
      .str("half", half)
      .num("ring", su.ring)
      .obj("hash", hash)
      .obj("options", options)
      .obj("half_params", half_params)
      .null("transcript")
      .null("mac")
      .null("application")
      .null("skip")
      .obj("null_reasons", reasons);
  return e.dump();
}

// " <domain>=<field>" per domain of the compiled system CS, in domain
// order: the GH_DOMAINS fields (see the header).
template <class C>
std::string domain_fields(const C &cs) {
  std::string out;
  for (size_t d = 0; d < cs.num_domains(); ++d)
    out += " " + cs.domain(d).name + "=" + cs.domain(d).field_name();
  return out;
}

// The per-domain split of one single-threaded proof of CS (see the header):
// " <domain>_prover=MS <domain>_verify=MS" per domain, then
// " shared_prover=MS shared_verify=MS", the remainders of the bench's
// reported prover time PROVER (commit + prove) and verifier time VERIFY,
// the latter less the proof parsing (VerifyTimes::parse, its own
// verify_parse term).
template <class C>
std::string domain_split(const C &cs, const ProveTimes &pt,
                         const VerifyTimes &vt, double prover,
                         double verify) {
  std::string out;
  char buf[160];
  double dp = 0, dv = 0;
  for (size_t d = 0; d < cs.num_domains(); ++d) {
    const double p = pt.domain_commit.at(d) + pt.domain_prove.at(d);
    const double v = vt.domain.at(d);
    const std::string &nm = cs.domain(d).name;
    std::snprintf(buf, sizeof(buf), " %s_prover=%.3f %s_verify=%.3f",
                  nm.c_str(), p, nm.c_str(), v);
    out += buf;
    dp += p;
    dv += v;
  }
  std::snprintf(buf, sizeof(buf), " shared_prover=%.3f shared_verify=%.3f",
                prover - dp, verify - dv - vt.parse);
  return out + buf;
}

// The GH_PER_CHUNK_MAC line (see the header) of each per-chunk MAC in the
// compile report REPORT of the system CONFIG in profile PROFILE: its
// binary and odd domains, the chunk width w and the chunk count nch, from
// the MAC's report line (compiler/mac.h's per_chunk_mac). The odd domain's
// emulated GF(2^w) product, like the binary domain's field product, is a
// constraint of the domain's GKR circuit (product=gkr): per_chunk_mac
// declares both through gkr(). Prints nothing for a system without one.
inline void print_per_chunk_macs(const std::string &report,
                                 const std::string &config,
                                 const std::string &profile) {
  static const std::regex mac(
      R"(MAC (\S+) \(per-chunk ablation[^)]*\): .*; H = ([^,]+), A = ([^,]+), )"
      R"(w = (\d+), nch = (\d+);)");
  std::istringstream in(report);
  std::string line;
  std::smatch m;
  while (std::getline(in, line)) {
    if (line.find("per-chunk ablation") == std::string::npos) continue;
    if (!std::regex_search(line, m, mac)) continue;
    std::printf("GH_PER_CHUNK_MAC config=%s profile=%s mac=%s H=%s A=%s "
                "w=%s nch=%s product=gkr\n",
                config.c_str(), profile.c_str(), m[1].str().c_str(),
                m[2].str().c_str(), m[3].str().c_str(), m[4].str().c_str(),
                m[5].str().c_str());
  }
  std::fflush(stdout);
}

// One line per batch of every domain of CS, with the batch's shape and the
// soundness error of its masked zerocheck (the plan's per-batch masked-IP
// error):
//   GH_BATCH config=C domain=D batch=NAME degree=D arity=K instances=N
//            width=W rounds=M sum_num=X sum_bits=B worst_num=Y worst_bits=B'
//            field_bits=F
// sum_num/|K| = (M (D + 2) + D (W - 1) + 1)/|K| is the batch's summed
// error: M/|K| for the eq point, D (W - 1)/|K| for the skip polynomial,
// (D + 1)/|K| per round and 1/|K| for the terminal combination u.
// worst_num/|K| is its largest single term, max(M, D (W - 1), D + 1); the
// bits are -log2 of each. Width 1 (no skip) has no skip term.
template <class S>
void print_batches(const BasicCompiledSystem<S> &cs, const Setup &su) {
  for (size_t d = 0; d < cs.num_domains(); ++d) {
    const DomainPlan p = cs.compiled_domain(d).plan();
    const double fbits =
        p.characteristic > 1
            ? double(p.protocol_degree) * std::log2(double(p.characteristic))
            : double(8 * p.field_bytes);
    for (const auto &b : p.batches) {
      const uint64_t D = b.degree, M = b.rounds, W = b.width;
      const uint64_t sum = M * (D + 2) + D * (W - 1) + 1;
      const uint64_t worst = std::max({M, D * (W - 1), D + 1});
      std::printf("GH_BATCH config=%s domain=%s batch=%s degree=%llu "
                  "arity=%zu instances=%zu width=%llu rounds=%llu "
                  "sum_num=%llu sum_bits=%.3f worst_num=%llu "
                  "worst_bits=%.3f field_bits=%.0f\n",
                  su.config, cs.domain(d).name.c_str(), b.name.c_str(),
                  (unsigned long long)D, b.arity, b.instances,
                  (unsigned long long)W, (unsigned long long)M,
                  (unsigned long long)sum, fbits - std::log2(double(sum)),
                  (unsigned long long)worst, fbits - std::log2(double(worst)),
                  fbits);
    }
  }
}

// The compiled system's seal and each domain's per-round target, as
// GH_SETUP and the split compile line print them.
template <class S>
std::string strength(const BasicCompiledSystem<S> &cs) {
  std::string out = std::string(" seal=") + (cs.sealed() ? "1" : "0") +
                    " target=";
  for (size_t d = 0; d < cs.num_domains(); ++d) {
    const DomainPlan p = cs.compiled_domain(d).plan();
    char buf[32];
    std::snprintf(buf, sizeof(buf), "%g", 2 * p.target);
    out += (d ? "," : "") + cs.domain(d).name + ":" + buf +
           (p.target_fallback ? "f" : "");
  }
  return out;
}

// Refuses the compiled system CS at a V2 set (the profile id PROFILE)
// without that set's seal or label: its records would name parameters it does
// not have. --unsealed-ablation names it a measurement.
template <class S>
void require_set(const BasicCompiledSystem<S> &cs, const std::string &profile) {
  if (bench::unsealed_ablation()) return;
  auto check_set = [&]<class P>(P) {
    if (profile != P::kId || (cs.sealed() && cs.param_set() == P::kDigestLabel))
      return;
    throw bench::UsageError(
        "the system '" + cs.profile_name() + "' at " + profile +
        " has " + (cs.sealed() ? "the" : "no") + " seal and the label '" +
        cs.param_set() + "': it is not the set's (compile it with "
        "mac_profile, or name the measurement with --unsealed-ablation)");
  };
  check_set(param_sets::V2Params{});
  check_set(param_sets::V2QParams{});
}

template <class S>
void print_params(const BasicCompiledSystem<S> &cs, const Setup &su,
                  const Options &opts, double prepare, double setup) {
  require_set(cs, su.profile);
  // Whether the system was compiled or loaded from a runtime file, and
  // that file's size (0 without one).
  std::printf("GH_SETUP config=%s profile=%s R=%zu build=%.3f compile=%.3f "
              "prepare=%.3f setup=%.3f runtime=%s runtime_bytes=%zu%s\n",
              su.config, su.profile, su.ring, su.build, su.compile, prepare,
              setup, cs.loaded() ? "loaded" : "compiled", cs.runtime_bytes(),
              strength(cs).c_str());
  if (opts.report) std::printf("%s\n", cs.report().c_str());
  // Measurement: under GH_V2_LAYERS, one GH_V2_LAYER line per layer of
  // each domain's single-hand GKR (v2_record.h): its rounds, wires,
  // outputs, terms, assertion terms, the gates with an assertion term and
  // the most assertion terms on one gate; and one GH_V2_BATCH line per
  // batch: its shape, its pads' places and its relation's monomials at
  // gamma = 1 (c* a coefficient other than 1 and -1).
  if (const char *e = std::getenv("GH_V2_LAYERS"); e != nullptr && *e != 0)
    for (size_t d = 0; d < cs.num_domains(); ++d) {
      const V2DomainRecord r = cs.compiled_domain(d).v2_record();
      std::printf("GH_V2_GKR config=%s profile=%s domain=%s single_hand=%d "
                  "layers=%zu\n",
                  su.config, su.profile, cs.domain(d).name.c_str(),
                  int(r.single.on), r.single.layers.size());
      for (const auto &b : r.batches) {
        std::string q;
        for (const auto &[cls, ops] : b.monomials) {
          q += cls == 1 ? "+" : cls == -1 ? "-" : "+c*";
          for (size_t i = 0; i < ops.size(); ++i)
            q += (i ? "*x" : "x") + std::to_string(ops[i]);
        }
        std::printf("GH_V2_BATCH config=%s profile=%s domain=%s batch=%s "
                    "operands=%zu degree=%zu rounds=%zu width=%zu parts=%zu "
                    "bit_phase_rounds=%zu linear_terminal=%d pads=%zu "
                    "pad_input=%zu skip_pads=%zu terminal_pad=%zu d_pad=%zu "
                    "top_pad=%zu top_pads=%zu selector_free=%d "
                    "linear_monomial=%d quadratic_monomial=%d "
                    "relation=%s\n",
                    su.config, su.profile, cs.domain(d).name.c_str(),
                    b.name.c_str(), b.operands, b.degree, b.rounds, b.width,
                    b.parts, b.bit_phase_rounds, int(b.linear_terminal),
                    b.pads, b.pad_input, b.skip_pads, b.terminal_pad, b.d_pad,
                    b.top_pad, b.top_pads, int(b.selector_free),
                    int(b.linear_monomial),
                    int(b.quadratic_monomial), q.c_str());
      }
      for (size_t ly = 0; ly < r.single.layers.size(); ++ly) {
        const auto &l = r.single.layers[ly];
        std::printf("GH_V2_LAYER config=%s profile=%s domain=%s layer=%zu "
                    "logw=%zu wires=%zu outputs=%zu terms=%zu assertions=%zu "
                    "assertion_gates=%zu max_gate_assertions=%zu\n",
                    su.config, su.profile, cs.domain(d).name.c_str(), ly,
                    l.logw, l.wires, l.outputs, l.terms, l.assertions,
                    l.assertion_gates, l.max_gate_assertions);
      }
    }
  std::printf("GH_DOMAINS%s\n", domain_fields(cs).c_str());
  print_per_chunk_macs(cs.report(), su.config, su.profile);
  // Every domain of a system has its profile's salt length.
  print_hash<typename S::Hash>(
      su.config, su.profile, su.ring,
      cs.num_domains() > 0 ? cs.compiled_domain(0).plan().leaf_salt_bytes
                           : BasicMerkleNonce<typename S::Hash>::kLength);
  if (opts.params) {
    // Report only: the highest per-round target every domain reaches under
    // its strengthening policy.
    size_t system_reach = 0;
    for (size_t d = 0; d < cs.num_domains(); ++d) {
      const size_t h = cs.compiled_domain(d).plan().reach_half;
      if (h != 0 && (system_reach == 0 || h < system_reach)) system_reach = h;
    }
    for (size_t d = 0; d < cs.num_domains(); ++d) {
      const auto plan = cs.compiled_domain(d).plan();
      const std::string entry =
          params_entry(plan, cs.domain(d).name, su,
                       hash_record<typename S::Hash>(plan.leaf_salt_bytes),
                       opts, system_reach);
      std::printf("PQ_PARAMS %s\n", entry.c_str());
    }
    print_batches(cs, su);
  }
  std::fflush(stdout);
}

// ------------------------------------------------- threading modes --
//
// The standalone benches (RSA, the post-quantum mDL, the composite) measure
// GordieHowe in both modes of the threading knob (threads.h):
// single-threaded, pinned to --cpu, and, when --par-cpus lists a core set
// (run_bench.sh --par-cores), multi-threaded, pinned to that set. Each
// round proves once per mode, both from the bench's SecureRandomEngine
// (OpenSSL's CSPRNG).

struct Mode {
  bool multi = false;
  std::vector<int> cpus;  // empty: no pinning
  const char *name() const { return multi ? "multi" : "single"; }
};

inline void add_mode_flags(bench::Flags &f) {
  f.flag("cpu", "", "pin the single-threaded proofs to this core")
      .flag("par-cpus", "", "also prove multi-threaded, pinned to these "
                            "cores (a-b or a,b,...)");
}
// The modes of this bench: single, then multi when --par-cpus is given.
inline std::vector<Mode> modes(const bench::Flags &f) {
  std::vector<Mode> out(1);
  out[0].cpus = bench::parse_cpus(f.str("cpu"));
  if (f.given("par-cpus"))
    out.push_back(Mode{true, bench::parse_cpus(f.str("par-cpus"))});
  return out;
}

// Pins the calling thread to MODE's cores (the pool's workers, created per
// proof, inherit them).
inline void enter(const Mode &mode) { bench::pin_self(mode.cpus); }

// STATEMENT prepared afresh on the compiled system CS, as every bench
// prepares it once for the prover and once for the verifier of each proof:
// CS forgets its memoized public computations (forget_setup), so the
// prepare runs the statement's setup again. MS is the prepare's time; the
// forgetting is outside it. Every Prepared of CS made earlier is invalid
// afterwards.
template <class C, class A>
auto fresh_prepare(const C &cs, const A &statement, double &ms) {
  cs.forget_setup();
  const auto t0 = Clock::now();
  auto prep = cs.prepare(statement);
  ms = ms_since(t0);
  return prep;
}

// The ring split's class of each node of CS under SPLIT (see the header):
// 0 ring, 1 message, 2 proof. Throws when a named root is not a node.
enum RingClass : uint8_t { kPerRing = 0, kPerMessage = 1, kPerProof = 2 };
template <class C>
std::vector<uint8_t> ring_classes(const C &cs, const RingSplit &split) {
  const auto &N = cs.nodes();
  // 3: no statement dependency yet.
  constexpr uint8_t kNone = 3;
  std::vector<uint8_t> cls(N.size(), kNone);
  auto named = [](const std::vector<std::string> &names,
                  const std::string &n) {
    return std::find(names.begin(), names.end(), n) != names.end();
  };
  for (const auto &list : {split.message, split.proof})
    for (const auto &nm : list)
      if (std::none_of(N.begin(), N.end(),
                       [&](const Node &n) { return n.name == nm; }))
        throw std::runtime_error("ring split: no node named " + nm);
  // A node's dependencies precede it, except across the pads compile()
  // allocates; iterate to the fixed point.
  for (bool changed = true; changed;) {
    changed = false;
    for (size_t id = 0; id < N.size(); ++id) {
      const Node &n = N[id];
      uint8_t c = kNone;
      if (n.kind == Kind::kPublicInput) {
        c = kPerRing;
      } else if (n.kind == Kind::kConstant ||
                 n.kind == Kind::kPublicCompute) {
        for (size_t d : n.deps)
          if (cls[d] != kNone) c = c == kNone ? cls[d] : std::max(c, cls[d]);
      } else {
        c = kPerProof;
      }
      if (named(split.message, n.name)) c = c == kPerProof ? c : kPerMessage;
      if (named(split.proof, n.name)) c = kPerProof;
      if (c != cls[id]) {
        cls[id] = c;
        changed = true;
      }
    }
  }
  // A constant or public value that reads no statement member is the
  // relation's: every proof on the ring reuses it.
  for (auto &c : cls)
    if (c == kNone) c = kPerRing;
  return cls;
}

// One party's ring split: (ring, message) of PREPARE (its prepare's time),
// its cached computations SETUP and its phase-0 computations PUBLIC0.
inline std::pair<double, double> ring_parts(
    const std::vector<uint8_t> &cls, double prepare,
    const std::vector<std::pair<size_t, double>> &setup,
    const std::vector<std::pair<size_t, double>> &public0) {
  double ring = prepare, message = 0;
  for (const auto &[id, ms] : setup) {
    if (cls[id] == kPerRing) continue;
    ring -= ms;
    if (cls[id] == kPerMessage) message += ms;
  }
  for (const auto &[id, ms] : public0) {
    if (cls[id] == kPerRing) ring += ms;
    if (cls[id] == kPerMessage) message += ms;
  }
  return {ring, message};
}

// One proof of WITNESS() on CS with its own prepares, its GH_RUN line
// printed (see the header), and with SPLIT its GH_RING_SPLIT line.
template <class S, class Witness>
bench::RunResult prove_once(const BasicCompiledSystem<S> &cs,
                            const BasicAssignment<S> &statement,
                            Witness &witness, SecureRandomEngine &rng,
                            const RingSplit *split = nullptr) {
  const auto ta = Clock::now();
  const auto w = witness();
  const double assemble = ms_since(ta);
  ProveTimes pt;
  VerifyTimes vt;
  std::vector<size_t> sections;
  BasicProveOptions<S> opt;
  opt.times = &pt;
  opt.domain_bytes = &sections;
  ProofBytes parts;
  opt.proof_bytes = &parts;
  bench::RunResult r;
  double setup_p = 0, setup_v = 0;
  std::vector<std::pair<size_t, double>> nodes_p, nodes_v;
  std::vector<uint8_t> proof;
  {
    const auto prep = fresh_prepare(cs, statement, setup_p);
    nodes_p = prep.setup_node_ms();
    proof = prep.prove(w, rng, opt);
  }
  {
    const auto prep = fresh_prepare(cs, statement, setup_v);
    nodes_v = prep.setup_node_ms();
    const auto t0 = Clock::now();
    r.ok = prep.verify(proof, &vt, opt.multithreaded);
    r.verify_ms = setup_v + ms_since(t0);
  }
  r.commit_ms = setup_p + pt.commit;
  r.prove_ms = pt.prove;
  r.proof_bytes = proof.size();
  std::printf("GH_RUN witness=%.3f assemble=%.3f late=%.3f bytes=%zu "
              "setup_p=%.3f setup_v=%.3f verify_parse=%.3f",
              assemble + pt.witness, assemble, pt.late, proof.size(),
              setup_p, setup_v, vt.parse);
  for (size_t d = 0; d < sections.size(); ++d)
    std::printf(" %s_bytes=%zu", cs.domain(d).name.c_str(), sections[d]);
  if (!opt.multithreaded)
    std::printf("%s", domain_split(cs, pt, vt, r.commit_ms + r.prove_ms,
                                   r.verify_ms)
                          .c_str());
  std::printf("\n");
  // Under the proof_bytes switch the prover has printed the line.
  if (!diagnostics::options().proof_bytes)
    std::printf("%s\n", parts.line().c_str());
  if (split != nullptr) {
    const auto cls = ring_classes(cs, *split);
    const double prover = assemble + pt.witness + r.commit_ms + r.prove_ms;
    const auto [ring_p, message_p] =
        ring_parts(cls, setup_p, nodes_p, pt.public0);
    const auto [ring_v, message_v] =
        ring_parts(cls, setup_v, nodes_v, vt.public0);
    std::printf("GH_RING_SPLIT ring_p=%.3f message_p=%.3f proof_p=%.3f "
                "ring_v=%.3f message_v=%.3f proof_v=%.3f prover=%.3f "
                "verify=%.3f\n",
                ring_p, message_p, prover - ring_p - message_p, ring_v,
                message_v, r.verify_ms - ring_v - message_v, prover,
                r.verify_ms);
  }
  return r;
}

// Prepares STATEMENT on CS once for GH_SETUP and serves one proof of
// WITNESS() per "run" (the worker protocol, bench/harness.h).
template <class S, class Witness>
void serve(const BasicCompiledSystem<S> &cs,
           const BasicAssignment<S> &statement, Witness witness,
           const Setup &su, const Options &opts) {
  {
    const auto t0 = Clock::now();
    const auto prep = cs.prepare(statement);
    const double prepare = ms_since(t0);
    print_params(cs, su, opts, prepare, prep.setup_ms());
  }
  cs.prepare_prover();
  SecureRandomEngine rng;
  const RingSplit *split = su.ring_split ? &*su.ring_split : nullptr;
  bench::serve(kOptimizations, [&]() {
    return prove_once(cs, statement, witness, rng, split);
  });
}

// The same records without report_bench: GH_SETUP, then WARMUPS proofs
// and REPS proofs, each printing its GH_RUN line. A warm-up then prints a
// PQ_WARMUP line, a measured proof a PQ_RESULT line, both with the
// PQ_RESULT fields; the first PQ_WARMUP is the cold first proof (the
// prover's scratch keeps its buffers from the second proof on). Returns
// whether every proof verified.
template <class S, class Witness>
bool run(const BasicCompiledSystem<S> &cs,
         const BasicAssignment<S> &statement, Witness witness,
         const Setup &su, const Options &opts, size_t warmups, size_t reps) {
  {
    const auto t0 = Clock::now();
    const auto prep = cs.prepare(statement);
    const double prepare = ms_since(t0);
    print_params(cs, su, opts, prepare, prep.setup_ms());
  }
  cs.prepare_prover();
  SecureRandomEngine rng;
  const RingSplit *split = su.ring_split ? &*su.ring_split : nullptr;
  bool ok = true;
  for (size_t i = 0; i < warmups + reps; ++i) {
    const bench::RunResult r =
        prove_once(cs, statement, witness, rng, split);
    std::printf("%s %.17g %.17g %.17g %zu %d\n",
                i < warmups ? "PQ_WARMUP" : "PQ_RESULT", r.commit_ms,
                r.prove_ms, r.verify_ms, r.proof_bytes, r.ok);
    std::fflush(stdout);
    ok = ok && r.ok;
  }
  return ok;
}

// The serve and bench commands of an application. WITH_SYSTEM(p, fn)
// builds the application's system in the profile p (a profile struct, as
// param_sets::with_profile passes it) and calls fn(compiled, statement,
// witness, setup).
template <class WithSystem>
int serve_command(const bench::Flags &f, WithSystem with_system) {
  const std::string profile = bench::apply_common_flags(f);
  const Options opts = hook_options(f);
  param_sets::with_profile(profile, [&](auto p) {
    with_system(p, [&](const auto &c, const auto &statement, auto witness,
                       const Setup &su) {
      serve(c, statement, witness, su, opts);
    });
  });
  return 0;
}
template <class WithSystem>
int bench_command(const bench::Flags &f, WithSystem with_system) {
  const std::string profile = bench::apply_common_flags(f);
  const Options opts = hook_options(f);
  bool ok = false;
  param_sets::with_profile(profile, [&](auto p) {
    with_system(p, [&](const auto &c, const auto &statement, auto witness,
                       const Setup &su) {
      ok = run(c, statement, witness, su, opts, f.num("warmups"),
               f.num("reps"));
    });
  });
  return ok ? 0 : 1;
}

// The flags of an application's serve and bench commands: the common
// flags, the hook's, and bench's --reps.
inline void add_serve_flags(bench::Flags &f) {
  bench::add_common_flags(f);
  add_hook_flags(f);
}
inline void add_bench_flags(bench::Flags &f) {
  add_serve_flags(f);
  f.flag("warmups", "2", "the untimed proofs first (PQ_WARMUP lines)")
      .flag("reps", "3", "the proofs to time");
}

// The flags of an application's export command: the common flags, the
// output directory and the provenance the exports record.
inline void add_export_flags(bench::Flags &f) {
  bench::add_common_flags(f);
  f.flag("dir", "", "the directory the Lean modules go to (required)")
      .flag("commit", "unknown", "the C++ commit the exports record")
      .flag("run-id", "unknown", "the bench run the exports record");
}
inline std::string export_dir(const bench::Flags &f) {
  if (f.str("dir").empty()) throw bench::UsageError("--dir is required");
  return f.str("dir");
}

// ------------------------------------------------- split processes --
//
// One proof's three stages, each in its own process, so that a process's
// peak memory is its stage's alone (benchmarks/peak_mem.py runs them and
// measures each from the parent). The stages share the compiled system
// through its runtime file (compiler/runtime_file.h) in --runtime DIR
// (compile_options.h's runtime_directory: DIR/<system>.runtime.ghc):
//   compile  builds and compiles the system and writes its runtime file
//            in DIR
//   prove    declares the relation in a witness pass and loads the system
//            from DIR's file, then the witness, the prover's prepare,
//            commit and prove; writes the proof to --proof FILE and the
//            statement (statement_bytes) to FILE.statement
//   verify   declares the system's domains only and loads the system
//            from DIR's file (load_verifier: no relation code runs), reads
//            the statement from FILE.statement and --proof FILE, prepares
//            the statement and verifies: exit 0 when it accepts, 1 when it
//            rejects (a proof that fails to parse included)
// A prove or verify stage whose file is missing or does not load (another
// relation, profile or compiler build, or a corrupted file) fails with the
// loader's error (exit 3). prove with --runtime "" compiles in its own
// process: the same-process comparison.
//
// The prover's load declares the relation in a witness pass (core.h's
// WitnessPass: its nodes and generators, no constraints), takes the
// lowerings' nodes and generators from the file's recipes and builds the
// domains from the file's stored state; it lowers, plans, emits and
// schedules nothing. The verifier's load declares the domains and takes
// every node, and the public values' generators, from the file. That is
// the stage's "load". The
// prover's per-proof work and the verifier's prepare (its setup, e.g.
// ML-DSA's ExpandA) are the stage's own, as in prove_once. Each stage
// prints one line, times in ms and memory in kB (bench/memory.h: VmHWM,
// VmRSS, malloc's live and held bytes; MEM_load after the load, MEM after
// the stage):
//   GH_SPLIT stage=compile config=C profile=P load=MS build=MS compile=MS
//            runtime=compiled runtime_bytes=N MEM_load
//   GH_SPLIT stage=prove config=C profile=P load=MS runtime=KIND witness=MS
//            assemble=MS setup_p=MS commit=MS prove=MS bytes=N MEM_load MEM
//   GH_SPLIT stage=verify config=C profile=P load=MS runtime=KIND
//            setup_v=MS verify=MS verify_parse=MS bytes=N ok=0|1 MEM_load
//            MEM
// where MEM is hwm=KB rss=KB heap_used=KB heap_held=KB and KIND is loaded
// (or compiled, with --runtime ""). load is the system's construction
// (build and compile, or build and load) without the example's preparation
// (Setup's load_start), witness, commit and prove are
// prove_once's terms (commit with setup_p in it), verify is the verify()
// call (setup_v apart). The prover time is witness + commit + prove; the
// verifier's is setup_v + verify.

inline const char *runtime_kind(bool loaded) {
  return loaded ? "loaded" : "compiled";
}

inline void print_memory(const char *suffix, const bench::ProcMemory &m) {
  std::printf(" hwm%s=%llu rss%s=%llu heap_used%s=%llu heap_held%s=%llu",
              suffix, (unsigned long long)m.hwm_kb, suffix,
              (unsigned long long)m.rss_kb, suffix,
              (unsigned long long)m.heap_used_kb, suffix,
              (unsigned long long)m.heap_held_kb);
}

// The prove stage on CS (see above), after its load of LOAD ms and memory
// ML. Returns the exit status.
template <class S, class Witness>
int split_prove(const BasicCompiledSystem<S> &cs,
                const BasicAssignment<S> &statement, Witness &witness,
                const Setup &su, double load, const bench::ProcMemory &ml,
                const std::string &out) {
  SecureRandomEngine rng;
  const auto ta = Clock::now();
  const auto w = witness();
  const double assemble = ms_since(ta);
  ProveTimes pt;
  BasicProveOptions<S> opt;
  opt.times = &pt;
  double setup_p = 0;
  std::vector<uint8_t> proof;
  {
    const auto t0 = Clock::now();
    const auto prep = cs.prepare(statement);
    setup_p = ms_since(t0);
    proof = prep.prove(w, rng, opt);
  }
  const bench::ProcMemory m = bench::proc_memory();
  std::FILE *f = std::fopen(out.c_str(), "wb");
  bool written =
      f != nullptr &&
      std::fwrite(proof.data(), 1, proof.size(), f) == proof.size();
  if (f != nullptr && std::fclose(f) != 0) written = false;
  if (!written) {
    std::fprintf(stderr, "GH_SPLIT: cannot write %s\n", out.c_str());
    return 1;
  }
  const std::string st_path = out + ".statement";
  const std::filesystem::path sp(st_path);
  const std::string why = compiler::write_file(
      sp.has_parent_path() ? sp.parent_path().string() : ".", st_path,
      statement_bytes(cs, statement));
  if (!why.empty()) {
    std::fprintf(stderr, "GH_SPLIT: %s\n", why.c_str());
    return 1;
  }
  std::printf("GH_SPLIT stage=prove config=%s profile=%s load=%.3f runtime=%s "
              "witness=%.3f assemble=%.3f setup_p=%.3f commit=%.3f "
              "prove=%.3f bytes=%zu",
              su.config, su.profile, load, runtime_kind(cs.loaded()),
              assemble + pt.witness, assemble, setup_p, setup_p + pt.commit,
              pt.prove, proof.size());
  print_memory("_load", ml);
  print_memory("", m);
  std::printf("\n");
  std::fflush(stdout);
  return 0;
}

// The verify stage on CS (see above). Returns the exit status.
template <class S>
int split_verify(const BasicCompiledSystem<S> &cs, const Setup &su,
                 double load, const bench::ProcMemory &ml,
                 const std::string &in) {
  const auto proof_file = compiler::read_file(in);
  const auto st_file = compiler::read_file(in + ".statement");
  if (!proof_file || !st_file) {
    std::fprintf(stderr, "GH_SPLIT: cannot read %s or its statement\n",
                 in.c_str());
    return 2;
  }
  const std::vector<uint8_t> proof = proof_file->copy();
  const BasicAssignment<S> statement = read_statement(cs, st_file->copy());
  VerifyTimes vt;
  double setup_v = 0, verify = 0;
  bool ok = false;
  {
    const auto t0 = Clock::now();
    const auto prep = cs.prepare(statement);
    setup_v = ms_since(t0);
    const auto t1 = Clock::now();
    try {
      ok = prep.verify(proof, &vt);
    } catch (const std::exception &e) {
      std::fprintf(stderr, "GH_SPLIT: verify threw: %s\n", e.what());
      ok = false;
    }
    verify = ms_since(t1);
  }
  const bench::ProcMemory m = bench::proc_memory();
  std::printf("GH_SPLIT stage=verify config=%s profile=%s load=%.3f runtime=%s "
              "setup_v=%.3f verify=%.3f verify_parse=%.3f bytes=%zu ok=%d",
              su.config, su.profile, load, runtime_kind(cs.loaded()), setup_v,
              verify, vt.parse, proof.size(), int(ok));
  print_memory("_load", ml);
  print_memory("", m);
  std::printf("\n");
  std::fflush(stdout);
  return ok ? 0 : 1;
}

// One stage (STAGE: "compile", "prove" or "verify") of the application
// WITH_SYSTEM builds (as bench_command's); the verify stage's system is
// the one WITH_VERIFIER declares (its domains only: (profile, fn) calls
// fn(s, compile profile, setup) with the system s).
template <class WithSystem, class WithVerifier>
int split_command(const std::string &stage, const bench::Flags &f,
                  WithSystem with_system, WithVerifier with_verifier) {
  const bool compiling = stage == "compile";
  const std::string dir = f.str("runtime");
  if (dir.empty() && stage != "prove")
    throw bench::UsageError("--runtime is required");
  const std::string proof = compiling ? std::string() : f.str("proof");
  if (!compiling && proof.empty())
    throw bench::UsageError("--proof is required");
  runtime_directory() = RuntimeDirectory{dir, !compiling};
  const std::string profile = bench::apply_common_flags(f);
  int status = 0;
  // A stage that loads its runtime file declares the relation in a
  // witness pass (core.h's WitnessPass): the file holds the constraints.
  std::optional<WitnessPass> witness_pass;
  if (stage == "prove" && !dir.empty()) witness_pass.emplace();
  try {
    if (stage == "verify") {
      const auto t0 = Clock::now();
      param_sets::with_profile(profile, [&](auto p) {
        with_verifier(p, [&](auto &s, const CompileProfile &cp,
                             const Setup &su) {
          const auto c =
              load_verifier(s, cp, runtime_path(dir, s.system_name()));
          const double load = ms_since(t0);
          require_set(*c, su.profile);
          const bench::ProcMemory ml = bench::proc_memory();
          status = split_verify(*c, su, load, ml, proof);
        });
      });
      runtime_directory() = RuntimeDirectory{};
      return status;
    }
    param_sets::with_profile(profile, [&](auto p) {
      with_system(p, [&](const auto &c, const auto &statement, auto witness,
                         const Setup &su) {
        if (su.load_start == Clock::time_point{})
          throw std::logic_error("split_command: no load_start");
        // A prover's load includes what only the prover reads.
        if (stage == "prove") c.prepare_prover();
        const double load = ms_since(su.load_start);
        require_set(c, su.profile);
        const bench::ProcMemory ml = bench::proc_memory();
        // A diagnostic: GH_SPLIT_STOP_AFTER_LOAD ends the process right
        // after the load (no destructors), so that a heap profiler's
        // "leaked" figure is what the load leaves live.
        if (!compiling && std::getenv("GH_SPLIT_STOP_AFTER_LOAD") != nullptr) {
          std::printf("GH_SPLIT stage=%s-load config=%s profile=%s load=%.3f "
                      "build=%.3f compile=%.3f runtime=%s",
                      stage.c_str(), su.config, su.profile, load, su.build,
                      su.compile, runtime_kind(c.loaded()));
          print_memory("_load", ml);
          std::printf("\n");
          std::fflush(stdout);
          std::_Exit(0);
        }
        if (compiling) {
          std::printf("GH_SPLIT stage=compile config=%s profile=%s load=%.3f "
                      "build=%.3f compile=%.3f runtime=%s runtime_bytes=%zu%s",
                      su.config, su.profile, load, su.build, su.compile,
                      runtime_kind(c.loaded()), c.runtime_bytes(),
                      strength(c).c_str());
          print_memory("_load", ml);
          std::printf("\n");
          std::fflush(stdout);
        } else {
          status = split_prove(c, statement, witness, su, load, ml, proof);
        }
      });
    });
  } catch (const RuntimeFileError &e) {
    std::fprintf(stderr, "GH_SPLIT: %s\n", e.what());
    status = 3;
  }
  runtime_directory() = RuntimeDirectory{};
  return status;
}

// The three stages as commands of an application's bench executable.
// SYSTEMS(f) returns the application's WITH_SYSTEM for the flags F (as the
// serve and bench commands take it), VERIFIERS(f) its WITH_VERIFIER (the
// system's name, compile profile and domain declarations, split_command);
// EXTRA declares the application's own flags (its ablations, parameter
// set, sizes).
template <class Systems, class Verifiers>
std::vector<bench::Command> split_commands(
    std::function<void(bench::Flags &)> extra, Systems systems,
    Verifiers verifiers) {
  std::vector<bench::Command> out;
  for (const char *stage : {"compile", "prove", "verify"}) {
    const std::string s = stage;
    const bool compiling = s == "compile";
    out.push_back(bench::Command{
        s,
        compiling ? "split stage: compile and write the --runtime file"
        : s == "prove"
            ? "split stage: prove from the --runtime file into --proof"
            : "split stage: verify --proof from the --runtime file",
        [extra, compiling](bench::Flags &f) {
          bench::add_common_flags(f);
          f.flag("runtime", "",
                 compiling ? "the runtime files' directory (required)"
                           : "the runtime files' directory (prove: empty "
                             "compiles in this process)");
          if (!compiling)
            f.flag("proof", "", "the proof's file (required)");
          if (extra) extra(f);
        },
        [s, systems, verifiers](const bench::Flags &f) {
          return split_command(s, f, systems(f), verifiers(f));
        }});
  }
  return out;
}

}  // namespace proofs::gordiehowe::examples::bench_hook

#endif  // PRIVACY_PROOFS_ZK_LIB_BENCH_BENCH_HOOK_H_
