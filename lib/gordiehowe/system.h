// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the system builder, compile(), and the core protocol.
//
// compile() infers phases, allocates pads, checks the structural conditions
// of the core (pad ownership, pad types, pad dependencies, quadratic triples
// on phase-0 cells, capabilities), and compiles each domain. The compiled
// system runs one fixed schedule:
//
//   statement   label, seed, circuit ids, public inputs, system digest
//   commit      one ZkProver commitment per domain (all phase-0 cells)
//   ldt         with list-radius Ligero (DomainProfile::list_radius), per
//               domain in commit order: the low-degree challenge u_ldt, then
//               the low-degree response w
//   phase k     one challenge round (the phase's challenges, in declaration
//               order, from consecutive bytes of one challenge point of the
//               transcript), then t = x + P for every late variable of
//               phase k, in declaration order
//   fork        the main transcript forks into one transcript per domain
//               (transcript_fork.h)
//   reductions  per domain, on its transcript: a nested fork into one branch
//   + opening   per batch and one for GKR, the batches' masked skips and the
//               masked GKR on their branches, the join, then the domain's
//               Ligero opening over the GKR, batch, affine and quadratic
//               rows
//
// A system with a link in the exponent (CompileProfile::exponent_link;
// link.h) takes the linked schedule (kLinkScheduleVersion below): every
// domain's reductions on the domain fork, a join, and every domain's
// opening on a second fork.
//
// Threading (threads.h) is one knob for every construction:
// ProveOptions::multithreaded and verify's MULTITHREADED argument, both
// defaulting to GH_THREADS=multi. Multi-threaded runs the domains'
// commitment computations, the domains after the fork and the branches of
// each nested fork on a pool; the transcript, and so the proof for one
// RNG, is the same in both modes.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_SYSTEM_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_SYSTEM_H_

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <exception>
#include <functional>
#include <future>
#include <initializer_list>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <tuple>
#include <type_traits>
#include <typeinfo>
#include <utility>
#include <vector>

#include "gordiehowe/certify.h"
#include "gordiehowe/core.h"
#include "gordiehowe/compiler/runtime_file.h"
#include "gordiehowe/compiler/compile_options.h"
#include "gordiehowe/compiler/compile_times.h"
#include "gordiehowe/compiler/placement.h"
#include "gordiehowe/compiler/realized_program.h"
#include "gordiehowe/compiler/realized_program_io.h"
#include "gordiehowe/compiler/lowering.h"
#include "gordiehowe/domain.h"
#include "gordiehowe/linear.h"
#include "gordiehowe/predicates.h"
#include "gordiehowe/proof_layout.h"
#include "gordiehowe/test_seams.h"
#include "gordiehowe/threads.h"
#include "gordiehowe/transcript_fork.h"
#include "gordiehowe/verifier_trace.h"
#include "random/random.h"
#include "util/crypto.h"
#include "util/diagnostics.h"
#include "util/prover_profile.h"
#include "zk/zk_common.h"

namespace proofs::gordiehowe {

// The schedule of a system with a link in the exponent (link.h), which
// its digest names (transcript_fork.h's linked schedule). After the phases
// the main transcript forks into the domains' branches (d, 0), on which
// every domain runs its reductions alone (DomainProverBase::reduce), in
// parallel: its batches and its GKR on the branches of its nested fork. The
// GKR branch of the link's odd domain A goes on, after A's sumcheck, with
// the link's step (eta, mu, the rescalings of the rescaled case, the masked
// quotients) and then the sumcheck of the link's circuit, a second GKR
// instance of the binary domain H, in H's field: H's public values of the
// link are a function of A's GKR branch up to that sumcheck, and H's own
// branches run beside A's. The domains' branches then join the main
// transcript in domain order, which forks again into the branches (d, 1),
// on which every domain runs its opening (DomainProverBase::open: its
// rows, on H with the link circuit's, its packing stages and its opening
// test), in parallel. The seal, when the system has one, joins the second
// fork's branches. Every challenge of an opening so follows every domain's
// reductions, the link's messages among them.
inline constexpr uint64_t kLinkScheduleVersion = 2;

template <class S>
class BasicCompiledSystem;

template <class Hash, class... Fs>
class BasicConstraintSystem;
template <class S>
class BasicAssignment;
template <class S>
struct BasicProveOptions;
template <class S>
class BasicPrepared;
// Lowers S in place under P and compiles it (defined below), with the
// compile options OPTIONS (compiler/compile_options.h); with
// OPTIONS.runtime, loads it from that runtime file instead (load).
template <class Hash, class... Fs>
std::unique_ptr<BasicCompiledSystem<FieldSet<Hash, Fs...>>> compile(
    BasicConstraintSystem<Hash, Fs...> &s, const CompileProfile &p = {});
template <class Hash, class... Fs>
std::unique_ptr<BasicCompiledSystem<FieldSet<Hash, Fs...>>> compile(
    BasicConstraintSystem<Hash, Fs...> &s, const CompileProfile &p,
    const CompileOptions &options);
namespace internal {
// compile(S, OPTIONS) under the process's runtime-file directory and test
// switches (defined below).
template <class Hash, class... Fs>
std::unique_ptr<BasicCompiledSystem<FieldSet<Hash, Fs...>>> compile_in_process(
    const BasicConstraintSystem<Hash, Fs...> &s, const CompileOptions &options);
}  // namespace internal
// Writes a compiled system's runtime file (defined below).
template <class S>
size_t write_runtime_file(const BasicCompiledSystem<S> &cs,
                          const std::string &path);

// The lowering passes compile() runs (compiler/lowering.h).
namespace compiler {
template <class S>
class MacEqualityLowering;
template <class S>
class ModLowering;
template <class S>
class GroupedLowering;
template <class S>
class ConvLowering;
template <class S>
class PublicExprLowering;
template <class S>
class DegreeCutLowering;
template <class S>
class RoundTargetLowering;
}  // namespace compiler

namespace internal {

// The value forms of a field that has no domain in a system of field set S
// (an operator's parameter field: the MAC tests' chunk powers), through
// Lowering::challenge and Lowering::pub. It declares public values only.
template <class F, class S>
class BareField final : public Domain<F> {
 public:
  BareField(BasicGraph<S> *g, SystemCore *sys, const F *f)
      : Domain<F>(g, sys, f, "", -1, S::template index<F>(), false,
                  Space::kField),
        bg_(g) {}
  std::string field_name() const override { return ""; }

 protected:
  size_t add_node(Node nd, NodeGen<F> gen) const override {
    return bg_->add(std::move(nd), wrap_generator<S>(std::move(gen)));
  }

 private:
  BasicGraph<S> *bg_;
};

}  // namespace internal

// A system over the protocol hash HASH, which every domain profile names,
// and the closed set of fields FS...: every value of the system lies in one
// of them. A field outside the set is a C++ compile error wherever a domain
// of it is created. The system is its root scope; its domains are
// Domain<F> of their fields alone (domain.h), and the field set appears
// here and in what compiles, proves and verifies. Applications name it
// ConstraintSystem<Hash, Fields...> (below).
template <class Hash, class... Fs>
class BasicConstraintSystem : public SystemCore, public Scope {
 public:
  using Set = FieldSet<Hash, Fs...>;
  using Value = typename Set::Value;
  using Compiled = BasicCompiledSystem<Set>;
  using Prepared = BasicPrepared<Set>;
  using Assignment = BasicAssignment<Set>;
  using ProveOptions = BasicProveOptions<Set>;

  explicit BasicConstraintSystem(std::string name)
      : SystemCore(std::move(name)), Scope(this) {
    graph_ = &g_;
    root_ = this;
    g_.system = this;
    g_.wire = [this](const ViewSource &src) { return wire(src); };
  }
  // A system named "system".
  BasicConstraintSystem() : BasicConstraintSystem("system") {}
  BasicConstraintSystem(const BasicConstraintSystem &) = delete;
  BasicConstraintSystem &operator=(const BasicConstraintSystem &) = delete;

  // The domain of the profile P's field, named domain<k> for the k-th
  // domain.
  template <class F, class RSF, class H>
  Domain<F> &domain(const DomainProfile<F, RSF, H> &p) {
    return domain(p, "domain" + std::to_string(domains_.size()));
  }
  // The domain NM of the profile P's field: one per field, so a value's
  // field names its domain.
  template <class F, class RSF, class H>
  Domain<F> &domain(const DomainProfile<F, RSF, H> &p, std::string nm) {
    static_assert(std::is_same_v<H, Hash>,
                  "every domain of a system uses the system's protocol hash");
    // One domain per field, so a value's field names its domain.
    if (Domain<F> *e = domain_of<F>())
      fail("domain '" + nm + "': the system has a domain of its field, '" +
           e->name + "'; a system has one domain per field");
    auto d = std::make_unique<DomainImpl<F, RSF, Set>>(
        &g_, this, p, std::move(nm), static_cast<int>(domains_.size()));
    DomainImpl<F, RSF, Set> &r = *d;
    cores_.push_back(&r);
    domains_.push_back(std::move(d));
    return r;
  }

  const BasicGraph<Set> &graph() const { return g_; }
  const std::vector<std::unique_ptr<DomainBase<Set>>> &domains() const {
    return domains_;
  }

 private:
  friend class compiler::Lowering;
  template <class S>
  friend class compiler::ConstraintSystemBuilder;
  template <class S>
  friend class compiler::MacEqualityLowering;
  template <class S>
  friend class compiler::ModLowering;
  template <class S>
  friend class compiler::GroupedLowering;
  template <class S>
  friend class compiler::ConvLowering;
  template <class S>
  friend class compiler::PublicExprLowering;
  template <class S>
  friend class compiler::DegreeCutLowering;
  template <class H, class... Gs>
  friend std::unique_ptr<BasicCompiledSystem<FieldSet<H, Gs...>>> compile(
      BasicConstraintSystem<H, Gs...> &s, const CompileProfile &p,
      const CompileOptions &options);

  size_t add_plain(Node nd) override { return g_.add(std::move(nd)); }
  // A Statement struct's bytes (relation.h): one Bytes statement, absorbed
  // before any commitment, in the field of the first binary domain (bytes
  // pack into a binary field's coordinates densely), else the first
  // domain.
  size_t declare_statement(size_t n) override {
    if (cores_.empty())
      fail("system " + system_name() + ": the statement is read before the "
           "relation declares a domain");
    DomainCore *at = cores_[0];
    for (DomainCore *d : cores_)
      if (Set::dispatch(d->field_id, [](auto tag) {
            return decltype(tag)::type::kCharacteristicTwo;
          })) {
        at = d;
        break;
      }
    return Set::dispatch(at->field_id, [&](auto tag) {
      using F = typename decltype(tag)::type;
      return dynamic_cast<Domain<F> &>(*at)
          .pub_in(*this, Bytes{}, "statement", Shape(n))
          .id;
    });
  }
  void statement_codec(
      size_t id,
      std::function<long(const std::vector<uint8_t> &)> accepts) override {
    g_.gens.at(id).accepts_bytes = std::move(accepts);
  }
  std::shared_ptr<const void> constant_elements(
      size_t id, const void *tag) const override {
    const Value v = g_.gens.at(id).eval(ValueStore<Set>{});
    return Set::dispatch(v.index(), [&](auto t) -> std::shared_ptr<const void> {
      using G = typename decltype(t)::type;
      if (field_tag<G>() != tag)
        fail("constant '" + g_.nodes.at(id).name + "' is read in another "
             "field");
      return std::make_shared<const std::vector<typename G::Elt>>(
          Set::template get<G>(v));
    });
  }

  // A core-owned pad of N elements, uniform over the masking space of TYPE,
  // committed in phase 0 (Lowering::pad). It must mask exactly one late
  // value (masked_by); no generator reads it, and pad_copy copies it.
  template <class F>
  Ref<F, AnyType, Committed> pad(Domain<F> &d, Type space, size_t n = 1) {
    Node nd;
    nd.kind = Kind::kPad;
    nd.name = "pad" + std::to_string(g_.nodes.size());
    nd.domain = d.index;
    nd.field = d.field_id;
    nd.fobj = d.fobj;
    nd.n = n;
    nd.pad_space = masking_space(space);
    const uint16_t dg = masking_degree(space);
    nd.pad_degree = dg == 0 ? 0 : normalize_degree<F>(dg);
    const size_t id = g_.add(std::move(nd));
    return Ref<F, AnyType, Committed>{id, n, &d.field(), &g_, {n}};
  }

  // The value forms of field F with no domain here (Lowering::challenge,
  // Lowering::pub), one per field object.
  template <class F>
  Domain<F> &bare_field(const F &f) {
    for (const auto &b : bare_)
      if (b->ftag == field_tag<F>() && b->fobj == &f)
        return *dynamic_cast<Domain<F> *>(b.get());
    bare_.push_back(
        std::make_unique<internal::BareField<F, Set>>(&g_, this, &f));
    return *dynamic_cast<Domain<F> *>(bare_.back().get());
  }

  // The value forms of the field object FOBJ with no domain here, or null
  // when there are none (the plan export reads the odd/odd MAC's field
  // through them).
  const DomainCore *bare_domain(const void *fobj) const {
    for (const auto &b : bare_)
      if (b->fobj == fobj) return b.get();
    return nullptr;
  }

  // The view node of a handle's view operation: a wiring view of the one
  // domain its sources belong to, or, over public values only, a public
  // computation that gathers them (concat_public).
  size_t wire(const ViewSource &src) {
    int dom = -2;
    for (const auto &[id, k] : src) {
      if (id == kZeroCoordinate) continue;
      const int d = g_.nodes.at(id).domain;
      if (dom != -2 && d != dom)
        fail("a view reads values of " +
             std::string(dom < 0 || d < 0 ? "a domain and public values"
                                          : "two domains"));
      dom = d;
    }
    if (dom == -2) fail("a view reads no value");
    if (dom >= 0) return domains_.at(size_t(dom))->wire(src);
    // Public: read through earlier public views.
    ViewSource flat = src;
    for (auto &[id, k] : flat) {
      if (id == kZeroCoordinate) continue;
      auto w = public_views_.find(id);
      if (w != public_views_.end()) std::tie(id, k) = w->second.at(k);
    }
    size_t first = 0;
    while (flat[first].first == kZeroCoordinate) ++first;
    const Node &f0 = g_.nodes.at(flat[first].first);
    std::vector<size_t> deps;
    std::optional<Base> common;
    bool mixed = false;
    for (const auto &[n, k] : flat) {
      if (n == kZeroCoordinate) continue;
      const Base b = g_.nodes.at(n).type.base;
      if (common && *common != b) mixed = true;
      common = b;
    }
    Computes id{"wiring", {}};
    put_u64(id.params, flat.size());
    for (const auto &[n, k] : flat) {
      if (n != kZeroCoordinate) {
        if (g_.nodes.at(n).fobj != f0.fobj)
          fail("a public view reads values of two fields");
        if (std::find(deps.begin(), deps.end(), n) == deps.end())
          deps.push_back(n);
      }
      put_u64(id.params, n == kZeroCoordinate ? ~uint64_t(0) : n);
      put_u64(id.params, k);
    }
    Node nd;
    nd.kind = Kind::kPublicCompute;
    nd.name = "view" + std::to_string(g_.nodes.size());
    nd.field = f0.field;
    nd.fobj = f0.fobj;
    nd.n = flat.size();
    nd.type = mixed ? Type{Base::kField} : Type{*common};
    nd.deps = deps;
    nd.auto_view = true;
    nd.origin = "view";
    nd.challenge_degrees = view_coord_degrees(g_.nodes, flat, deps);
    put_str(nd.descr, id.name);
    put_u64(nd.descr, id.params.size());
    nd.descr.insert(nd.descr.end(), id.params.begin(), id.params.end());
    Generator<Set> gen;
    const Node *pn = &f0;
    gen.eval = with_field<Set>(*pn, [&](const auto &f) {
      using F = std::decay_t<decltype(f)>;
      const F *pf = &f;
      return std::function<Value(const ValueStore<Set> &)>(
          [flat, pf](const ValueStore<Set> &v) {
            std::vector<typename F::Elt> out(flat.size());
            for (size_t i = 0; i < flat.size(); ++i)
              out[i] = flat[i].first == kZeroCoordinate
                           ? pf->zero()
                           : v.template get<F>(flat[i].first)
                                 .at(flat[i].second);
            return Set::template wrap<F>(std::move(out));
          });
    });
    const size_t nid = g_.add(std::move(nd), std::move(gen));
    public_views_[nid] = std::move(flat);
    return nid;
  }

  BasicGraph<Set> g_;
  std::map<size_t, ViewSource> public_views_;  // public view -> its sources
  std::vector<std::unique_ptr<DomainBase<Set>>> domains_;
  std::vector<std::unique_ptr<DomainCore>> bare_;
};

// The system over the protocol hash HASH and the fields FIELDS...: HASH is
// the field profile's (the PQ profile's ProtocolHash, SHA-256 at the ROM
// parameters and SHA-384 at the QROM parameters). No default: every system
// names its hash.
template <class Hash, class... Fs>
using ConstraintSystem = BasicConstraintSystem<Hash, Fs...>;

// Wall-clock milliseconds of one proof, by stage; the three add up to the
// whole prove() call except the thread pool's start, which is setup (as a
// circuit's construction is). witness: the phase-0 generators and the
// prover's check of the range requests; commit: the seed, the statement's
// and cached values' copy into the proof's store, pads and domain
// commitments; prove: challenge rounds, the later phases' generators (their
// LogUp values and MAC tags, which read the challenges), reductions,
// openings and the proof's serialization. LATE is the later phases'
// generators alone, a part of PROVE.
struct ProveTimes {
  double witness = 0, commit = 0, prove = 0;
  double late = 0;
  // Per domain, in domain order: its commitment and low-degree test, and
  // its reductions and opening (parts of COMMIT and PROVE; the phase
  // challenges and messages are shared and in neither).
  std::vector<double> domain_commit, domain_prove;
  // Phase 0's constants and uncached public computations, each node's id
  // and time, in declaration order (parts of COMMIT).
  std::vector<std::pair<size_t, double>> public0;
};
// The verifier's time per domain, in domain order: its commitment, its
// low-degree test and its reductions and opening. DOMAIN_POST is the part
// after the phases (its reductions and opening, on its forked transcript).
struct VerifyTimes {
  std::vector<double> domain;
  std::vector<double> domain_post;
  // Proof parsing: the seed, the phase messages and every domain's section
  // decoded from the proof's bytes (the domain verifiers' construction
  // apart).
  double parse = 0;
  // Phase 0's constants and uncached public computations, each node's id
  // and time, in declaration order (parts of the verify() call).
  std::vector<std::pair<size_t, double>> public0;
};

namespace internal {
// The fixed_seed seam's stream: std::mt19937_64 from the seed.
class SeededStream : public RandomEngine {
 public:
  explicit SeededStream(uint64_t seed) : g_(seed) {}
  void bytes(uint8_t *buf, size_t n) override {
    for (size_t i = 0; i < n; ++i) buf[i] = uint8_t(g_());
  }

 private:
  std::mt19937_64 g_;
};
// The fixed_seed seam's line: GH_PROOF_DIGEST <SHA-256, hex> bytes=<size>.
inline void print_proof_digest(const std::vector<uint8_t> &proof) {
  SHA256 sha;
  sha.Update(proof.data(), proof.size());
  uint8_t d[SHA256::kDigestSize];
  sha.DigestData(d);
  char hex[2 * SHA256::kDigestSize + 1];
  hex_to_str(hex, d, SHA256::kDigestSize);
  std::printf("GH_PROOF_DIGEST %s bytes=%zu\n", hex, proof.size());
  std::fflush(stdout);
}
}  // namespace internal

// Test hooks of the prover. TAMPER may change the output of a generator, a
// pad copy or a bit view after it runs (a cheating prover);
// REQUIRE_SATISFIED=false lets ZkProver proceed with an unsatisfied circuit.
// A value is the variant S::Value; its alternative is the node's field.
template <class S>
struct BasicProveOptions {
  std::function<void(size_t id, typename S::Value &value)> tamper;
  // Tests only: a value TAMPER changed, and every private input, skips
  // the prover's check of its declared type, so that a cheating prover can
  // hold a Bit that is no bit; the verifier must reject its proof.
  bool tamper_unchecked = false;
  // Tests only: sees each public computation the prover makes, after it
  // is checked (a cheating prover that reads a value computed from a
  // challenge, as a MAC's chunk keys). It changes no value and no proof.
  std::function<void(size_t id, const typename S::Value &value)> observe;
  // Tests only: changes the messages of the link in the exponent before
  // they are absorbed (LinkRun::tamper).
  std::function<void(std::vector<uint8_t> &mu, std::vector<uint8_t> &advice)>
      link_tamper;
  ProveTimes *times = nullptr;
  // Receives the bytes of each domain's section of the serialized proof
  // (its batch messages and ZK proof), in domain order.
  std::vector<size_t> *domain_bytes = nullptr;
  // Receives the serialized proof's bytes by component (proof_bytes.h).
  ProofBytes *proof_bytes = nullptr;
  // Changes batch B of domain D's zerocheck messages (the alternative of
  // D's field) before they are absorbed. Later rounds are not recomputed,
  // so this is a tampered message, not an adaptive cheater.
  std::function<void(size_t d, size_t b, typename S::Value &messages)>
      batch_tamper;
  // Changes the table words batch B of domain D's reduction reads, not the
  // committed ones: a prover whose zerocheck is honest for other words.
  std::function<void(size_t d, size_t b, typename S::Value &words)>
      batch_words;
  // >= 0: every bit phase's round SWAP_ROUND masks its two messages with
  // each other's pads (compiler/batch.h's Tamper), which the verifier must
  // reject.
  int bit_phase_swap_round = -1;
  bool require_satisfied = true;
  // A test seam: the statement absorbs zeros in place of the system digest,
  // so that proofs of two systems whose descriptions differ can be compared
  // byte for byte (the byte-identity checks of a refactor).
  bool zero_digest = false;
  // The threading knob (threads.h): multi-threaded runs the domains'
  // commitments and their work after the transcript fork on threads of a
  // pool started with the proof. The transcript is the same in both modes,
  // and so is the proof for the same RNG.
  bool multithreaded = default_multithreaded();
  // Test seams (test_seams.h): a fixed-seed proof that prints its digest,
  // and the commitments' computations in domain order on the calling
  // thread.
  std::optional<uint64_t> fixed_seed = prove_seam_defaults().fixed_seed;
  bool serial_commitments = prove_seam_defaults().serial_commitments;
};

// A statement or private assignment: values by handle.
template <class S>
class BasicAssignment {
 public:
  using Value = typename S::Value;
  template <class F, class T, class P>
  BasicAssignment &set(Ref<F, T, P> r, std::vector<typename F::Elt> v) {
    vals_[r.id] = S::template wrap<F>(std::move(v));
    return *this;
  }
  // Canonical integers, in odd characteristic: each is below p, or a
  // run-time error naming the value after the whole conversion (ct.h: no
  // branch on an integer).
  template <class F, class T, class P,
            class = std::enable_if_t<
                !std::is_same_v<typename F::Elt, uint64_t>>>
  BasicAssignment &set(Ref<F, T, P> r, const std::vector<uint64_t> &v) {
    static_assert(!F::kCharacteristicTwo,
                  "Assignment::set: canonical integers exist in odd "
                  "characteristic only");
    const F &f = *r.f;
    // Every 64-bit integer lies below a p beyond 128 bits (a public
    // choice).
    const Bound pb = field_characteristic(f);
    const bool wide = !pb.fits128();
    const NatInt p = wide ? NatInt(0) : static_cast<NatInt>(pb);
    std::vector<typename F::Elt> e(v.size());
    uint64_t ok = 1;
    for (size_t i = 0; i < v.size(); ++i) {
      const uint64_t below = wide ? 1 : ct::lt128(NatInt(v[i]), p);
      ok &= below;
      e[i] = elt_of_nat(f, NatInt(v[i]) & ct::mask128(below));
    }
    if (!ok)
      throw std::runtime_error("Assignment::set '" +
                               r.g->nodes.at(r.id).name +
                               "': an integer is not below p");
    vals_[r.id] = S::template wrap<F>(std::move(e));
    return *this;
  }
  // A Bytes statement's bytes.
  template <class F, class P>
  BasicAssignment &set(Ref<F, Bytes, P> r, std::vector<uint8_t> b) {
    bytes_[r.id] = std::move(b);
    return *this;
  }
  // A host input's bytes.
  BasicAssignment &set(HostInput h, std::vector<uint8_t> b) {
    bytes_[h.id] = std::move(b);
    return *this;
  }
  const Value *find(size_t id) const {
    auto it = vals_.find(id);
    return it == vals_.end() ? nullptr : &it->second;
  }
  const std::vector<uint8_t> *find_bytes(size_t id) const {
    auto it = bytes_.find(id);
    return it == bytes_.end() ? nullptr : &it->second;
  }

 private:
  std::map<size_t, Value> vals_;
  std::map<size_t, std::vector<uint8_t>> bytes_;
};

template <class S>
class BasicCompiledSystem {
 public:
  using Hash = typename S::Hash;
  using Prepared = BasicPrepared<S>;
  using Assignment = BasicAssignment<S>;
  using ProveOptions = BasicProveOptions<S>;
  // A late variable's masked message in the serialized proof.
  struct Span {
    size_t offset, length;
  };

  size_t phases() const { return K_; }
  // The values challenge ID tests: declared and inferred.
  const std::vector<size_t> &tests_of(size_t id) const {
    return nodes_.at(id).tests;
  }
  size_t phase(size_t id) const { return plan_.phase.at(id); }
  template <class F, class T, class P>
  size_t phase(Ref<F, T, P> r) const {
    return phase(r.id);
  }
  template <class F, class T, class P>
  bool late(Ref<F, T, P> r) const {
    return plan_.late(r.id);
  }
  // Late variables in transcript order.
  const std::vector<size_t> &messages() const { return messages_; }
  template <class F, class T, class P>
  Span message_span(Ref<F, T, P> r) const {
    size_t off = Hash::kDigestSize;
    for (size_t x : messages_) {
      const size_t len = msg_bytes(x);
      if (x == r.id) return Span{off, len};
      off += len;
    }
    throw std::runtime_error("not a late variable");
  }
  const std::string &report() const { return report_; }
  // Whether the system was loaded from a runtime file (system.h's load),
  // not compiled.
  bool loaded() const { return loaded_; }
  // The size of the runtime file the process's runtime directory
  // (compile_options.h's runtime_directory) loaded the system from or wrote
  // it to; 0 otherwise.
  size_t runtime_bytes() const { return runtime_bytes_; }
  // Forgets the memoized public computations, so that the next prepare()
  // runs its setup again (benches time the setup). A Prepared reads the
  // memoized values, so none may outlive this call.
  void forget_setup() const { memo_.clear(); }
  // The digest of the system description the statement absorbs.
  const std::vector<uint8_t> &digest() const { return digest_; }
  // The plan as compiled, for the plan export (plan_export.h): the
  // transcript label, the nodes after pad allocation, the domains and
  // their compilations, the lowerings' records and profile, and each
  // late variable's masked message (its masking space and bytes).
  const std::string &label() const { return label_; }
  const std::vector<Node> &nodes() const { return nodes_; }
  size_t num_domains() const { return domains_.size(); }
  const DomainBase<S> &domain(size_t d) const { return *domains_.at(d); }
  const CompiledDomainBase<S> &compiled_domain(size_t d) const {
    return *compiled_.at(d);
  }
  const PlanRecords &records() const { return records_; }
  // The realized program (compiler/realized_program.h): the compiler's last
  // stage, from which the domains' provers and verifiers are built, and
  // which the runtime file stores and the Lean export prints. A prover or
  // verifier never reads it, so the system keeps its bytes
  // (ir::write_program) and decodes them on the first call, which the
  // exports and tests make.
  const ir::Program &program() const {
    std::call_once(program_once_, [&] {
      auto p = ir::read_program(program_bytes_);
      if (!p) fail("the system's realized program does not read");
      program_ = std::make_unique<const ir::Program>(std::move(*p));
    });
    return *program_;
  }
  const std::string &profile_name() const { return profile_name_; }
  uint32_t profile_version() const { return profile_version_; }
  // Whether the system's proofs end with the seal (CompileProfile::seal),
  // and whether its verifier takes the opened columns in the writer's
  // encoding only (CompileProfile::canonical_columns).
  bool sealed() const { return seal_; }
  bool canonical_columns() const { return canonical_columns_; }
  Space message_space(size_t id) const { return msg_space(id); }
  uint16_t message_degree(size_t id) const { return msg_degree(id); }
  size_t message_bytes(size_t id) const { return msg_bytes(id); }
  // The layout of the system's serialized proofs (proof_layout.h), from
  // the compiled plan alone.
  ProofLayout proof_layout() const {
    ProofLayout l;
    l.seed = Hash::kDigestSize;
    l.late.assign(K_ + 1, 0);
    for (size_t x : messages_) l.late.at(plan_.phase.at(x)) += msg_bytes(x);
    for (size_t d = 0; d < compiled_.size(); ++d) {
      l.domains.push_back(compiled_[d]->proof_layout());
      l.domains.back().name = domains_[d]->name;
    }
    l.seal = seal_ ? Hash::kDigestSize : 0;
    l.coding = canonical_columns_ ? ColumnCoding::kCanonical
                                  : ColumnCoding::kPublished;
    return l;
  }
  // The messages of batched relation B of the first domain in the
  // serialized proof (they follow the late-variable messages).
  Span batch_message_span(size_t b) const {
    size_t off = Hash::kDigestSize;
    for (size_t x : messages_) off += msg_bytes(x);
    const auto sizes = compiled_.at(0)->batch_message_bytes();
    for (size_t i = 0; i < b; ++i) off += sizes.at(i);
    return Span{off, sizes.at(b)};
  }

  // Builds, once, the structures only a prover reads (each domain's
  // CompiledDomainBase::prepare_prover): a prover calls it at its load, so
  // its first proof does not; a verifier never calls it.
  void prepare_prover() const {
    for (const auto &d : compiled_) d->prepare_prover();
  }

  Prepared prepare(const Assignment &statement) const;
  // Test hook: the same with TAMPER applied to each cached public
  // computation after the setup computes it.
  Prepared prepare(
      const Assignment &statement,
      const std::function<void(size_t id, typename S::Value &value)> &tamper)
      const;

  // A test seam: the stream of challenge LABEL starts with PREFIX, then
  // continues with its transcript stream, in every later proof and
  // verification of this system (both parties, so they still agree). A
  // test forces a draw this way, such as LogUp's alpha onto a table value.
  void set_challenge_prefix(const std::string &label,
                            std::vector<uint8_t> prefix) const {
    prefix_[label] = std::move(prefix);
  }
  // A test seam: the value of challenge LABEL in the last proof or
  // verification that drew it, and the stream bytes it read.
  const typename S::Value &drawn_challenge(const std::string &label) const {
    return drawn_.at(label).first;
  }
  size_t drawn_challenge_bytes(const std::string &label) const {
    return drawn_.at(label).second;
  }

  // The committed phase-0 coordinates of domain D: private inputs, unbound
  // phase-0 advice, pads and pad copies.
  size_t coordinates(int d) const {
    size_t k = 0;
    for (size_t id = 0; id < nodes_.size(); ++id)
      if (nodes_[id].domain == d && plan_.cell(id)) k += nodes_[id].n;
    return k;
  }
  // The realization the range lowering selected for a request, and the
  // exclusive bound it proves.
  template <class F>
  const RangeRealization &realization(RangeHandle<F> h) const {
    const auto *d =
        dynamic_cast<const Domain<F> *>(domains_.at(h.domain));
    if (d == nullptr) throw std::runtime_error("realization: not a domain of F");
    const auto &r = d->requests().at(h.request);
    if (!r.lowered) throw std::runtime_error("realization: not lowered");
    return r.realization;
  }
  template <class F>
  Bound proven_bound(RangeHandle<F> h) const {
    return realization(h).established;
  }
  // The same by the request's name (its scoped name, as assert_range
  // declared it). A name no request has, or two domains share, is an
  // error.
  const RangeRealization &realization(const std::string &nm) const {
    const RangeRealization *found = nullptr;
    for (const DomainBase<S> *d : domains_) {
      bool lowered = false;
      const RangeRealization *r = d->find_request(nm, lowered);
      if (r == nullptr) continue;
      if (found != nullptr)
        throw std::runtime_error("realization: two domains have a range "
                                 "request named '" + nm + "'");
      if (!lowered)
        throw std::runtime_error("realization: '" + nm + "' is not lowered");
      found = r;
    }
    if (found == nullptr)
      throw std::runtime_error("realization: no range request is named '" +
                               nm + "'");
    return *found;
  }
  Bound proven_bound(const std::string &nm) const {
    return realization(nm).established;
  }

 private:
  template <class H, class... Gs>
  friend std::unique_ptr<BasicCompiledSystem<FieldSet<H, Gs...>>> compile(
      const BasicConstraintSystem<H, Gs...> &s, const CompileOptions &options);
  friend class BasicPrepared<S>;
  template <class T>
  friend compiler::RuntimeFile runtime_file(const BasicCompiledSystem<T> &cs);
  template <class H, class... Gs>
  friend std::unique_ptr<BasicCompiledSystem<FieldSet<H, Gs...>>>
  internal::compile_in_process(const BasicConstraintSystem<H, Gs...> &s,
                               const CompileOptions &options);
  BasicCompiledSystem() = default;

  Space msg_space(size_t x) const {
    return pad_space(static_cast<size_t>(plan_.pad_of[x]));
  }
  // The subfield of a message in the subfield space (its pad's stored
  // degree, 0 for the designated subfield).
  uint16_t msg_degree(size_t x) const {
    return nodes_[static_cast<size_t>(plan_.pad_of[x])].pad_degree;
  }
  // A pad's resolved space; a pad of a field without a domain (the odd
  // MAC's blind) is uniform over its field.
  Space pad_space(size_t p) const {
    const Node &n = nodes_[p];
    if (n.domain < 0) return n.pad_space;
    return domains_[n.domain]->resolve(n.pad_space);
  }
  // The range of an integer message (its pad's Node::msg_range), 0 for a
  // message in a field or subfield codec.
  uint32_t msg_range(size_t x) const {
    return nodes_[static_cast<size_t>(plan_.pad_of[x])].msg_range;
  }
  size_t msg_bytes(size_t x) const {
    const Space s = msg_space(x);
    const uint16_t d = msg_degree(x);
    const uint32_t range = msg_range(x);
    return nodes_[x].n *
           with_field<S>(nodes_[x], [s, d, range](const auto &f) {
             using F = std::decay_t<decltype(f)>;
             return range != 0 ? FieldValues<F>::kRangeBytes
                               : FieldValues<F>::codec_bytes(s, d);
           });
  }

  std::string label_;
  std::vector<Node> nodes_;
  std::vector<Generator<S>> gens_;  // by node id
  CompilePlan plan_;
  size_t K_ = 0;
  std::vector<size_t> messages_;
  std::vector<const DomainBase<S> *> domains_;
  std::vector<std::unique_ptr<CompiledDomainBase<S>>> compiled_;
  std::vector<uint8_t> digest_;
  std::string report_;
  PlanRecords records_;
  std::string profile_name_;
  uint32_t profile_version_ = 0;
  // The compile profile's proof format (CompileProfile::canonical_columns
  // and ::seal).
  bool canonical_columns_ = false;
  bool seal_ = false;
  std::vector<size_t> public_inputs_;
  bool loaded_ = false;
  size_t runtime_bytes_ = 0;
  // The SHA-256 of the system's identity (its field set and label, the
  // compile profile's name, version, parameter set and proof-format
  // switches, and each domain's field, profile and declarations) and the
  // skeleton digest of the nodes after pad allocation, which a runtime file
  // records and its loader checks (load).
  std::vector<uint8_t> profile_identity_;
  compiler::Sha256Digest skeleton_{};
  // The bytes of the realized program the domains were built from
  // (ir::write_program), and the program program() decodes from them.
  std::vector<uint8_t> program_bytes_;
  mutable std::once_flag program_once_;
  mutable std::unique_ptr<const ir::Program> program_;
  // Cached public computations by the digest of node and dependencies.
  mutable std::map<std::vector<uint8_t>, typename S::Value> memo_;
  // The test hooks' prefixes and draws, by challenge label.
  mutable std::map<std::string, std::vector<uint8_t>> prefix_;
  mutable std::map<std::string, std::pair<typename S::Value, size_t>> drawn_;
  // With the profiler on: each domain's batch count and GKR layer count
  // (BasicPrepared::profile_shape), computed once (a DomainPlan per domain
  // inside every timed proof and verification would cost the timings it
  // records).
  mutable std::shared_ptr<std::once_flag> shape_once_ =
      std::make_shared<std::once_flag>();
  mutable std::vector<std::pair<size_t, size_t>> shape_;
};

// ------------------------------------------------------------- compile --

namespace compiler {
// The realized program of a compiled system (compiler/program_builder.h).
template <class S>
ir::Program build_ir(const BasicCompiledSystem<S> &cs);
}  // namespace compiler

namespace internal {

inline const char *kind_name(Kind k) {
  switch (k) {
    case Kind::kPublicInput:
      return "public_input";
    case Kind::kConstant:
      return "constant";
    case Kind::kPrivateInput:
      return "private_input";
    case Kind::kAdvice:
      return "advice";
    case Kind::kDerived:
      return "derive";
    case Kind::kPublicCompute:
      return "public_compute";
    case Kind::kChallenge:
      return "challenge";
    case Kind::kPad:
      return "pad";
    case Kind::kBitView:
      return "bits";
    case Kind::kPadCopy:
      return "pad_copy";
    case Kind::kHostInput:
      return "host_input";
    default:
      return "public_message";
  }
}

}  // namespace internal

// The compiled system refers to S's domains; S must outlive it. With
// OPTIONS.runtime, the system is loaded from that runtime file
// (compiler/runtime_file.h; load below) in place of compiled.
template <class Hash, class... Fs>
std::unique_ptr<BasicCompiledSystem<FieldSet<Hash, Fs...>>> compile(
    const BasicConstraintSystem<Hash, Fs...> &s,
    const CompileOptions &options) {
  using S = FieldSet<Hash, Fs...>;
  using internal::kind_name;
  compiler::compile_times_system(s.system_name());
  GH_COMPILE_REGION("compile");
  std::optional<compiler::CompileRegion> phase_region;
  phase_region.emplace(compiler::compile_times_on() ? "front" : "");
  std::unique_ptr<BasicCompiledSystem<S>> owner(new BasicCompiledSystem<S>);
  BasicCompiledSystem<S> &cs = *owner;
  cs.label_ = "gordiehowe:" + s.system_name();
  cs.nodes_ = s.graph().nodes;
  cs.gens_ = s.graph().gens;
  cs.records_ = s.graph().records;
  if (s.lowered_with()) {
    cs.profile_name_ = s.lowered_with()->name;
    cs.profile_version_ = s.lowered_with()->version;
    cs.canonical_columns_ = s.lowered_with()->canonical_columns;
    cs.seal_ = s.lowered_with()->seal;
  }
  for (const auto &d : s.domains()) cs.domains_.push_back(d.get());
  std::vector<Node> &N = cs.nodes_;
  const size_t n0 = N.size();
  if (!s.lowering_failure().empty())
    fail("an earlier lowering of this system failed: " + s.lowering_failure());
  {
    size_t req = 0;
    for (const auto &d : s.domains()) req += d->pending_requests();
    if (req != 0 || s.pending_equalities() != 0)
      fail("system " + s.system_name() + " has " + std::to_string(req) +
           " range requests and " + std::to_string(s.pending_equalities()) +
           " equalities that are not lowered; compile(System&, profile) "
           "lowers them");
  }

  // Declarations reference earlier nodes only; the graph is acyclic by
  // construction, which the challenge check below re-establishes.
  for (size_t id = 0; id < n0; ++id) {
    for (size_t d : N[id].deps)
      if (d >= id) fail("node '" + N[id].name + "' depends on a later node");
    if (N[id].masked_by >= static_cast<long>(id))
      fail("'" + N[id].name + "' is masked by a later pad");
  }

  // Phases. Advice, derived
  // values, public computations and public messages take the largest phase
  // among their dependencies; challenges one more than the largest among their
  // tested values. A declared test is never computed from its challenge.
  for (size_t id = 0; id < n0; ++id)
    if (N[id].kind == Kind::kChallenge)
      for (size_t t : N[id].tests) {
        std::set<size_t> a;
        std::vector<size_t> st{t};
        while (!st.empty()) {
          const size_t x = st.back();
          st.pop_back();
          if (!a.insert(x).second) continue;
          st.insert(st.end(), N[x].deps.begin(), N[x].deps.end());
        }
        if (a.count(id))
          fail("challenge '" + N[id].name + "' tests '" + N[t].name +
               "', which depends on it");
      }
  std::vector<std::vector<size_t>> all_reads;
  for (const DomainBase<S> *d : cs.domains_)
    for (auto &[nm, r] : d->constraint_reads()) all_reads.push_back(r);
  compiler::PhasePlan pp = compiler::infer_phases(N, all_reads);
  std::vector<size_t> phase = pp.phase;
  for (size_t id = 0; id < n0; ++id)
    if (N[id].kind == Kind::kChallenge) N[id].tests = pp.tests[id];
  // Challenges: each tests at least one value, and labels are distinct (each
  // label separates its own decoding stream; the transcript length-prefixes
  // it).
  {
    std::set<std::string> labels;
    for (size_t id = 0; id < n0; ++id) {
      if (N[id].kind != Kind::kChallenge) continue;
      if (N[id].tests.empty())
        fail("challenge '" + N[id].name + "' tests no value: no constraint "
             "reads it with a prover-chosen value; declare what it tests "
             "with depends_on(...)");
      if (!labels.insert(N[id].name).second)
        fail("two challenges share the label '" + N[id].name + "'");
    }
  }

  // A challenge drawn outside a set U (challenge_outside) reads U's values
  // when it is drawn: each is public, and drawn or computed before it, in
  // an earlier phase or, for a challenge, earlier in its own phase (the
  // challenges of a phase are drawn in declaration order).
  for (size_t id = 0; id < n0; ++id)
    for (size_t x : N[id].excludes) {
      const Kind k = N[x].kind;
      const bool pub = k == Kind::kPublicInput || k == Kind::kConstant ||
                       k == Kind::kPublicCompute || k == Kind::kChallenge;
      const bool before =
          phase[x] < phase[id] ||
          (k == Kind::kChallenge && phase[x] == phase[id] && x < id);
      if (!pub || !before)
        fail("challenge '" + N[id].name + "' is drawn outside a set that "
             "reads '" + N[x].name + "', which is not a public value fixed "
             "before it");
    }

  // The challenge-use rule: a constraint that reads a challenge c may read a
  // prover-chosen value v only if v is fixed before c is drawn (phase(v) <
  // phase(c)) or v depends on c. Otherwise the prover chooses v after
  // seeing c, independently of it, and c tests nothing about v. Reads go
  // through derived views, public computations, operator parameters and bit
  // views down to challenges and prover-chosen values (variables, pads, pad
  // copies, public messages).
  for (const DomainBase<S> *d : cs.domains_)
    for (const auto &[what, roots] : d->constraint_reads()) {
      std::set<size_t> chal, vals, seen;
      std::vector<size_t> stack(roots.begin(), roots.end());
      while (!stack.empty()) {
        const size_t id = stack.back();
        stack.pop_back();
        if (!seen.insert(id).second) continue;
        switch (N[id].kind) {
          case Kind::kChallenge:
            chal.insert(id);
            break;
          case Kind::kDerived:
          case Kind::kPublicCompute:
          case Kind::kBitView:
            stack.insert(stack.end(), N[id].deps.begin(), N[id].deps.end());
            break;
          case Kind::kPublicInput:
          case Kind::kConstant:
            break;
          default:
            vals.insert(id);
        }
      }
      for (size_t c : chal)
        for (size_t v : vals)
          if (!(phase[v] < phase[c] || pp.from(v, c)))
            fail("constraint '" + what + "' of domain " + d->name +
                 " reads the challenge '" + N[c].name + "' (phase " +
                 std::to_string(phase[c]) + ") and '" + N[v].name +
                 "' (phase " + std::to_string(phase[v]) +
                 "), which is neither fixed before it nor computed from it");
    }

  // A cached public computation reads statement values, constants and
  // earlier cached public computations only: by induction on the node
  // order, a function of the statement, which the setup computes in node
  // order.
  for (size_t id = 0; id < n0; ++id) {
    if (!N[id].cached) continue;
    for (size_t d : N[id].deps)
      if (N[d].kind != Kind::kPublicInput && N[d].kind != Kind::kConstant &&
          !(N[d].kind == Kind::kPublicCompute && N[d].cached && d < id))
        fail("public_compute '" + N[id].name + "' is cached but reads '" +
             N[d].name + "', which is not a statement value, a constant "
             "or a cached public computation");
  }
  // A statement bound (Ref::bounded) lies on a statement input or on a
  // cached public computation, a function of the statement: the verifier
  // checks it when it prepares the statement.
  for (size_t id = 0; id < n0; ++id) {
    if (N[id].stmt_bound == 0) continue;
    const bool input = N[id].kind == Kind::kPublicInput;
    const bool cached = N[id].kind == Kind::kPublicCompute && N[id].cached;
    if (!input && !cached)
      fail("'" + N[id].name + "' has a statement bound but is neither a "
           "statement input nor a cached public computation");
  }

  // (Pub-chal): a public value computed from a challenge is an expression,
  // whose degree in the challenge is counted (compiler/public_expr.h). A
  // closure over a challenge belongs to a core realization, declared by a
  // lowering: the MAC's chunk powers, assert_in's and the range lookups'
  // weights. Reads go through public computations to challenges; a public
  // message is the prover's, not a challenge.
  for (size_t id = 0; id < n0; ++id) {
    if (N[id].kind != Kind::kPublicCompute || N[id].expression ||
        N[id].origin != "application")
      continue;
    std::set<size_t> seen;
    std::vector<size_t> stack(N[id].deps.begin(), N[id].deps.end());
    while (!stack.empty()) {
      const size_t x = stack.back();
      stack.pop_back();
      if (!seen.insert(x).second) continue;
      if (N[x].kind == Kind::kChallenge)
        fail("public value '" + N[id].name + "' is computed by a closure from "
             "the challenge '" + N[x].name + "'; write it as an expression "
             "over the challenge, so that its degree is counted "
             "((Pub-chal))");
      if (N[x].kind == Kind::kPublicCompute)
        stack.insert(stack.end(), N[x].deps.begin(), N[x].deps.end());
    }
  }
  // A lowering's closure reads only the challenges of the core
  // realizations: one over a challenge of the source program (a library
  // function's deferred group) has no known degree in it.
  for (size_t id = 0; id < n0; ++id) {
    if (N[id].kind != Kind::kPublicCompute || N[id].expression ||
        public_view(N[id]))
      continue;
    for (size_t c : challenges_read(N, N[id].deps))
      if (!realization_challenge(N[c]))
        fail("public value '" + N[id].name + "' is computed by a closure "
             "from the challenge '" + N[c].name + "', which no core "
             "realization (the MAC, assert_in, the range lookups) draws; "
             "write it as an expression over the challenge, so that its "
             "degree is counted ((Pub-chal))");
  }

  // Degree bounds: a challenge of the source program gets the sum over the
  // predicates that read it of their degree in it (deg_c), computed from the
  // expressions, and its error is that bound over the challenge's field; a core
  // realization's challenge keeps the bound its lowering declared, from the
  // error of its identity. The plan exports the bounds in its charge records.
  // The report lists each computed bound beside any a library function
  // declared, as information only.
  std::string degree_lines;
  {
    std::map<size_t, Bound> computed;
    std::map<size_t, size_t> readers;
    for (const DomainBase<S> *d : cs.domains_)
      for (const auto &[pred, degs] : d->predicate_degrees())
        for (const auto &[c, deg] : degs) {
          if (realization_challenge(N[c])) continue;
          if (deg == kCircuitDegree)
            fail("predicate '" + pred + "' reads the challenge '" +
                 N[c].name + "' through a comparison or a closure, so its "
                 "degree in it is unbounded; write the predicate as a "
                 "polynomial in the challenge (spec section 5)");
          computed[c] = bound_add(computed[c], Bound(deg));
          ++readers[c];
        }
    std::map<std::string, Bound> declared;
    std::vector<PlanRecords::Charge> charges;
    std::map<std::string, size_t> label;
    for (size_t id = 0; id < n0; ++id)
      if (N[id].kind == Kind::kChallenge) label[N[id].name] = id;
    // The gadgets drawn again (PlanRecords::strengthened): a first copy's
    // challenge is charged with its copies; a later copy's challenge has no
    // charge of its own, and its computed bound is the first copy's (the
    // same checks on the same values).
    std::map<std::string, unsigned> copies;
    std::map<std::string, std::string> redraw_of;
    for (const auto &st : cs.records_.strengthened)
      for (size_t i = 0; i < st.challenges.size(); ++i) {
        copies[st.challenges[i]] = st.copies;
        redraw_of[st.redraws[i]] = st.challenges[i];
      }
    for (const auto &[c, deg] : computed) {
      const auto it = redraw_of.find(N[c].name);
      if (it == redraw_of.end()) continue;
      const auto first = computed.find(label.at(it->second));
      if (first == computed.end() || first->second != deg)
        fail("challenge '" + N[c].name + "', a second draw of '" +
             it->second + "', has the degree bound " + bound_str(deg) +
             ", which is not the first draw's");
    }
    for (const auto &ch : cs.records_.charges) {
      auto it = label.find(ch.label);
      if (it != label.end() && !realization_challenge(N[it->second])) {
        declared[ch.label] = bound_add(declared[ch.label], ch.degree);
        continue;
      }
      charges.push_back(ch);
    }
    for (const auto &[c, deg] : computed) {
      if (redraw_of.count(N[c].name) != 0) continue;
      PlanRecords::Charge charge{N[c].name, deg};
      if (const auto it = copies.find(N[c].name); it != copies.end())
        charge.copies = it->second;
      charges.push_back(charge);
      degree_lines +=
          "  degree bound " + N[c].name + ": " + bound_str(deg) + " from " +
          std::to_string(readers[c]) + " predicate" +
          (readers[c] == 1 ? "" : "s");
      auto it = declared.find(N[c].name);
      if (it != declared.end())
        degree_lines += " (declared " + bound_str(it->second) + ")";
      degree_lines += "\n";
    }
    for (const auto &[nm, deg] : declared)
      if (!computed.count(label.at(nm)))
        degree_lines += "  degree bound " + nm +
                             ": 0, no predicate reads it (declared " +
                             bound_str(deg) + ")\n";
    cs.records_.charges = std::move(charges);
  }

  // Kinds that must not read private values.
  for (size_t id = 0; id < n0; ++id) {
    const Node &n = N[id];
    if (n.kind == Kind::kPublicCompute)
      for (size_t d : n.deps)
        if (!is_public(N[d].kind))
          fail("public_compute '" + n.name + "' reads private value '" +
               N[d].name + "'");
    if (n.kind == Kind::kPublicMessage) {
      const size_t x = n.deps.at(0);
      if (!(N[x].kind == Kind::kAdvice && phase[x] >= 1))
        fail("public_message of '" + N[x].name +
             "', which is not a late variable");
    }
  }

  // Pads reach generators only through pad copies, which the core fills
  // through a declared map; a pad copy's type follows its map.
  for (size_t id = 0; id < n0; ++id) {
    Node &n = N[id];
    if (n.kind == Kind::kAdvice)
      for (size_t d : n.deps)
        if (N[d].kind == Kind::kPad && !N[d].key_pad)
          fail("advice '" + n.name + "' lists the pad '" + N[d].name +
               "' as a dependency; a generator never reads a pad: copy it "
               "with pad_copy, which the core fills");
    if (n.kind != Kind::kPadCopy) continue;
    const size_t p = n.deps.at(0);
    if (N[p].kind != Kind::kPad)
      fail("pad_copy '" + n.name + "' copies '" + N[p].name +
           "', which is not a pad");
    if (n.copy_same_field && N[p].fobj != n.fobj)
      fail("pad_copy '" + n.name + "' maps within one field, but the pad '" +
           N[p].name + "' lies in another field");
    if (n.copy_keeps_space) {
      const Space s = cs.pad_space(p);
      n.type = s == Space::kField      ? Type{Base::kField}
               : s == Space::kSubfield ? Type{Base::kSubfield, N[p].pad_degree}
                                       : Type{Base::kBit};
    }
  }

  // Late variables and their pads.
  std::vector<long> pad_of(n0, -1);
  std::map<size_t, size_t> pad_uses;
  for (size_t id = 0; id < n0; ++id) {
    const Node &n = N[id];
    if (n.kind == Kind::kPad) pad_uses[id] = 0;
    if (n.kind != Kind::kAdvice) continue;
    if (phase[id] == 0) {
      if (n.masked_by >= 0)
        fail("'" + n.name + "' is phase 0 and is committed; masked_by "
             "applies to late values only");
      continue;
    }
    if (n.masked_by >= 0) {
      const size_t p = static_cast<size_t>(n.masked_by);
      if (N[p].kind != Kind::kPad)
        fail("'" + n.name + "' is masked_by '" + N[p].name +
             "', which is not a pad");
      if (N[p].domain != n.domain || N[p].n != n.n)
        fail("pad of '" + n.name + "' has another domain or length");
      pad_of[id] = n.masked_by;
    }
  }
  // Fresh pads for late values without masked_by.
  for (size_t id = 0; id < n0; ++id) {
    if (!(N[id].kind == Kind::kAdvice && phase[id] >= 1) || pad_of[id] >= 0)
      continue;
    Node p;
    p.kind = Kind::kPad;
    p.name = "pad(" + N[id].name + ")";
    p.domain = N[id].domain;
    p.field = N[id].field;
    p.fobj = N[id].fobj;
    p.n = N[id].n;
    p.pad_space = masking_space(N[id].type);
    p.pad_degree = masking_degree(N[id].type);
    p.auto_pad = true;
    N.push_back(std::move(p));
    phase.push_back(0);
    pad_of.push_back(-1);
    pad_of[id] = static_cast<long>(N.size() - 1);
    pad_uses[N.size() - 1] = 0;
  }
  // Pad ownership and pad types.
  for (size_t id = 0; id < n0; ++id) {
    if (pad_of[id] < 0) continue;
    const size_t p = static_cast<size_t>(pad_of[id]);
    if (++pad_uses[p] > 1)
      fail("pad '" + N[p].name + "' masks more than one message");
    const Space want = N[id].domain < 0
                           ? masking_space(N[id].type)
                           : cs.domains_.at(N[id].domain)
                                 ->resolve(masking_space(N[id].type));
    const Space have = cs.pad_space(p);
    if (want != have)
      fail(std::string("a pad uniform over the ") + space_name(have) +
           " space cannot mask the " + type_name(N[id].type) + " value '" +
           N[id].name + "', whose masking space is the " + space_name(want) +
           " space");
    // In the subfield space, the pad is uniform in the value's own
    // subfield (a packing-tree node of its domain).
    if (want == Space::kSubfield &&
        N[p].pad_degree != masking_degree(N[id].type))
      fail("a pad uniform over the subfield " +
           type_name(Type{Base::kSubfield, N[p].pad_degree}) +
           " cannot mask the " + type_name(N[id].type) + " value '" +
           N[id].name + "'");
  }
  // A key pad (Node::key_pad) masks no message; every other pad masks one.
  for (const auto &[p, uses] : pad_uses) {
    if (N[p].key_pad && uses != 0)
      fail("key pad '" + N[p].name + "' masks a message");
    if (!N[p].key_pad && uses == 0)
      fail("pad '" + N[p].name + "' masks no message");
  }

  // Messages: late variables by phase, then declaration order.
  std::vector<size_t> messages;
  for (size_t id = 0; id < n0; ++id)
    if (pad_of[id] >= 0) messages.push_back(id);
  std::stable_sort(messages.begin(), messages.end(),
                   [&](size_t a, size_t b) { return phase[a] < phase[b]; });

  size_t K = 0;
  for (size_t id = 0; id < N.size(); ++id) K = std::max(K, phase[id]);

  cs.gens_.resize(N.size());  // auto pads have no closures
  cs.plan_.nodes = &cs.nodes_;
  cs.plan_.options = options;
  cs.plan_.phase = phase;
  cs.plan_.pad_of = pad_of;
  {
    std::map<std::string, size_t> challenge;
    for (size_t id = 0; id < n0; ++id)
      if (N[id].kind == Kind::kChallenge) challenge[N[id].name] = id;
    for (const auto &ch : cs.records_.charges) {
      auto it = challenge.find(ch.label);
      if (it == challenge.end()) continue;
      const Node &n = N[it->second];
      // The set a challenge avoids is at most the part of its degree that
      // is not its exact numerator (the range lookups' tables).
      cs.plan_.charges.push_back(
          {ch.label, phase[it->second], n.field, n.fobj,
           ch.exact.value_or(ch.degree), ch.copies,
           ch.exact ? ch.degree - *ch.exact : Bound(0)});
    }
    cs.plan_.mac_keys = cs.records_.mac_keys;
    // Report only (CompilePlan::reach): per field, the least numerator its
    // phases reach when every amplifier is drawn twice, and when every one
    // but the costly ones is. A challenge of an amplifier, or one already
    // drawn twice, counts in the phase's one unit; a MAC key counts 1 (the
    // charge of independent chunk keys, which a format with
    // CompileProfile::independent_mac_keys has; under a format without it
    // the key's charge is its chunks and this report states what the
    // format would reach with the flag); every other challenge its
    // numerator (one more when it avoids a set).
    {
      std::map<std::string, bool> amplified;
      for (const auto &a : s.amplifiers())
        for (size_t c : a.challenges) amplified[N[c].name] = a.costly;
      // The key of the MAC <name> is the challenge <name>.beta.
      std::set<std::string> mac_key;
      for (const auto &m : cs.records_.mac_keys)
        mac_key.insert(m.name + ".beta");
      struct Sum {
        Bound fixed = 0, costly = 0;
        bool cheap = false;
        Bound worst_fixed = 0, worst_costly = 0;
        std::string fixed_label, costly_label;
      };
      std::map<std::tuple<size_t, const void *, size_t>, Sum> sums;
      for (const auto &c : cs.plan_.charges) {
        Sum &u = sums[{c.field, c.fobj, c.phase}];
        // A later copy's challenge is named after the first copy's.
        const std::string base = c.label.substr(0, c.label.find('#'));
        const auto am = amplified.find(base);
        const Bound n =
            bound_add(c.exact, Bound(c.excluded != Bound(0) ? 1 : 0));
        if (am != amplified.end() && am->second) {
          if (base != c.label) continue;
          u.costly = bound_add(u.costly, n);
          if (n > u.worst_costly) {
            u.worst_costly = n;
            u.costly_label = c.label;
          }
        } else if (am != amplified.end() || c.copies > 1) {
          u.cheap = true;
        } else {
          const Bound m = mac_key.count(c.label) != 0 ? Bound(1) : n;
          u.fixed = bound_add(u.fixed, m);
          if (m > u.worst_fixed) {
            u.worst_fixed = m;
            u.fixed_label = c.label;
          }
        }
      }
      std::map<std::pair<size_t, const void *>, CompilePlan::PhaseReach> reach;
      for (const auto &[key, u] : sums) {
        const size_t ph = std::get<2>(key);
        auto name = [&](const std::string &label, const Bound &n) {
          return "phase " + std::to_string(ph) +
                 (label.empty()
                      ? std::string(", its challenges at two draws")
                      : ", the challenge '" + label + "' of numerator " +
                            bound_str(n));
        };
        const Bound unit(1);
        const bool any = u.cheap || u.costly > Bound(0);
        const Bound all = bound_add(u.fixed, any ? unit : Bound(0));
        const Bound cheap =
            bound_add(bound_add(u.fixed, u.costly), u.cheap ? unit : Bound(0));
        CompilePlan::PhaseReach &r = reach[{std::get<0>(key), std::get<1>(key)}];
        r.field = std::get<0>(key);
        r.fobj = std::get<1>(key);
        if (all > r.floor_all) {
          r.floor_all = all;
          r.round_all = name(u.fixed_label, u.worst_fixed);
        }
        if (cheap > r.floor_cheap) {
          r.floor_cheap = cheap;
          r.round_cheap = u.worst_costly > u.worst_fixed
                              ? name(u.costly_label, u.worst_costly)
                              : name(u.fixed_label, u.worst_fixed);
        }
      }
      for (const auto &[key, r] : reach) cs.plan_.reach.push_back(r);
    }
    // A later copy's challenges are drawn in the first copy's phase: the
    // copies are one verifier message.
    for (const auto &st : cs.records_.strengthened)
      for (size_t i = 0; i < st.challenges.size(); ++i) {
        const auto a = challenge.find(st.challenges[i]);
        const auto b = challenge.find(st.redraws[i]);
        if (a == challenge.end() || b == challenge.end() ||
            phase[a->second] != phase[b->second])
          fail("challenge '" + st.redraws[i] + "', a second draw of '" +
               st.challenges[i] + "', is not drawn in its phase");
      }
  }
  for (const DomainBase<S> *d : cs.domains_)
    for (size_t x : d->bound_ids()) {
      if (N[x].domain != d->index)
        fail("'" + N[x].name + "' is bound in domain " + d->name +
             ", which does not own it");
      cs.plan_.bound.insert(x);
    }
  cs.K_ = K;
  cs.messages_ = messages;

  phase_region.reset();
  phase_region.emplace(compiler::compile_times_on() ? "identity" : "");
  // Each field's identity bytes (FieldValues::identity), once per field
  // object: the key and the description write them for every node.
  std::map<std::pair<size_t, const void *>, std::vector<uint8_t>> identities;
  auto field_identity = [&](const Node &n) -> const std::vector<uint8_t> & {
    static const std::vector<uint8_t> none;
    if (n.kind == Kind::kHostInput) return none;
    auto [it, fresh] = identities.try_emplace({n.field, n.fobj});
    if (fresh)
      it->second = with_field<S>(n, [](const auto &f) {
        return FieldValues<std::decay_t<decltype(f)>>::identity(f);
      });
    return it->second;
  };
  // The compile profile's identity, and the skeleton of the nodes after
  // pad allocation (each node's kind, name, field, domain, length, type,
  // phase, pad and dependencies): what a runtime file records of the system
  // it holds, and its loader checks against the system loading it.
  {
    std::vector<uint8_t> &k = cs.profile_identity_;
    const auto &lw = s.lowered_with();
    put_str(k, typeid(S).name());
    put_str(k, cs.label_);
    put_u64(k, lw ? 1 : 0);
    if (lw) {
      put_str(k, lw->name);
      put_u64(k, lw->version);
      put_str(k, lw->param_set);
      put_u64(k, lw->range.version);
      put_str(k, lw->range.name);
      put_u64(k, lw->odd_mac_field_bits);
      put_u64(k, (lw->canonical_columns ? 1 : 0) | (lw->seal ? 2 : 0) |
                     (lw->unsound_no_mac ? 4 : 0) |
                     (lw->unsound_per_chunk_mac ? 8 : 0) |
                     (lw->mac_modular_tail ? 16 : 0) |
                     (lw->test_mac_unchecked_bits ? 32 : 0) |
                     (lw->independent_mac_keys ? 64 : 0) |
                     (lw->exponent_link ? 128 : 0));
      put_u64(k, lw->test_lookup_reader);
      put_u64(k, lw->test_mac_tail_dropped_rows.size());
      for (size_t i : lw->test_mac_tail_dropped_rows) put_u64(k, i);
      put_u64(k, lw->mac_bases.size());
    }
    put_u64(k, fork::kSealVersion);
    put_u64(k, cs.domains_.size());
    for (const auto &d : cs.domains_) d->describe_profile(k);
    // Stored and compared as its SHA-256.
    {
      std::vector<uint8_t> hk(SHA256::kDigestSize);
      SHA256 hi;
      hi.Update(k.data(), k.size());
      hi.DigestData(hk.data());
      k = std::move(hk);
    }
    std::vector<uint8_t> sk;
    SHA256 sh;
    put_u64(sk, N.size());
    for (size_t id = 0; id < N.size(); ++id) {
      const Node &n = N[id];
      if (sk.size() >= (size_t(1) << 20)) {
        sh.Update(sk.data(), sk.size());
        sk.clear();
      }
      put_u64(sk, static_cast<uint64_t>(n.kind) |
                      (static_cast<uint64_t>(n.type.base) << 8) |
                      (static_cast<uint64_t>(n.type.degree) << 16));
      put_str(sk, n.name);
      put_u64(sk, n.field);
      put_u64(sk, static_cast<uint64_t>(n.domain + 1));
      put_u64(sk, n.n);
      put_u64(sk, phase[id]);
      put_u64(sk, static_cast<uint64_t>(pad_of[id] + 1));
      put_u64(sk, n.deps.size());
      for (size_t d : n.deps) put_u64(sk, d);
    }
    sh.Update(sk.data(), sk.size());
    sh.DigestData(cs.skeleton_.data());
  }

  // Loading (OPTIONS.runtime): the runtime file's header names this
  // system, under this profile and compiler, with these nodes; its realized
  // program and its domains' stored state build the domains, and the
  // system takes its digest. Any mismatch refuses the file.
  const compiler::RuntimeFile *rt = options.runtime.get();
  // The realized program the domains are built from (the runtime file's
  // when loading).
  std::shared_ptr<const ir::Program> program;
  std::vector<uint8_t> program_bytes;
  if (rt != nullptr) {
    phase_region.reset();
    phase_region.emplace(compiler::compile_times_on() ? "runtime file" : "");
    auto refuse = [&](const std::string &why) {
      throw RuntimeFileError("runtime file for system " + s.system_name() +
                             ": " + why);
    };
    // The rate run's request scan (diagnostics::Options::rate_requests)
    // records what the placement rule asks, which a load does not run.
    if (!diagnostics::options().rate_requests.empty())
      refuse("a rate request scan needs a compile, not a load");
    compiler::ByteReader h = rt->at("header").reader();
    const std::string compiler_digest = h.str();
    const std::vector<uint8_t> identity = h.blob();
    const uint8_t *skeleton = h.bytes(SHA256::kDigestSize);
    const uint64_t nodes = h.u64();
    cs.digest_ = h.blob();
    if (!h.done() || skeleton == nullptr) refuse("a malformed header");
    if (compiler_digest != kCompilerDigest)
      refuse("written by another compiler build (compiler digest " +
             compiler_digest + ", this build's " + kCompilerDigest + ")");
    if (identity != cs.profile_identity_)
      refuse("written for another system, field set, compile profile, domain "
             "profile or declarations");
    if (nodes != N.size() ||
        std::memcmp(skeleton, cs.skeleton_.data(), SHA256::kDigestSize) != 0)
      refuse("written for another relation (its nodes differ from the "
             "system's)");
    if (cs.digest_.size() != Hash::kDigestSize) refuse("a malformed digest");
    {
      GH_COMPILE_REGION("read realized program");
      const auto &e = rt->at("program");
      auto bytes = compiler::zstd_unpack(e.ptr(), e.size);
      if (!bytes) refuse("its realized program does not decompress");
      auto prog = ir::read_program(*bytes);
      if (!prog) refuse("its realized program does not read");
      if (prog->realizations.size() != cs.domains_.size())
        refuse("another number of domains");
      program = std::make_shared<const ir::Program>(std::move(*prog));
      program_bytes = std::move(*bytes);
    }
  }

  // Builds each domain, from PROG when given (DomainSource; otherwise its
  // compiler decides and emits), and marks the bit views nobody reads.
  auto build_domains = [&](const ir::Program *prog,
                           const std::vector<std::unique_ptr<
                               CompiledDomainBase<S>>> *donors = nullptr) {
    cs.compiled_.clear();
    cs.plan_.unread.clear();
    cs.plan_.unread_flag.clear();
    for (size_t i = 0; i < cs.domains_.size(); ++i) {
      GH_COMPILE_REGION("domain " + cs.domains_[i]->name);
      const DomainSource src{prog, i,
                             donors == nullptr ? nullptr
                                               : (*donors).at(i).get(),
                             rt, "domain" + std::to_string(i) + "."};
      cs.compiled_.push_back(
          cs.domains_[i]->compile(cs.plan_, prog == nullptr ? nullptr : &src));
    }
    std::set<size_t> read;
    for (const auto &c : cs.compiled_)
      for (size_t id : c->views_read()) read.insert(id);
    for (const Node &n : N)
      for (size_t d : n.deps) read.insert(d);
    for (size_t id = 0; id < N.size(); ++id)
      if (N[id].kind == Kind::kBitView && !read.count(id))
        cs.plan_.mark_unread(id);
  };
  // Why some domain did not build from the program ("" when all did).
  auto misfit = [&]() -> std::string {
    for (size_t i = 0; i < cs.compiled_.size(); ++i)
      if (!cs.compiled_[i]->loaded())
        return "domain " + cs.domains_[i]->name +
               " does not build from its realized program: " +
               cs.compiled_[i]->misfit();
    return "";
  };
  // A fresh compile: each domain's compiler, the realized program built
  // from them, and the domains built from it, as on a hit.
  auto compile_fresh = [&] {
    build_domains(nullptr);
    {
      GH_COMPILE_REGION("realized program");
      ir::Program p = compiler::build_ir(cs);
      for (size_t i = 0; i < cs.compiled_.size(); ++i) {
        auto r = cs.compiled_[i]->realization();
        if (!r)
          fail("the circuit of domain " + cs.domains_[i]->name +
               " does not fit its realization record");
        p.realizations.push_back(std::move(*r));
      }
      program = std::make_shared<const ir::Program>(std::move(p));
    }
    GH_COMPILE_REGION("realize");
    // The compilers donate their batch kernels (DomainSource::donor).
    std::vector<std::unique_ptr<CompiledDomainBase<S>>> compilers =
        std::move(cs.compiled_);
    build_domains(program.get(), &compilers);
    const std::string why = misfit();
    if (!why.empty()) fail("compiler error: " + why);
  };
  phase_region.reset();
  phase_region.emplace(compiler::compile_times_on() ? "domains" : "");
  // Loading builds every domain from the runtime file's program and
  // stored state; one that does not fit refuses the file.
  if (rt != nullptr) {
    build_domains(program.get());
    if (const std::string why = misfit(); !why.empty())
      throw RuntimeFileError("runtime file for system " + s.system_name() +
                             ": " + why);
  } else {
    compile_fresh();
  }
  phase_region.reset();
  phase_region.emplace(compiler::compile_times_on() ? "back" : "");

  // Pad dependencies: no message
  // may depend, through any chain of reads, on its own pad or the pad of a
  // later message. A public message t = x + P depends on P. Challenges carry no
  // pad dependency.
  std::vector<std::set<size_t>> pads(N.size());
  for (size_t id = 0; id < N.size(); ++id) {
    const Node &n = N[id];
    if (n.kind == Kind::kPad) {
      pads[id].insert(id);
      continue;
    }
    if (n.kind == Kind::kChallenge) continue;
    for (size_t d : n.deps) pads[id].insert(pads[d].begin(), pads[d].end());
    if (n.kind == Kind::kPublicMessage) {
      const size_t x = n.deps.at(0);
      // The pad is allocated above, possibly after this node.
      const size_t p = static_cast<size_t>(pad_of[x]);
      pads[id].insert(p);
    }
  }
  // Public messages read auto pads with larger ids: one more pass so that
  // later readers see them.
  for (size_t id = 0; id < N.size(); ++id) {
    if (N[id].kind == Kind::kChallenge || N[id].kind == Kind::kPad) continue;
    for (size_t d : N[id].deps) pads[id].insert(pads[d].begin(), pads[d].end());
  }
  // Message order: late variables by (phase, declaration).
  std::map<size_t, size_t> msg_of_pad;
  for (size_t j = 0; j < messages.size(); ++j)
    msg_of_pad[static_cast<size_t>(pad_of[messages[j]])] = j;
  auto check_message = [&](size_t j, const std::string &what,
                           const std::set<size_t> &dep_pads) {
    for (size_t p : dep_pads) {
      // A key pad masks no message: drawn before every message.
      if (N[p].key_pad) continue;
      const size_t k = msg_of_pad.at(p);
      if (k == j) fail("message " + what + " depends on its own pad '" +
                       N[p].name + "'");
      if (k > j)
        fail("message " + what + " depends on the pad '" + N[p].name +
             "' of the later message '" + N[messages[k]].name + "'");
    }
  };
  for (size_t j = 0; j < messages.size(); ++j)
    check_message(j, "'" + N[messages[j]].name + "'", pads[messages[j]]);
  // A generator that is not a message reads a pad (through pad copies and
  // what is computed from them) only after the pad's message is formed: the
  // prover runs generators in (phase, declaration) order and forms each
  // message right after its value. A pad copy itself is filled by the core.
  for (size_t id = 0; id < n0; ++id) {
    if (N[id].kind != Kind::kAdvice || pad_of[id] >= 0) continue;
    for (size_t p : pads[id]) {
      if (N[p].key_pad) continue;
      const size_t m = messages[msg_of_pad.at(p)];
      if (phase[m] > phase[id] || (phase[m] == phase[id] && m > id))
        fail("generator '" + N[id].name + "' reads the pad '" + N[p].name +
             "' of the message '" + N[m].name + "', which is formed after "
             "it; a generator reads a pad (through pad_copy) only after the "
             "pad's message");
    }
  }
  // The other masked messages pass the check by construction. Each
  // domain's batch reductions, GKR reduction and packing measurements come
  // after every late message in the transcript, so every graph pad they
  // depend on masks an earlier message. Their own pads (batch pads, GKR
  // pads, packing masks) are core-internal: drawn fresh per proof, never
  // graph nodes, and read by no generator.

  // System description and digest.
  const auto &scopes = s.graph().scopes;
  auto describe = [&] {
    // The description's bytes go to the hash a megabyte at a time. A
    // domain writes its description whole, which can exceed what one
    // SHA256::Update takes (INT_MAX bytes: the Keccak comparison's perms
    // preset at 256 permutations, its output words as affine rows), so
    // flush hashes it in pieces of a megabyte; the digest is the same.
    std::vector<uint8_t> descr;
    Hash h;
    auto flush = [&] {
      constexpr size_t kPiece = size_t(1) << 20;
      for (size_t at = 0; at < descr.size(); at += kPiece)
        h.Update(descr.data() + at, std::min(kPiece, descr.size() - at));
      descr.clear();
    };
    cs.public_inputs_.clear();
    put_str(descr, cs.label_);
    put_u64(descr, N.size());
    for (size_t id = 0; id < N.size(); ++id) {
      const Node &n = N[id];
      if (descr.size() >= (size_t(1) << 20)) flush();
      put_u64(descr, static_cast<uint64_t>(n.kind));
      put_str(descr, n.name);
      // A host input has bytes, no field.
      const std::vector<uint8_t> &field = field_identity(n);
      put_u64(descr, field.size());
      descr.insert(descr.end(), field.begin(), field.end());
      put_u64(descr, static_cast<uint64_t>(n.domain + 1));
      put_u64(descr, n.n);
      // A statement bound sets bit 24 and follows as two words: a system
      // without one keeps its description.
      put_u64(descr, static_cast<uint64_t>(n.type.base) |
                         (static_cast<uint64_t>(n.type.degree) << 8) |
                         (n.stmt_bound != 0 ? uint64_t(1) << 24 : 0));
      if (n.stmt_bound != 0) {
        put_u64(descr, static_cast<uint64_t>(n.stmt_bound));
        put_u64(descr, static_cast<uint64_t>(n.stmt_bound >> 64));
      }
      put_u64(descr, phase[id]);
      put_u64(descr, static_cast<uint64_t>(pad_of[id] + 1));
      // A subfield pad's degree in the second byte: 0 (the designated
      // subfield) leaves the description of every earlier system unchanged.
      // A zero pad (Node::zero_pad) sets bit 24 and a key pad
      // (Node::key_pad) bit 25: unset in every earlier system.
      put_u64(descr, static_cast<uint64_t>(n.pad_space) |
                         (static_cast<uint64_t>(n.pad_degree) << 8) |
                         (n.zero_pad ? uint64_t(1) << 24 : 0) |
                         (n.key_pad ? uint64_t(1) << 25 : 0) |
                         (n.msg_range != 0 ? uint64_t(1) << 26 : 0));
      // An integer message's range, only when declared.
      if (n.msg_range != 0) put_u64(descr, n.msg_range);
      put_u64(descr, n.deps.size());
      for (size_t d : n.deps) put_u64(descr, d);
      put_u64(descr, n.tests.size());
      for (size_t t : n.tests) put_u64(descr, t);
      put_str(descr, n.sampler);
      // The values a challenge's excluded set reads: only for the sampler
      // "field-minus-tables", so every other description is unchanged.
      if (!n.excludes.empty()) {
        put_u64(descr, n.excludes.size());
        for (size_t x : n.excludes) put_u64(descr, x);
      }
      put_u64(descr, n.descr.size());
      descr.insert(descr.end(), n.descr.begin(), n.descr.end());
      if (n.kind == Kind::kPublicInput) cs.public_inputs_.push_back(id);
    }
    for (const auto &c : cs.compiled_) {
      flush();
      c->describe(descr);
    }
    // The compile profile and each lowering's description.
    put_str(descr, s.lowered_with() ? s.lowered_with()->name : std::string());
    put_u64(descr, s.lowered_with() ? s.lowered_with()->version : 0);
    // The parameter set's label, when the compile profile has one.
    if (s.lowered_with() && !s.lowered_with()->param_set.empty()) {
      put_str(descr, "profile.param_set");
      put_str(descr, s.lowered_with()->param_set);
    }
    // The proof format's departures from the published one, each by name
    // when the compile profile sets it.
    if (cs.canonical_columns_) put_str(descr, "profile.canonical_columns");
    if (cs.seal_) {
      put_str(descr, "profile.seal");
      put_u64(descr, fork::kSealVersion);
    }
    if (s.lowered_with() && s.lowered_with()->mac_modular_tail) {
      put_str(descr, "profile.mac_modular_tail");
      put_u64(descr, s.lowered_with()->test_mac_tail_dropped_rows.size());
      for (size_t i : s.lowered_with()->test_mac_tail_dropped_rows)
        put_u64(descr, i);
    }
    // The link in the exponent, with the schedule a linked system takes
    // (kLinkScheduleVersion).
    if (s.lowered_with() && s.lowered_with()->exponent_link) {
      put_str(descr, "profile.exponent_link");
      put_u64(descr, kLinkScheduleVersion);
    }
    // Tests only: the MAC without its requirement of a Boolean constraint
    // on the odd side.
    if (s.lowered_with() && s.lowered_with()->test_mac_unchecked_bits)
      put_str(descr, "profile.test_mac_unchecked_bits");
    if (s.lowered_with() && s.lowered_with()->test_lookup_reader != 0) {
      put_str(descr, "profile.test_lookup_reader");
      put_u64(descr, s.lowered_with()->test_lookup_reader);
    }
    put_u64(descr, s.summaries().size());
    for (const auto &[nm, sum] : s.summaries()) {
      put_str(descr, nm);
      put_u64(descr, sum.descr.size());
      descr.insert(descr.end(), sum.descr.begin(), sum.descr.end());
    }
    // The scopes, names and parameters (absent from a system without one, so
    // its description is unchanged; the encoding stays injective because
    // every earlier part is self-delimiting).
    if (!scopes.empty()) {
      put_u64(descr, scopes.size());
      for (const auto &[nm, params] : scopes) {
        put_str(descr, nm);
        put_u64(descr, params.size());
        descr.insert(descr.end(), params.begin(), params.end());
      }
    }
    flush();
    cs.digest_.resize(Hash::kDigestSize);
    h.DigestData(cs.digest_.data());
  };
  phase_region.reset();
  phase_region.emplace(compiler::compile_times_on() ? "describe and digest" : "");
  // A loaded system takes the runtime file's digest (read above): it is
  // the digest of the system the file was written from.
  if (rt == nullptr) {
    describe();
  } else {
    cs.public_inputs_.clear();
    for (size_t id = 0; id < N.size(); ++id)
      if (N[id].kind == Kind::kPublicInput) cs.public_inputs_.push_back(id);
  }
  phase_region.reset();

  // The system keeps the realized program's bytes, not the program: the
  // domains are built, and a prover or verifier reads it no more.
  cs.loaded_ = rt != nullptr;
  cs.program_bytes_ =
      rt != nullptr ? std::move(program_bytes) : ir::write_program(*program);
  program.reset();
  if (compiler::compile_times_on())
    std::fprintf(stderr, "GH_RUNTIME system=%s outcome=%s\n",
                 s.system_name().c_str(), rt != nullptr ? "loaded" : "compiled");
  phase_region.emplace(compiler::compile_times_on() ? "report" : "");
  // Compile report.
  std::ostringstream o;
  o << "system " << s.system_name() << ": phases 1.." << K << "\n";
  if (s.lowered_with())
    o << "  profile " << s.lowered_with()->name << " v"
      << s.lowered_with()->version << "\n";
  for (const auto &[nm, sum] : s.summaries()) {
    o << "  lowering " << nm << "\n";
    for (const auto &l : sum.report) o << "    " << l << "\n";
  }
  for (const auto &c : cs.compiled_) o << c->report();
  // Report only: the highest per-round target every domain reaches under
  // its strengthening policy (DomainPlan::reach_half), and the domain and
  // round that bind it.
  {
    size_t best = 0;
    std::string where;
    for (size_t i = 0; i < cs.compiled_.size(); ++i) {
      const DomainPlan p = cs.compiled_[i]->plan();
      if (p.reach_half == 0 || (best != 0 && p.reach_half >= best)) continue;
      best = p.reach_half;
      where = "domain " + cs.domains_[i]->name + ", " + p.reach_round + " (" +
              std::to_string(p.reach_num) + "/|K|)";
    }
    if (best != 0)
      o << "  highest per-round target the system reaches under its "
           "strengthening policy: 2^-"
        << double(best) / 2 << ", bound by " << where << "\n";
  }
  // Node lines grouped by scope: the root's, then each scope's in
  // declaration order (a node belongs to the longest scope prefixing its
  // name).
  std::vector<int> scope_of(N.size(), -1);
  for (size_t id = 0; id < N.size(); ++id) {
    size_t best = 0;
    for (size_t k = 0; k < scopes.size(); ++k) {
      const std::string pre = scopes[k].first + ".";
      if (N[id].name.rfind(pre, 0) == 0 && pre.size() > best) {
        best = pre.size();
        scope_of[id] = int(k);
      }
    }
  }
  std::vector<size_t> order;
  for (int k = -1; k < int(scopes.size()); ++k)
    for (size_t id = 0; id < N.size(); ++id)
      if (scope_of[id] == k) order.push_back(id);
  int printed_scope = -1;
  for (size_t id : order) {
    const Node &n = N[id];
    if (scope_of[id] != printed_scope) {
      printed_scope = scope_of[id];
      o << "  scope " << scopes[size_t(printed_scope)].first << "\n";
    }
    o << "  [" << id << "] " << kind_name(n.kind) << " " << n.name;
    if (n.domain >= 0) o << " @" << cs.domains_[n.domain]->name;
    o << " n=" << n.n;
    if (n.kind == Kind::kPad)
      o << " space=" << space_name(n.pad_space)
        << (n.pad_degree != 0 ? " GF<" + std::to_string(n.pad_degree) + ">"
                              : std::string())
        << (n.auto_pad ? " (auto)" : "") << (n.zero_pad ? " (zero)" : "")
        << (n.key_pad ? " (key)" : "");
    else if (n.kind != Kind::kChallenge && !is_public(n.kind) &&
             n.kind != Kind::kHostInput)
      o << " type=" << type_name(n.type);
    if (n.cached) o << " cached (setup)";
    if (n.stmt_bound != 0) o << " bound=" << bound_str(n.stmt_bound);
    // Subfield membership comes from the domain's relative packing and its
    // subfield step; a domain without them commits no subfield cell.
    const bool subfield =
        n.kind == Kind::kPad
            ? cs.pad_space(id) == Space::kSubfield
            : (n.kind != Kind::kChallenge && !is_public(n.kind) &&
               n.type.base == Base::kSubfield);
    if (subfield)
      o << " checked (Subfield membership: relative packing)";
    o << " phase=" << phase[id];
    if (cs.plan_.late(id)) o << " LATE pad=" << pad_of[id];
    if (n.kind == Kind::kChallenge) {
      o << " sampler=" << n.sampler << " field=";
      const DomainBase<S> *fd = nullptr;
      for (const DomainBase<S> *d : cs.domains_)
        if (d->field_id == n.field && d->fobj == n.fobj) {
          fd = d;
          break;
        }
      if (fd)
        o << fd->field_name();
      else
        o << "#" << n.field;
      o << " by=" << n.origin << " tests=";
      for (size_t i = 0; i < n.tests.size(); ++i)
        o << (i ? "," : "") << n.tests[i];
    }
    o << "\n";
  }
  o << degree_lines;
  size_t late_bytes = 0;
  for (size_t x : messages) late_bytes += cs.msg_bytes(x);
  o << "  late-variable bytes: " << late_bytes << " in " << messages.size()
    << " messages\n";
  cs.report_ = o.str();
  // The compile_report switch (util/diagnostics.h) prints each compiled
  // system's report.
  if (diagnostics::options().compile_report)
    std::fprintf(stderr, "GH_REPORT_BEGIN\n%sGH_REPORT_END\n",
                 cs.report_.c_str());
  return owner;
}

namespace internal {
// compile(S, OPTIONS) as the process asks for it, when OPTIONS name no
// runtime file: under the process's runtime-file directory
// (compile_options.h), the system loaded from its file there, or compiled
// and its file written there; under the test switch runtime_roundtrip
// (compiler/test_switches.h), the system loaded from its own runtime file;
// otherwise compiled. compile(S) and compile(S, P, OPTIONS) take this path.
template <class Hash, class... Fs>
std::unique_ptr<BasicCompiledSystem<FieldSet<Hash, Fs...>>> compile_in_process(
    const BasicConstraintSystem<Hash, Fs...> &s, const CompileOptions &options) {
  const RuntimeDirectory &rd = runtime_directory();
  if (options.runtime == nullptr && !rd.dir.empty()) {
    const std::string path = runtime_path(rd.dir, s.system_name());
    if (rd.load) {
      CompileOptions o = options;
      o.runtime = std::make_shared<const compiler::RuntimeFile>(
          compiler::RuntimeFile::read(path));
      auto cs = compile(s, o);
      cs->runtime_bytes_ = o.runtime->file_size();
      return cs;
    }
    auto cs = compile(s, options);
    cs->runtime_bytes_ = write_runtime_file(*cs, path);
    return cs;
  }
  if (options.runtime == nullptr &&
      compiler::test_switches().runtime_roundtrip) {
    const auto fresh = compile(s, options);
    CompileOptions o = options;
    o.runtime = std::make_shared<const compiler::RuntimeFile>(
        compiler::RuntimeFile::parse(runtime_file(*fresh).bytes()));
    return compile(s, o);
  }
  return compile(s, options);
}
}  // namespace internal

// compile(S, OPTIONS) with default options (internal::compile_in_process:
// the process's runtime-file directory applies).
template <class Hash, class... Fs>
std::unique_ptr<BasicCompiledSystem<FieldSet<Hash, Fs...>>> compile(
    const BasicConstraintSystem<Hash, Fs...> &s) {
  return internal::compile_in_process(s, CompileOptions{});
}

// Lowers S in place under the profile P, once per system, and compiles it
// with OPTIONS. A second call with the same profile (name, version,
// unsound_no_mac, unsound_per_chunk_mac, canonical_columns, seal) reuses
// the lowered system; a different profile is a CompileError.
template <class Hash, class... Fs>
std::unique_ptr<BasicCompiledSystem<FieldSet<Hash, Fs...>>> compile(
    BasicConstraintSystem<Hash, Fs...> &s, const CompileProfile &p,
    const CompileOptions &options) {
  using S = FieldSet<Hash, Fs...>;
  if (!s.failure_.empty())
    fail("an earlier lowering of this system failed: " + s.failure_);
  if (s.profile_) {
    if (s.profile_->name != p.name || s.profile_->version != p.version)
      fail("system " + s.system_name() + " was lowered under the profile " +
           s.profile_->name + " v" + std::to_string(s.profile_->version) +
           "; it cannot be lowered again under " + p.name + " v" +
           std::to_string(p.version));
    if (s.profile_->unsound_no_mac != p.unsound_no_mac)
      fail("system " + s.system_name() + " was lowered " +
           (s.profile_->unsound_no_mac ? "with" : "without") +
           " the MAC ablation; it cannot be lowered again " +
           (p.unsound_no_mac ? "with" : "without") + " it");
    if (s.profile_->unsound_per_chunk_mac != p.unsound_per_chunk_mac)
      fail("system " + s.system_name() + " was lowered " +
           (s.profile_->unsound_per_chunk_mac ? "with" : "without") +
           " the per-chunk MAC ablation; it cannot be lowered again " +
           (p.unsound_per_chunk_mac ? "with" : "without") + " it");
    if (s.profile_->canonical_columns != p.canonical_columns)
      fail("system " + s.system_name() + " was lowered " +
           (s.profile_->canonical_columns ? "with" : "without") +
           " the canonical coding of the opened columns; it cannot be "
           "lowered again " +
           (p.canonical_columns ? "with" : "without") + " it");
    if (s.profile_->seal != p.seal)
      fail("system " + s.system_name() + " was lowered " +
           (s.profile_->seal ? "with" : "without") +
           " the seal; it cannot be lowered again " +
           (p.seal ? "with" : "without") + " it");
    if (s.profile_->mac_modular_tail != p.mac_modular_tail ||
        s.profile_->test_mac_tail_dropped_rows != p.test_mac_tail_dropped_rows)
      fail("system " + s.system_name() + " was lowered " +
           (s.profile_->mac_modular_tail ? "with" : "without") +
           " the MAC's modular tail; it cannot be lowered again " +
           (p.mac_modular_tail ? "with" : "without") + " it");
    if (s.profile_->exponent_link != p.exponent_link)
      fail("system " + s.system_name() + " was lowered " +
           (s.profile_->exponent_link ? "with" : "without") +
           " the link in the exponent; it cannot be lowered again " +
           (p.exponent_link ? "with" : "without") + " it");
    if (s.profile_->test_mac_unchecked_bits != p.test_mac_unchecked_bits)
      fail("system " + s.system_name() + " was lowered " +
           (s.profile_->test_mac_unchecked_bits ? "without" : "with") +
           " the MAC's requirement of a Boolean constraint; it cannot be "
           "lowered again " +
           (p.test_mac_unchecked_bits ? "without" : "with") + " it");
    if (s.profile_->independent_mac_keys != p.independent_mac_keys)
      fail("system " + s.system_name() + " was lowered " +
           (s.profile_->independent_mac_keys ? "with" : "without") +
           " independent MAC keys by its profile; it cannot be lowered "
           "again " +
           (p.independent_mac_keys ? "with" : "without") + " them");
    size_t req = 0;
    for (const auto &d : s.domains()) req += d->pending_requests();
    if (req != 0 || s.pending_equalities() != 0)
      fail("system " + s.system_name() + " was lowered; its " + std::to_string(req) +
           " range requests and " + std::to_string(s.pending_equalities()) +
           " equalities declared since are not lowered");
  } else {
    s.profile_ = p;
    compiler::compile_times_system(s.system_name());
    GH_COMPILE_REGION("lowering");
    try {
      compiler::ConstraintSystemBuilder<S> b(s, *s.profile_);
      compiler::GroupedLowering<S> grouped;
      compiler::MacEqualityLowering<S> mac;
      compiler::ModLowering<S> mod(false);
      compiler::ModLowering<S> int_equal(true);
      compiler::ConvLowering<S> conv;
      compiler::PublicExprLowering<S> public_expr;
      compiler::DegreeCutLowering<S> cuts;
      compiler::RangeLowering<S> range;
      for (compiler::BasicLowering<S> *l :
           std::initializer_list<compiler::BasicLowering<S> *>{
               &grouped, &mac, &mod, &int_equal, &conv, &public_expr,
               &cuts, &range}) {
        s.lowering_ = l->name();
        const size_t first = s.graph().nodes.size();
        GH_COMPILE_REGION(l->name());
        l->rewrite(b);
        s.mutable_graph().records.lowered.push_back(
            {l->name(), first, s.graph().nodes.size()});
        s.lowering_.clear();
        if (l == &mod && !mod.ran()) continue;
        if (l == &grouped && !grouped.ran()) continue;
        if (l == &int_equal && !int_equal.ran()) continue;
        if (l == &conv && !conv.ran()) continue;
        if (l == &public_expr && !public_expr.ran()) continue;
        if (l == &cuts && !cuts.ran()) continue;
        s.summaries_.push_back({l->name(), l->summary()});
      }
      // The round target's pass over the phase challenges
      // (compiler/round_target.h), after every lowering: a system it leaves
      // as it is records nothing of it.
      {
        compiler::RoundTargetLowering<S> round_target;
        s.lowering_ = round_target.name();
        const size_t first = s.graph().nodes.size();
        GH_COMPILE_REGION(round_target.name());
        round_target.rewrite(b);
        s.lowering_.clear();
        if (round_target.ran()) {
          s.mutable_graph().records.lowered.push_back(
              {round_target.name(), first, s.graph().nodes.size()});
          s.summaries_.push_back({round_target.name(), round_target.summary()});
        }
      }
    } catch (const CompileError &e) {
      s.lowering_.clear();
      s.failure_ = e.what();
      throw;
    }
  }
  return internal::compile_in_process(
      static_cast<const BasicConstraintSystem<Hash, Fs...> &>(s), options);
}

// compile(S, P, OPTIONS) with default options.
template <class Hash, class... Fs>
std::unique_ptr<BasicCompiledSystem<FieldSet<Hash, Fs...>>> compile(
    BasicConstraintSystem<Hash, Fs...> &s, const CompileProfile &p) {
  return compile(s, p, CompileOptions{});
}

// ------------------------------------------------------- runtime file --
//
// The explicit artifact model: a compile step compiles the system and
// writes its runtime file (write_runtime_file); a prover or verifier builds
// the same relation (its nodes and closures, which no file can hold) and
// loads the file by path (load), with no compile in between. Nothing looks
// a file up: a caller names the file it loads, and tests and benches
// compile afresh or write their own.
//
// What the file holds (compiler/runtime_file.h's sections): "header", the
// compiler digest, the profile identity (the field set, the system's label
// and the compile profile), the skeleton digest of the nodes after pad
// allocation, their count and the system digest; "program", the realized
// program (zstd); and per domain its stored state
// (CompiledDomainBase::runtime_sections).
//
// What the loader checks: the file's integrity (runtime_file.h: its
// container, directory, every section's size and SHA-256, its kind and
// format), that this build's compiler digest is the file's, that the
// profile identity is the loading system's, that the loading system's
// skeleton is the file's, and that every domain builds from its stored
// state. Any failure is a RuntimeFileError: a file is used whole or not at
// all. The system then takes the file's digest, which the transcript
// absorbs; the file is trusted to be the compiler's output for the
// relation (an authentic file is a distribution concern).

// The runtime file of the compiled system CS.
template <class S>
compiler::RuntimeFile runtime_file(const BasicCompiledSystem<S> &cs) {
  compiler::RuntimeFile f;
  std::vector<uint8_t> h;
  put_str(h, kCompilerDigest);
  compiler::put_blob(h, cs.profile_identity_);
  h.insert(h.end(), cs.skeleton_.begin(), cs.skeleton_.end());
  put_u64(h, cs.nodes_.size());
  compiler::put_blob(h, cs.digest_);
  f.add("header", compiler::RuntimeRole::kBoth, std::move(h));
  f.add("program", compiler::RuntimeRole::kBoth,
        compiler::zstd_pack(cs.program_bytes_));
  for (size_t d = 0; d < cs.compiled_.size(); ++d)
    cs.compiled_[d]->runtime_sections(f, "domain" + std::to_string(d) + ".");
  return f;
}

// Writes CS's runtime file to PATH (creating its directory); returns the
// file's size. A RuntimeFileError when it cannot.
template <class S>
size_t write_runtime_file(const BasicCompiledSystem<S> &cs,
                          const std::string &path) {
  compiler::RuntimeFile f = runtime_file(cs);
  f.write(path);
  return f.file_size();
}

// Lowers S under P (as compile does) and loads it from the runtime file
// at PATH, which the compile step wrote for the same relation, profile and
// compiler build. A RuntimeFileError when the file is unreadable, malformed,
// corrupted, of another format, or another system's.
template <class Hash, class... Fs>
std::unique_ptr<BasicCompiledSystem<FieldSet<Hash, Fs...>>> load(
    BasicConstraintSystem<Hash, Fs...> &s, const CompileProfile &p,
    const std::string &path, CompileOptions options = {}) {
  options.runtime = std::make_shared<const compiler::RuntimeFile>(
      compiler::RuntimeFile::read(path));
  return compile(s, p, options);
}

// ------------------------------------------------------------- runtime --

template <class S>
class BasicPrepared {
 public:
  using Hash = typename S::Hash;
  using Transcript = BasicTranscript<Hash>;
  using Value = typename S::Value;
  using Assignment = BasicAssignment<S>;
  using ProveOptions = BasicProveOptions<S>;
  // A test hook: changes a cached public computation of this statement
  // after the setup computes it (a verifier holding another value).
  using SetupTamper = std::function<void(size_t id, Value &value)>;
  BasicPrepared(const BasicCompiledSystem<S> &cs, const Assignment &st,
                const SetupTamper &tamper = nullptr)
      : cs_(cs) {
    // Multi-threaded (the threading knob), the statement's per-element work
    // and its public computations split their chunks over a pool
    // (util/parallel.h); single-threaded, the caller's runner, none by
    // default. The values are the same in both modes.
    const auto pool = make_pool(default_multithreaded());
    std::optional<parallel::Scope> par_scope;
    if (pool) par_scope.emplace(pool.get());
    statement(st);
    if (rejected_.empty()) setup(tamper);
  }

  // The time of the setup: the cached public computations of this
  // statement (zero when every one was memoized).
  double setup_ms() const { return setup_ms_; }
  // Each cached public computation's id and its part of the setup's time
  // (its memo key's digest and, on a miss, its computation), in
  // declaration order.
  const std::vector<std::pair<size_t, double>> &setup_node_ms() const {
    return setup_nodes_;
  }

 private:
  void statement(const Assignment &st) {
    const auto &cs = cs_;
    auto reject = [&](const Node &n, long code) {
      if (!rejected_.empty() || code == kAccepted) return;
      rejected_ = n.name;
      rejected_row_ = code >= 0 ? size_t(code) : SIZE_MAX;
    };
    for (size_t id : cs.public_inputs_) {
      const Node &n = cs.nodes_[id];
      if (n.type.base == Base::kBytes) {
        // Absorbed as its bytes packed into elements of its field.
        const auto *b = st.find_bytes(id);
        if (b == nullptr || b->size() != n.n)
          throw std::runtime_error("statement value '" + n.name +
                                   "' missing or of the wrong length");
        bytes_[id] = *b;
        statement_[id] = with_field<S>(n, [&](const auto &f) {
          using F = std::decay_t<decltype(f)>;
          return Value(S::template wrap<F>(pack_bytes(f, *b)));
        });
        if (cs.gens_[id].accepts_bytes)
          reject(n, cs.gens_[id].accepts_bytes(*b));
        continue;
      }
      const Value *v = st.find(id);
      if (v == nullptr || size_of(*v) != n.n)
        throw std::runtime_error("statement value '" + n.name +
                                 "' missing or of the wrong length");
      statement_[id] = *v;
      const bool typed = with_field<S>(n, [&](const auto &f) {
        using F = std::decay_t<decltype(f)>;
        return FieldValues<F>::in_type(f, S::template get<F>(*v), n.type);
      });
      if (!typed) reject(n, kRejected);
      if (cs.gens_[id].accepts) reject(n, cs.gens_[id].accepts(*v));
      if (n.stmt_bound != 0 && !below(n, *v)) reject(n, kRejected);
    }
  }

  // Whether every coordinate of X, a value of node N, lies in N's
  // statement bound.
  bool below(const Node &n, const Value &x) const {
    return with_field<S>(n, [&](const auto &f) {
      using F = std::decay_t<decltype(f)>;
      return FieldValues<F>::below(f, S::template get<F>(x), n.stmt_bound);
    });
  }

  // The cached public computations, memoized in the compiled system by the
  // digest of the node and its dependencies' values.
  void setup(const SetupTamper &tamper) {
    using Clock = std::chrono::steady_clock;
    const auto t0 = Clock::now();
    const auto &N = cs_.nodes_;
    ValueStore<S> v(N.size());
    for (const auto &[id, x] : statement_) v.v[id] = x;
    v.bytes = bytes_;
    for (size_t id = 0; id < N.size(); ++id) {
      if (N[id].kind == Kind::kConstant && cs_.gens_[id].eval)
        v.v[id] = cs_.gens_[id].eval(v);
      if (!N[id].cached) continue;
      const auto tn = Clock::now();
      Hash h;
      std::vector<uint8_t> key;
      put_u64(key, id);
      for (size_t d : N[id].deps) {
        const auto b = with_field<S>(N[d], [&](const auto &f) {
          using F = std::decay_t<decltype(f)>;
          return FieldValues<F>::bytes(f, S::template get<F>(v.value(d)));
        });
        put_u64(key, b.size());
        key.insert(key.end(), b.begin(), b.end());
      }
      h.Update(key.data(), key.size());
      std::vector<uint8_t> dg(Hash::kDigestSize);
      h.DigestData(dg.data());
      auto it = cs_.memo_.find(dg);
      if (it == cs_.memo_.end()) {
        typename S::Value x;
        // A computation that refuses the statement: a malformed statement,
        // not memoized.
        try {
          x = cs_.gens_[id].eval(v);
        } catch (const StatementRefused &) {
          rejected_ = N[id].name;
          rejected_row_ = SIZE_MAX;
          break;
        }
        const bool typed = with_field<S>(N[id], [&](const auto &f) {
          using F = std::decay_t<decltype(f)>;
          return FieldValues<F>::in_type(f, S::template get<F>(x), N[id].type);
        });
        if (!typed)
          throw std::runtime_error("public computation '" + N[id].name +
                                   "' is not of its declared type");
        it = cs_.memo_.emplace(dg, std::move(x)).first;
      }
      v.held[id] = &it->second;
      cached_[id] = &it->second;
      // The test hook replaces this statement's copy, never the memo's.
      if (tamper) {
        auto x = std::make_shared<Value>(it->second);
        tamper(id, *x);
        check_size(id, *x);
        v.held[id] = x.get();
        cached_[id] = x.get();
        tampered_.push_back(std::move(x));
      }
      // A cached value outside its statement bound: a malformed statement.
      if (N[id].stmt_bound != 0 && !below(N[id], *cached_[id])) {
        rejected_ = N[id].name;
        rejected_row_ = SIZE_MAX;
        break;
      }
      setup_nodes_.emplace_back(
          id, std::chrono::duration<double, std::milli>(Clock::now() - tn)
                  .count());
    }
    setup_ms_ =
        std::chrono::duration<double, std::milli>(Clock::now() - t0).count();
  }

 public:

  // The statement value its codec refused ("" when every value is well
  // formed), and the row a per-row codec refused (SIZE_MAX otherwise).
  const std::string &rejected_statement() const { return rejected_; }
  size_t rejected_row() const { return rejected_row_; }

  std::vector<uint8_t> prove(const Assignment &priv, RandomEngine &caller_rng,
                             const ProveOptions &opt = {}) const {
    // The fixed_seed seam: one seeded stream per proof.
    internal::SeededStream seeded(opt.fixed_seed.value_or(0));
    RandomEngine &rng = opt.fixed_seed ? seeded : caller_rng;
    using Clock = std::chrono::steady_clock;
    auto ms = [](Clock::time_point t0) {
      return std::chrono::duration<double, std::milli>(Clock::now() - t0)
          .count();
    };
    if (!rejected_.empty())
      throw std::runtime_error("prover: the statement value '" + rejected_ +
                               "' is not well formed");
    ProveTimes times;
    // The profiler (util/prover_profile.h): one session per section of the
    // proof, named gh.p.<section>.
    profiling::Session all("gh.p.all", "main", 0, 0);
    std::optional<profiling::Session> sec;
    sec.emplace("gh.p.setup", "main", 0, 0);
    const auto pool = make_pool(opt.multithreaded);
    // The kernels' data-parallel chunks run on the pool (util/parallel.h).
    parallel::Scope par_scope(pool.get());
    // Every stage's timer starts where the previous one stopped, so the
    // times cover the call after the pool's start: this one starts the
    // commit stage.
    auto t0 = Clock::now();
    const auto &N = cs_.nodes_;
    ValueStore<S> v(N.size());
    const BasicProofSeed<Hash> seed = BasicProofSeed<Hash>::draw(rng);
    for (const auto &[id, x] : statement_) v.v[id] = x;
    for (const auto &[id, b] : bytes_) v.bytes[id] = b;
    for (const auto &[id, x] : cached_) v.held[id] = x;
    // The pad copies that draw (PadMap::randomized) read the engine.
    v.rng = &rng;

    // Pads, then phase-0 values.
    for (size_t id = 0; id < N.size(); ++id)
      if (N[id].kind == Kind::kPad) {
        const Space sp = cs_.pad_space(id);
        const uint16_t dg = N[id].pad_degree;
        const size_t n = N[id].n;
        // A zero pad leaves its message unmasked (Node::zero_pad).
        const bool zero = N[id].zero_pad;
        v.v[id] = with_field<S>(N[id], [&](const auto &f) {
          using F = std::decay_t<decltype(f)>;
          return S::template wrap<F>(
              zero ? std::vector<typename F::Elt>(n, f.zero())
                   : FieldValues<F>::sample(f, sp, n, rng, dg));
        });
      }
    times.commit += ms(t0);
    // Phase 0's constants and public computations (the statement's, which
    // the verifier computes inside its own time) are statement work: in
    // COMMIT, before the generators.
    sec.reset();
    sec.emplace("gh.p.public0", "main", 0, 0);
    t0 = Clock::now();
    evaluate(0, v, /*prover=*/true, opt, Part::kPublic, &times.public0);
    times.commit += ms(t0);
    sec.reset();
    sec.emplace("gh.p.witness0", "main", 0, 0);
    t0 = Clock::now();
    // The profiler's per-generator times (util/prover_profile.h).
    std::optional<profiling::GeneratorSession> gens;
    gens.emplace("gh.p.witness0");
    const auto ti = profiling::generator_times ? Clock::now() : t0;
    for (size_t id = 0; id < N.size(); ++id) {
      if (N[id].kind == Kind::kHostInput) {
        const auto *b = priv.find_bytes(id);
        if (b == nullptr || b->size() != N[id].n)
          throw std::runtime_error("host input '" + N[id].name +
                                   "' missing or of the wrong length");
        v.bytes[id] = *b;
        continue;
      }
      if (N[id].kind != Kind::kPrivateInput) continue;
      const Value *x = priv.find(id);
      if (x == nullptr) throw std::runtime_error("missing private input");
      v.v[id] = *x;
      // Tests only (tamper_unchecked): a private input that is not of its
      // declared type reaches the commitment.
      if (opt.tamper_unchecked)
        check_size(id, v.v[id]);
      else
        check_value(id, v.v[id]);
    }
    if (profiling::generator_times)
      profiling::generator_times->add("<private inputs>", "input", ms(ti));
    {
      const WitnessRun run;
      evaluate(0, v, /*prover=*/true, opt, Part::kPrivate);
    }
    times.witness += ms(t0);
    gens.reset();
    sec.reset();
    sec.emplace("gh.p.statement", "main", 0, 0);

    t0 = Clock::now();
    Transcript tp(reinterpret_cast<const uint8_t *>(cs_.label_.data()),
                  cs_.label_.size(), seed);
    begin(v, tp, opt.zero_digest);
    std::vector<std::unique_ptr<DomainProverBase<S>>> provers;
    for (const auto &c : cs_.compiled_) provers.push_back(c->prover());
    times.domain_commit.assign(provers.size(), 0);
    times.domain_prove.assign(provers.size(), 0);
    // Each domain's commitment: its computation, then its transcript
    // writes, in domain order. Single-threaded the computations draw from
    // RNG in domain order. On the pool each draws from its thread's engine
    // over OpenSSL's CSPRNG (thread_random, threads.h), so no engine is
    // shared between threads; the proof's bytes then depend on the
    // schedule and may differ between runs and modes. Under the fixed_seed
    // seam each domain on the pool draws instead from its own seeded
    // stream, whose seed is drawn from RNG in domain order before the
    // dispatch, so the proof's bytes do not depend on the schedule.
    sec.reset();
    sec.emplace("gh.p.commit", "main", 0, 0);
    internal::TaskPool *commit_pool =
        opt.serial_commitments ? nullptr : pool.get();
    // The fixed_seed seam's per-domain streams, empty without the seam.
    std::vector<internal::SeededStream> seeded_commit;
    if (opt.fixed_seed && commit_pool != nullptr && provers.size() > 1) {
      seeded_commit.reserve(provers.size());
      for (size_t d = 0; d < provers.size(); ++d) {
        uint8_t b[8];
        rng.bytes(b, sizeof(b));
        uint64_t s = 0;
        for (const uint8_t x : b) s = (s << 8) | x;
        seeded_commit.emplace_back(s);
      }
    }
    internal::run_tasks(commit_pool, provers.size(), [&](size_t d) {
      const std::string fname = cs_.domains_[d]->field_name();
      profiling::Session ses("gh.p.commit.domain", fname.c_str(), d, 0);
      const auto td = Clock::now();
      if (commit_pool != nullptr && provers.size() > 1) {
        if (opt.fixed_seed) {
          provers[d]->commit_compute(v, seeded_commit[d]);
        } else {
          provers[d]->commit_compute(v, thread_random());
        }
      } else {
        provers[d]->commit_compute(v, rng);
      }
      times.domain_commit[d] += ms(td);
    }, commit_first());
    sec.reset();
    sec.emplace("gh.p.commit_write_ldt", "main", 0, 0);
    for (size_t d = 0; d < provers.size(); ++d) {
      const auto td = Clock::now();
      provers[d]->commit_write(tp);
      times.domain_commit[d] += ms(td);
    }
    for (size_t d = 0; d < provers.size(); ++d) {
      const auto td = Clock::now();
      provers[d]->ldt(tp);
      times.domain_commit[d] += ms(td);
    }
    times.commit += ms(t0);
    sec.reset();
    sec.emplace("gh.p.phases", "main", 0, 0);

    for (size_t k = 1; k <= cs_.K_; ++k) {
      t0 = Clock::now();
      const std::string over = challenges(k, v, tp);
      if (!over.empty())
        throw std::runtime_error("prover: challenge '" + over +
                                 "' read past its stream budget");
      times.prove += ms(t0);
      t0 = Clock::now();
      evaluate(k, v, /*prover=*/true, opt);
      const double late = ms(t0);
      times.late += late;
      times.prove += late;
      t0 = Clock::now();
      absorb_messages(k, v, tp);
      times.prove += ms(t0);
    }
    // The prover's check that the predicates hold covers the range requests
    // before any domain proves: an affine row or a lookup that a violated
    // request breaks is otherwise found only by the verifier.
    sec.reset();
    sec.emplace("gh.p.unmet_range", "main", 0, 0);
    if (opt.require_satisfied) {
      t0 = Clock::now();
      for (const auto &c : cs_.compiled_) {
        const std::string r = c->unmet_range(v);
        if (!r.empty())
          throw std::runtime_error("prover: the range request '" + r +
                                   "' does not hold");
      }
      times.witness += ms(t0);
    }
    t0 = Clock::now();
    // Every phase message precedes every domain's reductions and opening, and
    // a domain's opening follows its own reductions (inside prove), so each
    // opening follows every message its rows read. After the phases the
    // transcript forks: each domain proves on its own branch
    // (transcript_fork.h), on the pool when multi-threaded, the last domain
    // on this thread.
    sec.reset();
    sec.emplace("gh.p.post_fork", "main", 0, 0);
    const auto sub = fork::domains(tp, field_names());
    const auto shape = profile_shape();
    std::vector<uint8_t> proved(provers.size(), 0);
    // A link in the exponent takes the linked schedule
    // (kLinkScheduleVersion): the reductions on this fork, a join, and the
    // openings on a second fork.
    LinkRun<S> link_run;
    const bool linked = !cs_.records().links.empty();
    if (linked) {
      link_run.tamper = opt.link_tamper;
      link_run.require_satisfied = opt.require_satisfied;
      for (auto &p : provers) p->link(&link_run);
    }
    const auto reduce_domain = [&](size_t d) {
      typename DomainProverBase<S>::BatchTamper bt;
      if (opt.batch_tamper)
        bt = [&opt, d](size_t b, Value &m) { opt.batch_tamper(d, b, m); };
      typename DomainProverBase<S>::BatchTamper bw;
      if (opt.batch_words)
        bw = [&opt, d](size_t b, Value &m) { opt.batch_words(d, b, m); };
      const std::string fname = cs_.domains_[d]->field_name();
      profiling::Session ses(linked ? "gh.prove.reduce" : "gh.prove.post",
                              fname.c_str(), shape[d].first, shape[d].second);
      const auto td = Clock::now();
      proved[d] = linked ? provers[d]->reduce(v, *sub[d], opt.require_satisfied,
                                              bt, bw, opt.bit_phase_swap_round,
                                              pool.get())
                         : provers[d]->prove(v, *sub[d], opt.require_satisfied,
                                             bt, bw, opt.bit_phase_swap_round,
                                             pool.get());
      times.domain_prove[d] += ms(td);
    };
    internal::run_tasks(pool.get(), provers.size(), reduce_domain);
    for (uint8_t ok : proved)
      if (!ok) throw std::runtime_error("prover: a domain failed to prove");
    std::vector<std::unique_ptr<Transcript>> open_sub;
    if (linked) {
      fork::join_domains(tp, sub);
      open_sub = fork::domains(tp, field_names(), 1);
      internal::run_tasks(pool.get(), provers.size(), [&](size_t d) {
        const std::string fname = cs_.domains_[d]->field_name();
        profiling::Session ses("gh.prove.open", fname.c_str(), shape[d].first,
                                shape[d].second);
        const auto td = Clock::now();
        proved[d] = provers[d]->open(v, *open_sub[d]);
        times.domain_prove[d] += ms(td);
      });
    }
    for (uint8_t ok : proved)
      if (!ok) throw std::runtime_error("prover: a domain failed to prove");    for (uint8_t ok : proved)
      if (!ok) throw std::runtime_error("prover: a domain failed to prove");
    // The seal (transcript_fork.h), on this thread once every domain's
    // branch has finished: the branches join the main transcript in domain
    // order, and its digest after the seal's label ends the proof.
    uint8_t seal[Hash::kDigestSize] = {};
    if (cs_.seal_) {
      if (linked)
        fork::seal(tp, open_sub, seal, 1);
      else
        fork::seal(tp, sub, seal);
      if (tp.exhausted())
        throw std::runtime_error(
            "prover: a challenge read past its stream budget");
    }
    sec.reset();
    sec.emplace("gh.p.serialize", "main", 0, 0);

    // The proof's bytes by component (proof_bytes.h), each counted as it
    // is written.
    ProofBytes pb;
    std::vector<uint8_t> out(seed.bytes, seed.bytes + sizeof(seed.bytes));
    pb.seed = out.size();
    pb.late.assign(cs_.K_ + 1, 0);
    for (size_t x : cs_.messages_) {
      const size_t before = out.size();
      const Space sp = cs_.msg_space(x);
      const uint16_t dg = cs_.msg_degree(x);
      const uint32_t range = cs_.msg_range(x);
      with_field<S>(N[x], [&](const auto &f) {
        using F = std::decay_t<decltype(f)>;
        if (range != 0)
          FieldValues<F>::encode_range(f, out, S::template get<F>(v.msg[x]),
                                       range);
        else
          FieldValues<F>::encode(f, out, S::template get<F>(v.msg[x]), sp,
                                 dg);
      });
      pb.late.at(cs_.plan_.phase.at(x)) += out.size() - before;
    }
    if (opt.domain_bytes != nullptr) opt.domain_bytes->clear();
    pb.domains.resize(provers.size());
    for (size_t d = 0; d < provers.size(); ++d) {
      const size_t before = out.size();
      pb.domains[d].name = cs_.domains_[d]->name;
      provers[d]->write(out, &pb.domains[d]);
      check(pb.domains[d].total() == out.size() - before,
            "a domain's section and its components' bytes");
      if (opt.domain_bytes != nullptr)
        opt.domain_bytes->push_back(out.size() - before);
    }
    if (cs_.seal_) {
      out.insert(out.end(), seal, seal + sizeof(seal));
      pb.seal = sizeof(seal);
    }
    pb.bytes = out.size();
    check(pb.total() == pb.bytes, "the proof and its components' bytes");
    check(cs_.proof_layout().admits(pb),
          "the proof and the system's proof layout");
    times.prove += ms(t0);
    if (opt.times != nullptr) *opt.times = times;
    if (opt.proof_bytes != nullptr) *opt.proof_bytes = pb;
    if (opt.fixed_seed) internal::print_proof_digest(out);
    if (diagnostics::options().proof_bytes) {
      std::printf("%s\n", pb.line().c_str());
      std::fflush(stdout);
    }
    return out;
  }

  // TIMES, when set, receives each domain's verification time and the
  // proof's parsing time.
  bool verify(const std::vector<uint8_t> &proof,
              VerifyTimes *times = nullptr,
              bool multithreaded = default_multithreaded()) const {
    return verify_traced(proof, times, multithreaded, nullptr);
  }
  // The same, recording in TRACE what the caller asks of each domain it
  // holds one for (verifier_trace.h); TRACE has one entry per domain, and
  // its records are reset first. Under MerkleCheck::kDefer a domain's
  // Merkle opening is left to the caller: the verdict holds only once
  // every deferred opening holds (VerifierTrace::deferred_hold). Under
  // SegmentCheck::kDefer a domain's responses or GKR rounds come from the
  // caller's segments, set in TRACE before the call, and the verdict holds
  // only once the caller proves them.
  bool verify(const std::vector<uint8_t> &proof, VerifierTrace<Hash> &trace,
              bool multithreaded = default_multithreaded()) const {
    return verify_traced(proof, nullptr, multithreaded, &trace);
  }
  // The layout of the system's proofs (BasicCompiledSystem::proof_layout).
  ProofLayout proof_layout() const { return cs_.proof_layout(); }

 private:
  bool verify_traced(const std::vector<uint8_t> &proof, VerifyTimes *times,
                     bool multithreaded, VerifierTrace<Hash> *trace) const {
    using Clock = std::chrono::steady_clock;
    auto ms = [](Clock::time_point t0) {
      return std::chrono::duration<double, std::milli>(Clock::now() - t0)
          .count();
    };
    // A malformed statement has no proof.
    if (!rejected_.empty()) return false;
    profiling::Session all("gh.v.all", "main", 0, 0);
    const auto pool = make_pool(multithreaded);
    parallel::Scope par_scope(pool.get());
    const auto &N = cs_.nodes_;
    ValueStore<S> v(N.size());
    const auto t_parse = Clock::now();
    ReadBuffer rb(proof);
    BasicProofSeed<Hash> seed;
    if (!seed.read(rb)) return false;
    for (size_t x : cs_.messages_) {
      const Space sp = cs_.msg_space(x);
      const uint16_t dg = cs_.msg_degree(x);
      // An integer message's reader refuses a value at its range or above
      // (FieldValues::decode_range).
      const uint32_t range = cs_.msg_range(x);
      const bool ok = with_field<S>(N[x], [&](const auto &f) {
        using F = std::decay_t<decltype(f)>;
        auto t = range != 0
                     ? FieldValues<F>::decode_range(f, rb, N[x].n, range)
                     : FieldValues<F>::decode(f, rb, N[x].n, sp, dg);
        if (!t) return false;
        v.msg[x] = S::template wrap<F>(std::move(*t));
        return true;
      });
      if (!ok) return false;
    }
    double parse = ms(t_parse);
    std::vector<std::unique_ptr<DomainVerifierBase<S>>> vs;
    for (const auto &c : cs_.compiled_) vs.push_back(c->verifier());
    if (trace != nullptr) {
      check(trace->domains.size() == vs.size(),
            "a verifier trace has one entry per domain");
      for (size_t d = 0; d < vs.size(); ++d) {
        auto &dt = trace->domains[d];
        if (!dt.has_value()) continue;
        const auto options = dt->options;
        // The caller's segments under kDefer are inputs and survive the
        // reset.
        auto responses = std::move(dt->opening.responses);
        auto rounds = std::move(dt->gkr_rounds);
        dt.emplace(options);
        if (options.opening.responses == SegmentCheck::kDefer)
          dt->opening.responses = std::move(responses);
        if (options.gkr_rounds == SegmentCheck::kDefer)
          dt->gkr_rounds = std::move(rounds);
        vs[d]->trace(&*dt);
      }
    }
    const auto t_sections = Clock::now();
    const ColumnCoding coding = cs_.canonical_columns_
                                    ? ColumnCoding::kCanonical
                                    : ColumnCoding::kPublished;
    for (auto &d : vs)
      if (!d->read(rb, coding)) return false;
    // The seal, the last bytes of a sealed system's proof.
    uint8_t sent_seal[Hash::kDigestSize] = {};
    if (cs_.seal_) {
      if (!rb.have(sizeof(sent_seal))) return false;
      rb.next(sizeof(sent_seal), sent_seal);
    }
    if (rb.remaining() != 0) return false;
    parse += ms(t_sections);

    Transcript tv(reinterpret_cast<const uint8_t *>(cs_.label_.data()),
                  cs_.label_.size(), seed);
    begin(v, tv);
    for (const auto &[id, b] : bytes_) v.bytes[id] = b;
    for (const auto &[id, x] : cached_) v.held[id] = x;
    ProveOptions none;
    std::vector<std::pair<size_t, double>> public0;
    evaluate(0, v, /*prover=*/false, none, Part::kAll,
             times != nullptr ? &public0 : nullptr);
    std::vector<double> dt(vs.size(), 0);
    std::optional<profiling::Session> sec;
    sec.emplace("gh.v.recv_ldt", "main", 0, 0);
    for (size_t d = 0; d < vs.size(); ++d) {
      const auto td = Clock::now();
      vs[d]->recv(tv);
      dt[d] += ms(td);
    }
    for (size_t d = 0; d < vs.size(); ++d) {
      const auto td = Clock::now();
      vs[d]->ldt(tv);
      dt[d] += ms(td);
    }
    sec.reset();
    sec.emplace("gh.v.phases", "main", 0, 0);
    for (size_t k = 1; k <= cs_.K_; ++k) {
      if (!challenges(k, v, tv).empty()) return false;
      evaluate(k, v, /*prover=*/false, none);
      absorb_messages(k, v, tv);
    }
    sec.reset();
    sec.emplace("gh.v.post_fork", "main", 0, 0);
    // The same fork as the prover's. Every branch runs to completion; the
    // proof accepts iff every domain verifies.
    const auto names = field_names();
    const auto sub = fork::domains(tv, names);
    const auto shape = profile_shape();
    std::vector<uint8_t> verified(vs.size(), 0);
    std::vector<double> post(vs.size(), 0);
    // A link in the exponent takes the linked schedule, as the prover's:
    // the reductions' replay on this fork, a join, and the openings on a
    // second fork.
    LinkRun<S> link_run;
    const bool linked = !cs_.records().links.empty();
    if (linked)
      for (auto &d : vs) d->link(&link_run);
    internal::run_tasks(pool.get(), vs.size(), [&](size_t d) {
      // The profiler: the domain's scopes, on whichever thread runs it.
      profiling::Session ses(linked ? "gh.verify.reduce" : "gh.verify.post",
                              names[d].c_str(), shape[d].first,
                              shape[d].second);
      const auto td = Clock::now();
      if (linked)
        vs[d]->reduce(v, *sub[d], pool.get());
      else
        verified[d] = vs[d]->verify(v, *sub[d], pool.get());
      post[d] = ms(td);
    });
    std::vector<std::unique_ptr<Transcript>> open_sub;
    if (linked) {
      fork::join_domains(tv, sub);
      open_sub = fork::domains(tv, names, 1);
      internal::run_tasks(pool.get(), vs.size(), [&](size_t d) {
        profiling::Session ses("gh.verify.open", names[d].c_str(),
                                shape[d].first, shape[d].second);
        const auto td = Clock::now();
        verified[d] = vs[d]->open(v, *open_sub[d]);
        post[d] += ms(td);
      });
    }
    bool ok = true;
    for (size_t d = 0; d < vs.size(); ++d) {
      ok = ok && verified[d] != 0;
      dt[d] += post[d];
    }
    // The seal, as the prover computes it: the proof's is this one, and no
    // branch read past its stream budget. Every byte is compared.
    if (cs_.seal_) {
      uint8_t seal[Hash::kDigestSize] = {};
      if (linked)
        fork::seal(tv, open_sub, seal, 1);
      else
        fork::seal(tv, sub, seal);
      uint8_t diff = 0;
      for (size_t i = 0; i < sizeof(seal); ++i) diff |= seal[i] ^ sent_seal[i];
      ok = ok && diff == 0 && !tv.exhausted();
    }
    if (times != nullptr) {
      times->domain = std::move(dt);
      times->domain_post = std::move(post);
      times->parse = parse;
      times->public0 = std::move(public0);
    }
    return ok;
  }

  // Statement: circuit ids, public inputs, system digest.
  void begin(ValueStore<S> &v, Transcript &t, bool zero_digest = false) const {
    for (const auto &c : cs_.compiled_) t.write(c->circuit_id(), Hash::kDigestSize);
    for (const auto &[id, x] : statement_) {
      v.v[id] = x;
      const auto b = with_field<S>(cs_.nodes_[id], [&](const auto &f) {
        using F = std::decay_t<decltype(f)>;
        return FieldValues<F>::bytes(f, S::template get<F>(x));
      });
      t.write(b.data(), b.size());
    }
    if (zero_digest) {
      const std::vector<uint8_t> zeros(cs_.digest_.size(), 0);
      t.write(zeros.data(), zeros.size());
    } else {
      t.write(cs_.digest_.data(), cs_.digest_.size());
    }
  }

  // With the profiler on: each domain's batch count and GKR layer count (0
  // without GKR), which the PQ_PHASE gh.prove.post and gh.verify.post lines
  // print as inputs= and depth=; zeros when profiling is off.
  std::vector<std::pair<size_t, size_t>> profile_shape() const {
    if (!profiling::enabled())
      return std::vector<std::pair<size_t, size_t>>(cs_.compiled_.size(),
                                                    {0, 0});
    std::call_once(*cs_.shape_once_, [this] {
      cs_.shape_.assign(cs_.compiled_.size(), {0, 0});
      for (size_t d = 0; d < cs_.compiled_.size(); ++d) {
        const DomainPlan p = cs_.compiled_[d]->plan();
        cs_.shape_[d] = {p.batches.size(), p.layers};
      }
    });
    return cs_.shape_;
  }

  std::vector<std::string> field_names() const {
    std::vector<std::string> out;
    for (const auto *d : cs_.domains_) out.push_back(d->field_name());
    return out;
  }

  // The commitment that runs on the calling thread: the largest tableau's
  // (a commitment on a worker ran up to 1.6 times slower, so the longest
  // one stays on the caller).
  size_t commit_first() const {
    size_t best = 0;
    for (size_t d = 1; d < cs_.compiled_.size(); ++d)
      if (cs_.compiled_[d]->tableau_size() > cs_.compiled_[best]->tableau_size())
        best = d;
    return best;
  }

  // The multi-threaded mode's pool (threads.h); none single-threaded.
  std::unique_ptr<internal::TaskPool> make_pool(bool multithreaded) const {
    if (!multithreaded) return nullptr;
    // The domains, their branches and the kernels' chunks (util/parallel.h)
    // share one pool: min(available cores, kMaxThreads) threads, the
    // calling thread among them.
    const size_t n = std::min(internal::available_cores(), kMaxThreads);
    if (n < 2) return nullptr;
    return std::make_unique<internal::TaskPool>(n - 1);
  }
  static constexpr size_t kMaxThreads = 2 * parallel::kChunks;

  // A challenge stream with a test prefix (set_challenge_prefix):
  // the prefix's bytes, then the stream's.
  class PrefixedStream : public RandomEngine, public BoundedStream {
   public:
    PrefixedStream(const std::vector<uint8_t> &prefix, RandomEngine &rest)
        : prefix_(prefix), rest_(rest) {}
    // The stream's bound is the transcript's.
    bool stream_exhausted() const override {
      return stream_bound_exhausted(rest_);
    }
    void bytes(uint8_t *buf, size_t n) override {
      for (size_t i = 0; i < n; ++i) {
        if (at_ < prefix_.size()) {
          buf[i] = prefix_[at_];
        } else {
          rest_.bytes(buf + i, 1);
        }
        ++at_;
      }
    }
    size_t read() const { return at_; }

   private:
    const std::vector<uint8_t> &prefix_;
    RandomEngine &rest_;
    size_t at_ = 0;
  };

  // One challenge round: the phase's challenges, in declaration order, decoded
  // from consecutive bytes of the transcript's stream at one challenge point;
  // the next write absorbs the point's write-back. Each challenge after the
  // first grants the point the bytes the earlier ones read, so each
  // challenge may read as much as one point does.
  // Returns the label of a challenge whose stream ran past its budget, or
  // "".
  std::string challenges(size_t k, ValueStore<S> &v, Transcript &t) const {
    for (size_t id = 0; id < cs_.nodes_.size(); ++id) {
      const Node &n = cs_.nodes_[id];
      if (n.kind != Kind::kChallenge || cs_.plan_.phase[id] != k) continue;
      const size_t before = t.stats().read_bytes;
      const auto pre = cs_.prefix_.find(n.name);
      if (pre == cs_.prefix_.end()) {
        v.v[id] = cs_.gens_[id].sample(t, v);
      } else {
        PrefixedStream ps(pre->second, t);
        v.v[id] = cs_.gens_[id].sample(ps, v);
        cs_.drawn_[n.name] = {v.v[id], ps.read()};
      }
      // A stream read past its budget (fs_stream_budget) is an exhausted
      // transcript, which the prover refuses and the verifier rejects.
      if (t.exhausted()) return n.name;
      t.extend_point_budget(t.stats().read_bytes - before);
    }
    return "";
  }

  // The values evaluate() computes: every value, the constants and public
  // computations alone (which read only the statement, constants and other
  // public computations), or every other value.
  enum class Part { kAll, kPublic, kPrivate };
  // Every value of phase K in PART that this party computes, in declaration
  // order. The prover forms t = x + P right after each late x. NODE_MS,
  // when set, receives each constant's and uncached public computation's
  // id and time.
  void evaluate(size_t k, ValueStore<S> &v, bool prover,
                const ProveOptions &opt, Part part = Part::kAll,
                std::vector<std::pair<size_t, double>> *node_ms =
                    nullptr) const {
    using Clock = std::chrono::steady_clock;
    const auto &N = cs_.nodes_;
    for (size_t id = 0; id < N.size(); ++id) {
      const Node &n = N[id];
      if (cs_.plan_.phase[id] != k) continue;
      const bool pub =
          n.kind == Kind::kConstant || n.kind == Kind::kPublicCompute;
      if (part == Part::kPublic && !pub) continue;
      if (part == Part::kPrivate && pub) continue;
      const bool timed = node_ms != nullptr && pub && !n.cached;
      const auto tn = timed ? Clock::now() : Clock::time_point{};
      switch (n.kind) {
        case Kind::kConstant:
          v.v[id] = cs_.gens_[id].eval(v);
          check_size(id, v.v[id]);
          break;
        case Kind::kPublicCompute: {
          if (n.cached) break;  // computed in the setup
          v.v[id] = cs_.gens_[id].eval(v);
          check_size(id, v.v[id]);
          const bool typed = with_field<S>(n, [&](const auto &f) {
            using F = std::decay_t<decltype(f)>;
            return FieldValues<F>::in_type(f, S::template get<F>(v.v[id]),
                                           n.type);
          });
          if (!typed)
            throw std::runtime_error("public computation '" + n.name +
                                     "' is not of its declared type");
          if (prover && opt.observe) opt.observe(id, v.v[id]);
          break;
        }
        case Kind::kPublicMessage:
          v.v[id] = v.msg[n.deps.at(0)];
          break;
        case Kind::kAdvice:
        case Kind::kDerived:
        case Kind::kBitView:
        case Kind::kPadCopy:
          if (!prover || cs_.plan_.is_unread(id)) break;
          if (profiling::generator_times) {
            const auto tg = profiling::Clock::now();
            v.v[id] = cs_.gens_[id].eval(v);
            static const char *const kinds[] = {"advice", "derived",
                                                "bitview", "padcopy"};
            profiling::generator_times->add(
                n.name,
                kinds[n.kind == Kind::kAdvice    ? 0
                      : n.kind == Kind::kDerived ? 1
                      : n.kind == Kind::kBitView ? 2
                                                 : 3],
                profiling::elapsed(tg));
          } else {
            v.v[id] = cs_.gens_[id].eval(v);
          }
          if (n.kind != Kind::kDerived) {
            if (opt.tamper) {
              opt.tamper(id, v.v[id]);
              // Later programs read the changed value from its elements.
              v.packed_bits.erase(id);
            }
            if (opt.tamper && opt.tamper_unchecked) {
              check_size(id, v.v[id]);
            } else if (profiling::generator_times) {
              const auto tc = profiling::Clock::now();
              check_value(id, v.v[id]);
              profiling::generator_times->add("<type checks>", "check",
                                               profiling::elapsed(tc));
            } else {
              check_value(id, v.v[id]);
            }
          }
          if (cs_.plan_.late(id)) {
            const size_t p = static_cast<size_t>(cs_.plan_.pad_of[id]);
            // A late value of a declared subfield E has its message in E:
            // the honest prover's value lies there (no commitment checks
            // a late value's membership).
            if (n.type.base == Base::kSubfield && n.type.degree != 0) {
              const bool in = with_field<S>(n, [&](const auto &f) {
                using F = std::decay_t<decltype(f)>;
                return FieldValues<F>::in_type(
                    f, S::template get<F>(v.v[id]), n.type);
              });
              if (!in)
                throw std::runtime_error("value '" + n.name +
                                         "' is not of its declared type");
            }
            v.msg[id] = with_field<S>(n, [&](const auto &f) {
              using F = std::decay_t<decltype(f)>;
              return S::template wrap<F>(
                  FieldValues<F>::add(f, S::template get<F>(v.v[id]),
                                      S::template get<F>(v.v[p])));
            });
          }
          break;
        default:
          break;
      }
      if (timed)
        node_ms->emplace_back(
            id, std::chrono::duration<double, std::milli>(Clock::now() - tn)
                    .count());
    }
  }

  void absorb_messages(size_t k, const ValueStore<S> &v, Transcript &t) const {
    for (size_t x : cs_.messages_) {
      if (cs_.plan_.phase[x] != k) continue;
      with_field<S>(cs_.nodes_[x], [&](const auto &f) {
        using F = std::decay_t<decltype(f)>;
        FieldValues<F>::absorb(f, t, S::template get<F>(v.msg[x]));
      });
    }
  }

  static size_t size_of(const Value &x) {
    return std::visit([](const auto &e) { return e.size(); }, x);
  }
  // A value's alternative is its node's field: a tamper hook that swaps it
  // is rejected here.
  void check_size(size_t id, const Value &x) const {
    if (x.index() != cs_.nodes_[id].field)
      throw std::runtime_error("value '" + cs_.nodes_[id].name +
                               "' lies in another field");
    if (size_of(x) != cs_.nodes_[id].n)
      throw std::runtime_error("value '" + cs_.nodes_[id].name +
                               "' has the wrong length");
  }
  void check_value(size_t id, const Value &x) const {
    check_size(id, x);
    const Node &n = cs_.nodes_[id];
    const bool typed = with_field<S>(n, [&](const auto &f) {
      using F = std::decay_t<decltype(f)>;
      return FieldValues<F>::has_type(f, S::template get<F>(x), n.type);
    });
    if (!typed)
      throw std::runtime_error("value '" + n.name +
                               "' is not of its declared type");
  }

  const BasicCompiledSystem<S> &cs_;
  std::map<size_t, Value> statement_;
  // In the compiled memo, or in TAMPERED_ (the setup's test hook).
  std::map<size_t, const Value *> cached_;
  std::vector<std::shared_ptr<const Value>> tampered_;
  std::map<size_t, std::vector<uint8_t>> bytes_;  // Bytes statements
  double setup_ms_ = 0;
  std::vector<std::pair<size_t, double>> setup_nodes_;
  std::string rejected_;
  size_t rejected_row_ = SIZE_MAX;
};

template <class S>
BasicPrepared<S> BasicCompiledSystem<S>::prepare(
    const Assignment &statement) const {
  return BasicPrepared<S>(*this, statement);
}

template <class S>
BasicPrepared<S> BasicCompiledSystem<S>::prepare(
    const Assignment &statement,
    const std::function<void(size_t id, typename S::Value &value)> &tamper)
    const {
  return BasicPrepared<S>(*this, statement, tamper);
}

}  // namespace proofs::gordiehowe

// The lowerings: range requests and the cross-domain equality.
#include "gordiehowe/compiler/compiled_domain.h"  // IWYU pragma: export
#include "gordiehowe/compiler/mac.h"              // IWYU pragma: export
#include "gordiehowe/compiler/mod.h"              // IWYU pragma: export
#include "gordiehowe/compiler/public_expr.h"      // IWYU pragma: export
#include "gordiehowe/compiler/degree_cuts.h"      // IWYU pragma: export
#include "gordiehowe/compiler/conv.h"             // IWYU pragma: export
#include "gordiehowe/compiler/range.h"            // IWYU pragma: export
#include "gordiehowe/compiler/round_target.h"     // IWYU pragma: export

// The realized program's builder, which reads the compiled system.
#include "gordiehowe/compiler/program_builder.h"

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_SYSTEM_H_
