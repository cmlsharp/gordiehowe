// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/examples/slh_dsa/chain_testing.h"
#include "gordiehowe/examples/slh_dsa/shake_path_fold.h"
#include "random/secure_random_engine.h"

namespace pf = proofs::gordiehowe::examples::slh_dsa::path_fold;
namespace slh = proofs::gordiehowe::examples::slh_dsa;
using namespace proofs;
using namespace proofs::gordiehowe;
using P = proofs::param_sets::V2Params;
using F = P::HashField;
using Bits = Expr<F, Bit>;
using Octets = std::vector<uint8_t>;
using Sys = ConstraintSystem<P::ProtocolHash, F>;
using Clock = std::chrono::steady_clock;

static double ms(Clock::time_point start) {
  return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

static Octets u32(size_t x) {
  return {uint8_t(x >> 24), uint8_t(x >> 16), uint8_t(x >> 8), uint8_t(x)};
}

static void append(Octets &d, const Octets &s) { d.insert(d.end(), s.begin(), s.end()); }

struct Inputs {
  bool wots;
  size_t start = 6, index = 0x16b;
  Octets prefix, secret, siblings;

  explicit Inputs(bool chain) : wots(chain), prefix(wots ? 44 : 40), secret(16), siblings(9 * 16) {
    for (size_t i = 0; i < 16; ++i) {
      prefix[i] = uint8_t(7 * i + 3);
      secret[i] = uint8_t(17 * i + 5);
    }
    prefix[19] = 1;
    prefix[31] = 29;
    prefix[35] = wots ? 0 : 2;
    if (wots) {
      prefix[39] = 11;
      prefix[43] = 9;
    }
    for (size_t i = 0; i < siblings.size(); ++i) siblings[i] = uint8_t(13 * i + 11);
  }

  // The OpenSSL callback supplies an independent endpoint. The trace callback
  // records all 24 rounds. splice changes a middle input before an otherwise
  // valid SHAKE; the negative test also supplies that path's resulting root.
  template <class Hash>
  Octets walk(Hash hash, bool splice = false) const {
    Octets node = secret;
    for (size_t i = 0; i < (wots ? 15u : 9u); ++i) {
      Octets msg = prefix;
      if (wots) {
        if (i == start) node = secret;
        append(msg, u32(i));
        append(msg, node);
      } else {
        append(msg, u32(i + 1));
        append(msg, u32(index >> (i + 1)));
        const Octets sibling(siblings.begin() + 16 * i, siblings.begin() + 16 * (i + 1));
        const bool right = (index >> i) & 1;
        append(msg, right ? sibling : node);
        append(msg, right ? node : sibling);
      }
      if (splice && i == (wots ? 8u : 4u)) msg.back() ^= 1;
      node = hash(msg);
    }
    return wots && start == 15 ? secret : node;
  }

  Octets endpoint(bool splice = false) const {
    slh::test::Host ref;
    return walk([&](const Octets &m) { return ref.shake(ref.bytes(m), 16).packed(); }, splice);
  }
};

struct PathOps : slh::Circuit<F> {
  pf::Fold<F> &fold;
  PathOps(Domain<F> &h, pf::Fold<F> &x) : slh::Circuit<F>(h, "boundary"), fold(x) {}
  // The fold's first round reads the message as committed bits.
  bool commit_hash_inputs() const { return true; }
  Bits shake(const Bits &m, size_t len) {
    if (len != 16) throw std::logic_error("unexpected SHAKE output length");
    return fold.hash(m);
  }
};

struct PathSystem {
  Inputs data;
  F f;
  LCH14ReedSolomonFactory<F> rs{f};
  Sys system;
  Domain<F> &h;
  pf::Fold<F> fold;
  Ref<F, Bit, Public> prefix, endpoint;
  Ref<F, Bit, Committed> secret, index;
  std::optional<Ref<F, Bit, Committed>> siblings;

  PathSystem(bool chain, size_t width)
      : data(chain),
        system(std::string("slh-shake128s.path.") + (chain ? "wots." : "xmss.") +
               std::to_string(width)),
        h(system.domain(proofs::gordiehowe::examples::domain_profile<P>(f, rs), "H")),
        fold(h, chain ? 15 : 9, width),
        prefix(h.pub(Bit{}, "seed-and-address", data.prefix.size() * 8)),
        endpoint(h.pub(Bit{}, "endpoint", 128)),
        secret(h.priv(Bit{}, "leaf-or-signature-block", 128)),
        index(h.priv(Bit{}, "path-index", chain ? 4 : 9)) {
    PathOps ops(h, fold);
    if (chain) {
      slh::Verification<PathOps> v(ops);
      v.start_seed(Bits(prefix).slice(0, 128));
      assert_equal(v.chain(Bits(prefix), Bits(secret), Bits(index)), endpoint, "chain.end");
    } else {
      siblings = h.priv(Bit{}, "authentication-path", 9 * 128);
      Bits node(secret);
      for (size_t level = 0; level < 9; ++level) {
        const Bits sib = Bits(*siblings).slice(128 * level, 128 * (level + 1));
        const auto swap = ops.wire(Bits(index).at(level) & (node + sib));
        Bits parent = ops.bytes(u32(0));
        if (level < 8) {
          Bits shifted = Bits(index).slice(level + 1, 9);
          const size_t n = shifted.size();
          shifted = shifted.concat(ops.bytes(u32(0)).slice(0, 32 - n));
          std::vector<size_t> be(32);
          for (size_t i = 0; i < 32; ++i) be[i] = 8 * (3 - i / 8) + i % 8;
          parent = shifted.reindex(be);
        }
        node = fold.hash(Bits(prefix)
                             .concat(ops.bytes(u32(level + 1)))
                             .concat(parent)
                             .concat(node + swap)
                             .concat(sib + swap));
      }
      assert_equal(node, endpoint, "xmss.root");
    }
    fold.finish();
  }

  Sys::Assignment statement(const Octets &root) const {
    Sys::Assignment a;
    a.set(prefix, slh::input_bits(f, data.prefix));
    a.set(endpoint, slh::input_bits(f, root));
    return a;
  }

  Sys::Assignment witness(bool splice = false, bool corrupt = false) const {
    Sys::Assignment w;
    w.set(secret, slh::input_bits(f, data.secret));
    const auto i = data.wots ? data.start : data.index;
    auto bits = slh::input_bits(f, Octets{uint8_t(i), uint8_t(i >> 8)});
    bits.resize(data.wots ? 4 : 9);
    w.set(index, std::move(bits));
    if (siblings) w.set(*siblings, slh::input_bits(f, data.siblings));
    if (fold.states) {
      std::vector<pf::Call> calls;
      data.walk(
          [&](const Octets &m) {
            calls.emplace_back(m);
            return calls.back().digest();
          },
          splice);
      fold.assign(w, calls, corrupt);
    }
    return w;
  }
};

static int run(bool chain, size_t width, size_t reps, bool check) {
  const auto start = Clock::now();
  PathSystem relation(chain, width);
  const auto compiled = compile(relation.system);
  const double setup = ms(start);
  const auto root = relation.data.endpoint();
  const auto prep = compiled->prepare(relation.statement(root));
  SecureRandomEngine rng;
  std::vector<uint8_t> last;
  for (size_t i = 0; i < reps; ++i) {
    const auto t = Clock::now();
    const auto w = relation.witness();
    const double assemble = ms(t);
    auto proof = prep.prove(w, rng);
    const double prove = ms(t);
    const auto tv = Clock::now();
    const bool accepted = prep.verify(proof);
    const double verify = ms(tv);
    std::printf("%s,%zu,%zu,%zu,%zu,%zu,%.3f,%.3f,%.3f,%.3f,%d\n", chain ? "wots" : "xmss", width,
                i + 1, relation.fold.count,
                relation.fold.total_planes * pf::kRounds * pf::kStateBits / 8, proof.size(),
                assemble, prove, verify, setup, int(accepted));
    std::fflush(stdout);
    if (!accepted) throw std::runtime_error("honest path rejected");
    last = std::move(proof);
  }
  if (check) {
    auto wrong = root;
    wrong[0] ^= 1;
    if (compiled->prepare(relation.statement(wrong)).verify(last))
      throw std::runtime_error("wrong public endpoint accepted");
    last.back() ^= 0x80;
    if (prep.verify(last)) throw std::runtime_error("changed proof accepted");
    if (width > 1) {
      for (bool splice : {false, true}) {
        const auto bad = compiled->prepare(relation.statement(relation.data.endpoint(splice)));
        const auto w = relation.witness(splice, !splice);
        std::vector<uint8_t> p;
        try {
          p = bad.prove(w, rng);
        } catch (const std::exception &e) {
          if (std::string(e.what()) == "prover: a domain failed to prove") continue;
          throw;
        }
        if (bad.verify(p)) throw std::runtime_error("false path or quotient accepted");
      }
    }
    for (size_t value : {size_t(0), chain ? size_t(15) : size_t(511)}) {
      if (chain)
        relation.data.start = value;
      else
        relation.data.index = value;
      const auto edge = compiled->prepare(relation.statement(relation.data.endpoint()));
      if (!edge.verify(edge.prove(relation.witness(), rng)))
        throw std::runtime_error("valid boundary witness rejected");
    }
    std::fprintf(stderr, "boundary and rejection checks passed\n");
  }
  return 0;
}

int main(int argc, char **argv) {
  try {
    if (argc < 4 || argc > 5)
      throw std::invalid_argument("slh_shake_path_bench wots|xmss WIDTH REPS [--check]");
    const std::string kind = argv[1];
    const size_t width = std::stoul(argv[2]), reps = std::stoul(argv[3]);
    if ((kind != "wots" && kind != "xmss") || !reps ||
        (argc == 5 && std::string(argv[4]) != "--check"))
      throw std::invalid_argument("invalid arguments");
    return run(kind == "wots", width, reps, argc == 5);
  } catch (const std::exception &e) {
    std::fprintf(stderr, "%s\n", e.what());
    return 1;
  }
}
