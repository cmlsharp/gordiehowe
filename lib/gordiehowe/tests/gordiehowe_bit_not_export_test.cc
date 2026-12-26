// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe tests: the smallest relation over H = GF(2^256), exported as
// formal's fixtures of the exported packing edges (Lean `EdgeBasis.edges`).
//
//   BitNot    one domain H over GF(2^256) at QROMParams: public bit x,
//             private bit y, x + y = 1 (in characteristic 2, x + y + 1 = 0)
//   Default   the compiler's default chain, GF(2) <16 GF(2^16) <16
//             GF(2^256) (edges 1:16:s and 16:16:m), with no forced chain:
//             an honest proof is accepted, the export has a proof system,
//             and the full export (examples::write_plan) is written into
//             GH_V2_EXPORT_DIR's qrom-bit-not/ (Test.BitNot.QROMParams)
//   Tower     the chain GF(2^16) <2 GF(2^32) <8 GF(2^256) (edges 16:2:m
//             and 32:8:m), forced by CompileOptions::forced_chains as a
//             fixture of an edge no default plan takes: written into
//             qrom-bit-not-tower/ (Test.BitNotTower.QROMParams)
//   Chain2/4/8  the bit's chain GF(2) < GF(2^b) < GF(2^16) for b = 2, 4,
//             8, forced: squaring-chain edges over GF(2) and over GF(2^b)
//             (1:b:s, b:(16/b):s), written into qrom-bit-not-chain<b>/
//             (Test.BitNotChain<b>.QROMParams)
//   Byte      BitNot with a private pair of GF(2^8) values z0 = z1, at the
//             default chain, GF(2) <8 GF(2^8) <4 GF(2^32) <8 GF(2^256): the
//             declared subfield GF(2^8) packs with squaring-chain masks over
//             GF(2^8) (edges 1:8:s, 8:4:s and 32:8:m), written into
//             qrom-bit-not-byte/ (Test.BitNotByte.QROMParams)
//   Nibble    the same with a pair of GF(2^4) values, at the default chain
//             GF(2) <4 GF(2^4) <8 GF(2^32) <8 GF(2^256) (edges 1:4:s, 4:8:s
//             and 32:8:m), written into qrom-bit-not-nibble/
//             (Test.BitNotNibble.QROMParams)
//   Bases     each edge's stage bases are in the exported packing
//             descriptor, once per edge
// GH_V2_EXPORT_DIR unset, the exports go to a temporary directory
// (scripts/regenerate_exports.py writes the fixtures).

#include <cstdlib>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/plan_proofs.h"
#include "gordiehowe/examples/shared/domain_profile.h"
#include "gordiehowe/examples/shared/program_testing.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/tests/compiled_test.h"
#include "gordiehowe/tests/scratch_dir.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"
#include "random/secure_random_engine.h"

namespace proofs::gordiehowe::examples {
namespace {

// The suite's tests export or read the realized program.
using BitNotExport = CompiledTest;

using ParamSet = param_sets::QROMParams;
using Env = HashEnv<ParamSet>;
using HF = typename Env::HF;
using Sys = ConstraintSystem<ParamSet::ProtocolHash, HF>;
using HE = Expr<HF, Bit>;

const Env &env() {
  static const Env *e = new Env;
  return *e;
}

// A private pair z of values of the subfield GF(2^D) of H, with z0 = z1.
template <size_t D>
struct SubfieldPair {
  Ref<HF, Subfield<GF<D>>, Committed> z;
  explicit SubfieldPair(Domain<HF> &H) : z(H.priv(Subfield<GF<D>>{}, "z", 2)) {
    assert_zero(z[0] + z[1], "z0 = z1");
  }
  // z0 = z1 = the element of GF(2^D) with code V.
  void set(Sys::Assignment &w, uint64_t v) const {
    const HF &f = env().hf;
    const HF::Elt b = SubfieldInfo<HF>::get(f, D).word(f, v);
    w.set(z, std::vector<HF::Elt>{b, b});
  }
};

// x + y = 1 over H, with SUB = 8 or 4 also a pair of GF(2^SUB) values
// (SubfieldPair), compiled with OPTIONS.
struct BitNot {
  Sys cs{"bit-not"};
  Domain<HF> &H;
  Ref<HF, Bit, Public> x;
  Ref<HF, Bit, Committed> y;
  std::unique_ptr<SubfieldPair<8>> z8;
  std::unique_ptr<SubfieldPair<4>> z4;
  std::unique_ptr<Sys::Compiled> c;
  explicit BitNot(const CompileOptions &options, size_t sub = 0)
      : H(cs.domain(domain_profile<ParamSet>(env().hf, env().rsh), "H")),
        x(H.pub(Bit{}, "x", 1)),
        y(H.priv(Bit{}, "y", 1)) {
    const HE one = H.constant(Bit{}, std::vector<uint64_t>{1}, Shape{1});
    assert_zero(HE(x) + HE(y) + one, "not");
    if (sub == 8) z8 = std::make_unique<SubfieldPair<8>>(H);
    if (sub == 4) z4 = std::make_unique<SubfieldPair<4>>(H);
    c = compile(cs, mac_profile<ParamSet>("bit-not"), options);
  }
  // The witness y = 1 + x, and the pair's values 0x5a (GF(2^8)) or 0xa
  // (GF(2^4)).
  Sys::Assignment witness(bool xv) const {
    const HF &f = env().hf;
    Sys::Assignment w;
    w.set(y, std::vector<HF::Elt>{xv ? f.zero() : f.one()});
    if (z8) z8->set(w, 0x5a);
    if (z4) z4->set(w, 0xa);
    return w;
  }
};

// Proves WITNESS against STATEMENT on C and verifies; with CHEATING, a
// witness that does not satisfy the relation, the prover's own check off. A
// proof the prover refuses is a rejection.
bool proves(const Sys::Compiled &c, const Sys::Assignment &statement,
            const Sys::Assignment &witness, bool cheating = false) {
  auto prep = c.prepare(statement);
  Sys::ProveOptions opt;
  opt.require_satisfied = !cheating;
  SecureRandomEngine rng;
  try {
    return prep.verify(prep.prove(witness, rng, opt));
  } catch (const std::runtime_error &) {
    return false;
  }
}

std::string env_or(const char *name, const std::string &other) {
  const char *e = std::getenv(name);
  return e != nullptr && *e != 0 ? std::string(e) : other;
}

// The checks of the fixture M: its edges are EDGES, an honest proof is
// accepted and a false statement is not, the export has a proof system and
// its packing descriptor holds each edge's stage bases; its full export as
// CONFIG into GH_V2_EXPORT_DIR's SUB/.
void exports_bit_not(const BitNot &m, const std::vector<std::string> &edges,
                     const std::string &config, const std::string &sub) {
  const HF &f = env().hf;
  for (const bool xv : {false, true}) {
    Sys::Assignment st;
    st.set(m.x, std::vector<HF::Elt>{xv ? f.one() : f.zero()});
    EXPECT_TRUE(proves(*m.c, st, m.witness(xv))) << xv;
    EXPECT_FALSE(proves(*m.c, st, m.witness(!xv), /*cheating=*/true)) << xv;
  }
  compiler::ExportMeta meta{config, ParamSet::kId,
                            env_or("GH_V2_EXPORT_COMMIT", "test"),
                            env_or("GH_V2_EXPORT_RUN", "test"), 0, 0};
  const compiler::ProgramData program = compiler::build_program(*m.c, meta);
  check_program(program);
  const compiler::ProofModuleData data =
      compiler::proof_module_data(*m.c, meta, program);
  ASSERT_EQ(data.domain_data.size(), 1u);
  EXPECT_EQ(data.domain_data[0].edges, edges);
  const compiler::SystemPlan sp = compiler::system_plan(data);
  ASSERT_TRUE(sp.ok) << sp.why;
  // Each edge's stage bases, once: as many basis elements as its relative
  // degree, and their codes in the descriptor.
  ASSERT_EQ(data.packing_queries.size(), 1u);
  const auto &q = data.packing_queries[0];
  ASSERT_EQ(q.bases.size(), edges.size());
  for (size_t k = 0; k < edges.size(); ++k) {
    const std::string &e = edges[k];
    EXPECT_EQ(q.bases[k].first, e);
    const size_t a = e.find(':'), b = e.find(':', a + 1);
    const size_t d = std::stoull(e.substr(a + 1, b - a - 1));
    EXPECT_EQ(q.bases[k].second.first.size(), d) << e;
    EXPECT_EQ(q.bases[k].second.second.size(), d) << e;
  }
  const std::string desc = compiler::packing_desc_text(data, sp, 0);
  EXPECT_NE(desc.find("bases := [(" + edges[0].substr(0, edges[0].find(':'))),
            std::string::npos)
      << desc;
  const std::string root =
      env_or("GH_V2_EXPORT_DIR", scratch_dir() + "gh_bit_not_export") + "/" + sub;
  std::string path, why;
  try {
    path = write_plan(*m.c, root, meta);
  } catch (const std::exception &ex) {
    why = ex.what();
  }
  EXPECT_EQ(why, "");
}

TEST_F(BitNotExport, Default) {
  const BitNot m{CompileOptions{}};
  exports_bit_not(m, {"1:16:s", "16:16:m"}, "bit-not", "qrom-bit-not");
}

TEST_F(BitNotExport, Tower) {
  CompileOptions o;
  o.forced_chains = {{{1, 256}, {1, 16, 32, 256}}, {{16, 256}, {16, 32, 256}}};
  const BitNot m{o};
  exports_bit_not(m, {"1:16:s", "16:2:m", "32:8:m"}, "bit-not-tower",
                  "qrom-bit-not-tower");
}

// The bit's chain through GF(2^b), forced: a squaring-chain edge over GF(2)
// and one over GF(2^b).
void exports_chain(size_t b) {
  CompileOptions o;
  o.forced_chains = {{{1, 256}, {1, b, 16, 256}}};
  const BitNot m{o};
  const std::string s = std::to_string(b);
  exports_bit_not(m, {"1:" + s + ":s", s + ":" + std::to_string(16 / b) + ":s", "16:16:m"},
                  "bit-not-chain" + s, "qrom-bit-not-chain" + s);
}

TEST_F(BitNotExport, Chain2) { exports_chain(2); }
TEST_F(BitNotExport, Chain4) { exports_chain(4); }
TEST_F(BitNotExport, Chain8) { exports_chain(8); }

TEST_F(BitNotExport, Byte) {
  const BitNot m{CompileOptions{}, /*sub=*/8};
  exports_bit_not(m, {"1:8:s", "8:4:s", "32:8:m"}, "bit-not-byte", "qrom-bit-not-byte");
}

TEST_F(BitNotExport, Nibble) {
  const BitNot m{CompileOptions{}, /*sub=*/4};
  exports_bit_not(m, {"1:4:s", "4:8:s", "32:8:m"}, "bit-not-nibble", "qrom-bit-not-nibble");
}

}  // namespace
}  // namespace proofs::gordiehowe::examples
