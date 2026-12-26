// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe runtime files (compiler/runtime_file.h, system.h's
// runtime_file, write_runtime_file and load; gordiehowe_test binary): a
// system declared in a witness pass (core.h's WitnessPass) and loaded from
// its runtime file has the digest, report, plan and circuit ids of the
// fresh compile that wrote it, refuses the exports, the realized program
// and the range realizations, which the file does not hold, and a further
// compile, and proofs cross between the two, under the test profile and
// under measured rates with a Ligero target, with a batched predicate
// whose operand map the file stores; the file is a GHC container any
// reader walks; a corrupted, truncated, extended or other-format file is
// refused on parse; a file whose header names another compiler build,
// system, profile, domain profile, count of the relation's own nodes or
// skeleton of them is refused on load, and so is a file whose system,
// recipes or domain state does not read; compile options travel with the
// file; the process's runtime directory writes and then loads each
// system; a verifier's system declares the domains only (load_verifier)
// and reads the statement by name. The compiler features that
// the stored decisions carry (the tableau rate search, the leaves' salt
// length, the evaluation test) are checked fresh and loaded.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <filesystem>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include <fcntl.h>
#include <unistd.h>
#include <zstd.h>

#include "gordiehowe/compiler/ghc.h"
#include "gordiehowe/compiler/plan_export.h"
#include "gordiehowe/compiler/plan_program.h"
#include "gordiehowe/compiler/plan_proofs.h"
#include "gordiehowe/compiler/realized_program_io.h"
#include "gordiehowe/compiler/runtime_file.h"
#include "gordiehowe/lib/arith.h"
#include "gordiehowe/tests/gordiehowe_test.h"
#include "gordiehowe/membership.h"
#include "sumcheck/circuit.h"
#include "sumcheck/equad.h"
#include "sumcheck/quad.h"
#include "sumcheck/quad_builder.h"
#include "util/diagnostics.h"

namespace proofs::gordiehowe {
namespace {

using Profile = DomainProfile<AF, RSA, SHA384>;
using compiler::RuntimeFile;

// The test profile at Ligero rate RATE and NREQ opened columns, block_enc
// from the same parameters.
Profile profile_at(size_t rate, size_t nreq) {
  Profile p = env().profile();
  p.rate = rate;
  p.nreq = nreq;
  const RS *r = &env().rs;
  p.block_enc = [r, rate, nreq](const Circuit<AF> &, size_t nw, size_t nq) {
    return r->block_enc<SHA384>("gordiehowe", nw, nq, rate, nreq);
  };
  return p;
}

// The test profile under measured placement rates (so a provisional pass
// runs and placements are costed) and the classical Ligero target (so the
// tableau search runs).
Profile measured_profile() {
  Profile p = env().profile();
  p.rates.gkr_term = 0.25;
  p.rates.commit_full = 1.5;
  p.rates.stage.chains = {{{1, 4}, 1, 1, 1, 1, 1, 1},
                          {{1, 2, 4}, 1, 1, 1, 1, 1, 1}};
  p.target = compiler::LigeroTarget::kClassical;
  p.block_grid = compiler::BlockGrid::kPowerOfTwoBlock;
  return p;
}

// The plan export of C, or the message it fails with.
std::string plan_export(const Sys::Compiled &c) {
  try {
    return compiler::export_lean_plan(c, {"runtime", "test", "x", "x"});
  } catch (const std::exception &e) {
    return std::string("failed: ") + e.what();
  }
}

// The relation: x, four Subfield values, rows of the public table
// rows and below 1000 (assert_in's keyed lookup closure and the range
// lowering's digits), and y = x * x + C in the circuit, z = x + 5 in
// affine rows.
struct FileSystem {
  Sys cs{"gh-runtime-file"};
  Ref<AF> rows, x, y, z;
  // BATCH: the square, as one of z - 5, in a batch (its operand map in
  // the file's kernels section), else of x in the circuit. X_NAME: the
  // name of x; EXTRA: one more input, w, declared last.
  explicit FileSystem(const Profile &p, uint64_t c = 3, bool batch = false,
                      const std::string &x_name = "x", bool extra = false) {
    auto &A = cs.domain(p, "A");
    const auto r = A.pub(Subfield{}, "rows", 8);
    const auto xs = A.priv(Subfield{}, x_name, 4);
    const auto ys = A.priv(Field{}, "y", 4);
    const auto zs = A.priv(Field{}, "z", 4);
    assert_in(xs, in_table(cs, "t", r), "m");
    assert_range(xs, 1000, "r");
    if (batch)
      assert_zero((zs - 5) * (zs - 5) + c - ys, "square")
          .pin(Placement::kBatch);
    else
      assert_zero(xs * xs + c - ys, "square").pin(Placement::kCircuit);
    assert_zero(xs + 5 - zs, "shift");
    if (extra) A.priv(Field{}, "w", 1);
    rows = r;
    x = xs;
    y = ys;
    z = zs;
  }
  std::unique_ptr<Sys::Compiled> compile(const CompileProfile &cp = {}) {
    return gordiehowe::compile(cs, cp, CompileOptions{});
  }
  std::unique_ptr<Sys::Compiled> compile(const CompileOptions &options,
                                         const CompileProfile &cp = {}) {
    return gordiehowe::compile(cs, cp, options);
  }
  // The system loaded from the runtime file F.
  std::unique_ptr<Sys::Compiled> load(const compiler::RuntimeFile &f,
                                      const CompileProfile &cp = {}) {
    CompileOptions o;
    o.runtime = std::make_shared<const compiler::RuntimeFile>(f);
    return gordiehowe::compile(cs, cp, o);
  }
  Assignment statement() const {
    const AF &af = env().af;
    Vec r;
    for (uint64_t v : {7, 11, 13, 17, 19, 23, 29, 31})
      r.push_back(af.of_scalar(v));
    Assignment st;
    st.set(rows, r);
    return st;
  }
  Assignment witness(uint64_t c = 3) const {
    const AF &af = env().af;
    Vec xv, yv, zv;
    for (uint64_t v : {11, 29, 7, 11}) {
      xv.push_back(af.of_scalar(v));
      yv.push_back(af.of_scalar(v * v + c));
      zv.push_back(af.of_scalar(v + 5));
    }
    Assignment w;
    w.set(x, xv).set(y, yv).set(z, zv);
    return w;
  }
};

// A proof by A's prover verifies under B (both compiled from one relation).
bool proves_across(const Sys::Compiled &a, const Sys::Compiled &b,
                   const FileSystem &s) {
  SecureRandomEngine rng;
  const auto proof = a.prepare(s.statement()).prove(s.witness(), rng);
  // A proof of another format may fail to parse.
  try {
    return b.prepare(s.statement()).verify(proof);
  } catch (const std::runtime_error &) {
    return false;
  }
}

// A fresh directory under the test's temporary directory, removed with
// the fixture.
struct TempDir {
  std::string dir = ::testing::TempDir() + "/gh-runtime-file-" +
                    std::to_string(static_cast<long>(::getpid())) + "-" +
                    ::testing::UnitTest::GetInstance()
                        ->current_test_info()
                        ->name();
  TempDir() { std::filesystem::remove_all(dir); }
  ~TempDir() { std::filesystem::remove_all(dir); }
};

// Whether parsing BYTES as a runtime file is refused.
bool parse_refused(const std::vector<uint8_t> &bytes) {
  try {
    RuntimeFile::parse(bytes);
  } catch (const RuntimeFileError &) {
    return true;
  }
  return false;
}

// The message of the RuntimeFileError FN throws ("" when it throws none).
template <class Fn>
std::string refusal(Fn &&fn) {
  try {
    fn();
  } catch (const RuntimeFileError &e) {
    return e.what();
  }
  return "";
}

// F with its section NAME replaced by BYTES (every other section copied):
// a file whose integrity holds.
RuntimeFile with_section(const RuntimeFile &f, const std::string &name,
                         const std::vector<uint8_t> &bytes) {
  RuntimeFile g;
  for (const auto &e : f.entries())
    g.add(e.name, e.role, e.name == name ? bytes : e.copy());
  return RuntimeFile::parse(g.bytes());
}

// The header of F with its compiler digest replaced by DIGEST.
std::vector<uint8_t> header_with_compiler(const RuntimeFile &f,
                                          const std::string &digest) {
  compiler::ByteReader h = f.at("header").reader();
  h.str();
  std::vector<uint8_t> out;
  put_str(out, digest);
  const auto &e = f.at("header");
  out.insert(out.end(), e.ptr() + h.pos(), e.ptr() + e.size);
  return out;
}

// Under PROFILE: a fresh compile and the system loaded from its runtime
// file, with one digest, report, domain plans and circuit ids; the
// realized program, the Lean module and the plan export, which read the
// compile's program and certificates, are the fresh system's alone (the
// loaded one refuses them); proofs cross between them; a witness off the
// table fails under the loaded system.
void loaded_matches_fresh(const Profile &profile, bool batch = false) {
  FileSystem s0(profile, 3, batch);
  const auto fresh = s0.compile();
  EXPECT_FALSE(fresh->loaded());
  const RuntimeFile f = RuntimeFile::parse(runtime_file(*fresh).bytes());
  // The prover's and verifier's system: the relation declared in a
  // witness pass, which records no constraint.
  std::optional<FileSystem> s1_;
  {
    const WitnessPass wp;
    s1_.emplace(profile, 3, batch);
  }
  FileSystem &s1 = *s1_;
  ASSERT_TRUE(s1.cs.witness());
  const auto loaded = s1.load(f);
  ASSERT_TRUE(loaded->loaded());
  // It holds the relation's own nodes only: no compile lowers or builds
  // it, and no range realization is held.
  EXPECT_THROW(s1.compile(), CompileError);
  EXPECT_THROW(loaded->realization("r"), CompileError);
  EXPECT_NO_THROW(s0.cs.realization("r"));
  EXPECT_EQ(loaded->digest(), fresh->digest());
  EXPECT_EQ(loaded->report(), fresh->report());
  for (size_t i = 0; i < loaded->num_domains(); ++i) {
    std::vector<uint8_t> a, b;
    compiler::save_state(a, loaded->compiled_domain(i).plan());
    compiler::save_state(b, fresh->compiled_domain(i).plan());
    EXPECT_EQ(a, b) << "domain " << i << "'s plan";
  }
  EXPECT_THROW(loaded->program(), std::runtime_error);
  const compiler::ExportMeta meta{"runtime-file", "test", "", "", 0, 0, ""};
  EXPECT_NO_THROW(compiler::export_lean_program(*fresh, meta));
  EXPECT_EQ(plan_export(*fresh).rfind("failed", 0), std::string::npos)
      << plan_export(*fresh);
  EXPECT_EQ(plan_export(*loaded),
            "failed: plan export: the system was loaded from a runtime file; "
            "an export needs the system compiled");
  // The V2 record and the proof modules read the compile's GKR
  // certificate: a loaded system refuses them too.
  for (size_t i = 0; i < loaded->num_domains(); ++i) {
    EXPECT_NO_THROW(fresh->compiled_domain(i).v2_record());
    EXPECT_THROW(loaded->compiled_domain(i).v2_record(), std::runtime_error);
  }
  {
    const compiler::ExportMeta pm{"runtime-file", "test", "x", "x", 0, 0, ""};
    EXPECT_THROW(compiler::proof_module_data(*loaded, pm,
                                             compiler::ProgramData{}),
                 std::runtime_error);
  }
  for (size_t i = 0; i < loaded->num_domains(); ++i)
    EXPECT_EQ(std::string(reinterpret_cast<const char *>(
                              loaded->compiled_domain(i).circuit_id()),
                          Sys::Compiled::Hash::kDigestSize),
              std::string(reinterpret_cast<const char *>(
                              fresh->compiled_domain(i).circuit_id()),
                          Sys::Compiled::Hash::kDigestSize));
  EXPECT_TRUE(proves_across(*loaded, *fresh, s1));
  EXPECT_TRUE(proves_across(*fresh, *loaded, s1));
  // A witness off the table fails under the loaded system.
  const AF &af = env().af;
  Assignment bad = s1.witness();
  bad.set(s1.x, Vec{af.of_scalar(12), af.of_scalar(29), af.of_scalar(7),
                    af.of_scalar(11)});
  SecureRandomEngine rng;
  bool rejected = true;
  try {
    rejected = !loaded->prepare(s1.statement())
                    .verify(loaded->prepare(s1.statement()).prove(bad, rng));
  } catch (const std::exception &) {
  }
  EXPECT_TRUE(rejected);
}

TEST(GordieHoweRuntimeFile, LoadedMatchesFresh) {
  loaded_matches_fresh(env().profile());
}

// Measured rates and a Ligero target: the load reads the provisional
// tableau, the placements and the Ligero choice from the file.
TEST(GordieHoweRuntimeFile, LoadedMatchesFreshMeasured) {
  ASSERT_TRUE(measured_profile().rates.measured());
  loaded_matches_fresh(measured_profile());
}

// A batched predicate: the load reads its kernel (a field map) from the
// domain's state, under the test profile and under measured rates.
TEST(GordieHoweRuntimeFile, LoadedMatchesFreshBatched) {
  loaded_matches_fresh(env().profile(), true);
  loaded_matches_fresh(measured_profile(), true);
  FileSystem s(env().profile(), 3, true);
  const auto c = s.compile();
  const RuntimeFile f = runtime_file(*c);
  EXPECT_GT(f.at("domain0.state").size, 0u);
}

// The polynomial opening test (DomainProfile::polynomial_test): the load
// reads its parameters (the batching degree among them) from the file.
TEST(GordieHoweRuntimeFile, LoadedMatchesFreshPolynomial) {
  Profile p = measured_profile();
  p.polynomial_test = true;
  loaded_matches_fresh(p);
}

// internal::assertion with several constraints: a compile runs the body, a
// witness pass skips it, and both declare the same values, so the file loads
// and a false witness fails under the loaded system. A body that declares a
// value is a CompileError when it runs. A relation whose values differ from
// the file's is refused, whatever its constraint bodies say.
TEST(GordieHoweRuntimeFile, WitnessPassSkipsConstraintBodies) {
  struct S {
    Sys cs{"gh-constraint-bodies"};
    Ref<AF> x, y;
    size_t runs = 0;
    explicit S(size_t extra = 0) {
      auto &A = cs.domain(env().profile(), "A");
      const auto xs = A.priv(Field{}, "x", 4);
      const auto ys = A.priv(Field{}, "y", 4, depends_on(xs),
                             [](const Vec &v) {
                               const AF &af = env().af;
                               Vec o;
                               for (const auto &e : v)
                                 o.push_back(af.mulf(e, e));
                               return o;
                             });
      internal::assertion(
          A,
          [](size_t *runs, const auto &xs, const auto &ys) {
            ++*runs;
            assert_zero(xs * xs - ys, "square");
          },
          &runs, xs, ys);
      const Predicate p = internal::assertion(
          A,
          [](size_t *runs, const auto &xs) {
            ++*runs;
            return assert_zero(as_expr(xs).slice(0, 1) - 3, "first");
          },
          &runs, xs);
      p.pin(Placement::kAffine);
      if (extra != 0) A.priv(Field{}, "w", extra);
      x = xs;
      y = ys;
    }
    Assignment witness(uint64_t first) const {
      const AF &af = env().af;
      Assignment w;
      w.set(x, Vec{af.of_scalar(first), af.of_scalar(4), af.of_scalar(5),
                   af.of_scalar(6)});
      return w;
    }
  };
  S s0;
  EXPECT_EQ(s0.runs, 2u);
  const auto fresh =
      gordiehowe::compile(s0.cs, CompileProfile{}, CompileOptions{});
  CompileOptions o;
  o.runtime = std::make_shared<const RuntimeFile>(
      RuntimeFile::parse(runtime_file(*fresh).bytes()));
  std::optional<S> s1, s2;
  {
    const WitnessPass wp;
    s1.emplace();
    s2.emplace(1);
  }
  EXPECT_EQ(s1->runs, 0u);
  const auto loaded = gordiehowe::compile(s1->cs, CompileProfile{}, o);
  ASSERT_TRUE(loaded->loaded());
  EXPECT_EQ(loaded->digest(), fresh->digest());
  SecureRandomEngine rng;
  const auto good = loaded->prepare(Assignment{}).prove(s1->witness(3), rng);
  EXPECT_TRUE(fresh->prepare(Assignment{}).verify(good));
  bool rejected = true;
  try {
    const auto bad = loaded->prepare(Assignment{}).prove(s1->witness(7), rng);
    rejected = !fresh->prepare(Assignment{}).verify(bad);
  } catch (const std::exception &) {
  }
  EXPECT_TRUE(rejected);
  EXPECT_NE(refusal([&] {
              gordiehowe::compile(s2->cs, CompileProfile{}, o);
            }),
            "");
  // A body that declares a value.
  Sys v{"gh-constraint-declares"};
  auto &A = v.domain(env().profile(), "A");
  const auto z = A.priv(Field{}, "z", 1);
  EXPECT_THROW(internal::assertion(
                   A,
                   [](Domain<AF> *A, const auto &z) {
                     assert_zero(z - A->priv(Field{}, "hidden", 1), "copy");
                   },
                   &A, z),
               CompileError);
  // A view of a handle is a value too (an expression's is not).
  const auto t = A.priv(Field{}, "t", 2);
  EXPECT_THROW(
      internal::assertion(
          A, [](const auto &t) { assert_zero(t.slice(0, 1), "view"); }, t),
      CompileError);
}

// An assertion gadget (internal::assertion) returns before its body in a
// witness pass, with a predicate whose pin nothing reads, as assert_zero's
// is; a compile runs the body, raises its shape errors, and refuses a body
// that declares a value.
TEST(GordieHoweRuntimeFile, WitnessPassSkipsAssertionGadgets) {
  using lib::arith::assert_add_majority;
  size_t runs = 0;
  auto state = [&](Sys &cs) {
    auto &A = cs.domain(env().profile(), "A");
    const auto s = A.priv(Bit{}, "s", 8);
    const auto x = A.priv(Bit{}, "x", 8);
    const auto y = A.priv(Bit{}, "y", 8);
    assert_add_majority(as_expr(s), as_expr(x), as_expr(y))
        .pin(Placement::kCircuit);
    assert_zero(s * x - y).pin(Placement::kCircuit);
    const Predicate p = internal::assertion(
        A,
        [](size_t *runs, const auto &s, const auto &x, const auto &y) {
          ++*runs;
          return assert_zero(x * y - s);
        },
        &runs, s, x, y);
    p.pin(Placement::kCircuit);
    return A.predicates().size();
  };
  Sys whole{"gh-assertion"};
  EXPECT_EQ(state(whole), 3u);
  EXPECT_EQ(runs, 1u);
  {
    const WitnessPass wp;
    Sys pass{"gh-assertion"};
    EXPECT_EQ(state(pass), 0u);
    EXPECT_EQ(pass.graph().nodes.size(), whole.graph().nodes.size());
  }
  EXPECT_EQ(runs, 1u);
  Sys v{"gh-assertion-errors"};
  auto &A = v.domain(env().profile(), "A");
  const auto z = A.priv(Bit{}, "z", 8);
  const auto w = A.priv(Bit{}, "w", 4);
  EXPECT_THROW(assert_add_majority(as_expr(z), as_expr(z), as_expr(w)),
               CompileError);
  EXPECT_THROW(internal::assertion(
                   A,
                   [](Domain<AF> *A, const auto &z) {
                     return assert_zero(z - A->priv(Bit{}, "hidden", 8));
                   },
                   &A, z),
               CompileError);
}

// A verifier's load (load_verifier): a system that declares the domains
// only loads the file, takes the fresh compile's digest, reads the
// statement by name (statement_bytes, read_statement) and accepts the
// fresh prover's proof; a statement off the proof's is rejected. A system
// that declares its relation is refused, and so is a file whose relation
// has a public value computed by a closure with no recipe.
TEST(GordieHoweRuntimeFile, VerifierLoadsWithoutRelation) {
  const TempDir d;
  FileSystem s0(env().profile());
  const auto fresh = s0.compile();
  const std::string path = d.dir + "/system.runtime.ghc";
  write_runtime_file(*fresh, path);
  Sys v{"gh-runtime-file"};
  v.domain(env().profile(), "A");
  const auto loaded = load_verifier(v, CompileProfile{}, path);
  ASSERT_TRUE(loaded->loaded());
  EXPECT_EQ(loaded->digest(), fresh->digest());
  SecureRandomEngine rng;
  const auto proof = fresh->prepare(s0.statement()).prove(s0.witness(), rng);
  const auto bytes = statement_bytes(*fresh, s0.statement());
  EXPECT_TRUE(loaded->prepare(read_statement(*loaded, bytes)).verify(proof));
  // Another row in the table: rejected.
  FileSystem other(env().profile());
  Assignment st2;
  const AF &af = env().af;
  Vec r;
  for (uint64_t x : {7, 11, 13, 17, 19, 23, 29, 37}) r.push_back(af.of_scalar(x));
  st2.set(other.rows, r);
  bool rejected = true;
  try {
    rejected = !loaded->prepare(read_statement(*loaded, statement_bytes(*fresh, st2)))
                    .verify(proof);
  } catch (const std::exception &) {
  }
  EXPECT_TRUE(rejected);
  // A system that declares its relation.
  FileSystem s1(env().profile());
  EXPECT_NE(refusal([&] { load_verifier(s1.cs, CompileProfile{}, path); }),
            "");
  // A public value the relation computes by a closure (no recipe).
  Sys c{"gh-runtime-closure"};
  {
    auto &A = c.domain(env().profile(), "A");
    const auto x = A.pub(Field{}, "x", 2);
    const auto y = A.pub(Field{}, "y", 2, depends_on(x), computes("double"),
                         [](const Vec &v) { return Vec{v[0], v[1]}; });
    const auto w = A.priv(Field{}, "w", 2);
    assert_zero(w - y, "w = y");
  }
  const auto cc = gordiehowe::compile(c, CompileProfile{}, CompileOptions{});
  const std::string cpath = d.dir + "/closure.runtime.ghc";
  write_runtime_file(*cc, cpath);
  Sys cv{"gh-runtime-closure"};
  cv.domain(env().profile(), "A");
  const std::string e =
      refusal([&] { load_verifier(cv, CompileProfile{}, cpath); });
  EXPECT_NE(e.find("'y'"), std::string::npos) << e;
}

// write_runtime_file and load(S, P, PATH): the file on disk is the bytes
// runtime_file gives, a GHC version 3 container whose sections a reader
// that knows no runtime type walks (each a ByteArray), and it loads.
TEST(GordieHoweRuntimeFile, WriteAndLoadByPath) {
  const TempDir d;
  FileSystem s0(env().profile());
  const auto fresh = s0.compile();
  const std::string path = d.dir + "/sub/system.runtime.ghc";
  const size_t n = write_runtime_file(*fresh, path);
  const auto file = compiler::read_file(path);
  ASSERT_TRUE(file);
  const std::vector<uint8_t> bytes = file->copy();
  EXPECT_EQ(bytes.size(), n);
  EXPECT_EQ(bytes, runtime_file(*fresh).bytes());
  const auto secs = ghc::read(bytes, ghc::Schema{});
  ASSERT_GE(secs.size(), 5u);
  EXPECT_EQ(secs.at(0).name, "directory");
  EXPECT_EQ(secs.at(1).name, "header");
  EXPECT_EQ(secs.at(2).name, "system");
  EXPECT_EQ(secs.at(3).name, "recipes");
  EXPECT_EQ(secs.at(4).name, "domain0.state");
  FileSystem s1(env().profile());
  const auto loaded = load(s1.cs, CompileProfile{}, path);
  EXPECT_TRUE(loaded->loaded());
  EXPECT_EQ(loaded->digest(), fresh->digest());
  EXPECT_TRUE(proves_across(*loaded, *fresh, s1));
  // A missing file is refused.
  FileSystem s2(env().profile());
  EXPECT_NE(refusal([&] { load(s2.cs, CompileProfile{}, d.dir + "/none"); }),
            "");
}

// The file on disk cut short at any of several lengths (its last byte, half,
// its first bytes, all of it) is refused by a load from its path,
// and so is a directory; a read of more bytes than a file has left fails,
// however many of them it could read.
TEST(GordieHoweRuntimeFile, TruncatedFileRefused) {
  const TempDir d;
  FileSystem s0(env().profile());
  const std::string path = d.dir + "/system.runtime.ghc";
  const size_t n = write_runtime_file(*s0.compile(), path);
  const auto load_refusal = [&](const std::string &at) {
    FileSystem s(env().profile());
    return refusal([&] { load(s.cs, CompileProfile{}, at); });
  };
  EXPECT_EQ(load_refusal(path), "");
  EXPECT_NE(load_refusal(d.dir), "");
  size_t size = n;
  for (size_t cut : {n - 1, n / 2, size_t(100), size_t(3), size_t(0)}) {
    SCOPED_TRACE(cut);
    ASSERT_LT(cut, size);
    std::filesystem::resize_file(path, size = cut);
    EXPECT_NE(load_refusal(path), "");
  }
  std::filesystem::resize_file(path, 100);
  const int fd = ::open(path.c_str(), O_RDONLY);
  ASSERT_GE(fd, 0);
  std::vector<uint8_t> b(100);
  EXPECT_TRUE(compiler::read_exact(fd, b.data(), 60));
  EXPECT_FALSE(compiler::read_exact(fd, b.data(), 41));
  EXPECT_EQ(::lseek(fd, 0, SEEK_SET), 0);
  EXPECT_TRUE(compiler::read_exact(fd, b.data(), 100));
  EXPECT_FALSE(compiler::read_exact(fd, b.data(), 1));
  ::close(fd);
}

// A section whose zstd frame states another length than it holds (more, by
// one byte or by 1 MiB, or less), or whose frame is cut short, does not
// decompress, and a file holding it with its integrity intact is refused on
// load: no byte of the block it would have filled is read.
TEST(GordieHoweRuntimeFile, WrongDecompressedSizeRefused) {
  Profile p = measured_profile();
  p.single_hand = true;
  p.product_free = true;
  FileSystem s0(p);
  const RuntimeFile f = runtime_file(*s0.compile());
  size_t sections = 0;
  for (const char *name : {"system", "recipes", "domain0.state", "domain0.gkr",
                           "domain0.gkr.prover"}) {
    SCOPED_TRACE(name);
    const std::vector<uint8_t> z = f.at(name).copy();
    const auto b = compiler::zstd_unpack(z.data(), z.size());
    ASSERT_TRUE(b);
    // The frame header (RFC 8878, 3.1.1.1): four bytes of magic, the
    // descriptor, a window byte unless the frame is a single segment, no
    // dictionary id, then the content's length in 1, 2, 4 or 8 bytes, the
    // two-byte form less 256.
    ASSERT_GT(z.size(), 16u);
    const uint8_t desc = z[4];
    ASSERT_EQ(desc & 3, 0);
    const size_t at = 5 + ((desc >> 5 & 1) ? 0 : 1);
    const size_t width = size_t(1) << (desc >> 6);
    const uint64_t less = width == 2 ? 256 : 0;
    const uint64_t n = b->size();
    for (const uint64_t m : {n + 1, n + (1 << 20), n - 1, n / 2}) {
      SCOPED_TRACE(m);
      if (m < less || (width < 8 && (m - less) >> (8 * width) != 0)) continue;
      std::vector<uint8_t> w = z;
      for (size_t i = 0; i < width; ++i) w[at + i] = uint8_t((m - less) >> (8 * i));
      ASSERT_EQ(ZSTD_getFrameContentSize(w.data(), w.size()), m);
      EXPECT_FALSE(compiler::zstd_unpack(w.data(), w.size()));
      FileSystem s1(p);
      EXPECT_NE(refusal([&] { s1.load(with_section(f, name, w)); }), "");
      ++sections;
    }
    const std::vector<uint8_t> cut(z.begin(), z.end() - 1);
    EXPECT_FALSE(compiler::zstd_unpack(cut.data(), cut.size()));
    FileSystem s2(p);
    EXPECT_NE(refusal([&] { s2.load(with_section(f, name, cut)); }), "");
  }
  EXPECT_GE(sections, 10u);
}

// A flipped bit anywhere in the file (the container's framing, the
// directory's names, sizes and hashes, any section's bytes) is refused on
// parse: every byte of the first 4 KiB and of the last 256, and a stride
// through the rest.
TEST(GordieHoweRuntimeFile, CorruptedRefused) {
  FileSystem s(measured_profile());
  const std::vector<uint8_t> b = runtime_file(*s.compile()).bytes();
  ASSERT_FALSE(parse_refused(b));
  std::vector<size_t> at;
  for (size_t i = 0; i < b.size(); ++i)
    if (i < 4096 || i + 256 >= b.size() || i % 97 == 0) at.push_back(i);
  size_t refused = 0;
  for (size_t i : at) {
    for (uint8_t bit : {uint8_t(1), uint8_t(0x80)}) {
      std::vector<uint8_t> c = b;
      c[i] ^= bit;
      if (parse_refused(c)) {
        ++refused;
      } else {
        ADD_FAILURE() << "a flip of bit " << int(bit) << " at byte " << i
                      << " of " << b.size() << " parsed";
      }
    }
  }
  EXPECT_EQ(refused, 2 * at.size());
}

// Every proper prefix of the file, and the file with bytes after its end,
// is refused on parse.
TEST(GordieHoweRuntimeFile, TruncatedOrExtendedRefused) {
  FileSystem s(env().profile());
  const std::vector<uint8_t> b = runtime_file(*s.compile()).bytes();
  for (size_t n = 0; n < b.size(); n += (n < 4096 ? 1 : 61))
    EXPECT_TRUE(parse_refused(std::vector<uint8_t>(b.begin(), b.begin() + n)))
        << n;
  EXPECT_TRUE(
      parse_refused(std::vector<uint8_t>(b.begin(), b.end() - 1)));
  std::vector<uint8_t> longer = b;
  longer.push_back(0);
  EXPECT_TRUE(parse_refused(longer));
}

// A type is written as its bytes only without padding (raw_bytes.h): one
// with padding, and a float type that is not on the list, is refused at
// compile time.
struct Padded {
  bool b;
  uint64_t x;
};
struct Unpadded {
  uint32_t a, b;
  uint64_t x;
};
static_assert(!compiler::RawBytes<Padded> && compiler::RawBytes<Unpadded> &&
              compiler::RawBytes<double> && !compiler::RawBytes<long double> &&
              compiler::RawBytes<AF::Elt>);

// A stored bool is 0 or 1: another value fails the read.
TEST(GordieHoweRuntimeFile, BoolRefusesOtherValues) {
  for (uint8_t v = 0; v < 4; ++v) {
    const std::vector<uint8_t> b{v};
    compiler::ByteReader in(b);
    compiler::StateIo<> a(in);
    bool x = false;
    a(x);
    EXPECT_EQ(a.ok(), v < 2) << int(v);
    if (a.ok()) EXPECT_EQ(x, v == 1);
  }
}

// A file of another runtime format (the directory's format number after
// its kind) is refused, naming both formats.
TEST(GordieHoweRuntimeFile, OtherFormatRefused) {
  FileSystem s(env().profile());
  std::vector<uint8_t> b = runtime_file(*s.compile()).bytes();
  const std::string kind = compiler::kRuntimeKind;
  const auto it = std::search(b.begin(), b.end(), kind.begin(), kind.end());
  ASSERT_NE(it, b.end());
  const size_t at = size_t(it - b.begin()) + kind.size();
  ASSERT_EQ(b.at(at), compiler::kRuntimeFormat);
  b[at] = uint8_t(compiler::kRuntimeFormat + 1);
  const std::string e = refusal([&] { RuntimeFile::parse(b); });
  EXPECT_NE(e.find("format " + std::to_string(compiler::kRuntimeFormat + 1)),
            std::string::npos)
      << e;
}

// A file whose integrity holds but whose header names another compiler
// build is refused on load.
TEST(GordieHoweRuntimeFile, OtherCompilerRefused) {
  FileSystem s0(env().profile());
  const RuntimeFile f = runtime_file(*s0.compile());
  const RuntimeFile g =
      with_section(f, "header", header_with_compiler(f, "0123abcd"));
  FileSystem s1(env().profile());
  const std::string e = refusal([&] { s1.load(g); });
  EXPECT_NE(e.find("another compiler build"), std::string::npos) << e;
  // The unchanged header loads.
  FileSystem s2(env().profile());
  EXPECT_TRUE(s2.load(f)->loaded());
}

// A file loaded into a system under another domain profile (the Ligero
// rate, the opened columns, placement and stage rates, the packing tree's
// largest edge, the Ligero target and its block cap) or another compile
// profile is refused.
TEST(GordieHoweRuntimeFile, ProfileChangeRefused) {
  FileSystem s0(env().profile());
  const RuntimeFile f = runtime_file(*s0.compile());
  auto refused = [&](const Profile &p, const CompileProfile &cp,
                     const char *what) {
    SCOPED_TRACE(what);
    FileSystem s(p);
    const std::string e = refusal([&] { s.load(f, cp); });
    EXPECT_NE(e.find("another system"), std::string::npos) << e;
  };
  refused(profile_at(8, kNreq), {}, "rate");
  refused(profile_at(kRate, 80), {}, "nreq");
  Profile rates = env().profile();
  rates.rates.gkr_term = 0.25;
  rates.rates.commit_full = 1.5;
  rates.rates.stage.chains = {{{1, 4}, 1, 1, 1, 1, 1, 1},
                              {{1, 2, 4}, 1, 1, 1, 1, 1, 1}};
  refused(rates, {}, "placement rates");
  Profile stage = env().profile();
  stage.rates.stage.chains.push_back({{1, 2, 4}, 1, 1, 1, 1, 1, 1});
  refused(stage, {}, "stage rates");
  Profile dmax = env().profile();
  dmax.d_max = 8;
  refused(dmax, {}, "d_max");
  Profile target = env().profile();
  target.target = compiler::LigeroTarget::kClassical;
  target.block_grid = compiler::BlockGrid::kPowerOfTwoBlock;
  refused(target, {}, "target");
  Profile capped = target;
  capped.max_block_enc = 4095;
  refused(capped, {}, "max_block_enc");
  CompileProfile cp;
  cp.name = "gh-runtime-file-other";
  refused(env().profile(), cp, "compile profile");
}

// A relation with one more node of its own, or with its own nodes' count
// but another skeleton (a node renamed), or another system, is refused.
TEST(GordieHoweRuntimeFile, RelationChangeRefused) {
  FileSystem s0(env().profile(), 3);
  const RuntimeFile f = runtime_file(*s0.compile());
  FileSystem s1(env().profile(), 3, false, "x", true);
  std::string e = refusal([&] { s1.load(f); });
  EXPECT_NE(e.find("own nodes"), std::string::npos) << e;
  FileSystem s2(env().profile(), 3, false, "x2");
  e = refusal([&] { s2.load(f); });
  EXPECT_NE(e.find("another relation"), std::string::npos) << e;
  TestSystem t;
  CompileOptions o;
  o.runtime = std::make_shared<const RuntimeFile>(f);
  e = refusal([&] { gordiehowe::compile(t.cs, CompileProfile{}, o); });
  EXPECT_NE(e, "");
}

// A layer of N terms over 2^LOGW wires for the circuit records below:
// every term but one in 50 (an assertion) its own coefficient, so the delta
// table has at least 0.98 N entries.
std::unique_ptr<const Quad<AF>> record_quad(const AF &f, size_t n,
                                            size_t logw) {
  using QC = EQuad<AF>::quad_corner_t;
  auto e = std::make_unique<EQuad<AF>>(n);
  const size_t mask = (size_t(1) << logw) - 1;
  for (size_t i = 0; i < n; ++i)
    e->ec_[i] = EQuad<AF>::ecorner{
        .g = QC((7 * i + 1) & mask),
        .h = {QC((13 * i + 4) & mask), QC((23 * i + 3) & mask)},
        .v = i % 50 == 0 ? f.zero() : f.of_scalar(uint64_t(i + 2))};
  e->canonicalize(f);
  return QuadBuilder<AF>::compress(e.get(), f);
}

// A circuit record reads back in place to the same circuit, with 16-bit
// term indices in a layer of at most 2^16 deltas and 32-bit ones past it;
// a record cut short, or with a term's delta index or a delta's constant
// index out of range, is refused.
TEST(GordieHoweRuntimeFile, CircuitRecordInPlace) {
  AF f;
  Circuit<AF> c;
  c.nv = 1 << 10;
  c.logv = 10;
  c.nc = 1;
  c.logc = 0;
  c.nl = 2;
  c.ninputs = 1 << 17;
  c.npub_in = 1;
  c.subfield_boundary = 0;
  c.id[0] = 7;
  for (size_t logw : {10u, 17u}) {
    Layer<AF> layer;
    layer.nw = 1 << logw;
    layer.logw = logw;
    layer.quad = record_quad(f, logw == 10 ? 3000 : 70000, logw);
    c.l.push_back(std::move(layer));
  }
  ASSERT_TRUE(c.l[0].quad->narrow());
  ASSERT_FALSE(c.l[1].quad->narrow());
  const std::vector<uint8_t> rec = compiler::final_circuit_record(f, c);
  ASSERT_FALSE(rec.empty());
  const auto read = [&](const std::vector<uint8_t> &r) {
    return compiler::circuit_of_final_record(f, r.data(), r.size());
  };
  const auto back = read(rec);
  ASSERT_NE(back, nullptr);
  EXPECT_EQ(compiler::final_circuit_record(f, *back), rec);
  for (size_t ly = 0; ly < 2; ++ly)
    EXPECT_EQ(back->l[ly].quad->narrow(), c.l[ly].quad->narrow());
  // Cut short anywhere (a sample of the lengths, all of the last layer's
  // last term and the additions after it).
  for (size_t n = 0; n < rec.size(); n += n + 40 < rec.size() ? 977 : 1) {
    std::vector<uint8_t> cut(rec.begin(), rec.begin() + long(n));
    EXPECT_EQ(read(cut), nullptr) << n;
  }
  // The last term's delta index sits before the additions (three u64 of an
  // empty alias list, no extension packing and no input products).
  {
    std::vector<uint8_t> bad = rec;
    const size_t at = rec.size() - 24 - 4;
    for (size_t j = 0; j < 4; ++j) bad[at + j] = 0xff;
    EXPECT_EQ(read(bad), nullptr);
  }
  // The first delta's constant index: past the header (eight u64, the id,
  // the packed count, the layer count) and layer 0's wires, log, term count,
  // constants and delta count.
  {
    std::vector<uint8_t> bad = rec;
    const size_t nk = c.l[0].quad->constants().size();
    const size_t at = 8 * 8 + sizeof(c.id) + 8 + 8 + 4 * 8 + nk * AF::kBytes +
                      8 + 12;
    const uint32_t vi = uint32_t(nk);
    for (size_t j = 0; j < 4; ++j) bad[at + j] = uint8_t(vi >> (8 * j));
    EXPECT_EQ(read(bad), nullptr);
  }
}

// A system section, recipes section or domain state with its integrity
// intact that does not read (not zstd, cut short, with bytes after it,
// empty) is refused on load, with and without a batch.
TEST(GordieHoweRuntimeFile, MalformedStateRefused) {
  for (bool batch : {false, true}) {
    SCOPED_TRACE(batch ? "batch" : "no batch");
    FileSystem s0(measured_profile(), 3, batch);
    const auto fresh = s0.compile();
    const RuntimeFile f = runtime_file(*fresh);
    for (const char *name : {"system", "recipes", "domain0.state"}) {
      SCOPED_TRACE(name);
      const auto state =
          compiler::zstd_unpack(f.at(name).ptr(), f.at(name).size);
      ASSERT_TRUE(state);
      ASSERT_GT(state->size(), 16u);
      for (const char *what : {"zstd", "cut", "trailing", "empty"}) {
        SCOPED_TRACE(what);
        const std::string w = what;
        std::vector<uint8_t> section;
        if (w == "zstd") {
          section = {1, 2, 3, 4, 5};
        } else {
          std::vector<uint8_t> m = state->copy();
          if (w == "cut") m.resize(m.size() / 2);
          if (w == "trailing") m.push_back(0);
          if (w == "empty") m.clear();
          section = compiler::zstd_pack(m);
        }
        const RuntimeFile g = with_section(f, name, section);
        FileSystem s1(measured_profile(), 3, batch);
        EXPECT_NE(refusal([&] { s1.load(g); }), "");
      }
    }
  }
}

// A batch over the operands' columns: its map is two sizes in the file, a
// loaded system proves and verifies with a fresh one, and sizes other than
// the relation's operands and the table's words are refused.
TEST(GordieHoweRuntimeFile, ColumnMapSizes) {
  using Map = compiler::ColumnMap<AF>;
  const AF &af = env().af;
  static constexpr size_t n = 4;
  struct ColumnSystem {
    Sys cs{"gh-runtime-columns"};
    Ref<AF> T;
    ColumnSystem() {
      const AF &af = env().af;
      auto &A = cs.domain(env().profile(), "A");
      auto t = A.priv(Subfield{}, "T", 3 * n);
      compiler::FieldRelation<AF> abc{
          "ab-c", 3, {{af.one(), {0, 1}}, {af.mone(), {2}}}};
      cs.batch("abc", std::vector<Ref<AF, Subfield<>, Committed>>{t}, abc,
               std::make_shared<const Map>(af, "columns", 3, n), 4);
      // A circuit on the first instance (each domain has a GKR kernel).
      assert_equal(t[0] * t[n], t[2 * n], "first instance")
          .pin(Placement::kCircuit);
      T = t;
    }
    std::unique_ptr<Sys::Compiled> load(const RuntimeFile &f) {
      CompileOptions o;
      o.runtime = std::make_shared<const RuntimeFile>(f);
      return gordiehowe::compile(cs, CompileProfile{}, o);
    }
  };
  ColumnSystem s0;
  const auto fresh = gordiehowe::compile(s0.cs);
  const RuntimeFile f = runtime_file(*fresh);
  ColumnSystem s1;
  const auto loaded = s1.load(f);
  EXPECT_TRUE(loaded->loaded());
  Vec t(3 * n);
  for (size_t i = 0; i < n; ++i) {
    t[i] = af.of_scalar(3 + i);
    t[n + i] = af.of_scalar(10 + i);
    t[2 * n + i] = af.of_scalar((3 + i) * (10 + i));
  }
  const auto proves = [&](const ColumnSystem &s, const Sys::Compiled &a,
                          const Sys::Compiled &b) {
    SecureRandomEngine rng;
    Assignment w;
    w.set(s.T, t);
    const auto proof = a.prepare(Assignment{}).prove(w, rng);
    return b.prepare(Assignment{}).verify(proof);
  };
  EXPECT_TRUE(proves(s1, *loaded, *fresh));
  EXPECT_TRUE(proves(s0, *fresh, *loaded));

  const auto state = compiler::zstd_unpack(f.at("domain0.state").ptr(),
                                           f.at("domain0.state").size);
  ASSERT_TRUE(state);
  const auto stored = [&](size_t operands, size_t instances) {
    std::vector<uint8_t> out;
    Map(af, "columns", operands, instances).save(out);
    return out;
  };
  const std::vector<uint8_t> was = stored(3, n);
  const auto with_map = [&](const std::vector<uint8_t> &now) {
    std::vector<uint8_t> m = state->copy();
    const auto at = std::search(m.begin(), m.end(), was.begin(), was.end());
    EXPECT_NE(at, m.end());
    EXPECT_EQ(now.size(), was.size());
    std::copy(now.begin(), now.end(), at);
    const RuntimeFile g =
        with_section(f, "domain0.state", compiler::zstd_pack(m));
    ColumnSystem s;
    return refusal([&] { s.load(g); });
  };
  EXPECT_EQ(with_map(was), "");
  // As many words, by other operands than the relation's.
  EXPECT_NE(with_map(stored(4, 3)), "");
  // The relation's operands, on more and on fewer words than the table's.
  for (size_t m : {n - 1, n + 1}) {
    const std::string e = with_map(stored(3, m));
    EXPECT_NE(e.find("its tables hold 12"), std::string::npos) << e;
  }
  // No instance.
  std::vector<uint8_t> none = was;
  none.back() = 0;
  EXPECT_NE(with_map(none), "");
  // Sizes whose product overflows.
  std::vector<uint8_t> big;
  {
    std::string name = "columns";
    size_t k = size_t(1) << 40, m = size_t(1) << 40;
    compiler::StateIo<AF::Elt> a(big);
    a(name, k, m);
  }
  compiler::ByteReader in(big);
  EXPECT_EQ(Map::load_state(af, in), nullptr);
}

// A wiring view's recipe holds its sources by run and reads back; a source
// past its value, or a value past the system, is refused when the load
// builds its generator.
TEST(GordieHoweRuntimeFile, WiringSources) {
  using Recipe = compiler::WiringRecipe<AF>;
  const AF &af = env().af;
  NodeList nodes;
  nodes.grow(2);
  nodes[0].n = 100;
  nodes[1].n = 10;
  auto stored = [&](const std::vector<std::pair<size_t, size_t>> &src) {
    auto r = std::make_shared<Recipe>();
    r->f = &af;
    r->src = ViewSource(src).map();
    compiler::RecipeTables t;
    std::vector<uint8_t> b;
    compiler::save_recipe(b, *r, t);
    return b;
  };
  auto load = [&](const std::vector<uint8_t> &b) {
    compiler::RecipeTables t;
    compiler::ByteReader in(b);
    const auto r = compiler::load_recipe<AF>(af, in, t);
    (void)r->gen(compiler::RecipeEnv{nullptr, 2, &nodes});
    return std::dynamic_pointer_cast<const Recipe>(r);
  };
  std::vector<std::pair<size_t, size_t>> src;
  for (size_t i = 0; i < 90; ++i) src.push_back({0, i + 10});
  for (size_t i = 0; i < 5; ++i) src.push_back({kZeroCoordinate, 0});
  for (size_t i = 0; i < 5; ++i) src.push_back({1, 9 - 2 * i});
  const auto r = load(stored(src));
  ASSERT_EQ(r->src.size(), src.size());
  EXPECT_EQ(r->src.runs().size(), 3u);
  for (size_t i = 0; i < src.size(); ++i) {
    const compiler::Source s = r->src[i];
    if (src[i].first == kZeroCoordinate)
      EXPECT_TRUE(s.zero());
    else
      EXPECT_EQ(std::make_pair(size_t(s.value), size_t(s.at)), src[i]);
  }
  src.push_back({1, 10});
  EXPECT_NE(refusal([&] { load(stored(src)); }), "");
  src.back() = {2, 0};
  EXPECT_NE(refusal([&] { load(stored(src)); }), "");
}

// With the single-hand sumcheck the domain's GKR index is stored: its
// shared block read by both parties ("domain0.gkr") and its prover block
// ("domain0.gkr.prover", prover only). A verifier's load reads no prover
// section, so a file without it verifies; a prover's load of that file is
// refused, and so is any malformed or truncated index section.
TEST(GordieHoweRuntimeFile, StoredGkrIndex) {
  Profile p = measured_profile();
  p.single_hand = true;
  p.product_free = true;
  FileSystem s0(p);
  const auto fresh = s0.compile();
  const RuntimeFile f = runtime_file(*fresh);
  ASSERT_NE(f.find("domain0.gkr"), nullptr);
  ASSERT_NE(f.find("domain0.gkr.prover"), nullptr);
  EXPECT_EQ(f.at("domain0.gkr").role, compiler::RuntimeRole::kBoth);
  EXPECT_EQ(f.at("domain0.gkr.prover").role, compiler::RuntimeRole::kProver);
  {
    FileSystem s1(p);
    const auto loaded = s1.load(f);
    ASSERT_TRUE(loaded->loaded());
    EXPECT_TRUE(proves_across(*loaded, *fresh, s1));
    EXPECT_TRUE(proves_across(*fresh, *loaded, s1));
  }
  // The file without the prover block.
  RuntimeFile v;
  for (const auto &e : f.entries())
    if (e.name != "domain0.gkr.prover") v.add(e.name, e.role, e.copy());
  const RuntimeFile vf = RuntimeFile::parse(v.bytes());
  {
    const TempDir d;
    const std::string path = d.dir + "/verifier.runtime.ghc";
    RuntimeFile w = RuntimeFile::parse(vf.bytes());
    w.write(path);
    Sys sv{"gh-runtime-file"};
    sv.domain(p, "A");
    const auto loaded = load_verifier(sv, CompileProfile{}, path);
    ASSERT_TRUE(loaded->loaded());
    SecureRandomEngine rng;
    const auto proof = fresh->prepare(s0.statement()).prove(s0.witness(), rng);
    const auto bytes = statement_bytes(*fresh, s0.statement());
    EXPECT_TRUE(loaded->prepare(read_statement(*loaded, bytes)).verify(proof));
  }
  {
    FileSystem s2(p);
    EXPECT_NE(refusal([&] { s2.load(vf); }), "");
  }
  for (const char *name : {"domain0.gkr", "domain0.gkr.prover"}) {
    SCOPED_TRACE(name);
    const auto block =
        compiler::zstd_unpack(f.at(name).ptr(), f.at(name).size);
    ASSERT_TRUE(block);
    ASSERT_GT(block->size(), 64u);
    ASSERT_EQ(block->size() % 64, 0u);
    for (const char *what : {"zstd", "cut", "line", "trailing", "empty"}) {
      SCOPED_TRACE(what);
      const std::string w = what;
      std::vector<uint8_t> section;
      if (w == "zstd") {
        section = {1, 2, 3, 4, 5};
      } else {
        std::vector<uint8_t> m = block->copy();
        if (w == "cut") m.resize(m.size() / 2);
        if (w == "line") m.resize(m.size() - 64);
        if (w == "trailing") m.resize(m.size() + 64);
        if (w == "empty") m.clear();
        section = compiler::zstd_pack(m);
      }
      FileSystem s3(p);
      EXPECT_NE(refusal([&] { s3.load(with_section(f, name, section)); }), "");
    }
  }
}

// The compile options (forced repetitions, masking, packing chains) are
// the compile's: the file carries their choices, and a load under other
// options builds the written system.
TEST(GordieHoweRuntimeFile, OptionsTravelWithFile) {
  CompileOptions o;
  o.ldt_reps = 2;
  FileSystem s0(measured_profile());
  const auto two = s0.compile(o);
  FileSystem s1(measured_profile());
  const auto loaded = s1.load(runtime_file(*two));
  EXPECT_EQ(loaded->digest(), two->digest());
  EXPECT_EQ(loaded->compiled_domain(0).plan().ldt_reps,
            two->compiled_domain(0).plan().ldt_reps);
  EXPECT_TRUE(proves_across(*loaded, *two, s1));
}

// The process's runtime directory (compile_options.h): unset, compile
// writes nothing; set to write, compile writes each system's file there;
// set to load, compile loads it, and a system without a file is refused.
TEST(GordieHoweRuntimeFile, RuntimeDirectory) {
  const TempDir d;
  struct Reset {
    ~Reset() { runtime_directory() = RuntimeDirectory{}; }
  } reset;
  FileSystem s0(env().profile());
  EXPECT_EQ(s0.compile()->runtime_bytes(), 0u);
  EXPECT_FALSE(std::filesystem::exists(d.dir));
  runtime_directory() = RuntimeDirectory{d.dir, false};
  FileSystem s1(env().profile());
  const auto written = s1.compile();
  const std::string path = runtime_path(d.dir, s1.cs.system_name());
  ASSERT_TRUE(std::filesystem::exists(path)) << path;
  EXPECT_EQ(written->runtime_bytes(), std::filesystem::file_size(path));
  EXPECT_FALSE(written->loaded());
  runtime_directory() = RuntimeDirectory{d.dir, true};
  FileSystem s2(env().profile());
  const auto loaded = s2.compile();
  EXPECT_TRUE(loaded->loaded());
  EXPECT_EQ(loaded->runtime_bytes(), written->runtime_bytes());
  EXPECT_EQ(loaded->digest(), written->digest());
  // Another relation under the same name: its file is refused; no file:
  // refused.
  FileSystem s3(env().profile(), 3, false, "x2");
  const std::string e = refusal([&] { s3.compile(); });
  EXPECT_NE(e.find("another relation"), std::string::npos) << e;
  std::filesystem::remove(path);
  FileSystem s4(env().profile());
  EXPECT_NE(refusal([&] { s4.compile(); }).find("cannot read"),
            std::string::npos);
}

// The cells the encoder of GRID computes for P's committed rows.
uint64_t encoded_cells(const DomainPlan &p, compiler::BlockGrid grid) {
  return uint64_t(p.nrow) * compiler::encoded_cells(grid, p.block_enc);
}

// The bytes of one proof by C, and its bytes by component.
size_t proof_size(const Sys::Compiled &c, const FileSystem &s,
                  ProofBytes *pb = nullptr) {
  SecureRandomEngine rng;
  ProveOptions opt;
  opt.proof_bytes = pb;
  return c.prepare(s.statement()).prove(s.witness(), rng, opt).size();
}

// The polynomial opening test's tableau search over the inverse rates
// (DomainProfile::rate_max, work_percent, saving_percent): the choice at
// the profile's rate is the reference; the searched choice has a rate in
// range, cells within the work guard of the reference's and a proof no
// larger than the reference's; without the guard (a large work_percent, or
// a saving_percent of 0) the choice is the smallest proof's; the exchange
// rate (saving_per_work_percent) refuses candidates whose saving does not
// cover their added cells; the knobs enter the key; a forced rate
// (CompileOptions) is taken, by domain name first.
TEST(GordieHoweRuntimeFile, TableauRateSearch) {
  Profile base = measured_profile();
  base.polynomial_test = true;
  FileSystem s0(base);
  const auto ref = s0.compile();
  const DomainPlan r = ref->compiled_domain(0).plan();
  EXPECT_EQ(r.rate, base.rate);

  // A rate_max no larger than the rate searches the rate alone: the
  // reference's entry.
  Profile same = base;
  same.rate_max = base.rate;
  same.work_percent = 150;
  FileSystem s_same(same);
  EXPECT_EQ(s_same.compile()->digest(), ref->digest());

  Profile p = base;
  p.rate_max = 16;
  p.work_percent = 110;
  p.saving_percent = 100;
  FileSystem s1(p);
  const auto c = s1.compile();
  const DomainPlan a = c->compiled_domain(0).plan();
  EXPECT_TRUE(a.polynomial);
  EXPECT_GE(a.rate, base.rate);
  EXPECT_LE(a.rate, 16u);
  EXPECT_EQ(a.block_enc, a.k + a.N);
  EXPECT_GE(a.commit_bits, a.target);
  EXPECT_GE(a.column_bits, a.target);
  EXPECT_LE(100 * encoded_cells(a, base.block_grid),
            110 * encoded_cells(r, base.block_grid));
  // The fixed bytes of a proof (its bytes outside the Merkle path, whose
  // length varies from proof to proof).
  auto fixed = [](const Sys::Compiled &cc, const FileSystem &s) {
    ProofBytes pb;
    const size_t n = proof_size(cc, s, &pb);
    return n - pb.domains.at(0).zk.path;
  };
  EXPECT_LE(fixed(*c, s1), fixed(*ref, s0));
  FileSystem s1b(p);
  const auto hit = s1b.load(runtime_file(*c));
  EXPECT_TRUE(hit->loaded());
  EXPECT_EQ(hit->digest(), c->digest());
  EXPECT_TRUE(proves_across(*c, *hit, s1));

  // No work guard, by either knob: one choice, of a proof no larger than
  // the guarded one's and of at least its cells.
  Profile wide = p;
  wide.work_percent = 100000;
  Profile saving = p;
  saving.saving_percent = 0;
  FileSystem s2(wide), s3(saving);
  const auto cw = s2.compile();
  const auto cs = s3.compile();
  const DomainPlan w = cw->compiled_domain(0).plan();
  const DomainPlan v = cs->compiled_domain(0).plan();
  EXPECT_EQ(w.N, v.N);
  EXPECT_EQ(w.k, v.k);
  EXPECT_EQ(w.t, v.t);
  EXPECT_LE(fixed(*cw, s2), fixed(*c, s1));
  EXPECT_GE(encoded_cells(w, base.block_grid),
            encoded_cells(a, base.block_grid));

  // A work guard of 1%: only candidates of the reference's cells or fewer.
  Profile tight = p;
  tight.work_percent = 1;
  FileSystem s4(tight);
  const DomainPlan t4 = s4.compile()->compiled_domain(0).plan();
  EXPECT_EQ(t4.N, r.N);
  EXPECT_EQ(t4.k, r.k);

  // The exchange rate. An unpayable one (every 1% of cells must buy 100%
  // of bytes) admits only candidates of the reference's cells or fewer,
  // whatever the work guard; it enters the key. A rate of zero asks
  // nothing: the unguarded choice.
  Profile dear = wide;
  dear.saving_per_work_percent = 10000;
  FileSystem s6(dear);
  const auto cd = s6.compile();
  const DomainPlan t6 = cd->compiled_domain(0).plan();
  EXPECT_LE(encoded_cells(t6, base.block_grid),
            encoded_cells(r, base.block_grid));
  EXPECT_LE(fixed(*cd, s6), fixed(*ref, s0));
  // A payable rate: a choice between the reference and the unguarded
  // one, in cells and in the fixed bytes of a proof.
  Profile fair = wide;
  fair.saving_per_work_percent = 40;
  FileSystem s7(fair);
  const auto cf = s7.compile();
  const DomainPlan t7 = cf->compiled_domain(0).plan();
  EXPECT_LE(encoded_cells(t7, base.block_grid),
            encoded_cells(w, base.block_grid));
  EXPECT_LE(fixed(*cf, s7), fixed(*ref, s0));
  EXPECT_GE(fixed(*cf, s7), fixed(*cw, s2));

  // Forced rates.
  for (const size_t rate : {size_t(7), size_t(12)}) {
    CompileOptions o;
    o.tableau_rate = rate;
    FileSystem s(p);
    const DomainPlan f = s.compile(o)->compiled_domain(0).plan();
    EXPECT_EQ(f.rate, rate);
    EXPECT_EQ(f.N, rate * f.k);
  }
  CompileOptions by_name;
  by_name.tableau_rate = 7;
  by_name.domain_tableau_rate["A"] = 9;
  by_name.domain_tableau_rate["other"] = 11;
  FileSystem s5(p);
  const auto forced = s5.compile(by_name);
  EXPECT_EQ(forced->compiled_domain(0).plan().rate, 9u);
  EXPECT_TRUE(proves_across(*forced, *forced, s5));
}

// The leaves' salt length (DomainProfile::leaf_salt_bytes): two digests by
// default and the profile's otherwise, under the polynomial opening test
// and under split masks; it enters the digest and a loaded system keeps it, and a proof at
// one length is rejected at the other.
TEST(GordieHoweRuntimeFile, LeafSaltLength) {
  const size_t k = SHA384::kDigestSize;
  for (const bool polynomial : {true, false}) {
    SCOPED_TRACE(polynomial ? "polynomial test" : "split masks");
      Profile two = measured_profile();
    two.polynomial_test = polynomial;
    Profile one = two;
    one.leaf_salt_bytes = k;
    FileSystem s2(two), s1(one);
    const auto c2 = s2.compile();
    const auto c1 = s1.compile();
    EXPECT_NE(c1->digest(), c2->digest());
    const DomainPlan p2 = c2->compiled_domain(0).plan();
    const DomainPlan p1 = c1->compiled_domain(0).plan();
    EXPECT_EQ(p2.leaf_salt_bytes, 2 * k);
    EXPECT_EQ(p1.leaf_salt_bytes, k);
    ProofBytes b2, b1;
    proof_size(*c2, s2, &b2);
    proof_size(*c1, s1, &b1);
    EXPECT_EQ(b2.domains.at(0).zk.nonces, p2.t * 2 * k);
    EXPECT_EQ(b1.domains.at(0).zk.nonces, p1.t * k);
    EXPECT_TRUE(proves_across(*c1, *c1, s1));
    EXPECT_TRUE(proves_across(*c2, *c2, s2));
    EXPECT_FALSE(proves_across(*c1, *c2, s1));
    EXPECT_FALSE(proves_across(*c2, *c1, s2));
    FileSystem again(one);
    const auto hit = again.load(runtime_file(*c1));
    EXPECT_TRUE(hit->loaded());
    EXPECT_EQ(hit->digest(), c1->digest());
    EXPECT_EQ(hit->compiled_domain(0).plan().leaf_salt_bytes, k);
  }
}

// The evaluation test (CompileOptions::evaluation_test = 2, or
// DomainProfile::evaluation_test): the option enters the digest; the domain takes the evaluation test (one repetition, the cutoff
// k + 2s + 1, a cube k - t that the layout admits, the response of
// 1 + 2 nu + k elements in place of Z and no other); its choice is stored
// and read back; proofs do not pass between it and the test without the
// option.
TEST(GordieHoweRuntimeFile, EvaluationTest) {
  Profile both = measured_profile();
  both.polynomial_test = true;
  both.single_hand = true;
  both.product_free = true;
  FileSystem s0(both), s1(both);
  const auto c0 = s0.compile();
  const DomainPlan p0 = c0->compiled_domain(0).plan();
  ASSERT_EQ(p0.nq, 0u);
  EXPECT_FALSE(p0.evaluation);
  CompileOptions o;
  o.evaluation_test = 2;
  const auto c1 = gordiehowe::compile(s1.cs, CompileProfile{}, o);
  EXPECT_NE(c1->digest(), c0->digest());
  const DomainPlan p1 = c1->compiled_domain(0).plan();
  ASSERT_TRUE(p1.evaluation);
  EXPECT_EQ(p1.ldt_reps, 1u);
  EXPECT_EQ(p1.systems, 0u);
  EXPECT_EQ(p1.agreement, p1.k + 2 * p1.batch_degree + 1);
  const size_t kappa = p1.k - p1.t;
  size_t nu = 0;
  while ((size_t{1} << nu) < kappa) ++nu;
  const bool pow2 = kappa == (size_t{1} << nu);
  EXPECT_TRUE(pow2 || kappa >= (size_t{1} << (nu - 1)) + 2);
  EXPECT_EQ(p1.eval_rounds, nu);
  EXPECT_EQ(p1.eval_first_restricted, !pow2);
  EXPECT_GE(p1.commit_bits, p1.target);
  EXPECT_GE(p1.test_bits, p1.target);
  EXPECT_GE(p1.column_bits, p1.target);
  ProofBytes b0, b1;
  const size_t n0 = proof_size(*c0, s0, &b0);
  const size_t n1 = proof_size(*c1, s1, &b1);
  EXPECT_EQ(b1.domains.at(0).zk.y_dot, (1 + 2 * nu + p1.k) * p1.field_bytes);
  EXPECT_EQ(b1.domains.at(0).zk.y_ldt,
            (p1.k + p1.batch_degree) * p1.field_bytes);
  std::printf("EVALUATION_TEST without: N=%zu k=%zu t=%zu rows=%zu "
              "bytes=%zu; with: N=%zu k=%zu t=%zu rows=%zu cube=%zu "
              "rounds=%zu bytes=%zu\n",
              p0.N, p0.k, p0.t, p0.nrow, n0, p1.N,
              p1.k, p1.t, p1.nrow, kappa, nu, n1);
  EXPECT_TRUE(proves_across(*c1, *c1, s1));
  EXPECT_FALSE(proves_across(*c0, *c1, s0));
  EXPECT_FALSE(proves_across(*c1, *c0, s1));
  // Read back.
  {
    FileSystem again(both);
    const auto hit = again.load(runtime_file(*c1));
    EXPECT_TRUE(hit->loaded());
    EXPECT_EQ(hit->digest(), c1->digest());
    const DomainPlan ph = hit->compiled_domain(0).plan();
    EXPECT_TRUE(ph.evaluation);
    EXPECT_EQ(ph.eval_rounds, p1.eval_rounds);
    EXPECT_EQ(ph.eval_first_restricted, p1.eval_first_restricted);
    EXPECT_TRUE(proves_across(*c1, *hit, again));
  }
  // The profile's knob selects the same test, in its own compile.
  {
    Profile ev = both;
    ev.evaluation_test = true;
    FileSystem s3(ev);
    const auto c3 = s3.compile();
    const DomainPlan p3 = c3->compiled_domain(0).plan();
    EXPECT_TRUE(p3.evaluation);
    EXPECT_EQ(p3.k, p1.k);
    EXPECT_EQ(p3.t, p1.t);
    EXPECT_TRUE(proves_across(*c3, *c3, s3));
  }
  // The option forces the test without it on a profile with the knob: the choice is the profile's without the knob.
  {
    Profile ev = both;
    ev.evaluation_test = true;
    FileSystem s5(ev);
    CompileOptions off;
    off.evaluation_test = 1;
    const auto c5 = gordiehowe::compile(s5.cs, CompileProfile{}, off);
    const DomainPlan p5 = c5->compiled_domain(0).plan();
    EXPECT_FALSE(p5.evaluation);
    EXPECT_TRUE(p5.opening_rounds.empty());
    EXPECT_EQ(p5.k, p0.k);
    EXPECT_EQ(p5.t, p0.t);
    EXPECT_TRUE(proves_across(*c5, *c5, s5));
  }
  // The rounds between the batching and the columns, as the plan lists
  // them: gamma with alphal 2, rho 1, the first round 2 over |K| - 1 when
  // its challenge is restricted, the other rounds 2 each.
  {
    using R = DomainPlan::OpeningRound;
    std::vector<R> want{{"ligero.eval.gamma", 1, 2, 0},
                        {"ligero.eval.rho", 1, 1, 0}};
    want.push_back(pow2 ? R{"ligero.eval.round1", 1, 2, 0}
                        : R{"ligero.eval.round1", 1, 0, 2});
    if (nu > 1) want.push_back({"ligero.eval.round", nu - 1, 2, 0});
    EXPECT_EQ(p1.opening_rounds, want);
    EXPECT_TRUE(p0.opening_rounds.empty());
  }
}

// The index maps' family form reads back every map (empty, constant,
// descending, periodic, nested periodic, irregular); a family whose head
// names itself, a family nested past the depth bound, or a map past the
// size bound is malformed.
TEST(GordieHoweRuntimeFile, IndexMapFamilies) {
  std::vector<std::vector<size_t>> maps(7);
  maps[1] = {5, 5, 5, 5};
  maps[2] = {9, 7, 5, 3, 1};
  for (size_t b = 0; b < 40; ++b)
    for (size_t i = 0; i < 32; ++i) maps[3].push_back(b * 256 + i);
  for (size_t b = 0; b < 16; ++b)
    for (size_t c = 0; c < 4; ++c)
      for (size_t i = 0; i < 8; ++i) maps[4].push_back(b * 32 + (3 - c) * 8 + i);
  for (size_t b = 0; b < 20; ++b)
    for (size_t i = 0; i < 32; ++i) maps[5].push_back(b * 32 + (i + 1) % 32);
  maps[6] = {3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8, 9, 7, 9};
  ir::Program p;
  p.index_maps = maps;
  const auto q = ir::read_program(ir::write_program(p));
  ASSERT_TRUE(q);
  EXPECT_EQ(q->index_maps, maps);

  // Whether the varints XS read as index maps.
  auto reads = [](const std::vector<uint64_t> &xs) {
    ir::io_internal::W w;
    for (uint64_t x : xs) w.u(x);
    ir::io_internal::R r{w.b};
    std::vector<std::vector<size_t>> out;
    ir::io_internal::get_index_maps(r, out);
    return r.ok;
  };
  // Shapes: a count, then a run as (0, zigzag step, count) or a family as
  // (1, head count, (zigzag base, shape) per head item, times, zigzag
  // delta). Maps: a count, then per map an item count and (zigzag base,
  // shape) per item.
  EXPECT_TRUE(reads({1, 0, 2, 3, 1, 1, 0, 0}));
  // A family whose head names the family itself.
  EXPECT_FALSE(reads({1, 1, 1, 0, 0, 2, 0, 1, 1, 0, 0}));
  // 70 families, each one copy of the previous: nested past the bound.
  std::vector<uint64_t> deep = {71, 0, 2, 1};
  for (uint64_t k = 1; k <= 70; ++k)
    deep.insert(deep.end(), {1, 1, 0, k - 1, 1, 0});
  deep.insert(deep.end(), {1, 1, 0, 70});
  EXPECT_FALSE(reads(deep));
  // A run of 2^40 entries.
  EXPECT_FALSE(reads({1, 0, 2, uint64_t(1) << 40, 1, 1, 0, 0}));
}

}  // namespace
}  // namespace proofs::gordiehowe
