// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The polynomial opening test (LigeroMasking::kPolynomial, ligero_param.h)
// over each field of the parameter sets: the layout's dimensions, proofs of
// valid witnesses with and without products, repetitions and subfield rows,
// and the verifier's rejection of each way a proof can be wrong (a response
// value, a response length, a row that is no codeword, an opened entry, a
// salt, a product, a subfield row's entry, an output row left out of a
// response, a response that is nonzero at a blinding position, a violated
// linear constraint, a stream budget).  The evaluation test
// (LigeroMode::poly_evaluation): its layout, proofs, the order of its
// messages in the transcript, its mask rows, the first round's challenge
// (never 1 when the cube is no power of two; a proof at the challenge 1
// through a test seam), and its rejections (a violated linear constraint,
// a prover that commits to another witness and adjusts every message but
// the columns, sigma, a round message, a prover that computes with another
// gamma, a value or the length of E, a row that is no codeword, a witness
// row far from the code that no constraint reads, the mask row R' a
// multiple of R, an opened entry, a proof of another mode, dimensions the
// layout refuses).

#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <cstdint>
#include <functional>
#include <type_traits>
#include <vector>

#include "algebra/blas.h"
#include "algebra/fp14.h"
#include "algebra/fp14_n.h"
#include "algebra/fp24.h"
#include "algebra/fp24_6.h"
#include "algebra/fp_goldilocks.h"
#include "algebra/fp_goldilocks4.h"
#include "algebra/fp_native_wide.h"
#include "algebra/reed_solomon_extension_n.h"
#include "algebra/reed_solomon_fp.h"
#include "algebra/reed_solomon_p256.h"
#include "ec/p256.h"
#include "gf2k/gf2_128.h"
#include "gf2k/gf2_256.h"
#include "gf2k/lch14_reed_solomon.h"
#include "gtest/gtest.h"
#include "ligero/ligero_param.h"
#include "ligero/ligero_prover.h"
#include "ligero/ligero_verifier.h"
#include "random/secure_random_engine.h"
#include "random/transcript.h"

namespace proofs {
namespace {

// The fields and their Reed-Solomon encoders.
struct Gf128 {
  using Field = GF2_128<>;
  using Rs = LCH14ReedSolomonFactory<Field>;
  Field f;
  Rs rs_{f};
  const Rs &rs() const { return rs_; }
};
struct Gf256 {
  using Field = GF2_256<>;
  using Rs = LCH14ReedSolomonFactory<Field>;
  Field f;
  Rs rs_{f};
  const Rs &rs() const { return rs_; }
};
struct P256 {
  using Field = Fp256Base;
  using Rs = P256ReedSolomon::Factory;
  const Field &f = p256_base;
  P256ReedSolomon enc;
  const Rs &rs() const { return enc.factory(); }
};
struct Gold2 {
  using Field = Fp64G2;
  using Rs = BasicFpReedSolomon<Field>::Factory;
  Field f;
  BasicFpReedSolomon<Field> enc{f};
  const Rs &rs() const { return enc.factory(); }
};
struct Gold4 {
  using Field = Fp64G4;
  using Rs = BasicFpReedSolomon<Field>::Factory;
  Field f;
  BasicFpReedSolomon<Field> enc{f};
  const Rs &rs() const { return enc.factory(); }
};
struct Fq6 {
  using Field = Fp24_6;
  using Rs = ReedSolomonExtensionNFactory<Field>;
  Fp24 b{8380417};
  Field f{b, Field::beta_};
  Rs rs_{b, true, true};
  const Rs &rs() const { return rs_; }
};
struct Fq11 {
  using Field = MlDsaField11;
  using Rs = ReedSolomonExtensionNFactory<Field>;
  Fp24 b{8380417};
  Field f{b};
  Rs rs_{b, true, true};
  const Rs &rs() const { return rs_; }
};
struct Fq9 {
  using Field = Fp14_9;
  using Rs = ReedSolomonExtensionNFactory<Field>;
  Fp14 b{12289};
  Field f{b, Field::beta_};
  Rs rs_{b, true, true};
  const Rs &rs() const { return rs_; }
};
struct Fq20 {
  using Field = FalconField20;
  using Rs = ReedSolomonExtensionNFactory<Field>;
  Fp14 b{12289};
  Field f{b};
  Rs rs_{b, true, true};
  const Rs &rs() const { return rs_; }
};

// The dimensions of one test tableau.
struct Shape {
  size_t nw = 300, nq = 50, nl = 7;
  size_t k = 64, n = 384, s = 3, t = 12, reps = 1;
  // The witnesses below it are subfield values.
  size_t subfield_boundary = 0;
  // The leaves' salt length (LigeroMode::salt_bytes; 0: two digests).
  size_t salt_bytes = 0;
  // The evaluation test (LigeroMode::poly_evaluation).
  bool eval = false;
};

// A tableau of the evaluation test: no products.
inline Shape eval_shape() {
  Shape sh;
  sh.nq = 0;
  sh.eval = true;
  return sh;
}

// Whether the encoder of ENV takes a row dimension that is no power of two.
template <class Env>
constexpr bool any_block() {
  return !std::is_same_v<Env, Gold2> && !std::is_same_v<Env, Gold4>;
}

// One statement (a witness, its products and its linear constraints) and
// the proofs about it.
template <class Env>
struct Case {
  using Field = typename Env::Field;
  using Rs = typename Env::Rs;
  using Elt = typename Field::Elt;
  using Prover = LigeroProver<Field, Rs>;
  using Verifier = LigeroVerifier<Field, Rs>;

  Env env;
  const Field &F = env.f;
  Shape sh;
  LigeroParam<Field> param;
  std::vector<Elt> W;
  std::vector<LigeroQuadraticConstraint> lqc;
  std::vector<LigeroLinearConstraint<Field>> llterm;
  std::vector<Elt> b;
  SecureRandomEngine rng;
  ProofSeed sigma = ProofSeed::draw(rng);

  explicit Case(const Shape &shape = {})
      : sh(shape),
        param(sh.nw, sh.nq, /*rateinv=*/sh.n / sh.k, sh.t, sh.k + sh.n,
              LigeroMode{true, LigeroMasking::kPolynomial, sh.reps, sh.k,
                         sh.s, sh.salt_bytes, sh.eval}),
        W(sh.nw),
        lqc(sh.nq),
        b(sh.nl) {
    for (size_t i = 0; i < sh.nw; ++i)
      W[i] = i < sh.subfield_boundary ? rng.subfield_elt(F) : rng.elt(F);
    // The first NQ odd-index witnesses above the subfield boundary are
    // products of two even-index witnesses.
    const size_t base = sh.subfield_boundary + (sh.subfield_boundary & 1);
    for (size_t i = 0; i < sh.nq; ++i) {
      lqc[i].z = base + 2 * i + 1;
      lqc[i].x = 2 * ((random() % sh.nw) / 2);
      lqc[i].y = 2 * ((random() % sh.nw) / 2);
      W[lqc[i].z] = F.mulf(W[lqc[i].x], W[lqc[i].y]);
    }
    Blas<Field>::clear(sh.nl, b.data(), 1, F);
    for (size_t w = 0; w < sh.nw; ++w) {
      LigeroLinearConstraint<Field> term = {w % sh.nl, w, rng.elt(F)};
      llterm.push_back(term);
      F.add(b[term.c], F.mulf(W[w], term.k));
    }
  }

  struct Proved {
    LigeroCommitment<Field> commitment;
    LigeroProof<Field> proof;
  };

  // A proof, by a prover that SETUP has changed.
  Proved prove(const std::function<void(Prover &)> &setup = nullptr,
               size_t prover_boundary = SIZE_MAX) {
    Proved r{{}, LigeroProof<Field>(&param)};
    Prover prover(param);
    if (setup) setup(prover);
    Transcript ts((uint8_t *)"test", 4, sigma);
    prover.commit(r.commitment, ts, W.data(),
                  prover_boundary == SIZE_MAX ? sh.subfield_boundary
                                              : prover_boundary,
                  lqc.data(), env.rs(), rng, F);
    prover.ldt_commit(r.proof, ts, F);
    prover.prove(r.proof, ts, sh.nl, llterm.size(), llterm.data(), lqc.data(),
                 env.rs(), F);
    return r;
  }

  // The verifier's verdict on a proof, with the first SUBFIELD_WROWS
  // witness rows required to open in the subfield.
  bool verify(const Proved &pr, const char **why, size_t subfield_wrows = 0,
              size_t stream_budget = 0) {
    Transcript ts((uint8_t *)"test", 4, sigma);
    if (stream_budget != 0) ts.set_stream_budget(stream_budget);
    Verifier::receive_commitment(pr.commitment, ts);
    std::vector<Elt> batch;
    Verifier::receive_ldt(param, pr.proof, ts, batch, F);
    return Verifier::verify(why, param, pr.commitment, pr.proof, ts, sh.nl,
                            llterm.size(), llterm.data(), b.data(),
                            lqc.data(), env.rs(), F, nullptr, subfield_wrows,
                            &batch);
  }

  void expect_accepts(const Proved &pr, size_t subfield_wrows = 0) {
    const char *why = "";
    EXPECT_TRUE(verify(pr, &why, subfield_wrows)) << why;
  }
  void expect_rejects(const Proved &pr, const char *reason,
                      size_t subfield_wrows = 0) {
    const char *why = "";
    EXPECT_FALSE(verify(pr, &why, subfield_wrows));
    EXPECT_STREQ(why, reason);
  }
  Elt &cell(parallel::Buffer<Elt> &tableau, size_t row, size_t pos) {
    return tableau[row * param.block_enc + pos];
  }
};

template <class Env>
void layout() {
  Case<Env> c;
  const auto &p = c.param;
  const Shape &sh = c.sh;
  EXPECT_EQ(p.block, sh.k);
  EXPECT_EQ(p.block_enc, sh.k + sh.n);
  // The leaves start at position k.
  EXPECT_EQ(p.dblock, sh.k);
  EXPECT_EQ(p.block_ext, sh.n);
  // Every row that holds a witness holds t blinding cells.
  EXPECT_EQ(p.r, sh.t);
  EXPECT_EQ(p.w, sh.k - sh.t);
  EXPECT_EQ(p.hblock, (sh.k + 1) / 2);
  EXPECT_EQ(p.wq, p.hblock - sh.t);
  EXPECT_EQ(p.nwrow, (sh.nw + p.w - 1) / p.w);
  EXPECT_EQ(p.nqtriples, (sh.nq + p.wq - 1) / p.wq);
  // The committed rows: fstar, u, m, the witness rows, and two rows per
  // triple; the batched rows add the output rows and leave fstar out.
  EXPECT_EQ(p.nrow, 3 + p.nwrow + 2 * p.nqtriples);
  EXPECT_EQ(p.nldt, 2 + p.nwrow + 3 * p.nqtriples);
  EXPECT_EQ(p.ny_ldt, sh.k + sh.s);
  EXPECT_EQ(p.ny_dot, 2 * sh.k - sh.t - 1);
  EXPECT_EQ(p.ny_quad_0, 0u);
  EXPECT_EQ(p.ny_quad_2, 0u);
  LigeroProof<typename Env::Field> proof(&p);
  EXPECT_EQ(proof.y_ldt.size(), sh.k + sh.s);
  EXPECT_EQ(proof.y_dot.size(), 2 * sh.k - sh.t - 1);
  EXPECT_TRUE(proof.y_quad_0.empty());
  EXPECT_TRUE(proof.y_quad_2.empty());
  EXPECT_EQ(proof.req.size(), p.nrow * sh.t);
  // The proof holds the opened entries of the rows after fstar and u.
  EXPECT_EQ(p.solved_rows(), sh.reps + 1);
  EXPECT_EQ(p.sent_rows(), 1 + p.nwrow + 2 * p.nqtriples);
  EXPECT_EQ(p.ildt, 0u);
  EXPECT_EQ(p.iu, sh.reps);
  EXPECT_EQ(p.im, p.solved_rows());
  {
    // The estimate counts the sent rows' entries: one row more or fewer is
    // t subfield elements.
    LigeroParam<typename Env::Field> q = p;
    const size_t base = q.layout(sh.k + sh.n);
    q.nw += q.w;
    EXPECT_EQ(q.layout(sh.k + sh.n),
              base + sh.t * Env::Field::kSubFieldBytes);
  }

  // layout() of a valid tableau with some dimensions changed.
  using Field = typename Env::Field;
  auto at = [&](size_t nq, size_t t, size_t k, size_t n, size_t s,
                bool early = true) {
    LigeroParam<Field> q = p;
    q.nq = nq;
    q.nreq = q.r = t;
    q.mode.poly_block = k;
    q.mode.poly_s = s;
    q.mode.list_radius = early;
    return q.layout(k + n);
  };
  EXPECT_NE(at(sh.nq, sh.t, sh.k, sh.n, sh.s), SIZE_MAX);
  // With products the opened columns stay below the operand rows'
  // dimension; without, below the row dimension.
  EXPECT_EQ(at(sh.nq, sh.k / 2, sh.k, sh.n, sh.s), SIZE_MAX);
  EXPECT_NE(at(0, sh.k / 2, sh.k, sh.n, sh.s), SIZE_MAX);
  EXPECT_EQ(at(0, sh.k, sh.k, sh.n, sh.s), SIZE_MAX);
  // The responses' positions lie in the row: N >= k and N >= s.
  EXPECT_EQ(at(0, sh.t, sh.k, sh.k - 1, sh.s), SIZE_MAX);
  EXPECT_EQ(at(0, sh.t, sh.k, sh.k, sh.k + 1), SIZE_MAX);
  // The test needs the early response.
  EXPECT_EQ(at(0, sh.t, sh.k, sh.n, sh.s, false), SIZE_MAX);
}

// The constructor that takes block_enc lays the parameters out without the
// size estimate: it has the fields layout() leaves, and refuses each block_enc
// and each mode that layout() refuses.
TEST(LigeroPolynomial, KnownRowLength) {
  using Param = LigeroParam<GF2_128<>>;
  struct Dims {
    size_t nw = 300, nq = 50, t = 12, e = 64 + 384;
    LigeroMode mode{true, LigeroMasking::kPolynomial, 1, 64, 3};
  };
  auto by_layout = [](const Dims &d) {
    Param p(Param::LayoutOnly{}, d.nw, d.nq, /*rateinv=*/6, d.t, d.mode);
    return std::make_pair(p.layout(d.e) != SIZE_MAX, p);
  };
  auto by_row = [](const Dims &d) {
    return Param(d.nw, d.nq, /*rateinv=*/6, d.t, d.e, d.mode);
  };
  Dims eval;
  eval.nq = 0;
  eval.mode.poly_evaluation = true;
  for (const Dims &d : {Dims{}, eval}) {
    const auto [ok, p] = by_layout(d);
    ASSERT_TRUE(ok);
    const Param q = by_row(d);
    for (auto x : {&Param::r, &Param::w, &Param::wq, &Param::block,
                   &Param::hblock, &Param::dblock, &Param::block_ext,
                   &Param::block_enc, &Param::nk, &Param::nwrow,
                   &Param::nqtriples, &Param::nwqrow, &Param::npiece,
                   &Param::nldt, &Param::nrow, &Param::mc_pathlen,
                   &Param::ny_ldt, &Param::ny_dot, &Param::ny_quad_0,
                   &Param::ny_quad_2})
      EXPECT_EQ(q.*x, p.*x);
  }
  auto refused = [&](const char *why, const Dims &base, auto change) {
    Dims d = base;
    change(d);
    EXPECT_FALSE(by_layout(d).first) << why;
    EXPECT_DEATH(by_row(d), "block_enc too large") << why;
  };
  const Dims ok;
  refused("no subfield point per position", ok,
          [](Dims &d) { d.e = size_t(1) << 16; });
  refused("no early response", ok,
          [](Dims &d) { d.mode.list_radius = false; });
  refused("no repetition", ok, [](Dims &d) { d.mode.ldt_reps = 0; });
  refused("a row of one", ok, [](Dims &d) { d.mode.poly_block = 1; });
  refused("a batching degree past the size bound", ok,
          [](Dims &d) { d.mode.poly_s = size_t(1) << 28; });
  refused("no opened column", ok, [](Dims &d) { d.t = 0; });
  refused("all of a row opened", ok, [](Dims &d) { d.t = 64; });
  refused("a row without leaves", ok, [](Dims &d) { d.e = 64; });
  refused("fewer leaves than the dimension", ok,
          [](Dims &d) { d.e = 64 + 63; });
  refused("fewer leaves than the batching degree", ok,
          [](Dims &d) { d.mode.poly_s = 385; });
  refused("an operand row without operands", ok, [](Dims &d) { d.t = 32; });
  refused("a tableau past the size bound", ok,
          [](Dims &d) { d.nw = size_t(1) << 28; });
  refused("tested rows past the size bound", ok, [](Dims &d) {
    // Three rows a triple against 2^28 / 1001, two against 2^28 / 1064.
    d.mode.poly_s = 1000;
    d.e = 64 + 1000;
    d.nq = 100000 * (32 - d.t);
  });
  refused("the evaluation test's repetitions", eval,
          [](Dims &d) { d.mode.ldt_reps = 2; });
  refused("the evaluation test with products", eval,
          [](Dims &d) { d.nq = 1; });
  refused("the evaluation test's cube", eval, [](Dims &d) { d.t = 64 - 33; });
}

template <class Env>
void complete() {
  // Products, one repetition.
  {
    Case<Env> c;
    c.expect_accepts(c.prove());
  }
  // Two repetitions; no products; a batching degree of zero; a last
  // witness row of one witness.
  {
    Shape sh;
    sh.reps = 2;
    Case<Env> c(sh);
    EXPECT_EQ(c.param.nrow, 4 + c.param.nwrow + 2 * c.param.nqtriples);
    c.expect_accepts(c.prove());
  }
  {
    Shape sh;
    sh.nq = 0;
    sh.t = 40;
    Case<Env> c(sh);
    EXPECT_EQ(c.param.nqtriples, 0u);
    c.expect_accepts(c.prove());
  }
  {
    Shape sh;
    sh.s = 0;
    Case<Env> c(sh);
    c.expect_accepts(c.prove());
  }
  {
    Shape sh;
    sh.nw = 5 * (sh.k - sh.t) + 1;
    Case<Env> c(sh);
    EXPECT_EQ(c.param.nwrow, 6u);
    c.expect_accepts(c.prove());
  }
}

// Subfield rows: rows wholly below the subfield boundary open in the
// subfield, and a prover that blinds them in the full field is rejected.
template <class Env>
void subfield_rows() {
  using Field = typename Env::Field;
  Shape sh;
  sh.subfield_boundary = 2 * (sh.k - sh.t) + 5;
  Case<Env> c(sh);
  const size_t rows = sh.subfield_boundary / c.param.w;
  ASSERT_EQ(rows, 2u);
  auto pr = c.prove();
  for (size_t i = 0; i < rows; ++i)
    for (size_t j = 0; j < sh.t; ++j)
      EXPECT_TRUE(c.F.in_subfield(pr.proof.req_at(c.param.iw + i, j)));
  c.expect_accepts(pr, rows);
  if (Field::kSubFieldBytes < Field::kBytes) {
    auto full = c.prove(nullptr, /*prover_boundary=*/0);
    c.expect_accepts(full, 0);
    c.expect_rejects(full, "subfield_check failed", rows);
    // The first subfield row alone.
    c.expect_rejects(full, "subfield_check failed", 1);
  }
}

template <class Env>
void rejections() {
  using C = Case<Env>;
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  using Prover = typename C::Prover;
  using Verifier = typename C::Verifier;
  Shape sh;
  sh.reps = 2;
  C c(sh);
  const auto &p = c.param;
  const Field &F = c.F;
  const Elt one = F.one();
  const auto honest = c.prove();
  c.expect_accepts(honest);

  // A value of H, in either repetition and in either part (below and
  // above position k).
  for (size_t at : {size_t{0}, sh.k - 1, sh.k, sh.k + sh.s - 1,
                    p.ny_ldt + 3, p.ny_ldt + sh.k + 1}) {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper_ldt = [&](std::vector<Elt> &h) { F.add(h[at], one); };
    });
    // The verifier's fstar entries are then not the committed ones.
    c.expect_rejects(pr, "merkle_check failed");
  }
  // A value of Z: among the witness positions, and above position k.
  for (size_t at : {size_t{0}, p.w - 2, p.w - 1, p.ny_dot - 1}) {
    auto pr = honest;
    F.add(pr.proof.y_dot[at], one);
    const char *why = "";
    EXPECT_FALSE(c.verify(pr, &why));
  }
  // H or Z of another length.
  {
    auto pr = honest;
    pr.proof.y_ldt.push_back(F.zero());
    c.expect_rejects(pr, "polynomial test: a response of the wrong length");
    pr = honest;
    pr.proof.y_ldt.pop_back();
    c.expect_rejects(pr, "polynomial test: a response of the wrong length");
    pr = honest;
    pr.proof.y_dot.push_back(F.zero());
    c.expect_rejects(pr, "polynomial test: a response of the wrong length");
    pr = honest;
    pr.proof.y_dot.pop_back();
    c.expect_rejects(pr, "polynomial test: a response of the wrong length");
    pr = honest;
    pr.proof.y_quad_0.push_back(F.zero());
    c.expect_rejects(pr, "polynomial test: a response of the wrong length");
    pr = honest;
    pr.proof.y_quad_2.push_back(F.zero());
    c.expect_rejects(pr, "polynomial test: a response of the wrong length");
  }
  // A row that is no codeword: each kind of committed row changed at every
  // leaf from position 2k on, which no response reads. Five leaves of six
  // are changed, so some opened leaf is.
  for (size_t row : {p.ildt, p.ildt + 1, p.iu, p.im, p.iw, p.iw + p.nwrow - 1,
                     p.iq, p.iq + p.nqtriples}) {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper = [&](parallel::Buffer<Elt> &tableau, std::vector<Elt>(&)[2]) {
        for (size_t j = 2 * sh.k; j < p.block_enc; ++j)
          F.add(c.cell(tableau, row, j), one);
      };
    });
    const char *why = "";
    EXPECT_FALSE(c.verify(pr, &why)) << row;
  }
  // An opened entry of a sent row (m, a witness row, an operand row), and
  // a salt.
  for (size_t row : {p.im, p.iw, p.iw + p.nwrow - 1, p.iq,
                     p.iq + 2 * p.nqtriples - 1}) {
    auto pr = honest;
    F.add(pr.proof.req_at(row, row % sh.t), one);
    c.expect_rejects(pr, "merkle_check failed");
  }
  {
    auto pr = honest;
    pr.proof.merkle.nonce[0].bytes[0] ^= 1;
    c.expect_rejects(pr, "merkle_check failed");
  }
  // The entries of the rows fstar and u are no part of the proof: the
  // verifier computes them (u from Z, then each fstar from its H), and
  // whatever the proof object holds there is not read.
  {
    auto pr = honest;
    for (size_t row = 0; row < p.solved_rows(); ++row)
      for (size_t j = 0; j < sh.t; ++j)
        pr.proof.req_at(row, j) = c.rng.elt(F);
    c.expect_accepts(pr);
    for (size_t row = 0; row < p.solved_rows(); ++row)
      for (size_t j = 0; j < sh.t; ++j) pr.proof.req_at(row, j) = F.zero();
    c.expect_accepts(pr);
  }
  // The inversion of V at the opened leaves refuses a zero and leaves its
  // input; otherwise it inverts every entry.
  {
    std::vector<Elt> x(9);
    for (Elt &e : x) {
      do {
        e = c.rng.elt(F);
      } while (e == F.zero());
    }
    std::vector<Elt> inv = x;
    ASSERT_TRUE(Verifier::invert_all(inv.data(), inv.size(), F));
    for (size_t i = 0; i < x.size(); ++i)
      EXPECT_EQ(F.mulf(inv[i], x[i]), one);
    for (size_t at : {size_t{0}, size_t{4}, size_t{8}}) {
      std::vector<Elt> z = x;
      z[at] = F.zero();
      const std::vector<Elt> before = z;
      EXPECT_FALSE(Verifier::invert_all(z.data(), z.size(), F));
      EXPECT_EQ(z, before);
    }
    EXPECT_TRUE(Verifier::invert_all(nullptr, 0, F));
  }
  // A wrong product: a left row re-encoded with another operand, so its
  // product with the right row is not the committed product. The rows are
  // codewords and H is theirs; the copy constraints catch it.
  {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper = [&](parallel::Buffer<Elt> &tableau, std::vector<Elt>(&)[2]) {
        Elt *row = &c.cell(tableau, p.iq, 0);
        F.add(row[p.r], one);
        c.env.rs().make(p.hblock, p.block_enc)->interpolate(row);
      };
    });
    c.expect_rejects(pr, "merkle_check failed");
  }
  // Operand rows of full degree with the right operands: the product has
  // degree 2k - 2, above every response's.
  {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper = [&](parallel::Buffer<Elt> &tableau, std::vector<Elt>(&)[2]) {
        for (size_t i : {p.iq, p.iq + p.nqtriples}) {
          Elt *row = &c.cell(tableau, i, 0);
          for (size_t j = p.hblock; j < p.block; ++j) row[j] = c.rng.elt(F);
          c.env.rs().make(p.block, p.block_enc)->interpolate(row);
        }
      };
    });
    const char *why = "";
    EXPECT_FALSE(c.verify(pr, &why));
  }
  // The output rows left out of H, and out of Z.
  {
    auto pr = c.prove([&](Prover &pv) { pv.omit_output_h = true; });
    c.expect_rejects(pr, "merkle_check failed");
    pr = c.prove([&](Prover &pv) { pv.omit_output_z = true; });
    c.expect_rejects(pr, "merkle_check failed");
  }
  // Z nonzero at a blinding position: Z plus the polynomial of degree < k
  // that is 1 at position 0 and 0 at the other logical positions, which
  // has the honest Z's sum over the witness positions and its values
  // there. The verifier's Z is zero at position 0 whatever is sent.
  {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper_z = [&](std::vector<Elt> &z) {
        std::vector<Elt> d(2 * sh.k, F.zero());
        d[0] = one;
        c.env.rs().make(sh.k, 2 * sh.k)->interpolate(d.data());
        for (size_t j = 0; j < 2 * sh.k; ++j) F.add(z[j], d[j]);
      };
    });
    c.expect_rejects(pr, "merkle_check failed");
    // The verifier's Z from any proof: 2k values, zero at the blinding
    // positions, the claimed sum over the witness positions.
    const Elt want = c.rng.elt(F);
    for (auto &x : pr.proof.y_dot) x = c.rng.elt(F);
    const std::vector<Elt> z =
        Verifier::arithmetic_response(p, pr.proof, want, F);
    ASSERT_EQ(z.size(), 2 * sh.k);
    Elt sum = F.zero();
    for (size_t j = 0; j < sh.k; ++j) {
      if (j < sh.t)
        EXPECT_EQ(z[j], F.zero());
      else
        F.add(sum, z[j]);
    }
    EXPECT_EQ(sum, want);
  }
  // A violated linear constraint: another right-hand side.
  {
    F.add(c.b[3], one);
    c.expect_rejects(honest, "merkle_check failed");
    F.sub(c.b[3], one);
    c.expect_accepts(honest);
  }
  // A challenge point read past its stream budget.
  {
    const char *why = "";
    EXPECT_FALSE(c.verify(honest, &why, 0, /*stream_budget=*/8));
    EXPECT_STREQ(why, "Fiat-Shamir challenge stream budget exceeded");
  }
}

// The size estimate's Merkle path: the expected digests of a compressed
// path against a count over every opening of every small tree.
TEST(LigeroPolynomial, MerkleFrontier) {
  for (size_t n = 1; n <= 11; ++n) {
    // Over the openings of t leaves: the digests sent, and the openings.
    std::vector<double> sum(n + 1, 0), cases(n + 1, 0);
    for (size_t opened = 0; opened < (size_t(1) << n); ++opened) {
      // The heap of 2n nodes.
      std::vector<char> on(2 * n, 0);
      size_t t = 0;
      for (size_t a = 0; a < n; ++a) t += on[n + a] = (opened >> a) & 1;
      for (size_t i = n - 1; i >= 1; --i) on[i] = on[2 * i] | on[2 * i + 1];
      for (size_t i = 1; i < n; ++i)
        if (on[i] && !(on[2 * i] && on[2 * i + 1])) sum[t] += 1;
      cases[t] += 1;
    }
    for (size_t t = 0; t <= n; ++t)
      EXPECT_NEAR(merkle_frontier_expected(n, t), sum[t] / cases[t], 1e-9)
          << n << " " << t;
  }
}

// The multiplication by a point (LigeroCommon::mul_point) is the field's
// multiplication by a subfield element, and the tableau's points are
// subfield elements.
template <class Env>
void points() {
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  Case<Env> c;
  const Field &F = c.F;
  const std::vector<Elt> y =
      LigeroCommon<Field>::subfield_points(c.param, c.env.rs(), F);
  ASSERT_EQ(y.size(), c.param.block_enc);
  EXPECT_EQ(y[0], F.zero());
  EXPECT_EQ(y[1], F.one());
  for (size_t i = 0; i < y.size(); i += 7) {
    const Elt x = c.rng.elt(F);
    EXPECT_TRUE(F.in_subfield(y[i]));
    EXPECT_EQ(LigeroCommon<Field>::mul_point(x, y[i], F), F.mulf(x, y[i]));
    EXPECT_EQ(LigeroCommon<Field>::point_power(y[i], 37, F),
              LigeroCommon<Field>::power(y[i], 37, F));
    const Elt s = c.rng.subfield_elt(F);
    EXPECT_EQ(LigeroCommon<Field>::mul_point(x, s, F), F.mulf(x, s));
  }
  // The points are distinct, the logical positions' and the leaves', and
  // every one lies in the subfield.
  {
    std::vector<std::array<uint8_t, Field::kBytes>> key(y.size());
    for (size_t i = 0; i < y.size(); ++i) {
      EXPECT_TRUE(F.in_subfield(y[i])) << i;
      F.to_bytes_field(key[i].data(), y[i]);
    }
    std::sort(key.begin(), key.end());
    EXPECT_TRUE(std::adjacent_find(key.begin(), key.end()) == key.end());
  }
  // V vanishes at the logical positions and nowhere else; z_R is 0 at the
  // blinding positions and 1 at the witness positions.
  std::vector<Elt> low, zr;
  LigeroCommon<Field>::public_polynomials(low, zr, c.param.block_enc, y,
                                          c.param, c.env.rs(), F);
  for (size_t i = 0; i < c.param.block_enc; ++i) {
    const Elt v = LigeroCommon<Field>::vanishing(low, y, i, c.param, F);
    EXPECT_EQ(v == F.zero(), i < c.param.block) << i;
    if (i < c.param.block)
      EXPECT_EQ(zr[i], i < c.param.r ? F.zero() : F.one());
  }
  // V is monic of degree k in Y: at a leaf it is the product of the
  // differences to the logical positions' points.
  for (size_t i : {c.param.block, c.param.block_enc - 1}) {
    Elt prod = F.one();
    for (size_t j = 0; j < c.param.block; ++j)
      F.mul(prod, F.subf(y[i], y[j]));
    EXPECT_EQ(LigeroCommon<Field>::vanishing(low, y, i, c.param, F), prod);
  }
}

// The points of the positions (LigeroCommon::split_points, from the
// encoder's points) are the values at those positions of the line through
// (0, 0) at position 0 and (1, 1) at position 1, which the encoder extends:
// at the smallest length, at lengths that are no power of two, and at a
// longer one.
template <class Env>
void encoder_points() {
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  Env env;
  const Field &F = env.f;
  for (size_t m : {size_t(2), size_t(3), size_t(5), size_t(64), size_t(100),
                   size_t(384), size_t(1000), size_t(4096)}) {
    std::vector<Elt> line(m);
    line[0] = F.zero();
    line[1] = F.one();
    env.rs().make(2, m)->interpolate(line.data());
    const std::vector<Elt> y =
        LigeroCommon<Field>::split_points(m, env.rs(), F);
    ASSERT_EQ(y.size(), m);
    for (size_t i = 0; i < m; ++i) EXPECT_EQ(y[i], line[i]) << m << " " << i;
  }
}

// The points are pairwise distinct (the factory's kDistinctPoints) at
// 2^16 positions, or the field's whole domain when that is smaller: longer
// than any tableau row in use.
template <class Env>
void encoder_points_distinct() {
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  static_assert(Env::Rs::kDistinctPoints);
  Env env;
  const Field &F = env.f;
  size_t m = size_t(1) << 16;
  if constexpr (requires { F.max_rs_domain(); })
    m = std::min(m, F.max_rs_domain());
  else
    m = std::min(m, F.base_field().max_rs_domain());
  const std::vector<Elt> y = LigeroCommon<Field>::split_points(m, env.rs(), F);
  std::vector<std::array<uint8_t, Field::kBytes>> key(m);
  for (size_t i = 0; i < m; ++i) F.to_bytes_field(key[i].data(), y[i]);
  std::sort(key.begin(), key.end());
  EXPECT_TRUE(std::adjacent_find(key.begin(), key.end()) == key.end()) << m;
}

// The tables' V and z_R are those of full encodings: Y^BLOCK - LOW with
// LOW and z_R extended by the encoder from their values at the logical
// positions, every component encoded.
template <class Env>
void tables_full_encoding() {
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  Case<Env> c;
  const Field &F = c.F;
  const auto &p = c.param;
  const auto t = LigeroCommon<Field>::polynomial_tables(p, c.env.rs(), F);
  const size_t n = p.block_enc, k = p.block;
  std::vector<Elt> low(n, F.zero()), zr(n, F.zero());
  for (size_t i = 0; i < k; ++i)
    low[i] = LigeroCommon<Field>::power(t->y[i], k, F);
  for (size_t i = p.r; i < k; ++i) zr[i] = F.one();
  const auto interp = c.env.rs().make(k, n);
  interp->interpolate(low.data());
  interp->interpolate(zr.data());
  for (size_t i = 0; i < n; ++i) {
    const Elt v = i < k ? F.zero()
                        : F.subf(LigeroCommon<Field>::power(t->y[i], k, F), low[i]);
    EXPECT_EQ(t->v[i], v) << i;
    EXPECT_EQ(t->zr[i], zr[i]) << i;
  }
}

// The exit status of FN run in a child process (fork): 0 if it returns,
// or how it ended.
template <class Fn>
int child_status(Fn fn) {
  fflush(nullptr);
  const pid_t pid = fork();
  if (pid == 0) {
    fn();
    _exit(0);
  }
  int status = 0;
  waitpid(pid, &status, 0);
  return status;
}

// invert_all gives each entry what F.invertf gives it, at lengths 0, 1, 2
// and 37; with zeros first, last and in the middle it ends as F.invertf
// of a zero ends (a value, or the field's refusal), and when that is a
// value every entry is F.invertf's.
template <class Env>
void invert_all() {
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  Env env;
  const Field &F = env.f;
  SecureRandomEngine rng;
  for (size_t n : {size_t(0), size_t(1), size_t(2), size_t(37)}) {
    std::vector<Elt> x(n);
    for (Elt &e : x) e = rng.elt(F);
    std::vector<Elt> want(n);
    for (size_t i = 0; i < n; ++i) want[i] = F.invertf(x[i]);
    std::vector<Elt> got = x;
    LigeroCommon<Field>::invert_all(got.data(), n, F);
    EXPECT_EQ(got, want) << n;
    if (n == 0) continue;
    x[0] = F.zero();
    x[n - 1] = F.zero();
    x[n / 2] = F.zero();
    const int single = child_status([&] { (void)F.invertf(F.zero()); });
    const int batch = child_status([&] {
      std::vector<Elt> y = x;
      LigeroCommon<Field>::invert_all(y.data(), n, F);
      for (size_t i = 0; i < n; ++i)
        if (y[i] != F.invertf(x[i])) _exit(1);
    });
    EXPECT_EQ(batch, single) << n;
  }
}

// V for the encoder whose points are Y_i = i (consecutive_vanishing) is
// Y^K - LOW, LOW the polynomial of degree < K that agrees with Y^K at the
// first K points: at K = 1, at lengths that are no power of two, and at a
// longer one; for K = 0 it is 1.
template <class Env>
void vanishing_is_yk_minus_low() {
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  static_assert(LigeroCommon<Field>::template consecutive_points<typename Env::Rs>());
  Env env;
  const Field &F = env.f;
  const std::pair<size_t, size_t> shapes[] = {
      {1, 2}, {2, 3}, {5, 17}, {64, 384}, {100, 1000}, {333, 4096}};
  for (const auto &[k, n] : shapes) {
    const std::vector<Elt> y = LigeroCommon<Field>::split_points(n, env.rs(), F);
    for (size_t i = 0; i < n; ++i) ASSERT_EQ(y[i], i == 0 ? F.zero() : F.addf(y[i - 1], F.one()));
    std::vector<Elt> low(n, F.zero());
    for (size_t i = 0; i < k; ++i)
      low[i] = LigeroCommon<Field>::power(y[i], k, F);
    env.rs().make(k, n)->interpolate(low.data());
    std::vector<Elt> v;
    LigeroCommon<Field>::consecutive_vanishing(v, y, k, n, F);
    ASSERT_EQ(v.size(), n);
    for (size_t i = 0; i < n; ++i)
      EXPECT_EQ(v[i], F.subf(LigeroCommon<Field>::power(y[i], k, F), low[i]))
          << k << " " << n << " " << i;
  }
  const std::vector<Elt> y = LigeroCommon<Field>::split_points(5, env.rs(), F);
  std::vector<Elt> v;
  LigeroCommon<Field>::consecutive_vanishing(v, y, 0, 5, F);
  for (const Elt &x : v) EXPECT_EQ(x, F.one());
}
TEST(LigeroPolynomialConsecutive, VanishingIsYkMinusLow) {
  static_assert(LigeroCommon<Fp256Base>::consecutive_points<P256::Rs>());
  static_assert(!LigeroCommon<GF2_128<>>::consecutive_points<Gf128::Rs>());
  static_assert(!LigeroCommon<Fp64G2>::consecutive_points<Gold2::Rs>());
  static_assert(LigeroCommon<Fp24_6>::consecutive_points<Fq6::Rs>());
  vanishing_is_yk_minus_low<P256>();
  vanishing_is_yk_minus_low<Fq6>();
  vanishing_is_yk_minus_low<Fq11>();
  vanishing_is_yk_minus_low<Fq9>();
  vanishing_is_yk_minus_low<Fq20>();
}

// The public tables of a tableau (LigeroCommon::polynomial_tables) are the
// points, their BLOCK-th powers, V, z_R and the Newton denominators as
// computed from their definitions; a parameter object's copies share one
// table; parameters laid out apart have their own; and proofs made and
// checked through shared tables are those of fresh parameters.
template <class Env>
void tables() {
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  Case<Env> c;
  const Field &F = c.F;
  const auto &p = c.param;
  const auto t = LigeroCommon<Field>::polynomial_tables(p, c.env.rs(), F);
  const std::vector<Elt> y =
      LigeroCommon<Field>::subfield_points(p, c.env.rs(), F);
  std::vector<Elt> low, zr;
  LigeroCommon<Field>::public_polynomials(low, zr, p.block_enc, y, p,
                                          c.env.rs(), F);
  ASSERT_EQ(t->y.size(), p.block_enc);
  const auto yk = LigeroCommon<Field>::point_powers(p, *t, F);
  ASSERT_EQ(yk->size(), p.block_enc);
  ASSERT_EQ(t->v.size(), p.block_enc);
  ASSERT_EQ(t->zr.size(), p.block_enc);
  for (size_t i = 0; i < p.block_enc; ++i) {
    EXPECT_EQ(t->y[i], y[i]) << i;
    EXPECT_EQ((*yk)[i], LigeroCommon<Field>::power(y[i], p.block, F)) << i;
    EXPECT_EQ(t->v[i], LigeroCommon<Field>::vanishing(low, y, i, p, F)) << i;
    EXPECT_EQ(t->zr[i], zr[i]) << i;
  }
  const size_t s = p.mode.poly_s;
  ASSERT_EQ(t->vinv.size(), s);
  ASSERT_EQ(t->dinv.size(), s * s);
  for (size_t i = 0; i < s; ++i) {
    EXPECT_EQ(F.mulf(t->vinv[i], t->v[p.block + i]), F.one());
    for (size_t j = 0; j < i; ++j)
      EXPECT_EQ(F.mulf(t->dinv[i * s + j],
                       F.subf(y[p.block + i], y[p.block + j])),
                F.one());
  }
  // One table for the object and its copies; another for parameters laid
  // out apart; none kept for a layout-only object.
  const LigeroParam<Field> copy = p;
  EXPECT_EQ(LigeroCommon<Field>::polynomial_tables(copy, c.env.rs(), F).get(),
            t.get());
  EXPECT_EQ(LigeroCommon<Field>::polynomial_tables(p, c.env.rs(), F).get(),
            t.get());
  const LigeroParam<Field> apart(p.nw, p.nq, p.rateinv, p.nreq, p.block_enc,
                                 p.mode);
  const auto t2 = LigeroCommon<Field>::polynomial_tables(apart, c.env.rs(), F);
  EXPECT_NE(t2.get(), t.get());
  EXPECT_EQ(t2->v, t->v);
  LigeroParam<Field> bare(typename LigeroParam<Field>::LayoutOnly{}, p.nw,
                          p.nq, p.rateinv, p.nreq, p.mode);
  ASSERT_NE(bare.layout(p.block_enc), SIZE_MAX);
  EXPECT_EQ(bare.table_cache, nullptr);
  EXPECT_EQ(LigeroCommon<Field>::polynomial_tables(bare, c.env.rs(), F)->zr,
            t->zr);
  // The polynomial of a batched row at many points, against Horner's rule
  // at each.
  std::vector<Elt> coeff(s + 1), e(40);
  for (Elt &x : coeff) x = c.rng.elt(F);
  LigeroCommon<Field>::horner_points(e.data(), coeff.data(), s + 1, y.data(),
                                     40, F);
  for (size_t j = 0; j < 40; ++j)
    EXPECT_EQ(e[j], LigeroCommon<Field>::horner(coeff.data(), s + 1, y[j], F));
  // A proof made after the tables exist verifies under parameters laid out
  // apart (their own tables), and the other way round.
  const auto pr = c.prove();
  c.expect_accepts(pr);
  Case<Env> d;
  d.W = c.W;
  d.lqc = c.lqc;
  d.llterm = c.llterm;
  d.b = c.b;
  d.sigma = c.sigma;
  d.expect_accepts(pr);
  c.expect_accepts(d.prove());
}

// The leaves' salt length (LigeroMode::salt_bytes): two digests by default,
// one digest here. The size estimate counts the salts at their length; a
// proof is accepted; a changed salt byte is rejected and a byte of the
// nonce's storage past the salt is not read; and a proof is rejected under
// parameters of the other salt length.
template <class Env>
void salts() {
  using Field = typename Env::Field;
  const size_t k = UpstreamHash::kDigestSize;
  Shape sh;
  Case<Env> two(sh);
  sh.salt_bytes = k;
  Case<Env> one(sh);
  EXPECT_EQ(two.param.salt_bytes(), 2 * k);
  EXPECT_EQ(one.param.salt_bytes(), k);
  LigeroParam<Field> est2 = two.param, est1 = one.param;
  EXPECT_EQ(est2.layout(sh.k + sh.n), est1.layout(sh.k + sh.n) + sh.t * k);
  one.W = two.W;
  one.lqc = two.lqc;
  one.llterm = two.llterm;
  one.b = two.b;
  one.sigma = two.sigma;
  auto pr = one.prove();
  one.expect_accepts(pr);
  two.expect_rejects(pr, "merkle_check failed");
  one.expect_rejects(two.prove(), "merkle_check failed");
  // The storage past the salt is unread.
  for (size_t j = 0; j < sh.t; ++j)
    for (size_t i = k; i < 2 * k; ++i)
      EXPECT_EQ(pr.proof.merkle.nonce[j].bytes[i], 0);
  pr.proof.merkle.nonce[3].bytes[k] ^= 1;
  one.expect_accepts(pr);
  pr.proof.merkle.nonce[3].bytes[k - 1] ^= 1;
  one.expect_rejects(pr, "merkle_check failed");
}

// One commitment per prover, before the commit round and the proof: a
// second commitment, a commit round or a proof without one, and a second
// commit round are check failures.
template <class Env>
void commit_order() {
#if GTEST_HAS_DEATH_TEST
  using C = Case<Env>;
  using Field = typename Env::Field;
  GTEST_FLAG_SET(death_test_style, "threadsafe");
  C c;
  const Field &F = c.F;
  auto commit = [&](typename C::Prover &prover, Transcript &ts,
                    LigeroCommitment<Field> &com) {
    prover.commit(com, ts, c.W.data(), 0, c.lqc.data(), c.env.rs(), c.rng, F);
  };
  {
    typename C::Prover prover(c.param);
    Transcript ts((uint8_t *)"test", 4, c.sigma);
    LigeroCommitment<Field> com;
    LigeroProof<Field> proof(&c.param);
    EXPECT_DEATH(prover.ldt_commit(proof, ts, F), "after the commitment");
    EXPECT_DEATH(prover.prove(proof, ts, c.sh.nl, c.llterm.size(),
                              c.llterm.data(), c.lqc.data(), c.env.rs(), F),
                 "after the commitment");
    commit(prover, ts, com);
    EXPECT_DEATH(commit(prover, ts, com), "commit runs once");
    prover.ldt_commit(proof, ts, F);
    EXPECT_DEATH(prover.ldt_commit(proof, ts, F), "ldt_commit runs once");
    EXPECT_DEATH(commit(prover, ts, com), "commit runs once");
  }
#endif
}


// The mask rows of a tableau with subfield rows are drawn from the whole
// field: with every witness below the subfield boundary (so every witness
// row has subfield blinding), the logical cells of the rows fstar, u and m
// are not subfield values, the witness rows' are, and m's values at the
// witness positions sum to zero.
template <class Env>
void mask_rows() {
  using C = Case<Env>;
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  using Prover = typename C::Prover;
  if (Field::kSubFieldBytes == Field::kBytes) return;
  {
    Shape sh;
    sh.nq = 0;
    sh.subfield_boundary = sh.nw = 4 * (sh.k - sh.t);
    C c(sh);
    const auto &p = c.param;
    const Field &F = c.F;
    parallel::Buffer<Elt> seen;
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper = [&](parallel::Buffer<Elt> &tableau, std::vector<Elt>(&)[2]) {
        seen = tableau;
      };
    });
    c.expect_accepts(pr, p.nwrow);
    ASSERT_EQ(seen.size(), p.nrow * p.block_enc);
    auto outside = [&](size_t row) {
      size_t n = 0;
      for (size_t j = 0; j < sh.k; ++j)
        n += F.in_subfield(c.cell(seen, row, j)) ? 0 : 1;
      return n;
    };
    std::vector<size_t> masks = {p.ildt, p.iu, p.im};
    for (size_t row : masks) EXPECT_GT(outside(row), sh.k / 2) << row;
    for (size_t i = 0; i < p.nwrow; ++i) EXPECT_EQ(outside(p.iw + i), 0u);
    Elt sum = F.zero();
    for (size_t j = sh.t; j < sh.k; ++j) F.add(sum, c.cell(seen, p.im, j));
    EXPECT_EQ(sum, F.zero());
  }
}

// The evaluation test's layout: the polynomial test's rows with the rows u
// and m as two mask rows, the cube of the k - t witness positions, NK
// rounds, one gamma per witness row, sigma, the rounds and E in one
// response, the entries of fstar and R computed; and the tableaus the
// layout refuses.
template <class Env>
void eval_layout() {
  using Field = typename Env::Field;
  const Shape sh = eval_shape();
  Case<Env> c(sh);
  const auto &p = c.param;
  EXPECT_TRUE(p.mode.evaluation());
  // The cube: 64 - 12 = 52 positions, 6 variables, no power of two.
  EXPECT_EQ(p.w, sh.k - sh.t);
  EXPECT_EQ(p.nk, 6u);
  EXPECT_TRUE(p.evaluation_first_restricted());
  EXPECT_EQ(p.nqtriples, 0u);
  EXPECT_EQ(p.nrow, 3 + p.nwrow);
  EXPECT_EQ(p.nldt, 2 + p.nwrow);
  EXPECT_EQ(p.ngamma(), p.nwrow);
  EXPECT_EQ(p.ny_ldt, sh.k + sh.s);
  EXPECT_EQ(p.ny_dot, 1 + 2 * p.nk + sh.k);
  EXPECT_EQ(p.ildt, 0u);
  EXPECT_EQ(p.iu, 1u);
  EXPECT_EQ(p.im, 2u);
  EXPECT_EQ(p.iw, 3u);
  EXPECT_EQ(p.solved_rows(), 2u);
  EXPECT_EQ(p.sent_rows(), 1 + p.nwrow);
  LigeroProof<Field> proof(&p);
  EXPECT_EQ(proof.y_dot.size(), 1 + 2 * p.nk + sh.k);
  // Against the polynomial test at the same tableau: the same rows, Z's
  // 2k - t - 1 values become 1 + 2 nk + k, and the same rows' entries are
  // sent.
  {
    Shape two = sh;
    two.eval = false;
    Case<Env> e(two);
    LigeroParam<Field> q = p, q2 = e.param;
    const size_t with = q.layout(sh.k + sh.n);
    const size_t without = q2.layout(sh.k + sh.n);
    EXPECT_EQ(with + (2 * sh.k - sh.t - 1) * Field::kBytes,
              without + (1 + 2 * p.nk + sh.k) * Field::kBytes);
  }
  // layout() at T opened columns (and blinding cells) and the row
  // dimension K: SIZE_MAX when refused, otherwise the rounds.
  auto at = [&](size_t nq, size_t t, size_t k, bool one_rep) -> size_t {
    LigeroParam<Field> q = p;
    q.nq = nq;
    q.nreq = q.r = t;
    q.mode.poly_block = k;
    q.mode.ldt_reps = one_rep ? 1 : 2;
    if (q.layout(k + sh.n) == SIZE_MAX) return SIZE_MAX;
    EXPECT_EQ(q.evaluation_first_restricted(),
              (k - t) != (size_t{1} << q.nk));
    return q.nk;
  };
  EXPECT_EQ(at(0, sh.t, sh.k, true), 6u);
  // No products, and one repetition of the batching round.
  EXPECT_EQ(at(1, sh.t, sh.k, true), SIZE_MAX);
  EXPECT_EQ(at(0, sh.t, sh.k, false), SIZE_MAX);
  // The cube of k - t positions is a power of two or at least 2^(nk - 1) +
  // 2: one more than a power of two is refused, and so is one position.
  EXPECT_EQ(at(0, 32, 64, true), 5u);   // 32
  EXPECT_EQ(at(0, 31, 64, true), SIZE_MAX);  // 33
  EXPECT_EQ(at(0, 30, 64, true), 6u);   // 34
  EXPECT_EQ(at(0, 1, 65, true), 6u);    // 64
  EXPECT_EQ(at(0, 1, 66, true), SIZE_MAX);  // 65
  EXPECT_EQ(at(0, 1, 67, true), 7u);    // 66
  EXPECT_EQ(at(0, 62, 64, true), 1u);   // 2
  EXPECT_EQ(at(0, 61, 64, true), SIZE_MAX);  // 3
  EXPECT_EQ(at(0, 60, 64, true), 2u);   // 4
  EXPECT_EQ(at(0, 59, 64, true), SIZE_MAX);  // 5
  EXPECT_EQ(at(0, 58, 64, true), 3u);   // 6
  using P = LigeroParam<Field>;
  for (size_t kappa = 0; kappa < 600; ++kappa) {
    size_t n = 0;
    while ((size_t{1} << n) < kappa) ++n;
    const bool pow2 = kappa >= 2 && kappa == (size_t{1} << n);
    const bool ok = pow2 || (kappa >= 2 && kappa >= (size_t{1} << (n - 1)) + 2);
    EXPECT_EQ(P::evaluation_cube_ok(kappa), ok) << kappa;
    if (ok) {
      EXPECT_EQ(P::evaluation_rounds(kappa), n);
      EXPECT_GE(kappa, 2 * n) << kappa;
    }
  }
  // eq_table binds the high bit to the first challenge.
  {
    const Field &F = c.F;
    using Elt = typename Field::Elt;
    const std::vector<Elt> r = {c.rng.elt(F), c.rng.elt(F), c.rng.elt(F)};
    const auto b = LigeroCommon<Field>::eq_table(r.data(), 3, F);
    ASSERT_EQ(b.size(), 8u);
    for (size_t m = 0; m < 8; ++m) {
      Elt want = F.one();
      for (size_t j = 0; j < 3; ++j) {
        const bool bit = (m >> (2 - j)) & 1;
        want = F.mulf(want, bit ? r[j] : F.subf(F.one(), r[j]));
      }
      EXPECT_EQ(b[m], want) << m;
    }
  }
}

// Proofs of valid witnesses under the evaluation test.
template <class Env>
void eval_complete() {
  using Field = typename Env::Field;
  {
    Case<Env> c(eval_shape());
    c.expect_accepts(c.prove());
    c.expect_accepts(c.prove());
  }
  // A batching degree of zero; a cube that is a power of two (32, with the
  // unrestricted first round), the least cube above one (34), a cube of two
  // positions and one round; a last witness row of one witness; one-digest
  // salts.
  {
    Shape sh = eval_shape();
    sh.s = 0;
    Case<Env> c(sh);
    c.expect_accepts(c.prove());
  }
  for (size_t t : {size_t{32}, size_t{30}, size_t{62}, size_t{60}}) {
    Shape sh = eval_shape();
    sh.t = t;
    sh.nw = 3 * (sh.k - sh.t) + 1;
    Case<Env> c(sh);
    EXPECT_EQ(c.param.nwrow, 4u);
    EXPECT_EQ(c.param.evaluation_first_restricted(), t == 30);
    c.expect_accepts(c.prove());
  }
  {
    Shape sh = eval_shape();
    sh.salt_bytes = 32;
    Case<Env> c(sh);
    c.expect_accepts(c.prove());
  }
  // Subfield prefix rows: the first two witness rows hold subfield
  // witnesses and subfield blinding cells (the mask rows and the other
  // rows the whole field's), their opened entries are subfield values, and
  // a proof whose prefix row has whole-field blinding is refused by a
  // verifier that requires them; one changed opened entry of a prefix row
  // is refused as any other.
  {
    Shape sh = eval_shape();
    sh.subfield_boundary = 2 * (sh.k - sh.t);
    Case<Env> c(sh);
    auto pr = c.prove();
    for (size_t i = 0; i < 2; ++i)
      for (size_t j = 0; j < sh.t; ++j)
        EXPECT_TRUE(c.F.in_subfield(pr.proof.req_at(c.param.iw + i, j)));
    c.expect_accepts(pr, 2);
    {
      auto bad = pr;
      c.F.add(bad.proof.req_at(c.param.iw, 1), c.F.one());
      c.expect_rejects(bad, "merkle_check failed", 2);
    }
    if (Field::kSubFieldBytes < Field::kBytes) {
      auto full = c.prove(nullptr, /*prover_boundary=*/0);
      c.expect_accepts(full, 0);
      c.expect_rejects(full, "subfield_check failed", 2);
    }
  }
  // Row dimensions that are no power of two, where the encoder has them.
  if (any_block<Env>()) {
    for (size_t k : {size_t{40}, size_t{47}, size_t{50}, size_t{63},
                     size_t{65}}) {
      Shape sh = eval_shape();
      sh.k = k;
      sh.n = 6 * k;
      Case<Env> c(sh);
      c.expect_accepts(c.prove());
    }
  }
  // A proof does not pass between the evaluation test and the polynomial
  // test at the same tableau.
  {
    Shape sh = eval_shape();
    Case<Env> c(sh);
    sh.eval = false;
    Case<Env> e(sh);
    e.W = c.W;
    e.llterm = c.llterm;
    e.b = c.b;
    e.sigma = c.sigma;
    const char *why = "";
    EXPECT_FALSE(e.verify(c.prove(), &why));
    EXPECT_FALSE(c.verify(e.prove(), &why));
    EXPECT_STREQ(why, "evaluation test: a response of the wrong length");
  }
}

// The order of the evaluation test's messages in the transcript, read from
// the verifier's own replay (LigeroVerifier::evaluation_challenges), and
// the first round's challenge.
template <class Env>
void eval_order() {
  using C = Case<Env>;
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  using Verifier = typename C::Verifier;
  using Ch = typename Verifier::EvaluationChallenges;
  const Shape sh = eval_shape();
  C c(sh);
  const auto &p = c.param;
  const Field &F = c.F;
  const size_t nk = p.nk;
  const auto honest = c.prove();
  c.expect_accepts(honest);

  struct Drawn {
    std::vector<Elt> batch;
    Ch ch;
    size_t commit_points = 0, later_points = 0;
  };
  auto replay_of = [&](C &cs, const typename C::Proved &pr) {
    Drawn d;
    Transcript ts((uint8_t *)"test", 4, cs.sigma);
    Verifier::receive_commitment(pr.commitment, ts);
    const size_t before = ts.stats().points;
    Verifier::receive_ldt(cs.param, pr.proof, ts, d.batch, F);
    d.commit_points = ts.stats().points - before;
    Verifier::evaluation_challenges(cs.param, pr.proof, ts, cs.sh.nl, d.ch, F);
    d.later_points = ts.stats().points - before - d.commit_points;
    return d;
  };
  auto replay = [&](const typename C::Proved &pr) { return replay_of(c, pr); };
  const Drawn base = replay(honest);
  ASSERT_EQ(base.ch.r.size(), nk);
  ASSERT_EQ(base.ch.gamma.size(), p.nwrow);
  // The batching challenge is one point; then gamma with alphal, rho, each
  // round's challenge and the leaves are a point each: no verifier message
  // between the last round's challenge and the leaves.
  EXPECT_EQ(base.commit_points, 1u);
  EXPECT_EQ(base.later_points, nk + 3);

  // One value of H changed: the batching challenge stays, and alphal, rho,
  // every round challenge, gamma and the leaves change.
  for (size_t at : {size_t{0}, sh.k + sh.s - 1}) {
    auto pr = honest;
    F.add(pr.proof.y_ldt[at], F.one());
    const Drawn d = replay(pr);
    EXPECT_EQ(d.batch, base.batch);
    EXPECT_NE(d.ch.alphal, base.ch.alphal);
    EXPECT_NE(d.ch.rho, base.ch.rho);
    for (size_t j = 0; j < nk; ++j) EXPECT_NE(d.ch.r[j], base.ch.r[j]) << j;
    for (size_t i = 0; i < d.ch.gamma.size(); ++i)
      EXPECT_NE(d.ch.gamma[i], base.ch.gamma[i]) << i;
    EXPECT_NE(d.ch.idx, base.ch.idx);
  }
  // sigma changed: gamma and alphal (drawn before it) stay; rho and
  // everything after it change.  So sigma, and with it the claim
  // rho <b, alphal> + sigma, is absorbed before rho is drawn.
  {
    auto pr = honest;
    F.add(pr.proof.y_dot[0], F.one());
    const Drawn d = replay(pr);
    EXPECT_EQ(d.ch.alphal, base.ch.alphal);
    EXPECT_EQ(d.ch.gamma, base.ch.gamma);
    EXPECT_NE(d.ch.rho, base.ch.rho);
    for (size_t j = 0; j < nk; ++j) EXPECT_NE(d.ch.r[j], base.ch.r[j]) << j;
    EXPECT_NE(d.ch.idx, base.ch.idx);
  }
  // A coefficient of round j changed: gamma, alphal, rho and the challenges
  // of the rounds before j stay; r_j, the later rounds' challenges and the
  // leaves change.
  for (size_t j = 0; j < nk; ++j) {
    for (size_t which : {size_t{0}, size_t{1}}) {
      auto pr = honest;
      F.add(pr.proof.y_dot[1 + 2 * j + which], F.one());
      const Drawn d = replay(pr);
      EXPECT_EQ(d.ch.alphal, base.ch.alphal);
      EXPECT_EQ(d.ch.rho, base.ch.rho);
      for (size_t i = 0; i < j; ++i) EXPECT_EQ(d.ch.r[i], base.ch.r[i]);
      for (size_t i = j; i < nk; ++i)
        EXPECT_NE(d.ch.r[i], base.ch.r[i]) << j << " " << i;
      EXPECT_EQ(d.ch.gamma, base.ch.gamma);
      EXPECT_NE(d.ch.idx, base.ch.idx);
    }
  }
  // A value of E changed: every challenge before the leaves stays, and the
  // leaves change.
  {
    for (size_t at : {size_t{0}, sh.k - 1}) {
      auto pr = honest;
      F.add(pr.proof.y_dot[1 + 2 * nk + at], F.one());
      const Drawn d = replay(pr);
      EXPECT_EQ(d.ch.alphal, base.ch.alphal);
      EXPECT_EQ(d.ch.gamma, base.ch.gamma);
      EXPECT_EQ(d.ch.rho, base.ch.rho);
      EXPECT_EQ(d.ch.r, base.ch.r);
      EXPECT_NE(d.ch.idx, base.ch.idx);
    }
  }
  // rho, the round challenges and gamma: no element is zero or repeated, no
  // element is the square of the one before it or its product with the
  // first, and where the field has a proper subfield some element lies
  // outside it.
  {
    std::vector<Elt> v = {base.ch.rho};
    v.insert(v.end(), base.ch.r.begin(), base.ch.r.end());
    v.insert(v.end(), base.ch.gamma.begin(), base.ch.gamma.end());
    bool outside = false;
    for (size_t i = 0; i < v.size(); ++i) {
      EXPECT_NE(v[i], F.zero());
      outside = outside || !F.in_subfield(v[i]);
      for (size_t l = 0; l < i; ++l) EXPECT_NE(v[i], v[l]);
      if (i > 0) {
        EXPECT_NE(v[i], F.mulf(v[i - 1], v[i - 1]));
        EXPECT_NE(v[i], F.mulf(v[i - 1], v[0]));
      }
    }
    if (Field::kSubFieldBytes < Field::kBytes) EXPECT_TRUE(outside);
  }

  // The first round's challenge.  The cube here (52 positions) is no power
  // of two, so it is drawn from K without 1: over proofs of several
  // statements it is never 1.
  ASSERT_TRUE(p.evaluation_first_restricted());
  for (size_t i = 0; i < 20; ++i) {
    C d(sh);
    const auto pr = d.prove();
    EXPECT_NE(replay_of(d, pr).ch.r[0], F.one());
  }
  // The sampler itself: restricted, the challenge is one more than the
  // point's first nonzero element, so it is 1 for no stream; on a transcript
  // whose unrestricted draw gives x, the restricted draw gives x + 1 (x is
  // nonzero but with probability 1 / |K|).
  {
    Transcript ta((uint8_t *)"first", 5, c.sigma);
    Transcript tb((uint8_t *)"first", 5, c.sigma);
    Elt x, y;
    LigeroTranscript<Field>::gen_eval_first(x, false, ta, F);
    LigeroTranscript<Field>::gen_eval_first(y, true, tb, F);
    EXPECT_NE(y, F.one());
    EXPECT_EQ(y, F.addf(x, F.one()));
  }
  // The first round's challenge forced to 1 on both sides (the test seam):
  // the proof is complete there as at every challenge (R's coefficient in E
  // is the constant 1 and no check divides), with a cube that is no power
  // of two and with one that is.  Nothing is claimed about what such a
  // proof hides: the protocol never draws that challenge when the cube is
  // no power of two.
  for (size_t t : {sh.t, size_t{32}}) {
    Shape s1 = sh;
    s1.t = t;
    C d(s1);
    LigeroTranscript<Field>::eval_first_is_one() = true;
    const auto pr = d.prove();
    EXPECT_EQ(replay_of(d, pr).ch.r[0], F.one());
    d.expect_accepts(pr);
    LigeroTranscript<Field>::eval_first_is_one() = false;
    // Without the seam the verifier draws another first challenge.
    const char *why = "";
    EXPECT_FALSE(d.verify(pr, &why));
    d.expect_accepts(d.prove());
  }
}

// The verifier's rejections under the evaluation test.
template <class Env>
void eval_rejections() {
  using C = Case<Env>;
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  using Prover = typename C::Prover;
  const Shape sh = eval_shape();
  C c(sh);
  const auto &p = c.param;
  const Field &F = c.F;
  const Elt one = F.one();
  const size_t nk = p.nk;
  const auto honest = c.prove();
  c.expect_accepts(honest);
  const char *const kLength = "evaluation test: a response of the wrong length";
  const char *const kValue = "evaluation test: wrong evaluation";
  const char *const kMerkle = "merkle_check failed";

  // A violated linear constraint: the claimed right side of each row.
  for (size_t row : {size_t{0}, size_t{3}, sh.nl - 1}) {
    F.add(c.b[row], one);
    c.expect_rejects(honest, kValue);
    F.sub(c.b[row], one);
  }
  c.expect_accepts(honest);
  // A witness that violates a constraint, proved honestly otherwise: the
  // commitment holds it and the verifier's right side is the true one.
  {
    const Elt was = c.W[5];
    F.add(c.W[5], one);
    auto pr = c.prove();
    c.W[5] = was;
    c.expect_rejects(pr, kValue);
  }
  // A cheating prover that commits to a witness with one cell changed and
  // makes every message but the opened columns consistent: sigma, the
  // rounds and E are those of the rows with the true cell (so the claim,
  // every round relation and <b, E> hold), H that of the committed rows.  E is then not the committed rows' combination, and the entries
  // of R computed from it are not the committed ones.
  for (size_t cell : {size_t{0}, size_t{5}, sh.nw - 1}) {
    const Elt was = c.W[cell];
    const size_t row = p.iw + cell / p.w, pos = p.r + cell % p.w;
    Elt bad;
    F.add(c.W[cell], one);
    auto pr = c.prove([&](Prover &pv) {
      pv.eval_swap = [&](parallel::Buffer<Elt> &tableau, bool before) {
        if (before) {
          bad = c.cell(tableau, row, pos);
          c.cell(tableau, row, pos) = was;
        } else {
          c.cell(tableau, row, pos) = bad;
        }
      };
    });
    c.W[cell] = was;
    EXPECT_EQ(bad, F.addf(was, one));
    c.expect_rejects(pr, kMerkle);
  }
  // sigma, written by the prover (so that rho is drawn after it).
  {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper_sigma = [&](Elt &sigma) { F.add(sigma, one); };
    });
    c.expect_rejects(pr, kValue);
  }
  // A round's coefficient, written by the prover: each round, each of the
  // two.
  for (size_t j = 0; j < nk; ++j) {
    for (size_t which : {size_t{0}, size_t{1}}) {
      auto pr = c.prove([&](Prover &pv) {
        pv.tamper_round = [&, j, which](size_t round, Elt co[2]) {
          if (round == j) F.add(co[which], one);
        };
      });
      c.expect_rejects(pr, kValue);
    }
  }
  // A round polynomial that keeps the claim (c0 + d, c2 - 2 d: the values
  // at 0 and 1 still sum to it) and differs at the challenge.
  {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper_round = [&](size_t round, Elt co[2]) {
        if (round != 1) return;
        F.add(co[0], one);
        F.sub(co[1], F.addf(one, one));
      };
    });
    const char *why = "";
    EXPECT_FALSE(c.verify(pr, &why));
  }
  // sigma or a round coefficient changed in the proof.
  for (size_t at : {size_t{0}, size_t{1}, size_t{2}, 2 * nk}) {
    auto pr = honest;
    F.add(pr.proof.y_dot[at], one);
    const char *why = "";
    EXPECT_FALSE(c.verify(pr, &why));
  }
  // A value of E at a position of the cube, written by the prover:
  // <b, E[t..k)> is no longer the last round's value.  At a blinding
  // position (outside the cube) that check holds and the entries of R
  // computed from E are not the committed ones.
  for (size_t at : {size_t{0}, sh.t - 1, sh.t, sh.k - 1}) {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper_e = [&, at](std::vector<Elt> &e, const std::vector<Elt> &) {
        F.add(e[at], one);
      };
    });
    c.expect_rejects(pr, at < sh.t ? kMerkle : kValue);
  }
  // E changed on the cube by a vector orthogonal to b = eq(r, .), written
  // by the prover: <b, E[t..k)> is the last round's value, and E is not
  // the rows' combination.
  for (size_t i : {size_t{0}, size_t{7}}) {
    const size_t j = p.w - 1 - i;
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper_e = [&, i, j](std::vector<Elt> &e, const std::vector<Elt> &r) {
        const auto b = LigeroCommon<Field>::eq_table(r.data(), r.size(), F);
        F.add(e[sh.t + i], b[j]);
        F.sub(e[sh.t + j], b[i]);
      };
    });
    c.expect_rejects(pr, kMerkle);
  }
  // A value of E changed in the proof.
  {
    auto pr = honest;
    F.add(pr.proof.y_dot[1 + 2 * nk + 3], one);
    const char *why = "";
    EXPECT_FALSE(c.verify(pr, &why));
  }
  // E of another length (k + 1 values would be a polynomial of degree k),
  // and H.
  {
    auto pr = honest;
    pr.proof.y_dot.push_back(F.zero());
    c.expect_rejects(pr, kLength);
    pr = honest;
    pr.proof.y_dot.pop_back();
    c.expect_rejects(pr, kLength);
    pr = honest;
    pr.proof.y_dot.resize(1 + 2 * nk);
    c.expect_rejects(pr, kLength);
    pr = honest;
    pr.proof.y_dot.resize(2 * sh.k - sh.t - 1);
    c.expect_rejects(pr, kLength);
    pr = honest;
    pr.proof.y_ldt.push_back(F.zero());
    c.expect_rejects(pr, kLength);
  }
  // A value of H, written by the prover.
  {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper_ldt = [&](std::vector<Elt> &h) { F.add(h[1], one); };
    });
    c.expect_rejects(pr, kMerkle);
  }
  // A prover that computes sigma, the rounds and E with another gamma than
  // the transcript's (one witness row's element changed): the claim, every
  // round relation and <b, E> hold for its gamma, and E is not the
  // combination the verifier's coefficients gamma_i + rho MLE(c_i)(r)
  // give, so the entries of R computed from it are not the committed ones.
  for (size_t i : {size_t{0}, p.nwrow - 1}) {
    auto pr = c.prove([&, i](Prover &pv) {
      pv.tamper_gamma = [&, i](std::vector<Elt> &g) { F.add(g[i], one); };
    });
    c.expect_rejects(pr, kMerkle);
  }
  // A row that is no codeword: each kind of committed row changed at every
  // leaf from position 2k on, or at every leaf.
  for (size_t from : {2 * sh.k, sh.k}) {
    for (size_t row : {p.ildt, p.iu, p.im, p.iw, p.iw + p.nwrow - 1}) {
      auto pr = c.prove([&](Prover &pv) {
        pv.tamper = [&](parallel::Buffer<Elt> &tableau, std::vector<Elt>(&)[2]) {
          for (size_t j = from; j < p.block_enc; ++j)
            F.add(c.cell(tableau, row, j), one);
        };
      });
      c.expect_rejects(pr, kMerkle);
    }
  }
  // An opened entry changed in the proof: of R', of a witness row.  (The
  // entries of fstar and R are no part of the proof.)
  for (size_t row : {p.im, p.iw, p.iw + p.nwrow - 1}) {
    auto pr = honest;
    F.add(pr.proof.req_at(row, sh.t / 2), one);
    c.expect_rejects(pr, kMerkle);
  }
  for (size_t row : {p.ildt, p.iu}) {
    auto pr = honest;
    F.add(pr.proof.req_at(row, sh.t / 2), one);
    c.expect_accepts(pr);
  }
  // The mask row R' a multiple of R on the leaves away from the code: R
  // changed at every leaf from position 2k on by one, R' by -1 / lambda
  // there, so that R + lambda R' is a codeword.  E reads them as
  // R + Lambda(r) R', which is no codeword unless Lambda(r) = lambda.
  for (const Elt lambda : {one, F.addf(one, one)}) {
    const Elt minv = F.negf(F.invertf(lambda));
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper = [&](parallel::Buffer<Elt> &tableau, std::vector<Elt>(&)[2]) {
        for (size_t j = 2 * sh.k; j < p.block_enc; ++j) {
          F.add(c.cell(tableau, p.iu, j), one);
          F.add(c.cell(tableau, p.im, j), minv);
        }
      };
    });
    c.expect_rejects(pr, kMerkle);
  }
  // A salt.
  {
    auto pr = honest;
    pr.proof.merkle.nonce[0].bytes[0] ^= 1;
    c.expect_rejects(pr, kMerkle);
  }
  // A challenge point read past its stream budget.
  {
    const char *why = "";
    EXPECT_FALSE(c.verify(honest, &why, 0, /*stream_budget=*/8));
    EXPECT_STREQ(why, "Fiat-Shamir challenge stream budget exceeded");
  }
}

// A witness row that no linear constraint reads (its row of the
// inner-product vector A is zero): its coefficient in E is gamma_i alone,
// which is nonzero, so E reads the row.  An honest proof is accepted; a row
// far from the code is rejected; and a prover whose sigma, rounds and E are
// those of another value of one of its cells than the committed one (the
// cell no constraint reads, so either value is a witness) is rejected,
// which a coefficient of zero would not see.
template <class Env>
void eval_free_row() {
  using C = Case<Env>;
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  using Prover = typename C::Prover;
  using Verifier = typename C::Verifier;
  const Shape sh = eval_shape();
  C c(sh);
  const auto &p = c.param;
  const Field &F = c.F;
  const Elt one = F.one();
  const size_t i = p.nwrow - 1, first = i * p.w;
  ASSERT_LT(first, sh.nw);
  // No constraint reads the last witness row.
  {
    std::vector<LigeroLinearConstraint<Field>> kept;
    for (const auto &t : c.llterm)
      if (t.w < first) kept.push_back(t);
    c.llterm = kept;
    Blas<Field>::clear(sh.nl, c.b.data(), 1, F);
    for (const auto &t : c.llterm) F.add(c.b[t.c], F.mulf(c.W[t.w], t.k));
  }
  const auto honest = c.prove();
  c.expect_accepts(honest);
  // The verifier's replay: the row's part of A is zero, its gamma is not.
  {
    Transcript ts((uint8_t *)"test", 4, c.sigma);
    Verifier::receive_commitment(honest.commitment, ts);
    std::vector<Elt> batch;
    Verifier::receive_ldt(p, honest.proof, ts, batch, F);
    typename Verifier::EvaluationChallenges ch;
    Verifier::evaluation_challenges(p, honest.proof, ts, sh.nl, ch, F);
    std::vector<Elt> A(p.nwqrow * p.w);
    LigeroCommon<Field>::inner_product_vector(
        A.data(), p, sh.nl, c.llterm.size(), c.llterm.data(),
        ch.alphal.data(), c.lqc.data(),
        static_cast<const std::array<Elt, 3> *>(nullptr), F);
    for (size_t m = 0; m < p.w; ++m) EXPECT_EQ(A[i * p.w + m], F.zero()) << m;
    EXPECT_NE(ch.gamma[i], F.zero());
  }
  // The row far from the code: changed at every leaf from position 2k on.
  {
    auto pr = c.prove([&](Prover &pv) {
      pv.tamper = [&](parallel::Buffer<Elt> &tableau, std::vector<Elt>(&)[2]) {
        for (size_t j = 2 * sh.k; j < p.block_enc; ++j)
          F.add(c.cell(tableau, p.iw + i, j), one);
      };
    });
    c.expect_rejects(pr, "merkle_check failed");
  }
  // The committed row holds one cell changed; sigma, the rounds and E are
  // those of the row with the cell as it was.
  {
    const size_t pos = p.r;
    Elt bad;
    auto pr = c.prove([&](Prover &pv) {
      pv.eval_swap = [&](parallel::Buffer<Elt> &tableau, bool before) {
        if (before) {
          bad = c.cell(tableau, p.iw + i, pos);
          c.cell(tableau, p.iw + i, pos) = F.addf(bad, one);
        } else {
          c.cell(tableau, p.iw + i, pos) = bad;
        }
      };
    });
    c.expect_rejects(pr, "merkle_check failed");
  }
}

// The evaluation test's mask rows: R and R' are two rows, each of k cells
// drawn from the whole field for that row alone, with no condition on
// their values (the test without it shifts m so that its witness positions
// sum to zero), and no witness cell lies in them; sigma is the sum of R's
// cells on the cube plus R''s weighted by the bit counts of their
// positions plus each witness row's cells on the cube times its gamma.
template <class Env>
void eval_masks() {
  using C = Case<Env>;
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  using Prover = typename C::Prover;
  using Verifier = typename C::Verifier;
  Shape sh = eval_shape();
  sh.subfield_boundary = sh.nw = 4 * (sh.k - sh.t);
  C c(sh);
  const auto &p = c.param;
  const Field &F = c.F;
  parallel::Buffer<Elt> seen;
  auto pr = c.prove([&](Prover &pv) {
    pv.tamper = [&](parallel::Buffer<Elt> &tableau, std::vector<Elt>(&)[2]) {
      seen = tableau;
    };
  });
  c.expect_accepts(pr, p.nwrow);
  ASSERT_EQ(seen.size(), p.nrow * p.block_enc);
  EXPECT_NE(p.iu, p.im);
  size_t differ = 0;
  for (size_t j = 0; j < sh.k; ++j)
    differ += c.cell(seen, p.iu, j) != c.cell(seen, p.im, j) ? 1 : 0;
  EXPECT_EQ(differ, sh.k);
  Elt sum = F.zero();
  for (size_t j = sh.t; j < sh.k; ++j) F.add(sum, c.cell(seen, p.im, j));
  EXPECT_NE(sum, F.zero());
  if (Field::kSubFieldBytes < Field::kBytes) {
    auto outside = [&](size_t row) {
      size_t n = 0;
      for (size_t j = 0; j < sh.k; ++j)
        n += F.in_subfield(c.cell(seen, row, j)) ? 0 : 1;
      return n;
    };
    for (size_t row : {p.ildt, p.iu, p.im})
      EXPECT_GT(outside(row), sh.k / 2) << row;
    for (size_t i = 0; i < p.nwrow; ++i) EXPECT_EQ(outside(p.iw + i), 0u);
  }
  // sigma from the committed rows and the transcript's gamma: the blinding
  // positions [0, t) of every row are no part of it.
  {
    Transcript ts((uint8_t *)"test", 4, c.sigma);
    Verifier::receive_commitment(pr.commitment, ts);
    std::vector<Elt> batch;
    Verifier::receive_ldt(p, pr.proof, ts, batch, F);
    typename Verifier::EvaluationChallenges ch;
    Verifier::evaluation_challenges(p, pr.proof, ts, sh.nl, ch, F);
    ASSERT_EQ(ch.gamma.size(), p.nwrow);
    Elt sigma = F.zero();
    for (size_t m = 0; m < p.w; ++m) {
      F.add(sigma, c.cell(seen, p.iu, sh.t + m));
      Elt wt = F.zero();
      for (size_t bit = 0; bit < p.nk; ++bit)
        if ((m >> bit) & 1) F.add(wt, F.one());
      F.add(sigma, F.mulf(wt, c.cell(seen, p.im, sh.t + m)));
      for (size_t i = 0; i < p.nwrow; ++i)
        F.add(sigma, F.mulf(ch.gamma[i], c.cell(seen, p.iw + i, sh.t + m)));
    }
    EXPECT_EQ(pr.proof.y_dot[0], sigma);
  }
#if GTEST_HAS_DEATH_TEST
  // Dimensions the layout does not allow are check failures of the prover.
  GTEST_FLAG_SET(death_test_style, "threadsafe");
  auto commit = [&](const LigeroParam<Field> &q) {
    Prover prover(q);
    Transcript ts((uint8_t *)"test", 4, c.sigma);
    LigeroCommitment<Field> com;
    prover.commit(com, ts, c.W.data(), 0, c.lqc.data(), c.env.rs(), c.rng, F);
  };
  struct Bad {
    std::function<void(LigeroParam<Field> &)> change;
    const char *message;
  };
  for (const Bad &b :
       {Bad{[](LigeroParam<Field> &q) { q.im = q.iu; },
            "m is a mask row of its own"},
        Bad{[](LigeroParam<Field> &q) { q.nk -= 1; },
            "the cube and its rounds"},
        // A cube of 33 positions.
        Bad{[](LigeroParam<Field> &q) {
              q.nreq = q.r = q.block - 33;
              q.w = 33;
            },
            "the cube and its rounds"},
        // A blinding position inside the cube.
        Bad{[](LigeroParam<Field> &q) { q.w += 1; },
            "the blinding cells are outside the cube"},
        Bad{[](LigeroParam<Field> &q) { q.ny_dot += 1; },
            "the length of sigma, the rounds and E"}}) {
    LigeroParam<Field> q = p;
    b.change(q);
    EXPECT_DEATH(commit(q), b.message);
  }
#endif
}

// A stream of zero bytes alone whose bound is passed once more than BOUND
// bytes have been read, as a challenge point past its stream budget.
class BoundedZeros : public RandomEngine, public BoundedStream {
 public:
  explicit BoundedZeros(size_t bound) : bound_(bound) {}
  void bytes(uint8_t *buf, size_t n) override {
    read += n;
    for (size_t i = 0; i < n; ++i) buf[i] = 0;
  }
  bool stream_exhausted() const override { return read > bound_; }
  size_t read = 0;

 private:
  size_t bound_;
};

// A stream whose first ZEROS bytes are zero and whose later bytes are
// 1, 2, ...; without a bound.
class ZerosThenCount : public RandomEngine {
 public:
  explicit ZerosThenCount(size_t zeros) : zeros_(zeros) {}
  void bytes(uint8_t *buf, size_t n) override {
    for (size_t i = 0; i < n; ++i)
      buf[i] = read + i < zeros_ ? 0 : uint8_t(1 + (read + i - zeros_) % 251);
    read += n;
  }
  size_t read = 0;

 private:
  size_t zeros_;
};

// The sampler of the evaluation test's first round challenge (K without 1,
// LigeroTranscript::outside_one), on scripted streams.
template <class Env>
void eval_sampler() {
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  using LT = LigeroTranscript<Field>;
  Env env;
  const Field &F = env.f;
  // Every draw excluded (d = 0, the challenge 1), with a bound of four
  // elements: the sampler stops at the read that passes the bound, with the
  // stream exhausted (the prover then aborts and the verifier rejects); one
  // whole field draw per attempt; the value it returns is the excluded 1,
  // no element of its own making.
  // PER is the stream bytes one draw of the zero element reads.
  BoundedZeros probe(SIZE_MAX);
  ASSERT_EQ(probe.elt(F), F.zero());
  const size_t per = probe.read;
  BoundedZeros all(4 * per);
  const Elt last = LT::outside_one(all, F);
  EXPECT_TRUE(all.stream_exhausted());
  EXPECT_EQ(last, F.one());
  EXPECT_EQ(all.read, 5 * per);
  // Three excluded draws, then one that is not: the challenge is one more
  // than the fourth draw, read on the consecutive bytes of the one stream.
  ZerosThenCount z(3 * per), plain(0);
  const Elt x = LT::outside_one(z, F);
  const Elt d = plain.elt(F);
  ASSERT_NE(d, F.zero());
  EXPECT_EQ(x, F.addf(d, F.one()));
  EXPECT_NE(x, F.one());
  EXPECT_EQ(z.read, 3 * per + plain.read);
  // A transcript past its stream budget is such a bounded stream: the
  // restricted draw on it leaves it exhausted, and within the budget
  // nothing is exhausted.
  Case<Env> c(eval_shape());
  Transcript ts((uint8_t *)"bound", 5, c.sigma);
  Elt y;
  LT::gen_eval_first(y, true, ts, F);
  EXPECT_FALSE(ts.exhausted());
  EXPECT_NE(y, F.one());
  ts.write((uint8_t *)"next", 4);
  ts.set_stream_budget(Field::kBytes - 1);
  LT::gen_eval_first(y, true, ts, F);
  EXPECT_TRUE(ts.exhausted());
  EXPECT_TRUE(stream_bound_exhausted(ts));
}

template <class Env>
class LigeroPolynomial : public testing::Test {};
using Envs =
    testing::Types<Gf128, Gf256, P256, Gold2, Gold4, Fq6, Fq11, Fq9, Fq20>;
TYPED_TEST_SUITE(LigeroPolynomial, Envs);

TYPED_TEST(LigeroPolynomial, Layout) { layout<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, Points) { points<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, EncoderPoints) { encoder_points<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, InvertAll) { invert_all<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, TablesFullEncoding) {
  tables_full_encoding<TypeParam>();
}
TYPED_TEST(LigeroPolynomial, EncoderPointsDistinct) {
  encoder_points_distinct<TypeParam>();
}
TYPED_TEST(LigeroPolynomial, Tables) { tables<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, Salts) { salts<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, CommitOrder) { commit_order<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, Complete) { complete<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, SubfieldRows) { subfield_rows<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, Rejections) { rejections<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, MaskRows) { mask_rows<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, EvaluationLayout) { eval_layout<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, EvaluationComplete) {
  eval_complete<TypeParam>();
}
TYPED_TEST(LigeroPolynomial, EvaluationOrder) { eval_order<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, EvaluationRejections) {
  eval_rejections<TypeParam>();
}
TYPED_TEST(LigeroPolynomial, EvaluationMasks) { eval_masks<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, EvaluationFreeRow) { eval_free_row<TypeParam>(); }
TYPED_TEST(LigeroPolynomial, EvaluationSampler) {
  eval_sampler<TypeParam>();
}

// The layouts' two refusals that no shipped system meets, on parameters
// built for the purpose.
//   - A row longer than the field's distinct evaluation points
//     (LigeroParam::points_ok), under Ligero's layout and under the
//     evaluation test's: the prover's check names it and the verifier
//     refuses the parameters before it reads the proof. Fields whose points
//     no layout reaches (the row is below 2^28) only pass; in GF(2^k) the
//     layout itself refuses the first row past the subfield.
//   - The evaluation test's cutoff k + 2s + 1 past the leaves
//     (LigeroParam::check_evaluation), with N >= k, N >= s and N >= t as the
//     layout asks: the parameters' construction names it.
template <class Env>
void layout_refusals() {
  GTEST_FLAG_SET(death_test_style, "threadsafe");
  Env e;
  using Field = typename Env::Field;
  using Param = LigeroParam<Field>;
  const Field &F = e.f;
  const size_t points = F.max_rs_domain();
  LigeroMode ligero{};
  LigeroMode eval{true, LigeroMasking::kPolynomial, 1, 64, 3};
  eval.poly_evaluation = true;
  // Rows within the points: 1023 positions (Ligero), 64 + 384 (evaluation).
  EXPECT_GE(points, size_t{12289});
  const Param ok(300, 0, 4, 12, 1023, ligero), ok_eval(300, 0, 4, 12, 448, eval);
  EXPECT_TRUE(ok.points_ok(F));
  EXPECT_TRUE(ok_eval.points_ok(F));
  ok.check_points(F);
  ok_eval.check_points(F);
  if (points < (size_t{1} << 27)) {
    for (const LigeroMode &mode : {ligero, eval}) {
      // The row of one position more than the field has points.
      const size_t row = points + 1;
      Param bare(typename Param::LayoutOnly{}, 300, 0, 4, 12, mode);
      if (bare.layout(row) == SIZE_MAX) {
        // GF(2^k): the layout's own bound, the subfield's size.
        EXPECT_TRUE(Field::kCharacteristicTwo);
        EXPECT_NE(bare.layout(points - 1), SIZE_MAX);
        continue;
      }
      const Param p(300, 0, 4, 12, row, mode);
      EXPECT_FALSE(p.points_ok(F));
      EXPECT_DEATH(p.check_points(F), "distinct evaluation points");
      // One position fewer is within the points.
      EXPECT_TRUE(Param(300, 0, 4, 12, points, mode).points_ok(F));
      // The verifier refuses the parameters, whatever the proof (run where
      // a proof of the parameters' lengths is small).
      if (points > (size_t{1} << 20)) continue;
      using Verifier = LigeroVerifier<Field, typename Env::Rs>;
      SecureRandomEngine rng;
      Transcript ts((uint8_t *)"test", 4, ProofSeed::draw(rng));
      LigeroCommitment<Field> com;
      LigeroProof<Field> proof(&p);
      const char *why = "";
      EXPECT_FALSE(Verifier::verify(&why, p, com, proof, ts, 0, 0, nullptr,
                                    nullptr, nullptr, e.rs(), F));
      EXPECT_STREQ(why, Param::kPointsError);
    }
  }
  // The cutoff: k = 64, s = 20 gives 105; 104 leaves are too few, 105 are
  // enough.
  LigeroMode wide = eval;
  wide.poly_s = 20;
  const Param fits(300, 0, 4, 12, 64 + 105, wide);
  EXPECT_EQ(fits.block + 2 * fits.mode.poly_s + 1, fits.block_ext);
  Param bare(typename Param::LayoutOnly{}, 300, 0, 4, 12, wide);
  EXPECT_NE(bare.layout(64 + 104), SIZE_MAX);
  EXPECT_DEATH({ const Param p(300, 0, 4, 12, 64 + 104, wide); },
               "the cutoff k \\+ 2s \\+ 1 exceeds the leaves");
}
TYPED_TEST(LigeroPolynomial, LayoutRefusals) { layout_refusals<TypeParam>(); }

// The constraint point's grant (LigeroTranscript::constraint_grant) is the
// sum of the generators' grants on that point, under the published opening
// (alphal, alphaq, uquad), the polynomial test (alphal, alphaq) and the
// evaluation test (gamma, alphal): each is drawn on a fresh transcript
// and the point's grant read back.
template <class Env>
void constraint_grants() {
  Env e;
  using Field = typename Env::Field;
  using Elt = typename Field::Elt;
  using T = LigeroTranscript<Field>;
  const Field &F = e.f;
  SecureRandomEngine rng;
  LigeroMode published{true, LigeroMasking::kSplit, 1};
  LigeroMode poly{true, LigeroMasking::kPolynomial, 1, 64, 3};
  LigeroMode eval = poly;
  eval.poly_evaluation = true;
  struct C {
    LigeroMode mode;
    size_t nq, e;
  };
  for (const C &c : {C{published, 50, 2047}, C{poly, 50, 448}, C{eval, 0, 448}}) {
    const LigeroParam<Field> p(300, c.nq, 4, 12, c.e, c.mode);
    const size_t nl = 7;
    Transcript ts((uint8_t *)"test", 4, ProofSeed::draw(rng));
    std::vector<Elt> gamma(p.ngamma()), alphal(nl), uq(p.nqtriples);
    std::vector<std::array<Elt, 3>> aq(p.nq);
    if (c.mode.evaluation()) T::gen_gamma(gamma.data(), p, ts, F);
    T::gen_alphal(nl, alphal.data(), ts, F);
    if (!c.mode.evaluation()) T::gen_alphaq(aq.data(), p, ts, F);
    if (!c.mode.polynomial()) T::gen_uquad(uq.data(), p, ts, F);
    EXPECT_EQ(ts.point_grant(), T::constraint_grant(p, nl));
    EXPECT_GT(T::constraint_grant(p, nl), 4 * nl * Field::kBytes - 1);
  }
}
TYPED_TEST(LigeroPolynomial, ConstraintGrants) { constraint_grants<TypeParam>(); }

}  // namespace
}  // namespace proofs
