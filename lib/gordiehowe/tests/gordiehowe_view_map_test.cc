// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The bit view map's runs (view_map.h): predicates in nested loops become
// one run whose operand lanes are those of the loops; a map saves and loads
// to the same bytes; and a load refuses records whose fields break the
// layout or lead a member outside the map's lanes, spaces or tables, at any
// corner of the run's box. The bit phase's tables agree with the map's word
// weights.

#include "gordiehowe/compiler/view_map.h"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <functional>
#include <memory>
#include <random>
#include <string>
#include <utility>
#include <vector>

#include "gf2k/gf2_128.h"
#include "gordiehowe/compiler/test_switches.h"
#include "gordiehowe/threads.h"
#include "gtest/gtest.h"
#include "util/parallel.h"

namespace proofs::gordiehowe {
namespace {

using F = GF2_128<>;
using Map = compiler::BitViewMap<F>;
using Instance = compiler::bit_view_internal::Instance;
using InstanceLeaf = compiler::bit_view_internal::InstanceLeaf;
using compiler::BatchSpace;

// One leaf of N coordinates: those of table SPACE from lane LANE.
struct Leaf {
  size_t space, lane;
};
// The map of one-operand predicates, each one leaf of N coordinates, over
// TABLES tables of LANES lanes.
std::shared_ptr<Map> leaf_map(const F &f, size_t tables, size_t lanes,
                              size_t n, const std::vector<Leaf> &preds) {
  std::vector<BatchSpace> spaces;
  for (size_t t = 0; t < tables; ++t)
    spaces.push_back({BatchSpace::kTable, t, 64 * lanes});
  auto m = std::make_shared<Map>(f, "test", 1, spaces,
                                 std::vector<F::Elt>(16, f.one()));
  for (const Leaf &p : preds) {
    compiler::ViewDag<F> d;
    compiler::ViewDag<F>::Node x;
    x.op = compiler::ViewDag<F>::kLeaf;
    x.n = n;
    for (size_t i = 0; i < n; ++i)
      x.refs.push_back({uint32_t(p.space), 64 * p.lane + i});
    d.nodes.push_back(x);
    d.roots = {0};
    d.bind.resize(1);
    d.bind[0].space = {uint32_t(p.space)};
    d.bind[0].off = {64 * p.lane};
    m->add(d, "p");
  }
  m->finish();
  return m;
}

// Tables i2 = 0 .. 2, in each the lanes 20 - 4 i1 + i0, i1 < 4, i0 < 2: a
// box whose lanes rise along i0 and fall along i1.
constexpr size_t kTables = 3, kLanes = 24;
std::vector<Leaf> loops() {
  std::vector<Leaf> out;
  for (size_t i2 = 0; i2 < 3; ++i2)
    for (size_t i1 = 0; i1 < 4; ++i1) out.push_back({i2, 20 - 4 * i1});
  return out;
}
std::shared_ptr<Map> loop_map(const F &f) {
  return leaf_map(f, kTables, kLanes, 128, loops());
}

std::vector<uint8_t> saved(const Map &m) {
  std::vector<uint8_t> out;
  m.save(out);
  return out;
}

// Whether BYTES load: a map, or a refusal (null or a thrown check).
bool loads(const F &f, const std::vector<uint8_t> &bytes) {
  try {
    compiler::ByteReader r(bytes.data(), bytes.size());
    return Map::load(f, r) != nullptr && r.ok();
  } catch (...) {
    return false;
  }
}

// BYTES with record I of RECS changed by FN: the array in the file is the
// one in memory.
template <class T>
std::vector<uint8_t> tampered(const std::vector<uint8_t> &bytes,
                              const std::vector<T> &recs, size_t i,
                              const std::function<void(T &)> &fn) {
  const auto *rp = reinterpret_cast<const uint8_t *>(recs.data());
  const auto at = std::search(bytes.begin(), bytes.end(), rp,
                              rp + recs.size() * sizeof(T));
  EXPECT_NE(at, bytes.end());
  std::vector<uint8_t> b = bytes;
  const size_t p = size_t(at - bytes.begin()) + i * sizeof(T);
  T x;
  std::memcpy(&x, &b[p], sizeof(T));
  fn(x);
  std::memcpy(&b[p], &x, sizeof(T));
  return b;
}

TEST(GordieHoweViewMap, LoopsAreOneRun) {
  const F f;
  const auto m = loop_map(f);
  ASSERT_EQ(m->instance_records().size(), 1u);
  ASSERT_EQ(m->leaf_records().size(), 1u);
  const Instance &in = m->instance_records()[0];
  // The dimensions in the order of their lane steps.
  EXPECT_EQ(in.count[0], 2u);
  EXPECT_EQ(in.count[1], 4u);
  EXPECT_EQ(in.count[2], 3u);
  EXPECT_EQ(in.members(), 24u);
  EXPECT_EQ(m->leaf_records()[0].base_step[1], -4);
  EXPECT_EQ(m->leaf_records()[0].space_step[1], 1);
  // Each predicate's lanes are its table's.
  std::vector<std::vector<uint64_t>> tables(kTables);
  for (size_t t = 0; t < kTables; ++t)
    for (size_t l = 0; l < kLanes; ++l)
      tables[t].push_back(0x9E3779B97F4A7C15ULL * (t * kLanes + l + 1));
  std::vector<uint64_t> want;
  for (const Leaf &p : loops())
    for (size_t l = 0; l < 2; ++l) want.push_back(tables[p.space][p.lane + l]);
  EXPECT_EQ(m->apply(tables, {}), want);
}

TEST(GordieHoweViewMap, HalfLanesShare) {
  const F f;
  // Predicates of 32 coordinates go two to a lane: a run at shift 0, a run
  // at shift 32 after it, over the same lanes.
  std::vector<Leaf> preds;
  for (size_t i = 0; i < 10; ++i) preds.push_back({0, i});
  const auto m = leaf_map(f, 1, 10, 32, preds);
  ASSERT_EQ(m->instance_records().size(), 2u);
  EXPECT_EQ(m->instance_records()[0].shift, 0u);
  EXPECT_EQ(m->instance_records()[1].shift, 32u);
  std::vector<std::vector<uint64_t>> tables(1);
  for (size_t l = 0; l < 10; ++l)
    tables[0].push_back(0xD1B54A32D192ED03ULL * (l + 1));
  std::vector<uint64_t> want;
  for (size_t i = 0; i < 10; i += 2)
    want.push_back((tables[0][i] & 0xFFFFFFFFu) | (tables[0][i + 1] << 32));
  EXPECT_EQ(m->apply(tables, {}), want);
}

// Two operands of 320 coordinates that route their leaf's lanes through
// sums, rotations by whole words and by other counts, and masks, read again
// after each: the leaf at lane 5 i of the table for predicate i < PREDS, a
// second leaf at lane 5 i of the next table.
std::shared_ptr<Map> routed_map(const F &f, size_t preds) {
  using D = compiler::ViewDag<F>;
  constexpr size_t kL = 5, kN = 64 * kL;
  const auto m = std::make_shared<Map>(
      f, "routed", 2,
      std::vector<BatchSpace>{{BatchSpace::kTable, 0, kN * preds},
                              {BatchSpace::kTable, 1, kN * preds}},
      std::vector<F::Elt>(16, f.one()));
  // Lane l of the result is lane l + BY of the source, rotated by ROT.
  auto rotated = [&](uint32_t kid, size_t by, size_t rot) {
    std::vector<size_t> idx(kN);
    for (size_t l = 0; l < kL; ++l)
      for (size_t z = 0; z < 64; ++z)
        idx[64 * l + z] = 64 * ((l + by) % kL) + (z + rot) % 64;
    D::Node x;
    x.op = D::kGather;
    x.n = kN;
    x.kids = {kid};
    x.idx = IndexArray(std::move(idx));
    return x;
  };
  auto sum = [&](uint32_t a, uint32_t b) {
    D::Node x;
    x.op = D::kAdd;
    x.n = kN;
    x.kids = {a, b};
    return x;
  };
  std::vector<F::Elt> low(kN, f.zero());
  for (size_t i = 0; i < kN; ++i)
    if (i % 64 < 40) low[i] = f.one();
  for (size_t i = 0; i < preds; ++i) {
    D d;
    for (uint32_t s = 0; s < 2; ++s) {
      D::Node x;
      x.op = D::kLeaf;
      x.n = kN;
      for (size_t j = 0; j < kN; ++j) x.refs.push_back({s, kN * i + j});
      d.nodes.push_back(x);
    }
    d.nodes.push_back(rotated(0, 1, 16));   // 2
    d.nodes.push_back(sum(2, 1));           // 3
    d.nodes.push_back(rotated(3, 2, 32));   // 4
    d.nodes.push_back(sum(3, 4));           // 5
    d.nodes.push_back(rotated(5, 3, 13));   // 6
    d.nodes.push_back(sum(6, 0));           // 7
    D::Node x;
    x.op = D::kMask;
    x.n = kN;
    x.kids = {5};
    x.values = std::make_shared<const std::vector<F::Elt>>(low);
    d.nodes.push_back(x);                   // 8
    d.nodes.push_back(sum(8, 7));           // 9
    d.roots = {7, 9};
    d.bind.resize(d.nodes.size());
    for (uint32_t s = 0; s < 2; ++s) {
      d.bind[s].space = {s};
      d.bind[s].off = {kN * i};
    }
    m->add(d, "p");
  }
  m->finish();
  return m;
}

// The bit phase's tables against the word weights: with W_q[b] the claim's
// coefficient on bit b of word q (word_weights at the b-th unit vector),
//   sum_q W_q[b] t_{q,b} = sum_kappa sigma_kappa[b] G_kappa[b]
// for every b, on random words and claims, for the folded templates and for
// the steps, on one thread and on several.
TEST(GordieHoweViewMap, BitPhaseTablesAreTheWordWeights) {
  const F f;
  constexpr size_t kW = 16;
  std::mt19937_64 rng(20261225);
  auto elts = [&](size_t n) {
    std::vector<F::Elt> out(n);
    for (auto &x : out) {
      std::array<uint64_t, F::kBytes / 8> raw;
      for (auto &r : raw) r = rng();
      x = f.of_scalar_field(raw);
    }
    return out;
  };
  std::vector<Leaf> halves;
  for (size_t i = 0; i < 10; ++i) halves.push_back({0, i});
  const std::vector<std::pair<unsigned, std::function<std::shared_ptr<Map>()>>>
      maps = {{1, [&] { return loop_map(f); }},
              {1, [&] { return leaf_map(f, 1, 10, 32, halves); }},
              {2, [&] { return routed_map(f, 1); }},
              {2, [&] { return routed_map(f, 70); }}};
  const auto was = compiler::test_switches().adjoint_path;
  for (size_t i = 0; i < maps.size(); ++i)
    for (auto path :
         {compiler::AdjointPath::kSteps, compiler::AdjointPath::kFolded})
      for (bool threads : {false, true}) {
        compiler::test_switches().adjoint_path = path;
        const auto m = maps[i].second();
        size_t lg = 0;
        while ((size_t(1) << lg) < m->lanes()) ++lg;
        const auto lb = elts(64), s = elts(lg), u = elts(maps[i].first);
        std::vector<uint64_t> host(m->words());
        for (auto &h : host) h = rng() & 0xFFFF;
        std::vector<F::Elt> sigma, g;
        internal::TaskPool pool(3);
        {
          parallel::Scope scope(threads ? &pool : nullptr);
          m->bit_phase_tables(64, lb, s, u, host, sigma, g);
        }
        ASSERT_EQ(sigma.size(), g.size());
        ASSERT_EQ(sigma.size() % kW, 0u);
        for (size_t b = 0; b < kW; ++b) {
          std::vector<F::Elt> unit(kW, f.zero());
          unit[b] = f.one();
          const auto w = m->word_weights(64, lb, s, u, {}, unit);
          F::Elt want = f.zero(), got = f.zero();
          for (size_t q = 0; q < host.size(); ++q)
            if ((host[q] >> b) & 1) f.add(want, w.a[q]);
          for (size_t k = b; k < g.size(); k += kW)
            f.add(got, f.mulf(sigma[k], g[k]));
          EXPECT_EQ(got, want) << "map " << i << ", bit " << b << ", path "
                               << int(path) << ", threads " << threads;
          EXPECT_NE(want, f.zero());
        }
      }
  compiler::test_switches().adjoint_path = was;
}

TEST(GordieHoweViewMap, RunsRoundTrip) {
  const F f;
  const auto m = loop_map(f);
  const auto bytes = saved(*m);
  compiler::ByteReader r(bytes.data(), bytes.size());
  const auto back = Map::load(f, r);
  ASSERT_NE(back, nullptr);
  EXPECT_EQ(saved(*back), bytes);
}

TEST(GordieHoweViewMap, TamperedRunRefused) {
  const F f;
  const auto m = loop_map(f);
  const auto bytes = saved(*m);
  ASSERT_TRUE(loads(f, bytes));
  const auto &recs = m->instance_records();
  auto refused = [&](const std::function<void(Instance &)> &fn) {
    return !loads(f, tampered<Instance>(bytes, recs, 0, fn));
  };
  EXPECT_TRUE(refused([](Instance &x) { x.tmpl = 1u << 30; }));
  EXPECT_TRUE(refused([](Instance &x) { x.leaf += 1; }));
  EXPECT_TRUE(refused([](Instance &x) { x.konst += 1; }));
  EXPECT_TRUE(refused([](Instance &x) { x.shift = 16; }));
  EXPECT_TRUE(refused([](Instance &x) { x.pad[1] = 1; }));
  EXPECT_TRUE(refused([](Instance &x) { x.lane0 += 1; }));
  EXPECT_TRUE(refused([](Instance &x) { x.lane0 = ~uint64_t(0) - 1; }));
  for (size_t d = 0; d < Instance::kDims; ++d) {
    EXPECT_TRUE(refused([&](Instance &x) { x.count[d] = 0; })) << d;
    EXPECT_TRUE(refused([&](Instance &x) { x.count[d] += 1; })) << d;
    EXPECT_TRUE(refused([&](Instance &x) { x.count[d] = 1; })) << d;
    EXPECT_TRUE(refused([&](Instance &x) { x.count[d] = ~0u; })) << d;
    EXPECT_TRUE(refused([&](Instance &x) { x.lane_step[d] += 1; })) << d;
    EXPECT_TRUE(refused([&](Instance &x) { x.lane_step[d] = ~0u; })) << d;
  }
  // A truncation anywhere.
  for (size_t n = 0; n < bytes.size(); n += 1 + bytes.size() / 64)
    EXPECT_FALSE(loads(f, std::vector<uint8_t>(bytes.begin(),
                                               bytes.begin() + long(n))));
}

// A loaded map holds each template's one form, those bytes the built map's
// (save, load); its load expands the IR again and refuses a stored form
// that differs from it, here one changed within every range check
// (stored_forms_check), which a load without the check accepts.
TEST(GordieHoweViewMap, StoredFormIsTheExpansion) {
  using Template = compiler::bit_view_internal::Template;
  using Block = compiler::bit_view_internal::Block;
  using Step = compiler::bit_view_internal::Step;
  auto &sw = compiler::test_switches();
  const bool was = sw.stored_forms_check;
  sw.stored_forms_check = true;
  const F f;
  const auto m = loop_map(f);
  const auto bytes = saved(*m);
  compiler::ByteReader r(bytes.data(), bytes.size());
  const auto back = Map::load(f, r);
  ASSERT_NE(back, nullptr);
  ASSERT_EQ(back->templates(), m->templates());
  const Template &built = m->template_record(0);
  const Template &held = back->template_record(0);
  ASSERT_EQ(built.form, Template::kBoth);
  ASSERT_NE(held.form, Template::kBoth);
  const bool fold = held.form == Template::kFolded;
  EXPECT_EQ(held.blocks.size(), built.blocks.size());
  EXPECT_EQ(held.steps.size(), fold ? 0u : built.steps.size());
  EXPECT_EQ(held.fold.size(), fold ? built.fold.size() : 0u);
  ASSERT_FALSE(built.blocks.empty());
  // A block's chunks, one fewer.
  const uint8_t cm = built.blocks[0].chunk_mask;
  ASSERT_NE(cm & (cm - 1), 0) << int(cm);
  const auto planted = tampered<Block>(bytes, built.blocks, 0, [](Block &b) {
    b.chunk_mask &= uint8_t(b.chunk_mask - 1);
  });
  EXPECT_FALSE(loads(f, planted));
  if (!fold) {
    ASSERT_FALSE(built.steps.empty());
    EXPECT_FALSE(loads(f, tampered<Step>(bytes, built.steps, 0, [](Step &s) {
      s.shift = uint8_t((s.shift + 1) % Map::kChunks);
    })));
  }
  sw.stored_forms_check = false;
  EXPECT_TRUE(loads(f, planted));
  sw.stored_forms_check = was;
}

TEST(GordieHoweViewMap, LeafPastItsTableRefusedAtEveryCorner) {
  const F f;
  const auto m = loop_map(f);
  const auto bytes = saved(*m);
  const Instance in = m->instance_records()[0];
  const InstanceLeaf leaf = m->leaf_records()[0];
  auto refused = [&](const std::function<void(InstanceLeaf &)> &fn) {
    return !loads(f,
                  tampered<InstanceLeaf>(bytes, m->leaf_records(), 0, fn));
  };
  EXPECT_FALSE(refused([](InstanceLeaf &) {}));
  // Lanes 8 .. 21 of 24: two lanes up and eight down stay in the tables.
  EXPECT_FALSE(refused([](InstanceLeaf &x) { x.base += 2; }));
  EXPECT_TRUE(refused([](InstanceLeaf &x) { x.base += 3; }));
  EXPECT_FALSE(refused([](InstanceLeaf &x) { x.base -= 8; }));
  EXPECT_TRUE(refused([](InstanceLeaf &x) { x.base -= 9; }));
  // The table each dimension moves is one of the spaces.
  EXPECT_TRUE(refused([](InstanceLeaf &x) { x.space = 1; }));
  EXPECT_TRUE(refused([](InstanceLeaf &x) { x.space = ~0u; }));
  for (size_t d = 0; d + 1 < Instance::kDims; ++d) {
    EXPECT_TRUE(refused([&](InstanceLeaf &x) { x.space_step[d] += 2; })) << d;
    EXPECT_TRUE(refused([&](InstanceLeaf &x) { x.space_step[d] = INT32_MIN; }))
        << d;
  }
  for (size_t d = 0; d < Instance::kDims; ++d) {
    EXPECT_TRUE(refused([&](InstanceLeaf &x) { x.base_step[d] = INT32_MIN; }))
        << d;
    EXPECT_TRUE(refused([&](InstanceLeaf &x) { x.base_step[d] = INT32_MAX; }))
        << d;
  }
  // Steps of opposite signs along two dimensions whose first and last
  // members both stay in the table, and whose other two corners do not.
  size_t e = 0;
  for (size_t d = 1; d < Instance::kDims; ++d)
    if (in.count[d] > 1 && leaf.space_step[d - 1] == 0) e = d;
  ASSERT_NE(e, 0u);
  EXPECT_TRUE(refused([&](InstanceLeaf &x) {
    x.base = 11;
    x.base_step[0] = 30;
    x.base_step[e] = -30 * int32_t(in.count[0] - 1) / int32_t(in.count[e] - 1);
  }));
}

}  // namespace
}  // namespace proofs::gordiehowe
