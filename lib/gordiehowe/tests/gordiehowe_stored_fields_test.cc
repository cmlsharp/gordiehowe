// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The runtime file's member-count guard: for each stored aggregate, the
// members its field list (state_io.h) names are all of its members except
// a named exclusion list, each excluded member with its reason. A member
// added to a stored struct and left out of its field list fails here.
//
// Not counted: CompiledDomain::Slot (a private member type) and
// run_map::RunMap (no aggregate; it writes its own bytes).
//
// A member is matched by address: a counting visitor collects the address
// of each reference the field list passes, and the aggregate's members come
// from the structured-binding reflection in relation.h (internal::reflect).

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/compiled_domain.h"
#include "gordiehowe/compiler/conv.h"
#include "gordiehowe/compiler/field_skip.h"
#include "gordiehowe/compiler/index_map.h"
#include "gordiehowe/compiler/ligero_choice.h"
#include "gordiehowe/compiler/mac.h"
#include "gordiehowe/compiler/mod.h"
#include "gordiehowe/compiler/op_count_types.h"
#include "gordiehowe/compiler/range.h"
#include "gordiehowe/compiler/state_io.h"
#include "gordiehowe/compiler/tree.h"
#include "gordiehowe/compiler/tree_zk.h"
#include "gordiehowe/domain.h"
#include "gordiehowe/examples/rings/mldsa_ring.h"
#include "gordiehowe/examples/shared/setup.h"
#include "gordiehowe/link.h"
#include "gordiehowe/relation.h"
#include "gordiehowe/system.h"
#include "gtest/gtest.h"
#include "params/param_sets.h"

namespace proofs::gordiehowe {
namespace {

namespace reflect = internal::reflect;

// The addresses of the references a field list passes.
struct Collect {
  std::vector<const void *> at;
  template <class... T>
  void operator()(T &...x) {
    (at.push_back(static_cast<const void *>(std::addressof(x))), ...);
  }
  bool reading() const { return false; }
  compiler::ByteReader *reader() const { return nullptr; }
};

template <class T>
void list_fields(Collect &c, T &x) {
  if constexpr (requires { x.fields(c); })
    x.fields(c);
  else if constexpr (requires { x.fields_io(c); })
    x.fields_io(c);
  else {
    // LigeroMode lives in ::proofs; its field list in compiler.
    using compiler::state_fields;
    state_fields(c, x);
  }
}

// An excluded member's name and the reason the runtime file leaves it out.
using Excluded = std::map<std::string, std::string>;

// The members of the aggregate X, by address and name.
struct Members {
  std::vector<const void *> at;
  std::vector<std::string> names;
  template <class T>
  void add(T &x) {
    static_assert(std::is_aggregate_v<T>, "the guard counts aggregates");
    auto t = reflect::tie(x);
    [&]<size_t... I>(std::index_sequence<I...>) {
      ((at.push_back(static_cast<const void *>(std::addressof(std::get<I>(t)))),
        names.emplace_back(reflect::name<T, I>())),
       ...);
    }(std::make_index_sequence<reflect::count<T>()>{});
  }
};

// The members M the field list's references C leave out are EXCLUDED's; a
// failure, too, a listed reference that is no member or one listed twice.
void expect_listed(const char *type, const Collect &c, const Members &m,
                   const Excluded &excluded) {
  SCOPED_TRACE(type);
  for (const void *p : c.at) {
    EXPECT_NE(std::find(m.at.begin(), m.at.end(), p), m.at.end())
        << "the field list passes a reference that is no member";
    EXPECT_EQ(std::count(c.at.begin(), c.at.end(), p), 1)
        << "the field list passes one member twice";
  }
  std::vector<std::string> left_out;
  for (size_t i = 0; i < m.at.size(); ++i)
    if (std::find(c.at.begin(), c.at.end(), m.at[i]) == c.at.end())
      left_out.push_back(m.names[i]);
  std::vector<std::string> named;
  for (const auto &[name, why] : excluded) {
    EXPECT_FALSE(why.empty()) << name << ": an exclusion names its reason";
    named.push_back(name);
  }
  std::sort(left_out.begin(), left_out.end());
  EXPECT_EQ(left_out, named)
      << "the members the field list leaves out are not the excluded ones";
}
// The same for T's field list and members.
template <class T>
void expect_listed(const char *type, const Excluded &excluded) {
  T x{};
  Collect c;
  list_fields(c, x);
  Members m;
  m.add(x);
  expect_listed(type, c, m, excluded);
}

// T with no excluded member; one with exclusions calls expect_listed.
#define GH_LISTED(...) expect_listed<__VA_ARGS__>(#__VA_ARGS__, Excluded{})

using P = param_sets::V2Params;
using HF = typename P::HashField;
using S = FieldSet<typename P::ProtocolHash, HF>;
using CD =
    compiler::CompiledDomain<HF, LCH14ReedSolomonFactory<HF>, S>;

TEST(StoredFields, System) {
  GH_LISTED(Type);
  GH_LISTED(CoordDegrees);
  // One list names a node's own members and its extras' (node_fields).
  Node node{};
  NodeExtras extras;
  Collect listed;
  node_fields(listed, node, extras);
  Members members;
  members.add(node);
  members.add(extras);
  expect_listed(
      "Node and NodeExtras", listed, members,
      {{"descr", "feeds the system digest alone, which the header holds"},
       {"fobj", "a field object's address; the load sets it from node_field"},
       {"owned_extras", "the extras' block; its members are listed one by one"}});
  expect_listed<CompilePlan::PhaseCharge>(
      "CompilePlan::PhaseCharge",
      {{"fobj", "a field object's address; the load sets it from charge_field"}});
  GH_LISTED(PlanRecords::MacKeys);
  GH_LISTED(PlanRecords::Link::Pratt);
  GH_LISTED(PlanRecords::Link);
  GH_LISTED(PlanRecords::Mac::Group);
  expect_listed<PlanRecords::Mac>(
      "PlanRecords::Mac",
      {{"rows_lhs", "the plan export's, which a loaded system refuses"},
       {"rows_rhs", "the plan export's, which a loaded system refuses"}});
  GH_LISTED(PlanRecords::Mod);
  GH_LISTED(PlanRecords::Excluded);
  GH_LISTED(PlanRecords::Lowered);
  GH_LISTED(PlanRecords::Gadget);
  GH_LISTED(PlanRecords::Selection);
  GH_LISTED(PlanRecords::SampleInBall);
  GH_LISTED(PlanRecords::Permutation);
  GH_LISTED(PlanRecords::FilteredPermutation::Window);
  GH_LISTED(PlanRecords::FilteredPermutation);
  GH_LISTED(PlanRecords::TableSelection::Leaf);
  GH_LISTED(PlanRecords::TableSelection);
  GH_LISTED(PlanRecords::Charge);
  GH_LISTED(PlanRecords::PhaseGrind);
  GH_LISTED(PlanRecords::MemberCheck);
  {
    const std::string why =
        "the exporters' alone (the lowering's expressions); a loaded system "
        "refuses the exports";
    expect_listed<PlanRecords>("PlanRecords", {{"derivations", why},
                                               {"in_lookups", why},
                                               {"mod_equalities", why},
                                               {"mod_rows", why},
                                               {"source_metadata", why},
                                               {"spectral_convs", why}});
  }
  GH_LISTED(internal::RuntimeFields<S>::Ref);
  GH_LISTED(internal::SystemState<S>);
}

TEST(StoredFields, Domain) {
  GH_LISTED(DomainPlan::OpeningRound);
  GH_LISTED(DomainPlan::TreeNode);
  GH_LISTED(DomainPlan::OwnRound);
  GH_LISTED(DomainPlan::Link);
  GH_LISTED(DomainPlan::Challenge);
  GH_LISTED(DomainPlan::MacKey);
  GH_LISTED(DomainPlan::Input);
  GH_LISTED(DomainPlan::Batch);
  GH_LISTED(DomainPlan::StreamPoint);
  GH_LISTED(DomainPlan::BitCheck);
  GH_LISTED(DomainPlan::Placed);
  GH_LISTED(DomainPlan::PredTarget);
  GH_LISTED(DomainPlan::TypeCheck);
  GH_LISTED(DomainPlan::CircuitEntry);
  GH_LISTED(DomainPlan::ViewWord);
  GH_LISTED(DomainPlan);
  GH_LISTED(CD::RangeCheck);
}

TEST(StoredFields, Compiler) {
  GH_LISTED(compiler::LineCertificate);
  GH_LISTED(compiler::LigeroChoice);
  GH_LISTED(compiler::OpCounts);
  GH_LISTED(compiler::PackingTree::Node);
  GH_LISTED(compiler::PackingTree);
  GH_LISTED(compiler::TreeInputs::Composed);
  GH_LISTED(compiler::TreeInputs);
  GH_LISTED(LigeroMode);
  GH_LISTED(compiler::FieldRelation<HF>::Monomial);
  GH_LISTED(compiler::FieldRelation<HF>);
  GH_LISTED(link::Shape);
}

TEST(StoredFields, Recipes) {
  GH_LISTED(compiler::conv_recipes::Product<HF>::Params);
  GH_LISTED(compiler::conv_recipes::Spectra<HF>::Params);
  GH_LISTED(compiler::mac_recipes::ChunkPowers<HF>::Params);
  GH_LISTED(compiler::mac_recipes::CoefficientBits<HF, HF>::Params);
  GH_LISTED(compiler::mac_recipes::OddValue<HF, HF>::Params);
  GH_LISTED(compiler::mac_recipes::TailSums<HF, HF>::Params);
  GH_LISTED(compiler::mac_recipes::TailAccumulators<HF, HF>::Params);
  GH_LISTED(compiler::mac_recipes::TailGroupAccumulators<HF, HF>::Params);
  GH_LISTED(compiler::mod_recipes::Digit<HF>::Params);
  GH_LISTED(compiler::mod_recipes::Quotient<HF>::Params);
  GH_LISTED(compiler::mod_recipes::GroupDigits<HF>::Params);
  GH_LISTED(compiler::range_recipes::Digit<HF>::Params);
  GH_LISTED(compiler::range_recipes::OffsetDigit<HF>::Params);
  GH_LISTED(compiler::range_recipes::Histogram<HF>::Params);
  GH_LISTED(compiler::range_recipes::Alpha<HF>::Params);
  GH_LISTED(compiler::range_recipes::Weights<HF>::Params);
  GH_LISTED(examples::mldsa::ring_recipes::Tr<S>::Params);
  GH_LISTED(examples::mldsa::ring_recipes::Keys<S, 0>::Params);
  GH_LISTED(examples::mldsa::ring_recipes::MuLimbs<HF>::Params);
  GH_LISTED(internal::StatementIntegers<HF, uint64_t>::Params);
  GH_LISTED(internal::StatementElements<HF>::Params);
}

}  // namespace
}  // namespace proofs::gordiehowe
