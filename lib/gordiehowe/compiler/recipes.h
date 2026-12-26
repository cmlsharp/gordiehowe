// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_RECIPES_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_RECIPES_H_

// Generators as data. A recipe is an object of a registered kind that holds
// what a node's closures are built from (an affine expression, a wiring,
// an expression, a lowering's parameters) and builds them (gen). Every
// declaration that a runtime file must rebuild makes its generator through
// its recipe, so the compile and the load run the same construction: the
// compile builds the recipe from its arguments, the load reads it from the
// file (load_recipe).
//
// A recipe writes its fields through RecipeIo, a StateIo (state_io.h) over
// its field's elements that also writes affine expressions, expressions,
// operators (by index into the file's operator table of the recipe's field
// object, RecipeTables) and handles. The kind's tag is its C++ type's name:
// a runtime file is read by the build of the compiler that wrote it (the
// header's compiler digest).

#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <tuple>
#include <typeinfo>
#include <utility>
#include <variant>
#include <vector>

#include "gordiehowe/compiler/index_map.h"
#include "gordiehowe/compiler/op_table.h"
#include "gordiehowe/compiler/runtime_file.h"
#include "gordiehowe/compiler/state_io.h"
#include "gordiehowe/core.h"
#include "gordiehowe/expr.h"
#include "gordiehowe/linear.h"

namespace proofs::gordiehowe {

// The generator of a node of field F, as a domain declares it: closures
// over the run's values (ValueReader) and the field's elements, which the
// system wraps for its field set. RECIPE, when set, built them.
template <class F>
struct NodeGen {
  using Elts = std::vector<typename F::Elt>;
  std::function<Elts(const ValueReader &)> eval;
  // A challenge's sampler: its stream, and the values of earlier phases.
  std::function<Elts(RandomEngine &, const ValueReader &)> sample;
  std::function<long(const Elts &)> accepts;
  std::function<long(const std::vector<uint8_t> &)> accepts_bytes;
  // A bit view's value: its packed bits (bit i % 64 of word i / 64), which
  // the run keeps as the node's sole value (PackedBitsMap::hold_sole).
  std::function<std::vector<uint64_t>(const ValueReader &)> bits;
  std::shared_ptr<const RecipeBase> recipe;
};

namespace compiler {

// What a recipe's generator reads besides its fields: the system's nodes
// (the fields of other nodes, the graph a bit program compiles over) and
// the node's own id. NODES, when set, are the nodes in place of the
// graph's (a loaded domain's, which has no graph).
struct RecipeEnv {
  const Graph *graph = nullptr;
  size_t id = SIZE_MAX;
  const NodeList *nodes = nullptr;
  // The field object of node X.
  template <class G>
  const G &field(size_t x) const {
    const NodeList &N = nodes != nullptr ? *nodes : graph->nodes;
    return *static_cast<const G *>(N.at(x).fobj);
  }
  // The field object of the field set's field K (its first value's, public
  // or committed).
  template <class G>
  const G &field_of(size_t k) const {
    const NodeList &N = nodes != nullptr ? *nodes : graph->nodes;
    for (const Node &n : N)
      if (n.field == k && n.fobj != nullptr)
        return *static_cast<const G *>(n.fobj);
    throw RuntimeFileError("runtime file: a recipe reads field " +
                           std::to_string(k) + ", which holds no value");
  }
  // The field object of domain K (its first value's).
  template <class G>
  const G &domain_field(long k) const {
    const NodeList &N = nodes != nullptr ? *nodes : graph->nodes;
    for (const Node &n : N)
      if (n.domain == k && n.fobj != nullptr)
        return *static_cast<const G *>(n.fobj);
    throw RuntimeFileError("runtime file: a check reads domain " +
                           std::to_string(k) + ", which holds no value");
  }
};

// The operator tables of a runtime file's recipes, one per field object.
class RecipeTables {
 public:
  template <class F>
  OpTable<F> &ops(const F &f) {
    auto &p = tables_[&f];
    if (!p) p = std::make_shared<OpTable<F>>();
    return *std::static_pointer_cast<OpTable<F>>(p);
  }
  bool has(const void *f) const { return tables_.count(f) != 0; }
  // Loading: the field object of node X, and node X's length.
  std::function<const void *(size_t)> node_field;
  std::function<size_t(size_t)> node_n;

 private:
  std::map<const void *, std::shared_ptr<void>> tables_;
};

// The bits of a Bit value stored as words (Domain::word_bits), as the
// declaration computes them: elements, bytes (0 or 1), packed 64 to a word,
// or packed in place (a bit program's, kept in the run's packed bits).
template <class F>
using WordSource =
    std::variant<std::function<std::vector<typename F::Elt>(const ValueReader &)>,
                 std::function<std::vector<uint8_t>(const ValueReader &)>,
                 std::function<std::vector<uint64_t>(const ValueReader &)>,
                 std::function<const std::vector<uint64_t> &(const ValueReader &)>>;

// A recipe over field F: its field object and its generator.
template <class F>
struct GenRecipe : RecipeBase {
  const F *f = nullptr;
  virtual NodeGen<F> gen(const RecipeEnv &env) const = 0;
  // The bits it computes when its value is stored as words.
  virtual WordSource<F> word_source(const RecipeEnv &env) const {
    return gen(env).eval;
  }
};
// The recipe R as its closures share it.
template <class R>
std::shared_ptr<const R> recipe_self(const R &r) {
  return std::static_pointer_cast<const R>(r.shared_from_this());
}

template <class F>
class RecipeIo;
template <class F>
using RecipeLoader = std::shared_ptr<const GenRecipe<F>> (*)(
    const F &f, ByteReader &in, RecipeTables &t);
template <class F>
std::map<std::string, RecipeLoader<F>> &recipe_loaders() {
  static std::map<std::string, RecipeLoader<F>> m;
  return m;
}

// A recipe kind R over F (CRTP), of the interface BASE (a GenRecipe<F>):
// R lists its fields in `template <class A> void io(A &a)` (A a
// RecipeIo<F>) and builds its closures. Writing one registers its loader.
template <class F, class R, class Base = GenRecipe<F>>
struct RecipeKind : Base {
  static std::string kind_tag() { return typeid(R).name(); }
  std::string tag() const override {
    (void)registered;
    return kind_tag();
  }
  void save(std::vector<uint8_t> &out, RecipeTables &t) const override {
    (void)registered;
    RecipeIo<F> a(out, t, *this->f);
    const_cast<R &>(static_cast<const R &>(*this)).io(a);
  }
  static std::shared_ptr<const GenRecipe<F>> load(const F &f, ByteReader &in,
                                                  RecipeTables &t) {
    auto r = std::make_shared<R>();
    r->f = &f;
    RecipeIo<F> a(in, t, f);
    r->io(a);
    if (!in.ok()) return nullptr;
    return r;
  }
  static const bool registered;
};
template <class F, class R, class Base>
const bool RecipeKind<F, R, Base>::registered =
    (recipe_loaders<F>().emplace(RecipeKind<F, R, Base>::kind_tag(),
                                 &RecipeKind<F, R, Base>::load),
     true);

// A check of bytes (a statement member's codec, relation.h's In::check)
// as data: its kind's parameters, from which it builds the predicate. It
// holds no field of its own (an element check finds its domain's through
// the environment), so any statement codec recipe holds it.
struct BytesCheck : std::enable_shared_from_this<BytesCheck> {
  virtual ~BytesCheck() = default;
  virtual std::string tag() const = 0;
  virtual void save(std::vector<uint8_t> &out) const = 0;
  virtual std::function<bool(const std::vector<uint8_t> &)> pred(
      const RecipeEnv &env) const = 0;
};
using BytesCheckLoader = std::shared_ptr<const BytesCheck> (*)(ByteReader &);
inline std::map<std::string, BytesCheckLoader> &bytes_check_loaders() {
  static std::map<std::string, BytesCheckLoader> m;
  return m;
}
// A check kind R (CRTP): R lists its fields in `template <class A> void
// io(A &a)` (A a StateIo). Writing one registers its loader.
template <class R>
struct BytesCheckKind : BytesCheck {
  static std::string kind_tag() { return typeid(R).name(); }
  std::string tag() const override {
    (void)registered;
    return kind_tag();
  }
  void save(std::vector<uint8_t> &out) const override {
    (void)registered;
    StateIo<> a(out);
    const_cast<R &>(static_cast<const R &>(*this)).io(a);
  }
  static std::shared_ptr<const BytesCheck> load(ByteReader &in) {
    auto r = std::make_shared<R>();
    StateIo<> a(in);
    r->io(a);
    if (!in.ok()) return nullptr;
    return r;
  }
  static const bool registered;
};
template <class R>
const bool BytesCheckKind<R>::registered =
    (bytes_check_loaders().emplace(BytesCheckKind<R>::kind_tag(),
                                   &BytesCheckKind<R>::load),
     true);
// A check as bytes (its tag, then its fields), and back.
inline std::vector<uint8_t> save_bytes_check(const BytesCheck &c) {
  std::vector<uint8_t> out;
  put_str(out, c.tag());
  c.save(out);
  return out;
}
inline std::shared_ptr<const BytesCheck> load_bytes_check(
    const std::vector<uint8_t> &b) {
  ByteReader in(b);
  const std::string tag = in.str();
  const auto &m = bytes_check_loaders();
  const auto it = m.find(tag);
  if (!in.ok() || it == m.end())
    throw RuntimeFileError("runtime file: a statement check of kind '" + tag +
                           "', which this binary does not hold");
  auto r = it->second(in);
  if (r == nullptr || !in.done())
    throw RuntimeFileError("runtime file: a statement check of kind '" + tag +
                           "' does not read");
  return r;
}

// A recipe from its bytes (tag, then fields), over the field object F.
template <class F>
std::shared_ptr<const GenRecipe<F>> load_recipe(const F &f, ByteReader &in,
                                                RecipeTables &t) {
  const size_t n = in.var_count(1);
  const uint8_t *p = in.bytes(n);
  if (p == nullptr)
    throw RuntimeFileError("runtime file: a generator's kind does not read");
  const std::string tag(reinterpret_cast<const char *>(p), n);
  const auto &m = recipe_loaders<F>();
  const auto it = m.find(tag);
  if (it == m.end())
    throw RuntimeFileError("runtime file: a generator of kind '" + tag +
                           "', which this binary does not hold");
  std::shared_ptr<const GenRecipe<F>> r;
  try {
    r = it->second(f, in, t);
  } catch (const CompileError &e) {
    throw RuntimeFileError(std::string("runtime file: a generator of kind '") +
                           tag + "' does not read: " + e.what());
  }
  if (r == nullptr || !in.ok())
    throw RuntimeFileError("runtime file: a generator of kind '" + tag +
                           "' does not read");
  return r;
}
// Writes recipe R: its tag, then its fields.
inline void save_recipe(std::vector<uint8_t> &out, const RecipeBase &r,
                        RecipeTables &t) {
  const std::string tag = r.tag();
  put_var(out, tag.size());
  out.insert(out.end(), tag.begin(), tag.end());
  r.save(out, t);
}

// A StateIo over F's elements that also reads and writes affine
// expressions, expressions, operators and handles of F.
template <class F>
class RecipeIo : public StateIo<typename F::Elt> {
 public:
  using Elt = typename F::Elt;
  using Base = StateIo<Elt>;
  RecipeIo(std::vector<uint8_t> &out, RecipeTables &t, const F &f)
      : Base(out), t_(&t), f_(&f) {}
  RecipeIo(ByteReader &in, RecipeTables &t, const F &f)
      : Base(in), t_(&t), f_(&f) {}
  const F &field() const { return *f_; }
  RecipeTables &tables() const { return *t_; }
  using Base::io;
  template <class... T>
  void operator()(T &...x) {
    (io(x), ...);
  }
  // A type listing its fields reads them through this RecipeIo; others
  // are StateIo's (another field's element is its bytes).
  template <class T>
  void io(T &x) {
    if constexpr (requires { x.fields(*this); })
      x.fields(*this);
    else
      Base::io(x);
  }

  // An operator of F, by its index in the field object's table.
  void op(std::shared_ptr<const OpSpec<F>> &s) {
    size_t i = this->reading() ? 0 : t_->ops(*f_).add(s);
    this->io(i);
    if (this->reading() && this->ok()) s = t_->ops(*f_).at(i);
  }
  void io(Lin<F> &e) {
    this->io(e.n);
    this->io(e.shape);
    size_t nt = e.terms.size();
    this->io(nt);
    if (this->reading()) {
      e.f = f_;
      e.g = nullptr;
      e.terms.assign(this->ok() ? nt : 0, Term<F>{});
    }
    for (auto &t : e.terms) {
      this->io(t.scale);
      size_t nc = t.chain.size();
      this->io(nc);
      if (this->reading()) t.chain.assign(this->ok() ? nc : 0, nullptr);
      for (auto &c : t.chain) op(c);
      this->io(t.node);
      this->io(t.in_n);
    }
  }
  // An expression DAG: its nodes in post-order, each naming its kids by
  // their earlier positions.
  void io(ExprPtr<F> &e) {
    if (!this->reading()) {
      std::vector<const ExprNode<F> *> order;
      std::map<const ExprNode<F> *, size_t> at;
      std::vector<std::pair<const ExprNode<F> *, size_t>> st{{e.get(), 0}};
      while (!st.empty()) {
        auto &[x, k] = st.back();
        if (at.count(x) != 0) {
          st.pop_back();
          continue;
        }
        if (k < x->kids.size()) {
          const ExprNode<F> *c = x->kids[k++].get();
          if (at.count(c) == 0) st.push_back({c, 0});
          continue;
        }
        at.emplace(x, order.size());
        order.push_back(x);
        st.pop_back();
      }
      size_t n = order.size();
      this->io(n);
      for (const ExprNode<F> *x : order) {
        ExprNode<F> &y = const_cast<ExprNode<F> &>(*x);
        std::vector<size_t> kids;
        for (const auto &c : y.kids) kids.push_back(at.at(c.get()));
        node_fields(y, kids);
      }
      return;
    }
    size_t n = 0;
    this->io(n);
    if (!this->ok() || n == 0) {
      e = nullptr;
      return;
    }
    std::vector<std::shared_ptr<ExprNode<F>>> made;
    for (size_t i = 0; i < n && this->ok(); ++i) {
      auto y = std::make_shared<ExprNode<F>>();
      std::vector<size_t> kids;
      node_fields(*y, kids);
      if (!this->ok()) break;
      y->f = f_;
      for (size_t k : kids) {
        if (k >= i) fail("runtime file: an expression's kid follows it");
        y->kids.push_back(made[k]);
      }
      made.push_back(std::move(y));
    }
    if (!this->ok() || made.size() != n) {
      e = nullptr;
      return;
    }
    e = made.back();
  }
  // A handle of field G on a node (its id, length and shape); a load takes
  // the node's field object from the file's nodes.
  template <class G, class T, class P>
  void io(Ref<G, T, P> &r) {
    size_t id = r.id, n = r.n;
    std::vector<size_t> shape = r.shape;
    this->io(id);
    this->io(n);
    this->io(shape);
    if (this->reading() && this->ok())
      r = Ref<G, T, P>(id, n, static_cast<const G *>(t_->node_field(id)),
                       nullptr, std::move(shape));
  }
  // An expression in depends_on, of this field.
  template <class T>
  void io(ExprDep<F, T> &d) {
    io(d.node);
    if (!this->reading()) return;
    d.f = f_;
    if (d.node != nullptr) keep_views(d.node);
  }
  template <class... R>
  void io(std::tuple<R...> &t) {
    std::apply([&](auto &...x) { (io(x), ...); }, t);
  }
  template <class T, class Al>
  void io(std::vector<T, Al> &v) {
    if constexpr (std::is_same_v<T, Lin<F>> || std::is_same_v<T, ExprPtr<F>> ||
                  std::is_same_v<T, std::shared_ptr<const OpSpec<F>>>) {
      size_t n = v.size();
      this->io(n);
      if (this->reading()) v.assign(this->ok() ? n : 0, T{});
      for (auto &x : v) {
        if constexpr (std::is_same_v<T, std::shared_ptr<const OpSpec<F>>>)
          op(x);
        else
          io(x);
      }
    } else if constexpr (std::is_same_v<T, uint8_t> || std::is_same_v<T, bool> ||
                         std::is_arithmetic_v<T>) {
      Base::io(v);
    } else {
      size_t n = v.size();
      this->io(n);
      if (this->reading()) v.assign(this->ok() ? n : 0, T{});
      for (auto &x : v) io(x);
    }
  }
  template <class A, class B>
  void io(std::pair<A, B> &p) {
    io(p.first);
    io(p.second);
  }
  template <class T>
  void io(std::optional<T> &o) {
    bool has = o.has_value();
    this->io(has);
    if (this->reading()) {
      if (has)
        o.emplace();
      else
        o.reset();
    }
    if (o) io(*o);
  }
  // A nested recipe of this field.
  void recipe(std::shared_ptr<const GenRecipe<F>> &r) {
    if (!this->reading()) {
      save_recipe(*this->writer(), *r, *t_);
    } else if (this->ok()) {
      r = load_recipe<F>(*f_, *this->reader(), *t_);
    }
  }
  // Elements of another field G.
  template <class G>
  void elts(std::vector<typename G::Elt> &v) {
    size_t n = v.size();
    this->io(n);
    if (this->reading()) v.assign(this->ok() ? n : 0, typename G::Elt{});
    for (auto &x : v) this->raw(x);
  }

 private:
  // A view's indices, held as an axis when they are one run.
  static ViewIndex view_index(const IndexMap &m) {
    ViewIndex v;
    m.each([&](size_t, uint32_t e, size_t n, int32_t step) {
      if (n == m.size() && step >= 0) {
        v.axes.push_back(AxisMap{n, size_t(step), {}});
        v.first = e;
        return;
      }
      v.list.reserve(m.size());
      for (size_t k = 0; k < n; ++k)
        v.list.push_back(size_t(int64_t(e) + int64_t(k) * step));
    });
    return v;
  }
  void node_fields(ExprNode<F> &y, std::vector<size_t> &kids) {
    (*this)(y.op, y.n, y.shape, kids, y.lin, y.c, y.w, y.imm, y.value);
    IndexMap m;
    if (!this->reading())
      m = IndexMap::of(std::vector<uint32_t>(y.idx.begin(), y.idx.end()));
    this->io(m);
    if (this->reading()) y.idx = IndexArray::loaded(view_index(m));
    bool has_apply = y.apply != nullptr;
    this->io(has_apply);
    if (has_apply) op(y.apply);
    bool has_pin = y.conv_pin != nullptr;
    this->io(has_pin);
    if (has_pin) {
      ConvRealization r = y.conv_pin ? *y.conv_pin : ConvRealization::kAuto;
      this->io(r);
      if (this->reading()) y.conv_pin = std::make_shared<ConvRealization>(r);
    }
    (*this)(y.bit, y.logic, y.structured, y.structured_op, y.label,
            y.cdigest, y.has_cdigest, y.consecutive);
  }
  RecipeTables *t_;
  const F *f_;
};

// A lowering's closure as data: kind K's parameters, from which
// K::make(params, env) builds the closure the declaration wraps. A
// declaration (Domain's priv and pub forms) that receives one makes its
// generator through a recipe that holds the parameters and the handles it
// reads. K::Params lists its fields (StateIo's fields or state_fields).
template <class K>
struct RecipeFn {
  using Kind = K;
  typename K::Params p;
};
template <class K>
RecipeFn<K> recipe_fn(typename K::Params p) {
  return RecipeFn<K>{std::move(p)};
}
// A closure that is a function FN with no state (a host function, a
// captureless lambda converted to a pointer): its kind names it, so the
// binary that loads the runtime file has it (a public computation's,
// codec's or statement check's registry entry is the function itself).
template <auto Fn>
struct Function {
  struct Params {
    template <class A>
    void fields(A &) {}
  };
  static auto make(const Params &) { return Fn; }
  template <class F>
  static auto make(const Params &, const F &) {
    return Fn;
  }
  template <class F>
  static auto make(const Params &, const F &, const RecipeEnv &) {
    return Fn;
  }
};
template <auto Fn>
RecipeFn<Function<Fn>> function() {
  return {};
}
template <class Fn>
struct IsRecipeFn : std::false_type {};
template <class K>
struct IsRecipeFn<RecipeFn<K>> : std::true_type {};

}  // namespace compiler
}  // namespace proofs::gordiehowe

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_RECIPES_H_
