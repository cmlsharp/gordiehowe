// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_OP_TABLE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_OP_TABLE_H_

// The operators of a runtime file's compiled state (state_io.h): each
// distinct OpSpec once, by its kind, name, shape, dependencies and what the
// kind's rebuild reads (OpSpec::rebuild, or else the parameters), rebuilt at
// load through it (linear.h's op_kinds). A term refers to an operator by its
// index in the table.

#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <string>
#include <vector>

#include "gordiehowe/compiler/runtime_file.h"
#include "gordiehowe/compiler/state_io.h"
#include "gordiehowe/linear.h"

namespace proofs::gordiehowe::compiler {

template <class F>
class OpTable {
 public:
  using Spec = std::shared_ptr<const OpSpec<F>>;
  // What a load reads of the nodes an operator depends on: their lengths
  // and their fields' objects.
  struct Nodes {
    std::function<size_t(size_t)> n;
    std::function<const void *(size_t)> field;
  };

  // S's index, adding S (and a batched operator's inner one, first) when
  // new.
  size_t add(const Spec &s) {
    const auto it = index_.find(s.get());
    if (it != index_.end()) return it->second;
    if (s->kind.empty())
      fail("operator '" + s->name + "' has no kind (linear.h's op_kind), so "
           "a runtime file cannot hold it");
    if (s->inner) add(s->inner);
    const size_t i = specs_.size();
    specs_.push_back(s);
    index_.emplace(s.get(), i);
    return i;
  }
  const Spec &at(size_t i) const {
    if (i >= specs_.size()) fail("runtime file: an operator index past its table");
    return specs_[i];
  }

  // Writes the table.
  void save(std::vector<uint8_t> &out) const {
    StateIo<> a(out);
    size_t n = specs_.size();
    a(n);
    for (const auto &s : specs_) {
      std::string kind = s->kind, name = s->name;
      std::vector<uint8_t> rebuild = s->rebuild;
      std::vector<uint8_t> params =
          rebuild.empty() ? s->params : std::vector<uint8_t>();
      size_t rows = s->rows, cols = s->cols;
      std::vector<size_t> deps = s->deps;
      size_t inner = s->inner ? index_.at(s->inner.get()) + 1 : 0;
      a(kind, name, params, rebuild, rows, cols, deps, inner);
    }
  }
  // Reads a table over F, rebuilding each operator.
  void load(const F &f, ByteReader &in, const Nodes &nodes) {
    StateIo<> a(in);
    size_t n = 0;
    a(n);
    specs_.clear();
    index_.clear();
    for (size_t i = 0; i < n && in.ok(); ++i) {
      std::string kind;
      OpRebuild<F> r;
      size_t inner = 0;
      a(kind, r.name, r.params, r.rebuild, r.rows, r.cols, r.deps, inner);
      if (!in.ok()) break;
      r.f = &f;
      if (inner > i) fail("runtime file: an operator's inner operator follows it");
      if (inner != 0) r.inner = specs_[inner - 1];
      for (size_t d : r.deps) {
        r.dep_n.push_back(nodes.n(d));
        r.dep_fields.push_back(nodes.field(d));
      }
      specs_.push_back(rebuild_op(kind, r));
    }
    if (!in.ok()) fail("runtime file: an operator table does not read");
  }

 private:
  std::vector<Spec> specs_;
  std::map<const OpSpec<F> *, size_t> index_;
};

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_OP_TABLE_H_
