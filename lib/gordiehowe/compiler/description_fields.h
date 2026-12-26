// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: the emitter's decision for every field of the Lean description
// records (description_schema.h), and the lint that holds the written text
// against it.
//
// A field Lean gives no default is written in every literal of its record.
// A field Lean defaults is on the list below with its rule: written always,
// never, or under the stated condition. description_table_errors() fails on
// a defaulted field with no rule and on a rule for a field that is not a
// defaulted one, so a new field needs a decision here; description_errors()
// reads a generated module's record literals and fails on a literal that
// is no record's: one missing a field written always, one with a field of
// no record, or one with a field never written.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DESCRIPTION_FIELDS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DESCRIPTION_FIELDS_H_

#include <algorithm>
#include <cstddef>
#include <map>
#include <set>
#include <string>
#include <utility>
#include <vector>

#include "gordiehowe/compiler/description_schema.h"

namespace proofs::gordiehowe::compiler {

// When the emitter writes a field that keeps its Lean default.
struct DefaultedField {
  enum Rule { kAlways, kNever, kWhen };
  const char *field;  // `Record.field`
  Rule rule;
  const char *when;   // the condition (kWhen), or why (kAlways, kNever)
};

// The fields that keep a default, each with its rule (program_printer.h).
inline const std::vector<DefaultedField> &defaulted_fields() {
  using D = DefaultedField;
  static const std::vector<DefaultedField> kFields = {
      {"Value.phase", D::kWhen, "the value is fixed in a challenge phase (phase >= 1)"},
      {"Value.node", D::kWhen, "the value is a committed cell (priv, bits, padCopy)"},
      {"Value.typeSource", D::kWhen,
       "a cell or late value of type bit or subfield: the node or the predicate enforcing it"},
      {"Value.reads", D::kWhen, "a late value, also when it reads nothing"},
      {"Value.realization", D::kWhen, "a late value: its pad's space"},
      {"Value.degree", D::kWhen, "a public expression with a nonempty challenge degree"},
      {"Value.bound", D::kWhen, "a public value that declares a statement bound"},
      {"Value.field", D::kWhen, "a value of a field no domain commits, after `domain := 0`"},
      {"LookupRealization.digitValues", D::kAlways, "also the empty list"},
      {"LookupRealization.second", D::kAlways, "also the empty list"},
      {"ModRealization.lhsLo", D::kWhen, "every form but the field form (the four together)"},
      {"ModRealization.lhsHi", D::kWhen, "every form but the field form (the four together)"},
      {"ModRealization.rhsLo", D::kWhen, "every form but the field form (the four together)"},
      {"ModRealization.rhsHi", D::kWhen, "every form but the field form (the four together)"},
      {"ModRealization.quotientLo", D::kAlways, "also 0"},
      {"ModRealization.qmax", D::kAlways, "also 0"},
      {"ModRealization.quotient", D::kAlways, "also none"},
      {"ModRealization.digits", D::kAlways, "also the empty list"},
      {"ModRealization.radix", D::kAlways, "also 0"},
      {"ModRealization.ranges", D::kAlways, "also the empty list"},
      {"ModRealization.grouped", D::kAlways, "also none"},
      {"ModRealization.target", D::kWhen, "the field and integer forms"},
      {"ModRealization.span", D::kWhen, "the integer form"},
      {"Message.codec", D::kNever, "no message has a codec"},
      {"Message.field", D::kWhen, "a message of a field no domain commits, after `domain := 0`"},
      {"SpectralConv.committed", D::kWhen, "the convolution has a committed row"},
      {"SpectralConv.squares", D::kWhen, "the direct form"},
      {"EvalNums.w", D::kAlways, "also 0"},
      {"EvalNums.nb", D::kAlways, "also 0"},
      {"RealizedProgram.phaseGrinds", D::kWhen, "a program with a ground phase"},
  };
  return kFields;
}

namespace description_internal {

struct Field {
  std::string name;
  bool defaulted = false;
};

// The schema's records, each with its fields in order.
inline const std::map<std::string, std::vector<Field>> &records() {
  static const std::map<std::string, std::vector<Field>> kRecords = [] {
    std::map<std::string, std::vector<Field>> out;
    const std::string text = kDescriptionSchema;
    for (size_t at = 0; at < text.size();) {
      const size_t end = std::min(text.find('\n', at), text.size());
      const std::string line = text.substr(at, end - at);
      at = end + 1;
      const size_t dot = line.find('.');
      if (dot == std::string::npos) continue;
      const size_t eq = line.find(" := ");
      out[line.substr(0, dot)].push_back(
          {line.substr(dot + 1, (eq == std::string::npos ? line.size() : eq) - dot - 1),
           eq != std::string::npos});
    }
    return out;
  }();
  return kRecords;
}

inline const DefaultedField *rule_of(const std::string &field) {
  for (const DefaultedField &d : defaulted_fields())
    if (field == d.field) return &d;
  return nullptr;
}

}  // namespace description_internal

// The list's disagreements with the schema: a defaulted field with no rule,
// and a rule for a field the schema does not default.
inline std::vector<std::string> description_table_errors() {
  std::vector<std::string> errors;
  std::set<std::string> defaulted;
  for (const auto &[record, fields] : description_internal::records())
    for (const auto &f : fields) {
      if (!f.defaulted) continue;
      defaulted.insert(record + "." + f.name);
      if (!description_internal::rule_of(record + "." + f.name))
        errors.push_back(record + "." + f.name + " keeps a default and has no printing rule");
    }
  std::set<std::string> seen;
  for (const DefaultedField &d : defaulted_fields()) {
    if (!defaulted.count(d.field))
      errors.push_back(std::string(d.field) + " has a rule and is no defaulted field");
    if (!seen.insert(d.field).second) errors.push_back(std::string(d.field) + " has two rules");
  }
  return errors;
}

// Whether a literal with the field names FIELDS is a literal of the schema's
// record RECORD under the rules: no other field, every field without a
// default, every defaulted field written always, no field never written.
inline bool description_literal_of(const std::string &record,
                                   const std::vector<std::string> &fields) {
  const auto &all = description_internal::records();
  const auto it = all.find(record);
  if (it == all.end()) return false;
  std::set<std::string> have(fields.begin(), fields.end());
  if (have.size() != fields.size()) return false;
  size_t known = 0;
  for (const auto &f : it->second) {
    const DefaultedField *rule =
        f.defaulted ? description_internal::rule_of(record + "." + f.name) : nullptr;
    const bool always = !f.defaulted || (rule && rule->rule == DefaultedField::kAlways);
    const bool never = rule && rule->rule == DefaultedField::kNever;
    const bool has = have.count(f.name) != 0;
    if ((always && !has) || (never && has)) return false;
    known += has ? 1 : 0;
  }
  return known == have.size();
}

// The record literals (`{ field := .., .. }`) of the generated module TEXT
// that are no record's (description_literal_of), each as its field names.
// Comments and strings are skipped.
inline std::vector<std::string> description_errors(const std::string &text) {
  std::vector<std::string> errors;
  struct Frame {
    std::vector<std::string> fields;
    size_t inner = 0;
    bool expect = true;
  };
  std::vector<Frame> stack;
  auto is_id = [](char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
           c == '_';
  };
  auto at = [&](size_t i, const char *s) { return text.compare(i, std::char_traits<char>::length(s), s) == 0; };
  for (size_t i = 0; i < text.size(); ++i) {
    const char c = text[i];
    if (at(i, "/-")) {
      const size_t end = text.find("-/", i + 2);
      if (end == std::string::npos) break;
      i = end + 1;
      continue;
    }
    if (at(i, "--")) {
      const size_t end = text.find('\n', i);
      if (end == std::string::npos) break;
      i = end;
      continue;
    }
    if (c == '"') {
      for (++i; i < text.size() && text[i] != '"'; ++i)
        if (text[i] == '\\') ++i;
      if (!stack.empty()) stack.back().expect = false;
      continue;
    }
    if (c == '{') {
      if (!stack.empty()) stack.back().expect = false;
      stack.push_back({});
      continue;
    }
    if (stack.empty()) continue;
    Frame &f = stack.back();
    if (c == '}') {
      if (!f.fields.empty()) {
        bool ok = false;
        for (const auto &[record, unused] : description_internal::records())
          ok = ok || description_literal_of(record, f.fields);
        if (!ok) {
          std::string names;
          for (const std::string &n : f.fields) names += (names.empty() ? "" : ", ") + n;
          errors.push_back("a literal of no description record: { " + names + " }");
        }
      }
      stack.pop_back();
      continue;
    }
    if (c == '(' || c == '[' || at(i, "\xe2\x9f\xa8")) {
      ++f.inner;
    } else if (c == ')' || c == ']' || at(i, "\xe2\x9f\xa9")) {
      if (f.inner) --f.inner;
    } else if (c == ',' && f.inner == 0) {
      f.expect = true;
      continue;
    }
    if (c == ' ' || c == '\n') continue;
    if (f.expect && f.inner == 0 && is_id(c)) {
      size_t j = i;
      while (j < text.size() && is_id(text[j])) ++j;
      if (at(j, " :=")) f.fields.push_back(text.substr(i, j - i));
      i = j - 1;
    }
    f.expect = false;
  }
  return errors;
}

}  // namespace proofs::gordiehowe::compiler

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_COMPILER_DESCRIPTION_FIELDS_H_
