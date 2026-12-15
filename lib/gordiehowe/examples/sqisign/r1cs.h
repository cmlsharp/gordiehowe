// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// GordieHowe: quadratic constraints modulo the SQIsign prime
// p = 3 2^324 - 1 (and over the integers) on the host, free of the proof
// system's headers: the constraints' shape (Tape), an honest assignment
// (Values), the builder that records both from one straight-line program,
// and the plan that batches the constraints for the emulated-arithmetic
// gadget (emulated.h), with the integer bounds its soundness rests on.
//
// Variables. A wire is an integer written in L digits of w bits (Radix; 24
// digits of 14 bits by default), so an integer in [0, 2^(w L)); an honest
// wire holds a canonical residue below p (or the nonnegative slack of an
// integer constraint). A bit is 0 or 1. Every variable is the value at
// X = 2^w of a polynomial with small coefficients: the wire's digits, the
// bit itself. A public wire is a wire that both parties compute from the
// statement; it is not committed.
// A linear combination (Lc) is a sum of terms c X^s v with small integer
// coefficients c, shifts s and variables v (the constant 1 among them).
//
// Constraints. Each is
//     sum_t A_t B_t = C  (mod p)        (assert_mod), or
//     sum_t A_t B_t = C  over Z         (assert_int),
// for linear combinations A_t, B_t, C. A third form ties a wire's digits to
// w L bits (tie_bits).
//
// The plan. Constraints of one kind are packed in groups. In a group, with
// multipliers lambda_j (integers in base 2^w, the same for every
// group) and D_j(X) = sum_t A_t(X) B_t(X) - C(X) as
// polynomials in the digits, the gadget proves the polynomial identity
//     sum_j lambda_j(X) D_j(X) - (Q(X) - M(X)) P(X) = (X - 2^w) (K(X) - S(X))
// with P(X) = c X^d - 1 for c 2^(w d) = 3 2^324 (so P(2^w) = p; 12 X^23 - 1
// at w = 14), a committed quotient Q and
// carries K (none of Q, M for integer groups), by evaluating it at a
// challenge. GroupClass::bound is the largest absolute value a coefficient
// of the difference of the two sides can take given the range checks; the
// plan is refused unless that bound is below the Goldilocks prime, so that
// an identity that holds modulo that prime holds over Z, where X = 2^w
// gives
//     sum_j lambda_j e_j = (Q - M) p,   e_j = sum_t A_t B_t - C in Z.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_R1CS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_R1CS_H_

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include <openssl/bn.h>

#include "gordiehowe/examples/sqisign/sqisign_host.h"

namespace proofs::gordiehowe::examples::sqisign::r1cs {

// The digits of a wire: L digits of w bits with w L >= 326 and w L <= 384,
// and P(X) = p_top X^p_degree - 1 with p_top 2^(w p_degree) = 3 2^324.
struct Radix {
  unsigned w = 14;
  size_t L = 24;
  uint64_t p_top = 12;
  size_t p_degree = 23;
  uint64_t base() const { return uint64_t{1} << w; }
  size_t bits() const { return w * L; }
  bool operator==(const Radix &) const = default;
  // The radix of digit width W, which divides 324 = 2^2 3^4 up to the
  // factor p_top: 12, 14, 16 and 18 are the ones of use.
  static Radix of(unsigned w) {
    if (w < 8 || w > 20)
      throw std::logic_error("r1cs: a digit width outside [8, 20]");
    Radix r;
    r.w = w;
    r.L = (326 + w - 1) / w;
    r.p_degree = 324 / w;
    r.p_top = uint64_t{3} << (324 - w * r.p_degree);
    return r;
  }
};
// Pack each multiplier injectively below 2^324 < p. Each word has
// at most floor(324 / (words w)) base-2^w digits. Split a digit at
// bit 32 if necessary so both halves can be checked for canonicality.
struct Multiplier {
  struct Part {
    unsigned bit, width, digit, shift;
  };
  size_t words, per_word;
  std::vector<Part> parts;
  size_t digits() const { return words * per_word; }

  Multiplier(const Radix &rx, size_t count) : words(count) {
    if (rx.w < 8 || rx.w > 20 || (words != 3 && words != 4))
      throw std::logic_error("r1cs: wrong multiplier size or radix");
    const unsigned limit = std::min<size_t>(8, 324 / (words * rx.w));
    const unsigned bits = (64 + limit - 1) / limit;
    per_word = (64 + bits - 1) / bits;
    if (bits > rx.w || digits() * rx.w > 324)
      throw std::logic_error("r1cs: multiplier outside its range");
    for (unsigned i = 0; i < 64;) {
      const unsigned n = std::min(bits - i % bits, 32 - i % 32);
      parts.push_back({i, n, i / bits, i % bits});
      i += n;
    }
  }
};

// The Goldilocks prime 2^64 - 2^32 + 1, the characteristic of the
// emulating field.
inline constexpr unsigned __int128 kGoldilocks =
    (static_cast<unsigned __int128>(1) << 64) - (uint64_t{1} << 32) + 1;

// ----------------------------------------------------- linear combinations --

// A variable: the constant 1, wire INDEX, bit INDEX or public wire INDEX.
enum class Kind : uint32_t { kOne = 0, kWire = 1, kBit = 2, kPub = 3 };
struct Var {
  uint32_t code = 0;  // kind in the low two bits
  Var() = default;
  Var(Kind k, uint32_t index) : code(uint32_t(k) | index << 2) {}
  Kind kind() const { return Kind(code & 3); }
  uint32_t index() const { return code >> 2; }
  bool operator==(const Var &) const = default;
};
struct Term {
  Var v;
  int32_t coeff = 0;
  uint32_t shift = 0;
  bool operator==(const Term &) const = default;
};

// sum of coeff X^shift v, the terms sorted by (variable, shift) without
// repeats or zero coefficients.
class Lc {
 public:
  Lc() = default;
  Lc(Var v, int32_t coeff = 1, uint32_t shift = 0) {
    if (coeff != 0) t_.push_back({v, coeff, shift});
  }
  static Lc constant(int32_t c) { return Lc(Var(Kind::kOne, 0), c); }
  const std::vector<Term> &terms() const { return t_; }
  bool empty() const { return t_.empty(); }
  size_t size() const { return t_.size(); }
  // The variable of a combination that is one variable with coefficient 1
  // and no shift.
  bool is_var() const {
    return t_.size() == 1 && t_[0].coeff == 1 && t_[0].shift == 0;
  }

  Lc operator+(const Lc &o) const { return merged(o, 1); }
  Lc operator-(const Lc &o) const { return merged(o, -1); }
  Lc operator-() const { return *this * -1; }
  Lc operator*(int32_t k) const {
    Lc r;
    if (k == 0) return r;
    r.t_ = t_;
    for (Term &x : r.t_) x.coeff = checked(int64_t(x.coeff) * k);
    return r;
  }
  // X^S times the combination.
  Lc shifted(uint32_t s) const {
    Lc r = *this;
    for (Term &x : r.t_) x.shift += s;
    return r;
  }
  // The sum of the coefficients' absolute values.
  uint64_t mass() const {
    uint64_t m = 0;
    for (const Term &x : t_) m += uint64_t(x.coeff < 0 ? -int64_t(x.coeff) : x.coeff);
    return m;
  }
  bool operator==(const Lc &) const = default;

 private:
  static int32_t checked(int64_t c) {
    if (c > INT32_MAX || c < -INT32_MAX)
      throw std::logic_error("r1cs: a coefficient beyond 32 bits");
    return int32_t(c);
  }
  static bool before(const Term &a, const Term &b) {
    return a.v.code != b.v.code ? a.v.code < b.v.code : a.shift < b.shift;
  }
  Lc merged(const Lc &o, int32_t sign) const {
    Lc r;
    r.t_.reserve(t_.size() + o.t_.size());
    size_t i = 0, j = 0;
    while (i < t_.size() || j < o.t_.size()) {
      if (j == o.t_.size() || (i < t_.size() && before(t_[i], o.t_[j]))) {
        r.t_.push_back(t_[i++]);
      } else if (i == t_.size() || before(o.t_[j], t_[i])) {
        Term x = o.t_[j++];
        x.coeff = checked(int64_t(x.coeff) * sign);
        r.t_.push_back(x);
      } else {
        Term x = t_[i++];
        x.coeff = checked(int64_t(x.coeff) + int64_t(o.t_[j++].coeff) * sign);
        if (x.coeff != 0) r.t_.push_back(x);
      }
    }
    return r;
  }
  std::vector<Term> t_;
};

// ----------------------------------------------------------------- tapes --

struct Prod {
  Lc a, b;
};
struct Constraint {
  std::vector<Prod> prods;
  Lc out;
  bool integer = false;
};
// The digits of WIRE are the w L bits from FIRST_BIT on, least significant
// first.
struct BitTie {
  uint32_t wire = 0, first_bit = 0;
};
struct Tape {
  Radix radix;
  size_t wires = 0, bits = 0, pubs = 0;
  std::vector<Constraint> cons;
  std::vector<BitTie> ties;
  // Matrix entries, halves and comparison slacks in the Euclidean
  // chains. Native proves a shorter range for these wires.
  std::vector<uint32_t> scalar_wires;
};
// An assignment: each wire's digits and each bit.
struct Values {
  std::vector<uint32_t> digits;  // [wires][L]
  std::vector<uint8_t> bits;
  std::vector<uint32_t> pub_digits;  // [pubs][L]
};

// The integer of a wire's digits as limbs (at most 384 bits).
inline Limbs limbs_of_digits(const Radix &r, const uint32_t *d) {
  Limbs x{};
  for (size_t i = 0; i < r.L; ++i) {
    const size_t at = r.w * i;
    x[at / 64] |= uint64_t(d[i]) << (at % 64);
    if (at % 64 + r.w > 64 && at / 64 + 1 < kLimbs)
      x[at / 64 + 1] |= uint64_t(d[i]) >> (64 - at % 64);
  }
  return x;
}
// Digit I of the integer X.
inline uint32_t digit_of_limbs(const Radix &r, const Limbs &x, size_t i) {
  const size_t at = r.w * i;
  uint64_t v = x[at / 64] >> (at % 64);
  if (at % 64 + r.w > 64 && at / 64 + 1 < kLimbs)
    v |= x[at / 64 + 1] << (64 - at % 64);
  return uint32_t(v & (r.base() - 1));
}

// ---------------------------------------------------------------- builder --

// Records a straight-line program's variables and constraints, and with
// WITNESS its honest assignment. The program must not branch on values, so
// that the tape of a run without values is the tape of every run.
class Builder {
 public:
  // PUBLICS without WITNESS: only the public wires receive values.
  explicit Builder(bool witness, Radix radix = Radix(), bool record = true,
                   bool publics = false)
      : witness_(witness), record_(record), publics_(publics || witness) {
    tape_.radix = radix;
  }
  bool publics() const { return publics_; }
  const Radix &radix() const { return tape_.radix; }
  bool witness() const { return witness_; }
  const Tape &tape() const { return tape_; }
  const Values &values() const { return values_; }
  Tape take_tape() { return std::move(tape_); }

  static Lc one() { return Lc::constant(1); }

  // A new wire holding the integer X (below 2^(w L); read only with a
  // witness).
  Lc wire_raw(const Limbs &x) {
    const uint32_t w = uint32_t(tape_.wires++);
    if (witness_) {
      const Radix &r = tape_.radix;
      for (size_t i = 0; i < r.L; ++i)
        values_.digits.push_back(digit_of_limbs(r, x, i));
      if (!(limbs_of_digits(r, &values_.digits[size_t(w) * r.L]) == x))
        throw std::logic_error("r1cs: a wire beyond its digits");
    }
    return Lc(Var(Kind::kWire, w));
  }
  Lc scalar_wire(const Limbs &x) {
    if (record_) tape_.scalar_wires.push_back(uint32_t(tape_.wires));
    return wire_raw(x);
  }
  // A new public wire holding the canonical representative of X (read
  // with publics()).
  Lc pub(const Fp &x) {
    const uint32_t w = uint32_t(tape_.pubs++);
    if (publics_) {
      const Limbs c = fp::canonical(x);
      for (size_t i = 0; i < tape_.radix.L; ++i)
        values_.pub_digits.push_back(digit_of_limbs(tape_.radix, c, i));
    }
    return Lc(Var(Kind::kPub, w));
  }
  // A new wire holding the canonical representative of X.
  Lc wire(const Fp &x) {
    return wire_raw(witness_ ? fp::canonical(x) : Limbs{});
  }
  Lc bit(bool x) {
    const uint32_t b = uint32_t(tape_.bits++);
    if (witness_) values_.bits.push_back(x ? 1 : 0);
    return Lc(Var(Kind::kBit, b));
  }
  // N new bits; the index of the first.
  uint32_t bits(const std::vector<bool> &x, size_t n) {
    const uint32_t first = uint32_t(tape_.bits);
    for (size_t i = 0; i < n; ++i) bit(witness_ ? bool(x.at(i)) : false);
    return first;
  }
  static Lc bit_at(uint32_t index) { return Lc(Var(Kind::kBit, index)); }

  void assert_mod(std::vector<Prod> prods, Lc out) {
    add(std::move(prods), std::move(out), false);
  }
  void assert_int(std::vector<Prod> prods, Lc out) {
    add(std::move(prods), std::move(out), true);
  }
  void tie_bits(const Lc &wire, uint32_t first_bit) {
    if (!wire.is_var() || wire.terms()[0].v.kind() != Kind::kWire)
      throw std::logic_error("r1cs: tie_bits of a combination");
    if (record_)
      tape_.ties.push_back({wire.terms()[0].v.index(), first_bit});
  }

  // The value of A modulo p (with a witness).
  Fp value(const Lc &a) const {
    Fp acc{};
    for (const Term &t : a.terms()) {
      Fp v;
      switch (t.v.kind()) {
        case Kind::kOne:
          v = fp::one();
          break;
        case Kind::kWire:
          v = fp_of_digits(&values_.digits.at(size_t(t.v.index()) *
                                              tape_.radix.L));
          break;
        case Kind::kPub:
          v = fp_of_digits(&values_.pub_digits.at(size_t(t.v.index()) *
                                                  tape_.radix.L));
          break;
        default:
          v = values_.bits.at(t.v.index()) ? fp::one() : Fp{};
      }
      if (t.shift != 0) v = fp::mul(v, shift_power(t.shift));
      const Fp c = fp::small(uint64_t(t.coeff < 0 ? -int64_t(t.coeff) : t.coeff));
      v = fp::mul(v, c);
      acc = t.coeff < 0 ? fp::sub(acc, v) : fp::add(acc, v);
    }
    return acc;
  }
  // The integer of wire W.
  Limbs raw(const Lc &w) const {
    return limbs_of_digits(
        tape_.radix, &values_.digits.at(size_t(w.terms().at(0).v.index()) *
                                        tape_.radix.L));
  }
  bool bit_value(const Lc &b) const {
    return values_.bits.at(b.terms().at(0).v.index()) != 0;
  }
  // The first constraint an assignment failed (modulo p; integer
  // constraints are checked modulo p as well), or -1.
  long first_failure() const { return failed_; }

 private:
  Fp fp_of_digits(const uint32_t *d) const {
    // x may be noncanonical, but x < R = 2^384. Multiplication by
    // R^2 mod p therefore has input product below R p and its Montgomery
    // reduction needs only the final subtraction in mont_mul.
    return Fp{fp::mont_mul(limbs_of_digits(tape_.radix, d), fp::r2().v)};
  }
  Fp shift_power(uint32_t s) const {
    Fp r = fp::one();
    const Fp b = fp::small(tape_.radix.base());
    for (uint32_t i = 0; i < s; ++i) r = fp::mul(r, b);
    return r;
  }
  void add(std::vector<Prod> prods, Lc out, bool integer) {
    if (witness_ && failed_ < 0) {
      Fp acc{};
      for (const Prod &p : prods)
        acc = fp::add(acc, fp::mul(value(p.a), value(p.b)));
      if (!(acc == value(out))) failed_ = long(count_);
    }
    ++count_;
    if (record_)
      tape_.cons.push_back({std::move(prods), std::move(out), integer});
  }

  bool witness_, record_, publics_;
  Tape tape_;
  Values values_;
  size_t count_ = 0;
  long failed_ = -1;
};

// ------------------------------------------------------------------- plan --

using Wide = __int128;

// The coefficientwise bound of a polynomial with integer coefficients:
// position i holds a bound on |coefficient i|.
using BoundPoly = std::vector<unsigned __int128>;

inline void bp_add(BoundPoly &a, const BoundPoly &b, unsigned __int128 k = 1) {
  if (a.size() < b.size()) a.resize(b.size(), 0);
  for (size_t i = 0; i < b.size(); ++i) a[i] += k * b[i];
}
inline BoundPoly bp_mul(const BoundPoly &a, const BoundPoly &b) {
  if (a.empty() || b.empty()) return {};
  BoundPoly r(a.size() + b.size() - 1, 0);
  for (size_t i = 0; i < a.size(); ++i)
    for (size_t j = 0; j < b.size(); ++j) r[i + j] += a[i] * b[j];
  return r;
}
inline unsigned __int128 bp_max(const BoundPoly &a) {
  unsigned __int128 m = 0;
  for (auto x : a) m = std::max(m, x);
  return m;
}
// The bound of a combination from the variables' ranges: a wire's digits
// are below 2^w, a bit and the constant are at most 1.
inline BoundPoly bound_of(const Radix &rx, const Lc &a) {
  BoundPoly r;
  for (const Term &t : a.terms()) {
    const unsigned __int128 c =
        (unsigned __int128)(t.coeff < 0 ? -int64_t(t.coeff) : t.coeff);
    const bool wide =
        t.v.kind() == Kind::kWire || t.v.kind() == Kind::kPub;
    const size_t n = wide ? rx.L : 1;
    const unsigned __int128 d = wide ? rx.base() - 1 : 1;
    if (r.size() < t.shift + n) r.resize(t.shift + n, 0);
    for (size_t i = 0; i < n; ++i) r[t.shift + i] += c * d;
  }
  return r;
}
inline BoundPoly bound_of(const Radix &rx, const Constraint &c) {
  BoundPoly r = bound_of(rx, c.out);
  for (const Prod &p : c.prods)
    bp_add(r, bp_mul(bound_of(rx, p.a), bound_of(rx, p.b)));
  return r;
}

// One kind of group (modulo p, or over Z): GROUPS groups of N constraint
// slots and S product slots.
struct GroupClass {
  bool integer = false;
  size_t groups = 0, N = 0, S = 0;
  // Per product slot [groups][S]: the nodes of its two sides and the
  // multiplier: constraint slot j, or N + j for a product that enters with
  // a minus sign. An unused slot multiplies the zero node.
  std::vector<uint32_t> prod_a, prod_b, prod_mult;
  // Per constraint slot [groups][N]: the node of C and its multiplier
  // (j or N + j), and the constraint's index on the tape (or ~0).
  std::vector<uint32_t> out_node, out_mult, con;
  // The quotient's digits (0 for integer groups) and its offset M's digits;
  // the carries' count, and their bound: |K_i| <= carry_bound.
  size_t nq = 0, nk = 0;
  std::vector<uint64_t> m_digits;
  uint64_t carry_bound = 0;
  // The shifted carries K + carry_bound are range-checked into [0, N) for
  // some N with 2 carry_bound < N <= carry_max (a MaxBound): the largest
  // carry_max for which the identity's two sides stay below the Goldilocks
  // prime, so that the compiler may pick one-sided digits whose top lies
  // above 2 carry_bound.
  uint64_t carry_max = 0;
  // The largest coefficient bound of the identity's left side.
  unsigned __int128 bound = 0;
  // The degree bound of the identity in X.
  size_t degree = 0;
};

struct PlanOptions {
  size_t N = 64;      // constraint slots per group
  size_t S = 160;     // product slots per group
};

// The batching of a tape's constraints (file comment).
struct Plan {
  Multiplier multiplier;
  Plan(const Radix &rx, size_t words) : multiplier(rx, words) {}
  // The nodes: distinct combinations up to sign, node 0 the empty one.
  // A node that is one variable is read from the variables' evaluations.
  std::vector<Lc> nodes;
  GroupClass cls[2];  // modulo p, over Z
  // The largest shift of a term.
  size_t max_shift = 0;
  // A bound on the degree in X of every identity as the gadget writes it
  // (a product of two combinations, each of degree at most L - 1 plus the
  // largest shift, times a multiplier), and one more: what the compiler
  // charges the evaluation challenge.
  size_t challenge_degree(const Radix &rx) const {
    return 2 * (rx.L - 1 + max_shift) + multiplier.digits() + 2;
  }

  static Plan make(const Tape &tape, const PlanOptions &o, size_t words) {
    Plan plan(tape.radix, words);
    const Radix rx = tape.radix;
    const uint64_t kBase = rx.base();
    const unsigned kDigitBits = rx.w;
    const uint64_t kPTop = rx.p_top;
    const size_t kPDegree = rx.p_degree;
    std::map<std::string, uint32_t> ids;
    plan.nodes.push_back(Lc());
    ids[key(Lc())] = 0;
    // The node of A up to sign: NEG is set when the node is -A.
    auto node = [&](const Lc &a, bool &neg) {
      neg = !a.empty() && a.terms()[0].coeff < 0;
      const Lc c = neg ? -a : a;
      const std::string k = key(c);
      auto it = ids.find(k);
      if (it != ids.end()) return it->second;
      const uint32_t id = uint32_t(plan.nodes.size());
      plan.nodes.push_back(c);
      ids.emplace(k, id);
      for (const Term &t : c.terms())
        plan.max_shift = std::max<size_t>(plan.max_shift, t.shift);
      return id;
    };
    const auto &m = plan.multiplier;
    BoundPoly lambda(m.digits(), 0);
    for (size_t i = 0; i < m.words; ++i)
      for (const auto &part : m.parts)
        lambda[i * m.per_word + part.digit] +=
            ((uint64_t{1} << part.width) - 1) << part.shift;
    // What a group may hold: the bound of sum_j lambda_j D_j, with the
    // quotient's and the carries' parts, stays below the cap.
    const unsigned __int128 cap = (unsigned __int128)1 << 62;
    for (int k = 0; k < 2; ++k) {
      GroupClass &g = plan.cls[k];
      g.integer = k == 1;
      g.N = o.N;
      g.S = o.S;
      BoundPoly cur;       // bound of sum_j D_j in the open group
      size_t used_n = 0, used_s = 0;
      bool open = false;
      // The bound of the values sum_j |lambda_j| |e_j| over the groups, as
      // a number of bits (for the quotient's size).
      std::vector<BoundPoly> group_bounds;
      auto close = [&] {
        if (!open) return;
        group_bounds.push_back(bp_mul(lambda, cur));
        cur.clear();
        used_n = used_s = 0;
        open = false;
      };
      auto start = [&] {
        ++g.groups;
        g.prod_a.resize(g.groups * g.S, 0);
        g.prod_b.resize(g.groups * g.S, 0);
        g.prod_mult.resize(g.groups * g.S, 0);
        g.out_node.resize(g.groups * g.N, 0);
        g.out_mult.resize(g.groups * g.N, 0);
        g.con.resize(g.groups * g.N, ~uint32_t{0});
        open = true;
      };
      for (size_t ci = 0; ci < tape.cons.size(); ++ci) {
        const Constraint &c = tape.cons[ci];
        if (c.integer != g.integer) continue;
        if (c.prods.size() > g.S)
          throw std::logic_error("r1cs: a constraint with too many products");
        const BoundPoly b = bound_of(rx, c);
        for (;;) {
          if (!open) start();
          BoundPoly next = cur;
          bp_add(next, b);
          const bool fits = used_n < g.N && used_s + c.prods.size() <= g.S &&
                            bp_max(bp_mul(lambda, next)) < cap;
          if (fits) {
            cur = std::move(next);
            break;
          }
          if (used_n == 0)
            throw std::logic_error("r1cs: a constraint beyond the bound");
          close();
        }
        const size_t gi = g.groups - 1;
        bool neg = false;
        for (const Prod &p : c.prods) {
          bool na = false, nb = false;
          const size_t at = gi * g.S + used_s++;
          g.prod_a[at] = node(p.a, na);
          g.prod_b[at] = node(p.b, nb);
          g.prod_mult[at] = uint32_t(used_n + (na != nb ? g.N : 0));
        }
        const size_t at = gi * g.N + used_n;
        g.out_node[at] = node(c.out, neg);
        g.out_mult[at] = uint32_t(used_n + (neg ? g.N : 0));
        g.con[at] = uint32_t(ci);
        ++used_n;
      }
      close();
      if (g.groups == 0) continue;
      // The quotient: |sum_j lambda_j e_j| <= E, the largest group's bound
      // at X = 2^w, so |Q| <= E / p and Q + M in [0, 2 M], M = floor(E / p)
      // + 1. Its digits: those of 2 M.
      unsigned __int128 dmax = 0;
      size_t degree = 0;
      BN_CTX *ctx = BN_CTX_new();
      BIGNUM *emax = BN_new(), *e = BN_new(), *t = BN_new(), *base = BN_new();
      BN_zero(emax);
      BN_set_word(base, kBase);
      for (const BoundPoly &gb : group_bounds) {
        dmax = std::max(dmax, bp_max(gb));
        degree = std::max(degree, gb.size() - 1);
        BN_zero(e);
        for (size_t i = gb.size(); i-- > 0;) {
          BN_mul(e, e, base, ctx);
          BN_set_word(t, uint64_t(gb[i]));  // below 2^61
          BN_add(e, e, t);
        }
        if (BN_cmp(e, emax) > 0) BN_copy(emax, e);
      }
      unsigned __int128 qpart = 0;
      if (!g.integer) {
        BIGNUM *p = bn_p(), *m = BN_new(), *two_m = BN_new();
        BN_div(m, nullptr, emax, p, ctx);
        BN_add_word(m, 1);
        BN_lshift1(two_m, m);
        g.nq = (size_t(BN_num_bits(two_m)) + kDigitBits - 1) / kDigitBits;
        g.m_digits = bn_digits(m, g.nq, rx.w);
        // (Q(X) - M(X)) P(X): coefficients of Q - M within (-2^w, 2^w).
        qpart = (kPTop + 1) * (kBase - 1);
        degree = std::max(degree, g.nq - 1 + kPDegree);
        BN_free(p);
        BN_free(m);
        BN_free(two_m);
      }
      BN_free(emax);
      BN_free(e);
      BN_free(t);
      BN_free(base);
      BN_CTX_free(ctx);
      // The carries: with T(X) the left side, T = (X - B) K and
      // K_i = -(T_0 + T_1 B + ... + T_i B^i) / B^(i+1), so
      // |K_i| <= max|T| / (B - 1).
      const unsigned __int128 tmax = dmax + qpart;
      const unsigned __int128 kb = tmax / (kBase - 1) + 1;
      g.carry_bound = uint64_t(kb);
      g.nk = degree;  // K has degree one less than T
      g.degree = degree;
      // Both sides' coefficients: |T_i| <= tmax, and those of
      // (X - B)(K' - S) with S = kb are at most (B + 1) max |K' - kb|. The
      // honest K' lie in [0, 2 kb]; the range check admits K' below some
      // N <= carry_max, so |K' - kb| <= max(kb, carry_max - 1 - kb). The
      // room R = (p - 1 - tmax) / (B + 1) is the largest |K' - kb| that
      // keeps the bound below p, and carry_max = kb + R + 1 (at most 2^62,
      // which no table reaches).
      if (tmax >= kGoldilocks)
        throw std::logic_error("r1cs: a group's bound reaches the field");
      const unsigned __int128 room = (kGoldilocks - 1 - tmax) / (kBase + 1);
      if (room < kb)
        throw std::logic_error("r1cs: a group's bound reaches the field");
      const unsigned __int128 cap = static_cast<unsigned __int128>(1) << 62;
      const unsigned __int128 cmax = std::min(kb + room + 1, cap);
      g.carry_max = uint64_t(cmax);
      const unsigned __int128 dev = std::max(kb, cmax - 1 - kb);
      g.bound = tmax + (kBase + 1) * dev;
      if (g.bound >= kGoldilocks)
        throw std::logic_error("r1cs: a group's bound reaches the field");
    }
    return plan;
  }

  // p as a BIGNUM (the caller frees it).
  static BIGNUM *bn_p() {
    BIGNUM *p = BN_new();
    BN_set_word(p, 3);
    BN_lshift(p, p, 324);
    BN_sub_word(p, 1);
    return p;
  }
  // The N digits of W bits of X >= 0, least significant first.
  static std::vector<uint64_t> bn_digits(const BIGNUM *x, size_t n,
                                         unsigned w) {
    if (BN_is_negative(x) || size_t(BN_num_bits(x)) > n * w)
      throw std::logic_error("r1cs: an integer beyond its digits");
    std::vector<uint8_t> le((n * w + 7) / 8 + 8, 0);
    BN_bn2lebinpad(x, le.data(), int(le.size()));
    std::vector<uint64_t> d(n);
    for (size_t i = 0; i < n; ++i) {
      uint64_t v = 0;
      for (size_t k = 0; k < w; ++k) {
        const size_t at = i * w + k;
        v |= uint64_t((le[at / 8] >> (at % 8)) & 1) << k;
      }
      d[i] = v;
    }
    return d;
  }

 private:
  static std::string key(const Lc &a) {
    std::string k;
    k.resize(a.size() * sizeof(Term));
    if (!a.empty()) std::memcpy(k.data(), a.terms().data(), k.size());
    return k;
  }
};

// The coefficients of a combination under an assignment, as integers:
// position i of the polynomial in X.
inline void lc_coefficients(const Radix &rx, const Lc &a, const Values &v,
                            int64_t *out, size_t n) {
  std::fill(out, out + n, 0);
  for (const Term &t : a.terms()) {
    switch (t.v.kind()) {
      case Kind::kOne:
        out[t.shift] += t.coeff;
        break;
      case Kind::kBit:
        out[t.shift] += int64_t(t.coeff) * v.bits[t.v.index()];
        break;
      default: {
        const uint32_t *d = t.v.kind() == Kind::kPub
                                ? &v.pub_digits[size_t(t.v.index()) * rx.L]
                                : &v.digits[size_t(t.v.index()) * rx.L];
        for (size_t i = 0; i < rx.L; ++i)
          out[t.shift + i] += int64_t(t.coeff) * d[i];
      }
    }
  }
}

// The honest quotient digits ([groups][nq], Q + M) and shifted carries
// ([groups][nk], K + carry_bound) of the groups of class G under the
// assignment V and the multipliers' digits LAMBDA ([N][multiplier.digits()]).
// When a group's sum is not a multiple of p (not zero, for integer
// groups), the assignment does not satisfy the constraints: STRICT throws,
// and otherwise the group receives values in range that fail its identity
// (a prover that cheats on purpose, as the negative tests do).
inline void late_advice(const Tape &tape, const Plan &plan,
                        const GroupClass &g, const Values &v,
                        const std::vector<uint64_t> &lambda,
                        std::vector<uint64_t> &q_out,
                        std::vector<uint64_t> &k_out, bool strict = true) {
  const Radix rx = tape.radix;
  const uint64_t kBase = rx.base();
  const uint64_t kPTop = rx.p_top;
  const size_t kPDegree = rx.p_degree;
  const size_t width = rx.L + plan.max_shift;
  const size_t dlen = 2 * width - 1;
  const size_t tlen = g.degree + 1;
  q_out.assign(g.groups * g.nq, 0);
  k_out.assign(g.groups * g.nk, 0);
  std::vector<int64_t> a(width), b(width), co(width);
  std::vector<Wide> d(dlen), tot(tlen);
  BN_CTX *ctx = BN_CTX_new();
  BIGNUM *p = Plan::bn_p(), *sum = BN_new(), *q = BN_new(), *rem = BN_new();
  BIGNUM *m = BN_new(), *base = BN_new(), *word = BN_new();
  BN_set_word(base, kBase);
  for (size_t gi = 0; gi < g.groups; ++gi) {
    std::fill(tot.begin(), tot.end(), Wide(0));
    for (size_t j = 0; j < g.N; ++j) {
      const uint32_t ci = g.con[gi * g.N + j];
      if (ci == ~uint32_t{0}) continue;
      const Constraint &c = tape.cons[ci];
      std::fill(d.begin(), d.end(), Wide(0));
      for (const Prod &pr : c.prods) {
        lc_coefficients(rx, pr.a, v, a.data(), width);
        lc_coefficients(rx, pr.b, v, b.data(), width);
        for (size_t x = 0; x < width; ++x) {
          if (a[x] == 0) continue;
          for (size_t y = 0; y < width; ++y) d[x + y] += Wide(a[x]) * b[y];
        }
      }
      lc_coefficients(rx, c.out, v, co.data(), width);
      for (size_t x = 0; x < width; ++x) d[x] -= co[x];
      const uint64_t *lam = &lambda[j * plan.multiplier.digits()];
      for (size_t x = 0; x < dlen; ++x) {
        if (d[x] == 0) continue;
        for (size_t y = 0; y < plan.multiplier.digits() && x + y < tlen; ++y)
          tot[x + y] += d[x] * Wide(lam[y]);
      }
    }
    // The integer sum_j lambda_j e_j = tot(2^w).
    BN_zero(sum);
    for (size_t i = tlen; i-- > 0;) {
      BN_mul(sum, sum, base, ctx);
      const Wide t = tot[i];
      const unsigned __int128 mag = (unsigned __int128)(t < 0 ? -t : t);
      BN_set_word(word, uint64_t(mag >> 64));
      BN_lshift(word, word, 64);
      BN_add_word(word, uint64_t(mag));
      if (t < 0) {
        BN_sub(sum, sum, word);
      } else {
        BN_add(sum, sum, word);
      }
    }
    bool failed = false;
    if (!g.integer) {
      BN_div(q, rem, sum, p, ctx);
      if (!BN_is_zero(rem)) {
        if (strict)
          throw std::runtime_error("r1cs: a group is not a multiple of p");
        failed = true;
      }
      // Q + M.
      BN_zero(m);
      for (size_t i = g.nq; i-- > 0;) {
        BN_mul(m, m, base, ctx);
        BN_add_word(m, g.m_digits[i]);
      }
      BN_add(q, q, m);
      if (BN_is_negative(q) || size_t(BN_num_bits(q)) > g.nq * rx.w) {
        if (strict)
          throw std::runtime_error("r1cs: a quotient beyond its range");
        failed = true;
        BN_zero(q);
      }
      const std::vector<uint64_t> qd = Plan::bn_digits(q, g.nq, rx.w);
      for (size_t i = 0; i < g.nq; ++i) {
        q_out[gi * g.nq + i] = qd[i];
        const Wide diff = Wide(qd[i]) - Wide(g.m_digits[i]);
        tot[i + kPDegree] -= diff * Wide(kPTop);
        tot[i] += diff;
      }
    } else if (!BN_is_zero(sum)) {
      if (strict)
        throw std::runtime_error("r1cs: an integer group is not zero");
      failed = true;
    }
    // tot = (X - B) K: K_0 = -tot_0 / B, K_i = (K_{i-1} - tot_i) / B.
    Wide prev = 0;
    for (size_t i = 0; i < g.nk; ++i) {
      const Wide num = prev - tot[i];
      if (num % Wide(kBase) != 0) failed = true;
      prev = num / Wide(kBase);
      Wide shifted = prev + Wide(g.carry_bound);
      if (shifted < 0 || shifted > 2 * Wide(g.carry_bound)) {
        failed = true;
        shifted = 0;
        prev = -Wide(g.carry_bound);
      }
      k_out[gi * g.nk + i] = uint64_t(shifted);
    }
    if (prev != tot[g.nk]) failed = true;
    if (failed && strict)
      throw std::runtime_error("r1cs: a group's carries do not close");
  }
  BN_free(p);
  BN_free(sum);
  BN_free(q);
  BN_free(rem);
  BN_free(m);
  BN_free(base);
  BN_free(word);
  BN_CTX_free(ctx);
}

}  // namespace proofs::gordiehowe::examples::sqisign::r1cs

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SQISIGN_R1CS_H_
