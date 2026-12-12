// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_PRIVATE_LEAF_BLOCK_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SIGNED_WALLET_PRIVATE_LEAF_BLOCK_H_

#include "gordiehowe/folding/aggregate_merkle_path.h"
#include "gordiehowe/folding/signed_wallet_h_leaf.h"

namespace proofs::gordiehowe::folding {

// Once the prefix, visible columns and paths are public, only a selected
// column differs from native replay. Both missing field values are affine in
// that column. The RS response and upper-node terms cancel in the difference.
class SignedWalletPrivateLeafBlock : private SignedWalletArithmetic<GF2_256<>> {
  using I = GF2_128<>;
  using H = GF2_256<>;
  using X = I::Elt;
 public:
  struct Reconstructed { X fstar, r; };
  using Baselines = std::vector<std::vector<Reconstructed>>;
  struct Source { size_t offset = 0; bool short_word = false; };
  struct RowEvidence {
    size_t lane, ordinal, nonce_offset, nonce_bit, first_word_bit;
    std::array<Source,54> sources;
    std::array<size_t,54> values, inverses, canonical_rows;
    std::array<size_t,56> slots, word_rows;
    std::array<size_t,512> nonce_cells;
    std::array<size_t,2> affine_rows;
    Reconstructed baseline;
    std::array<X,54> r_coeff;
    std::array<X,55> beta;
    std::vector<std::vector<AggregateCorner<H>>> rows;
  };

 private:
  struct Leaf {
    size_t lane, nonce, nonce_bit;
    std::array<Source,54> sources;
    std::array<size_t,54> values{}, inverses{};
  };
  std::vector<Leaf> leaves_;
  SignedWalletHLeaves hashes_;

  static auto sources(const SignedWalletLayout& layout, size_t ordinal) {
    std::array<Source,54> out{};
    size_t count = 0;
    for (const auto& run : layout.column_runs()[1]) {
      for (size_t i = 0; i < run.count; ++i)
        if ((count+i)%34 == ordinal) out[(count+i)/34] = {run.offset+i*run.width,run.subfield};
      count += run.count;
    }
    return out;
  }

  static H::Elt difference(const H& f, H::Elt x) {
    auto y = x;
    for (size_t i = 0; i < 16; ++i) f.mul(y,y);
    return f.subf(y,x);
  }

  // Compare the actual committed corner interval with the native SHA trace
  // used by the Lean checker, including all 256 public digest equations.
  // This independent replay runs only when exporting evidence.
  static bool check_hash_rows(const AggregateFieldProgram<H>& p, const RowEvidence& e,
                              const AggregateDigest& digest) {
    AggregateFieldProgram<H> local{};
    QuadraticSHA256 sha(local);
    const auto outputs = emit_signed_wallet_h_leaf(sha);
    const size_t first = e.word_rows.back() + 129;
    const size_t last = e.canonical_rows.front();
    if (last < first || last - first != local.equations + outputs.size()) return false;
    const auto locate = [&](size_t row) {
      return std::lower_bound(p.corners.begin(), p.corners.end(), row,
          [](const auto& c, size_t id) { return c.equation < id; });
    };
    auto it = locate(first);
    const auto stop = locate(last);
    const H field;
    const auto slot = [&](size_t wire) -> size_t {
      if (wire == 0) return 0;
      if (wire == 1) return 1 + p.zero_pad;
      if (wire < 514) return 1 + e.nonce_cells[wire - 2];
      return 1 + e.first_word_bit + (wire - 514);
    };
    auto consume = [&](size_t row, size_t left, size_t right, const H::Elt& coeff) {
      if (it == stop || it->equation != row || it->left != left ||
          it->right != right || it->coefficient != coeff) return false;
      ++it;
      return true;
    };
    for (const auto& c : local.corners) {
      if (!consume(first + c.equation, slot(c.left), slot(c.right), c.coefficient)) return false;
    }
    for (size_t b = 0; b < outputs.size(); ++b) {
      const size_t row = first + local.equations + b;
      if (!consume(row, slot(outputs[b]), 0, field.one())) return false;
      if (((digest.data[b / 8] >> (b % 8)) & 1) && !consume(row, 0, 0, field.one())) return false;
    }
    return it == stop;
  }

  bool bind_one(const SignedWalletLayout& layout, size_t lane, size_t nonce_bit,
                const SignedWalletHLeaf& claim, const Reconstructed& base,
                const std::array<X,54>& coeff, std::span<const X> batch, size_t position,
                const std::vector<H::Elt>& frobenius, size_t& next, RowEvidence* evidence) {
    const I inner;
    const H h;
    if (claim.ordinal >= 34 || position >= 9142 || batch.size() != 55*30) return false;
    const X y = SignedWalletOpenedColumns<H>::query_point(position);
    std::array<X,55> beta;
    for (size_t i = 0; i < beta.size(); ++i) {
      X b = batch[30*i+29];
      for (size_t j = 29; j-- > 0;) b = inner.addf(inner.mulf(b,y),batch[30*i+j]);
      beta[i] = b;
    }
    Leaf leaf{lane,SignedWalletResponses::nonce_offset(layout,true)+64*claim.ordinal,
              nonce_bit,sources(layout,claim.ordinal)};
    auto& p = program.binary;
    X r_constant = base.r;
    X f_constant = inner.addf(base.fstar,inner.mulf(beta[0],base.r));
    std::vector<Term> r_terms, f_terms;
    std::array<size_t,56> slots;
    for (size_t i = 0; i < leaf.sources.size(); ++i) {
      const auto& src = leaf.sources[i];
      if (!src.offset || (i == 1 && !src.short_word)) return false;
      const X placeholder = src.short_word ? inner.zero() : inner.of_scalar_field(2);
      inner.add(r_constant,inner.mulf(coeff[i],placeholder));
      inner.add(f_constant,inner.mulf(beta[i+1],placeholder));
      leaf.values[i] = next++;
      slots[i+2] = leaf.values[i]+1;
      if (!src.short_word) leaf.inverses[i] = next++;
      r_terms.push_back({slots[i+2],0,wallet_lift(h,coeff[i])});
      f_terms.push_back({slots[i+2],0,wallet_lift(h,beta[i+1])});
    }
    r_terms.push_back({0,0,wallet_lift(h,r_constant)});
    if (evidence) evidence->affine_rows[0] = p.equations;
    slots[1] = gate(p,next,r_terms);
    f_terms.push_back({0,0,wallet_lift(h,f_constant)});
    f_terms.push_back({slots[1],0,wallet_lift(h,beta[0])});
    if (evidence) evidence->affine_rows[1] = p.equations;
    slots[0] = gate(p,next,f_terms);
    const size_t word_bits = next;
    if (!hashes_.bind_leaf(p,lane,leaf.nonce,nonce_bit,slots,claim.digest,next,
                           evidence ? &evidence->word_rows : nullptr)) return false;
    // For every short serialization x^(2^16) = x. A full serialization
    // has a nonzero difference, witnessed by its multiplicative inverse.
    // Express Frobenius linearly on the same 128 bits used by SHA.
    for (size_t i = 0; i < leaf.sources.size(); ++i) {
      const bool full = !leaf.sources[i].short_word;
      const size_t row = p.equations++, right = full ? 1+leaf.inverses[i] : 0;
      if (evidence) evidence->canonical_rows[i] = row;
      if (full) p.corners.push_back({row,0,0,h.one()});
      for (size_t b = 0; b < 128; ++b)
        if (frobenius[b] != h.zero())
          p.corners.push_back({row,1+word_bits+128*(i+2)+b,right,frobenius[b]});
    }
    if (evidence) {
      evidence->lane = lane;
      evidence->ordinal = claim.ordinal;
      evidence->nonce_offset = leaf.nonce;
      evidence->nonce_bit = nonce_bit;
      evidence->first_word_bit = word_bits;
      evidence->sources = leaf.sources;
      evidence->values = leaf.values;
      evidence->inverses = leaf.inverses;
      evidence->slots = slots;
      evidence->baseline = base;
      evidence->r_coeff = coeff;
      evidence->beta = beta;
      std::copy_n(p.bit_cells.begin()+nonce_bit,512,evidence->nonce_cells.begin());
      auto first_corner = [&](size_t row) {
        return std::lower_bound(p.corners.begin(),p.corners.end(),row,
            [](const auto& corner, size_t id) { return corner.equation < id; });
      };
      auto collect = [&](const auto& ids) {
        for (const auto id : ids)
          evidence->rows.emplace_back(first_corner(id), first_corner(id+1));
      };
      evidence->rows.clear();
      collect(evidence->affine_rows);
      collect(evidence->word_rows);
      collect(evidence->canonical_rows);
      if (!check_hash_rows(p, *evidence, claim.digest)) return false;
      for (size_t i = 0; i < slots.size(); ++i) {
        auto corner = first_corner(evidence->word_rows[i]+1);
        for (size_t b = 0; b < 128; ++b) {
          const size_t row = evidence->word_rows[i]+1+b, slot = 1+word_bits+128*i+b;
          for (const auto right : {slot,size_t{0}}) {
            if (corner == p.corners.end() || corner->equation != row || corner->left != slot ||
                corner->right != right || corner->coefficient != h.one()) return false;
            ++corner;
          }
        }
        if (corner != first_corner(evidence->word_rows[i]+129)) return false;
      }
    }
    leaves_.push_back(leaf);
    return true;
  }

 public:
  AggregationBlock block{};
  AggregateProgram program{};
  static std::optional<SignedWalletPrivateLeafBlock> make(
      const AggregateDigest& context, std::span<const ByteVector> statements,
      std::span<const SignedWalletLayout> layouts, std::span<const SignedWalletEvaluationInputs> inputs,
      std::span<const SignedWalletHLeafClaims> claims, const Baselines& base, size_t terminal,
      size_t inverse_rate = 0, RowEvidence* evidence = nullptr, size_t evidence_index = 0,
      bool pin = true) {
    if (statements.empty() || layouts.size() != statements.size() || inputs.size() != layouts.size() ||
        claims.size() != layouts.size() || base.size() != layouts.size() || terminal < 16) return std::nullopt;
    size_t count = 0;
    for (const auto& lane : claims) {
      if (lane.empty() || lane.size() > 34 || lane.size() > UINT32_MAX/512-count) return std::nullopt;
      count += lane.size();
    }
    if (evidence && evidence_index >= count) return std::nullopt;
    SignedWalletPrivateLeafBlock out;
    out.block = {2,context,{},64*count,{statements.begin(),statements.end()},{},{}};
    out.program.stream_budget = 65536;
    const size_t bits = 512*count;
    auto bit_table = [&](auto& p) {
      p.zero_pad = bits;
      p.bit_cells.resize(bits);
      std::iota(p.bit_cells.begin(),p.bit_cells.end(),0);
      p.schedule = merkle_switch_schedule(bits+1,terminal);
    };
    bit_table(out.program.odd);
    bit_table(out.program.binary);
    const I inner;
    const H h;
    auto frobenius = wallet_word_basis(h);
    for (auto& x : frobenius) x = difference(h,x);
    size_t next = bits+1, nonce_bit = 0;
    for (size_t lane = 0; lane < layouts.size(); ++lane) {
      const auto& e = inputs[lane][1];
      if (!e.columns || !e.columns->sampler || e.point.size() != 10*16 ||
          e.columns->row_coefficients.size() != 53*16 || e.columns->positions.size() != 34 ||
          base[lane].size() != claims[lane].size()) return std::nullopt;
      const auto& c = *e.columns;
      auto batch = signed_wallet_batch(inner,*c.sampler);
      if (!batch) return std::nullopt;
      std::array<X,54> coeff;
      coeff[0] = inner.zero();
      for (size_t j = 0; j < 10; ++j) inner.add(coeff[0],*inner.of_bytes_field(e.point.data()+16*j));
      for (size_t j = 0; j < 53; ++j)
        coeff[j+1] = *inner.of_bytes_field(c.row_coefficients.data()+16*j);
      for (size_t j = 0; j < claims[lane].size(); ++j) {
        const auto& leaf = claims[lane][j];
        if (leaf.ordinal >= 34 || !out.bind_one(layouts[lane],lane,nonce_bit,leaf,base[lane][j],
                  coeff,*batch,c.positions[leaf.ordinal],frobenius,next,
                  nonce_bit / 512 == evidence_index ? evidence : nullptr)) return std::nullopt;
        nonce_bit += 512;
      }
    }
    out.program.binary.schedule = merkle_switch_schedule(next,terminal);
    if (!out.program.set_query_rate(inverse_rate)) return std::nullopt;
    // PIN false leaves the block's pin to the caller, who sets it from
    // program.pin() before the block is used (a prover hashes it while it
    // commits to the witness).
    if (pin) out.block.outer_pin = out.program.pin();
    return out;
  }

  std::optional<AggregateAssignment> assignment(std::span<const ByteVector> packets) const {
    if (packets.size() != block.statements.size()) return std::nullopt;
    const I inner;
    const H h;
    const Fp64G4 a;
    AggregateAssignment w;
    w.odd.assign(program.odd.cells(),a.zero());
    w.binary.assign(program.binary.cells(),h.zero());
    for (const auto& leaf : leaves_) {
      const auto& packet = packets[leaf.lane];
      if (leaf.nonce+64 > packet.size()) return std::nullopt;
      for (size_t i = 0; i < 512; ++i)
        if ((packet[leaf.nonce+i/8] >> (i%8)) & 1) {
          w.odd[leaf.nonce_bit+i] = a.one();
          w.binary[leaf.nonce_bit+i] = h.one();
        }
      for (size_t i = 0; i < leaf.sources.size(); ++i) {
        const auto [off,short_word] = leaf.sources[i];
        if (off > packet.size() || (short_word ? 2u : 16u) > packet.size()-off) return std::nullopt;
        const auto x = short_word ? inner.of_bytes_subfield(packet.data()+off) : inner.of_bytes_field(packet.data()+off);
        if (!x || inner.in_subfield(*x) != short_word) return std::nullopt;
        const auto v = wallet_lift(h,*x);
        w.binary[leaf.values[i]] = v;
        if (!short_word) w.binary[leaf.inverses[i]] = h.invertf(difference(h,v));
      }
    }
    if (!fill(program.binary,w.binary) || !hashes_.fill(packets,w.binary)) return std::nullopt;
    return w;
  }

  // Invert the local witness mapping on the verifier's public placeholders.
  // A knowledge extractor supplies the field assignment. Neither original
  // wallet bytes nor original hidden columns are inputs to this operation.
  std::optional<std::vector<ByteVector>> complete(std::vector<ByteVector> packets,
                                                   const AggregateAssignment& w) const {
    if (packets.size() != block.statements.size() || w.binary.size() != program.binary.cells())
      return std::nullopt;
    const H h;
    const I inner;
    for (const auto& leaf : leaves_) {
      auto& packet = packets[leaf.lane];
      if (leaf.nonce > packet.size() || 64 > packet.size()-leaf.nonce) return std::nullopt;
      for (size_t j = 0; j < 64; ++j) {
        uint8_t byte = 0;
        for (size_t b = 0; b < 8; ++b) {
          const auto value = w.binary[program.binary.bit_cells[leaf.nonce_bit+8*j+b]];
          if (value == h.one()) byte |= uint8_t{1} << b;
          else if (value != h.zero()) return std::nullopt;
        }
        packet[leaf.nonce+j] = byte;
      }
      for (size_t i = 0; i < leaf.sources.size(); ++i) {
        const auto& src = leaf.sources[i];
        const size_t width = src.short_word ? 2 : 16;
        if (src.offset > packet.size() || width > packet.size()-src.offset) return std::nullopt;
        const auto [word, high] = wallet_split(h, inner, w.binary[leaf.values[i]]);
        if (high != inner.zero() || inner.in_subfield(word) != src.short_word) return std::nullopt;
        if (src.short_word) inner.to_bytes_subfield(packet.data()+src.offset, word);
        else inner.to_bytes_field(packet.data()+src.offset, word);
      }
    }
    return packets;
  }
};

}  // namespace proofs::gordiehowe::folding
#endif
