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

 private:
  struct Source { size_t offset = 0; bool short_word = false; };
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

  bool bind_one(const SignedWalletLayout& layout, size_t lane, size_t nonce_bit,
                const SignedWalletHLeaf& claim, const Reconstructed& base,
                const std::array<X,54>& coeff, std::span<const X> batch, size_t position,
                const std::vector<H::Elt>& frobenius, size_t& next) {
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
    slots[1] = gate(p,next,r_terms);
    f_terms.push_back({0,0,wallet_lift(h,f_constant)});
    f_terms.push_back({slots[1],0,wallet_lift(h,beta[0])});
    slots[0] = gate(p,next,f_terms);
    const size_t word_bits = next;
    if (!hashes_.bind_leaf(p,lane,leaf.nonce,nonce_bit,slots,claim.digest,next)) return false;
    // For every short serialization x^(2^16) = x. A full serialization
    // has a nonzero difference, witnessed by its multiplicative inverse.
    // Express Frobenius linearly on the same 128 bits used by SHA.
    for (size_t i = 0; i < leaf.sources.size(); ++i) {
      const bool full = !leaf.sources[i].short_word;
      const size_t row = p.equations++, right = full ? 1+leaf.inverses[i] : 0;
      if (full) p.corners.push_back({row,0,0,h.one()});
      for (size_t b = 0; b < 128; ++b)
        if (frobenius[b] != h.zero())
          p.corners.push_back({row,1+word_bits+128*(i+2)+b,right,frobenius[b]});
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
      size_t inverse_rate = 0) {
    if (statements.empty() || layouts.size() != statements.size() || inputs.size() != layouts.size() ||
        claims.size() != layouts.size() || base.size() != layouts.size() || terminal < 16) return std::nullopt;
    size_t count = 0;
    for (const auto& lane : claims) {
      if (lane.empty() || lane.size() > 34 || lane.size() > UINT32_MAX/512-count) return std::nullopt;
      count += lane.size();
    }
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
                  coeff,*batch,c.positions[leaf.ordinal],frobenius,next)) return std::nullopt;
        nonce_bit += 512;
      }
    }
    out.program.binary.schedule = merkle_switch_schedule(next,terminal);
    if (!out.program.set_query_rate(inverse_rate)) return std::nullopt;
    out.block.outer_pin = out.program.pin();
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
};

}  // namespace proofs::gordiehowe::folding
#endif
