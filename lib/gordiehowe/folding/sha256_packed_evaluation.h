// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_PACKED_EVALUATION_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_SHA256_PACKED_EVALUATION_H_

#include "gordiehowe/compiler/ligero_choice.h"
#include "gordiehowe/folding/sha256_packed_fold.h"
#include "ligero/ligero_prover.h"
#include "ligero/ligero_verifier.h"
#include "random/secure_random_engine.h"
#include "zk/zk_proof.h"

namespace proofs::gordiehowe::folding::sha256_step {

// Use the ordinary classical V2 evaluation commitment for the packed
// terminal. Every witness row is a subfield row, including the last one.
class PackedEvaluation {
 public:
  using F = GF2_128<>;
  using E = F::Elt;
  using Rs = LCH14ReedSolomonFactory<F>;
  using Prover = LigeroProver<F,Rs,SHA256>;
  using Verifier = LigeroVerifier<F,Rs,SHA256>;
  using Param = LigeroParam<F,SHA256>;
  using Fold = BlockFold<F,SHA256>;
  using Front = BasicPackedBlockFold<F>;

  PackedEvaluation(const F &field, size_t bytes)
      : f(field), bytes_(bytes), n_(blocks(bytes)), param_(choose(f, n_)),
        rs_(f), front_(f) {}
  const Param &parameters() const { return param_; }

  std::optional<ByteVector> prove(std::span<const Step> steps, const State &digest) const {
    if (steps.size() != n_) return std::nullopt;
    for (const auto &step : steps)
      for (size_t i = 0; i < kFamilyWords.size(); ++i)
        if (step.trace.fam[i].size() != kFamilyWords[i]) return std::nullopt;
    const auto raw = disclose_steps(steps);
    std::vector<E> words(param_.nw, f.zero());
    for (size_t i = 0; i < raw.size()/2; ++i)
      words[i] = f.of_scalar(uint16_t(raw[i*2]) | uint16_t(raw[i*2+1]) << 8);

    const auto init = label(digest);
    BasicTranscript<SHA256> ts(init.data(), init.size(), {});
    SecureRandomEngine rng;
    Prover prover(param_);
    Circuit<F> empty{};
    ZkProof<F,SHA256> opening(empty,param_,0,0);
    prover.commit(opening.com,ts,words.data(),param_.nw,nullptr,rs_,rng,f);
    auto joint = Fold(f).prove_joint(steps,bytes_,digest,&opening.com.root);
    ByteVector wire;
    AggregateTranscript mix(init,65536);
    AggregateIO io(wire,mix);
    std::vector<SwitchClaim<F>> claims;
    if (!front_.front(io,n_,bytes_,digest,param_.nw,opening.com.root,joint,words,true,claims) ||
        !io.finished()) return std::nullopt;
    const auto row = combined(io,claims);
    if (!io.valid() || wire.size() != prefix_size()) return std::nullopt;
    // Native V2 challenges come after the same canonical terminal messages.
    ts.write(wire.data(),wire.size());
    prover.ldt_commit(opening.com_proof,ts,f);
    prover.prove(opening.com_proof,ts,1,row.terms.size(),row.terms.data(),nullptr,rs_,f);
    if (ts.exhausted()) return std::nullopt;
    opening.write_com_proof(opening.com_proof,wire,f);
    return wire;
  }

  bool verify(const State &digest, std::span<const uint8_t> wire) const {
    const size_t prefix = prefix_size();
    if (wire.size() < prefix) return false;
    const auto init = label(digest);
    BasicTranscript<SHA256> ts(init.data(),init.size(),{});
    Circuit<F> empty{};
    ZkProof<F,SHA256> opening(empty,param_,0,0);
    const auto received = wire.first(prefix);
    AggregateTranscript mix(init,65536);
    AggregateIO io(received,mix);
    Fold::JointProof joint;
    joint.block.resize(std::bit_width(n_)-1);
    joint.gate.resize(Fold::kGateRounds);
    std::vector<SwitchClaim<F>> claims;
    if (!front_.front(io,n_,bytes_,digest,param_.nw,opening.com.root,joint,{},true,claims) ||
        !io.finished()) return false;
    const auto row = combined(io,claims);
    if (!io.valid()) return false;
    ReadBuffer input(wire.data()+prefix,wire.size()-prefix);
    if (!opening.read_com_proof(opening.com_proof,input,f,ColumnCoding::kCanonical) ||
        input.remaining()) return false;
    Verifier::receive_commitment(opening.com,ts);
    ts.write(received.data(),received.size());
    std::vector<E> ldt;
    Verifier::receive_ldt(param_,opening.com_proof,ts,ldt,f);
    const char *why = "";
    return Verifier::verify(&why,param_,opening.com,opening.com_proof,ts,1,row.terms.size(),
                            row.terms.data(),&row.target,nullptr,rs_,f,nullptr,param_.nwrow,&ldt) &&
           !ts.exhausted();
  }

 private:
  static size_t blocks(size_t bytes) {
    check(bytes <= 256*64-9,"packed SHA public message length");
    const size_t n = bytes/64 + (bytes%64 < 56 ? 1 : 2);
    check(std::has_single_bit(n),"packed SHA requires a power-of-two number of padded blocks");
    return n;
  }

  // Every candidate passes the compiler's exact V2 round inequalities.
  // Select a reproducible layout by communication cost using a conservative
  // path allowance. The choice and the exact subfield prefix are public.
  static Param choose(const F &f, size_t n) {
    const size_t cells = Front::kWords*n;
    std::optional<Param> best;
    size_t best_bytes = SIZE_MAX;
    for (size_t k : {64u,128u,256u,512u,1024u}) {
      for (size_t rate : {4u,8u,16u,32u}) {
        const size_t N = rate*k;
        auto c = compiler::choose_polynomial(N,k,compiler::field_order(f),246,
                                             true,false,1,0,true);
        if (!c) continue;
        const size_t width = k-c->t;
        const size_t padded = ((cells+width-1)/width)*width;
        const LigeroMode mode{true,LigeroMasking::kPolynomial,1,k,c->s,64,true};
        Param param(padded,0,rate,c->t,N+k,mode);
        const size_t levels = std::bit_width(N-1);
        const size_t full = std::bit_width(c->t)-1;
        const size_t estimate = F::kBytes*(param.ny_ldt+param.ny_dot) +
            c->t*(2*param.nwrow+F::kBytes*(param.nrow-param.nwrow)+68+
                  32*(levels-full+1));
        if (estimate < best_bytes) {
          best_bytes = estimate;
          best = std::move(param);
        }
      }
    }
    check(best.has_value(),"no V2 evaluation layout at the requested round target");
    return *best;
  }

  size_t prefix_size() const {
    return 32 + F::kBytes * (3*(std::bit_width(n_)-1 + Fold::kGateRounds + 1) + 16);
  }

  ByteVector label(const State &digest) const {
    ByteVector label;
    append_label(label,"GH/SHA256/packed-steps/evaluation128/subfield/v1");
    append_length(label,bytes_);
    for (auto value : digest) append_length(label,value);
    for (size_t x : {param_.nw,param_.block,param_.block_ext,param_.nreq,param_.mode.poly_s})
      append_length(label,x);
    return label;
  }

  struct Row {
    std::vector<LigeroLinearConstraint<F>> terms;
    E target;
  };
  Row combined(AggregateIO &io, const std::vector<SwitchClaim<F>> &claims) const {
    auto u = io.transcript.draw([&](AggregatePoint &p) {
      std::vector<E> mix(claims.size());
      p.elt(mix.data(),mix.size(),f);
      return mix;
    });
    auto claim = switch_batch(f,claims,u,param_.nw);
    Row row{{},claim.target};
    row.terms.reserve(param_.nw);
    for (size_t j=0; j<param_.nw; ++j)
      if (claim.weights[j] != f.zero()) row.terms.push_back({0,j,claim.weights[j]});
    return row;
  }

  const F &f;
  size_t bytes_, n_;
  Param param_;
  Rs rs_;
  Front front_;
};

}  // namespace proofs::gordiehowe::folding::sha256_step
#endif
