// SPDX-License-Identifier: Apache-2.0
#include <chrono>
#include <cstdio>
#include <filesystem>
#include <fstream>

#include "bench/cli.h"
#include "gordiehowe/bench/hash_comparisons/issued_rs_bench.h"
#include "gordiehowe/bench/hash_comparisons/signed_payment.h"
#include "gordiehowe/bench/hash_comparisons/signed_private_leaf_export.h"
#include "gordiehowe/bench/hash_comparisons/signed_padding_bench.h"
#include "gordiehowe/bench/hash_comparisons/signed_public_openings_bench.h"
#include "gordiehowe/folding/aggregate_merkle_path.h"
#include "gordiehowe/folding/issued_merkle_block.h"
#include "gordiehowe/folding/issued_merkle_forest.h"
#include "gordiehowe/folding/issued_signed_wallet_aggregate.h"
#include "gordiehowe/folding/issued_wallet_h_block.h"
#include "gordiehowe/folding/merkle_forest_circuit.h"
#include "gordiehowe/folding/packed_wallet_block.h"
#include "gordiehowe/folding/packed_wallet_h_proof.h"
#include "gordiehowe/folding/signed_wallet_controls.h"
#include "gordiehowe/instances.h"

namespace proofs::gordiehowe::examples::signed_payment_bench {
namespace {

using P = param_sets::V2Params;
using F = P::HashField;
using System = ConstraintSystem<SHA256, F>;
using WalletSystem = emu::Env<P>::Sys;
using Clock = std::chrono::steady_clock;
using Digest = BasicDigest<SHA256>;
using Bytes = folding::WalletBytes;

double ms(Clock::time_point start) {
  return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

Digest wallet_pin(std::span<const uint8_t> program,
                  std::span<const PaymentStatement<Value>> statements) {
  constexpr char network[] = "GH/signed-payment/issued-block/research-network/v1";
  SHA256 hash;
  hash.Update(reinterpret_cast<const uint8_t *>(network), sizeof(network) - 1);
  hash.Update(program.data(), program.size());
  uint8_t count[8];
  u64_to_le(count, statements.size());
  hash.Update(count, sizeof(count));
  for (const auto &st : statements) {
    hash.Update(st.pk.data(), st.pk.size());
    hash.Update(st.id.data(), st.id.size());
  }
  Digest out;
  hash.DigestData(out.data);
  return out;
}

// Evaluate the requested bit MLE directly on the wallet bytes, independently
// of all subfield/trace operations used by the packed opening.
folding::PackedBitOpening::E wallet_bit_target(
    std::span<const uint32_t> words, std::span<const folding::PackedBitOpening::E> point) {
  using Opening = folding::PackedBitOpening;
  const Opening::F f;
  const size_t mid = point.size() / 2;
  const auto lo = folding::aggregate_eq(f, point.first(mid));
  const auto hi = folding::aggregate_eq(f, point.subspan(mid));
  auto acc = f.zero();
  for (size_t i = 0; i < hi.size(); ++i) {
    auto row = f.zero();
    for (size_t j = 0; j < lo.size(); j += 32) {
      auto x = words[(i * lo.size() + j) / 32];
      while (x) {
        f.add(row, lo[j + std::countr_zero(x)]);
        x &= x - 1;
      }
    }
    f.add(acc, f.mulf(hi[i], row));
  }
  return acc;
}

int measure_packed_opening(const bench::Flags& flags) {
  using Opening = folding::PackedBitOpening;
  const size_t lanes = flags.num("lanes");
  if (bench::apply_common_flags(flags) != P::kId || !lanes || lanes > UINT32_MAX)
    throw bench::UsageError("packed-opening requires signed V2 wallets and positive lanes");
  // Each V2 packet including framing is shorter than 2^18 bytes even
  // with one run control per word and no sharing of Merkle siblings.
  if (lanes > Opening::Words::kMaxWords / 65536)
    throw bench::UsageError("packed-opening exceeds the opening's word count");
  emu::Env<P> env;
  const auto relation = compile_issued_payment<P>(env);
  const auto& wallet = relation.typed<WalletSystem>();
  SecureRandomEngine rng;
  WalletSystem::ProveOptions options;
  options.multithreaded = false;
  Bytes framed;
  std::vector<PaymentStatement<Value>> statements;
  for (size_t i = 0; i < lanes; ++i) {
    const auto fixture = make_payment(static_cast<uint32_t>(i));
    const auto prepared = wallet.compiled().prepare(wallet.statement(fixture.statement));
    const auto packet = prepared.prove(wallet.witness(fixture.witness), rng, options);
    if (!prepared.verify(packet, nullptr, false) || packet.size() + 8 > 262144) return 1;
    statements.push_back(fixture.statement);
    folding::append_length(framed, packet.size());
    framed.insert(framed.end(), packet.begin(), packet.end());
  }
  const size_t total = framed.size() - 8 * lanes;
  const size_t count = std::bit_ceil((framed.size() + 3) / 4);
  if (!Opening::Words::valid(count))
    throw bench::UsageError("packed-opening exceeds the opening's word count");
  framed.resize(4 * count);
  std::vector<uint32_t> words(count);
  for (size_t i = 0; i < count; ++i) words[i] = u32_of_le(framed.data() + 4 * i);
  Bytes{}.swap(framed);

  const auto start = Clock::now();
  const auto root = Opening::Words::scan(words).root;
  const double commit_ms = ms(start);
  const auto pin = wallet_pin(wallet.compiled().digest(), statements);
  folding::AggregateTranscript tr(pin.data, 65536);
  tr.root(root);
  Opening::F f;
  const auto point = tr.draw([&](folding::AggregatePoint& p) {
    return folding::aggregate_vector(f, p, 5 + std::countr_zero(count));
  });
  if (!tr.valid()) return 1;
  const auto target_start = Clock::now();
  const Opening::Claim claim{root, point, wallet_bit_target(words, point)};
  const double target_ms = ms(target_start);
  const auto open = Clock::now();
  const auto proof = Opening::prove(claim, words);
  if (!proof) return 1;
  const double prove_ms = ms(open);
  const auto verify = Clock::now();
  if (!Opening::verify(claim, *proof)) return 1;
  const double verify_ms = ms(verify);
  issued_rs::save_verified_proof(flags, *proof);
  std::printf(
      "ISSUED_PACKED_OPENING lanes=%zu input_bytes=%zu words=%zu root_bytes=32 "
      "target_bytes=32 opening_bytes=%zu commit_ms=%.3f target_ms=%.3f "
      "prove_ms=%.3f verify_ms=%.3f accepted=1\n",
      lanes, total, count, proof->size(), commit_ms, target_ms, prove_ms, verify_ms);
  return 0;
}


int measure_layout(const bench::Flags& flags) {
  if (bench::apply_common_flags(flags) != P::kId)
    throw bench::UsageError("signed packet controls use --profile v2");
  const size_t lanes = flags.num("lanes"), terminal = flags.num("terminal-cells");
  const size_t depth = flags.num("path-depth");
  const size_t leaf_count = flags.num("h-leaves");
  const bool public_trees = flags.on("public-trees");
  if (leaf_count > 34) throw bench::UsageError("the signed H commitment has 34 queried leaves");
  if (flags.given("proof-out") && !flags.on("prove"))
    throw bench::UsageError("--proof-out requires --prove");
  if ((flags.on("responses") || flags.on("columns") || flags.on("decode") || flags.on("sumcheck") ||
       flags.on("opened-columns") || flags.on("batch-seeds") || flags.given("batch-prefix") || leaf_count || public_trees) &&
      !flags.on("prove")) throw bench::UsageError("field and sumcheck checks require --prove");
  if (depth > 15) throw bench::UsageError("the signed H opening has height at most 15");
  if (!lanes || lanes > UINT32_MAX || terminal < 16)
    throw bench::UsageError("positive wallet count and at least 16 terminal cells required");
  const auto prefix_mode = flags.str("batch-prefix");
  if (prefix_mode != "keys" && prefix_mode != "roots" && prefix_mode != "response")
    throw bench::UsageError("--batch-prefix must be keys, roots or response");
  const bool public_prefix = prefix_mode != "keys";
  const bool batch_seeds = flags.on("batch-seeds") || flags.given("batch-prefix") || leaf_count || public_trees;
  const bool solve = flags.on("opened-columns") || batch_seeds;
  const bool sumcheck = flags.on("sumcheck") || solve, decode = flags.on("decode") || sumcheck;
  const bool response_check = flags.on("responses") || sumcheck;
  issued_rs::Env<P> env;
  const auto relation = compile_payment_with_encoders<P>(env, make_payment(0));
  const auto& wallet = relation.typed<WalletSystem>();
  const ProofLayout wallet_layout = wallet.compiled().proof_layout();
  SecureRandomEngine rng;
  std::vector<PaymentStatement<Value>> statements;
  std::vector<Bytes> public_inputs, headers, packets;
  std::vector<uint64_t> lengths;
  std::vector<folding::SignedWalletPath> paths;
  std::vector<folding::SignedWalletEvaluationInputs> openings;
  std::vector<folding::SignedWalletHLeafClaims> h_leaves(leaf_count ? lanes : 0);
  folding::SignedWalletBatchDisclosure disclosure;
  folding::SignedWalletPublicOpenings trees;
  size_t tree_bytes = 0;
  if (public_prefix) {
    if (wallet.compiled().num_domains() != 2 || wallet.compiled().digest().size() != 32) return 1;
    for (size_t d = 0; d < 2; ++d)
      std::copy_n(wallet.compiled().compiled_domain(d).circuit_id(), 32, disclosure.system.begin()+32*d);
    std::copy_n(wallet.compiled().digest().begin(), 32, disclosure.system.begin()+64);
  }
  size_t opening_bytes = 0, solve_ports = 0, solve_claim = 0, batch_elements = 0;
  double replay_ms = 0;
  std::vector<std::vector<issued_rs::Endpoint<Fp64G2>>> odd(response_check ? lanes : 0);
  std::vector<std::vector<issued_rs::Endpoint<GF2_128<>>>> binary(response_check ? lanes : 0);
  size_t total_bytes = 0, control_bytes = 0;
  for (size_t i = 0; i < lanes; ++i) {
    const auto fixture = make_payment(static_cast<uint32_t>(i));
    const auto local = wallet.compiled().prepare(wallet.statement(fixture.statement));
    std::vector<size_t> section_bytes;
    WalletSystem::ProveOptions options;
    options.domain_bytes = &section_bytes;
    auto packet = local.prove(wallet.witness(fixture.witness), rng, options);
    if (response_check) {
      env.rsa.current = &odd[i];
      env.rsh.current = &binary[i];
    }
    const auto replay_start = Clock::now();
    if (sumcheck) {
      const std::array<size_t,2> domains{0,1};
      DomainTrace<SHA256>::Options capture;
      capture.opening.evaluation = true;
      capture.opening.columns = solve;
      capture.opening.batch_seed = batch_seeds;
      const auto replay = folding::replay_wallet(local, packet, domains,
                                                 folding::PathEncoding::kComplete, capture);
      if (!replay) return 1;
      auto& lane = openings.emplace_back();
      for (size_t d = 0; d < domains.size(); ++d) {
        auto evaluation = folding::evaluation_inputs(replay->domain(d).opening);
        if (!evaluation) return 1;
        lane[d] = std::move(*evaluation);
        auto& e = lane[d];
        opening_bytes += e.rho.size() + e.coefficients.size() + e.targets.size() + e.point.size();
        if (solve) {
          if (!e.columns) return 1;
          auto& c = *e.columns;
          if (batch_seeds) {
            if (!c.sampler || c.sampler->seed.size() != 32 ||
                !std::equal(c.sampler->seed.begin(), c.sampler->seed.end(), packet.begin()))
              return 1;
            auto matches_batch = [&](const auto& inner) {
              const auto expanded = folding::signed_wallet_batch(inner, *c.sampler);
              if (!expanded || c.batch.size() != 16*expanded->size()) return false;
              for (size_t j = 0; j < expanded->size(); ++j) {
                const auto value = inner.of_bytes_field(c.batch.data() + 16*j);
                if (!value || *value != (*expanded)[j]) return false;
              }
              batch_elements += expanded->size();
              return true;
            };
            if (!(d ? matches_batch(GF2_128<>{}) : matches_batch(Fp64G2{}))) return 1;
            solve_ports += c.sampler->key.size() + (d == 0 ? c.sampler->seed.size() : 0);
            c.batch.clear();
          }
          solve_ports += c.row_coefficients.size() + c.batch.size() + 4*c.positions.size();
          if (d == 1 && leaf_count) {
            const auto& claim = replay->opening(d);
            if (c.positions != claim.positions || claim.leaves.size() != 34 ||
                c.r.size() != 34*16 || c.fstar.size() != 34*16) return 1;
            size_t first = 0;
            if (depth) {
              const auto cut = folding::plan_merkle_cut(claim, depth);
              if (!cut || !cut->top) return 1;
              first = cut->leaf_slot;
            }
            std::array<bool,34> hidden{};
            for (size_t j = 0; j < leaf_count; ++j) {
              const size_t ordinal = (first+j)%34;
              hidden[ordinal] = true;
              h_leaves[i].push_back({ordinal, claim.leaves[ordinal]});
            }
            for (auto* values : {&c.r, &c.fstar}) {
              Bytes visible;
              for (size_t j = 0; j < hidden.size(); ++j)
                if (!hidden[j]) visible.insert(visible.end(), values->begin()+16*j, values->begin()+16*(j+1));
              *values = std::move(visible);
            }
          }
          solve_claim += c.r.size() + c.fstar.size();
        }
      }
    } else if (!local.verify(packet, nullptr, !response_check && default_multithreaded())) return 1;
    replay_ms += ms(replay_start);
    env.rsa.current = nullptr;
    env.rsh.current = nullptr;
    const auto layout = folding::SignedWalletLayout::from_packet(wallet_layout, packet);
    if (!layout || section_bytes.size() != 2) return 1;
    const auto header = layout->header();
    const auto parsed = folding::SignedWalletLayout::from_header(wallet_layout, header, packet.size());
    if (!parsed || !parsed->matches_controls(packet)) return 1;
    for (size_t d = 0; d < section_bytes.size(); ++d) {
      const auto [start, end] = parsed->sections()[d];
      if (end - start != section_bytes[d]) return 1;
    }
    if (depth) {
      const auto replay = folding::replay_wallet(local, packet, std::array<size_t, 1>{1},
                                                 folding::PathEncoding::kComplete);
      if (!replay) return 1;
      const auto* claim = &replay->opening(1);
      const auto cut = folding::plan_merkle_cut(*claim, depth);
      if (!cut || !cut->top) {
        std::fprintf(stderr, "wallet %zu has no isolated depth-%zu path\n", i, depth);
        return 1;
      }
      std::vector<Digest> literal;
      folding::split_merkle_path(*claim, *cut, depth, literal);
      const auto checked = folding::check_merkle_remainder<SHA256>(*claim, *cut, depth, literal);
      if (!checked || layout->sibling_offset(1, 0) != replay->at.domains[1].path) return 1;
      if (leaf_count && h_leaves[i].front().digest != checked->leaf) return 1;
      paths.push_back({i, 1, checked->start, checked->leaf, checked->top, cut->hidden_slots});
    }
    total_bytes += packet.size();
    control_bytes += header.size();
    if (flags.on("prove")) {
      statements.push_back(fixture.statement);
      auto& st = public_inputs.emplace_back(fixture.statement.pk.begin(), fixture.statement.pk.end());
      st.insert(st.end(), fixture.statement.id.begin(), fixture.statement.id.end());
      if (public_trees) {
        auto pair = folding::SignedWalletPublicOpenings::read(*parsed, packet);
        if (!pair) return 1;
        for (const auto& d : *pair) tree_bytes += d.tail.size() + (public_prefix ? 0 : 32);
        trees.lanes.push_back(std::move(*pair));
      }
      if (public_prefix) {
        auto& lane = disclosure.lanes.emplace_back();
        for (size_t d = 0; d < 2; ++d) {
          const size_t offset = parsed->root_at(d);
          std::copy_n(packet.begin()+offset, 32, lane.roots[d].begin());
        }
        if (prefix_mode == "response") {
          const size_t offset = folding::SignedWalletResponses::response_offset(*parsed, false, 1);
          lane.response.assign(packet.begin()+offset, packet.begin()+offset+529*16);
        }
        auto& a = *openings.back()[0].columns->sampler;
        auto& h = *openings.back()[1].columns->sampler;
        const auto keys = disclosure.derive(lane, a.seed, st);
        if (!keys || (*keys)[0] != a.key || (!lane.response.empty() && (*keys)[1] != h.key)) return 1;
        a.key.clear();
        if (!lane.response.empty()) h.key.clear();
        solve_ports += 64 + lane.response.size() - 32*(1 + !lane.response.empty());
      }
      headers.push_back(header);
      lengths.push_back(packet.size());
      packets.push_back(std::move(packet));
    }
  }
  std::printf("ISSUED_LAYOUT lanes=%zu wallets_bytes=%zu control_bytes=%zu path_edges=%zu accepted=1\n",
              lanes, total_bytes, control_bytes, paths.size()*depth);
  std::fflush(stdout);
  if (!flags.on("prove")) return 0;
  const auto start = Clock::now();
  const auto pin = wallet_pin(wallet.compiled().digest(), statements);
  auto make_part = [&] {
    return folding::SignedWalletControlBlock::make(wallet_layout, pin, public_inputs, headers, lengths, terminal,
        paths, {response_check, flags.on("columns") || decode, decode}, openings,
        public_prefix ? &disclosure : nullptr, h_leaves, public_trees ? &trees : nullptr);
  };
  auto part = make_part();
  if (!part) return 1;
  auto witness = part->assignment(packets);
  if (!witness) return 1;
  if (response_check) {
    auto matches = [&](const auto& f, const auto& traces, const auto& ranges, const auto& cells) {
      for (size_t i = 0; i < lanes; ++i) {
        if (traces[i].size() != ranges.size()) return false;
        for (size_t s = 0; s < ranges.size(); ++s) {
          const auto& e = traces[i][s];
          if (e.k != ranges[s].k || e.y.size() != ranges[s].n) return false;
          for (size_t j = 0; j < e.y.size(); ++j)
            if (folding::wallet_lift(f, e.y[j]) != cells[ranges[s].lane_offsets[i] + j]) return false;
        }
      }
      return true;
    };
    if (!matches(Fp64G4{}, odd, part->program->odd.codewords, witness->odd) ||
        !matches(GF2_256<>{}, binary, part->program->binary.codewords, witness->binary)) return 1;
  }
  const auto roots = folding::aggregate_assignment_roots(part->block, part->program, *witness);
  if (!roots) return 1;
  const double prepare_ms = ms(start);
  const auto proving = Clock::now();
  const auto proof = folding::prove_quadratic_aggregate(part->block, part->program, std::move(*witness));
  if (!proof) return 1;
  const double prove_ms = ms(proving);
  const auto verifying = Clock::now();
  if (!folding::verify_quadratic_aggregate(part->block, part->program, *proof, &*roots)) return 1;
  const double verify_ms = ms(verifying);
  auto incorrect = *roots;
  incorrect[0].data[0] ^= 1;
  if (folding::verify_quadratic_aggregate(part->block, part->program, *proof, &incorrect)) return 1;
  if (leaf_count && flags.on("check-binding")) {
    const auto layout = folding::SignedWalletLayout::from_packet(wallet_layout, packets[0]);
    if (!layout) return 1;
    const size_t nonce = folding::SignedWalletResponses::nonce_offset(*layout, true) + 64*h_leaves[0].front().ordinal;
    packets[0][nonce] ^= 1;
    if (part->assignment(packets)) return 1;
    packets[0][nonce] ^= 1;
    auto& digest = h_leaves.front().front().digest;
    digest.data[0] ^= 1;
    const auto other = make_part();
    if (other && (public_trees || other->block.outer_pin == part->block.outer_pin ||
        other->assignment(packets) || folding::verify_quadratic_aggregate(other->block, other->program, *proof, &*roots))) return 1;
    if (!other && !public_trees) return 1;
    digest.data[0] ^= 1;
  }
  if (public_trees && flags.on("check-binding")) {
    for (size_t d = 0; d < 2; ++d) {
      auto& t = trees.lanes.front()[d];
      auto& c = *openings.front()[d].columns;
      const size_t first_run = 64*(d ? 34 : 49);
      for (uint8_t* byte : {&t.root.data[0], &t.tail[first_run], &t.tail.back()}) {
        *byte ^= 1;
        if (make_part()) return 1;
        *byte ^= 1;
      }
      if (!c.fstar.empty()) {
        c.fstar[0] ^= 1;
        if (make_part()) return 1;
        c.fstar[0] ^= 1;
      }
    }
  }
  if (batch_seeds && flags.on("check-binding")) {
    auto& changed = *openings.front()[0].columns->sampler;
    changed.seed[0] ^= 1;
    if (make_part()) return 1;
    changed.seed[0] ^= 1;
    if (public_prefix) disclosure.lanes[0].roots[0][0] ^= 1;
    else changed.key[0] ^= 1;
    const auto other = make_part();
    if (!other || other->block.outer_pin == part->block.outer_pin ||
        folding::verify_quadratic_aggregate(other->block, other->program, *proof, &*roots)) return 1;
  }
  issued_rs::save_verified_proof(flags, *proof);
  if (response_check)
    std::printf("ISSUED_PACKET_RS sites=4 elements=%zu odd_equations=%zu binary_equations=%zu\n",
                2 * (512 + 653) * lanes, part->program->odd.equations, part->program->binary.equations);
  if (flags.on("columns") || decode)
    std::printf("ISSUED_PACKET_COLUMNS odd_elements=%zu binary_elements=%zu odd_equations=%zu binary_equations=%zu\n",
                1470*lanes, 1836*lanes, part->program->odd.equations, part->program->binary.equations);
  if (decode) std::printf("ISSUED_PACKET_DECODE lanes=%zu quotient_upper_bound=13104\n", lanes);
  if (sumcheck)
    std::printf("ISSUED_OPENING_SUMCHECK lanes=%zu rounds=%zu public_port_bytes=%zu native_replay_ms=%.3f\n",
                lanes, 19*lanes, opening_bytes, replay_ms);
  if (solve)
    std::printf("ISSUED_OPENED_COLUMNS lanes=%zu leaves=%zu solved_elements=%zu "
                "public_port_bytes=%zu output_bytes=%zu\n",
                lanes, 83*lanes, 166*lanes, solve_ports, solve_claim);
  if (batch_seeds)
    std::printf("ISSUED_BATCH_SEEDS lanes=%zu matched_elements=%zu disclosed_bytes=%zu\n",
                lanes, batch_elements, lanes*(prefix_mode == "response" ? 8560 : public_prefix ? 128 : 96));
  if (public_prefix)
    std::printf("ISSUED_BATCH_PREFIX mode=%s derived_keys=%zu\n", prefix_mode.c_str(),
                lanes*(prefix_mode == "response" ? 2 : 1));
  if (leaf_count)
    std::printf("ISSUED_H_LEAVES count=%zu sha_blocks=%zu private_field_bytes=%zu digest_bytes=%zu\n",
                leaf_count*lanes, 16*leaf_count*lanes, 32*leaf_count*lanes, 32*leaf_count*lanes);
  if (public_trees)
    std::printf("ISSUED_PUBLIC_TREES authenticated_leaves=%zu roots=%zu extra_public_bytes=%zu\n",
                83*lanes, 2*lanes, tree_bytes);
  std::printf("ISSUED_LAYOUT_PROOF lanes=%zu terminal_cells=%zu wallets_bytes=%zu length_bytes=%zu "
              "control_bytes=%zu framed_bytes=%llu path_edges=%zu binary_equations=%zu proof_bytes=%zu "
              "prepare_roots_ms=%.3f prove_ms=%.3f verify_ms=%.3f accepted=1\n",
              lanes, terminal, total_bytes, 8*lanes, control_bytes, static_cast<unsigned long long>(part->block.capacity),
              paths.size()*depth, part->program->binary.equations, proof->size(), prepare_ms, prove_ms, verify_ms);
  return 0;
}

// Each line names one raw native proof, in the order of the public statements.
// Relative paths are resolved beside the list, including paths with spaces.
std::vector<Bytes> read_issued_wallets(const std::filesystem::path& list, size_t lanes) {
  std::ifstream in(list);
  if (!in) throw bench::UsageError("could not open wallet list " + list.string());
  std::vector<Bytes> wallets;
  std::string path;
  while (std::getline(in, path)) {
    if (!path.empty() && path.back() == '\r') path.pop_back();
    if (path.empty() || wallets.size() == lanes)
      throw bench::UsageError("expected one wallet path per public statement");
    const auto file = list.parent_path() / path;
    // The V2 layout fits in 256 KiB even with a new run at every value
    // and the maximum number of Merkle siblings on every path.
    std::error_code error;
    if (std::filesystem::file_size(file, error) > 256 * 1024 || error)
      throw bench::UsageError("cannot read a signed V2 wallet at " + file.string());
    auto proof = compiler::read_file(file.string());
    if (!proof || proof->empty())
      throw bench::UsageError("could not read a nonempty wallet proof from " + file.string());
    wallets.push_back(std::move(*proof));
  }
  if (in.bad() || wallets.size() != lanes)
    throw bench::UsageError("wallet list does not match the ordered statement count");
  return wallets;
}

template <class Prepare, class Save>
int measure_native_h(const bench::Flags& flags, size_t batch, const Digest& pin,
                     std::vector<Bytes>& encoded, std::vector<Bytes>& wallets, size_t total,
                     const std::optional<Bytes>& saved, Prepare prepare, Save save) {
  const size_t lanes = encoded.size(), reps = flags.num("reps");
  constexpr size_t queries = folding::SignedWalletHCircuit::kQueries;
  const auto start = Clock::now();
  const bool packed = flags.on("packed-h");
  auto run = [&](const auto& agg) {
    std::printf("%s lanes=%zu batch_wallets=%zu compile_ms=%.3f\n",
                packed ? "ISSUED_PACKED_H" : "ISSUED_NATIVE_H", lanes, batch, ms(start));
    std::fflush(stdout);
    if (saved) {
      const auto verify = Clock::now();
      if (!agg.verify(pin, encoded, *saved, prepare)) return 1;
      std::printf("ISSUED_FILE_VERIFY lanes=%zu bytes=%zu verify_ms=%.3f accepted=1\n", lanes,
                  saved->size(), ms(verify));
      return 0;
    }
    SecureRandomEngine rng;
    for (size_t rep = 1; rep <= reps; ++rep) {
      typename std::decay_t<decltype(agg)>::Size size;
      const bool check = rep == 1 && flags.on("check-binding");
      const auto proving = Clock::now();
      auto packet = agg.prove(pin, encoded, wallets, prepare, rng, &size, check);
      if (!packet) return 1;
      const double prove_ms = ms(proving);
      const auto verify = Clock::now();
      if (!agg.verify(pin, encoded, *packet, prepare)) return 1;
      const double verify_ms = ms(verify);
      if (check) {
        auto bad = pin;
        bad.data[0] ^= 1;
        if (agg.verify(bad, encoded, *packet, prepare)) return 1;
        encoded[0].back() ^= 1;
        if (agg.verify(pin, encoded, *packet, prepare)) return 1;
        encoded[0].back() ^= 1;
        const size_t path = 20 + u32_of_le(packet->data() + 16);
        for (const size_t offset : {size_t{7}, size_t{8}, size_t{12}, size_t{16}, size_t{20}, path,
                                    path + 4, size.prefix - 1, size.prefix, packet->size() - 1}) {
          (*packet)[offset] ^= 1;
          if (agg.verify(pin, encoded, *packet, prepare)) return 1;
          (*packet)[offset] ^= 1;
        }
        packet->push_back(0);
        if (agg.verify(pin, encoded, *packet, prepare)) return 1;
        packet->pop_back();
        // Reject a second copy of the first proof in place of the next,
        // even if the groups happen to contain the same statements.
        if (lanes > batch) {
          const size_t first = size.prefix;
          const size_t second = first + 4 + u32_of_le(packet->data() + first);
          const size_t third = second + 4 + u32_of_le(packet->data() + second);
          Bytes repeated(packet->begin(), packet->begin() + second);
          repeated.insert(repeated.end(), packet->begin() + first, packet->begin() + second);
          repeated.insert(repeated.end(), packet->begin() + third, packet->end());
          if (agg.verify(pin, encoded, repeated, prepare)) return 1;
        }
        wallets[0].back() ^= 1;
        if (agg.prove(pin, encoded, wallets, prepare, rng)) return 1;
        wallets[0].back() ^= 1;
        std::printf("%s completed=1 rejected=1\n",
                    packed ? "ISSUED_PACKED_H_BINDING" : "ISSUED_NATIVE_H_BINDING");
      }
      if (rep == 1) save(*packet);
      std::printf(
          "ISSUED_STANDALONE_LEAVES backend=%s lanes=%zu private_leaves=%zu "
          "batch_wallets=%zu proofs=%zu input_bytes=%zu omitted_bytes=%zu digest_bytes=%zu "
          "outer_bytes=%zu aggregate_bytes=%zu rep=%zu prove_ms=%.3f verify_ms=%.3f accepted=1\n",
          packed ? "packed-h" : "native-h", lanes, lanes * queries, batch,
          (lanes + batch - 1) / batch, total, size.omitted, 32 * lanes * queries, size.proofs,
          packet->size(), rep, prove_ms, verify_ms);
      std::fflush(stdout);
    }
    return 0;
  };
  if (packed) return run(folding::PackedWalletHBlock(batch * queries));
  HashEnv<P> outer_env;
  System system("issued-wallet-H");
  auto& h = system.domain(domain_profile<P>(outer_env.hf, outer_env.rsh), "H");
  const folding::SignedWalletHCircuit circuit(h, batch * queries);
  const auto outer = compile(system, mac_profile<P>("issued-wallet-H"));
  const folding::IssuedWalletHBlock agg(circuit, *outer);
  return run(agg);
}

template <class Block>
void print_wallet_plan(size_t lanes) {
  const auto rows = Block::max_rows(lanes);
  std::printf(
      "ISSUED_PACKED_WALLET lanes=%zu retained_bytes=%zu max_rows=%zu max_binary_words=%zu "
      "odd_words=%zu\n",
      lanes, 12 + lanes * Block::kRetained, rows, Block::max_binary_words(lanes), Block::odd_words(lanes));
  std::fflush(stdout);
}

template <class Block, class Prepare, class Save>
int measure_packed_wallet(const bench::Flags& flags, const Digest& pin, std::vector<Bytes>& encoded,
                          const std::vector<Bytes>& wallets, size_t total,
                          const std::optional<Bytes>& saved, Prepare prepare, Save save) {
  const size_t lanes = encoded.size();
  if (saved) {
    const auto start = Clock::now();
    if (!Block::verify(pin, encoded, *saved, prepare)) return 1;
    std::printf("ISSUED_FILE_VERIFY lanes=%zu bytes=%zu verify_ms=%.3f accepted=1\n", lanes,
                saved->size(), ms(start));
    return 0;
  }
  for (size_t rep = 1; rep <= flags.num("reps"); ++rep) {
    typename Block::Stats stats;
    const auto start = Clock::now();
    auto packet = Block::prove(pin, encoded, wallets, prepare, &stats, [&](const char* stage) {
      std::fprintf(stderr, "PACKED_WALLET stage=%s elapsed_ms=%.3f\n", stage, ms(start));
    });
    if (!packet) {
      std::fprintf(stderr,
                   "Packed wallet proving failed, check the V2 inputs and transcript layout.\n");
      return 1;
    }
    const double prove = ms(start);
    std::fprintf(stderr, "PACKED_WALLET stage=verify elapsed_ms=%.3f\n", prove);
    const auto check = Clock::now();
    if (!Block::verify(pin, encoded, *packet, prepare)) return 1;
    const double verify = ms(check);
    if (rep == 1 && flags.on("check-binding")) {
      auto bad = pin;
      bad.data[0] ^= 1;
      if (Block::verify(bad, encoded, *packet, prepare)) return 1;
      encoded.front().back() ^= 1;
      if (Block::verify(pin, encoded, *packet, prepare)) return 1;
      encoded.front().back() ^= 1;
      if constexpr (Block::kEarly) {
        // First layer in the odd field. Four round challenges, r, d',
        // the remaining masked evaluation and the next public key.
        const size_t first = 12 + folding::PackedWalletPlan::kPrefix + 496;
        for (size_t i : {0, 4, 5, 6, 7}) {
          (*packet)[first + 16 * i] ^= 1;
          if (Block::verify(pin, encoded, *packet, prepare)) return 1;
          (*packet)[first + 16 * i] ^= 1;
        }
      }
      for (size_t pos :
           {size_t{7}, size_t{8}, size_t{12}, stats.retained - 128, stats.retained - 33,
            stats.retained - 1, stats.retained, stats.retained + 32, stats.retained + 64,
            stats.retained + 1088, packet->size() - stats.binary_bytes, packet->size() - 1}) {
        (*packet)[pos] ^= 1;
        if (Block::verify(pin, encoded, *packet, prepare)) return 1;
        (*packet)[pos] ^= 1;
      }
      if (Block::verify(pin, encoded, std::span(*packet).first(packet->size() - 1), prepare))
        return 1;
      packet->push_back(0);
      if (Block::verify(pin, encoded, *packet, prepare)) return 1;
      packet->pop_back();
      std::puts("ISSUED_BOTH_BINDING rejected=1");
    }
    if (rep == 1) save(*packet);
    std::printf(
        "ISSUED_BOTH lanes=%zu input_bytes=%zu retained_bytes=%zu roots_and_counts=1088 "
        "odd_bytes=%zu binary_bytes=%zu aggregate_bytes=%zu sha_blocks=%zu "
        "odd_words=%zu binary_words=%zu rep=%zu prove_ms=%.3f verify_ms=%.3f accepted=1\n",
        lanes, total, stats.retained, stats.odd_bytes, stats.binary_bytes, packet->size(),
        stats.rows, stats.odd_words, stats.binary_words, rep, prove, verify);
    std::fflush(stdout);
  }
  return 0;
}


template <class Aggregate>
int measure_private_leaves_as(const bench::Flags& flags) {
  if (bench::apply_common_flags(flags) != P::kId)
    throw bench::UsageError("the standalone aggregate uses signed V2 ROM wallets");
  size_t lanes = flags.num("lanes");
  const size_t hidden = flags.num("h-leaves");
  const size_t terminal = flags.num("terminal-cells"), reps = flags.num("reps");
  const size_t rate = flags.num("rate-denominator");
  const bool packed = flags.on("compact-switch");
  if (packed && rate)
    throw bench::UsageError("compact-switch selects its own per-stage query rate");
  if (!folding::AggregateProgram::valid_query_rate(rate))
    throw bench::UsageError("rate-denominator must be 0, 2, 4, 8, 16 or 32");
  if (!lanes || lanes > UINT32_MAX || !hidden || hidden > 34 || terminal < 16 || terminal > UINT32_MAX || !reps)
    throw bench::UsageError("positive lanes and repetitions, 1 to 34 private leaves, and at least 16 terminal cells required");
  const bool verify_file = flags.given("verify-in");
  const bool issued_files = flags.given("wallet-list");
  const size_t evidence_index = flags.num("leaf-rows-index");
  if (flags.given("leaf-rows-out") && !flags.on("leaf-only"))
    throw bench::UsageError("leaf-rows-out requires --leaf-only");
  if (flags.given("leaf-rows-index") && !flags.given("leaf-rows-out"))
    throw bench::UsageError("leaf-rows-index requires --leaf-rows-out");
  if (flags.given("program-out") && !verify_file)
    throw bench::UsageError("program-out requires a saved aggregate and its ordered statements");
  if (flags.on("print-context") && !verify_file)
    throw bench::UsageError("print-context requires a saved aggregate and its ordered statements");
  if ((verify_file && issued_files) || flags.given("statements-in") != (verify_file || issued_files))
    throw bench::UsageError("use --statements-in with exactly one of --wallet-list and --verify-in");
  if (verify_file && (flags.given("proof-out") || flags.given("statements-out") || flags.on("check-binding")))
    throw bench::UsageError("proof-out, statements-out and check-binding require a producer");
  std::vector<PaymentStatement<Value>> statements;
  std::vector<Bytes> encoded, wallets;
  auto statement = [](std::span<const uint8_t> s) {
    PaymentStatement<Value> st;
    std::copy_n(s.begin(),st.pk.size(),st.pk.begin());
    std::copy_n(s.begin()+st.pk.size(),st.id.size(),st.id.begin());
    return st;
  };
  const bool early = flags.on("packed-rounds");
  const bool both = flags.on("packed-wallet") || early;
  if (early && flags.on("packed-wallet"))
    throw bench::UsageError("choose either packed-wallet or packed-rounds");
  const auto block_valid =
      early ? folding::PackedRoundBlock::valid : folding::PackedWalletBlock::valid;
  if (flags.on("plan") && (!both || verify_file || flags.given("proof-out") ||
                            flags.given("statements-out") || flags.on("check-binding")))
    throw bench::UsageError("plan requires packed-wallet without verification or output options");
  if (verify_file || issued_files) {
    constexpr size_t statement_bytes = S::kPkBytes + 32;
    const auto raw = compiler::read_file(flags.str("statements-in"));
    if (!raw || raw->empty() || raw->size() % statement_bytes != 0)
      throw bench::UsageError("expected consecutive 1344-byte public statements");
    const size_t count = raw->size() / statement_bytes;
    if (count > UINT32_MAX || (flags.given("lanes") && count != lanes))
      throw bench::UsageError("statement count does not match the requested block size");
    lanes = count;
    for (size_t i = 0; i < lanes; ++i) {
      const auto s = std::span(*raw).subspan(statement_bytes*i, statement_bytes);
      encoded.emplace_back(s.begin(), s.end());
      statements.push_back(statement(s));
    }
  }
  if (both && (flags.on("packed-h") || flags.on("native-h") || flags.given("batch-wallets")))
    throw bench::UsageError("packed-wallet takes a single group and both fields");
  const bool packed_h = flags.on("packed-h");
  if (packed_h && flags.on("native-h")) throw bench::UsageError("choose a single H backend");
  const bool native = flags.on("native-h") || packed_h || both;
  const size_t batch = flags.given("batch-wallets")
                           ? flags.num("batch-wallets")
                           : (packed_h ? lanes : std::min<size_t>(lanes, 16));
  if (native) {
    if (flags.on("leaf-only") || packed || flags.on("omit-terminal-coordinate") ||
        flags.given("h-leaves") || flags.given("terminal-cells") ||
        flags.given("rate-denominator") || flags.given("program-out") ||
        flags.given("leaf-rows-out") || flags.on("print-context"))
      throw bench::UsageError(
          "this backend covers all columns and sets its own parameters");
    if (!batch || batch > lanes)
      throw bench::UsageError("batch-wallets must be between 1 and lanes");
    if (!(both ? block_valid(lanes)
               : packed_h ? folding::PackedWalletHBlock::valid_counts(lanes, batch)
                          : folding::IssuedWalletHBlock::valid_counts(lanes, batch)))
      throw bench::UsageError("wallet count outside the backend's dimensions");
  } else if (flags.given("batch-wallets"))
    throw bench::UsageError("batch-wallets requires native-h or packed-h");
  if (both) {
    if (early) print_wallet_plan<folding::PackedRoundBlock>(lanes);
    else print_wallet_plan<folding::PackedWalletBlock>(lanes);
    if (flags.on("plan")) return 0;
    if (verify_file) {
      std::error_code error;
      // Generous upper bound for both packed openings and all paths.
      if (std::filesystem::file_size(flags.str("verify-in"), error) >
              12 + lanes * folding::PackedWalletPlan::kLaneBytes + 4 * 1024 * 1024 || error)
        throw bench::UsageError("invalid packed wallet file");
    }
  }
  if (issued_files) wallets = read_issued_wallets(flags.str("wallet-list"), lanes);
  if (flags.given("leaf-rows-out") && evidence_index / hidden >= lanes)
    throw bench::UsageError("leaf-rows-index is outside the selected wallet columns");
  emu::Env<P> env;
  const auto relation = compile_issued_payment<P>(env);
  const auto& wallet = relation.typed<WalletSystem>();
  auto prepare = [&](const Bytes& s) {
    return wallet.compiled().prepare(wallet.statement(statement(s)));
  };
  if (!issued_files && !verify_file) {
    SecureRandomEngine rng;
    WalletSystem::ProveOptions options;
    // The native backends issue serially, as the seeded fixtures were.
    if (native) options.multithreaded = false;
    for (size_t i = 0; i < lanes; ++i) {
      const auto fixture = make_payment(static_cast<uint32_t>(i));
      statements.push_back(fixture.statement);
      auto& s = encoded.emplace_back(fixture.statement.pk.begin(),fixture.statement.pk.end());
      s.insert(s.end(),fixture.statement.id.begin(),fixture.statement.id.end());
      auto local = wallet.compiled().prepare(wallet.statement(fixture.statement));
      wallets.push_back(local.prove(wallet.witness(fixture.witness),rng,options));
      if (both && ((i + 1) % 16 == 0 || i + 1 == lanes))
        std::fprintf(stderr, "PACKED_WALLET issued=%zu total=%zu\n", i + 1, lanes);
    }
  }
  size_t total = 0;
  for (const auto& packet : wallets) total += packet.size();
  const auto pin = wallet_pin(wallet.compiled().digest(),statements);
  std::optional<Bytes> saved;
  if (verify_file) {
    saved = compiler::read_file(flags.str("verify-in"));
    if (!saved) throw bench::UsageError("could not read the aggregate file");
  }
  auto save = [&](const Bytes& wire) {
    issued_rs::save_verified_proof(flags,wire);
    if (!flags.given("statements-out")) return;
    std::ofstream out(flags.str("statements-out"),std::ios::binary);
    for (const auto& s : encoded) out.write(reinterpret_cast<const char*>(s.data()),s.size());
    out.close();
    if (!out) throw bench::UsageError("could not write ordered public payment statements");
  };
  if (early) return measure_packed_wallet<folding::PackedRoundBlock>(
      flags, pin, encoded, wallets, total, saved, prepare, save);
  if (both) return measure_packed_wallet<folding::PackedWalletBlock>(
      flags, pin, encoded, wallets, total, saved, prepare, save);
  if (native) return measure_native_h(flags,batch,pin,encoded,wallets,total,saved,prepare,save);
  // The compact profile always omits the terminal coordinate.
  const auto encoding = packed || flags.on("omit-terminal-coordinate")
      ? folding::TerminalEncoding::kOmitCoordinate : folding::TerminalEncoding::kFull;
  const Aggregate agg(wallet.compiled().proof_layout(), hidden, terminal, rate, encoding, packed);
  if (verify_file) {
    const auto& packet = saved;
    std::optional<folding::SignedWalletPrivateLeafBlock::RowEvidence> rows;
    if (flags.given("leaf-rows-out")) rows.emplace();
    const auto start = Clock::now();
    const auto part = agg.verified_circuit(pin,encoded,*packet,prepare,rows ? &*rows : nullptr,evidence_index);
    if (!part) return 1;
    std::printf("ISSUED_FILE_VERIFY lanes=%zu bytes=%zu verify_ms=%.3f accepted=1\n",
                lanes,packet->size(),ms(start));
    if (rows && !export_private_leaf_rows(flags.str("leaf-rows-out"), *rows))
      throw bench::UsageError("could not write the selected private leaf's verified circuit rows");
    if (flags.given("program-out")) {
      AggregateProgramFile file(flags.str("program-out"));
      if (!file.write(*part->program, part->block.outer_pin.get()))
        throw bench::UsageError("could not save the verified aggregate program pin input");
    }
    if (flags.on("print-context") || flags.given("program-out")) {
      std::printf("ISSUED_PROGRAM_PIN sha256=");
      for (const auto byte : part->block.outer_pin.get().data) std::printf("%02x", unsigned(byte));
      std::printf("\n");
      std::printf("ISSUED_PUBLIC_CONTEXT wallet_pin=");
      for (const auto byte : pin.data) std::printf("%02x", unsigned(byte));
      std::printf(" context=");
      for (const auto byte : part->block.wallet_pin.data) std::printf("%02x", unsigned(byte));
      std::printf("\n");
    }
    return 0;
  }
  for (size_t rep = 1; rep <= reps; ++rep) {
    typename Aggregate::Size sizes;
    std::optional<folding::SignedWalletPrivateLeafBlock::RowEvidence> evidence;
    if (rep == 1 && flags.given("leaf-rows-out")) evidence.emplace();
    const auto start = Clock::now();
    auto packet = agg.prove(pin, encoded, wallets, prepare, &sizes,
                            rep == 1 && flags.on("check-binding"), evidence ? &*evidence : nullptr, evidence_index);
    if (!packet) return 1;
    const double prove = ms(start);
    const auto verify = Clock::now();
    if (!agg.verify(pin, encoded, *packet, prepare)) return 1;
    const double verify_ms = ms(verify);
    if (evidence && !export_private_leaf_rows(flags.str("leaf-rows-out"), *evidence))
      throw bench::UsageError("could not write the selected private leaf's native circuit rows");
    if (rep == 1) save(*packet);
    if (rep == 1 && flags.on("check-binding")) {
      // The verifier sees only ordered statement bytes, policy and the wire.
      auto wrong = pin;
      wrong.data[0] ^= 1;
      if (agg.verify(wrong, encoded, *packet, prepare)) return 1;
      encoded[0].back() ^= 1;
      if (agg.verify(pin, encoded, *packet, prepare)) return 1;
      encoded[0].back() ^= 1;
      const size_t digest = packet->size()-sizes.outer_bytes-4-32;
      for (const size_t offset : {size_t{7}, size_t{8}, size_t{20}, digest, packet->size()-1}) {
        (*packet)[offset] ^= 1;
        if (agg.verify(pin,encoded,*packet,prepare)) return 1;
        (*packet)[offset] ^= 1;
      }
      packet->push_back(0);
      if (agg.verify(pin,encoded,*packet,prepare)) return 1;
      packet->pop_back();
    }
    std::printf("ISSUED_STANDALONE_LEAVES backend=%s lanes=%zu private_leaves=%zu terminal_cells=%zu rate_denominator=%zu "
                "input_bytes=%zu omitted_bytes=%zu digest_bytes=%zu outer_bytes=%zu "
                "aggregate_bytes=%zu rep=%zu prove_ms=%.3f verify_ms=%.3f terminal_coordinates=%u accepted=1\n",
                flags.on("leaf-only") ? "leaf" : "packet", lanes, lanes*hidden, terminal, rate, total, sizes.hidden_bytes, 32*lanes*hidden,
                sizes.outer_bytes, packet->size(),rep,prove,verify_ms,
                encoding == folding::TerminalEncoding::kOmitCoordinate ? 15U : 16U);
  }
  return 0;
}

int measure_private_leaves(const bench::Flags& flags) {
  return flags.on("leaf-only") ? measure_private_leaves_as<folding::IssuedLeafOnlyAggregate>(flags)
                               : measure_private_leaves_as<folding::IssuedSignedWalletAggregate>(flags);
}

int measure_issued(const bench::Flags &flags) {
  if (bench::apply_common_flags(flags) != P::kId)
    throw bench::UsageError("the signed-wallet aggregate uses --profile v2");
  const size_t b = flags.num("lanes"), d = flags.num("depth");
  const size_t terminal = flags.num("terminal-cells");
  if (terminal < 16 || (flags.given("terminal-cells") && !flags.on("quadratic")))
    throw bench::UsageError("--terminal-cells is a quadratic proof parameter, at least 16");
  if (!b || b > UINT32_MAX || d < 2 || d >= 64 ||
      b > SIZE_MAX / (1024 * d) || !flags.num("reps"))
    throw bench::UsageError("positive lanes and repetitions, path depth in [2,63]");
  emu::Env<P> wallet_env;
  const auto rel = compile_payment<P>(wallet_env, make_payment(0));
  const auto &wallet = rel.typed<WalletSystem>();
  SecureRandomEngine rng;
  size_t input_bytes = 0;
  std::vector<Bytes> issued;
  std::vector<PaymentStatement<Value>> statements;
  for (uint64_t lane = 0; lane < b; ++lane) {
    const auto fixture = make_payment(static_cast<uint32_t>(lane));
    statements.push_back(fixture.statement);
    auto prepared = wallet.compiled().prepare(wallet.statement(fixture.statement));
    issued.push_back(prepared.prove(wallet.witness(fixture.witness), rng));
    input_bytes += issued.back().size();
  }
  const auto pin = wallet_pin(wallet.compiled().digest(), statements);
  auto prepare = [&](size_t i) {
    return wallet.compiled().prepare(wallet.statement(statements[i]));
  };
  const auto start = Clock::now();
  for (size_t i = 0; i < b; ++i)
    if (!prepare(i).verify(issued[i])) return 1;
  const double literal_ms = ms(start);
  auto run = [&](const auto& aggregate, double compile_ms) {
    for (size_t rep = 1; rep <= flags.num("reps"); ++rep) {
      size_t outer_bytes = 0, used = 0;
      const auto proving = Clock::now();
      auto packet = aggregate.prove(pin, issued, prepare, rng, &outer_bytes, &used);
      if (!packet) return 1;
      const double produce_ms = ms(proving);
      const auto verifying = Clock::now();
      const bool ok = aggregate.verify(pin, statements.size(), *packet, prepare);
      const double verify_ms = ms(verifying);
      std::printf("ISSUED_BLOCK outer=%s lanes=%zu depth=%zu rep=%zu wallets_bytes=%zu "
                  "packet_bytes=%zu outer_bytes=%zu paths=%zu literal_verify_ms=%.3f "
                  "compile_ms=%.3f produce_ms=%.3f verify_ms=%.3f accepted=%u\n",
                  flags.on("quadratic") ? "quadratic" : "native", b, d, rep,
                  input_bytes, packet->size(), outer_bytes, used,
                  literal_ms, compile_ms, produce_ms, verify_ms, unsigned(ok));
      std::fflush(stdout);
      if (!ok) return 1;
      if (rep != 1 || !flags.on("check-binding")) continue;
      auto rejected = [&] { return !aggregate.verify(pin, b, *packet, prepare); };
      auto foreign = pin;
      foreign.data[0] ^= 1;
      if (aggregate.verify(foreign, b, *packet, prepare) ||
          aggregate.verify(pin, b + 1, *packet, prepare)) return 1;
      if (b > 1) {
        std::swap(statements.front(), statements.back());
        if (!rejected()) return 1;
        std::swap(statements.front(), statements.back());
      }
      // The residual must fail ordinary wallet verification. Its parsed count
      // and replacement root are independently checked by the block verifier.
      const size_t first_length = u32_of_le(packet->data() + 16);
      const Bytes residual(packet->begin() + 20, packet->begin() + 20 + first_length);
      const auto first = prepare(0);
      if (first.verify(residual)) return 1;
      const auto replay = folding::replay_wallet(first, residual, std::array<size_t, 1>{1},
                                                 folding::PathEncoding::kOmitted);
      if (!replay || replay->at.domains[1].path < 4) return 1;
      const auto& claim = replay->opening(1);
      const auto cut = folding::plan_merkle_cut(claim, d);
      if (!cut) return 1;
      std::vector<size_t> corrupt{16, 20 + first_length - 1, 20 + first_length,
                                  20 + replay->at.domains[1].path - 4, packet->size() - 1};
      if (cut->top)
        corrupt.push_back(20 + first_length + (claim.siblings.size() - d) * Digest::kLength);
      for (size_t at : corrupt) {
        (*packet)[at] ^= 1;
        if (!rejected()) return 1;
        (*packet)[at] ^= 1;
      }
      packet->push_back(0);
      if (!rejected()) return 1;
      packet->resize(packet->size() - 2);
      if (!rejected()) return 1;
      issued.front().back() ^= 1;
      if (aggregate.prove(pin, issued, prepare, rng)) return 1;
      issued.front().back() ^= 1;
      std::puts("ISSUED_BINDING passed");
    }
    return 0;
  };
  if (flags.on("quadratic")) {
    if (b > UINT32_MAX / 256 / d)
      throw bench::UsageError("the quadratic sibling tape must fit the u32 count format");
    const folding::IssuedMerklePacket aggregate(folding::QuadraticMerklePathProof{b, d, terminal}, 1);
    return run(aggregate, 0);  // Public-circuit generation is charged to each prover and verifier.
  }
  const auto compiling = Clock::now();
  HashEnv<P> env;
  System system("issued-block-merkle-paths");
  auto &domain = system.domain(domain_profile<P>(env.hf, env.rsh), "H");
  folding::MerklePathCircuit<F> relation(domain, b, d);
  auto outer = compile(system, mac_profile<P>("issued-block-merkle-paths"));
  folding::IssuedMerkleBlock<F, System::Compiled> aggregate(relation, *outer, 1);
  return run(aggregate, ms(compiling));
}

// The wallet system's proof layout and domain plans, from the compiled
// system alone: the values the signed-wallet folding code reads.
int print_wallet_layout(const bench::Flags& flags) {
  if (bench::apply_common_flags(flags) != P::kId)
    throw bench::UsageError("the signed wallet layout is for --profile v2");
  emu::Env<P> env;
  const auto relation = compile_payment<P>(env, make_payment(0));
  const auto& wallet = relation.typed<WalletSystem>();
  const ProofLayout l = wallet.compiled().proof_layout();
  std::printf("WALLET_LAYOUT seed=%zu late=%zu seal=%zu domains=%zu canonical=%d\n", l.seed,
              l.late_total(), l.seal, l.domains.size(), int(l.coding == ColumnCoding::kCanonical));
  for (size_t d = 0; d < l.domains.size(); ++d) {
    const auto& x = l.domains[d];
    const auto& f = x.zk.fixed;
    const DomainPlan plan = wallet.compiled().compiled_domain(d).plan();
    std::printf("WALLET_DOMAIN %s batch=%zu link=%zu link_gkr=%zu root=%zu sumcheck=%zu packed_m=%zu "
                "extension_m=%zu y_ldt=%zu y_dot=%zu y_quad_0=%zu y_quad_2=%zu nonces=%zu prefix=%zu "
                "opened=%zu sent_rows=%zu full=%zu sub=%zu leaves=%zu path_height=%zu "
                "block_enc=%zu N=%zu k=%zu t=%zu r=%zu nrow=%zu eval_rounds=%zu\n",
                x.name.c_str(), x.batch, x.link, x.link_gkr, f.root, f.sumcheck, f.packed_m,
                f.extension_m, f.y_ldt, f.y_dot, f.y_quad_0, f.y_quad_2, f.nonces, x.prefix(),
                x.zk.opened, x.zk.sent_rows, x.zk.full_bytes, x.zk.subfield_bytes, x.zk.leaves,
                x.zk.path_height, plan.block_enc, plan.N, plan.k, plan.t, plan.r, plan.nrow,
                plan.eval_rounds);
  }
  return 0;
}

int measure_forest(const bench::Flags& flags) {
  if (bench::apply_common_flags(flags) != P::kId)
    throw bench::UsageError("the signed multiproof benchmark uses --profile v2");
  const size_t n = flags.num("lanes"), domain = flags.num("domain");
  if (!n || n > UINT32_MAX || domain > 2)
    throw bench::UsageError("positive wallet count and domain 0 (A), 1 (H) or 2 (both) required");
  emu::Env<P> wallet_env;
  const auto relation = compile_payment<P>(wallet_env, make_payment(0));
  const auto& wallet = relation.typed<WalletSystem>();
  SecureRandomEngine rng;
  std::vector<PaymentStatement<Value>> statements;
  std::vector<Bytes> issued;
  size_t input_bytes = 0;
  auto prepare = [&](size_t i) { return wallet.compiled().prepare(wallet.statement(statements[i])); };
  for (size_t i = 0; i < n; ++i) {
    const auto fixture = make_payment(static_cast<uint32_t>(i));
    statements.push_back(fixture.statement);
    const auto inner = prepare(i);
    auto proof = inner.prove(wallet.witness(fixture.witness), rng);
    if (!inner.verify(proof)) return 1;
    input_bytes += proof.size();
    issued.push_back(std::move(proof));
  }
  const auto pin = wallet_pin(wallet.compiled().digest(), statements);
  using Forest = folding::MerkleForest;
  size_t edges = 0, siblings = 0, outer_bytes = 0;
  double prover_compile_ms = 0, verifier_compile_ms = 0;
  auto with_circuit = [&](const Forest& plan, const Digest& ctx, const std::vector<Digest>& ports,
                          double& compile_ms, auto run) {
    const auto start = Clock::now();
    HashEnv<P> env;
    System system("issued-wallet-multiproofs");
    auto& h = system.domain(domain_profile<P>(env.hf, env.rsh), "H");
    const folding::MerkleForestCircuit<F> circuit(h, plan);
    const auto compiled = compile(system, mac_profile<P>("issued-wallet-multiproofs"));
    compile_ms = ms(start);
    System::Assignment st;
    circuit.statement(st, ctx, ports);
    return run(circuit, compiled->prepare(st));
  };
  auto make_outer = [&](const Forest& plan, const Digest& ctx, const std::vector<Digest>& ports,
                        const std::vector<Digest>& nodes) -> std::optional<Bytes> {
    edges = plan.edges.size();
    siblings = plan.siblings.size();
    return with_circuit(plan, ctx, ports, prover_compile_ms, [&](const auto& circuit, const auto& outer) {
      System::Assignment w;
      circuit.witness(w, nodes);
      auto proof = outer.prove(w, rng);
      outer_bytes = proof.size();
      return proof;
    });
  };
  auto check_outer = [&](const Forest& plan, const Digest& ctx, const std::vector<Digest>& ports,
                         const Bytes& proof) {
    return with_circuit(plan, ctx, ports, verifier_compile_ms,
                        [&](const auto&, const auto& outer) { return outer.verify(proof); });
  };
  const auto start = Clock::now();
  auto packet = folding::IssuedMerkleForest::prove(pin, domain, issued, prepare, make_outer);
  const double prove_ms = ms(start);
  if (!packet) return 1;
  const auto checking = Clock::now();
  if (!folding::IssuedMerkleForest::verify(pin, domain, n, *packet, prepare, check_outer)) return 1;
  const double verify_ms = ms(checking);
  std::printf("ISSUED_FOREST lanes=%zu domain=%zu wallets_bytes=%zu packet_bytes=%zu outer_bytes=%zu "
              "siblings=%zu edges=%zu prove_ms=%.3f verify_ms=%.3f prover_compile_ms=%.3f "
              "verifier_compile_ms=%.3f accepted=1\n", n, domain, input_bytes, packet->size(), outer_bytes,
              siblings, edges, prove_ms, verify_ms, prover_compile_ms, verifier_compile_ms);
  std::fflush(stdout);
  if (flags.on("check-binding")) {
    packet->back() ^= 1;
    if (folding::IssuedMerkleForest::verify(pin, domain, n, *packet, prepare, check_outer)) return 1;
  }
  return 0;
}
}  // namespace
}  // namespace proofs::gordiehowe::examples::signed_payment_bench

int main(int argc, char **argv) {
  using namespace proofs;
  return bench::run_commands(argc, argv, "Aggregate signed V2 wallet proof paths.", {
    {"bench", "prove and verify a block of previously issued wallets",
     [](bench::Flags &f) {
       bench::add_common_flags(f);
       f.flag("lanes", "4", "number of wallets").flag("depth", "4", "selected path length")
           .flag("terminal-cells", "16", "maximum field cells disclosed at either terminal")
           .flag("reps", "1", "aggregate repetitions").toggle("check-binding", "run rejection cases")
           .toggle("quadratic", "prove the selected SHA-256 paths with the two-field aggregate");
     }, gordiehowe::examples::signed_payment_bench::measure_issued},
    {"multiproof", "prove all Merkle authentication nodes of selected domains in a common GH proof",
     [](bench::Flags& f) {
       bench::add_common_flags(f);
       f.flag("lanes", "1", "number of issued signed wallets")
           .flag("domain", "1", "native inner commitment domains (0 for A, 1 for H, 2 for both)")
           .toggle("check-binding", "check rejection after changing the outer proof");
     }, gordiehowe::examples::signed_payment_bench::measure_forest},
    {"rs", "measure shared interpolation on issued wallet verifier traces",
     [](bench::Flags& f) {
       bench::add_common_flags(f);
       f.flag("lanes", "4", "number of issued wallets")
           .flag("terminal-cells", "16", "maximum field cells disclosed at either terminal")
           .flag("proof-out", "", "save the first verified endpoint proof to this path")
           .flag("reps", "3", "measurement repetitions")
           .toggle("compact-switch", "use subfield openings, variable row counts and short terminal columns")
           .toggle("omit-terminal-coordinate", "recover one field element per final sampled column from the disclosed child")
           .toggle("prove-endpoints", "prove the committed interpolation traces of the issued wallets");
     }, gordiehowe::examples::signed_payment_bench::issued_rs::run},
    {"padding", "check the two public SHA-256 continuations against each issued wallet",
     [](bench::Flags& f) {
       bench::add_common_flags(f);
       f.flag("lanes", "1", "number of independently issued wallets")
           .flag("reps", "3", "repetitions of the public hash computations");
     }, gordiehowe::examples::signed_payment_bench::measure_public_padding},
    {"openings", "authenticate both complete public Merkle openings from each signed wallet",
     [](bench::Flags& f) {
       bench::add_common_flags(f);
       f.flag("lanes", "1", "number of independently issued wallets")
           .flag("reps", "3", "repetitions of public opening verification");
     }, gordiehowe::examples::signed_payment_bench::measure_public_openings},
    {"packed-opening", "open a multilinear claim on committed signed-wallet bytes only",
     [](bench::Flags& f) {
       bench::add_common_flags(f);
       f.flag("lanes", "1", "number of independently issued wallets")
           .flag("proof-out", "", "save just the verified bit opening, excluding root and target");
     }, gordiehowe::examples::signed_payment_bench::measure_packed_opening},
    {"wallet-layout", "print the signed wallet system's proof layout and domain plans",
     [](bench::Flags& f) { bench::add_common_flags(f); },
     gordiehowe::examples::signed_payment_bench::print_wallet_layout},
    {"private-leaves", "prove and verify a standalone block of signed wallets with private binary openings",
     [](bench::Flags& f) {
       bench::add_common_flags(f);
       f.flag("program-out", "", "export the complete pinned program after verifying a saved aggregate")
           .toggle("print-context", "print the verified program, wallet and disclosed-prefix digests")
           .flag("lanes", "1", "number of independently issued wallets")
           .flag("h-leaves", "1", "number of complete private H queries per wallet")
           .flag("terminal-cells", "4096", "maximum cells disclosed at either terminal")
           .flag("rate-denominator", "0", "0 for fixed 178 queries or 2, 4, 8, 16, 32 for per-stage RS query budgets")
           .flag("reps", "1", "repetitions after native wallet issuance")
           .flag("proof-out", "", "save the complete verified aggregate packet")
           .flag("leaf-rows-out", "", "export a private column's 112 rows from issuance or saved-file verification")
           .flag("leaf-rows-index", "0", "zero-based private column to export in wallet and query order")
           .flag("statements-out", "", "save the ordered 1344-byte public payment statements")
           .flag("verify-in", "", "verify this aggregate file without issuing or reading any wallet proofs")
           .flag("wallet-list", "", "aggregate existing proofs, one path per line relative to this list")
           .flag("statements-in", "", "ordered public key and payment ID bytes for the supplied proofs or aggregate")
           .toggle("native-h", "prove every binary opening in batches with the native GH circuit")
           .toggle("plan", "check packed wallet dimensions without compiling the circuit or issuing proofs")
           .toggle("packed-rounds", "also prove the early GKR round messages and challenge generation")
           .toggle("packed-wallet", "aggregate both fields, all responses and both Merkle paths")
           .toggle("packed-h", "prove all binary openings with a streamed packed-bit proof")
           .flag("batch-wallets", "16", "wallets per H proof, default all for packed-h and at most 16 for native-h")
           .toggle("leaf-only", "prove only the hidden binary columns using their difference from native public replay")
           .toggle("compact-switch", "use subfield openings, variable row counts and short terminal columns")
           .toggle("omit-terminal-coordinate", "recover one field element per final sampled column from the disclosed child")
           .toggle("check-binding", "check rejection of changes to the public statements and standalone packet");
     }, gordiehowe::examples::signed_payment_bench::measure_private_leaves},
    {"layout", "check public run headers against signed wallets and prove their committed packet layout",
     [](bench::Flags& f) {
       bench::add_common_flags(f);
       f.flag("lanes", "1", "number of issued wallets")
           .flag("path-depth", "0", "SHA path edges per wallet on the committed packet tape")
           .flag("proof-out", "", "save the verified packet-layout proof to this path")
           .flag("terminal-cells", "4096", "maximum field cells disclosed at either terminal")
           .toggle("responses", "bind the four RS codewords to the original 16-byte wallet response elements")
           .toggle("columns", "decode every sent A and H column element on the committed packet tape")
           .toggle("decode", "check the signed wallet's complete byte encoding, including columns and phase ranges")
           .toggle("sumcheck", "also prove both opening sumchecks against the challenge ports from accepted wallet replay")
           .toggle("opened-columns", "also prove every omitted R and fstar value against accepted-wallet column claims")
           .toggle("batch-seeds", "regenerate both batches from two public transcript digests and the committed seed")
           .flag("batch-prefix", "keys", "supply the batch keys, disclose roots for A, or disclose the A response for both")
           .flag("h-leaves", "0", "hash this many complete binary-field wallet leaves, with private reconstructed entries")
           .toggle("public-trees", "reconstruct and authenticate both complete multiproofs from disclosed wallet tails")
           .toggle("check-binding", "test rejection of a changed batch key and inconsistent wallet seeds")
           .toggle("prove", "prove the framing and length controls on the complete two-field packet tape");
     }, gordiehowe::examples::signed_payment_bench::measure_layout}});
}
