// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SIGNED_PRIVATE_LEAF_EXPORT_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_BENCH_HASH_COMPARISONS_SIGNED_PRIVATE_LEAF_EXPORT_H_

#include <fstream>
#include <iomanip>

#include "gordiehowe/folding/signed_wallet_private_leaf_block.h"

namespace proofs::gordiehowe::examples::signed_payment_bench {

// A streaming export uses the exact pin serialization, so sha256sum on
// this file gives the program digest accepted by the fresh verifier.
class AggregateProgramFile {
 public:
  explicit AggregateProgramFile(const std::string& path) : out_(path, std::ios::binary) {}
  void Update(const uint8_t* bytes, size_t size) {
    hash_.Update(bytes, size);
    out_.write(reinterpret_cast<const char*>(bytes), size);
  }
  void Update8(uint64_t x) {
    uint8_t bytes[8];
    u64_to_le(bytes, x);
    Update(bytes, sizeof(bytes));
  }
  bool write(const folding::AggregateProgram& program, const folding::AggregateDigest& expected) {
    if (!out_) return false;
    program.write_pin_input(*this);
    folding::AggregateDigest digest;
    hash_.DigestData(digest.data);
    out_.close();
    return out_.good() && digest == expected;
  }
 private:
  std::ofstream out_;
  SHA256 hash_;
};

// The external checker receives row addresses and the raw corners read
// from the same compiled program that the standalone verifier hashes.
inline bool export_private_leaf_rows(const std::string& path,
    const folding::SignedWalletPrivateLeafBlock::RowEvidence& e) {
  std::ofstream out(path);
  if (!out || e.rows.size() != 112) return false;
  const GF2_128<> inner;
  const GF2_256<> outer;
  auto hex = [&]<class F>(const F& field, const typename F::Elt& x) {
    std::array<uint8_t,F::kBytes> bytes;
    field.to_bytes_field(bytes.data(),x);
    out << std::hex << std::setfill('0');
    for (auto b : bytes) out << std::setw(2) << unsigned(b);
    out << std::dec;
  };
  auto numbers = [&](const char* name, const auto& xs) {
    out << name;
    for (auto x : xs) out << ' ' << x;
    out << '\n';
  };
  auto scalars = [&](const char* name, const auto& xs) {
    out << name;
    for (const auto& x : xs) { out << ' '; hex(inner,x); }
    out << '\n';
  };
  out << "GH_PRIVATE_LEAF_ROWS_V1\nleaf " << e.lane << ' ' << e.ordinal << ' '
      << e.nonce_offset << ' ' << e.nonce_bit << ' ' << e.first_word_bit << '\n';
  numbers("slots",e.slots);
  numbers("nonce_cells",e.nonce_cells);
  scalars("base",std::array{e.baseline.r,e.baseline.fstar});
  scalars("r_coeff",e.r_coeff);
  scalars("beta",e.beta);
  for (size_t i = 0; i < e.sources.size(); ++i) {
    const auto& s = e.sources[i];
    out << "S " << i << ' ' << s.offset << ' ' << s.short_word << ' '
        << e.values[i] << ' ' << e.inverses[i] << '\n';
  }
  numbers("affine_rows",e.affine_rows);
  numbers("word_rows",e.word_rows);
  numbers("canonical_rows",e.canonical_rows);
  size_t index = 0;
  auto rows = [&](const auto& ids) {
    for (const size_t id : ids) {
      const auto& corners = e.rows[index++];
      out << "R " << id << ' ' << corners.size();
      for (const auto& c : corners) {
        if (c.equation != id) return false;
        out << ' ' << c.left << ' ' << c.right << ' ';
        hex(outer,c.coefficient);
      }
      out << '\n';
    }
    return true;
  };
  if (!rows(e.affine_rows) || !rows(e.word_rows) || !rows(e.canonical_rows)) return false;
  out.close();
  return out.good();
}

}  // namespace proofs::gordiehowe::examples::signed_payment_bench
#endif
