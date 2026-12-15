// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_SHA_ROWS_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_FOLDING_PACKED_SHA_ROWS_H_

#include "gordiehowe/folding/packed_binary_rows.h"
#include "gordiehowe/folding/quadratic_sha256.h"
#include "gordiehowe/lib/keccak.h"

namespace proofs::gordiehowe::folding {

// Row ports are 32 incoming state bytes, 64 message bytes and 32
// outgoing state bytes. All connections between invocations are linear.
// The same reduction covers leaves, internal nodes and transcript segments.
// For the optional early rounds, one row fits three SHA compressions
// and the first cSHAKE block for a private 32-byte challenge key.
template <bool Rounds>
class PackedHashRows : private PackedBinaryRows<Rounds ? 18 : 16> {
  static constexpr size_t kBits = Rounds ? 18 : 16;
  using Base = PackedBinaryRows<kBits>;
  using Base::draw;
  using Base::f_;
  using Base::finish;
  using Base::fold;
  using Base::kSize;
  using Base::kWords;
  using Base::line;
  using typename Base::Digest;
  using typename Base::E;
  using typename Base::F;
  using typename Base::Vec;

 public:
  static constexpr size_t kSha = Rounds ? 3 : 1, kPorts = Rounds ? 3840 : 1024, kRowWords = kWords;
  static constexpr size_t kXofBase = size_t{1} << 31;
  using Xof = std::array<uint8_t, 96>;
  static size_t count(size_t blocks) { return (blocks + kSha - 1) / kSha; }
  using Block = std::array<uint8_t, 128>;
  struct Linear {
    // The prover folds the table as the challenges arrive. The verifier
    // already knows the fold point when it visits the public wiring.
    Vec weights, factors;
    E target{};
    explicit Linear(size_t n, Vec scale = {}) : weights(kPorts * n), factors(std::move(scale)) {}
    void add(const F& f, size_t dst, E weight) {
      if constexpr (Rounds) {
        // Logical addresses index separate SHA and XOF port arrays.
        if (dst < 8 * kXofBase)
          dst = dst / 3072 * kPorts + dst % 3072;
        else {
          dst -= 8 * kXofBase;
          dst = dst / 768 * kPorts + 3072 + dst % 768;
        }
      }
      if (factors.empty())
        f.add(weights[dst], weight);
      else
        f.add(weights[dst % kPorts], f.mulf(weight, factors[dst / kPorts]));
    }
  };
  static std::vector<uint32_t> encode(std::span<const Block> blocks,
                                      std::span<const Xof> xofs = {}) {
    const auto& s = shape();
    const size_t n = count(blocks.size());
    const size_t size = std::bit_ceil(n);
    check(Rounds ? !xofs.empty() && xofs.size() <= n : xofs.empty(), "bad XOF count");
    check(size && blocks.size() && size <= StreamedWordCommitment::kMaxWords / kWords,
          "invalid SHA count");
    std::vector<uint32_t> tape(size * kWords);
    parallel::for_chunks(n, parallel::grain_for(n, parallel::kChunks),
                         [&](size_t begin, size_t end) {
                           std::vector<uint8_t> bit(kSize + 2);
                           bit[kSize] = 1;
                           for (size_t row = begin; row < end; ++row) {
                             auto load = [&](size_t base, const auto& data) {
                               for (size_t j = 0; j < data.size() * 8; ++j)
                                 bit[base + j] = (data[j / 8] >> (j % 8)) & 1;
                             };
                             for (size_t i = 0; i < kSha; ++i)
                               load(i * 1024, blocks[std::min(kSha * row + i, blocks.size() - 1)]);
                             if constexpr (Rounds) load(3072, xofs[std::min(row, xofs.size() - 1)]);
                             size_t at = 0;
                             for (size_t j = 0; j < s.ends.size(); ++j) {
                               uint8_t y = 0;
                               for (; at < s.ends[j]; ++at) {
                                 const auto [l, r] = s.products[at];
                                 y ^= bit[l] & bit[r];
                               }
                               bit[kPorts + j] = y;
                             }
                             auto* out = tape.data() + row * kWords;
                             for (size_t j = 0; j < kSize; ++j)
                               out[j / 32] |= uint32_t(bit[j]) << (j % 32);
                           }
                         });
    for (size_t row = n; row < size; ++row)
      std::copy_n(tape.data() + (n - 1) * kWords, kWords, tape.data() + row * kWords);
    return tape;
  }

  // Generate only adds coefficients for the first count rows. All of
  // its random scalars must be drawn before entering this reduction.
  template <class Generate>
  bool run(AggregateIO& io, const Digest& root, std::span<const uint32_t> tape, size_t count,
           Generate generate) const {
    if (count < 2 || count > StreamedWordCommitment::kMaxWords / kWords) return false;
    const size_t n = std::bit_ceil(count);
    if (!std::has_single_bit(n) || n < 2 || !StreamedWordCommitment::valid(n * kWords) ||
        (io.proving() && tape.size() != n * kWords))
      return false;
    const auto g =
        io.transcript.draw([&](AggregatePoint& p) { return aggregate_vector(f_, p, kBits); });
    const auto a = io.transcript.draw(
        [&](AggregatePoint& p) { return aggregate_vector(f_, p, std::countr_zero(n)); });
    if (!io.valid()) return false;
    const Vec gate = aggregate_eq(f_, g);
    // Divide each port row by its nonzero selector weight, so that
    // interpolating the two endpoint claims recovers the global claim.
    for (auto x : a)
      if (x == f_.zero() || x == f_.one()) return false;
    auto inv = batch_invert(f_, aggregate_eq(f_, a));
    Linear lin(io.proving() ? n : 0);
    auto& w = lin.weights;
    if (io.proving()) {
      if (!generate(lin)) return false;
      parallel::for_each(count, parallel::grain_for(count, parallel::kChunks), [&](size_t row) {
        for (auto& x : std::span(w).subspan(row * kPorts, kPorts)) f_.mul(x, inv[row]);
      });
      Vec().swap(inv);
    }
    E initial{}, claim{};
    Vec z;
    for (size_t half = n / 2; half; half /= 2) {
      std::array<E, 3> msg{};
      if (io.proving()) {
        const Vec prefix = aggregate_eq(f_, z);
        const Vec suffix = aggregate_eq(f_, std::span(a).subspan(z.size() + 1));
        // Padding repeats a valid row with no public weights. A whole
        // pair of padding subtrees has zero endpoints and zero slope.
        const auto pairs = (count + 2 * prefix.size() - 1) / (2 * prefix.size());
        const auto grain = parallel::grain_for(pairs, parallel::kChunks);
        std::vector<std::array<E, 3>> sums(parallel::chunks(pairs, grain));
        parallel::for_chunks(pairs, grain, [&](size_t begin, size_t end) {
          Vec x, y, delta(kPorts);
          auto& sum = sums[begin / grain];
          for (size_t j = begin; j < end; ++j) {
            fold(x, tape, 2 * j * prefix.size(), prefix);
            fold(y, tape, (2 * j + 1) * prefix.size(), prefix);
            auto lo = std::span(w).subspan(2 * j * kPorts, kPorts);
            auto hi = std::span(w).subspan((2 * j + 1) * kPorts, kPorts);
            const E l = evaluate(gate, x, lo, false, z.empty());
            const E r = evaluate(gate, y, hi, false, z.empty());
            for (size_t i = 0; i < kSize; ++i) f_.add(x[i], y[i]);
            for (size_t i = 0; i < kPorts; ++i) delta[i] = f_.addf(lo[i], hi[i]);
            const E c = evaluate(gate, x, delta, true, false);
            f_.add(sum[0], f_.mulf(suffix[j], l));
            f_.add(sum[1], f_.mulf(suffix[j], r));
            f_.add(sum[2], f_.mulf(suffix[j], c));
          }
        });
        for (const auto& sum : sums)
          for (size_t i = 0; i < 3; ++i) f_.add(msg[i], sum[i]);
      }
      if (!io.array(f_, msg)) return false;
      const auto check = switch_line(f_, msg[0], msg[1], a[z.size()]);
      if (z.empty())
        initial = check;
      else if (check != claim)
        return false;
      const E r = draw(io);
      if (!io.valid()) return false;
      z.push_back(r);
      claim = line(msg[0], msg[1], msg[2], r);
      if (io.proving())
        for (size_t j = 0; j < half; ++j)
          for (size_t i = 0; i < kPorts; ++i)
            w[j * kPorts + i] =
                switch_line(f_, w[2 * j * kPorts + i], w[(2 * j + 1) * kPorts + i], r);
    }
    if (io.proving()) {
      Vec(w.begin(), w.begin() + kPorts).swap(w);
    } else {
      // The first equality is independent of later messages. Defer
      // checking it until the public form is generated at z. Only the
      // ratios eq(z,row)/eq(a,row) and a single port row are live.
      const auto eq = aggregate_eq(f_, z);
      for (size_t i = 0; i < n; ++i) f_.mul(inv[i], eq[i]);
      lin = Linear(1, std::move(inv));
      if (!generate(lin)) return false;
      Vec().swap(lin.factors);
    }
    if (initial != lin.target) return false;
    const auto& s = shape();
    return finish(io, tape, root, z, claim, [&](auto visit) {
      size_t at = 0;
      for (size_t j = 0; j < s.ends.size(); ++j) {
        for (; at < s.ends[j]; ++at) {
          auto [l, r] = s.products[at];
          visit(l, r, gate[j]);
        }
        visit(kPorts + j, kSize, gate[j]);
      }
      for (size_t j = 0; j < s.outputs.size(); ++j) {
        const auto a = gate[s.ends.size() + j];
        visit(s.outputs[j].first, kSize, a);
        visit(s.outputs[j].second, kSize, a);
      }
      for (size_t j = 0; j < kPorts; ++j) visit(j, kSize, w[j]);
    });
  }

 private:
  struct Shape {
    std::vector<std::pair<uint32_t, uint32_t>> products;
    std::vector<uint32_t> ends;
    std::vector<std::pair<uint32_t, uint32_t>> outputs;
    Shape() {
      AggregateFieldProgram<F> program{};
      QuadraticSHA256 sha(program);
      for (size_t i = 0; i < kPorts; ++i) sha.add_wire(false);
      auto slot = [](size_t j) { return j < 2 ? kSize + j : j - 2; };
      for (size_t i = 0; i < kSha; ++i) {
        QuadraticSHA256::Bits iv;
        std::array<size_t, 512> msg;
        for (size_t j = 0; j < 256; ++j) iv[j] = 2 + 1024 * i + j;
        for (size_t j = 0; j < 512; ++j) msg[j] = 2 + 1024 * i + 256 + j;
        auto digest = sha.compression(iv, msg);
        for (size_t j = 0; j < 256; ++j) outputs.emplace_back(slot(digest[j]), 1024 * i + 768 + j);
      }
      for (const auto& c : program.corners) {
        check(c.equation == ends.size(), "SHA gate order");
        if (c.left == kPorts + 2 + ends.size() && c.right == 0)
          ends.push_back(products.size());
        else
          products.emplace_back(slot(c.left), slot(c.right));
      }
      check(ends.size() == program.equations, "SHA template dimensions");
      if constexpr (Rounds) xof();
      check(kPorts + ends.size() <= kSize && outputs.size() + ends.size() <= kSize,
            "packed hash template size");
    }
    // bytepad(encode_string("") || encode_string(S), 136) depends only
    // on the native customization. Specialize its permutation to constants.
    // The remaining input is 32 key bytes, 32 seed bytes and cSHAKE padding.
    void xof() {
      namespace keccak = lib::keccak;
      using Wire = uint32_t;
      constexpr Wire start = 3 * 1024;
      std::array<uint64_t, 25> state{};
      auto put = [&](size_t i, uint8_t byte) { state[i / 8] ^= uint64_t(byte) << (8 * (i % 8)); };
      constexpr size_t len = sizeof(kFSXOFCustomization) - 1;
      static_assert(len * 8 < 256);
      put(0, 1);
      put(1, 136);
      put(2, 1);
      put(4, 1);
      put(5, 8 * len);
      for (size_t j = 0; j < len; ++j) put(6 + j, kFSXOFCustomization[j]);
      for (size_t t = 0; t < 24; ++t) keccak::keccak_round_lanes(state.data(), t);
      put(64, 0x04);
      put(135, 0x80);
      auto term = [&](Wire left, Wire right = kSize) { products.emplace_back(left, right); };
      auto gate = [&]() -> Wire {
        ends.push_back(products.size());
        return kPorts + ends.size() - 1;
      };
      std::array<Wire, 1600> a, b;
      std::array<Wire, 320> c;
      for (size_t i = 0; i < a.size(); ++i) {
        const bool fixed = (state[i / 64] >> (i % 64)) & 1;
        if (i >= 512)
          a[i] = kSize + !fixed;
        else if (!fixed)
          a[i] = start + i;
        else {
          term(start + i);
          term(kSize);
          a[i] = gate();
        }
      }
      for (size_t t = 0; t < 24; ++t) {
        // Theta, then rho and pi by permuting the wire numbers.
        for (size_t j = 0; j < 320; ++j) {
          for (size_t y = 0; y < 5; ++y) term(a[j + 320 * y]);
          c[j] = gate();
        }
        for (size_t y = 0; y < 5; ++y)
          for (size_t x = 0; x < 5; ++x)
            for (size_t z = 0; z < 64; ++z) {
              term(a[64 * (5 * y + x) + z]);
              term(c[64 * ((x + 4) % 5) + z]);
              term(c[64 * ((x + 1) % 5) + (z + 63) % 64]);
              b[64 * (y + 5 * ((2 * x + 3 * y) % 5)) + (z + keccak::kRho[x][y]) % 64] = gate();
            }
        // Chi and iota share one quadratic gate for each output bit.
        for (size_t y = 0; y < 5; ++y)
          for (size_t x = 0; x < 5; ++x)
            for (size_t z = 0; z < 64; ++z) {
              const size_t j = 64 * (5 * y + x) + z;
              const auto u = b[64 * (5 * y + (x + 1) % 5) + z],
                         v = b[64 * (5 * y + (x + 2) % 5) + z];
              term(b[j]);
              term(v);
              term(u, v);
              if (j < 64 && ((keccak::kRoundConstants[t] >> z) & 1)) term(kSize);
              a[j] = gate();
            }
      }
      for (size_t j = 0; j < 256; ++j) outputs.emplace_back(a[j], start + 512 + j);
    }
  };
  static const Shape& shape() {
    static const Shape s;
    return s;
  }
  E evaluate(const Vec& gate, Vec& v, std::span<const E> weights, bool leading,
             bool original) const {
    const auto& s = shape();
    typename F::Accum acc{};
    for (size_t i = 0; i < kPorts; ++i) f_.mac(acc, v[i], weights[i]);
    // The original rows are honest SHA executions. The verifier checks
    // the terminal matrix on the committed row, including every output.
    if (original) return f_.reduce(acc);
    v.resize(kSize + 2, f_.zero());
    v[kSize] = leading ? f_.zero() : f_.one();
    size_t at = 0;
    for (size_t j = 0; j < s.ends.size(); ++j) {
      auto y = leading ? f_.zero() : v[kPorts + j];
      for (; at < s.ends[j]; ++at) {
        const auto [l, r] = s.products[at];
        if (r == kSize) {
          if (!leading) f_.add(y, v[l]);
        } else
          f_.add(y, f_.mulf(v[l], v[r]));
      }
      f_.mac(acc, gate[j], y);
    }
    if (!leading)
      for (size_t j = 0; j < s.outputs.size(); ++j)
        f_.mac(acc, gate[s.ends.size() + j],
               f_.addf(v[s.outputs[j].first], v[s.outputs[j].second]));
    return f_.reduce(acc);
  }
};

using PackedShaRows = PackedHashRows<false>;
using PackedTranscriptRows = PackedHashRows<true>;
}  // namespace proofs::gordiehowe::folding
#endif
