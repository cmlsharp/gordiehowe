// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Pure SLH-DSA-SHAKE-128s verification (FIPS 205, Algorithms 8, 11, 13,
// 17, 20 and 24). The program is evaluated on GordieHowe Bit expressions
// or, in tests, on bits hashed by OpenSSL. The instruction schedule depends
// only on public lengths. All bit strings number the low bit of a byte first.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHAKE128S_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHAKE128S_H_

#include <cstddef>
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <vector>

namespace proofs::gordiehowe::examples::slh_dsa {

inline constexpr size_t kN = 16, kD = 7, kHp = 9, kA = 12, kK = 14;
inline constexpr size_t kChains = 35, kKeyBytes = 2 * kN;
inline constexpr size_t kSigBytes = (1 + kK * (1 + kA) + kD * (kChains + kHp)) * kN;
inline constexpr size_t kFrontBytes = (1 + kK * (1 + kA)) * kN;
inline constexpr size_t kLayerBytes = (kChains + kHp) * kN;
static_assert(kSigBytes == 7856 && kFrontBytes + kD * kLayerBytes == kSigBytes);

template <class Bits>
struct State {
  Bits node, tree, leaf;
};

template <class Backend>
class Verify128s {
  using Bits = typename Backend::Bits;

 public:
  explicit Verify128s(Backend &op) : op_(op), zero_(op.bytes(std::vector<uint8_t>(12))) {
    for (uint8_t i = 0; i < kChains; ++i) words_.push_back(op_.bytes({0, 0, 0, i}));
  }

  // H_msg includes the pure-mode octet and the one-octet context length.
  // MSG and CTX can both be empty (represented by the absent pointer).
  Bits root(const Bits &pk, const Bits &sig, const Bits *msg, const Bits *ctx) {
    if (sig.size() != 8 * kSigBytes)
      throw std::invalid_argument("SLH-DSA-SHAKE-128s signature length");
    State<Bits> s = front(pk, sig.slice(0, 8 * kFrontBytes), msg, ctx);
    for (size_t layer = 0; layer < kD; ++layer) {
      const size_t first = 8 * (kFrontBytes + layer * kLayerBytes);
      s = xmss(pk, words_[layer], s, sig.slice(first, first + 8 * kLayerBytes));
    }
    return s.node;
  }

  State<Bits> front(const Bits &pk, const Bits &sig, const Bits *msg, const Bits *ctx) {
    if (pk.size() != 8 * kKeyBytes || sig.size() != 8 * kFrontBytes ||
        (ctx && (ctx->size() % 8 || ctx->size() / 8 > 255)) || (msg && msg->size() % 8))
      throw std::invalid_argument("SLH-DSA-SHAKE-128s input length");
    const Bits seed = pk.slice(0, 8 * kN);
    Reader next{sig};
    Bits stream =
        next().concat(pk).concat(op_.bytes({0, uint8_t(ctx ? ctx->size() / 8 : 0)}));
    if (ctx) stream = stream.concat(*ctx);
    if (msg) stream = stream.concat(*msg);
    const Bits digest = op_.shake(stream, 30);
    // 21 digest bytes, then 54 low tree bits in seven bytes, then nine
    // low leaf bits in two bytes. base_2b reads its groups high bit first.
    Bits tree = number(digest, 21 * 8 + 2, 54);
    Bits leaf = number(digest, 28 * 8 + 7, kHp);
    Bits addr = words_[0].concat(be(tree, 12));
    const Bits keypair = be(leaf, 4);
    const Bits fors = seed.concat(addr).concat(words_[3]).concat(keypair);
    std::vector<Bits> roots;
    for (size_t i = 0; i < kK; ++i) {
      const Bits ix = number(digest, kA * i, kA)
                          .concat(words_[i].slice(24, 28));  // i * 4096 + leaf index
      Bits node = op_.shake(fors.concat(words_[0]).concat(be(ix, 4)).concat(next()), kN);
      roots.push_back(path(node, ix, kA, fors, next));
    }
    Bits node = op_.shake(seed.concat(addr)
                              .concat(words_[4])
                              .concat(keypair)
                              .concat(zero_.slice(0, 64))
                              .concat(join(roots)),
                          kN);
    return {node, tree, leaf};
  }

  State<Bits> xmss(const Bits &pk, const Bits &layer_word, const State<Bits> &s,
                   const Bits &sig) {
    if (sig.size() != 8 * kLayerBytes) throw std::invalid_argument("XMSS signature length");
    Reader next{sig};
    const Bits prefix = pk.slice(0, 8 * kN).concat(layer_word).concat(be(s.tree, 12));
    const Bits kp = be(s.leaf, 4);
    const Bits chain_addr = prefix.concat(words_[0]).concat(kp);
    const auto digits = wots_digits(s.node);
    std::vector<Bits> ends;
    for (size_t i = 0; i < kChains; ++i)
      ends.push_back(chain(chain_addr.concat(words_[i]), next(), digits[i]));
    Bits node = op_.shake(
        prefix.concat(words_[1]).concat(kp).concat(zero_.slice(0, 64)).concat(join(ends)),
        kN);
    // setTypeAndClear(TREE) clears the keypair word.
    node = path(node, s.leaf, kHp, prefix.concat(words_[2]).concat(words_[0]), next);
    return {node, s.tree.slice(kHp, 54).concat(zero_.slice(0, kHp)), s.tree.slice(0, kHp)};
  }

  // A hidden digit d selects the chain suffix [d,15). Inject the private
  // signature block at its actual starting address. Prefix hashes are
  // dummy work, and d=15 selects the signature as the endpoint directly.
  Bits chain(const Bits &prefix, const Bits &sig, const Bits &digit) {
    Bits value = sig;
    for (size_t step = 0; step < 15; ++step) {
      if (step) value = op_.wire(equal_digit(digit, step).mux(sig, value));
      value = op_.shake(prefix.concat(words_[step]).concat(value), kN);
    }
    return op_.wire(equal_digit(digit, 15).mux(sig, value));
  }

 private:
  struct Reader {
    const Bits &sig;
    size_t offset = 0;
    Bits operator()() {
      const size_t start = offset;
      offset += 8 * kN;
      return sig.slice(start, offset);
    }
  };
  Backend &op_;
  Bits zero_;
  std::vector<Bits> words_;

  // The integer formed by LEN consecutive bits in the FIPS big-endian
  // stream starting at bit START, represented least significant bit first.
  static Bits number(const Bits &s, size_t start, size_t len) {
    std::vector<size_t> ix(len);
    for (size_t i = 0; i < len; ++i) {
      const size_t b = start + len - 1 - i;
      ix[i] = 8 * (b / 8) + 7 - b % 8;
    }
    return s.reindex(ix);
  }

  // FIPS toByte(x, bytes), including left zero padding of the 96-bit ADRS tree.
  Bits be(Bits x, size_t bytes) const {
    if (x.size() < 8 * bytes) x = x.concat(zero_.slice(0, 8 * bytes - x.size()));
    std::vector<size_t> ix(8 * bytes);
    for (size_t i = 0; i < ix.size(); ++i) ix[i] = 8 * (bytes - 1 - i / 8) + i % 8;
    return x.reindex(ix);
  }

  static Bits join(std::vector<Bits> xs) {
    // A balanced concatenation also keeps the circuit view depth logarithmic.
    while (xs.size() > 1) {
      std::vector<Bits> pairs;
      for (size_t i = 0; i < xs.size(); i += 2)
        pairs.push_back(i + 1 < xs.size() ? xs[i].concat(xs[i + 1]) : xs[i]);
      xs = std::move(pairs);
    }
    return xs.at(0);
  }

  template <class Next>
  Bits path(Bits node, const Bits &index, size_t height, const Bits &prefix, Next &next) {
    for (size_t j = 0; j < height; ++j) {
      const Bits sibling = next();
      // One conditional swap, shared between both child positions.
      const Bits swap = op_.wire(index.at(j) & (node + sibling));
      const Bits parent =
          j + 1 == index.size() ? words_[0] : be(index.slice(j + 1, index.size()), 4);
      node = op_.shake(prefix.concat(words_[j + 1])
                           .concat(parent)
                           .concat(node + swap)
                           .concat(sibling + swap),
                       kN);
    }
    return node;
  }

  Bits equal_digit(const Bits &d, size_t v) const {
    Bits out = (v & 1) ? d.at(0) : ~d.at(0);
    for (size_t i = 1; i < 4; ++i) out = out & ((v >> i) & 1 ? d.at(i) : ~d.at(i));
    return out;
  }

  // The two equal-width unsigned operands are little-endian bit strings.
  Bits add(const Bits &a, const Bits &b) {
    Bits carry = zero_.at(0);
    std::vector<Bits> sum;
    for (size_t i = 0; i < a.size(); ++i) {
      const Bits x = a.at(i), y = b.at(i), prop = x + y;
      sum.push_back((prop + carry).flat());
      carry = (x & y) + (prop & carry);
    }
    sum.push_back(carry.flat());
    return op_.wire(join(sum));
  }

  std::vector<Bits> wots_digits(const Bits &message) {
    std::vector<Bits> ds, sums;
    for (size_t i = 0; i < 2 * kN; ++i) {
      ds.push_back(number(message, 4 * i, 4));
      sums.push_back(~ds.back());  // 15 - digit
    }
    while (sums.size() > 1) {
      std::vector<Bits> pairs;
      for (size_t i = 0; i < sums.size(); i += 2)
        pairs.push_back(add(sums[i], sums[i + 1]));
      sums = std::move(pairs);
    }
    // 0 <= checksum <= 480. Its three big-endian nibbles implement
    // base_2b(toByte(checksum << 4, 2), 4, 3).
    const Bits padded = sums[0].concat(zero_.slice(0, 3));
    for (size_t i : {8u, 4u, 0u}) ds.push_back(padded.slice(i, i + 4));
    return ds;
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_SHAKE128S_H_
