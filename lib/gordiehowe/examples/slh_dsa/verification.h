// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Pure SLH-DSA verification (FIPS 205, Algorithms 8, 11, 13,
// 17, 20 and 24). The program is evaluated on GordieHowe Bit expressions
// or, in tests, on bits hashed by OpenSSL. The instruction schedule depends
// only on public lengths. All bit strings number the low bit of a byte first.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_VERIFICATION_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_VERIFICATION_H_

#include <bit>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

#include "gordiehowe/examples/slh_dsa/parameters.h"
#include "gordiehowe/examples/slh_dsa/wots_schedule.h"

namespace proofs::gordiehowe::examples::slh_dsa {

enum class WotsLayout { kGrouped, kScalar };

template <class Bits>
struct State {
  Bits node, tree, leaf;
};

template <class Backend>
class Verification {
  using Bits = typename Backend::Bits;

 public:
  explicit Verification(Backend &op, Parameters params = kShake128s, bool cache_seed = true,
                        WotsSchedule schedule = WotsSchedule::Full,
                        WotsLayout layout = WotsLayout::kGrouped)
      : op_(op),
        p_(checked(params)),
        cache_seed_(cache_seed),
        layout_(layout),
        schedule_(schedule),
        zero_(op.bytes(std::vector<uint8_t>(12))) {
    for (uint8_t i = 0; i < p_.chains(); ++i) words_.push_back(op_.bytes({0, 0, 0, i}));
  }
  Verification(Backend &op, Parameters params, bool cache_seed, WotsLayout layout)
      : Verification(op, params, cache_seed, WotsSchedule::Full, layout) {}

  void start_seed(const Bits &seed) {
    seed_ = seed;
    prefix256_.reset();
    prefix512_.reset();
  }

  // H_msg includes the pure-mode octet and the one-octet context length.
  // MSG and CTX can both be empty (represented by the absent pointer).
  Bits root(const Bits &pk, const Bits &sig, const Bits *msg, const Bits *ctx) {
    if (sig.size() != 8 * p_.sig_bytes())
      throw std::invalid_argument("SLH-DSA signature length");
    State<Bits> s = front(pk, sig.slice(0, 8 * p_.front_bytes()), msg, ctx);
    for (size_t layer = 0; layer < p_.d; ++layer) {
      const size_t first = 8 * (p_.front_bytes() + layer * p_.layer_bytes());
      s = xmss(pk, words_[layer], s, sig.slice(first, first + 8 * p_.layer_bytes()));
    }
    return s.node;
  }

  State<Bits> front(const Bits &pk, const Bits &sig, const Bits *msg, const Bits *ctx) {
    if (pk.size() != 8 * p_.key_bytes() || sig.size() != 8 * p_.front_bytes() ||
        (ctx && (ctx->size() % 8 || ctx->size() / 8 > 255)) || (msg && msg->size() % 8))
      throw std::invalid_argument("SLH-DSA input length");
    const Bits seed = pk.slice(0, 8 * p_.n);
    Reader next{sig, p_.n};
    start_seed(seed);
    const Bits randomizer = next();
    Bits stream =
        randomizer.concat(pk).concat(op_.bytes({0, uint8_t(ctx ? ctx->size() / 8 : 0)}));
    if (ctx) stream = stream.concat(*ctx);
    if (msg) stream = stream.concat(*msg);
    const Bits digest = message_hash(stream, randomizer.concat(seed));
    const size_t tree_end = 8 * (p_.fors_digest_bytes() + p_.tree_bytes());
    Bits tree = number(digest, tree_end - p_.tree_bits(), p_.tree_bits());
    Bits leaf = number(digest, 8 * p_.digest_bytes() - p_.hp(), p_.hp());
    Bits addr = words_[0].concat(be(tree, 12));
    const Bits keypair = be(leaf, 4);
    const Bits fors = seed.concat(addr).concat(words_[3]).concat(keypair);
    std::vector<Bits> roots;
    for (size_t i = 0; i < p_.k; ++i) {
      const size_t tree_index_bits = std::bit_width(p_.k - 1);
      const Bits ix =
          number(digest, p_.a * i, p_.a).concat(words_[i].slice(24, 24 + tree_index_bits));
      Bits node = tweak(fors.concat(words_[0]).concat(be(ix, 4)).concat(next()));
      roots.push_back(path(node, ix, p_.a, fors, next));
    }
    Bits node = tweak(seed.concat(addr)
                          .concat(words_[4])
                          .concat(keypair)
                          .concat(zero_.slice(0, 64))
                          .concat(join(roots)));
    return {node, tree, leaf};
  }

  State<Bits> xmss(const Bits &pk, const Bits &layer_word, const State<Bits> &s,
                   const Bits &sig) {
    if (sig.size() != 8 * p_.layer_bytes())
      throw std::invalid_argument("XMSS signature length");
    Reader next{sig, p_.n};
    const Bits prefix = pk.slice(0, 8 * p_.n).concat(layer_word).concat(be(s.tree, 12));
    const Bits kp = be(s.leaf, 4);
    const Bits chain_addr = prefix.concat(words_[0]).concat(kp);
    const auto digits = wots_digits(s.node);
    std::vector<Bits> ends;
    if (schedule_ == WotsSchedule::Bounded) {
      std::vector<Bits> blocks;
      for (size_t i = 0; i < p_.chains(); ++i) blocks.push_back(next());
      const size_t seed_bits = 8 * p_.n;
      const Bits head = p_.sha2 && cache_seed_
                            ? chain_addr.slice(seed_bits + 24, seed_bits + 32)
                                  .concat(chain_addr.slice(seed_bits + 64, seed_bits + 128))
                                  .concat(chain_addr.slice(seed_bits + 152, seed_bits + 192))
                            : chain_addr;
      const Bits prefix = head.concat(zero_.slice(0, 24));
      ends = BoundedWots<Backend>(op_, p_).run(
          digits, blocks, [&](size_t step, const auto &labels, const auto &values) {
            std::vector<Bits> messages;
            for (size_t i = 0; i < values.size(); ++i)
              messages.push_back(prefix.concat(labels[i]).concat(words_[step]).concat(values[i]));
            if (p_.sha2 && cache_seed_) return op_.short_hashes(messages, shared_state(false), p_.n);
            std::vector<Bits> hashes;
            for (const auto &msg : messages) hashes.push_back(tweak(msg));
            return hashes;
          });
    } else if (p_.sha2 && cache_seed_ && layout_ == WotsLayout::kGrouped) {
      std::vector<Bits> blocks, addresses;
      for (size_t i = 0; i < p_.chains(); ++i) {
        blocks.push_back(next());
        const Bits address = chain_addr.concat(words_[i]);
        const size_t seed_bits = 8 * p_.n;
        // The last word changes at every step; compress the other fields once.
        const Bits adrs = address.slice(seed_bits, address.size());
        addresses.push_back(adrs.slice(24, 32)
                                .concat(adrs.slice(64, 128))
                                .concat(adrs.slice(152, 160))
                                .concat(adrs.slice(160, 224)));
      }
      ends = blocks;
      for (size_t step = 0; step < 15; ++step) {
        std::vector<Bits> suffixes;
        for (size_t i = 0; i < ends.size(); ++i) {
          const Bits value =
              step == 0 ? ends[i]
                        : op_.wire(equal_digit(digits[i], step).mux(blocks[i], ends[i]));
          suffixes.push_back(addresses[i].concat(words_[step]).concat(value));
        }
        ends = op_.short_hashes(suffixes, shared_state(false), p_.n);
      }
      for (size_t i = 0; i < ends.size(); ++i)
        ends[i] = op_.wire(equal_digit(digits[i], 15).mux(blocks[i], ends[i]));
    } else {
      for (size_t i = 0; i < p_.chains(); ++i)
        ends.push_back(chain(chain_addr.concat(words_[i]), next(), digits[i]));
    }
    Bits node = tweak(
        prefix.concat(words_[1]).concat(kp).concat(zero_.slice(0, 64)).concat(join(ends)));
    // setTypeAndClear(TREE) clears the keypair word.
    node = path(node, s.leaf, p_.hp(), prefix.concat(words_[2]).concat(words_[0]), next);
    return {node, s.tree.slice(p_.hp(), p_.tree_bits()).concat(zero_.slice(0, p_.hp())),
            s.tree.slice(0, p_.hp())};
  }

  // A hidden digit d selects the chain suffix [d,15). Inject the private
  // signature block at its actual starting address. Prefix hashes are
  // dummy work, and d=15 selects the signature as the endpoint directly.
  Bits chain(const Bits &prefix, const Bits &sig, const Bits &digit) {
    Bits value = sig;
    for (size_t step = 0; step < 15; ++step) {
      if (step) value = hashed(equal_digit(digit, step).mux(sig, value));
      value = tweak(prefix.concat(words_[step]).concat(value));
    }
    return op_.wire(equal_digit(digit, 15).mux(sig, value));
  }

 private:
  struct Reader {
    const Bits &sig;
    size_t n;
    size_t offset = 0;
    Bits operator()() {
      const size_t start = offset;
      offset += 8 * n;
      return sig.slice(start, offset);
    }
  };
  Backend &op_;
  Parameters p_;
  bool cache_seed_;
  WotsLayout layout_;
  WotsSchedule schedule_;
  std::optional<Bits> seed_, prefix256_, prefix512_;
  Bits zero_;
  std::vector<Bits> words_;

  Bits seed_state(const Bits &seed, bool wide) {
    const size_t block = wide ? 128 : 64;
    return op_.seed_block(seed.concat(op_.bytes(std::vector<uint8_t>(block - p_.n))), wide);
  }

  const Bits &shared_state(bool wide) {
    auto &state = wide ? prefix512_ : prefix256_;
    if (!state) state = seed_state(seed_.value(), wide);
    return *state;
  }

  Bits message_hash(const Bits &stream, const Bits &randomizer_seed) {
    if (!p_.sha2) return op_.shake(stream, p_.digest_bytes());
    const bool wide = p_.n > 16;
    const Bits inner = op_.sha2(stream, wide, nullptr);
    const Bits mgf_seed = randomizer_seed.concat(inner);
    std::vector<Bits> blocks;
    const size_t digest_bytes = wide ? 64 : 32;
    if (cache_seed_ && p_.digest_bytes() > digest_bytes &&
        mgf_seed.size() == 8 * (wide ? 128 : 64)) {
      // SHA2-128f needs two MGF1 counters. Their common prefix fills one
      // block exactly, so constrain that private state once as well.
      const Bits state = op_.seed_block(mgf_seed, wide);
      for (size_t j = 0; j * digest_bytes < p_.digest_bytes(); ++j)
        blocks.push_back(op_.sha2(words_[j], wide, &state));
    } else {
      for (size_t j = 0; j * digest_bytes < p_.digest_bytes(); ++j)
        blocks.push_back(op_.sha2(mgf_seed.concat(words_[j]), wide, nullptr));
    }
    return join(blocks).slice(0, 8 * p_.digest_bytes());
  }

  // The caller supplies seed || 32-byte ADRS || input for both families.
  // FIPS 205 §11.2 truncates H and T to n after hashing, and always uses
  // SHA-256 for F, including on the category 3 and 5 parameter sets.
  Bits tweak(const Bits &full) {
    if (!p_.sha2) return op_.shake(full, p_.n);
    const size_t start = 8 * p_.n;
    const Bits addr = full.slice(start, start + 256);
    const Bits payload = full.slice(start + 256, full.size());
    const Bits compressed = addr.slice(24, 32)
                                .concat(addr.slice(64, 128))
                                .concat(addr.slice(152, 160))
                                .concat(addr.slice(160, 256));
    const bool wide = p_.n > 16 && payload.size() != 8 * p_.n;
    const Bits suffix = compressed.concat(payload);
    if (cache_seed_) return op_.sha2(suffix, wide, &shared_state(wide)).slice(0, 8 * p_.n);
    const Bits padded_seed =
        full.slice(0, start).concat(op_.bytes(std::vector<uint8_t>((wide ? 128 : 64) - p_.n)));
    return op_.sha2(padded_seed.concat(suffix), wide, nullptr).slice(0, 8 * p_.n);
  }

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

  static Bits join(const std::vector<Bits> &xs) { return concat(xs, 0); }

  // A multiplexed chain value or swapped Merkle node that the next hash
  // reads. A SHAKE round by round reads it as an expression, and the
  // degree-cuts lowering commits what the round needs. A SHA-2 compression
  // reads each message word in many predicates, and the lowering rewrites
  // a predicate only when it makes a new cut, so the predicates that read
  // a word another one cut keep its expression (the circuit places them):
  // there the value is committed (wire). Pairs of Keccak rounds are pinned
  // to a batch, which the lowering does not cut, so the backend asks for
  // committed inputs too (commit_hash_inputs). The WOTS endpoints, which
  // the multi-block T_l absorbs, are committed for the same reason, and so
  // are the checksum's sums: their carry chains would raise the checksum
  // chains' hashes to degree 120,962 (SHAKE-128s), which the lowering
  // leaves to the circuit.
  Bits hashed(const Bits &x) { return committed_inputs() ? op_.wire(x) : x; }
  bool committed_inputs() const { return p_.sha2 || op_.commit_hash_inputs(); }

  template <class Next>
  Bits path(Bits node, const Bits &index, size_t height, const Bits &prefix, Next &next) {
    for (size_t j = 0; j < height; ++j) {
      const Bits sibling = next();
      // One conditional swap, shared between both child positions.
      const Bits swap = hashed(index.at(j) & (node + sibling));
      const Bits parent =
          j + 1 == index.size() ? words_[0] : be(index.slice(j + 1, index.size()), 4);
      node = tweak(prefix.concat(words_[j + 1])
                       .concat(parent)
                       .concat(node + swap)
                       .concat(sibling + swap));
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
    for (size_t i = 0; i < 2 * p_.n; ++i) {
      ds.push_back(number(message, 4 * i, 4));
      sums.push_back(~ds.back());  // 15 - digit
    }
    // Carry an unpaired partial sum through unchanged. In the 192-bit
    // suite this saves 16 additions of zeros at every XMSS layer.
    while (sums.size() > 1) {
      std::vector<Bits> pairs;
      for (size_t i = 0; i < sums.size(); i += 2) {
        if (i + 1 == sums.size()) {
          pairs.push_back(sums[i]);
        } else {
          Bits b = sums[i + 1];
          if (b.size() < sums[i].size())
            b = b.concat(zero_.slice(0, sums[i].size() - b.size()));
          pairs.push_back(add(sums[i], b));
        }
      }
      sums = std::move(pairs);
    }
    // The three big-endian nibbles of the checksum (at most 960).
    const Bits padded = sums[0].concat(zero_.slice(0, 12 - sums[0].size()));
    for (size_t i : {8u, 4u, 0u}) ds.push_back(padded.slice(i, i + 4));
    return ds;
  }
};

}  // namespace proofs::gordiehowe::examples::slh_dsa
#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_SLH_DSA_VERIFICATION_H_
