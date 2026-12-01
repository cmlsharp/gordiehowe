// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// The transcript forks and joins (transcript_fork.h): the byte layout of a
// branch's label and of the join, rebuilt by hand from the documented
// steps, and a branch's overrun reaching the joined transcript. The seal:
// its value against the hash of a hand-built input, byte by byte; its
// dependence on each branch's index write-back, on the order of the
// branches' digests and on its label; and a branch's overrun reaching the
// sealed transcript. The linked schedule: two forks of the main transcript
// with a join between them and the seal over the second.

#include "gordiehowe/transcript_fork.h"

#include <cstdint>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

#include "random/transcript.h"
#include "util/crypto.h"
#include "gtest/gtest.h"

namespace proofs::gordiehowe {
namespace {

template <class Hash>
void check_fork_join() {
  using T = BasicTranscript<Hash>;
  constexpr size_t k = Hash::kDigestSize;
  BasicProofSeed<Hash> seed;
  for (size_t i = 0; i < k; ++i) seed.bytes[i] = uint8_t(i);
  const uint8_t init[] = {'t', 'e', 's', 't'};
  const uint8_t x[] = {1, 2, 3}, a[] = {4, 5}, b[] = {6, 7, 8, 9};
  auto prefix = [&](T &t) {
    t.write(x, sizeof(x));
    uint8_t c[16];
    t.bytes(c, sizeof(c));  // a point open at the fork
  };
  // Each branch's items: branch 0 ends with a point open.
  auto items0 = [&](T &t, uint8_t *c) {
    t.write(a, sizeof(a));
    t.bytes(c, 40);
  };
  auto items1 = [&](T &t, uint8_t *c) {
    t.write(b, sizeof(b));
    t.bytes(c, 24);
    t.write(a, sizeof(a));
  };
  // The fork and join.
  T p(init, sizeof(init), seed);
  prefix(p);
  auto br = fork::split(p, 3, "GF(2^128)", 2);
  uint8_t c0[40], c1[24];
  items0(*br[0], c0);
  items1(*br[1], c1);
  fork::join(p, br, 3);
  // By hand: the parent closes its point; each branch is a copy that
  // writes its label, then its items; the parent writes each branch's
  // join item, its digest after its last point closes.
  T q(init, sizeof(init), seed);
  prefix(q);
  q.close_open_point();
  uint8_t dg[2][k], d0[40], d1[24];
  for (size_t i = 0; i < 2; ++i) {
    T r = q.clone();
    const auto l = fork::label(3, i, "GF(2^128)");
    r.write(l.data(), l.size());
    if (i == 0) items0(r, d0); else items1(r, d1);
    r.close_open_point();
    r.get(dg[i]);
  }
  EXPECT_EQ(0, std::memcmp(c0, d0, sizeof(c0)));
  EXPECT_EQ(0, std::memcmp(c1, d1, sizeof(c1)));
  for (size_t i = 0; i < 2; ++i) {
    const auto j = fork::join_item(3, i, dg[i], k);
    ASSERT_EQ(j.size(), 15u + 8 + 8 + k);
    q.write(j.data(), j.size());
  }
  uint8_t gp[k], gq[k];
  p.get(gp);
  q.get(gq);
  EXPECT_EQ(0, std::memcmp(gp, gq, k));
  // The next challenges agree.
  uint8_t e0[32], e1[32];
  p.bytes(e0, sizeof(e0));
  q.bytes(e1, sizeof(e1));
  EXPECT_EQ(0, std::memcmp(e0, e1, sizeof(e0)));
  // The label: "gordiehowe.branch" || u64le(3) || u64le(1) || name.
  const auto l1 = fork::label(3, 1, "GF(2^128)");
  ASSERT_EQ(l1.size(), 17u + 8 + 8 + 9);
  EXPECT_EQ(std::string(l1.begin(), l1.begin() + 17), "gordiehowe.branch");
  EXPECT_EQ(l1[17], 3);
  EXPECT_EQ(l1[25], 1);
  EXPECT_EQ(std::string(l1.begin() + 33, l1.end()), "GF(2^128)");
  const auto j = fork::join_item(3, 1, dg[1], k);
  EXPECT_EQ(std::string(j.begin(), j.begin() + 15), "gordiehowe.join");
  EXPECT_EQ(0, std::memcmp(j.data() + 31, dg[1], k));
}

TEST(TranscriptFork, ByteLayout) {
  check_fork_join<SHA256>();
  check_fork_join<SHA384>();
}

// The linked schedule (transcript_fork.h): the domain fork (branches (d, 0)),
// the reduction join, the opening fork (branches (d, 1)) and the seal over
// it, against a transcript built by hand from the documented steps; and an
// opening branch's challenges depend on the other domain's reduction items.
template <class Hash>
std::vector<uint8_t> linked_schedule(uint8_t other_item, bool by_hand,
                                     std::vector<uint8_t> *opening0) {
  using T = BasicTranscript<Hash>;
  constexpr size_t k = Hash::kDigestSize;
  BasicProofSeed<Hash> seed;
  for (size_t i = 0; i < k; ++i) seed.bytes[i] = uint8_t(i);
  const uint8_t init[] = {'t', 'e', 's', 't'};
  const uint8_t x[] = {1, 2, 3}, a[] = {4, 5}, b[] = {6, 7, other_item};
  const std::vector<std::string> names = {"GF(2^128)", "F_p256"};
  // The reductions' items: a write and a point left open; the openings':
  // a point, a write, a point left open (the index draw).
  auto reduce = [&](T &t, size_t d) {
    if (d == 0)
      t.write(a, sizeof(a));
    else
      t.write(b, sizeof(b));
    uint8_t c[40];
    t.bytes(c, sizeof(c));
  };
  auto open = [&](T &t, size_t d, std::vector<uint8_t> *first) {
    uint8_t c[24];
    t.bytes(c, sizeof(c));
    if (first != nullptr) first->assign(c, c + sizeof(c));
    t.write(d == 0 ? a : x, 2);
    t.bytes(c, 16);
  };
  std::vector<uint8_t> z(k);
  T p(init, sizeof(init), seed);
  p.write(x, sizeof(x));
  if (!by_hand) {
    auto red = fork::domains(p, names);
    for (size_t d = 0; d < 2; ++d) reduce(*red[d], d);
    fork::join_domains(p, red);
    auto opn = fork::domains(p, names, 1);
    for (size_t d = 0; d < 2; ++d)
      open(*opn[d], d, d == 0 ? opening0 : nullptr);
    fork::seal(p, opn, z.data(), 1);
    return z;
  }
  for (uint64_t b01 = 0; b01 < 2; ++b01) {
    uint8_t dg[2][k];
    for (size_t d = 0; d < 2; ++d) {
      T r = p.clone();
      const auto l = fork::label(d, b01, names[d]);
      r.write(l.data(), l.size());
      if (b01 == 0)
        reduce(r, d);
      else
        open(r, d, d == 0 ? opening0 : nullptr);
      r.close_open_point();
      r.get(dg[d]);
    }
    for (size_t d = 0; d < 2; ++d) {
      const auto j = fork::join_item(d, b01, dg[d], k);
      p.write(j.data(), j.size());
    }
  }
  p.write(reinterpret_cast<const uint8_t *>(fork::kSealLabel),
          std::strlen(fork::kSealLabel));
  p.get(z.data());
  return z;
}
template <class Hash>
void check_linked_schedule() {
  std::vector<uint8_t> c, ch, c2;
  const auto z = linked_schedule<Hash>(9, false, &c);
  const auto zh = linked_schedule<Hash>(9, true, &ch);
  EXPECT_EQ(z, zh);
  EXPECT_EQ(c, ch);
  ASSERT_EQ(c.size(), 24u);
  // Domain 1's reduction item changed: domain 0's opening draws other
  // challenges, and the seal is another.
  const auto z2 = linked_schedule<Hash>(10, false, &c2);
  EXPECT_NE(c, c2);
  EXPECT_NE(z, z2);
}
TEST(TranscriptFork, LinkedScheduleLayout) {
  check_linked_schedule<SHA256>();
  check_linked_schedule<SHA384>();
}

// The bytes of a typed write of B: 0x00, u64le(|B|), B.
std::vector<uint8_t> bstr(const std::vector<uint8_t> &b) {
  std::vector<uint8_t> out = {0x00};
  uint8_t u[8];
  u64_to_le(u, b.size());
  out.insert(out.end(), u, u + 8);
  out.insert(out.end(), b.begin(), b.end());
  return out;
}
// The bytes of a challenge point's write-back: 0x03, u64le(k), the first k
// bytes of its stream.
std::vector<uint8_t> write_back(const uint8_t *head, size_t k) {
  std::vector<uint8_t> out = {0x03};
  uint8_t u[8];
  u64_to_le(u, k);
  out.insert(out.end(), u, u + 8);
  out.insert(out.end(), head, head + k);
  return out;
}
void append(std::vector<uint8_t> &to, const std::vector<uint8_t> &x) {
  to.insert(to.end(), x.begin(), x.end());
}
std::vector<uint8_t> bytes_of(const char *s) {
  return std::vector<uint8_t>(s, s + std::strlen(s));
}
template <class Hash>
std::vector<uint8_t> hash_of(const std::vector<uint8_t> &in) {
  Hash h;
  h.Update(in.data(), in.size());
  std::vector<uint8_t> out(Hash::kDigestSize);
  h.DigestData(out.data());
  return out;
}

// The seal of a main transcript with three domain branches, each ending
// with its index draw open, against the hash of its input built by hand.
template <class Hash>
void check_seal() {
  using T = BasicTranscript<Hash>;
  constexpr size_t k = Hash::kDigestSize;
  constexpr size_t kDomains = 3;
  BasicProofSeed<Hash> seed;
  for (size_t i = 0; i < k; ++i) seed.bytes[i] = uint8_t(0xA0 + i);
  const std::vector<uint8_t> init = {'s', 'e', 'a', 'l'};
  const std::vector<uint8_t> x = {1, 2, 3};
  const std::vector<std::string> names = {"GF(2^128)", "F_p256", "F_q^6"};
  const std::vector<std::vector<uint8_t>> items = {{4, 5}, {6}, {7, 8, 9}};

  // The transcripts: a write and a challenge on the main transcript, the
  // domain fork, and in each branch a write and its index draw.
  T p(init.data(), init.size(), seed);
  p.write(x.data(), x.size());
  uint8_t c_main[2 * 64];
  p.bytes(c_main, sizeof(c_main));
  const auto br = fork::domains(p, names);
  ASSERT_EQ(br.size(), kDomains);
  uint8_t idx[kDomains][2 * 64];
  for (size_t d = 0; d < kDomains; ++d) {
    br[d]->write(items[d].data(), items[d].size());
    br[d]->bytes(idx[d], sizeof(idx[d]));
    EXPECT_TRUE(br[d]->point_open());
  }
  EXPECT_FALSE(p.point_open());
  uint8_t z[k];
  fork::seal(p, br, z);
  const std::vector<uint8_t> seal(z, z + k);

  // By hand. The main transcript's input up to the fork: its label, the
  // seed, the write, and the challenge's write-back (the fork closes it).
  std::vector<uint8_t> main_in;
  append(main_in, bstr(init));
  append(main_in, bstr(std::vector<uint8_t>(seed.bytes, seed.bytes + k)));
  append(main_in, bstr(x));
  append(main_in, write_back(c_main, k));
  // SEAL_IN(digests, label): the main input, the join items of DIGESTS in
  // order as (d, 0), then the label's write when LABEL.
  auto join_payload = [&](size_t d, const std::vector<uint8_t> &e) {
    std::vector<uint8_t> pl = bytes_of("gordiehowe.join");
    uint8_t u[8];
    u64_to_le(u, d);
    pl.insert(pl.end(), u, u + 8);
    u64_to_le(u, 0);
    pl.insert(pl.end(), u, u + 8);
    append(pl, e);
    return pl;
  };
  auto seal_in = [&](const std::vector<std::vector<uint8_t>> &digests,
                     bool label) {
    std::vector<uint8_t> in = main_in;
    for (size_t d = 0; d < digests.size(); ++d) {
      const auto pl = join_payload(d, digests[d]);
      EXPECT_EQ(pl.size(), 31u + k);
      append(in, bstr(pl));
    }
    if (label) {
      const auto l = bytes_of("gordiehowe.seal");
      EXPECT_EQ(l.size(), 15u);
      append(in, bstr(l));
    }
    return in;
  };
  // Branch d's final digest E_d: the main input, the branch's label
  // "gordiehowe.branch" || u64le(d) || u64le(0) || name, its item, and,
  // CLOSED, its index draw's write-back.
  auto branch_digest = [&](size_t d, bool closed) {
    std::vector<uint8_t> in = main_in;
    std::vector<uint8_t> l = bytes_of("gordiehowe.branch");
    uint8_t u[8];
    u64_to_le(u, d);
    l.insert(l.end(), u, u + 8);
    u64_to_le(u, 0);
    l.insert(l.end(), u, u + 8);
    append(l, bytes_of(names[d].c_str()));
    append(in, bstr(l));
    append(in, bstr(items[d]));
    if (closed) append(in, write_back(idx[d], k));
    return hash_of<Hash>(in);
  };
  std::vector<std::vector<uint8_t>> e;
  for (size_t d = 0; d < kDomains; ++d) e.push_back(branch_digest(d, true));
  const std::vector<uint8_t> in = seal_in(e, true);
  EXPECT_EQ(seal, hash_of<Hash>(in));
  // The seal's input ends with the join items and the label: 9 + 31 + k
  // bytes per domain and 9 + 15.
  EXPECT_EQ(in.size(), main_in.size() + kDomains * (40 + k) + 24);
  // The first join item's bytes, spelled out.
  const uint8_t *j0 = in.data() + main_in.size();
  EXPECT_EQ(j0[0], 0x00);
  EXPECT_EQ(u64_of_le(j0 + 1), 31u + k);
  EXPECT_EQ(std::string(j0 + 9, j0 + 24), "gordiehowe.join");
  EXPECT_EQ(u64_of_le(j0 + 24), 0u);
  EXPECT_EQ(u64_of_le(j0 + 32), 0u);
  EXPECT_EQ(0, std::memcmp(j0 + 40, e[0].data(), k));
  const uint8_t *j2 = j0 + 2 * (40 + k);
  EXPECT_EQ(u64_of_le(j2 + 24), 2u);
  EXPECT_EQ(u64_of_le(j2 + 32), 0u);
  const uint8_t *tail = in.data() + in.size() - 24;
  EXPECT_EQ(tail[0], 0x00);
  EXPECT_EQ(u64_of_le(tail + 1), 15u);
  EXPECT_EQ(std::string(tail + 9, tail + 24), "gordiehowe.seal");

  // The seal covers each branch's index draw: without one branch's
  // write-back (its point left open), or with one byte of the stream's
  // head changed, the value is another.
  for (size_t d = 0; d < kDomains; ++d) {
    auto open = e;
    open[d] = branch_digest(d, false);
    EXPECT_NE(open[d], e[d]);
    EXPECT_NE(hash_of<Hash>(seal_in(open, true)), seal);
    idx[d][k - 1] ^= 0x01;
    auto other = e;
    other[d] = branch_digest(d, true);
    idx[d][k - 1] ^= 0x01;
    EXPECT_NE(hash_of<Hash>(seal_in(other, true)), seal);
  }
  // The stream's bytes after the first k are not in the write-back.
  idx[0][k] ^= 0x01;
  EXPECT_EQ(branch_digest(0, true), e[0]);
  idx[0][k] ^= 0x01;
  // The branches' digests are joined in domain order: two exchanged give
  // another value.
  for (size_t i = 0; i < kDomains; ++i)
    for (size_t j = i + 1; j < kDomains; ++j) {
      auto swapped = e;
      std::swap(swapped[i], swapped[j]);
      EXPECT_NE(hash_of<Hash>(seal_in(swapped, true)), seal);
    }
  // Without the label the value is the joined transcript's digest, another
  // one: join_domains alone gives it.
  {
    T q(init.data(), init.size(), seed);
    q.write(x.data(), x.size());
    uint8_t c[2 * 64];
    q.bytes(c, sizeof(c));
    const auto qb = fork::domains(q, names);
    for (size_t d = 0; d < kDomains; ++d) {
      qb[d]->write(items[d].data(), items[d].size());
      uint8_t i2[2 * 64];
      qb[d]->bytes(i2, sizeof(i2));
      EXPECT_EQ(0, std::memcmp(i2, idx[d], sizeof(i2)));
    }
    fork::join_domains(q, qb);
    uint8_t g[k];
    q.get(g);
    const std::vector<uint8_t> joined(g, g + k);
    EXPECT_EQ(joined, hash_of<Hash>(seal_in(e, false)));
    EXPECT_NE(joined, seal);
    // The same transcripts give the same seal.
    uint8_t z2[k];
    q.write(reinterpret_cast<const uint8_t *>(fork::kSealLabel), 15);
    q.get(z2);
    EXPECT_EQ(std::vector<uint8_t>(z2, z2 + k), seal);
  }
  // No point is open on the sealed transcript, and the seal is the digest
  // of its state.
  EXPECT_FALSE(p.point_open());
  uint8_t g[k];
  p.get(g);
  EXPECT_EQ(std::vector<uint8_t>(g, g + k), seal);
}

TEST(TranscriptFork, SealByteLayout) {
  check_seal<SHA256>();
  check_seal<SHA384>();
}

// The seal's join needs the main transcript closed, and carries a branch's
// overrun into it.
TEST(TranscriptFork, SealCarriesExhaustion) {
  BasicProofSeed<SHA256> seed{};
  const uint8_t init[] = {'t'};
  {
    BasicTranscript<SHA256> p(init, sizeof(init), seed);
    const auto br = fork::domains(p, {"F", "G"});
    br[1]->set_stream_budget(8);
    br[1]->write(init, sizeof(init));
    uint8_t c[64];
    br[1]->bytes(c, sizeof(c));
    EXPECT_FALSE(p.exhausted());
    uint8_t z[SHA256::kDigestSize];
    fork::seal(p, br, z);
    EXPECT_TRUE(p.exhausted());
  }
  {
    BasicTranscript<SHA256> p(init, sizeof(init), seed);
    const auto br = fork::domains(p, {"F", "G"});
    uint8_t c[8];
    p.bytes(c, sizeof(c));
    uint8_t z[SHA256::kDigestSize];
    EXPECT_THROW(fork::seal(p, br, z), std::logic_error);
  }
}

// A branch's overrun reaches the joined transcript.
TEST(TranscriptFork, JoinCarriesExhaustion) {
  BasicProofSeed<SHA256> seed{};
  const uint8_t init[] = {'t'};
  BasicTranscript<SHA256> p(init, sizeof(init), seed);
  auto br = fork::split(p, 0, "F", 2);
  br[1]->set_stream_budget(8);
  br[1]->write(init, sizeof(init));
  uint8_t c[64];
  br[1]->bytes(c, sizeof(c));
  EXPECT_FALSE(p.exhausted());
  fork::join(p, br, 0);
  EXPECT_TRUE(p.exhausted());
}

}  // namespace
}  // namespace proofs::gordiehowe
