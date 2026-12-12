// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// A fixture for a GordieHowe proof of possession, from an unmodified NIST
// reference implementation: one key pair, one message and its signature,
// through the package's own crypto_sign_keypair, crypto_sign and
// crypto_sign_open (the NIST API; api.h supplies the sizes).
//
//   gen_fixture OUT MSG_BYTES [SEED_BYTE]
//
// The message is the bytes SEED_BYTE, SEED_BYTE + 1, ... The fixture is
//   "GHSP" u32 version = 1, then four length-prefixed (u32, little-endian)
//   byte strings: the algorithm name, the public key, the message and the
//   detached signature,
// then one byte: 1 when the attached encoding is signature || message, 0
// when it is message || signature. The harness opens the signed message
// with the public key before it writes anything, and checks that a flipped
// signature bit and a flipped message bit are both rejected.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "api.h"

#ifndef GH_SMLEN_T
#define GH_SMLEN_T unsigned long long
#endif
#ifndef CRYPTO_ALGNAME
#define CRYPTO_ALGNAME "unnamed"
#endif

static void put(FILE *f, const uint8_t *p, size_t n) {
  uint8_t l[4] = {(uint8_t)n, (uint8_t)(n >> 8), (uint8_t)(n >> 16),
                  (uint8_t)(n >> 24)};
  if (fwrite(l, 1, 4, f) != 4 || (n && fwrite(p, 1, n, f) != n)) {
    perror("write");
    exit(1);
  }
}

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: %s OUT MSG_BYTES [SEED_BYTE]\n", argv[0]);
    return 2;
  }
  const size_t mlen = (size_t)strtoul(argv[2], NULL, 10);
  const unsigned seed = argc > 3 ? (unsigned)strtoul(argv[3], NULL, 10) : 0;
  uint8_t *pk = malloc(CRYPTO_PUBLICKEYBYTES), *sk = malloc(CRYPTO_SECRETKEYBYTES);
  uint8_t *m = malloc(mlen + 1), *sm = malloc(mlen + CRYPTO_BYTES + 1);
  uint8_t *out = malloc(mlen + CRYPTO_BYTES + 1);
  for (size_t i = 0; i < mlen; ++i) m[i] = (uint8_t)(seed + i);
  if (crypto_sign_keypair(pk, sk) != 0) {
    fprintf(stderr, "keypair failed\n");
    return 1;
  }
  GH_SMLEN_T smlen = 0, outlen = 0;
  if (crypto_sign(sm, &smlen, m, mlen, sk) != 0 || smlen < mlen) {
    fprintf(stderr, "sign failed\n");
    return 1;
  }
  const size_t siglen = (size_t)smlen - mlen;
  if (crypto_sign_open(out, &outlen, sm, smlen, pk) != 0 || outlen != mlen ||
      memcmp(out, m, mlen) != 0) {
    fprintf(stderr, "open failed on an honest signature\n");
    return 1;
  }
  int sig_first;
  if (memcmp(sm, m, mlen) == 0 && memcmp(sm + siglen, m, mlen) != 0) {
    sig_first = 0;
  } else if (memcmp(sm + siglen, m, mlen) == 0 && memcmp(sm, m, mlen) != 0) {
    sig_first = 1;
  } else if (mlen == 0) {
    sig_first = 1;
  } else {
    fprintf(stderr, "cannot tell the attached encoding's order\n");
    return 1;
  }
  const uint8_t *sig = sig_first ? sm : sm + mlen;
  // Negative checks on the reference verifier itself.
  for (int which = 0; which < 2; ++which) {
    if (which == 1 && mlen == 0) continue;
    const size_t at = which == 0 ? (size_t)(sig - sm) + siglen / 2
                                 : (size_t)((sig_first ? sm + siglen : sm) - sm);
    sm[at] ^= 1;
    if (crypto_sign_open(out, &outlen, sm, smlen, pk) == 0) {
      fprintf(stderr, "reference accepted a changed %s\n",
              which == 0 ? "signature" : "message");
      return 1;
    }
    sm[at] ^= 1;
  }
  FILE *f = fopen(argv[1], "wb");
  if (!f) {
    perror(argv[1]);
    return 1;
  }
  const uint8_t head[8] = {'G', 'H', 'S', 'P', 1, 0, 0, 0};
  fwrite(head, 1, 8, f);
  put(f, (const uint8_t *)CRYPTO_ALGNAME, strlen(CRYPTO_ALGNAME));
  put(f, pk, CRYPTO_PUBLICKEYBYTES);
  put(f, m, mlen);
  put(f, sig, siglen);
  fputc(sig_first, f);
  fclose(f);
  printf("%s: pk=%d sig=%zu msg=%zu order=%s\n", CRYPTO_ALGNAME,
         (int)CRYPTO_PUBLICKEYBYTES, siglen, mlen,
         sig_first ? "sig||msg" : "msg||sig");
  return 0;
}
