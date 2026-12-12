// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// A fixture for the GordieHowe proof of knowledge of an HQC-KEM
// ciphertext's plaintext, from the unmodified HQC reference implementation
// (https://gitlab.com/pqc-hqc/hqc, release v5.1.0): one key pair and one
// encapsulation.
//
//   gen_kem_fixture OUT [SEED_BYTE]
//
// The reference draws its randomness from a caller-supplied randombytes().
// This harness supplies one that hands out the bytes SEED_BYTE, SEED_BYTE +
// 1, ... and so knows the message m that encapsulation samples (its second
// call; the first is key generation's seed, the third the salt). The
// fixture has the layout of gen_fixture.c's, with
//   "public key"  = encapsulation key || ciphertext,
//   "message"     = the shared key K,
//   "signature"   = m,
// and a zero order byte. Before writing it the harness checks that
// decapsulation recovers K and that a ciphertext with one flipped bit does
// not.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "hqc-kem.h"
#include "parameters.h"

static uint8_t next_byte;
static uint8_t calls[8][64];
static size_t call_len[8];
static int n_calls;

int randombytes(uint8_t *out, size_t outlen) {
  for (size_t i = 0; i < outlen; ++i) out[i] = next_byte++;
  if (n_calls < 8 && outlen <= 64) {
    memcpy(calls[n_calls], out, outlen);
    call_len[n_calls] = outlen;
  }
  ++n_calls;
  return 0;
}

static void put(FILE *f, const uint8_t *p, size_t n) {
  uint8_t l[4] = {(uint8_t)n, (uint8_t)(n >> 8), (uint8_t)(n >> 16),
                  (uint8_t)(n >> 24)};
  if (fwrite(l, 1, 4, f) != 4 || (n && fwrite(p, 1, n, f) != n)) {
    perror("write");
    exit(1);
  }
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: %s OUT [SEED_BYTE]\n", argv[0]);
    return 2;
  }
  next_byte = argc > 2 ? (uint8_t)strtoul(argv[2], NULL, 10) : 0;
  static uint8_t ek[CRYPTO_PUBLICKEYBYTES], dk[CRYPTO_SECRETKEYBYTES];
  static uint8_t ct[CRYPTO_CIPHERTEXTBYTES], key[CRYPTO_BYTES], back[CRYPTO_BYTES];
  if (hqc_kem_keygen(ek, dk) != 0 || hqc_kem_encaps(key, ct, ek) != 0) {
    fprintf(stderr, "keygen or encaps failed\n");
    return 1;
  }
  if (n_calls != 3 || call_len[1] != PARAM_K || call_len[2] != SALT_BYTES) {
    fprintf(stderr, "unexpected randombytes calls\n");
    return 1;
  }
  if (hqc_kem_decaps(back, dk, ct) != 0 || memcmp(back, key, CRYPTO_BYTES) != 0) {
    fprintf(stderr, "decaps does not recover the key\n");
    return 1;
  }
  ct[100] ^= 1;
  hqc_kem_decaps(back, dk, ct);
  if (memcmp(back, key, CRYPTO_BYTES) == 0) {
    fprintf(stderr, "a changed ciphertext decapsulates to the same key\n");
    return 1;
  }
  ct[100] ^= 1;
  static uint8_t stmt[CRYPTO_PUBLICKEYBYTES + CRYPTO_CIPHERTEXTBYTES];
  memcpy(stmt, ek, CRYPTO_PUBLICKEYBYTES);
  memcpy(stmt + CRYPTO_PUBLICKEYBYTES, ct, CRYPTO_CIPHERTEXTBYTES);
  FILE *f = fopen(argv[1], "wb");
  if (!f) {
    perror(argv[1]);
    return 1;
  }
  const uint8_t head[8] = {'G', 'H', 'S', 'P', 1, 0, 0, 0};
  fwrite(head, 1, 8, f);
  put(f, (const uint8_t *)CRYPTO_ALGNAME, strlen(CRYPTO_ALGNAME));
  put(f, stmt, sizeof stmt);
  put(f, key, CRYPTO_BYTES);
  put(f, calls[1], PARAM_K);
  fputc(0, f);
  fclose(f);
  printf("%s: ek=%u ct=%u K=%u m=%u\n", CRYPTO_ALGNAME,
         (unsigned)CRYPTO_PUBLICKEYBYTES, (unsigned)CRYPTO_CIPHERTEXTBYTES,
         (unsigned)CRYPTO_BYTES, (unsigned)PARAM_K);
  return 0;
}
