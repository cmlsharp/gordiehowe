// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0
//
// The device backend of the provers (docs/gpu-prover.md): whole batches of
// column hashing, Merkle levels and Reed-Solomon row extensions on a GPU
// through MLX custom kernels, Metal on Apple silicon and CUDA elsewhere.
// The interface names no MLX type, so the provers' headers include it in
// every build; the implementation is gpu_backend_mlx.cc when the build has
// GORDIEHOWE_MLX=ON and gpu_backend_stub.cc otherwise (compiled() false,
// every call refused).
//
// The CPU routines stay the reference and the fallback. A kernel's output
// is the same bytes as its CPU routine's: the kernels use integer
// arithmetic only, and the differential tests (gpu_backend_test.cc on the
// device, kernel_host_test.cc on any host) compare them with the CPU code
// on the provers' own layouts. The host keeps every
// transcript write, challenge, random draw and proof encoding; the device
// sees tables and returns digests, codewords and gathered cells.
//
// GH_GPU selects the mode, read once (or set_mode, for a test or a bench):
//   unset, 0, off   the CPU routines only
//   1, on, auto     a kernel where a call is at least its measured
//                   crossover size, the CPU routine below it
//   force           a kernel for every supported call, whatever its size
//                   (the differential tests; slower than the CPU on small
//                   tables)
// A device failure throws DeviceError. The caller discards the unfinished
// proof and proves again on the CPU with fresh randomness (system.h,
// issued_signed_wallet_aggregate.h): a faulty device may already have
// returned a wrong codeword or digest, so nothing computed so far is kept.

#ifndef PRIVACY_PROOFS_ZK_LIB_GPU_GPU_BACKEND_H_
#define PRIVACY_PROOFS_ZK_LIB_GPU_GPU_BACKEND_H_

#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>

namespace proofs::gpu {

enum class Mode { kOff, kAuto, kForce };

// A device failure: a kernel that did not compile or run, an allocation the
// device refused, or a self-test whose output differs from the CPU's.
class DeviceError : public std::runtime_error {
 public:
  using std::runtime_error::runtime_error;
};

// Whether this build has a device backend.
bool compiled();
// The mode in effect: kOff unless compiled(), GH_GPU (or set_mode) asks for
// the device, and the device passed its self-test.
Mode mode();
// Overrides GH_GPU. Not thread-safe against running proofs.
void set_mode(Mode m);
inline bool on() { return mode() != Mode::kOff; }
// The device's name and the backend's versions, for benchmark records; empty
// when the backend is not compiled in.
std::string description();

// Disables the device for the scope on the calling thread and the kernels
// it starts (parallel chunks consult the caller before they fork): the CPU
// retry after a DeviceError.
class ScopedCpuOnly {
 public:
  ScopedCpuOnly();
  ~ScopedCpuOnly();
  ScopedCpuOnly(const ScopedCpuOnly&) = delete;
  ScopedCpuOnly& operator=(const ScopedCpuOnly&) = delete;

 private:
  bool previous_;
};

// Counters of the calling process's device work, for the benchmarks' host
// and device split. Times are wall milliseconds inside the backend.
struct Stats {
  uint64_t calls = 0;         // backend entry points that reached the device
  uint64_t bytes_in = 0;      // table bytes handed to the device
  uint64_t bytes_hashed = 0;  // message bytes the hash kernels consumed
  double host_ms = 0;         // packing inputs and converting outputs
  double device_ms = 0;       // submission through completion of the kernels
};
Stats stats();
void reset_stats();

// A table of field elements in host memory. An element is ELT_WORDS 32-bit
// words whose little-endian bytes are the element's canonical encoding
// (Field::to_bytes_field); element (i, j), row i of column j, starts at
// words[i * row_stride + j * col_stride]. A row-major tableau region has
// col_stride = elt_words and row_stride = its row length in words; the
// outer provers' column-major tables have row_stride = elt_words and
// col_stride = nrow * elt_words.
struct TableView {
  const uint32_t* words = nullptr;
  size_t nrow = 0, ncol = 0;
  size_t elt_words = 0;
  size_t row_stride = 0, col_stride = 0;
};

enum class HashAlg { kSha256, kSha384 };
inline size_t digest_bytes(HashAlg h) { return h == HashAlg::kSha256 ? 32 : 48; }

// The Merkle commitment of a table's columns, in one device pass.
//
// Leaf j hashes prefix_j || column j, where prefix_j is the PREFIX_LEN
// bytes at prefix + j * prefix_stride (the leaf tag and the salt) and the
// column is its NROW elements' canonical bytes in row order. Inner node i
// hashes 0x02 || node 2i || node 2i+1, in the heap order of
// BasicMerkleTree (merkle/merkle_tree.h): leaves at [n, 2n), root at 1, for
// any n >= 1. HEAP receives the 2n digests (heap[0] unused, zero).
//
// Levels of at most HOST_LEVEL nodes are hashed by the host from the
// device's last level, where a dispatch costs more than the hashing.
void commit_columns(HashAlg alg, const TableView& table,
                    const uint8_t* prefix, size_t prefix_len,
                    size_t prefix_stride, uint8_t* heap);

// The inner nodes of the tree whose leaf digests are already in
// heap[n, 2n): fills heap[1, n).
void merkle_tree(HashAlg alg, uint8_t* heap, size_t n);

// The digests of N messages of MSG_LEN bytes each, message j at
// msgs + j * msg_stride (msg_stride a multiple of 4, at least MSG_LEN):
// the generic leaf path of fields whose memory is not their encoding.
void hash_messages(HashAlg alg, const uint8_t* msgs, size_t msg_len,
                   size_t msg_stride, size_t n, uint8_t* digests);

// ---- Reed-Solomon row extension over the Goldilocks subgroup ----
//
// The code of SubgroupReedSolomon<Fp64G> (algebra/subgroup_reed_solomon.h):
// a row's first N residues are its values at the points w^bitrev(t) of the
// subgroup of order N = 2^log_n, w = g^(2^(K - log_n)) for the root g of
// order 2^K, and position k N + t, k >= 1, is the value at
// g^bitrev(k N, K) * w^bitrev(t). A message has n = N or n = N - 1 values;
// with N - 1, position N - 1 is the value that makes the degree less than
// N - 1. An element has COMPS base-field coordinates (1, 2 or 4: F_p and
// its extensions, encoded coordinate by coordinate), each a canonical
// residue in 8 little-endian bytes.
struct GoldilocksCode {
  size_t n = 0, m = 0;  // message and codeword lengths, in elements
  unsigned log_n = 0;   // N = 2^log_n
  unsigned K = 0;
  uint64_t g = 0;       // a primitive 2^K-th root of unity
  size_t comps = 1;
};

// Extends NROWS rows in place: element t of row r, coordinate c, is
// rows[(r * row_stride + t) * comps + c]. Reads the positions [0, n) of
// each row and writes [n, m): the same residues as
// SubgroupReedSolomon::interpolate on each coordinate.
void extend_rows(const GoldilocksCode& code, uint64_t* rows, size_t nrows,
                 size_t row_stride);

// Elementwise products on the device, for the differential tests and the
// throughput record (gpu_kernel_bench): out[i] = a[i] * b[i]^reps over N
// elements, REPS products each inside the kernel. Goldilocks elements are canonical residues; binary-field
// elements are LIMBS 32-bit words (4: GF(2^128); 8: GF(2^256)).
void goldilocks_mul(const uint64_t* a, const uint64_t* b, size_t n,
                    uint64_t* out, size_t reps = 1);
void binary_mul(size_t limbs, const uint32_t* a, const uint32_t* b, size_t n,
                uint32_t* out, size_t reps = 1);

// ---- the additive transform's cosets, binary fields ----
//
// The forward transform of LCH14 (gf2k/lch14.h) on whole cosets: from the
// 2^l coefficients of a row in the novel polynomial basis, the row's values
// at the codeword positions [first * 2^l, (first + nc) * 2^l). An element
// is LIMBS 32-bit words, its memory in GF2_128 (4) or GF2_256 (8). WHAT is
// the transform's table of normalized subspace-polynomial values,
// what[(i * bits + j) * limbs] holding W^_i(beta_j) for i < l, j < bits,
// with every position below 2^bits.
struct BinaryCode {
  size_t limbs = 0;
  unsigned l = 0;
  size_t first = 0, nc = 0;
  unsigned bits = 0;
  const uint32_t* what = nullptr;
};
// Row r's coefficients are the 2^l elements at coeffs + r * coeff_stride
// (strides in words), and its nc * 2^l values go to out + r * out_stride.
void binary_coset_fft(const BinaryCode& code, const uint32_t* coeffs,
                      size_t coeff_stride, size_t nrows, uint32_t* out,
                      size_t out_stride);
// Whether the device multiplies in binary fields faster than the host. No
// GPU has a carry-less multiplier, and a CPU core does (PMULL, PCLMULQDQ):
// on Apple silicon one core is as fast as the whole device
// (docs/gpu-prover.md), so the Metal backend answers false and mode kAuto
// keeps binary-field arithmetic on the CPU. The CUDA backend answers true,
// an expectation that has not been measured.
bool binary_arithmetic_pays();

// The Merkle commitment of N serialized leaves: message j, the MSG_LEN
// bytes at msgs + j * msg_stride, is leaf j's whole hash input (tag, salt
// and column), and HEAP receives the tree as in commit_columns. The path of
// a field whose elements are not their encodings in memory: the host writes
// each column's canonical bytes, the device hashes.
void commit_messages(HashAlg alg, const uint8_t* msgs, size_t msg_len,
                     size_t msg_stride, size_t n, uint8_t* heap);

// The crossover sizes of mode kAuto, in bytes hashed (commit_columns,
// hash_messages), in leaves (merkle_tree), in residues (extend_rows) and in
// elements (binary_coset_fft): below them the caller keeps its CPU routine. kForce ignores them. Measured on an M2 Pro against one
// CPU thread and against the fork-join pool (docs/gpu-prover.md).
struct Crossover {
  size_t commit_bytes;
  size_t tree_leaves;
  size_t extend_residues;  // extend_rows: nrows * m * comps
  size_t binary_elements;  // binary_coset_fft: nrows * nc * 2^l
};
// THREADED: whether the calling thread has a parallel runner, whose
// crossover is higher.
Crossover crossover(bool threaded);
inline bool use_for_commit(size_t bytes, bool threaded) {
  const Mode m = mode();
  return m == Mode::kForce ||
         (m == Mode::kAuto && bytes >= crossover(threaded).commit_bytes);
}
// commit_messages: the host's serialization is part of its cost, so its
// crossover is twice commit_columns'.
inline bool use_for_serialized_commit(size_t bytes, bool threaded) {
  const Mode m = mode();
  return m == Mode::kForce ||
         (m == Mode::kAuto && bytes >= 2 * crossover(threaded).commit_bytes);
}
inline bool use_for_extend(size_t residues, bool threaded) {
  const Mode m = mode();
  return m == Mode::kForce ||
         (m == Mode::kAuto && residues >= crossover(threaded).extend_residues);
}
inline bool use_for_binary(size_t elements, bool threaded) {
  const Mode m = mode();
  return m == Mode::kForce ||
         (m == Mode::kAuto && binary_arithmetic_pays() &&
          elements >= crossover(threaded).binary_elements);
}
inline bool use_for_tree(size_t leaves, bool threaded) {
  const Mode m = mode();
  return m == Mode::kForce ||
         (m == Mode::kAuto && leaves >= crossover(threaded).tree_leaves);
}

}  // namespace proofs::gpu

#endif  // PRIVACY_PROOFS_ZK_LIB_GPU_GPU_BACKEND_H_
