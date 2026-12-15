"""Reference evaluation of the final RS opening in the signed aggregate."""

from functools import cache
import struct

from check_signed_private_leaf_rows import ROOT, power256, require

GOLD = 2**64 - 2**32 + 1
BINARY_MODULUS = (1 << 256) | 0x425


def binary_reduce(x):
    while high := x >> 256:
        x ^= (high << 256) ^ (high << 10) ^ (high << 5) ^ (high << 2) ^ high
    return x


def binary_mul(a, b):
    # Four carry-free polynomial bits per step. Grid coordinates are small.
    if not a or not b:
        return 0
    if a.bit_length() < b.bit_length():
        a, b = b, a
    multiples = [0, a]
    for shift in (1, 2, 3):
        term = a << shift
        multiples += [v ^ term for v in multiples]
    result = 0
    shift = 0
    while b:
        result ^= multiples[b & 15] << shift
        shift += 4
        b >>= 4
    return binary_reduce(result)


def binary_inverse(x):
    require(x != 0, "zero interpolation denominator")
    left, right, a, b = x, BINARY_MODULUS, 1, 0
    while left != 1:
        shift = left.bit_length() - right.bit_length()
        if shift < 0:
            left, right, a, b = right, left, b, a
            shift = -shift
        left ^= right << shift
        a ^= b << shift
    return binary_reduce(a)


def odd_line(lo, hi, challenge):
    change = odd_mul(tuple(high-low for low, high in zip(lo, hi)), challenge)
    return tuple((x+y) % GOLD for x, y in zip(lo, change))


def odd_mul(a, b):
    # Four polynomial-basis limbs with X^4 = 7.
    product = [0] * 7
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i+j] += x*y
    for i in range(6, 3, -1):
        product[i-4] += 7*product[i]
    return tuple(x % GOLD for x in product[:4])


def odd_inverse(x):
    require(any(x), "zero terminal pivot weight")
    out = (1, 0, 0, 0)
    power = GOLD**4 - 2
    while power:
        if power & 1:
            out = odd_mul(out, x)
        x = odd_mul(x, x)
        power >>= 1
    return out


def values(raw, binary):
    if binary:
        return [int.from_bytes(raw[i:i+32], "little") for i in range(0, len(raw), 32)]
    return list(struct.iter_unpack("<4Q", raw))


def value_bytes(value, binary):
    if binary:
        return value.to_bytes(32, "little")
    return struct.pack("<4Q", *value)


def terminal_pivot(challenges, binary):
    require(2 <= len(challenges) <= 7, "invalid terminal challenge count")
    one = 1 if binary else (1, 0, 0, 0)
    weight = one
    row = 0
    for challenge in challenges:
        high = challenge == one
        row = 2*row + high
        if not high:
            factor = one ^ challenge if binary else tuple(
                (x-y) % GOLD for x, y in zip(one, challenge))
            weight = binary_mul(weight, factor) if binary else odd_mul(weight, factor)
    return row, binary_inverse(weight) if binary else odd_inverse(weight)


def restore_column(data, challenges, wanted, binary, pivot=None):
    require(2 <= len(challenges) <= 7 and len(data) == ((1 << len(challenges))-1)*32,
            "invalid omitted terminal column size")
    if not binary:
        require(all(limb < GOLD for (limb,) in struct.iter_unpack("<Q", data)),
                "noncanonical arithmetic field element")
    row, inverse = pivot if pivot is not None else terminal_pivot(challenges, binary)
    entries = [data[i:i+32] for i in range(0, len(data), 32)]
    entries.insert(row, bytes(32))
    zeroed = b"".join(entries)
    current = folded_column(zeroed, challenges, binary)
    if binary:
        missing = binary_mul(wanted ^ current, inverse)
    else:
        missing = odd_mul(tuple((x-y) % GOLD for x, y in zip(wanted, current)), inverse)
    entries[row] = value_bytes(missing, binary)
    return b"".join(entries)


def folded_column(data, challenges, binary):
    row = values(data, binary)
    for point in challenges:
        half = len(row)//2
        if binary:
            row = [lo ^ binary_mul(point, lo ^ hi) for lo, hi in zip(row[:half], row[half:])]
        else:
            row = [odd_line(lo, hi, point) for lo, hi in zip(row[:half], row[half:])]
    return row[0]


def odd_product(factors):
    out = 1
    for value in factors:
        out = out * value % GOLD
    return out


def odd_evaluations(message, n, positions):
    # The native odd domain is a subgroup of the base field. Evaluate each
    # of the four coordinates using ordinary Lagrange interpolation.
    root = pow(7, (GOLD-1)//n, GOLD)
    nodes = [pow(root, j, GOLD) for j in range(len(message))]
    normalized = []
    for i, (node, value) in enumerate(zip(nodes, message)):
        den = odd_product(node-x for j, x in enumerate(nodes) if j != i)
        weight = pow(den, -1, GOLD)
        normalized.append(tuple(weight*x % GOLD for x in value))
    for j in positions:
        if j < len(message):
            yield message[j]
            continue
        point = pow(root, j, GOLD)
        differences = [(point-x) % GOLD for x in nodes]
        numerator = odd_product(differences)
        weights = [numerator * pow(d, -1, GOLD) % GOLD for d in differences]
        yield tuple(sum(w*y[limb] for w, y in zip(weights, normalized)) % GOLD
                    for limb in range(4))


@cache
def binary_basis(bits):
    """Powers of the wallet root or the native subfield generator."""
    require(bits in (16, 32, 128), "unsupported binary subfield")
    root = ROOT if bits == 128 else power256(2, ((1 << 256)-1)//((1 << bits)-1))
    basis = [1]
    for _ in range(1, bits):
        basis.append(binary_mul(basis[-1], root))
    return basis


def binary_point(index, bits):
    if not bits:
        return index
    basis = binary_basis(bits)
    require(0 <= index < 1 << bits, "grid point outside the binary subfield")
    value = 0
    while index:
        low = index & -index
        value ^= basis[low.bit_length()-1]
        index ^= low
    return value


def binary_evaluations(message, positions, grid_bits=0):
    # For D_i = product_{j != i}(i xor j), split [0,k) into aligned
    # power-of-two intervals. XOR maps each interval to one aligned interval.
    # Prefix products with factor zero omitted give its product in O(1).
    @cache
    def point(i):
        return binary_point(i, grid_bits)

    k = len(message)
    size = 1 << (k-1).bit_length()
    prefix = [1] * (size+1)
    for x in range(1, size):
        prefix[x+1] = binary_mul(prefix[x], point(x))
    inv_prefix = [1] * (size+1)
    inv_prefix[size] = binary_inverse(prefix[size])
    for x in range(size-1, 0, -1):
        inv_prefix[x] = binary_mul(inv_prefix[x+1], point(x))
    intervals = []
    start = 0
    for bit in reversed(range(k.bit_length())):
        width = 1 << bit
        if k & width:
            intervals.append((start, width))
            start += width
    normalized = []
    for i, value in enumerate(message):
        for start, width in intervals:
            lo = (start ^ i) & -width
            value = binary_mul(value, binary_mul(prefix[lo], inv_prefix[lo+width]))
        normalized.append(value)

    inverse = cache(binary_inverse)
    for pos in positions:
        if pos < k:
            yield message[pos]
            continue
        product = 1
        total = 0
        for i, value in enumerate(normalized):
            diff = point(pos ^ i)
            product = binary_mul(product, diff)
            total ^= binary_mul(value, inverse(diff))
        yield binary_mul(product, total)


def terminal_targets(k, n, child, positions, binary, grid_bits=0):
    require(0 < k <= n and len(child) >= 32*k, "invalid final codeword size")
    message = values(child[:32*k], binary)
    return list(binary_evaluations(message, positions, grid_bits) if binary else
                odd_evaluations(message, n, positions))


def check_terminal(k, n, child, positions, columns, raw_challenges, binary,
                   omitted=False, *, targets=None):
    require(2 <= len(raw_challenges) <= 7 and all(len(r) == 32 for r in raw_challenges),
            "invalid terminal dimensions")
    width = (1 << len(raw_challenges)) - int(omitted)
    require(0 < k <= n and len(child) >= 32*k and len(positions) == len(columns)
            and all(len(c) == 32*width for c in columns), "invalid final codeword or column size")
    challenges = values(b"".join(raw_challenges), binary)
    expected = terminal_targets(k, n, child, positions, binary) if targets is None else targets
    require(len(expected) == len(positions), "wrong terminal evaluation count")
    pivot = terminal_pivot(challenges, binary) if omitted else None
    restored = []
    for pos, wanted, data in zip(positions, expected, columns):
        if omitted:
            data = restore_column(data, challenges, wanted, binary, pivot)
        require(folded_column(data, challenges, binary) == wanted,
                f"terminal Reed–Solomon equation failed at column {pos}")
        restored.append(data)
    return restored
