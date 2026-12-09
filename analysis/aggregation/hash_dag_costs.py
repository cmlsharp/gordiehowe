"""Count reachable structural Boolean gates in the checked Lean hash circuits.

The constructor keys below are exactly `V2SHA256GateCore.Gate`'s `input`,
`zero`, `one`, `inv`, `band`, and `bxor` constructors. Interning by ordered
constructor and child IDs implements Lean's structural equality: XOR and AND
arguments are deliberately not canonicalized. The final-root traversal
implements `V2FiniteGateDAG.equationCells`, so dead gates from a final SHA
window advance are excluded. Each reachable gate contributes one quadratic
equation and one cell; `V2FiniteGateDAG` allocates one further Option sentinel.

Sources: V2SHA256WordGates, RoundGates, AdvanceGates, FlatCompress,
FeedforwardGates, V2KeccakGate, V2WalletHash, and vendored Keccak constants.
Run `python3 analysis/aggregation/hash_dag_costs.py` from the repository root.
"""

import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]


def lean_array(relative_path, definition):
    """Read a literal Lean `#[...]` array from the pinned local source."""
    source = (ROOT / relative_path).read_text()
    match = re.search(rf"\bdef {definition}\b.*?#\[(.*?)\]", source, re.S)
    if match is None:
        raise ValueError(f"missing Lean literal array {definition} in {relative_path}")
    tokens = re.findall(r"0x[0-9a-fA-F]+|\b[0-9]+\b", match[1])
    return [int(token, 0) for token in tokens]


class DAG:
    def __init__(self):
        self.nodes = []
        self.ids = {}

    def gate(self, kind, *args):
        key = (kind,) + args
        if key not in self.ids:
            self.ids[key] = len(self.nodes)
            self.nodes.append(key)
        return self.ids[key]

    def reachable(self, roots):
        seen = set()
        stack = list(roots)
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            kind, *args = self.nodes[x]
            if kind == 'inv':
                stack.append(args[0])
            elif kind in ('band', 'bxor'):
                stack.extend(args)
        return seen

    def profile(self, roots):
        seen = self.reachable(roots)
        by_kind = {}
        for x in seen:
            kind = self.nodes[x][0]
            by_kind[kind] = by_kind.get(kind, 0) + 1
        return by_kind


def sha256_profile():
    """Reachable gates of `V2SHA256FlatCompress.compressWords`."""
    dag = DAG()
    zero = dag.gate('zero')
    one = dag.gate('one')
    input_gate = lambda *address: dag.gate('input', *address)
    xor = lambda a, b: dag.gate('bxor', a, b)
    band = lambda a, b: dag.gate('band', a, b)
    inv = lambda a: dag.gate('inv', a)

    def wx(x, y):
        return tuple(xor(a, b) for a, b in zip(x, y))

    def wa(x, y):
        return tuple(band(a, b) for a, b in zip(x, y))

    def wn(x):
        return tuple(inv(a) for a in x)

    def ror(x, n):
        return tuple(x[(i + n) % 32] for i in range(32))

    def shr(x, n):
        return tuple(x[i + n] if i + n < 32 else zero for i in range(32))

    def add(x, y):
        # Exactly V2SHA256WordGates.carryGate and wadd. The last carry is
        # constructed here but is not reachable from any 32-bit output.
        carry = zero
        out = []
        for a, b in zip(x, y):
            out.append(xor(a, xor(b, carry)))
            carry = xor(band(a, b), band(xor(a, b), carry))
        return tuple(out)

    def chain(*xs):
        result = xs[0]
        for value in xs[1:]:
            result = add(result, value)
        return result

    def sigma(x, p, q, r):
        return wx(wx(ror(x, p), ror(x, q)), ror(x, r))

    def choose(e, f, g):
        return wx(wa(e, f), wa(wn(e), g))

    def majority(a, b, c):
        return wx(wx(wa(a, b), wa(a, c)), wa(b, c))

    state = [tuple(input_gate('state', w, j) for j in range(32))
             for w in range(8)]
    window = [tuple(input_gate('block', w, j) for j in range(32))
              for w in range(16)]
    initial_state = state
    # K bits only change which of the same global one/zero nodes is used.
    # Use FIPS constants to match the literal source value at each round.
    constants = lean_array(
        'formal/GordieHowe/ProofSystem/Folding/V2WalletHash.lean', 'constants')
    assert len(constants) == 64
    for r in range(64):
        a, b, c, d, e, f, g, h = state
        k_word = tuple(one if (constants[r] >> j) & 1 else zero
                       for j in range(32))
        t1 = chain(h, sigma(e, 6, 11, 25), choose(e, f, g),
                   k_word, window[0])
        new_a = chain(t1, sigma(a, 2, 13, 22), majority(a, b, c))
        state = [new_a, a, b, c, add(d, t1), e, f, g]
        if r < 48:
            w0, w1, w9, w14 = window[0], window[1], window[9], window[14]
            s0 = wx(wx(ror(w1, 7), ror(w1, 18)), shr(w1, 3))
            s1 = wx(wx(ror(w14, 17), ror(w14, 19)), shr(w14, 10))
            new_word = chain(w0, s0, w9, s1)
        else:
            new_word = (zero,) * 32
        window = window[1:] + [new_word]
    output = [add(initial_state[i], state[i]) for i in range(8)]
    roots = [gate for word in output for gate in word]
    profile = dag.profile(roots)
    assert len(roots) == 256 and profile['input'] == 768
    return profile

def keccak_profile():
    """Reachable gates of `V2KeccakGate.permute inputState`."""
    dag = DAG()
    zero = dag.gate('zero')
    one = dag.gate('one')
    input_gate = lambda x, y, bit: dag.gate('input', x, y, bit)
    xor = lambda a, b: dag.gate('bxor', a, b)
    band = lambda a, b: dag.gate('band', a, b)
    inv = lambda a: dag.gate('inv', a)
    state = [[[input_gate(x, y, bit) for bit in range(64)]
              for y in range(5)] for x in range(5)]

    vendor = 'formal/Vendor/HashSig/SLHDSA/Concrete/Keccak.lean'
    rho_lut = lean_array(vendor, 'rhoLUT')
    constants = lean_array(vendor, 'roundConstants')
    assert len(rho_lut) == 25 and len(constants) == 24
    rho = [[rho_lut[x + 5 * y] for y in range(5)] for x in range(5)]

    for r in range(24):
        # column, theta, rho, pi, chi, and iota follow V2KeccakGate in order.
        columns = [[
            xor(xor(xor(xor(state[x][0][bit], state[x][1][bit]),
                        state[x][2][bit]), state[x][3][bit]),
                state[x][4][bit])
            for bit in range(64)] for x in range(5)]
        theta = [[[
            xor(state[x][y][bit],
                xor(columns[(x + 4) % 5][bit],
                    columns[(x + 1) % 5][(bit - 1) % 64]))
            for bit in range(64)] for y in range(5)] for x in range(5)]
        rotated = [[[
            theta[x][y][(bit - rho[x][y]) % 64]
            for bit in range(64)] for y in range(5)] for x in range(5)]
        permuted = [[[
            rotated[(x + 3 * y) % 5][x][bit]
            for bit in range(64)] for y in range(5)] for x in range(5)]
        mixed = [[[
            xor(permuted[x][y][bit],
                band(inv(permuted[(x + 1) % 5][y][bit]),
                     permuted[(x + 2) % 5][y][bit]))
            for bit in range(64)] for y in range(5)] for x in range(5)]
        state = [[[
            xor(mixed[x][y][bit],
                one if x == 0 and y == 0 and (constants[r] >> bit) & 1
                else zero)
            for bit in range(64)] for y in range(5)] for x in range(5)]

    roots = [state[x][y][bit] for x in range(5) for y in range(5)
             for bit in range(64)]
    profile = dag.profile(roots)
    assert len(roots) == 1600 and profile['input'] == 1600
    return profile


if __name__ == '__main__':
    for name, profile in [('SHA-256 compressor', sha256_profile()),
                          ('Keccak-f[1600]', keccak_profile())]:
        print(f'{name}: {profile}')
        print(f'  gate/equation cells = {sum(profile.values()):,}')
        print(f'  allocated cells with Option sentinel = {1 + sum(profile.values()):,}')
