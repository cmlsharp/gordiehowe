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

class DAG:
    def __init__(self):
        self.nodes=[]; self.ids={}
    def gate(self, kind, *args):
        k=(kind,)+args
        if k not in self.ids:
            self.ids[k]=len(self.nodes); self.nodes.append(k)
        return self.ids[k]
    def reachable(self, roots):
        seen=set(); stack=list(roots)
        while stack:
            x=stack.pop()
            if x in seen:continue
            seen.add(x)
            kind,*args=self.nodes[x]
            if kind in ('inv',):stack.append(args[0])
            elif kind in ('band','bxor'):stack.extend(args)
        return seen
    def profile(self,roots):
        seen=self.reachable(roots); by={}
        for x in seen:
            k=self.nodes[x][0];by[k]=by.get(k,0)+1
        return len(seen),by

def sha256_profile():
    d=DAG(); z=d.gate('zero');o=d.gate('one')
    I=lambda *p:d.gate('input',*p)
    X=lambda a,b:d.gate('bxor',a,b)
    A=lambda a,b:d.gate('band',a,b)
    N=lambda a:d.gate('inv',a)
    def wx(x,y):return tuple(X(a,b) for a,b in zip(x,y))
    def wa(x,y):return tuple(A(a,b) for a,b in zip(x,y))
    def wn(x):return tuple(N(a) for a in x)
    def ror(x,n):return tuple(x[(i+n)%32] for i in range(32))
    def shr(x,n):return tuple(x[i+n] if i+n<32 else z for i in range(32))
    def add(x,y):
        carry=z; out=[]
        for a,b in zip(x,y):
            out.append(X(a,X(b,carry)))
            carry=X(A(a,b),A(X(a,b),carry))
        return tuple(out)
    def chain(*xs):
        a=xs[0]
        for b in xs[1:]:a=add(a,b)
        return a
    def sigma(x,p,q,r):return wx(wx(ror(x,p),ror(x,q)),ror(x,r))
    def ch(e,f,g):return wx(wa(e,f),wa(wn(e),g))
    def maj(a,b,c):return wx(wx(wa(a,b),wa(a,c)),wa(b,c))
    state=[tuple(I('state',w,j) for j in range(32)) for w in range(8)]
    window=[tuple(I('block',w,j) for j in range(32)) for w in range(16)]
    init=state
    # K bits only change which of the same global one/zero nodes is used.
    # Use FIPS constants to match the literal source value at each round.
    K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]
    assert len(K)==64
    for r in range(64):
        a,b,c,dd,e,f,g,h=state
        kval=tuple(o if (K[r]>>j)&1 else z for j in range(32))
        t1=chain(h,sigma(e,6,11,25),ch(e,f,g),kval,window[0])
        t0=chain(t1,sigma(a,2,13,22),maj(a,b,c))
        state=[t0,a,b,c,add(dd,t1),e,f,g]
        if r<48:
            w0=window[0];w1=window[1];w9=window[9];w14=window[14]
            s0=wx(wx(ror(w1,7),ror(w1,18)),shr(w1,3))
            s1=wx(wx(ror(w14,17),ror(w14,19)),shr(w14,10))
            new=chain(w0,s0,w9,s1)
        else:new=(z,)*32
        window=window[1:]+[new]
    out=[add(init[i],state[i]) for i in range(8)]
    roots=[x for w in out for x in w]
    seen, profile=d.profile(roots)
    assert len(roots) == 256 and profile['input'] == 768
    assert seen == sum(profile.values())
    return profile

def keccak_profile():
    d=DAG();z=d.gate('zero');o=d.gate('one')
    I=lambda x,y,z:d.gate('input',x,y,z)
    X=lambda a,b:d.gate('bxor',a,b)
    A=lambda a,b:d.gate('band',a,b)
    N=lambda a:d.gate('inv',a)
    s=[[[I(x,y,z) for z in range(64)] for y in range(5)] for x in range(5)]
    # rho offsets from Keccak-f1600 specification, x-major.
    rho=[[0,36,3,41,18],[1,44,10,45,2],[62,6,43,15,61],[28,55,25,21,56],[27,20,39,8,14]]
    RC=[0x0000000000000001,0x0000000000008082,0x800000000000808A,0x8000000080008000,0x000000000000808B,0x0000000080000001,0x8000000080008081,0x8000000000008009,0x000000000000008A,0x0000000000000088,0x0000000080008009,0x000000008000000A,0x000000008000808B,0x800000000000008B,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x000000000000800A,0x800000008000000A,0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008]
    for r in range(24):
        col=[[X(X(X(X(s[x][0][z],s[x][1][z]),s[x][2][z]),s[x][3][z]),s[x][4][z]) for z in range(64)] for x in range(5)]
        theta=[[[X(s[x][y][z],X(col[(x+4)%5][z],col[(x+1)%5][(z-1)%64])) for z in range(64)] for y in range(5)] for x in range(5)]
        rho_s=[[[theta[x][y][(z-rho[x][y])%64] for z in range(64)] for y in range(5)] for x in range(5)]
        pi=[[[rho_s[(x+3*y)%5][x][z] for z in range(64)] for y in range(5)] for x in range(5)]
        chi=[[[X(pi[x][y][z],A(N(pi[(x+1)%5][y][z]),pi[(x+2)%5][y][z])) for z in range(64)] for y in range(5)] for x in range(5)]
        s=[[[X(chi[x][y][bit], o if x == 0 and y == 0 and (RC[r] >> bit) & 1 else z)
             for bit in range(64)] for y in range(5)] for x in range(5)]
    roots=[s[x][y][z] for x in range(5) for y in range(5) for z in range(64)]
    seen,profile=d.profile(roots)
    assert len(roots) == 1600 and profile['input'] == 1600
    assert seen == sum(profile.values())
    return profile

if __name__=='__main__':
    for name, profile in [('SHA-256 compressor', sha256_profile()),
                          ('Keccak-f[1600]', keccak_profile())]:
        print(f'{name}: {profile}')
        print(f'  gate/equation cells = {sum(profile.values()):,}')
        print(f'  allocated cells with Option sentinel = {1 + sum(profile.values()):,}')
