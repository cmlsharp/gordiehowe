-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAParent
public import GordieHowe.ProofSystem.Folding.V2SHA256RoundGates

@[expose] public section

/-!
# Word-level native SHA round

The parent builder's `compress` uses a different binary tree of additions
than the sequential expression in the reference SHA-256 round. The tree is
equal modulo `2^32` by associativity. The field row realization of its
individual add, sigma, choice, and majority nodes is in
`AggregateNativeSHAGates`.
-/

namespace GordieHowe.Folding.AggregateNativeSHARound

open V2WalletHash

def nativeRound (s : SHA256.State) (word k : UInt32) : SHA256.State :=
  let s1 := SHA256.rotate s.e 6 ^^^ SHA256.rotate s.e 11 ^^^ SHA256.rotate s.e 25
  let ch := (s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)
  let t1 := (s.h + s1) + (ch + (k + word))
  let s0 := SHA256.rotate s.a 2 ^^^ SHA256.rotate s.a 13 ^^^ SHA256.rotate s.a 22
  let maj := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  let t2 := s0 + maj
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

theorem nativeRound_eq_reference (s : SHA256.State) (word k : UInt32) :
    nativeRound s word k = SHA256.round s word k := by
  simp only [nativeRound, SHA256.round, UInt32.add_assoc]

/-- Rolling 16-word view of the native `w[t]` recurrence. The last 16
updates are irrelevant once all 64 words have been consumed, matching the
reference's zero placeholder there. -/
def nativeAdvance (w : Fin 16 → UInt32) (r : Fin 64) : Fin 16 → UInt32 :=
  let s0 := SHA256.rotate (w 1) 7 ^^^ SHA256.rotate (w 1) 18 ^^^ ((w 1) >>> 3)
  let s1 := SHA256.rotate (w 14) 17 ^^^ SHA256.rotate (w 14) 19 ^^^ ((w 14) >>> 10)
  Fin.snoc (fun i => w i.succ)
    (if r.val < 48 then ((w 0 + s0) + (w 9 + s1)) else 0)

theorem nativeAdvance_eq_reference (w : Fin 16 → UInt32) (r : Fin 64) :
    nativeAdvance w r = SHA256.advance w r := by
  simp only [nativeAdvance, SHA256.advance, UInt32.add_assoc]

def nativeCompress (s : SHA256.State) (words : Fin 16 → UInt32) : SHA256.State :=
  let out := ((List.finRange 64).foldl (fun (p : SHA256.State × Vector UInt32 16) r =>
    (nativeRound p.1 (p.2.get 0) (SHA256.constants.get r),
      Vector.ofFn (nativeAdvance p.2.get r)))
    (s, Vector.ofFn words)).1
  ⟨s.a + out.a, s.b + out.b, s.c + out.c, s.d + out.d,
   s.e + out.e, s.f + out.f, s.g + out.g, s.h + out.h⟩

theorem nativeCompress_eq_reference (s : SHA256.State) (words : Fin 16 → UInt32) :
    nativeCompress s words = SHA256.compress s words := by
  simp only [nativeCompress, SHA256.compress,
    nativeRound_eq_reference, nativeAdvance_eq_reference]

end GordieHowe.Folding.AggregateNativeSHARound
