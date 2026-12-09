-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedFreshFront

@[expose] public section

/-! Deterministic native replay at the H fork boundary. -/

namespace GordieHowe.Folding.V2SignedFreshReplay

open GordieHowe.Folding
open GordieHowe.Folding.V2SignedOpeningPair
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.SPBCS

theorem prior_success_front {K : Type} {g l κ s : ℕ}
    (sys : SystemMeta) (rd : CReader K)
    (side : V2WalletWireSigned.Domain) (early : ℕ)
    (reduce : Reduction K g l κ) (x : Context) (domain : ByteArray)
    (B : V2OpeningReplay.Boundary K g l s κ 32)
    (hprior : prior s sys rd side early reduce x domain = some B) :
    ∃ ps main pre,
      prefixes x.2 x.1 sys = some ps ∧ ps.getLast? = some main ∧
      V2WalletWireBranches.preGamma x.2 main side = some pre ∧
      B.transcript = ⟨pre, x.2.seed⟩ ∧ B.cursor = none := by
  unfold prior at hprior
  cases hps : prefixes x.2 x.1 sys with
  | none => simp [hps] at hprior
  | some ps =>
      cases hbatchPre : ps[early]? with
      | none => simp [hps, hbatchPre] at hprior
      | some batchPre =>
          cases hmain : ps.getLast? with
          | none => simp [hps, hbatchPre, hmain] at hprior
          | some main =>
              cases hpre : V2WalletWireBranches.preGamma x.2 main side with
              | none => simp [hps, hbatchPre, hmain, hpre] at hprior
              | some pre =>
                  cases hr : reduce x domain main with
                  | none => simp [hps, hbatchPre, hmain, hpre, hr] at hprior
                  | some r =>
                      cases hb : drawBatch rd g s x.2.seed batchPre with
                      | none =>
                          simp [hps, hbatchPre, hmain, hpre, hr, hb] at hprior
                      | some batch =>
                          simp [hps, hbatchPre, hmain, hpre, hr, hb] at hprior
                          have hB : B =
                              ⟨⟨pre, x.2.seed⟩, none, batch, r.target,
                                r.accumulate⟩ := hprior.symm
                          subst B
                          exact ⟨ps, main, pre, rfl, hmain, hpre, rfl, rfl⟩

/-- The actual signed A/H `prior` routine gives the same transcript and
cursor on the surrogate and freshly completed packet whenever both local
reducers succeed. Its target and accumulator can differ; they do not feed
the challenge stream before E. -/
theorem completed_prior_front {K : Type} {g l κ s : ℕ}
    (sys : SystemMeta) (rd : CReader K)
    (side : V2WalletWireSigned.Domain) (early : ℕ)
    (reduce : Reduction K g l κ)
    (statement : ByteArray)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert)
    (base : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow Codec.FieldBytes.gf2_128
        V2WalletWireSigned.nativeBinaryReader flag)
    (domainBase domainCompleted : ByteArray)
    (BBase BCompleted : V2OpeningReplay.Boundary K g l s κ 32)
    (hbase : prior s sys rd side early reduce
      (statement, V2WalletWireSignedRows.signedPacket seed phase a base sealBytes)
      domainBase = some BBase)
    (hcompleted : prior s sys rd side early reduce
      (statement, V2WalletWireSignedRows.signedPacket seed phase a
        (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
          nonceBits privateRow) sealBytes)
      domainCompleted = some BCompleted) :
    BBase.transcript = BCompleted.transcript ∧
      BBase.cursor = BCompleted.cursor := by
  obtain ⟨ps, main, pre, hps, hmain, hpre, htrans, hcursor⟩ :=
    prior_success_front sys rd side early reduce _ domainBase BBase hbase
  obtain ⟨ps', main', pre', hps', hmain', hpre', htrans', hcursor'⟩ :=
    prior_success_front sys rd side early reduce _ domainCompleted
      BCompleted hcompleted
  have hprefix := V2SignedFreshFront.completed_prefixes seed phase a base
    sealBytes hidden hhidden nonceBits privateRow statement sys
  have heqps : ps = ps' := Option.some.inj (hps.symm.trans (hprefix.trans hps'))
  subst ps'
  have heqmain : main = main' := Option.some.inj (hmain.symm.trans hmain')
  subst main'
  have hfork := V2SignedFreshFront.completed_preGamma seed phase a base
    sealBytes hidden hhidden nonceBits privateRow main side
  have heqpre : pre = pre' := Option.some.inj (hpre.symm.trans (hfork.trans hpre'))
  subst pre'
  exact ⟨htrans.trans htrans'.symm, hcursor.trans hcursor'.symm⟩

theorem load_challenge_origin {K : Type} {Ctx : Type} [Field K] [DecidableEq K]
    {fb sb g l κ n kS cap extra : ℕ}
    (FB : Codec.FieldBytes K fb)
    (SB : V2WalletWire.SubfieldReader K sb)
    (S : V2WalletWireOuter.OuterShape) (L : V2WalletWire.Layout)
    (rd : CReader K)
    (ro : GordieHowe.QROM.Query L.digestBytes L.saltBytes kS cap →
      GordieHowe.QROM.Out L.digestBytes (extra + 4 * (g + l) * fb))
    (priorFn : Ctx → ByteArray →
      Option (V2OpeningReplay.Boundary K g l L.polyS κ kS))
    (restricted : Bool) (hq : L.nreq ≤ n - L.block)
    (x : Ctx) (domain : ByteArray)
    (I : V2OpeningReplay.Input K
      (V2WalletWireOuter.componentLayout fb S L) g l κ n kS)
    (hload : V2OpeningReplay.load FB SB S L rd ro priorFn restricted hq
      x domain = some I) :
    ∃ B, priorFn x domain = some B ∧
      V2EvaluationTranscript.throughRoundsAt FB rd g l ro restricted
        B.transcript B.cursor I.packet.responses = some I.challenges := by
  unfold V2OpeningReplay.load at hload
  by_cases hs : (S.rootBytes != L.digestBytes || L.quad0 != 0 ||
      L.quad2 != 0 || L.sentRows != g + 1) = true
  · simp [hs] at hload
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hload
    cases hp : V2WalletWireOuter.parseOuter FB SB S L false domain with
    | none => simp [hp] at hload
    | some pair =>
        rcases pair with ⟨unused, p⟩
        by_cases hrem : (!p.remainder.isEmpty) = true
        · simp [hp, hrem] at hload
          simp [hload.1] at hrem
        · cases hprior : priorFn x domain with
          | none => simp [hp, hrem, hprior] at hload
          | some B =>
              cases hch : V2EvaluationTranscript.throughRoundsAt FB rd g l ro
                  restricted B.transcript B.cursor p.responses with
              | none => simp [hp, hrem, hprior, hch] at hload
              | some ch =>
                  cases hix : V2ResponseSampler.draw FB
                      (V2EvaluationTranscript.trim ro) ch.beforeE
                      (V2ResponseReplay.eResponse p.responses) hq with
                  | none => simp [hp, hrem, hprior, hch, hix] at hload
                  | some ix =>
                      simp [hp, hrem, hprior, hch, hix] at hload
                      have hI := hload.2
                      subst I
                      exact ⟨B, rfl, hch⟩

/-- A successful literal opening load returns the exact `parseOuter` packet
from the same domain byte array. -/
theorem load_packet_origin {K : Type} {Ctx : Type} [Field K] [DecidableEq K]
    {fb sb g l κ n kS cap extra : ℕ}
    (FB : Codec.FieldBytes K fb)
    (SB : V2WalletWire.SubfieldReader K sb)
    (S : V2WalletWireOuter.OuterShape) (L : V2WalletWire.Layout)
    (rd : CReader K)
    (ro : GordieHowe.QROM.Query L.digestBytes L.saltBytes kS cap →
      GordieHowe.QROM.Out L.digestBytes (extra + 4 * (g + l) * fb))
    (priorFn : Ctx → ByteArray →
      Option (V2OpeningReplay.Boundary K g l L.polyS κ kS))
    (restricted : Bool) (hq : L.nreq ≤ n - L.block)
    (x : Ctx) (domain : ByteArray)
    (I : V2OpeningReplay.Input K
      (V2WalletWireOuter.componentLayout fb S L) g l κ n kS)
    (hload : V2OpeningReplay.load FB SB S L rd ro priorFn restricted hq
      x domain = some I) :
    ∃ consumed, V2WalletWireOuter.parseOuter FB SB S L false domain =
      some (consumed, I.packet) ∧ I.domain = domain := by
  unfold V2OpeningReplay.load at hload
  by_cases hs : (S.rootBytes != L.digestBytes || L.quad0 != 0 ||
      L.quad2 != 0 || L.sentRows != g + 1) = true
  · simp [hs] at hload
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hload
    cases hp : V2WalletWireOuter.parseOuter FB SB S L false domain with
    | none => simp [hp] at hload
    | some pair =>
        rcases pair with ⟨consumed, p⟩
        by_cases hrem : (!p.remainder.isEmpty) = true
        · simp [hp, hrem] at hload
          simp [hload.1] at hrem
        · cases hprior : priorFn x domain with
          | none => simp [hp, hrem, hprior] at hload
          | some B =>
              cases hch : V2EvaluationTranscript.throughRoundsAt FB rd g l ro
                  restricted B.transcript B.cursor p.responses with
              | none => simp [hp, hrem, hprior, hch] at hload
              | some ch =>
                  cases hix : V2ResponseSampler.draw FB
                      (V2EvaluationTranscript.trim ro) ch.beforeE
                      (V2ResponseReplay.eResponse p.responses) hq with
                  | none => simp [hp, hrem, hprior, hch, hix] at hload
                  | some ix =>
                      simp [hp, hrem, hprior, hch, hix] at hload
                      have hI := hload.2
                      subst I
                      exact ⟨consumed, rfl, rfl⟩

theorem load_draw_origin {K : Type} {Ctx : Type} [Field K] [DecidableEq K]
    {fb sb g l κ n kS cap extra : ℕ}
    (FB : Codec.FieldBytes K fb)
    (SB : V2WalletWire.SubfieldReader K sb)
    (S : V2WalletWireOuter.OuterShape) (L : V2WalletWire.Layout)
    (rd : CReader K)
    (ro : GordieHowe.QROM.Query L.digestBytes L.saltBytes kS cap →
      GordieHowe.QROM.Out L.digestBytes (extra + 4 * (g + l) * fb))
    (priorFn : Ctx → ByteArray →
      Option (V2OpeningReplay.Boundary K g l L.polyS κ kS))
    (restricted : Bool) (hq : L.nreq ≤ n - L.block)
    (x : Ctx) (domain : ByteArray)
    (I : V2OpeningReplay.Input K
      (V2WalletWireOuter.componentLayout fb S L) g l κ n kS)
    (hload : V2OpeningReplay.load FB SB S L rd ro priorFn restricted hq
      x domain = some I) :
    V2ResponseSampler.draw FB (V2EvaluationTranscript.trim ro)
      I.challenges.beforeE (V2ResponseReplay.eResponse I.packet.responses) hq =
        some I.ix := by
  unfold V2OpeningReplay.load at hload
  by_cases hs : (S.rootBytes != L.digestBytes || L.quad0 != 0 ||
      L.quad2 != 0 || L.sentRows != g + 1) = true
  · simp [hs] at hload
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hload
    cases hp : V2WalletWireOuter.parseOuter FB SB S L false domain with
    | none => simp [hp] at hload
    | some pair =>
        rcases pair with ⟨consumed, p⟩
        by_cases hrem : (!p.remainder.isEmpty) = true
        · simp [hp, hrem] at hload
          simp [hload.1] at hrem
        · cases hprior : priorFn x domain with
          | none => simp [hp, hrem, hprior] at hload
          | some B =>
              cases hch : V2EvaluationTranscript.throughRoundsAt FB rd g l ro
                  restricted B.transcript B.cursor p.responses with
              | none => simp [hp, hrem, hprior, hch] at hload
              | some ch =>
                  cases hix : V2ResponseSampler.draw FB
                      (V2EvaluationTranscript.trim ro) ch.beforeE
                      (V2ResponseReplay.eResponse p.responses) hq with
                  | none => simp [hp, hrem, hprior, hch, hix] at hload
                  | some ix =>
                      simp [hp, hrem, hprior, hch, hix] at hload
                      have hI := hload.2
                      subst I
                      exact hix

/-- The successful literal load's `prior` field is exactly the earlier
native `priorFn` output on these same public context and domain bytes. -/
theorem load_prior_origin {K : Type} {Ctx : Type} [Field K] [DecidableEq K]
    {fb sb g l κ n kS cap extra : ℕ}
    (FB : Codec.FieldBytes K fb)
    (SB : V2WalletWire.SubfieldReader K sb)
    (S : V2WalletWireOuter.OuterShape) (L : V2WalletWire.Layout)
    (rd : CReader K)
    (ro : GordieHowe.QROM.Query L.digestBytes L.saltBytes kS cap →
      GordieHowe.QROM.Out L.digestBytes (extra + 4 * (g + l) * fb))
    (priorFn : Ctx → ByteArray →
      Option (V2OpeningReplay.Boundary K g l L.polyS κ kS))
    (restricted : Bool) (hq : L.nreq ≤ n - L.block)
    (x : Ctx) (domain : ByteArray)
    (I : V2OpeningReplay.Input K
      (V2WalletWireOuter.componentLayout fb S L) g l κ n kS)
    (hload : V2OpeningReplay.load FB SB S L rd ro priorFn restricted hq
      x domain = some I) :
    priorFn x domain = some I.prior := by
  unfold V2OpeningReplay.load at hload
  by_cases hs : (S.rootBytes != L.digestBytes || L.quad0 != 0 ||
      L.quad2 != 0 || L.sentRows != g + 1) = true
  · simp [hs] at hload
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hload
    cases hp : V2WalletWireOuter.parseOuter FB SB S L false domain with
    | none => simp [hp] at hload
    | some pair =>
        rcases pair with ⟨consumed, p⟩
        by_cases hrem : (!p.remainder.isEmpty) = true
        · simp [hp, hrem] at hload
          simp [hload.1] at hrem
        · cases hprior : priorFn x domain with
          | none => simp [hp, hrem, hprior] at hload
          | some B =>
              cases hch : V2EvaluationTranscript.throughRoundsAt FB rd g l ro
                  restricted B.transcript B.cursor p.responses with
              | none => simp [hp, hrem, hprior, hch] at hload
              | some ch =>
                  cases hix : V2ResponseSampler.draw FB
                      (V2EvaluationTranscript.trim ro) ch.beforeE
                      (V2ResponseReplay.eResponse p.responses) hq with
                  | none => simp [hp, hrem, hprior, hch, hix] at hload
                  | some ix =>
                      simp [hp, hrem, hprior, hch, hix] at hload
                      have hI := hload.2
                      subst I
                      rfl

theorem parseOuter_packet {K : Type} {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : V2WalletWire.SubfieldReader K sb)
    (S : V2WalletWireOuter.OuterShape) (L : V2WalletWire.Layout)
    (domain : ByteArray) (consumed : List GordieHowe.QROM.Byte)
    (p : V2WalletWire.Parsed K
      (V2WalletWireOuter.componentLayout fb S L))
    (h : V2WalletWireOuter.parseOuter FB SB S L false domain =
      some (consumed, p)) :
    V2WalletWire.parse FB SB (V2WalletWireOuter.componentLayout fb S L)
      false domain = some p := by
  unfold V2WalletWireOuter.parseOuter at h
  cases houter : V2WalletWireOuter.readOuter FB S domain with
  | none => simp [houter] at h
  | some out =>
      simp [houter] at h
      unfold V2WalletWire.parseWithPrefix at h
      cases hp : V2WalletWire.parse FB SB
          (V2WalletWireOuter.componentLayout fb S L) false domain with
      | none => simp [hp] at h
      | some q =>
          simp [hp] at h
          simpa [h.2.2] using hp

/-- An actual successful H load on a certified domain returns precisely the
typed responses, nonce bytes, and 1,836 decoded row values. -/
theorem h_load_packet_of_cert {Ctx : Type} {cap extra : ℕ}
    (h : V2WalletWireSignedRows.HCert)
    (rd : CReader GF2_128)
    (ro : GordieHowe.QROM.Query 32 64 32 cap →
      GordieHowe.QROM.Out 32 (extra + 4 * (53 + 11) * 16))
    (priorFn : Ctx → ByteArray →
      Option (V2OpeningReplay.Boundary GF2_128 53 11 29 619 32))
    (restricted : Bool) (hq : 34 ≤ 9795 - 653)
    (x : Ctx)
    (I : V2OpeningReplay.Input GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) 53 11 619 9795 32)
    (hload : V2OpeningReplay.load Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      priorFn restricted hq x
      (V2WalletWireParseRows.proofOfList h.section) = some I) :
    I.packet.responses = h.responses ∧
      I.packet.nonces = h.nonces ∧
      I.packet.columns = h.rows.values ∧
      I.domain = V2WalletWireParseRows.proofOfList h.section := by
  obtain ⟨consumed, houter, hdomain⟩ := load_packet_origin
    Codec.FieldBytes.gf2_128 V2WalletWireSigned.nativeBinaryReader
    V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
    priorFn restricted hq x (V2WalletWireParseRows.proofOfList h.section)
    I hload
  have hparse := parseOuter_packet Codec.FieldBytes.gf2_128
    V2WalletWireSigned.nativeBinaryReader V2WalletWireSigned.hOuter
    V2WalletWireSigned.hLayout (V2WalletWireParseRows.proofOfList h.section)
    consumed I.packet houter
  have heq : I.packet =
      ⟨h.responses, h.quad0, h.quad2, h.nonces, h.rows.values,
        h.siblings.val, some h.digest, []⟩ :=
    Option.some.inj (hparse.symm.trans (V2WalletWireHLeafPacket.h_parse_cert h))
  exact ⟨congrArg V2WalletWire.Parsed.responses heq,
    congrArg V2WalletWire.Parsed.nonces heq,
    congrArg V2WalletWire.Parsed.columns heq, hdomain⟩

/-- The completed typed H certificate also passes the exact `parseOuter`
entrypoint used by `V2OpeningReplay.load`, including outer shape and strict
prefix partition. -/
theorem h_parseOuter_cert (h : V2WalletWireSignedRows.HCert) :
    ∃ consumed,
      V2WalletWireOuter.parseOuter Codec.FieldBytes.gf2_128
        V2WalletWireSigned.nativeBinaryReader
        V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout false
        (V2WalletWireParseRows.proofOfList h.section) =
      some (consumed,
        (⟨h.responses, h.quad0, h.quad2, h.nonces, h.rows.values,
          h.siblings.val, some h.digest, []⟩ : V2WalletWire.Parsed GF2_128
            (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
              V2WalletWireSigned.hLayout))) := by
  have hr := h.reader []
  simp only [List.append_nil] at hr
  change (V2WalletWireOuter.parseOuter Codec.FieldBytes.gf2_128
    V2WalletWireSigned.nativeBinaryReader
    V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout false
    (V2WalletWireParseRows.proofOfList h.section)).bind
      (fun (_, p) => some p.remainder) = some [] at hr
  obtain ⟨⟨consumed, p⟩, hp, _⟩ := Option.bind_eq_some_iff.mp hr
  have hparsed := parseOuter_packet Codec.FieldBytes.gf2_128
    V2WalletWireSigned.nativeBinaryReader V2WalletWireSigned.hOuter
    V2WalletWireSigned.hLayout (V2WalletWireParseRows.proofOfList h.section)
    consumed p hp
  have heq : p =
      (⟨h.responses, h.quad0, h.quad2, h.nonces, h.rows.values,
        h.siblings.val, some h.digest, []⟩ : V2WalletWire.Parsed GF2_128
          (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
            V2WalletWireSigned.hLayout)) :=
    Option.some.inj (hparsed.symm.trans (V2WalletWireHLeafPacket.h_parse_cert h))
  exact ⟨consumed, heq ▸ hp⟩

/-- H's pre-E point is determined by the source transcript and typed response
arrays whenever both local reducers and strict loads succeed. -/
theorem completed_h_beforeE {cap extra : ℕ}
    (sys : SystemMeta) (rd : CReader GF2_128)
    (reduce : Reduction GF2_128 53 11 619) (early : ℕ)
    (ro : GordieHowe.QROM.Query 32 64 32 cap →
      GordieHowe.QROM.Out 32 (extra + 4 * (53 + 11) * 16))
    (restricted : Bool) (hq : 34 ≤ 9795 - 653)
    (statement : ByteArray)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert)
    (base : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow Codec.FieldBytes.gf2_128
        V2WalletWireSigned.nativeBinaryReader flag)
    (domainBase domainCompleted : ByteArray)
    (IBase ICompleted : V2OpeningReplay.Input GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) 53 11 619 9795 32)
    (hloadBase : V2OpeningReplay.load Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      (prior 29 sys rd .H early reduce) restricted hq
      (statement, V2WalletWireSignedRows.signedPacket seed phase a base sealBytes)
      domainBase = some IBase)
    (hloadCompleted : V2OpeningReplay.load Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      (prior 29 sys rd .H early reduce) restricted hq
      (statement, V2WalletWireSignedRows.signedPacket seed phase a
        (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
          nonceBits privateRow) sealBytes)
      domainCompleted = some ICompleted)
    (hresponses : IBase.packet.responses = ICompleted.packet.responses) :
    IBase.challenges.beforeE = ICompleted.challenges.beforeE := by
  obtain ⟨BBase, hpriorBase, hchBase⟩ := load_challenge_origin
    Codec.FieldBytes.gf2_128 V2WalletWireSigned.nativeBinaryReader
    V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
    (prior 29 sys rd .H early reduce) restricted hq _ domainBase
    IBase hloadBase
  obtain ⟨BCompleted, hpriorCompleted, hchCompleted⟩ :=
    load_challenge_origin
      Codec.FieldBytes.gf2_128 V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      (prior 29 sys rd .H early reduce) restricted hq _ domainCompleted
      ICompleted hloadCompleted
  obtain ⟨htrans, hcursor⟩ := completed_prior_front sys rd .H early reduce
    statement seed phase a base sealBytes hidden hhidden nonceBits privateRow
    domainBase domainCompleted BBase BCompleted hpriorBase hpriorCompleted
  have hcall :
      V2EvaluationTranscript.throughRoundsAt Codec.FieldBytes.gf2_128
        rd 53 11 ro restricted BBase.transcript BBase.cursor
        IBase.packet.responses =
      V2EvaluationTranscript.throughRoundsAt Codec.FieldBytes.gf2_128
        rd 53 11 ro restricted BCompleted.transcript BCompleted.cursor
        ICompleted.packet.responses := by
    rw [htrans, hcursor, hresponses]
  have hch : IBase.challenges = ICompleted.challenges :=
    Option.some.inj (hchBase.symm.trans (hcall.trans hchCompleted))
  exact congrArg V2EvaluationTranscript.Challenges.beforeE hch

/-- The selected H suffix does not change the native pre-E challenge. Both
loads read the exact certified sections, so the typed response equality is
derived from the parser, not supplied as an external copy premise. -/
theorem completed_h_beforeE_of_cert_load {cap extra : ℕ}
    (sys : SystemMeta) (rd : CReader GF2_128)
    (reduce : Reduction GF2_128 53 11 619) (early : ℕ)
    (ro : GordieHowe.QROM.Query 32 64 32 cap →
      GordieHowe.QROM.Out 32 (extra + 4 * (53 + 11) * 16))
    (restricted : Bool) (hq : 34 ≤ 9795 - 653)
    (statement : ByteArray)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert)
    (base : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow Codec.FieldBytes.gf2_128
        V2WalletWireSigned.nativeBinaryReader flag)
    (IBase ICompleted : V2OpeningReplay.Input GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) 53 11 619 9795 32)
    (hloadBase : V2OpeningReplay.load Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      (prior 29 sys rd .H early reduce) restricted hq
      (statement, V2WalletWireSignedRows.signedPacket seed phase a base sealBytes)
      (V2WalletWireParseRows.proofOfList base.section) = some IBase)
    (hloadCompleted : V2OpeningReplay.load Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      (prior 29 sys rd .H early reduce) restricted hq
      (statement, V2WalletWireSignedRows.signedPacket seed phase a
        (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
          nonceBits privateRow) sealBytes)
      (V2WalletWireParseRows.proofOfList
        (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
          nonceBits privateRow).section) = some ICompleted) :
    IBase.challenges.beforeE = ICompleted.challenges.beforeE := by
  have hb := h_load_packet_of_cert base rd ro
    (prior 29 sys rd .H early reduce) restricted hq
    (statement, V2WalletWireSignedRows.signedPacket seed phase a base sealBytes)
    IBase hloadBase
  have hc := h_load_packet_of_cert
    (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
      nonceBits privateRow) rd ro
    (prior 29 sys rd .H early reduce) restricted hq
    (statement, V2WalletWireSignedRows.signedPacket seed phase a
      (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
        nonceBits privateRow) sealBytes)
    ICompleted hloadCompleted
  have hresponses : IBase.packet.responses = ICompleted.packet.responses :=
    hb.1.trans hc.1.symm
  exact completed_h_beforeE sys rd reduce early ro restricted hq statement
    seed phase a base sealBytes hidden hhidden nonceBits privateRow
    (V2WalletWireParseRows.proofOfList base.section)
    (V2WalletWireParseRows.proofOfList
      (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
        nonceBits privateRow).section)
    IBase ICompleted hloadBase hloadCompleted hresponses

/-- A successful surrogate H load transfers to a fresh canonical H section
once the completed local reducer succeeds. Native parse, transcript draws,
and sampled query positions are reconstructed from the surrogate execution;
no successful completed load is assumed. -/
theorem completed_h_load_of_prior {cap extra : ℕ}
    (sys : SystemMeta) (rd : CReader GF2_128)
    (reduce : Reduction GF2_128 53 11 619) (early : ℕ)
    (ro : GordieHowe.QROM.Query 32 64 32 cap →
      GordieHowe.QROM.Out 32 (extra + 4 * (53 + 11) * 16))
    (restricted : Bool) (hq : 34 ≤ 9795 - 653)
    (statement : ByteArray)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert)
    (base : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow Codec.FieldBytes.gf2_128
        V2WalletWireSigned.nativeBinaryReader flag)
    (IBase : V2OpeningReplay.Input GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) 53 11 619 9795 32)
    (hloadBase : V2OpeningReplay.load Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      (prior 29 sys rd .H early reduce) restricted hq
      (statement, V2WalletWireSignedRows.signedPacket seed phase a base sealBytes)
      (V2WalletWireParseRows.proofOfList base.section) = some IBase)
    (BCompleted : V2OpeningReplay.Boundary GF2_128 53 11 29 619 32)
    (hpriorCompleted : prior 29 sys rd .H early reduce
      (statement, V2WalletWireSignedRows.signedPacket seed phase a
        (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
          nonceBits privateRow) sealBytes)
      (V2WalletWireParseRows.proofOfList
        (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
          nonceBits privateRow).section) = some BCompleted) :
    ∃ ICompleted : V2OpeningReplay.Input GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) 53 11 619 9795 32,
      V2OpeningReplay.load Codec.FieldBytes.gf2_128
        V2WalletWireSigned.nativeBinaryReader
        V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
        (prior 29 sys rd .H early reduce) restricted hq
        (statement, V2WalletWireSignedRows.signedPacket seed phase a
          (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
            nonceBits privateRow) sealBytes)
        (V2WalletWireParseRows.proofOfList
          (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
            nonceBits privateRow).section) = some ICompleted ∧
      ICompleted.prior = BCompleted ∧
      ICompleted.challenges = IBase.challenges ∧
      ICompleted.ix = IBase.ix := by
  let completed := V2SignedFreshCompletion.completeSelectedH base hidden hhidden
    nonceBits privateRow
  obtain ⟨BBase, hpriorBase, hchBase⟩ := load_challenge_origin
    Codec.FieldBytes.gf2_128 V2WalletWireSigned.nativeBinaryReader
    V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
    (prior 29 sys rd .H early reduce) restricted hq _
    (V2WalletWireParseRows.proofOfList base.section) IBase hloadBase
  obtain ⟨htrans, hcursor⟩ := completed_prior_front sys rd .H early reduce
    statement seed phase a base sealBytes hidden hhidden nonceBits privateRow
    (V2WalletWireParseRows.proofOfList base.section)
    (V2WalletWireParseRows.proofOfList completed.section)
    BBase BCompleted hpriorBase hpriorCompleted
  have hb := h_load_packet_of_cert base rd ro
    (prior 29 sys rd .H early reduce) restricted hq
    (statement, V2WalletWireSignedRows.signedPacket seed phase a base sealBytes)
    IBase hloadBase
  have hdraw := load_draw_origin Codec.FieldBytes.gf2_128
    V2WalletWireSigned.nativeBinaryReader V2WalletWireSigned.hOuter
    V2WalletWireSigned.hLayout rd ro (prior 29 sys rd .H early reduce)
    restricted hq _ (V2WalletWireParseRows.proofOfList base.section)
    IBase hloadBase
  obtain ⟨consumed, hparsed⟩ := h_parseOuter_cert completed
  let p : V2WalletWire.Parsed GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) :=
    ⟨completed.responses, completed.quad0, completed.quad2,
      completed.nonces, completed.rows.values,
      completed.siblings.val, some completed.digest, []⟩
  have hresponse : p.responses = IBase.packet.responses := by
    exact hb.1.symm
  have hch : V2EvaluationTranscript.throughRoundsAt
      Codec.FieldBytes.gf2_128 rd 53 11 ro restricted
      BCompleted.transcript BCompleted.cursor p.responses =
      some IBase.challenges := by
    rw [← htrans, ← hcursor, hresponse]
    exact hchBase
  have hdraw' : V2ResponseSampler.draw Codec.FieldBytes.gf2_128
      (V2EvaluationTranscript.trim ro) IBase.challenges.beforeE
      (V2ResponseReplay.eResponse p.responses) hq = some IBase.ix := by
    rw [hresponse]
    exact hdraw
  let ICompleted : V2OpeningReplay.Input GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) 53 11 619 9795 32 :=
    ⟨V2WalletWireParseRows.proofOfList completed.section, p,
      BCompleted, IBase.challenges, IBase.ix⟩
  refine ⟨ICompleted, ?_, rfl, rfl, rfl⟩
  unfold V2OpeningReplay.load
  have hguard :
      (V2WalletWireSigned.hOuter.rootBytes !=
        V2WalletWireSigned.hLayout.digestBytes ||
        V2WalletWireSigned.hLayout.quad0 != 0 ||
        V2WalletWireSigned.hLayout.quad2 != 0 ||
        V2WalletWireSigned.hLayout.sentRows != 53 + 1) = false := by decide
  simp only [hguard, Bool.false_eq_true, ↓reduceIte]
  rw [hparsed]
  rw [hpriorCompleted]
  dsimp only [Bind.bind, Option.bind]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hch' : V2EvaluationTranscript.throughRoundsAt
      Codec.FieldBytes.gf2_128 rd 53 11 ro restricted
      BCompleted.transcript BCompleted.cursor completed.responses =
      some IBase.challenges := by simpa [p] using hch
  change Option.bind
    (V2EvaluationTranscript.throughRoundsAt Codec.FieldBytes.gf2_128
      rd 53 11 ro restricted BCompleted.transcript BCompleted.cursor
      completed.responses)
    (fun ch => Option.bind
      (V2ResponseSampler.draw Codec.FieldBytes.gf2_128
        (V2EvaluationTranscript.trim ro) ch.beforeE
        (V2ResponseReplay.eResponse completed.responses) hq)
      (fun ix => some {ICompleted with challenges := ch, ix := ix})) =
    some ICompleted
  rw [hch']
  simp only [Option.bind_some]
  rw [hdraw']
  rfl

/-- The completed literal H load exposes the gate-bound private words in
`I.packet.columns` itself. This is the adapter from fresh certificate rows
to the stock opening verifier's `HInput`. -/
theorem completed_h_load_sentRows {Ctx : Type} {cap extra : ℕ}
    (base : V2WalletWireSignedRows.HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (payload : Fin 34 → V2SignedPrivateOuter.PayloadBits)
    (G : V2SignedFreshCompletion.GatedPort base hidden payload)
    (rd : CReader GF2_128)
    (ro : GordieHowe.QROM.Query 32 64 32 cap →
      GordieHowe.QROM.Out 32 (extra + 4 * (53 + 11) * 16))
    (priorFn : Ctx → ByteArray →
      Option (V2OpeningReplay.Boundary GF2_128 53 11 29 619 32))
    (restricted : Bool) (hq : 34 ≤ 9795 - 653)
    (x : Ctx)
    (I : V2OpeningReplay.Input GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) 53 11 619 9795 32)
    (hload : V2OpeningReplay.load Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      priorFn restricted hq x
      (V2WalletWireParseRows.proofOfList
        (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
          nonceBits G.canonicalPort.row).section) = some I) :
    ∃ actual : V2OpeningEquations.Entries GF2_128 53 34,
      V2AuthenticatedOpening.sentRows 53 I.packet.columns = some actual ∧
      (∀ j : Fin 34, j.val < hidden →
        V2SignedPrivateLeaf.sourceWords actual j =
          V2SignedPrivateOuter.privateWords (payload j)) ∧
      I.packet.nonces =
        (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
          nonceBits G.canonicalPort.row).nonces := by
  let h := V2SignedFreshCompletion.completeSelectedH base hidden hhidden
    nonceBits G.canonicalPort.row
  have hp := h_load_packet_of_cert h rd ro priorFn restricted hq x I hload
  obtain ⟨actual, hsent⟩ := V2SignedFreshCompletion.completeSelected_sentRows
    base hidden hhidden nonceBits G.canonicalPort.row
  have hcolumns : I.packet.columns = h.rows.values := hp.2.2.1
  refine ⟨actual, ?_, ?_, hp.2.1⟩
  · rw [hcolumns]
    exact hsent
  · intro j hj
    exact V2SignedFreshCompletion.completeSelected_sourceWords_bits
      base hidden hhidden nonceBits G.canonicalPort.row payload
      G.canonicalPort.row_value actual hsent j hj

/-- The actual sealed joint verifier accepts the freshly completed wallet
whenever its public surrogate accepted and both H loads succeeded. The
pre-E challenge equality is proved by native replay above, not assumed. -/
theorem completed_joint_accepts_of_load {cap extra : ℕ}
    (sys : SystemMeta) (rd : CReader GF2_128)
    (reduce : Reduction GF2_128 53 11 619) (early : ℕ)
    (ro : GordieHowe.QROM.Query 32 64 32 cap →
      GordieHowe.QROM.Out 32 (extra + 4 * (53 + 11) * 16))
    (restricted : Bool) (hq : 34 ≤ 9795 - 653)
    (statement : ByteArray)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert)
    (base : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow Codec.FieldBytes.gf2_128
        V2WalletWireSigned.nativeBinaryReader flag)
    (domainBase domainCompleted : ByteArray)
    (IBase ICompleted : V2OpeningReplay.Input GF2_128
      (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter
        V2WalletWireSigned.hLayout) 53 11 619 9795 32)
    (hloadBase : V2OpeningReplay.load Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      (prior 29 sys rd .H early reduce) restricted hq
      (statement, V2WalletWireSignedRows.signedPacket seed phase a base sealBytes)
      domainBase = some IBase)
    (hloadCompleted : V2OpeningReplay.load Codec.FieldBytes.gf2_128
      V2WalletWireSigned.nativeBinaryReader
      V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout rd ro
      (prior 29 sys rd .H early reduce) restricted hq
      (statement, V2WalletWireSignedRows.signedPacket seed phase a
        (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
          nonceBits privateRow) sealBytes)
      domainCompleted = some ICompleted)
    (hresponses : IBase.packet.responses = ICompleted.packet.responses)
    (aState : V2SignedOpeningPair.AState)
    (hState hBaseState : V2SignedOpeningPair.HState)
    (hI : hState.inputs = some ICompleted)
    (hIBase : hBaseState.inputs = some IBase)
    (haccept : V2SignedOpeningPair.joint sys
      ((), statement, V2WalletWireParseRows.proofOfList
        (V2WalletWireSignedRows.signedBytes seed phase a base sealBytes))
      (some aState) (some hBaseState) = true) :
    V2SignedOpeningPair.joint sys
      ((), statement, V2WalletWireParseRows.proofOfList
        (V2WalletWireSignedRows.signedBytes seed phase a
          (V2SignedFreshCompletion.completeSelectedH base hidden hhidden
            nonceBits privateRow) sealBytes))
      (some aState) (some hState) = true := by
  have hbefore := completed_h_beforeE sys rd reduce early ro restricted hq
    statement seed phase a base sealBytes hidden hhidden nonceBits privateRow
    domainBase domainCompleted IBase ICompleted hloadBase hloadCompleted
    hresponses
  exact V2SignedFreshFront.completed_joint_accepts seed phase a base sealBytes
    hidden hhidden nonceBits privateRow statement sys aState hState hBaseState
    ICompleted IBase hI hIBase hbefore.symm hresponses.symm haccept

end GordieHowe.Folding.V2SignedFreshReplay
