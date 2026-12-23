-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.RealizedProgram.Links
public import GordieHowe.Language.Realizations.Link
public import GordieHowe.Language.RealizedProgram.WithPlan
public import GordieHowe.Language.RealizedProgram.Interval
public import GordieHowe.ProofSystem.GKR.Codes
public import Mathlib.NumberTheory.LucasPrimality

@[expose] public section

/-!
# GordieHowe: a program's links in the exponent, as statements

The checker `RealizedProgram.linksB` (`GordieHoweNative/Language/RealizedProgram/Links.lean`)
restated (`linksB_iff`: `linksB key = true ↔ LinkWellFormed key`), and the consequences the link's
soundness reads:

* `Link.prime_of_certOkB`, `Link.prod_of_certOkB`: an order certificate's factors are primes
  (`lucas_primality` at each Pratt step) multiplying to `M`;
* `Link.orderOf_of_genOkB`: in any field whose arithmetic the code arithmetic is
  (`GKR.Fold.CodeArith.Hom`), a generator passing `genOkB` has order `M`
  (`orderOf_eq_of_pow_and_pow_div_prime`);
* `LinkSiteOk.orderOf_generator`: at a link of a well-formed program, the generator has order
  `2^m - 1` in the field of the binary domain.
-/

namespace GordieHowe.RealizedProgram

namespace Link

/-! ## Arithmetic -/

/-- `Link.prod` is the list's product. -/
theorem prod_eq (l : List ℕ) : prod l = l.prod := by
  induction l with
  | nil => simp [prod]
  | cons a l ih => simp [prod, ih]

/-- **`powModF` is `acc · b^e` modulo `m`**, with fuel at least the exponent. -/
theorem powModF_cast (m : ℕ) : ∀ (f b e acc : ℕ), e ≤ f →
    ((powModF f b e acc m : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e
  | 0, b, e, acc, he => by
    obtain rfl : e = 0 := Nat.le_zero.1 he
    simp [powModF]
  | f + 1, b, e, acc, he => by
    simp only [powModF]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [powModF_cast m f _ _ _ (by omega)]
      have he2 : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he2, pow_mul]
      simp [Nat.cast_mul, sq]
    · rw [powModF_cast m f _ _ _ (by omega)]
      have he2 : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he2, pow_succ, pow_mul]
      simp only [ZMod.natCast_mod, Nat.cast_mul, sq]
      ring

/-- **`powMod a e m` is `a^e` in `ZMod m`.** -/
theorem powMod_cast (a e m : ℕ) : ((powMod a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  rw [powMod, ZMod.natCast_mod, powModF_cast m e _ e 1 le_rfl]
  simp

/-- `powMod a e m` is below `m`, for `m > 0`. -/
theorem powMod_lt {a e m : ℕ} (hm : 0 < m) : powMod a e m < m := Nat.mod_lt _ hm

/-- A natural below `m` other than `1` is not `1` in `ZMod m`. -/
theorem natCast_ne_one {r m : ℕ} (hm : 1 < m) (hr : r < m) (h1 : r ≠ 1) : (r : ZMod m) ≠ 1 := by
  intro h
  have : ((r : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hm] at this
  exact h1 this

/-- **A prime dividing a product of primes is one of them.** -/
theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, (∀ f ∈ l, f.Prime) → q ∣ l.prod → q ∈ l
  | [], _, h => absurd (Nat.le_of_dvd one_pos h) (by have := hq.two_le; omega)
  | a :: l, hl, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · exact List.mem_cons.2 (.inl ((Nat.prime_dvd_prime_iff_eq hq (hl a (by simp))).1 h))
    · exact List.mem_cons_of_mem _
        (mem_of_prime_dvd_prod hq (fun f hf => hl f (List.mem_cons_of_mem _ hf)) h)

/-! ## Pratt certificates -/

/-- **A valid Pratt step after primes certifies a prime** (`lucas_primality`). -/
theorem prime_of_stepOkB {s : PrattStep} {ps : List ℕ} (h : stepOkB s ps = true)
    (hps : ∀ q ∈ ps, q.Prime) : s.p.Prime := by
  simp only [stepOkB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h2, ha⟩, hprod⟩, hf⟩ := h
  have hfp : ∀ f ∈ s.factors, f.Prime := fun f hf' =>
    ((hf f hf').1.elim (fun h => h ▸ Nat.prime_two) (hps f))
  refine lucas_primality s.p (s.a : ZMod s.p) ?_ fun q hq hdvd => ?_
  · rw [← powMod_cast, ha, Nat.cast_one]
  · have hmem : q ∈ s.factors := by
      refine mem_of_prime_dvd_prod hq ?_ ?_
      · intro f hf'
        exact ((hf f hf').1.elim (fun h => h ▸ Nat.prime_two) (hps f))
      · rw [← prod_eq, hprod]; exact hdvd
    rw [← powMod_cast]
    exact natCast_ne_one (by omega) (powMod_lt (by omega)) (hf q hmem).2

/-- **A valid Pratt certificate certifies primes**: after primes `ps`, every step's `p`. -/
theorem prime_of_prattOkB : ∀ {ps : List ℕ} {ss : List PrattStep}, prattOkB ps ss = true →
    (∀ q ∈ ps, q.Prime) → ∀ s ∈ ss, s.p.Prime
  | _, [], _, _, _, hs => absurd hs List.not_mem_nil
  | ps, s :: ss, h, hps, t, ht => by
    simp only [prattOkB, Bool.and_eq_true] at h
    have hs := prime_of_stepOkB h.1 hps
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hs
    · exact prime_of_prattOkB h.2
        (fun q hq => (List.mem_cons.1 hq).elim (fun h => h ▸ hs) (hps q)) t ht

/-- **An order certificate's factors are primes.** -/
theorem prime_of_certOkB {oc : OrderCert} {M : ℕ} (h : certOkB oc M = true) :
    ∀ f ∈ oc.factors, f.Prime := by
  simp only [certOkB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, List.mem_map] at h
  intro f hf
  rcases h.2 f hf with rfl | ⟨s, hs, rfl⟩
  · exact Nat.prime_two
  · exact prime_of_prattOkB h.1.1 (by simp) s hs

/-- **An order certificate's factors multiply to `M`.** -/
theorem prod_of_certOkB {oc : OrderCert} {M : ℕ} (h : certOkB oc M = true) :
    oc.factors.prod = M := by
  simp only [certOkB, Bool.and_eq_true, beq_iff_eq] at h
  rw [← prod_eq]; exact h.1.2

/-! ## The generator's order -/

section Order

variable {F : Type*} [Field F] {ar : GKR.Fold.CodeArith} {κ : ℕ → F}

/-- **`codePowF` decodes to `acc · b^e`**, with fuel at least the exponent. -/
theorem decode_codePowF (h : ar.Hom κ) : ∀ (f b e acc : ℕ), e ≤ f →
    κ (codePowF ar f b e acc) = κ acc * κ b ^ e
  | 0, b, e, acc, he => by
    obtain rfl : e = 0 := Nat.le_zero.1 he
    simp [codePowF]
  | f + 1, b, e, acc, he => by
    simp only [codePowF]
    split_ifs with h0 h2
    · subst h0; simp
    · rw [decode_codePowF h f _ _ _ (by omega), h.mul]
      have he2 : e = 2 * (e / 2) := by omega
      conv_rhs => rw [he2, pow_mul]
      rw [sq]
    · rw [decode_codePowF h f _ _ _ (by omega), h.mul, h.mul]
      have he2 : e = 2 * (e / 2) + 1 := by omega
      conv_rhs => rw [he2, pow_succ, pow_mul]
      ring

/-- **`codePow ar g e` decodes to `g^e`.** -/
theorem decode_codePow (h : ar.Hom κ) (g e : ℕ) : κ (codePow ar g e) = κ g ^ e := by
  rw [codePow, decode_codePowF h e g e 1 le_rfl, h.one, one_mul]

/-- **A code passing `neOneB` does not decode to `1`**, where `1 + 1 = 0` in the codes. -/
theorem decode_ne_one_of_neOneB (h : ar.Hom κ) (h11 : ar.add 1 1 = 0) {M c : ℕ}
    (hc : neOneB ar M c = true) : κ c ≠ 1 := by
  simp only [neOneB, beq_iff_eq] at hc
  have hd := congrArg κ hc
  rw [h.mul, h.one, h.add, h.one] at hd
  intro h1
  have h2 : (1 : F) + 1 = 0 := by rw [← h.one, ← h.add, h11, h.zero]
  rw [h1, h2, zero_mul] at hd
  exact zero_ne_one hd

/-- **A generator passing `genOkB` has order `M`**, the factors being primes multiplying to
`M > 0` (`orderOf_eq_of_pow_and_pow_div_prime`). -/
theorem orderOf_of_genOkB (h : ar.Hom κ) {g M : ℕ} {fs : List ℕ} (hM : 0 < M)
    (hfs : ∀ f ∈ fs, f.Prime) (hprod : fs.prod = M) (hg : genOkB ar g M fs = true) :
    orderOf (κ g) = M := by
  simp only [genOkB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hg
  obtain ⟨⟨h11, hgM⟩, hf⟩ := hg
  refine orderOf_eq_of_pow_and_pow_div_prime hM ?_ fun q hq hdvd => ?_
  · rw [← decode_codePow h, hgM, h.one]
  · have hmem := mem_of_prime_dvd_prod hq hfs (hprod ▸ hdvd)
    rw [← decode_codePow h]
    exact decode_ne_one_of_neOneB h h11 (hf q hmem)

end Order

end Link

/-! ## Classifiers -/

theorem Kind.isKeyPad_iff {k : Kind} : k.isKeyPad = true ↔ k = .keyPad := by
  cases k <;> simp [Kind.isKeyPad]

theorem Kind.isCanonicalBitsOf_iff {k : Kind} {u : ℕ} :
    k.isCanonicalBitsOf u = true ↔ k = .padCopy u .canonicalBits := by
  cases k with
  | padCopy v m => cases m <;> simp [Kind.isCanonicalBitsOf]
  | _ => simp [Kind.isCanonicalBitsOf]

theorem Kind.isPriv_iff {k : Kind} : k.isPriv = true ↔ k = .priv := by
  cases k <;> simp [Kind.isPriv]

section

variable (ir : RealizedProgram) (key : ℕ → FieldKey)

/-! ## The statements -/

/-- **The values of a link realization** (`linkValuesB`, as statements): the mask `R` a key pad of
`a` of one Field cell, its bits `R_H` the canonical bits of `R` with `coords * bits` coordinates,
the one-time pad `O` a key pad of `h` with `trees * qbits` coordinates, `R_H` and `O` Bit values of `h`
with an enforced type, the three owned by predicate `p`. -/
structure LinkValuesOk (p h a : ℕ) (L : LinkRealization) : Prop where
  /-- The mask is a value of the program. -/
  mask_lt : L.mask < ir.values.length
  /-- The mask is a value of `a`. -/
  mask_domain : (ir.value L.mask).domain = a
  /-- The mask is a key pad. -/
  mask_kind : (ir.value L.mask).kind = .keyPad
  /-- The mask is of type Field. -/
  mask_type : (ir.value L.mask).type = .field
  /-- The mask has one coordinate. -/
  mask_size : (ir.value L.mask).size = 1
  /-- The mask has a cell. -/
  mask_node : (ir.value L.mask).node.isSome = true
  /-- Predicate `p` owns the mask. -/
  mask_role : (ir.value L.mask).role = .realization p
  /-- The mask's bits are an enforced Bit value of `h`. -/
  maskBits_bit : ir.enforcedBitB h L.maskBits = true
  /-- The mask's bits are the canonical bits of the mask. -/
  maskBits_kind : (ir.value L.maskBits).kind = .padCopy L.mask .canonicalBits
  /-- The mask's bits have `coords * bits` coordinates. -/
  maskBits_size : (ir.value L.maskBits).size = L.shape.coords * L.shape.bits
  /-- Predicate `p` owns the mask's bits. -/
  maskBits_role : (ir.value L.maskBits).role = .realization p
  /-- The one-time pad is an enforced Bit value of `h`. -/
  otp_bit : ir.enforcedBitB h L.otp = true
  /-- The one-time pad is a key pad. -/
  otp_kind : (ir.value L.otp).kind = .keyPad
  /-- The one-time pad has `trees * qbits` coordinates. -/
  otp_size : (ir.value L.otp).size = L.shape.trees * L.shape.qbits
  /-- Predicate `p` owns the one-time pad. -/
  otp_role : (ir.value L.otp).role = .realization p

theorem linkValuesB_iff (p h a : ℕ) (L : LinkRealization) :
    ir.linkValuesB p h a L = true ↔ ir.LinkValuesOk p h a L := by
  simp only [linkValuesB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Kind.isKeyPad_iff,
    Kind.isCanonicalBitsOf_iff, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- **The fields of a link** (`linkFieldsB`, as statements): `h`'s field of characteristic `2` and
degree `m`, keyed `GF(2^m)`; `a`'s of odd characteristic. -/
structure LinkFieldsOk (h a : ℕ) (sh : LinkShape) : Prop where
  /-- `h`'s field has characteristic `2`. -/
  charH : (ir.domainFieldDecl h).characteristic = 2
  /-- `h`'s field has degree `m`. -/
  degreeH : (ir.domainFieldDecl h).degree = sh.groupBits
  /-- `h`'s key is `GF(2^m)`. -/
  keyH : (key (ir.domainField h)).binaryDegree? = some sh.groupBits
  /-- `a`'s field has odd characteristic. -/
  oddA : (ir.domainFieldDecl a).characteristic % 2 = 1

theorem linkFieldsB_iff (h a : ℕ) (sh : LinkShape) :
    ir.linkFieldsB key h a sh = true ↔ ir.LinkFieldsOk key h a sh := by
  simp only [linkFieldsB, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-- The degree of a binary key is `128` or `256`. -/
theorem _root_.GordieHowe.FieldKey.binaryDegree?_pos {k : FieldKey} {m : ℕ}
    (h : k.binaryDegree? = some m) : 0 < m := by
  cases k <;> simp [FieldKey.binaryDegree?] at h <;> omega

/-- **A link of a program** (`linkSiteB`, as statements; the checker's module docstring, items
2–8): the operands' values `xs` (`X_H`) and `ys` (`X_A`); the operands of width `1`; the fields
(`LinkFieldsOk`); `X_A` linked values of `A` (`linkedValueB`) of `shared` bits in all; `X_H`
enforced Bit values of `H`; the realization's values (`LinkValuesOk`); no predicate reading `R`,
`R_H` or `O`, and every predicate but `p` reading `X_A` placed in a GKR circuit of `A` (target
`.gkr c`, `linkedReaderB`); the shape `Link.shapeOf`'s, exact only with one coordinate when rescaled; the
order certificate and the generator's order in `H`'s code arithmetic; the link circuit a circuit of
`H` whose entries are the link's trees. -/
structure LinkSiteOk (p : ℕ) (c : CrossPred) (L : LinkRealization) (xs ys : List ℕ) : Prop where
  /-- The `x` operand's values. -/
  xLeaves : ir.linkLeaves? c.x = some xs
  /-- The `y` operand's values. -/
  yLeaves : c.y.plainLeaves? = some ys
  /-- The operands are bits. -/
  width : c.kind.width = 1
  /-- The fields. -/
  fields : ir.LinkFieldsOk key c.dx c.dy L.shape
  /-- `X_A` are linked values of `A`. -/
  linked : ∀ v ∈ ys, ir.linkedValueB c.dy v = true
  /-- `X_A` has the shared bits. -/
  shared : (ys.map fun v => (ir.value v).size).sum = L.shape.shared
  /-- `X_H` are enforced Bit values of `H`. -/
  xBits : ∀ v ∈ xs, ir.enforcedBitB c.dx v = true
  /-- The realization's values. -/
  values : ir.LinkValuesOk p c.dx c.dy L
  /-- The readers of the realization's values and of `X_A`. -/
  readers : ∀ q < ir.predicates.length, ∀ v ∈ ir.predNodesM (ir.predicate q).body,
    v ∉ L.owned ∧ (q = p ∨ v ∉ ys ∨ ir.linkedReaderB c.dy q = true)
  /-- The shape is `Link.shapeOf`'s. -/
  shape : Link.shapeOf L.shape.shared (ir.domainFieldDecl c.dy).characteristic
    (ir.domainFieldDecl c.dy).degree L.shape.groupBits L.shape.stride = L.shape
  /-- A rescaled link has one coordinate. -/
  rescaled : L.shape.exact = true ∨ L.shape.coords = 1
  /-- The stride covers the mask's bits. -/
  stride : L.shape.bits ≤ L.shape.stride
  /-- The order certificate of `2^m - 1`. -/
  cert : Link.certOkB L.orderCert (2 ^ L.shape.groupBits - 1) = true
  /-- The generator's order in `H`'s code arithmetic. -/
  gen : Link.genOkB (key (ir.domainField c.dx)).code L.generator (2 ^ L.shape.groupBits - 1)
    L.orderCert.factors = true
  /-- The link circuit is a circuit of the program. -/
  circuit_lt : L.circuit < ir.circuits.length
  /-- The link circuit is a circuit of `H`. -/
  circuit_domain : (ir.circuit L.circuit).domain = c.dx
  /-- The link circuit's entries are the link's trees. -/
  circuit_entries : (ir.circuit L.circuit).entries =
    (List.range L.shape.trees).map fun t => .realization (.linkTree p t)

theorem linkSiteB_iff (p : ℕ) (c : CrossPred) (L : LinkRealization) :
    ir.linkSiteB key p c L = true ↔ ∃ xs ys, ir.LinkSiteOk key p c L xs ys := by
  unfold linkSiteB
  cases hx : ir.linkLeaves? c.x with
  | none => simp only [Bool.false_eq_true, false_iff]; rintro ⟨xs, ys, h⟩; simp [h.xLeaves] at hx
  | some xs =>
    cases hy : c.y.plainLeaves? with
    | none =>
      simp only [Bool.false_eq_true, false_iff]; rintro ⟨xs, ys, h⟩; simp [h.yLeaves] at hy
    | some ys =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, linkFieldsB_iff,
        linkValuesB_iff, linkReadersB, List.mem_range, Bool.not_eq_true', Bool.or_eq_true,
        linkShapeB, decide_eq_true_eq, linkOrderB, linkCircuitB, and_assoc, Bool.eq_false_iff,
        ne_eq, List.contains_iff_mem, or_assoc]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
        exact ⟨xs, ys, hx, hy, h1, h2, h7, h8, h9, h6, h15, h3, h4, h5, h10, h11, h12, h13, h14⟩
      · rintro ⟨xs', ys', h⟩
        obtain rfl : xs' = xs := Option.some.inj (h.xLeaves.symm.trans hx)
        obtain rfl : ys' = ys := Option.some.inj (h.yLeaves.symm.trans hy)
        exact ⟨h.width, h.fields, h.shape, h.rescaled, h.stride, h.values, h.linked, h.shared,
          h.xBits, h.cert, h.gen, h.circuit_lt, h.circuit_domain, h.circuit_entries, h.readers⟩

/-- **The links of a program are well formed** (`linksB`, as statements): at most one link, and
each link `(p, c, L)` of `linkSites` meets `LinkSiteOk` at its operands' values. -/
structure LinkWellFormed : Prop where
  /-- At most one link. -/
  atMostOne : ir.linkSites.length ≤ 1
  /-- Every link is well formed. -/
  sites : ∀ s ∈ ir.linkSites, ∃ xs ys, ir.LinkSiteOk key s.1 s.2.1 s.2.2 xs ys

/-- **The link check, as statements.** -/
theorem linksB_iff : ir.linksB key = true ↔ ir.LinkWellFormed key := by
  simp only [linksB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, linkSiteB_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- **A well-formed link of a predicate**: at a well-formed program, predicate `p` realized by the
link `L` meets `LinkSiteOk`. -/
theorem LinkWellFormed.site {ir : RealizedProgram} {key : ℕ → FieldKey}
    (h : ir.LinkWellFormed key) {p : ℕ} {c : CrossPred} {L : LinkRealization}
    (hp : p < ir.predicates.length) (hb : (ir.predicate p).body = .cross c)
    (hr : c.real = .link L) : ∃ xs ys, ir.LinkSiteOk key p c L xs ys :=
  h.sites _ (ir.mem_linkSites hp hb hr)

/-- **A link's cross-field `equal` holds at a linked valuation, from the link check**: at a
program whose links pass `linksB`, which gives the operands' width `1` and `A`'s odd
characteristic, above `2` in a registered interpretation (`link_holds`). -/
theorem link_holds_of_linksB {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String}
    (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) {key : ℕ → FieldKey} (h : ir.linksB key = true) {p : ℕ}
    {c : CrossPred} {L : LinkRealization} (hp : p < ir.predicates.length)
    (hb : (ir.predicate p).body = .cross c) (hr : c.real = .link L) {rd : ir.Valuation I}
    (hσ : ir.Linked rd) : ir.HoldsWith rd (ir.predicate p).body := by
  obtain ⟨xs, ys, hs⟩ := ((ir.linksB_iff key).1 h).site hp hb hr
  exact link_holds hL hp hb hr hs.width
    (two_lt_characteristic_of_odd (f := ir.domainField c.dy) hI hs.fields.oddA) hσ

/-- **A link's order certificate certifies primes.** -/
theorem LinkSiteOk.prime {ir : RealizedProgram} {key : ℕ → FieldKey} {p : ℕ} {c : CrossPred}
    {L : LinkRealization} {xs ys : List ℕ} (h : ir.LinkSiteOk key p c L xs ys) :
    ∀ f ∈ L.orderCert.factors, f.Prime :=
  Link.prime_of_certOkB h.cert

/-- **A link's generator has order `2^m - 1`** in any field whose arithmetic `H`'s code arithmetic
is (`GKR.Fold.CodeArith.Hom`). -/
theorem LinkSiteOk.orderOf_of_hom {ir : RealizedProgram} {key : ℕ → FieldKey} {p : ℕ}
    {c : CrossPred} {L : LinkRealization} {xs ys : List ℕ} (h : ir.LinkSiteOk key p c L xs ys)
    {F : Type*} [Field F] {κ : ℕ → F} (hκ : (key (ir.domainField c.dx)).code.Hom κ) :
    orderOf (κ L.generator) = 2 ^ L.shape.groupBits - 1 := by
  have hm := FieldKey.binaryDegree?_pos h.fields.keyH
  refine Link.orderOf_of_genOkB hκ ?_ h.prime (Link.prod_of_certOkB h.cert) h.gen
  have : 1 < 2 ^ L.shape.groupBits := Nat.one_lt_two_pow (by omega)
  omega

end

end GordieHowe.RealizedProgram
