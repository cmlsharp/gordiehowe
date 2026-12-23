-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Configuration.SoundnessBits
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams.ProgramFacts

@[expose] public section

/-!
# The classical figures of `Falcon512.Emulated.V2QParams`

The bit security of knowledge soundness in the ROM of the emulated Falcon-512 proof of possession at
the V2Q parameters, in the paper's measure `λ(err) = min over t ≥ 1 of log₂ (t / min(1, err(t)))`
(`sec:eval-params`), certified from the generated figures
(`GordieHowe.Generated.Falcon512.Emulated.V2QParams.figures`).

The argument is sealed, so the classical knowledge error of `knowledge_soundness_rom_at` and
`soundness_rom_at` against `t`-query adversaries is the sealed one, `sealedExtractionErrorROM t`:
`t · errorMax/2^errorExp + (max 2 m + 1) C(t + kq, 2)/2^(8k) + kq/2^(8k)` with `m = 2` domains
(`GordieHowe.Configuration.Sealed.extractionErrorROM`). For every `t ≥ 1` it satisfies
`min(1, err) ≤ t · 2^-λ`. The classical simulation-extraction error at the figures of
`weak_online_simulation_extractability_rom_at_figures` is the same sealed error at `kq + 1` verifier
queries and `t = tq + Q q̄` (`GordieHowe.Configuration.Sealed.simExtractionErrorROMAtFigures`, with
the configuration's bound `domains = 2`), so it has the same figure.

| figure | `λ` |
|---|---|
| knowledge soundness and soundness in the ROM (`soundness_bits_rom`) | `191.70` |
| simulation extraction in the ROM at the figures (`simExtraction_bits_rom`) | `191.70` |

`λ` is rounded down to two decimals. The budget
(`GordieHowe.Configuration.sealedKnowledgeBudgetROM`) is bounded at the figures
(`GordieHowe.Configuration.ofCertified_readsFigures`) by a dyadic ratio `M / 2^E` and compared with
`2^-λ` through `M^100 · 2^(100 λ) ≤ 2^(100 E)`.
-/

namespace GordieHowe.Falcon512.Emulated.V2QParams

open GordieHowe.Configuration

/-- **The sealed classical knowledge budget of `Falcon512.Emulated.V2QParams` below `416 · 2^183`
queries** is at most `2^-191.70`: at most `157/2^199` (`sealedKnowledgeBudgetROM_le_two_rpow` at the
generated figures; the evaluation of `2^(8k + 1)` exceeds the default exponentiation threshold). -/
theorem sealedKnowledgeBudgetROM_le :
    configuration.sealedKnowledgeBudgetROM (416 * 2 ^ 183) 2 configuration.kq ≤
      (2 : ℝ) ^ (-191.70 : ℝ) :=
  sealedKnowledgeBudgetROM_le_two_rpow (j := 0)
    (ofCertified_readsFigures Generated.Falcon512.Emulated.V2QParams.figures_eq)
    (M := 157) (E := 199) (e := 19170) (by norm_num)
    (by set_option exponentiation.threshold 512 in norm_num) (by decide +kernel)

/-- **The bit security of knowledge soundness of the emulated Falcon-512 proof of possession at the
V2Q parameters**: for every `t ≥ 1` hash queries, the sealed extraction error
`sealedExtractionErrorROM` of `knowledge_soundness_rom_at` and `soundness_rom_at` against
`t`-query adversaries satisfies `min(1, err) ≤ t · 2^-191.70`. -/
@[headline]
theorem soundness_bits_rom :
    BitSecurityAtLeast (sealedExtractionErrorROM proofSystem) 191.70 :=
  SoundnessBits.sealedExtractionErrorROM_le_bits configuration proofSystem
    (m := 2) domains_length.le (e := 19170) (by norm_num) (by decide +kernel)
    sealedKnowledgeBudgetROM_le

/-- **The sealed classical knowledge budget of `Falcon512.Emulated.V2QParams` below `416 · 2^183`
queries at `kq + 1` verifier queries** is at most `2^-191.70`: at most `157/2^199`
(`sealedKnowledgeBudgetROM_le_two_rpow` at the generated figures). -/
theorem sealedSimKnowledgeBudgetROM_le :
    configuration.sealedKnowledgeBudgetROM (416 * 2 ^ 183) 2 (configuration.kq + 1) ≤
      (2 : ℝ) ^ (-191.70 : ℝ) :=
  sealedKnowledgeBudgetROM_le_two_rpow (j := 1)
    (ofCertified_readsFigures Generated.Falcon512.Emulated.V2QParams.figures_eq)
    (M := 157) (E := 199) (e := 19170) (by norm_num)
    (by set_option exponentiation.threshold 512 in norm_num) (by decide +kernel)

/-- **The bit security of weak online simulation extractability of the emulated Falcon-512 proof of
possession at the V2Q parameters at the configuration's figures**: for every `t ≥ 1` hash
queries, `t = tq + Q q̄` with `q̄ = simQueriesBound` simulator queries per proof query, the error
`sealedSimExtractionErrorROMAtFigures` of `weak_online_simulation_extractability_rom_at_figures`
satisfies `min(1, err) ≤ t · 2^-191.70`, with the configuration's `domains = 2`. -/
@[headline]
theorem simExtraction_bits_rom :
    BitSecurityAtLeast (fun t => sealedSimExtractionErrorROMAtFigures t 0) 191.70 :=
  SoundnessBits.sealedSimExtractionErrorROMAtFigures_le_bits configuration configurationFacts
    (m := 2) domains_length.le (e := 19170) (by norm_num) (by decide +kernel)
    sealedSimKnowledgeBudgetROM_le

end GordieHowe.Falcon512.Emulated.V2QParams
