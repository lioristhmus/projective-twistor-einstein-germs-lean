module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_fixed_rule_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

/-!
# Proposition 5.9 Final Milestone: Finite Source Execution & Finite-Prefix Determination (`T_5_9_finite_source_execution_v1`)

Pure statement card (zero `T_*` / `C_*` / `S_*` imports; zero `D_6_1_*` / `D_6_2_prescribed_*` / `D_6_3_*`
imports; zero nonlinear Einstein solver or Cartan witness references).

Formalizes Proposition 5.9 of `source/paper-v1.0/manuscript.md` (§5.9, L1155–1175) together with
the non-circular finite-side Option B-2 normalization upgrade (N1 + N2) under one single fixed
admissible presentation `P` (`IsP59RepairPresentation P`):

1. **Clause (1) — Contact Poisson bracket normal-ideal filtration (eq. (37), L1164–1165)**:
   `{𝓘_Q^a, 𝓘_Q^b} ⊂ 𝓘_Q^{a + b - 1}` for all `a, b ≥ 1` on any open `U ⊆ ℂ^5`.
2. **Clause (2) — Fixed admissible presentation `P` with filtration-preserving `P.liftCorrection`
   and tube-cocycle `P.repair` (L1168, L1174)**:
   fixes one `IsP59RepairPresentation P` whose `P.liftCorrection m` maps into `k5Ideal U (m + 1)`
   for `m ≥ 2` and whose `P.repair` preserves `k5Ideal _ (d + 1)` on nested bounded holomorphic
   K5 2-cocycle tubes `ft13TripleTube δ R₀ → ft13OverlapTube δ'' r`.
3. **Clause (3) — Non-circular fixed-rule family-uniform §5 execution & full N1+N2 finite
   normalization (L1159 & L1172)**:
   for every bounded holomorphic family `IsGenerationInput a` (and as a direct corollary for every
   single original input `IsOriginalInput a` with arbitrary `Λ : ℂ`, including `Λ = 0`), constructs
   `(E, F)` satisfying hoisted precompact `HasFamilyUniformSec5TranscriptV3 P a F.nearby E`,
   `HasFixedRuleSec5Transcript P a E`, and `IsFullFiniteSourceNormalizationV2 P a E F` (off-shell
   N1 normalizer, modulo-`ε^(N+1)` `IsFiniteStoredCauchySection N`, and all 7 restored v9 fields
   of `IsFinitePhysicalRayTransport` plus direct raw-stage `IsFiniteRehitOpticalComparison`).
4. **Clause (4) — Finite-prefix determination `R(N, d)` for raw stage & stored normalized tuple
   (L1159–1172)**:
   for every parameter order `N` and transverse jet order `d`, there exists a finite cutoff
   `R : ℕ` such that any two inputs/families `a₁, a₂` and base points `p₁ ∈ a₁.base`, `p₂ ∈ a₂.base`
   sharing `a₁.label p₁ = a₂.label p₂` and identical residue coefficients `(generationPlus,
   generationMinus)` up to `R` produce identical order-`(N, d)` transverse jets for:
   - `(4a)` any two fixed-trial-rule transcripts `E₁, E₂` (`StageTransverseJetEqV2 N d`), and
   - `(4b)` any two full finite-side normalizations `F₁, F₂` with `p₁ ∈ F₁.nearby`, `p₂ ∈ F₂.nearby`
     (`StageTransverseJetEqV2 N d` and `StoredTupleTransverseJetEqV2 N d`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology BigOperators

/-- Final milestone statement for Proposition 5.9 (`source/paper-v1.0/manuscript.md` §5.9,
L1155–1175) coupled with the non-circular finite-side Option B-2 normalization upgrade (N1 + N2). -/
def T_5_9_finite_source_execution_v1 : Prop :=
  -- Clause (1): Eq. (37) contact Poisson bracket normal-ideal filtration (L1164–1165)
  (∀ (U : Set P9Pt), IsOpen U → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    ∀ f g : P9Pt → ℂ, f ∈ k5Ideal U a → g ∈ k5Ideal U b →
      p9Bracket f g ∈ k5Ideal U (a + b - 1)) ∧
  -- Single fixed admissible presentation `P` shared across Clauses (2), (3), and (4)
  ∃ P : GenerationPresentation,
    IsP59RepairPresentation P ∧
    -- Clause (2): Filtration preservation of `P.liftCorrection` and tube-cocycle `P.repair` (L1168, L1174)
    ((∀ (m : ℕ), 2 ≤ m → ∀ (h : D5C m) (i j : K5Chart) (U : Set P9Pt),
        IsOpen U → AnalyticOnNhd ℂ (P.liftCorrection m h i j) U →
        P.liftCorrection m h i j ∈ k5Ideal U (m + 1)) ∧
     ∀ {r s R₀ δ : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ →
       ∃ δ'' : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧
         ∀ {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
         ∀ (d : ℕ) (r₁ r₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
           (∀ i j k, DifferentiableOn ℂ (r₁ i j k) (ft13TripleTube δ R₀ i j k)) →
           (∀ i j k, DifferentiableOn ℂ (r₂ i j k) (ft13TripleTube δ R₀ i j k)) →
           (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₁ i j k w‖ ≤ M₁) →
           (∀ i j k, ∀ w ∈ ft13TripleTube δ R₀ i j k, ‖r₂ i j k w‖ ≤ M₂) →
           ft13IsK5CocycleOn δ R₀ r₁ → ft13IsK5CocycleOn δ R₀ r₂ →
           (∀ i j k, (fun z => r₁ i j k z - r₂ i j k z) ∈
             k5Ideal (ft13TripleTube δ R₀ i j k) (d + 1)) →
           ∀ i j, (fun z => P.repair r₁ i j z - P.repair r₂ i j z) ∈
             k5Ideal (ft13OverlapTube δ'' r j i) (d + 1)) ∧
    -- Clause (3): Non-circular fixed-rule family-uniform §5 execution & full N1+N2 finite normalization (L1159 & L1172)
    ((∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
        ∃ (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k),
          HasFamilyUniformSec5TranscriptV3 P a F.nearby E ∧
          HasFixedRuleSec5Transcript P a E ∧
          IsFullFiniteSourceNormalizationV2 P a E F) ∧
     (∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
        ∃ (E : Sec5ExecutionTranscript 0) (F : FiniteGenerationNormalization 0),
          HasFamilyUniformSec5TranscriptV3 P (singleGenerationInput Λ a) F.nearby E ∧
          HasFixedRuleSec5Transcript P (singleGenerationInput Λ a) E ∧
          IsFullFiniteSourceNormalizationV2 P (singleGenerationInput Λ a) E F)) ∧
    -- Clause (4): Finite-prefix determination `R(N, d)` for raw stage & stored normalized tuple (L1159–1172)
    (∀ (N d : ℕ), ∃ R : ℕ,
      (∀ (k₁ k₂ : ℕ) (a₁ : GenerationInput k₁) (a₂ : GenerationInput k₂)
        (p₁ : GenerationParam k₁) (p₂ : GenerationParam k₂),
        IsGenerationInput a₁ → IsGenerationInput a₂ →
        p₁ ∈ a₁.base → p₂ ∈ a₂.base →
        a₁.label p₁ = a₂.label p₂ →
        (∀ r ≤ R, generationPlus (a₁.input p₁) r = generationPlus (a₂.input p₂) r ∧
          generationMinus (a₁.input p₁) r = generationMinus (a₂.input p₂) r) →
        ∀ (E₁ : Sec5ExecutionTranscript k₁) (E₂ : Sec5ExecutionTranscript k₂),
          HasFixedRuleSec5Transcript P a₁ E₁ →
          HasFixedRuleSec5Transcript P a₂ E₂ →
          StageTransverseJetEqV2 N d (E₁.stage N p₁) (E₂.stage N p₂)) ∧
      (∀ (k₁ k₂ : ℕ) (a₁ : GenerationInput k₁) (a₂ : GenerationInput k₂)
        (p₁ : GenerationParam k₁) (p₂ : GenerationParam k₂),
        IsGenerationInput a₁ → IsGenerationInput a₂ →
        p₁ ∈ a₁.base → p₂ ∈ a₂.base →
        a₁.label p₁ = a₂.label p₂ →
        (∀ r ≤ R, generationPlus (a₁.input p₁) r = generationPlus (a₂.input p₂) r ∧
          generationMinus (a₁.input p₁) r = generationMinus (a₂.input p₂) r) →
        ∀ (E₁ : Sec5ExecutionTranscript k₁) (E₂ : Sec5ExecutionTranscript k₂),
          HasFixedRuleSec5Transcript P a₁ E₁ →
          HasFixedRuleSec5Transcript P a₂ E₂ →
        ∀ (F₁ : FiniteGenerationNormalization k₁) (F₂ : FiniteGenerationNormalization k₂),
          IsFullFiniteSourceNormalizationV2 P a₁ E₁ F₁ →
          IsFullFiniteSourceNormalizationV2 P a₂ E₂ F₂ →
          p₁ ∈ F₁.nearby → p₂ ∈ F₂.nearby →
          StageTransverseJetEqV2 N d (E₁.stage N p₁) (E₂.stage N p₂) ∧
          StoredTupleTransverseJetEqV2 N d (F₁.X N p₁) (F₂.X N p₂)))

end ProjectiveTwistorEinsteinGerms.Cards

end
