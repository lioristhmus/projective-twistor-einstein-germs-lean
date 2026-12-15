module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_coboundary_invariance_defs_v1

/-!
# Section 8.1 Coboundary Invariance (`T_8_1_coboundary_invariance_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing §8.1 L1513:
1. Adding an ordinary Čech coboundary (`OriginalInputEquiv a₁ a₂`) leaves the canonical
   free-record dictionary `(generationPlus, generationMinus)`, initial Hamiltonians
   `(generationInitialPlus, generationInitialMinus)`, and canonical first-lift logarithm
   `p59FirstLiftLog` strictly identical.
2. For any `IsP59RepairPresentation P`, any two fixed-rule transcripts `E₁, E₂` and full finite
   normalizations `F₁, F₂` for cohomologous inputs `(Λ, a₁)` and `(Λ, a₂)` agree at every order
   `(N, d)` on raw stages (`StageTransverseJetEqV2`), normalized stored tuples
   (`StoredTupleTransverseJetEqV2`), and formal metric Taylor coefficients (`F.formalMetric`).
3. For any `IsGenerationPresentation P` and any two cohomologous `k`-parameter families
   `GenerationInputCohomologous a₁ a₂`:
   (a) Cartan witnesses and analytic normalizations transfer literally between `a₁` and `a₂`;
   (b) ANY two independently constructed analytic normalizations `(E₁, F₁, W₁, B₁)` for `a₁` and
       `(W₂, B₂)` for `a₂` have literally identical stored tuples `B₁.Y p ε s = B₂.Y p ε s` on
       open neighborhoods of `StoredSkyCore s` for all `ε ∈ Metric.closedBall 0 (min B₁.Tc B₂.Tc)`
       (in particular at `ε = 1`), and are intertwined by `P81SourceComparison.identity`
       (`IsIdentityNormalizedComparisonAtOne B₁ B₂ p`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators

/-- §8.1 L1513 coboundary invariance of the canonical dictionary, fixed-rule finite execution,
normalized stored jets, analytic outputs, and identity contact-affine comparison. -/
def T_8_1_coboundary_invariance_v1 : Prop :=
  -- (1) Canonical free-record dictionary and first-lift invariance
  (∀ (a₁ a₂ : OriginalInputRep), IsOriginalInput a₁ → IsOriginalInput a₂ →
    OriginalInputEquiv a₁ a₂ →
      generationPlus a₁ = generationPlus a₂ ∧
      generationMinus a₁ = generationMinus a₂ ∧
      generationInitialPlus a₁ = generationInitialPlus a₂ ∧
      generationInitialMinus a₁ = generationInitialMinus a₂ ∧
      p59FirstLiftLog a₁ = p59FirstLiftLog a₂) ∧
  -- (2) Fixed-rule finite stage, stored tuple, and formal metric invariance at all orders `(N, d)`
  (∀ (P : GenerationPresentation), IsP59RepairPresentation P →
    ∀ (Λ : ℂ) (a₁ a₂ : OriginalInputRep),
      IsOriginalInput a₁ → IsOriginalInput a₂ → OriginalInputEquiv a₁ a₂ →
      ∀ (E₁ E₂ : Sec5ExecutionTranscript 0),
        HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₁) E₁ →
        HasFixedRuleSec5Transcript P (singleGenerationInput Λ a₂) E₂ →
        (∀ N d : ℕ, StageTransverseJetEqV2 N d (E₁.stage N 0) (E₂.stage N 0)) ∧
        ∀ (F₁ F₂ : FiniteGenerationNormalization 0),
          IsFullFiniteSourceNormalizationV2 P (singleGenerationInput Λ a₁) E₁ F₁ →
          IsFullFiniteSourceNormalizationV2 P (singleGenerationInput Λ a₂) E₂ F₂ →
          (∀ N d : ℕ, StoredTupleTransverseJetEqV2 N d (F₁.X N 0) (F₂.X N 0)) ∧
          ∀ (N : ℕ) (i j : Index) (d : Index →₀ ℕ),
            MvPowerSeries.coeff d (F₁.formalMetric N 0 i j) =
              MvPowerSeries.coeff d (F₂.formalMetric N 0 i j)) ∧
  -- (3) Family-level literal witness transfer, exact analytic equality, and identity comparison
  (∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a₁ a₂ : GenerationInput k),
      IsGenerationInput a₁ → IsGenerationInput a₂ → GenerationInputCohomologous a₁ a₂ →
      (∀ W : CartanGenerationWitness k,
        IsCartanGenerationWitness P a₁ W ↔ IsCartanGenerationWitness P a₂ W) ∧
      (∀ (Tb Tin : ℝ) (W : CartanGenerationWitness k),
        IsProp61AnalyticWitness P a₁ Tb Tin W ↔ IsProp61AnalyticWitness P a₂ Tb Tin W) ∧
      (∀ (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
        IsLaunchAnalyticNormalization P a₁ W B ↔ IsLaunchAnalyticNormalization P a₂ W B) ∧
      (∀ (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k)
          (ℓ ℓMax K Cc : ℝ),
        IsUniformAnalyticNormalization P a₁ W B ℓ ℓMax K Cc ↔
          IsUniformAnalyticNormalization P a₂ W B ℓ ℓMax K Cc) ∧
      ∀ (E₁ : Sec5ExecutionTranscript k) (F₁ : FiniteGenerationNormalization k)
        (W₁ W₂ : CartanGenerationWitness k) (B₁ B₂ : AnalyticGenerationNormalization k),
        HasFixedRuleSec5Transcript P a₁ E₁ →
        IsFullFiniteSourceNormalizationV2 P a₁ E₁ F₁ →
        IsCartanGenerationWitness P a₁ W₁ →
        IsLaunchAnalyticNormalization P a₁ W₁ B₁ →
        IsCartanGenerationWitness P a₂ W₂ →
        IsLaunchAnalyticNormalization P a₂ W₂ B₂ →
        ∀ p ∈ storedJetComparisonBase F₁ B₁ ∩ B₂.nearby,
          (∀ (s : StoredRayComponent) (x : StoredRayArgument s), x ∈ StoredSkyCore s →
            ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ B₁.D.core s ∩ B₂.D.core s ∧
              ∀ y ∈ Metric.ball x r, ∀ ε ∈ Metric.closedBall (0 : ℂ) (min B₁.Tc B₂.Tc),
                B₁.Y p ε s y = B₂.Y p ε s y) ∧
          IsIdentityNormalizedComparisonAtOne B₁ B₂ p)

end ProjectiveTwistorEinsteinGerms.Cards

end
