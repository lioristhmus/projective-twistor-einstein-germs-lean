module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Block I-D Helper Card D3b-3: Auxiliary metric + Einstein congruence → corrected density. -/
def T_5_9_stage_density_prefix_v1 : Prop :=
  ∀ (M d : ℕ), ∃ D : ℕ,
    ∀ (Λ : ℂ) (a₁ a₂ : OriginalInputRep) (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout)
      (rε rPt : ℝ),
      0 < rε → 0 < rPt → rPt ≤ min R₁.pointRadius R₂.pointRadius →
      IsCorrectedSourceStage Λ a₁ C₁ R₁ → IsCorrectedSourceStage Λ a₂ C₂ R₂ →
      IsAnalyticSourceReadout C₁ R₁ → IsAnalyticSourceReadout C₂ R₂ →
      (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
        R₁.lift.rawMetric q.1 q.2 a b = R₁.lift.rawMetric q.1 q.2 b a ∧
        R₂.lift.rawMetric q.1 q.2 a b = R₂.lift.rawMetric q.1 q.2 b a) →
      (∀ x ∈ ball (0 : MPt) rPt,
        residue M (C₁.density x) = 1 ∧ residue M (C₂.density x) = 1) →
      (∀ v : MPt, generationJetDerivative M C₁.density 0 v = generationJetDerivative M C₂.density 0 v) →
      (∀ a b : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
          R₁.lift.auxMetric u.1 (fun idx => u.2 (finProdFinEquiv idx)) a b)
          (ball 0 rε ×ˢ ball 0 rPt) ∧
        AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
          R₂.lift.auxMetric u.1 (fun idx => u.2 (finProdFinEquiv idx)) a b)
          (ball 0 rε ×ˢ ball 0 rPt) ∧
        (∀ x ∈ ball (0 : MPt) rPt,
          R₁.lift.auxMetric 0 x a b = FixedTangent.metric a b ∧
          R₂.lift.auxMetric 0 x a b = FixedTangent.metric a b) ∧
        ∀ l ≤ M,
          (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε =>
            R₁.lift.auxMetric ε (fun idx => y (finProdFinEquiv idx)) a b -
            R₂.lift.auxMetric ε (fun idx => y (finProdFinEquiv idx)) a b) l) ∈
          k5LocIdeal Finset.univ (ball (0 : Fin 4 → ℂ) rPt) (D + 1)) →
      SpatialJetEqAtMarkV2 M d C₁.density C₂.density

end ProjectiveTwistorEinsteinGerms.Cards

end
