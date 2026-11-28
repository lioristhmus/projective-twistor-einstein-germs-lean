module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Block I-D Helper Card D3b-4: Scalar graph + auxiliary metric + density + transverse slice → Cauchy state. -/
def T_5_9_stage_cauchy_prefix_v1 : Prop :=
  ∀ (M d : ℕ), ∃ D : ℕ,
    ∀ (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout) (rε rPt R' : ℝ),
      0 < rε → 0 < rPt → 1 < R' →
      rPt ≤ min R₁.pointRadius R₂.pointRadius →
      R' ≤ min R₁.directionRadius R₂.directionRadius →
      IsFiniteContactStage C₁ → IsFiniteContactStage C₂ →
      IsSourceStageReadout C₁ R₁ → IsSourceStageReadout C₂ R₂ →
      IsAnalyticSourceReadout C₁ R₁ → IsAnalyticSourceReadout C₂ R₂ →
      (∀ x ∈ ball (0 : MPt) rPt,
        R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
        ∀ i (q : K5Dir), ‖q‖ < R' →
          R₁.lift.graph 0 i x q = ft2FlatScalar i x q ∧
          R₂.lift.graph 0 i x q = ft2FlatScalar i x q) →
      (∀ i, ∀ z ∈ C₁.chart i, (0 : ℂ) ∈ R₁.rayDomain i z) →
      (∀ i, ∀ z ∈ C₂.chart i, (0 : ℂ) ∈ R₂.rayDomain i z) →
      (∀ i, ∀ z ∈ C₁.chart i,
        R₁.lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
        R₁.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
        jetTrunc M (fun ε => R₁.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0) →
      (∀ i, ∀ z ∈ C₂.chart i,
        R₂.lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
        R₂.lift.rayDir 0 i z 0 = (z 2, z 4) ∧
        jetTrunc M (fun ε => R₂.lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0) →
      (∀ i, ∀ l ≤ M,
        (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
          R₁.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
          R₂.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) l) ∈
        k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6))
          {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
            ‖w 4‖ < R' ∧ ‖w 5‖ < R'} (D + 1)) →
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
      SpatialJetEqAtMarkV2 M D C₁.density C₂.density →
      ∃ δ' R'' : ℝ, 0 < δ' ∧ 1 < R'' ∧
        (∀ i, k5Tube δ' R'' ⊆ C₁.chart i ∩ C₂.chart i) ∧
        ∀ i, ∀ s : Fin 2,
          ContactNormalJetEq M d (k5Tube δ' R'')
            (fun z => C₁.cauchy i z s) (fun z => C₂.cauchy i z s)

end ProjectiveTwistorEinsteinGerms.Cards

end
