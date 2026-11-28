module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Block I-D Helper Card D3b-1: Contact maps → scalar graphs via `𝒪(1, 1)` 4-corner uniqueness. -/
def T_5_9_stage_graph_prefix_v1 : Prop :=
  ∀ (M d : ℕ), ∃ D : ℕ,
    ∀ (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout) (δ R : ℝ),
      0 < δ → 1 < R →
      IsFiniteContactStage C₁ → IsFiniteContactStage C₂ →
      IsSourceStageReadout C₁ R₁ → IsSourceStageReadout C₂ R₂ →
      IsAnalyticSourceReadout C₁ R₁ → IsAnalyticSourceReadout C₂ R₂ →
      (∀ i j, supplementTubeOverlap δ R i j ⊆ C₁.overlap i j ∩ C₂.overlap i j) →
      (∀ i j, ∀ z ∈ supplementTubeOverlap δ R i j,
        (fun q => residue M (C₁.point i j z q)) = k5Transition i j z ∧
        (fun q => residue M (C₂.point i j z q)) = k5Transition i j z) →
      (∀ x ∈ ball (0 : MPt) R₁.pointRadius,
        (∀ i (q : K5Dir), ‖q‖ < R₁.directionRadius →
          residue M (C₁.graph i x q) = ft2FlatScalar i x q) ∧
        ∀ a₁ b₁ : Bool,
          C₁.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
      (∀ x ∈ ball (0 : MPt) R₂.pointRadius,
        (∀ i (q : K5Dir), ‖q‖ < R₂.directionRadius →
          residue M (C₂.graph i x q) = ft2FlatScalar i x q) ∧
        ∀ a₁ b₁ : Bool,
          C₂.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
      (∀ i j, ∀ q : Fin 5,
        ContactNormalJetEq M D (supplementTubeOverlap δ R i j)
          (fun z => C₁.point i j z q) (fun z => C₂.point i j z q)) →
      ∃ (rε rPt R' : ℝ), 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
        rPt ≤ min R₁.pointRadius R₂.pointRadius ∧
        R' ≤ min R₁.directionRadius R₂.directionRadius ∧
        (∀ i, AnalyticOnNhd ℂ
          (fun u : ℂ × (Fin 6 → ℂ) =>
            R₁.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))
              ![u.2 4, u.2 5])
          (ball 0 rε ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
            ‖w 4‖ < R' ∧ ‖w 5‖ < R'}) ∧
        AnalyticOnNhd ℂ
          (fun u : ℂ × (Fin 6 → ℂ) =>
            R₂.lift.graph u.1 i (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx)))
              ![u.2 4, u.2 5])
          (ball 0 rε ×ˢ {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
            ‖w 4‖ < R' ∧ ‖w 5‖ < R'}) ∧
        ∀ l ≤ M,
          (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            R₁.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
            R₂.lift.graph ε i (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) l) ∈
          k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6))
            {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
              ‖w 4‖ < R' ∧ ‖w 5‖ < R'} (d + 1)) ∧
        (∀ i, ∀ q : K5Dir, ‖q‖ < R' →
          SpatialJetEqAtMarkV2 M d (fun x => C₁.graph i x q) (fun x => C₂.graph i x q))

end ProjectiveTwistorEinsteinGerms.Cards

end
