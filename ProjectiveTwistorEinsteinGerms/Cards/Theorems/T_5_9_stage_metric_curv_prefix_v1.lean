module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Block I-D Helper Card D3b-2: Scalar graph (+ density) → auxiliary/raw metric, Einstein trace, trial Schouten, and free records. -/
def T_5_9_stage_metric_curv_prefix_v1 : Prop :=
  ∀ (M d : ℕ), ∃ D : ℕ,
    ∀ (C₁ C₂ : GenerationStage M) (R₁ R₂ : SourceStageReadout) (rε rPt R' : ℝ),
      0 < rε → 0 < rPt → 1 < R' →
      rPt ≤ min R₁.pointRadius R₂.pointRadius →
      R' ≤ min R₁.directionRadius R₂.directionRadius →
      IsSourceStageReadout C₁ R₁ → IsSourceStageReadout C₂ R₂ →
      IsAnalyticSourceReadout C₁ R₁ → IsAnalyticSourceReadout C₂ R₂ →
      (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
        R₁.lift.rawMetric q.1 q.2 a b = R₁.lift.rawMetric q.1 q.2 b a ∧
        R₂.lift.rawMetric q.1 q.2 a b = R₂.lift.rawMetric q.1 q.2 b a) →
      (∀ x ∈ ball (0 : MPt) rPt,
        R₁.lift.density 0 x = 1 ∧ R₂.lift.density 0 x = 1 ∧
        ∀ q : K5Dir, ‖q‖ < R' →
          R₁.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q ∧
          R₂.lift.graph 0 (false, false) x q = ft2FlatScalar (false, false) x q) →
      (∀ l ≤ M,
        (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
          R₁.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5] -
          R₂.lift.graph ε (false, false) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) ![w 4, w 5]) l) ∈
        k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6))
          {w : Fin 6 → ℂ | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧
            ‖w 4‖ < R' ∧ ‖w 5‖ < R'} (D + 1)) →
      (∃ rε' rPt' : ℝ, 0 < rε' ∧ 0 < rPt' ∧ rPt' ≤ rPt ∧
        (∀ a b : Index,
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
            R₁.lift.auxMetric u.1 (fun idx => u.2 (finProdFinEquiv idx)) a b)
            (ball 0 rε' ×ˢ ball 0 rPt') ∧
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 4 → ℂ) =>
            R₂.lift.auxMetric u.1 (fun idx => u.2 (finProdFinEquiv idx)) a b)
            (ball 0 rε' ×ˢ ball 0 rPt') ∧
          ∀ l ≤ M,
            (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε =>
              R₁.lift.auxMetric ε (fun idx => y (finProdFinEquiv idx)) a b -
              R₂.lift.auxMetric ε (fun idx => y (finProdFinEquiv idx)) a b) l) ∈
            k5LocIdeal Finset.univ (ball (0 : Fin 4 → ℂ) rPt') (d + 1)) ∧
        (SpatialJetEqAtMarkV2 M D C₁.density C₂.density →
          (∀ a b : Index, ∀ l ≤ M,
            (fun y : Fin 4 → ℂ => ampTaylorCoeff (fun ε =>
              R₁.lift.rawMetric ε (fun idx => y (finProdFinEquiv idx)) a b -
              R₂.lift.rawMetric ε (fun idx => y (finProdFinEquiv idx)) a b) l) ∈
            k5LocIdeal Finset.univ (ball (0 : Fin 4 → ℂ) rPt') (d + 1)) ∧
          (∀ l ≤ M,
            ampTaylorCoeff (fun ε => generationEinsteinTrace (R₁.lift.rawMetric ε) 0) l =
              ampTaylorCoeff (fun ε => generationEinsteinTrace (R₂.lift.rawMetric ε) 0) l) ∧
          (∀ r ≤ d, ∀ a b : Index, ∀ v : MPt, ∀ l ≤ M,
            ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
              generationTraceFreeSchouten (R₁.lift.rawMetric ε) (t • v) a b) r) l =
            ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
              generationTraceFreeSchouten (R₂.lift.rawMetric ε) (t • v) a b) r) l) ∧
          (∀ r ≤ d, ∀ a₁ j : ℕ, ∀ l ≤ M,
            ampTaylorCoeff (fun ε => residuePlusComp r
              (germPlusRecord (generationEinsteinTrace (R₁.lift.rawMetric ε) 0)
                (R₁.lift.rawMetric ε) r) a₁ j) l =
            ampTaylorCoeff (fun ε => residuePlusComp r
              (germPlusRecord (generationEinsteinTrace (R₂.lift.rawMetric ε) 0)
                (R₂.lift.rawMetric ε) r) a₁ j) l ∧
            ampTaylorCoeff (fun ε => residueMinusComp r
              (germMinusRecord (generationEinsteinTrace (R₁.lift.rawMetric ε) 0)
                (R₁.lift.rawMetric ε) r) a₁ j) l =
            ampTaylorCoeff (fun ε => residueMinusComp r
              (germMinusRecord (generationEinsteinTrace (R₂.lift.rawMetric ε) 0)
                (R₂.lift.rawMetric ε) r) a₁ j) l)))

end ProjectiveTwistorEinsteinGerms.Cards

end
