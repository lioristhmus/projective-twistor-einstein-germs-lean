module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback

/-!
# Statement card: auxiliary-metric + Kodaira-null kernel (Section 6.2, Supplier #5)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields

/-- Global density and `IsPrescribedAuxiliaryMetric` from `an29_globalDensity`,
`an31_prescribedAux_of_pullback`, and `an40_nineNull_of_launch`. -/
def T_6_2_an49_aux_kernel : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {W : CartanGenerationWitness k}
    {I : (GenerationParam k × ℂ) × MPt → MPt} {S : Set ((GenerationParam k × ℂ) × MPt)},
    IsOpen S →
    AnalyticOnNhd ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
      ∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
        ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
          (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) S →
    (∀ w ∈ S, ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
        FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
          (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) / 4 - 1‖ < 1 / 2) →
    (∀ w ∈ S, (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
        (W.metric w.1.1 w.1.2) w.2).det ≠ 0) →
    (∀ w ∈ S, w.2 = 0 → (∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
        FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
          (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) = 4) →
    ∃ dens : (GenerationParam k × ℂ) × MPt → ℂ,
      AnalyticOnNhd ℂ dens S ∧ (∀ q x, dens (q, x) ≠ 0) ∧ (∀ q, dens (q, 0) = 1) ∧
      (∀ w ∈ S, 4 * dens w ^ 2 =
        ∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
          ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
            (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) ∧
      ∀ (p : GenerationParam k) (ε : ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
        (Λ : ℂ) (Sray : RayTuple K5Chart),
        IsHitFlowData (W.metric p ε) (W.frame p ε) (W.geodesic p ε)
          W.radius W.chartRadius W.velocityBound W.timeRadius →
        IsHitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
          P.physicalChart
          (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
            P.physicalChart) →
        IsLaunchChartNormalization P D Y
          (generationRayTupleWithFrame P Λ (W.metric p ε) (W.frame p ε) (W.geodesic p ε)
            (W.parallelTractor p ε) W.chartRadius W.timeRadius) Sray →
        IsPrescribedMoser P (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart) D Y →
        1 < D.directionRadius →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ((p, ε), x) ∈ S) →
        (∀ x, storedEval Y true x = I ((p, ε), x)) →
        (∀ x, Y (.density false) x = dens ((p, ε), x)) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, DifferentiableAt ℂ (fun y => I ((p, ε), y)) x) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ‖I ((p, ε), x)‖ < W.chartRadius / 5) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ q : K5Dir, ‖q‖ < D.directionRadius →
          AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graph (false, false)) w) (x, q) ∧
          ∀ s, AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graphDirectionInverse (false, false) s) w)
            (x, q)) →
        (∀ z ∈ D.chart (false, false),
          DifferentiableAt ℂ (storedMoser Y (false, false) false) z) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ q : K5Dir, ‖q‖ < D.directionRadius →
          ∃ v ∈ D.chart (false, false), storedMoser Y (false, false) false v =
            atlasCoord (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
                P.physicalChart)
              (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart
                (storedEval Y true x)
                (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
                (Y (.graphDirectionInverse (false, false) 0) (x, q),
                  Y (.graphDirectionInverse (false, false) 1) (x, q))) (false, false)) →
        IsPrescribedAuxiliaryMetric D Y (W.metric p ε)

end ProjectiveTwistorEinsteinGerms.Cards
