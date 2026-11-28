module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_offshell_normalizer_defs_v1

/-!
# Block I-B Card B4c: `W`-Free Auxiliary Density and `IsPrescribedAuxiliaryMetric` (`T_5_9_offshell_aux_density_v1`)

General-metric, `W`-free counterpart of `T_6_2_an49_aux_kernel`: given a family of metrics `g`,
evaluation inverse `I`, and an open domain `S` on which the inverse-pullback trace
`tr(η · (I^* g)⁻¹)` is analytic, nondegenerate, `4` at `x = 0`, and satisfies `‖tr / 4 - 1‖ < 1/2`,
constructs the nowhere-vanishing analytic auxiliary density `dens` with `4 * dens^2 = tr`,
`dens(q, 0) = 1`, and proves `IsPrescribedAuxiliaryMetric` from `IsLaunchChartNormalization`,
`IsPrescribedMoser`, and the Kodaira sky readout.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set
open scoped Topology BigOperators

/-- `W`-free auxiliary density branch and `IsPrescribedAuxiliaryMetric` kernel. -/
def T_5_9_offshell_aux_density_v1 : Prop :=
  ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (P : GenerationPresentation)
    (g : Q → MetricField) (I : Q × MPt → MPt) {S : Set (Q × MPt)},
    IsOpen S →
    AnalyticOnNhd ℂ (fun w : Q × MPt => ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
      ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1) w.2)⁻¹) i j) S →
    (∀ w ∈ S, ‖(∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
      ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1) w.2)⁻¹) i j) / 4 - 1‖ <
        1 / 2) →
    (∀ w ∈ S, (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1) w.2).det ≠ 0) →
    (∀ w ∈ S, w.2 = 0 → (∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
      ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1) w.2)⁻¹) i j) = 4) →
    ∃ dens : Q × MPt → ℂ,
      AnalyticOnNhd ℂ dens S ∧ (∀ q x, dens (q, x) ≠ 0) ∧ (∀ q, dens (q, 0) = 1) ∧
      (∀ w ∈ S, 4 * dens w ^ 2 = ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
        ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (g w.1) w.2)⁻¹) i j) ∧
      ∀ (q : Q) (D : GenerationDomains) (Y : StoredRayTuple ℂ) (Λ : ℂ)
        (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
        (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ r K T : ℝ)
        (Sray : RayTuple K5Chart),
        IsHitFlowData (g q) F γ ρ r K T →
        IsHitTransition F γ T r P.physicalChart (hitTransition F γ T r P.physicalChart) →
        IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ (g q) F γ A r T) Sray →
        IsPrescribedMoser P (hilbertForm (g q) F P.physicalChart) D Y →
        1 < D.directionRadius →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, (q, x) ∈ S) →
        (∀ x, storedEval Y true x = I (q, x)) →
        (∀ x, Y (.density false) x = dens (q, x)) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, DifferentiableAt ℂ (fun y => I (q, y)) x) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ‖I (q, x)‖ < r / 5) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ v : K5Dir, ‖v‖ < D.directionRadius →
          AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graph (false, false)) w) (x, v) ∧
          ∀ s, AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graphDirectionInverse (false, false) s) w)
            (x, v)) →
        (∀ z ∈ D.chart (false, false), DifferentiableAt ℂ (storedMoser Y (false, false) false) z) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ v : K5Dir, ‖v‖ < D.directionRadius →
          ∃ u ∈ D.chart (false, false), storedMoser Y (false, false) false u =
            atlasCoord (hitTransition F γ T r P.physicalChart)
              (skyFamily F γ T r P.physicalChart (storedEval Y true x)
                (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
                (Y (.graphDirectionInverse (false, false) 0) (x, v),
                  Y (.graphDirectionInverse (false, false) 1) (x, v))) (false, false)) →
        IsPrescribedAuxiliaryMetric D Y (g q)

end ProjectiveTwistorEinsteinGerms.Cards

end
