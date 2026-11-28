module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Uniform normal coordinates and radial frames for bounded analytic metric families
(record-free form of Proposition 4.1, third sentence; manuscript 516). For every radius
`ρ₀ > 0` and bound `K` there is `ρ > 0` such that: for every complete complex normed space `Q`,
open `U ⊆ Q` and family `g : Q × Point → Matrix` analytic on `U × ball 0 ρ₀`, symmetric,
nondegenerate, with entries of `g` and `g⁻¹` bounded by `K`, there are maps `χ` (the exponential
charts) and `F` with: the pulled-back metrics `χ_q^* g_q` and `F` are jointly analytic on
`U × ball 0 ρ`; `χ_q 0 = 0`, `Dχ_q(0) = id`; on `ball 0 ρ`, `χ_q` is analytic with values in
`ball 0 ρ₀`, the pullback is nondegenerate and radial (`Γ(x)(x,x) = 0`); and when
`g_q(0) = η`, `F_q` is a radially parallel `χ_q^* g_q`-orthonormal frame on `ball 0 ρ`. -/
def T_4_1_metric_family_normal_spin : Prop :=
  ∀ ρ₀ K : ℝ, 0 < ρ₀ → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧
    ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
      (U : Set Q) (g : Q × Point → Matrix Index Index ℂ),
      IsOpen U →
      (∀ a b, AnalyticOnNhd ℂ (fun p => g p a b) (U ×ˢ Metric.ball (0 : Point) ρ₀)) →
      (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ₀,
        (∀ a b, g p a b = g p b a) ∧ (g p).det ≠ 0 ∧
        ∀ a b, ‖g p a b‖ ≤ K ∧ ‖(g p)⁻¹ a b‖ ≤ K) →
      ∃ (χ : Q × Point → Point) (F : Q × Point → Matrix Index Index ℂ),
        (∀ i j, AnalyticOnNhd ℂ
          (fun p => ActualNonlinearMetricPullback.pullback (fun z => χ (p.1, z))
            (fun z => g (p.1, z)) p.2 i j) (U ×ˢ Metric.ball (0 : Point) ρ)) ∧
        (∀ i k, AnalyticOnNhd ℂ (fun p => F p i k) (U ×ˢ Metric.ball (0 : Point) ρ)) ∧
        ∀ q ∈ U,
          χ (q, 0) = 0 ∧
          HasFDerivAt (fun z => χ (q, z)) (ContinuousLinearMap.id ℂ Point) 0 ∧
          (∀ x ∈ Metric.ball (0 : Point) ρ,
            AnalyticAt ℂ (fun z => χ (q, z)) x ∧
            χ (q, x) ∈ Metric.ball (0 : Point) ρ₀ ∧
            (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z))
              (fun z => g (q, z)) x).det ≠ 0 ∧
            ∀ m : Index, (∑ a : Index, ∑ b : Index,
              connection
                (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z)) (fun z => g (q, z)))
                (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
                  (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z))
                    (fun z => g (q, z)))) x a b m * x a * x b) = 0) ∧
          (g (q, 0) = metric →
            IsRadialFrameOn
              (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z)) (fun z => g (q, z)))
              ρ (fun x => F (q, x)))

end ProjectiveTwistorEinsteinGerms.Cards
