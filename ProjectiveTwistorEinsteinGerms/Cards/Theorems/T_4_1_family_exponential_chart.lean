module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalAnalyticFormalRealization
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Uniform exponential charts for bounded analytic metric families (manuscript 516: "the
geodesic endpoint ODE and its inverse"). For every `ρ₀ > 0` and bound `K` there are `ρ₁ > 0`
and `K₁` such that for every open `U` in a complete complex normed space and every family `g`
analytic on `U × ball 0 ρ₀`, symmetric, nondegenerate, with entries of `g` and `g⁻¹` bounded by
`K`, there is a map `χ` (the geodesic endpoint map `χ_q(x) = exp_q(x)`) with: the pulled-back
metrics `χ_q^* g_q` jointly analytic on `U × ball 0 ρ₁`; `χ_q 0 = 0`, `Dχ_q(0) = id`; and on
`ball 0 ρ₁`, `χ_q` analytic with values in `ball 0 ρ₀`, the pullback nondegenerate with entries
of it and its inverse bounded by `K₁`, and radial: `Γ(x)(x, x) = 0`. -/
def T_4_1_family_exponential_chart : Prop :=
  ∀ ρ₀ K : ℝ, 0 < ρ₀ → ∃ ρ₁ K₁ : ℝ, 0 < ρ₁ ∧ ρ₁ ≤ ρ₀ ∧
    ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
      (U : Set Q) (g : Q × Point → Matrix Index Index ℂ),
      IsOpen U →
      (∀ a b, AnalyticOnNhd ℂ (fun p => g p a b) (U ×ˢ Metric.ball (0 : Point) ρ₀)) →
      (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ₀,
        (∀ a b, g p a b = g p b a) ∧ (g p).det ≠ 0 ∧
        ∀ a b, ‖g p a b‖ ≤ K ∧ ‖(g p)⁻¹ a b‖ ≤ K) →
      ∃ χ : Q × Point → Point,
        (∀ i j, AnalyticOnNhd ℂ
          (fun p => ActualNonlinearMetricPullback.pullback (fun z => χ (p.1, z))
            (fun z => g (p.1, z)) p.2 i j) (U ×ˢ Metric.ball (0 : Point) ρ₁)) ∧
        ∀ q ∈ U,
          χ (q, 0) = 0 ∧
          HasFDerivAt (fun z => χ (q, z)) (ContinuousLinearMap.id ℂ Point) 0 ∧
          ∀ x ∈ Metric.ball (0 : Point) ρ₁,
            AnalyticAt ℂ (fun z => χ (q, z)) x ∧
            χ (q, x) ∈ Metric.ball (0 : Point) ρ₀ ∧
            (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z))
              (fun z => g (q, z)) x).det ≠ 0 ∧
            (∀ a b,
              ‖ActualNonlinearMetricPullback.pullback (fun z => χ (q, z))
                (fun z => g (q, z)) x a b‖ ≤ K₁ ∧
              ‖(ActualNonlinearMetricPullback.pullback (fun z => χ (q, z))
                (fun z => g (q, z)) x)⁻¹ a b‖ ≤ K₁) ∧
            ∀ m : Index, (∑ a : Index, ∑ b : Index,
              connection
                (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z)) (fun z => g (q, z)))
                (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
                  (ActualNonlinearMetricPullback.pullback (fun z => χ (q, z))
                    (fun z => g (q, z)))) x a b m * x a * x b) = 0

end ProjectiveTwistorEinsteinGerms.Cards
