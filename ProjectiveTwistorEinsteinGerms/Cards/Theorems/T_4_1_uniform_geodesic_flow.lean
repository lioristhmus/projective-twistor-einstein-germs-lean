module

public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Filter
open scoped Topology BigOperators

/-- Uniform time-one geodesic map for a bounded analytic family of Christoffel symbols.
For every `R > 0` and bound `C` there is `r ∈ (0, R]` such that for every open `U` in a
complete complex normed space and every family `Γ(q, x)^m_ab` jointly analytic on
`U × ball 0 R` with entries bounded by `C`, there is a map `χ`, jointly analytic on
`U × ball 0 r`, with `χ_q 0 = 0`, `Dχ_q(0) = id`, and for every `v ∈ ball 0 r`:
`χ_q v ∈ ball 0 R`, and near real time `t = 1` the curve `t ↦ χ_q(t v)` is a real-time
solution `X` (with velocity `V`) of the geodesic equation `X'' = -Γ(q, X)(X', X')`. -/
def T_4_1_uniform_geodesic_flow : Prop :=
  ∀ R C : ℝ, 0 < R → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
    ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
      (U : Set Q) (Γ : Q × Point → Index → Index → Index → ℂ),
      IsOpen U →
      (∀ a b m, AnalyticOnNhd ℂ (fun p => Γ p a b m) (U ×ˢ Metric.ball (0 : Point) R)) →
      (∀ p ∈ U ×ˢ Metric.ball (0 : Point) R, ∀ a b m, ‖Γ p a b m‖ ≤ C) →
      ∃ χ : Q × Point → Point,
        AnalyticOnNhd ℂ χ (U ×ˢ Metric.ball (0 : Point) r) ∧
        ∀ q ∈ U,
          χ (q, 0) = 0 ∧
          HasFDerivAt (fun z => χ (q, z)) (ContinuousLinearMap.id ℂ Point) 0 ∧
          ∀ v ∈ Metric.ball (0 : Point) r,
            χ (q, v) ∈ Metric.ball (0 : Point) R ∧
            ∃ X V : ℝ → Point,
              (∀ᶠ t in 𝓝 (1 : ℝ), χ (q, ((t : ℝ) : ℂ) • v) = X t) ∧
              ∀ᶠ t in 𝓝 (1 : ℝ), HasDerivAt X (V t) t ∧
                HasDerivAt V (fun m => -(∑ a : Index, ∑ b : Index,
                  Γ (q, X t) a b m * V t a * V t b)) t

end ProjectiveTwistorEinsteinGerms.Cards
