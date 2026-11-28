module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Holomorphic geodesic flow of a marked Einstein germ (manuscript 581: "holomorphic geodesic
flow … on buffered time discs"). There is a ball of radius `ρ₀` on which the representative is
analytic, symmetric and nondegenerate; and for every speed bound `K > 0` and tolerance `δ > 0`
there are `R, T > 0` and a map `γ x k t` (initial point `x`, initial velocity `k`, complex time
`t`), jointly analytic on `‖x‖ < R`, `‖k‖ < K`, `‖t‖ < T`, which is the geodesic flow of `g`
there (`IsGeodesicFlowOn`), stays in the ball of radius `ρ₀`, and whose velocity stays within
`δ` of the initial velocity. -/
def T_4_2_geodesic_flow_exists : Prop :=
  ∀ (Λ : ℂ) (g : MetricField), IsMarkedEinsteinGerm Λ g →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
        (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) ∧
      ∀ K δ : ℝ, 0 < K → 0 < δ →
        ∃ (R T : ℝ) (γ : Point → Point → ℂ → Point), 0 < R ∧ 0 < T ∧
          AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) ∧
          IsGeodesicFlowOn g R K T γ ∧
          ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
            ‖γ x k t‖ < ρ₀ ∧ ‖deriv (γ x k) t - k‖ ≤ δ

end ProjectiveTwistorEinsteinGerms.Cards
