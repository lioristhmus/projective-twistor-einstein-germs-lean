module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H4e1: retagging across two canonical normal charts along a fixed-mark isometry.
(1) If `η` is a fixed-mark isometry `g → g'` and `(hN, ρ, E, φ, ψ)`, `(hN', ρ', E', φ', ψ')` are
canonical normal charts of `g`, `g'`, then on a uniform small ball every chart point `x` satisfies
`ψ' (η x) = ψ x`, `φ' (ψ' (η x)) = η x`, `η` is analytic at `x`, and the radial frames correspond:
`Dφ'(ψ' (η x)) E'(ψ' (η x)) = Dη(x) Dφ(ψ x) E(ψ x)`.
(2) Being a fixed-mark isometry depends only on the germ at `0` of the map. -/
def T_j_6e_h4e1_eta_chart_retag_v1 : Prop :=
  (∀ (Λ : ℂ) (g g' hN hN' : MetricField) (ρ ρ' : ℝ)
      (E E' : Point → Matrix Index Index ℂ) (φ ψ φ' ψ' η : Point → Point),
    IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ g' →
    IsFixedMarkIsometryVia η g g' →
    IsCanonicalNormalChartOf Λ g hN ρ E φ ψ →
    IsCanonicalNormalChartOf Λ g' hN' ρ' E' φ' ψ' →
    0 < ρ → 0 < ρ' →
    ∃ δ > 0, δ ≤ ρ ∧ δ ≤ ρ' ∧
      ∀ x : Point, ψ x ∈ Metric.ball (0 : Point) δ → φ (ψ x) = x →
        AnalyticAt ℂ η x ∧ ψ' (η x) = ψ x ∧ φ' (ψ' (η x)) = η x ∧
        ActualNonlinearMetricPullback.jacobian φ' (ψ' (η x)) * E' (ψ' (η x)) =
          ActualNonlinearMetricPullback.jacobian η x *
            (ActualNonlinearMetricPullback.jacobian φ (ψ x) * E (ψ x))) ∧
  (∀ (g g' : MetricField) (η η' : Point → Point),
    IsFixedMarkIsometryVia η g g' → η' =ᶠ[𝓝 (0 : Point)] η → IsFixedMarkIsometryVia η' g g')

end ProjectiveTwistorEinsteinGerms.Cards

end
