module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- A leg of spin one anchored at zero contributes no spin to the composite provided its
   two endpoint normal coordinates coincide. No equality of the two point germs is required. -/
def T_j_6e_h4e_eta_neutral_spin_composite_v1 : Prop :=
  ∀ {Λ : ℂ} {g hN : MetricField} {ρ : ℝ}
    {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {x y : Point} {A B C : FullSpinGroup.Spin},
    IsCanonicalNormalChartOf Λ g hN ρ E φ ψ →
    x ∈ Metric.ball (0 : Point) ρ →
    y = x → A = 1 →
    IsArrowComposite hN ρ E 0 A x B y C →
    C = B

end ProjectiveTwistorEinsteinGerms.Cards

end
