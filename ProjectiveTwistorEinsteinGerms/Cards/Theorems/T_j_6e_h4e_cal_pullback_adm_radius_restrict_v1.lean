module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

/-- Keep the canonical chart and refined presentation literally fixed while
restricting the positive admissibility radius. -/
def T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1 : Prop :=
  ∀ {Λ : ℂ} {ι : Type} {C : CalibratedAffineTuple ι} {g hN : MetricField}
    {ρ ρ' : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point},
    j6eCalPullbackAdm Λ C g hN ρ E φ ψ → 0 < ρ' → ρ' ≤ ρ →
    j6eCalPullbackAdm Λ C g hN ρ' E φ ψ

end ProjectiveTwistorEinsteinGerms.Cards

end
