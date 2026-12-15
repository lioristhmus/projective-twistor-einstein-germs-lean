module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Uniform physical-arrow rigidity at a fixed target canonical chart. This is the reusable target-radius step already used in the verified H4e4 proof. -/
def T_j_6e_h4e_vertical_germ_rigidity_radius_v1 : Prop :=
  ∀
    {Λ : ℂ} {κ : Type} [Fintype κ] {Q : IndependentOperatorTuple κ}
    {g hN : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point},
    IsIndependentOperatorObjectV2 Λ Q →
    CalibratedAffineRecovers (opToCalibratedAffine Q) g →
    IsMarkedEinsteinGerm Λ g →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q) g hN ρ E φ ψ →
    ∃ ρQ > 0, ∀ {ι : Type} [Fintype ι] (O : IndependentOperatorTuple ι) (g₁ : MetricField),
      IsIndependentOperatorObjectV2 Λ O → CalibratedAffineRecovers (opToCalibratedAffine O) g₁ →
      IsMarkedEinsteinGerm Λ g₁ →
      ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ ρQ →
      ∀ (h₁ h₂ : CalibratedAffineHom ι κ) (A₁ A₂ : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine Q) ρ' E φ ψ h₁ A₁ →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine Q) ρ' E φ ψ h₂ A₂ →
        h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base → A₁ = A₂ →
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O) (opToCalibratedAffine Q) (h₁, A₁) (h₂, A₂)

end ProjectiveTwistorEinsteinGerms.Cards

end
