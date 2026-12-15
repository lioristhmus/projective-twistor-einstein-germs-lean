module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The comparison-uniqueness premise for an H4c bottom refinement.
The common full base is arbitrary, not presumed to be the unreindexed middle arrow. -/
def T_j_6e_h4e_refinement_vertical_uniqueness_v1 : Prop :=
  ∀ {Λ : ℂ} {κ : Type} [Fintype κ] {Q : IndependentOperatorTuple κ}
    {g hN : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point},
    IsIndependentOperatorObjectV2 Λ Q →
    CalibratedAffineRecovers (opToCalibratedAffine Q) g →
    IsMarkedEinsteinGerm Λ g →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q) g hN ρ E φ ψ →
    ∃ ρQ > 0, ∀ {ι : Type} {O : IndependentOperatorTuple ι} {gO : MetricField},
      IsIndependentOperatorObjectV2 Λ O → IsMarkedEinsteinGerm Λ gO → CalibratedAffineRecovers (opToCalibratedAffine O) gO →
      ∀ ρ' : ℝ, 0 < ρ' → ρ' ≤ ρQ →
      ∀ (s : FullSpinGroup.Spin) (b : MPt → MPt),
        ∀ {m : ℕ} (O_b : IndependentOperatorTuple (Fin m))
          (h_from : CalibratedAffineHom (Fin m) ι) (h₁ h₂ : CalibratedAffineHom (Fin m) κ),
          IsIndependentOperatorObjectV2 Λ O_b →
          IsCalibratedAffineComparison (opToCalibratedAffine O_b) (opToCalibratedAffine O) h_from →
          h_from.base = id →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_b) (opToCalibratedAffine Q)
            ρ' E φ ψ h₁ s →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_b) (opToCalibratedAffine Q)
            ρ' E φ ψ h₂ s →
          h₁.base = b → h₂.base = b →
          CalibratedAffineComparisonGermEq (opToCalibratedAffine O_b) (opToCalibratedAffine Q) h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards

end
