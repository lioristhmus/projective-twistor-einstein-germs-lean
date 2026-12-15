module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set

/-- Pullback admissibility for an original object and its refined presentation, on one
   shrunk chart of the actual canonical metric. Use independently on the source and target
   of an eta leg; their recovered metrics need not be literally equal. -/
def T_j_6e_h4e_refined_normal_chart_admissibility_v1 : Prop :=
  ∀ {Λ : ℂ} {ι κ : Type} {g : MetricField} (M : J6eCanonicalModelData Λ)
    (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ)
    (h_from : CalibratedAffineHom κ ι),
    IsValidJ6eCanonicalModelData Λ g M →
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ R →
    CalibratedAffineRecovers (opToCalibratedAffine O) M.g_can →
    IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from →
    h_from.base = id →
    ∃ ρ > 0, ρ ≤ M.ρ_can ∧
      CalibratedAffineRecovers (opToCalibratedAffine R) M.g_can ∧
      j6eCalPullbackAdm Λ (opToCalibratedAffine O) M.g_can M.hN_can ρ M.E_can M.φ_can M.ψ_can ∧
      j6eCalPullbackAdm Λ (opToCalibratedAffine R) M.g_can M.hN_can ρ M.E_can M.φ_can M.ψ_can

end ProjectiveTwistorEinsteinGerms.Cards

end
