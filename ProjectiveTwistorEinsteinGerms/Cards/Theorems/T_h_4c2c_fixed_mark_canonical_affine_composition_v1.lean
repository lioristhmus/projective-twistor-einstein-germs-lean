module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

/-- The actual chartwise composition used by H.4 is a calibrated affine
comparison for arbitrary fixed-mark base germs and both analytic graph maps. -/
def T_h_4c2c_fixed_mark_canonical_affine_composition_v1 : Prop :=
  ∀ (Lam : ℂ) (ι κ μ : Type)
    (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ) (C₃ : CalibratedAffineTuple μ)
    (h₁₂ : CalibratedAffineHom ι κ) (h₂₃ : CalibratedAffineHom κ μ),
    IsCalibratedAffineObject Lam C₁ → IsCalibratedAffineObject Lam C₂ →
    IsCalibratedAffineObject Lam C₃ →
    IsCalibratedAffineComparison C₁ C₂ h₁₂ → IsCalibratedAffineComparison C₂ C₃ h₂₃ →
    IsCalibratedAffineComparison C₁ C₃ (h4CompAffHom C₂ h₁₂ h₂₃)

end ProjectiveTwistorEinsteinGerms.Cards

end
