module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- In the presence of the calibrated comparison back to the original object
over the identity, a finite refinement admits open chart restrictions retaining
every representative of the marked sky. On these restrictions the original
contact overlaps pull back into the supplied refinement overlaps. -/
def T_9_12_original_overlap_window_v1 : Prop :=
  ∀ {Lam : ℂ} {ι : Type} {m : ℕ}
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple (Fin m)}
    {r : Fin m → ι} {h_from : CalibratedAffineHom (Fin m) ι},
    IsIndependentOperatorObjectV2 Lam O →
    IsIndependentOperatorObjectV2 Lam R →
    IsOpFiniteRefinementV2 O R r →
    h_from.base = id →
    IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine O) h_from →
    ∃ W : Fin m → Set P9Pt,
      (∀ i, IsOpen (W i) ∧ W i ⊆ R.UY i) ∧
      (∀ a b z i, AtlasInChart R.OY (R.Q 0 a b z) i →
        atlasCoord R.phiY (R.Q 0 a b z) i ∈ W i) ∧
      (∀ i j, O.OY (r i) (r j) ∩ W i ∩ (O.phiY (r i) (r j)) ⁻¹' W j ⊆ R.OY i j)

end ProjectiveTwistorEinsteinGerms.Cards
end
