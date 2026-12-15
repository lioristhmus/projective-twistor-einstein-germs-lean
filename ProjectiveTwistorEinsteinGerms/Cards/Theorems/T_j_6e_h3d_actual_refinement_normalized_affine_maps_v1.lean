module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Build normalized affine inclusion maps on the same already designated
operator refinement, with the actual ambient transition coefficients and
affine shifts, rather than choosing a new operator presentation. -/
def T_j_6e_h3d_actual_refinement_normalized_affine_maps_v1 : Prop :=
  ∀ {Lam : ℂ} {ι : Type} {m : ℕ}
    (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple (Fin m)) (ref : Fin m → ι),
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam O' →
    IsOpFiniteRefinementV2 O O' ref →
    (∀ a b, O.OY (ref a) (ref b) ∩ O'.UY a ∩ (O.phiY (ref a) (ref b)) ⁻¹' O'.UY b ⊆ O'.OY a b) →
    ∃ (h_from : CalibratedAffineHom (Fin m) ι) (h_to : CalibratedAffineHom ι (Fin m)),
      h_from.base = id ∧ h_from.Vsrc = O'.UY ∧ h_from.f = (fun p => (ref p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O') (opToCalibratedAffine O) h_from ∧
      h_to.base = id ∧ h_to.Vtgt = O'.UY ∧ h_to.fInv = (fun p => (ref p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O) (opToCalibratedAffine O') h_to ∧
      (∀ i, h_to.Vsrc i = {y ∈ O.UY i | ∃ a : Fin m, y ∈ O.OY i (ref a) ∧ O.phiY i (ref a) y ∈ O'.UY a}) ∧
      (∀ a i y, h_from.unit a i y = O.cY (ref a) i y ∧
        h_from.shift a i y = O.u1Shift (ref a) i y) ∧
      (∀ i a y, h_to.unit i a y = O.cY i (ref a) y ∧
        h_to.shift i a y = O.u1Shift i (ref a) y)

end ProjectiveTwistorEinsteinGerms.Cards

end
