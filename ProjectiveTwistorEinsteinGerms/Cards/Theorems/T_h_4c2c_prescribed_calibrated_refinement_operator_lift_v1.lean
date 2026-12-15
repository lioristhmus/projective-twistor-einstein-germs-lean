module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- Lift a prescribed calibrated refinement of an independent operator object.
The same calibrated charts, changes of charts and marked sky are retained.
On this chosen lift the four phase parents and the pulled-back operator and
module maps have their exact definitions. -/
def T_h_4c2c_prescribed_calibrated_refinement_operator_lift_v1 : Prop :=
  ∀ {Lam : ℂ} {ι κ : Type} [Fintype κ] (O : IndependentOperatorTuple ι)
    (C : CalibratedAffineTuple κ) (ref : κ → ι) (W : Set MPt),
    IsIndependentOperatorObjectV2 Lam O →
    IsCalibratedAffineObject Lam C →
    h4IsCalibratedAffineFiniteRefinement (opToCalibratedAffine O) C ref →
    W ∈ 𝓝 (0 : MPt) → IsOpen W →
    (∀ x ∈ W, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ a : κ,
      let τ := O.modPatch (ref a)
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart C.O (C.Q x τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) a) →
    ∃ R : IndependentOperatorTuple κ,
      opToCalibratedAffine R = C ∧
      IsIndependentOperatorObjectV2 Lam R ∧ IsOpFiniteRefinementV2 O R ref ∧
      (∀ a, R.UOp a = {q ∈ O.UOp (ref a) | f1PhaseToContact q ∈ C.U a}) ∧
      (∀ a b, R.OOp a b = {q ∈ O.OOp (ref a) (ref b) | f1PhaseToContact q ∈ C.O a b}) ∧
      (∀ a b c, R.O3Op a b c = {q ∈ O.O3Op (ref a) (ref b) (ref c) |
        q ∈ R.OOp a b ∧ f1ContactSymplect (C.phi a b) (C.c a b) q ∈ R.OOp b c ∧
        q ∈ R.OOp a c}) ∧
      (∀ a b c d, R.O4Op a b c d = {q ∈ O.O4Op (ref a) (ref b) (ref c) (ref d) |
        q ∈ R.O3Op a b c ∧ q ∈ R.O3Op a c d ∧ q ∈ R.O3Op a b d ∧
        f1ContactSymplect (C.phi a b) (C.c a b) q ∈ R.O3Op b c d}) ∧
      (∀ a b, R.phiOp a b = O.phiOp (ref a) (ref b)) ∧
      (∀ a b c, R.COp a b c = O.COp (ref a) (ref b) (ref c)) ∧
      (∀ x a, R.modDom x a = {pt | pt.2 ≠ 0 ∧
        AtlasInChart C.O (C.Q x (O.modPatch (ref a)).1 (O.modPatch (ref a)).2 pt.1) a}) ∧
      (∀ x a, R.modAct x a = O.modAct x (ref a)) ∧
      (∀ x a b, R.tauMod x a b = O.tauMod x (ref a) (ref b))

end ProjectiveTwistorEinsteinGerms.Cards

end
