module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set
open scoped Topology

/-- At the fixed sky of a finite independently supplied operator atlas, choose
one actual finite refinement whose phase parents are the full conic lifts of
its contact chart and its double, triple and quadruple contact overlaps.
The chosen closed star keeps the requested contact neighborhoods and the
original operator, associator and module maps on these domains. -/
def T_h_4c2c_independent_sky_saturated_refinement_v1 : Prop :=
  ∀ (Lam : ℂ) (ι : Type) [Fintype ι] (O : IndependentOperatorTuple ι)
    (V : ι → P9Pt → Set P9Pt),
    IsIndependentOperatorObjectV2 Lam O →
    (∀ i a b z, AtlasInChart O.OY (O.Q 0 a b z) i →
      let x := atlasCoord O.phiY (O.Q 0 a b z) i
      IsOpen (V i x) ∧ x ∈ V i x) →
    ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n))
      (ref : Fin n → ι) (center : Fin n → P9Pt) (rad : Fin n → ℝ)
      (hTo : CalibratedAffineHom ι (Fin n)) (hFrom : CalibratedAffineHom (Fin n) ι),
      let C := opToCalibratedAffine O
      let D := opToCalibratedAffine R
      let lift := fun U : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ U}
      IsIndependentOperatorObjectV2 Lam R ∧ IsOpFiniteRefinementV2 O R ref ∧
      (∀ a : Fin n, 0 < rad a ∧ R.UY a = Metric.ball (center a) (rad a) ∧
        Metric.closedBall (center a) (rad a) ⊆ O.UY (ref a)) ∧
      hTo.base = id ∧ hFrom.base = id ∧
      IsCalibratedAffineComparison C D hTo ∧ IsCalibratedAffineComparison D C hFrom ∧
      CalibratedAffineComparisonGermEq C C (h4CompAffHom D hTo hFrom) (idCalibratedAffineHom C) ∧
      CalibratedAffineComparisonGermEq D D (h4CompAffHom C hFrom hTo) (idCalibratedAffineHom D) ∧
      (∀ a, R.UOp a = lift (R.UY a)) ∧
      (∀ a b, R.OOp a b = lift (R.OY a b)) ∧
      (∀ a b c, R.O3Op a b c = lift (R.OY a b ∩ R.OY a c)) ∧
      (∀ a b c d, R.O4Op a b c d = lift (R.OY a b ∩ R.OY a c ∩ R.OY a d)) ∧
      (∀ a b, R.phiOp a b = O.phiOp (ref a) (ref b)) ∧
      (∀ a b c, R.COp a b c = O.COp (ref a) (ref b) (ref c)) ∧
      (∀ x a, R.modAct x a = O.modAct x (ref a)) ∧
      (∀ x a b, R.tauMod x a b = O.tauMod x (ref a) (ref b)) ∧
      ∀ a : Fin n, ∃ (s t : Bool) (z : ℂ × ℂ),
        ∀ b, (R.OY a b).Nonempty →
          AtlasInChart O.OY (O.Q 0 s t z) (ref b) ∧
          Metric.closedBall (center b) (rad b) ⊆ V (ref b) (atlasCoord O.phiY (O.Q 0 s t z) (ref b))

end ProjectiveTwistorEinsteinGerms.Cards

end
