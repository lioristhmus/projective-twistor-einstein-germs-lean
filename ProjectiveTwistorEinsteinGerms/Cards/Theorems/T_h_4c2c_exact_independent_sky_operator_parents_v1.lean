module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- Take one actual operator restriction on the finite closed-star balls of
the original marked sky. Its phase domains are exactly the conic lifts,
with the original operator and module tables restricted by the same labels.
An extra centered open reservation is allowed in each original chart. -/
def T_h_4c2c_exact_independent_sky_operator_parents_v1 : Prop :=
  ∀ (Lam : ℂ) (n : ℕ) (O : IndependentOperatorTuple (Fin n)) (V : Fin n → P9Pt → Set P9Pt),
    IsIndependentOperatorObjectV2 Lam O →
    (∀ i s t z, AtlasInChart O.OY (O.Q 0 s t z) i →
      let x := atlasCoord O.phiY (O.Q 0 s t z) i
      IsOpen (V i x) ∧ x ∈ V i x) →
    ∃ (m : ℕ) (ref : Fin m → Fin n) (center : Fin m → P9Pt) (rad : Fin m → ℝ),
      let U := fun a => Metric.ball (center a) (rad a)
      let B := fun a => Metric.closedBall (center a) (rad a)
      let lift := fun S : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ S}
      ∃ Q : H4C2cChosenRefinement Lam O ref U,
        let R := Q.object
        (∀ a, 0 < rad a ∧ B a ⊆ O.UY (ref a)) ∧
        (∀ a b, R.OY a b = {y ∈ O.OY (ref a) (ref b) |
          y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b}) ∧
        (∀ a, R.UOp a = lift (U a)) ∧
        (∀ a b, R.OOp a b = lift (R.OY a b)) ∧
        (∀ a b c, R.O3Op a b c = lift (R.OY a b ∩ R.OY a c)) ∧
        (∀ a b c d, R.O4Op a b c d = lift (R.OY a b ∩ R.OY a c ∩ R.OY a d)) ∧
        (∀ a b, R.cY a b = O.cY (ref a) (ref b) ∧ R.u1Shift a b = O.u1Shift (ref a) (ref b)) ∧
        (∀ a b, R.phiOp a b = O.phiOp (ref a) (ref b)) ∧
        (∀ a b c, R.COp a b c = O.COp (ref a) (ref b) (ref c)) ∧
        (∀ x a, R.modAct x a = O.modAct x (ref a)) ∧
        (∀ x a b, R.tauMod x a b = O.tauMod x (ref a) (ref b)) ∧
        ∀ a, ∃ (s t : Bool) (z : ℂ × ℂ), ∀ b, (R.OY a b).Nonempty →
          let p := O.Q 0 s t z
          AtlasInChart O.OY p (ref b) ∧ B b ⊆ V (ref b) (atlasCoord O.phiY p (ref b))

end ProjectiveTwistorEinsteinGerms.Cards

end
