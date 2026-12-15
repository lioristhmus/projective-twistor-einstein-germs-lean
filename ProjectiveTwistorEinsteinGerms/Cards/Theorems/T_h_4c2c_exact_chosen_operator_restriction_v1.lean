module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- Select the actual operator restriction on the specified open subcharts.
The chart maps and the exact contact and phase overlaps belong to this
same chosen refinement, along with the reindexed operator and module maps. -/
def T_h_4c2c_exact_chosen_operator_restriction_v1 : Prop :=
  ∀ (Lam : ℂ) (ι : Type) (n : ℕ) (O : IndependentOperatorTuple ι)
    (ref : Fin n → ι) (U : Fin n → Set P9Pt),
    IsIndependentOperatorObjectV2 Lam O → (∀ a, IsOpen (U a)) →
    (∀ a, U a ⊆ O.UY (ref a)) → h4c2c_chartsCoverSky O 0 ref U →
    ∃ Q : H4C2cChosenRefinement Lam O ref U,
      let R := Q.object
      (∀ a b, R.OY a b = {y ∈ O.OY (ref a) (ref b) | y ∈ U a ∧ O.phiY (ref a) (ref b) y ∈ U b}) ∧
      (∀ a b, R.OOp a b = {q ∈ O.OOp (ref a) (ref b) | f1PhaseToContact q ∈ R.OY a b}) ∧
      (∀ a b c, R.O3Op a b c = {q ∈ O.O3Op (ref a) (ref b) (ref c) |
        q ∈ R.OOp a b ∧ f1ContactSymplect (R.phiY a b) (R.cY a b) q ∈ R.OOp b c ∧
        q ∈ R.OOp a c}) ∧
      (∀ a b c d, R.O4Op a b c d = {q ∈ O.O4Op (ref a) (ref b) (ref c) (ref d) |
        q ∈ R.O3Op a b c ∧ q ∈ R.O3Op a c d ∧ q ∈ R.O3Op a b d ∧
        f1ContactSymplect (R.phiY a b) (R.cY a b) q ∈ R.O3Op b c d}) ∧
      (∀ a b, R.cY a b = O.cY (ref a) (ref b) ∧ R.u1Shift a b = O.u1Shift (ref a) (ref b)) ∧
      (∀ a b, R.phiOp a b = O.phiOp (ref a) (ref b)) ∧
      (∀ a b c, R.COp a b c = O.COp (ref a) (ref b) (ref c)) ∧
      (∀ x a, R.modAct x a = O.modAct x (ref a)) ∧
      (∀ x a b, R.tauMod x a b = O.tauMod x (ref a) (ref b))

end ProjectiveTwistorEinsteinGerms.Cards

end
