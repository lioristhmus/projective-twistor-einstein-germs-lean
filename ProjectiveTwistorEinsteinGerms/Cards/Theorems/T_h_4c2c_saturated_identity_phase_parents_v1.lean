module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- On a conically saturated contact presentation the canonical
identity comparison reads the old contact transition. Whole identity
target domains and the tested double and triple domains keep the same
active contact labels, including the source labels. -/
def T_h_4c2c_saturated_identity_phase_parents_v1 : Prop :=
  ∀ {Lam : ℂ} {ι : Type} (O : IndependentOperatorTuple ι),
    IsIndependentOperatorObjectV2 Lam O →
    let lift := fun S : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ S}
    let h := idCalibratedAffineHom (opToCalibratedAffine O)
    let χ := fun b a => f1ContactSymplect (O.phiY b a) (O.cY b a)
    (∀ a b, O.OOp a b = lift (O.OY a b)) →
    (∀ a b c, O.O3Op a b c = lift (O.OY a b ∩ O.OY a c)) →
    (∀ a b c d, O.O4Op a b c d = lift (O.OY a b ∩ O.OY a c ∩ O.OY a d)) →
    (∀ a b, opCompDtgt O O h a b = O.OOp b a ∧
      Set.EqOn (opCompPhaseMap O h a b) (χ b a) (O.OOp b a)) ∧
    (∀ a a' b b', opCompDov O O h a a' b b' ⊆
      lift (O.OY b b' ∩ O.OY b a ∩ O.OY b a')) ∧
    (∀ a a' a'' b b' b'', opCompD3 O O h a a' a'' b b' b'' ⊆
      lift (O.OY b b' ∩ O.OY b b'' ∩ O.OY b a ∩ O.OY b a' ∩ O.OY b a'')) ∧
    (∀ i j k, O.O3Op i j k =
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY i j ∧
        O.phiY i j (f1PhaseToContact q) ∈ O.OY j k ∧ f1PhaseToContact q ∈ O.OY i k}) ∧
    ∀ i j k l, O.O4Op i j k l = {q ∈ O.O3Op i j k |
      q ∈ O.O3Op i k l ∧ q ∈ O.O3Op i j l ∧ χ i j q ∈ O.O3Op j k l}

end ProjectiveTwistorEinsteinGerms.Cards

end
