module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- H.3. On each smaller standard tube the realized vertex gives a phase
inverse and an operator inverse on the same physical image window.
The forward map also acts on symbols from the original chart. -/
def T_h_3_realized_inverse_v5 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (O : D → IndependentOperatorTuple ι) (i : ι) (a : H3JointVertexV5 (D × MPt)),
    H3VertexRealizesV5 O i a → ∀ p ∈ a.W,
    ∀ (V : Set H3ModQ) (r θ : ℝ), IsOpen V → V ⊆ a.V →
    0 < r → r ≤ a.z → 0 < θ → θ ≤ a.θ →
    ∃ (S : H1ChosenStraighteningPhaseInverseV1 V r θ (a.f p))
      (s : H1ChosenStraighteningOperatorInverseV1 S (a.up p)),
      S.inv = a.r p ∧ s.inv = a.down p ∧ S.U ⊆ a.old ∧ S.U ⊆ (O p.1).UOp i ∧
      f1IsSheafLocalOpMap ((O p.1).UOp i) (h3Tube V r θ) (a.up p) (a.f p)

end ProjectiveTwistorEinsteinGerms.Cards
end
