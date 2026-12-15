module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_root_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The actual fine and coarse degree-zero germs at a retained chart point
are identified by the same arrays on cofinal windows. A coarse representative
is evaluated on its intersection with the fine operator and module domains. -/
def T_h_1_refined_root_germ_v1 : Prop :=
  ∀ {ι κ : Type} [Fintype κ] (O : IndependentOperatorTuple ι)
    (R : IndependentOperatorTuple κ) (ref : κ → ι) (x : MPt) (a : κ)
    (p : (ℂ × ℂ) × ℂ),
    IsHoloAtlas 5 O.UY O.OY O.phiY →
    IsOpFiniteRefinementV2 O R ref → h4IsOpRefinementNear O R ref x →
    OpIsLocallyStandardModuleAtV2 R x →
    IsOpen (R.UOp a) → f1IsConic (R.UOp a) → p ∈ R.modDom x a →
    ∃ e : H1RootGermV1 R x a p ≃ H1RootGermV1 O x (ref a) p,
      (∀ v : H1RootGermRepV1 R x a p, ∃ lift : OpModDomLiftsInto O x (ref a) v.U v.W,
        e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, lift, v.at_point, v.rep⟩) ∧
      ∀ v : H1RootGermRepV1 O x (ref a) p,
        let U := v.U ∩ R.UOp a
        let W := v.W ∩ R.modDom x a
        ∃ (lift : OpModDomLiftsInto R x a U W) (hp : p ∈ W)
          (hv : opModIsAnalytic 0 W v.rep.val),
          e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, lift, hp, ⟨v.rep.val, hv⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
