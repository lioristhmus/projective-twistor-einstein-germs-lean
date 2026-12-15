module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- In an actual chart the same local vertex unit and its adjoint give the
zero old logarithm on the diagonal. Its F.7 comparison unit is one. -/
def T_9_7_f7_actual_diagonal_comparison_v1 : Prop :=
  ∀ (N : ℕ) (U : Set F1PhasePt) (i : K5Chart) (V : F1JetSym N)
    (isFwd : K5Chart → K5Chart → Bool) (B : K5Chart → K5Chart → ℂ → F1ZSym)
    (Φ Ψ : K5Chart → K5Chart → ℂ → F1PhasePt → F1PhasePt),
    IsOpen U → f1IsConic U →
    f1JetIsUnitary N N U V →
    let Z : F1JetSym N := fun _ _ _ => 0
    let b := fun n d x p => ((n.factorial : ℂ))⁻¹ *
      iteratedDeriv n (fun a => f4OrientedGen isFwd h5K5RefOp B Φ Ψ i i a d x p) 0
    f1JetEqOn N U (f1JetExp N Z)
      (f1JetProd N N N V (f1JetExtend N (h5K5RefOp i i) (f1JetAdjoint N N V))) ∧
    f1JetEqOn N U (f4FiniteEquivUnit N (f4FiniteFundUnit N b) Z) (f1JetOne N)

end ProjectiveTwistorEinsteinGerms.Cards

end
