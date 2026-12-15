module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_operator_domain_v2

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- H.4 and J.6–J.7, used in Theorem 9.12. Lorentz conjugation carries a finite
restriction of independent operator presentations to the restriction with the
same index map, including the module action and overlap maps near the mark. -/
def T_9_12_conjugate_operator_refinement_v1 : Prop :=
  ∀ {Λ : ℂ} {ι κ : Type} [Fintype κ]
    (O : IndependentOperatorTuple ι) (R : IndependentOperatorTuple κ) (ref : κ → ι),
    IsIndependentOperatorObjectV2 Λ O → IsIndependentOperatorObjectV2 Λ R →
    IsOpFiniteRefinementV2 O R ref →
    IsOpFiniteRefinementV2 (conjOpTuple O) (conjOpTuple R) ref

end ProjectiveTwistorEinsteinGerms.Cards
end
