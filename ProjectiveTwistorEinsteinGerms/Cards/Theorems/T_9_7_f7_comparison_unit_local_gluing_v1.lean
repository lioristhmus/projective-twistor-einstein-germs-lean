module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

/-- The finite F.7 comparison unit restricts compatibly when the chosen
old logarithms exponentiate to the same prescribed-frame unit. The
same holds for the opposite edge when both old choices are transported
by the fixed inverse reference on their common overlap. -/
def T_9_7_f7_comparison_unit_local_gluing_v1 : Prop :=
  ∀ (N : ℕ) (U : Set F1PhasePt) (X₁ X₂ A : F1JetSym N),
    IsOpen U → f1IsConic U →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X₁)) → f1JetInIdeal N U X₁ →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X₂)) → f1JetInIdeal N U X₂ →
    f1JetEqOn N U (f1JetExp N X₁) (f1JetExp N X₂) →
    f1JetEqOn N U (f4FiniteEquivUnit N A X₁) (f4FiniteEquivUnit N A X₂) ∧
    ∀ (V : Set F1PhasePt) (r : F1ZSym → F1ZSym)
      (R : (F1PhasePt → ℂ) → F1PhasePt → ℂ) (A' : F1JetSym N),
      IsOpen V → f1IsLocalOpMap U V r R →
      f1JetEqOn N V (f4FiniteEquivUnit N A' (f1JetNeg N (f1JetExtend N r X₁)))
        (f4FiniteEquivUnit N A' (f1JetNeg N (f1JetExtend N r X₂)))

end ProjectiveTwistorEinsteinGerms.Cards

end
