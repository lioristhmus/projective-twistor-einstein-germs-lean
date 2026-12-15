module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

/-- The same three finite analytic fundamental units give the triple
adjoint action when the direct and two-step paths of an analytic test
have been specialized to finite jets. A normalized order-zero
representative of the triple product gives that same adjoint action. -/
def T_9_7_analytic_triple_fundamental_action_v1 : Prop :=
  ∀ (N : ℕ) (U M : Set F1PhasePt) (r : F1ZSym → F1ZSym)
    (R : (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (A₁ A₂ A₃ P Q X Y C : F1JetSym N),
    let A₂' := f1JetExtend N r A₂
    let C_fund := f1JetProd N ((N : ℤ) + N) N (f1JetProd N N N A₁ A₂') (f1JetAdjoint N N A₃)
    IsOpen U → f1IsConic U → IsOpen M → f1IsConic M → f1IsLocalOpMap M U r R →
    (∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k A₁)) →
    (∀ k ≤ N, f1ZIsAnalytic N M (f1JetCoeff N k A₂)) →
    (∀ k ≤ N, f1ZIsAnalytic N U (f1JetCoeff N k A₃)) →
    f1JetIsUnitary N N U A₁ → f1JetIsUnitary N N M A₂ → f1JetIsUnitary N N U A₃ →
    (∀ k ≤ N, f1ZIsAnalytic 0 M (f1JetCoeff N k P)) →
    (∀ k ≤ N, f1ZIsAnalytic 0 M (f1JetCoeff N k Q)) →
    (∀ k ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N k Y)) →
    (∀ k ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N k C)) →
    f1JetEqOn N U C_fund C →
    f1JetEqOn N M (f1JetAd N N 0 A₂ (f1JetAdjoint N N A₂) P) Q →
    f1JetEqOn N U (f1JetAd N N 0 A₁ (f1JetAdjoint N N A₁) (f1JetExtend N r Q)) X →
    f1JetEqOn N U (f1JetAd N N 0 A₃ (f1JetAdjoint N N A₃) (f1JetExtend N r P)) Y →
    f1JetIsUnitary N 0 U C ∧
    f1JetEqOn N U X (f1JetAd N 0 0 C (f1JetAdjoint N 0 C) Y)

end ProjectiveTwistorEinsteinGerms.Cards

end
