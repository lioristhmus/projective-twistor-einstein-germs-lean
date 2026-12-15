module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The normalized old triple unit is the original three-edge product.
The two-edge path and the direct edge supply the degree-zero coordinate
tests on the same reference triple cone. -/
def T_9_7_old_triple_normalized_from_tests_v1 : Prop :=
  ∀ (N : ℕ) (U W : Set F1PhasePt) (r : F1ZSym → F1ZSym)
    (R : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (Bij Bjk Bik : F1JetSym N),
    let U₂ := f1JetProd N N N (f1JetExp N Bij) (f1JetExtend N r (f1JetExp N Bjk))
    let C := f1FiniteTripleUnit N r Bij Bjk Bik
    IsOpen U → f1IsConic U → IsOpen W → f1IsConic W → f1IsLocalOpMap W U r R →
    (∀ k ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N k Bij)) →
    f1JetInIdeal N U Bij → f1JetEqOn N U (f1JetAdjoint N 1 Bij) (f1JetNeg N Bij) →
    (∀ k ≤ N, f1ZIsAnalytic 1 W (f1JetCoeff N k Bjk)) →
    f1JetInIdeal N W Bjk → f1JetEqOn N W (f1JetAdjoint N 1 Bjk) (f1JetNeg N Bjk) →
    (∀ k ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N k Bik)) →
    f1JetInIdeal N U Bik → f1JetEqOn N U (f1JetAdjoint N 1 Bik) (f1JetNeg N Bik) →
    (∀ s : Fin 3, ∀ q ∈ U,
      let Y := f1JetOfCoeffs N fun k => if k = 0 then f1ZCoordY s else f1ZZero
      f1JetPrincipal N 0 (f1JetAd N N 0 U₂ (f1JetAdjoint N N U₂) Y) q =
        f1JetPrincipal N 0
          (f1JetAd N N 0 (f1JetExp N Bik) (f1JetExp N (f1JetNeg N Bik)) Y) q) →
    (∀ k ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N k C)) ∧
    f1JetIsNormalizedUnit N U C ∧ f1JetIsUnitary N 0 U C

end ProjectiveTwistorEinsteinGerms.Cards

end
