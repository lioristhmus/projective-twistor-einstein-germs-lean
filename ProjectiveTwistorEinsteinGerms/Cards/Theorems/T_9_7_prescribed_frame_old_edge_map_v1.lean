module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The skew old generator reproduces the full conjugated raw operator,
on the original domains of its two frame changes and the fixed reference.
The result applies to arbitrary finite symbols in the order filtration. -/
def T_9_7_prescribed_frame_old_edge_map_v1 : Prop :=
  ∀ (N : ℕ) (U W : Set F1PhasePt) (r : F1ZSym → F1ZSym)
    (R : (F1PhasePt → ℂ) → F1PhasePt → ℂ) (Vi Vj Xi Xj B : F1JetSym N),
    IsOpen U → f1IsConic U → IsOpen W → f1IsConic W → f1IsLocalOpMap W U r R →
    (∀ k ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N k Xi)) → f1JetInIdeal N U Xi →
    f1JetEqOn N U (f1JetAdjoint N 1 Xi) (f1JetNeg N Xi) →
    (∀ k ≤ N, f1ZIsAnalytic 1 W (f1JetCoeff N k Xj)) → f1JetInIdeal N W Xj →
    f1JetEqOn N W (f1JetAdjoint N 1 Xj) (f1JetNeg N Xj) →
    (∀ k ≤ N, f1ZIsAnalytic 1 W (f1JetCoeff N k B)) → f1JetInIdeal N W B →
    f1JetEqOn N W (f1JetAdjoint N 1 B) (f1JetNeg N B) →
    f1JetEqOn N U (f1JetExp N Xi) Vi → f1JetEqOn N W (f1JetExp N Xj) Vj →
    ∃ Bold : F1JetSym N,
      (∀ k ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N k Bold)) ∧
      f1JetInIdeal N U Bold ∧ f1JetEqOn N U (f1JetAdjoint N 1 Bold) (f1JetNeg N Bold) ∧
      (f1JetEqOn N U (f1JetExp N Bold) (f1JetProd N N N Vi
        (f1JetExtend N r (f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetAdjoint N N Vj))))) ∧
      ∀ (m : ℤ) (Q : F1JetSym N), (∀ k ≤ N, f1ZIsAnalytic m W (f1JetCoeff N k Q)) →
        let Qj := f1JetAd N N m (f1JetAdjoint N N Vj) Vj Q
        let Qi := f1JetExtend N r
          (f1JetAd N N m (f1JetExp N (f1JetNeg N B)) (f1JetExp N B) Qj)
        f1JetEqOn N U (f1FiniteOverlapMap N r Bold m Q)
          (f1JetAd N N m Vi (f1JetAdjoint N N Vi) Qi)

end ProjectiveTwistorEinsteinGerms.Cards

end
