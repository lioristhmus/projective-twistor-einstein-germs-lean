module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The corrected old overlap in a prescribed frame has a skew order-one
logarithm. Its exponential uses the specified two vertex changes and the
specified independent raw logarithm, transported by the fixed reference. -/
def T_9_7_prescribed_frame_old_edge_unit_v1 : Prop :=
  ∀ (N : ℕ) (U W : Set F1PhasePt) (r : F1ZSym → F1ZSym)
    (R : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)) (Xi Xj B : F1JetSym N),
    IsOpen U → f1IsConic U → IsOpen W → f1IsConic W → f1IsLocalOpMap W U r R →
    (∀ k ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N k Xi)) →
    f1JetInIdeal N U Xi → f1JetEqOn N U (f1JetAdjoint N 1 Xi) (f1JetNeg N Xi) →
    (∀ k ≤ N, f1ZIsAnalytic 1 W (f1JetCoeff N k Xj)) →
    f1JetInIdeal N W Xj → f1JetEqOn N W (f1JetAdjoint N 1 Xj) (f1JetNeg N Xj) →
    (∀ k ≤ N, f1ZIsAnalytic 1 W (f1JetCoeff N k B)) →
    f1JetInIdeal N W B → f1JetEqOn N W (f1JetAdjoint N 1 B) (f1JetNeg N B) →
    ∃ B_old : F1JetSym N,
      (∀ k ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N k B_old)) ∧
      f1JetInIdeal N U B_old ∧
      f1JetEqOn N U (f1JetAdjoint N 1 B_old) (f1JetNeg N B_old) ∧
      f1JetEqOn N U (f1JetExp N B_old)
        (f1JetProd N N N (f1JetExp N Xi)
          (f1JetExtend N r (f1JetProd N N N (f1JetExp N (f1JetNeg N B)) (f1JetExp N (f1JetNeg N Xj)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
