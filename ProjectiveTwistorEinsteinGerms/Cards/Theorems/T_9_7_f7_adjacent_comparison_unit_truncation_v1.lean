module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The F.7 finite fundamental unit and its comparison with the old
inverse exponential commute with adjacent truncation. The generator
only needs to agree through amplitude degree N-1. -/
def T_9_7_f7_adjacent_comparison_unit_truncation_v1 : Prop :=
  ∀ (N : ℕ) (U : Set F1PhasePt) (b b' : ℕ → F1ZSym)
    (X : F1JetSym N) (X' : F1JetSym (N+1)),
    IsOpen U → f1IsConic U →
    (∀ k, f1ZIsAnalytic 1 U (b k)) →
    (∀ k < N, f1ZEqOn U (b' k) (b k)) →
    (∀ k ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N k X)) → f1JetInIdeal N U X →
    (∀ k ≤ N+1, f1ZIsAnalytic 1 U (f1JetCoeff (N+1) k X')) → f1JetInIdeal (N+1) U X' →
    f1JetEqOn N U (f1JetTrunc N X') X →
    f1JetEqOn N U (f1JetTrunc N (f4FiniteFundUnit (N+1) b')) (f4FiniteFundUnit N b) ∧
    f1JetEqOn N U
      (f1JetTrunc N (f1JetProd (N+1) (N+1 : ℕ) (N+1 : ℕ)
        (f4FiniteFundUnit (N+1) b') (f1JetExp (N+1) X')))
      (f1JetProd N N N (f4FiniteFundUnit N b) (f1JetExp N X))

end ProjectiveTwistorEinsteinGerms.Cards

end
