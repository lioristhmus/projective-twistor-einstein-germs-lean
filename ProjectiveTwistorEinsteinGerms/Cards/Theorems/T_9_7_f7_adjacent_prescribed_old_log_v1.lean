module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Compatible finite vertex units and raw logs yield compatible old
prescribed-frame logarithms, including their true opposites. -/
def T_9_7_f7_adjacent_prescribed_old_log_v1 : Prop :=
  ∀ (N : ℕ) (U M : Set F1PhasePt) (r : F1ZSym → F1ZSym)
    (R : (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (P Q B X : F1JetSym N) (P' Q' B' X' : F1JetSym (N+1)),
    IsOpen U → f1IsConic U → IsOpen M → f1IsConic M → f1IsLocalOpMap M U r R →
    (∀ n ≤ N, f1ZIsAnalytic (n : ℤ) U (f1JetCoeff N n P)) →
    (∀ n ≤ N, f1ZIsAnalytic (n : ℤ) M (f1JetCoeff N n Q)) →
    (∀ n ≤ N, f1ZIsAnalytic 1 M (f1JetCoeff N n B)) → f1JetInIdeal N M B →
    (∀ n ≤ N+1, f1ZIsAnalytic 1 M (f1JetCoeff (N+1) n B')) → f1JetInIdeal (N+1) M B' →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n X)) → f1JetInIdeal N U X →
    (∀ n ≤ N+1, f1ZIsAnalytic 1 U (f1JetCoeff (N+1) n X')) → f1JetInIdeal (N+1) U X' →
    f1JetEqOn N U (f1JetTrunc N P') P → f1JetEqOn N M (f1JetTrunc N Q') Q →
    f1JetEqOn N M (f1JetTrunc N B') B →
    f1JetEqOn N U (f1JetExp N X) (f1JetProd N N N P (f1JetExtend N r (f1JetProd N N N (f1JetExp N B) Q))) →
    f1JetEqOn (N+1) U (f1JetExp (N+1) X')
      (f1JetProd (N+1) (N+1 : ℕ) (N+1 : ℕ) P'
        (f1JetExtend (N+1) r (f1JetProd (N+1) (N+1 : ℕ) (N+1 : ℕ) (f1JetExp (N+1) B') Q'))) →
    f1JetEqOn N U (f1JetTrunc N X') X ∧
    ∀ (s : F1ZSym → F1ZSym) (S : (F1PhasePt → ℂ) → F1PhasePt → ℂ),
      f1IsLocalOpMap U M s S →
      f1JetEqOn N M (f1JetTrunc N (f1JetNeg (N+1) (f1JetExtend (N+1) s X')))
        (f1JetNeg N (f1JetExtend N s X))

end ProjectiveTwistorEinsteinGerms.Cards

end
