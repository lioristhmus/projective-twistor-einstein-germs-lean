module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Repeated chart indices in the prescribed finite triple comparison
give the identity, using the diagonal exponential of zero and the
transported inverse unit of the same off-diagonal edge. -/
def T_9_7_old_triple_repeated_index_identities_v1 : Prop :=
  ∀ (N : ℕ) (U V : Set F1PhasePt) (r s : F1ZSym → F1ZSym)
    (R : (F1PhasePt → ℂ) → F1PhasePt → ℂ) (B : F1JetSym N),
    let Z : F1JetSym N := fun _ _ _ => 0
    let B_rev := f1JetNeg N (f1JetExtend N s B)
    IsOpen U → f1IsConic U → IsOpen V → f1IsConic V →
    f1IsLocalOpMap V U r R →
    (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (r (s P)) P) →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n B)) → f1JetInIdeal N U B →
    f1JetEqOn N U (f1JetAdjoint N 1 B) (f1JetNeg N B) →
    f1JetEqOn N V (f1JetExp N B_rev) (f1JetExtend N s (f1JetExp N (f1JetNeg N B))) →
    f1JetEqOn N U (f1FiniteTripleUnit N id Z B B) (f1JetOne N) ∧
    f1JetEqOn N U (f1FiniteTripleUnit N r B Z B) (f1JetOne N) ∧
    f1JetEqOn N U (f1FiniteTripleUnit N r B B_rev Z) (f1JetOne N)

end ProjectiveTwistorEinsteinGerms.Cards

end
