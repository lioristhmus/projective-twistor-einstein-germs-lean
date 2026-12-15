module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Amplitude
open scoped Topology BigOperators

/-- The exact four-factor F.7 change of a normalized old triple unit
has order zero and principal symbol one on the same triple cone. -/
def T_9_7_finite_triple_change_normalization_v1 : Prop :=
  ∀ (N : ℕ) (U M : Set F1PhasePt) (r : F1ZSym → F1ZSym) (R : F1PhasePt → F1PhasePt)
    (B W₁ W₂ W₃ C_old : F1JetSym N),
    IsOpen U → f1IsConic U →
    MapsTo R U M → f1IsLocalOpMap M U r (fun f v => f (R v)) →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n B)) → f1JetInIdeal N U B →
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n W₁)) →
    (∀ n ≤ N, f1ZIsAnalytic 0 M (f1JetCoeff N n W₂)) →
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n W₃)) →
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n C_old)) →
    f1JetIsNormalizedUnit N U W₁ → f1JetIsNormalizedUnit N M W₂ →
    f1JetIsNormalizedUnit N U W₃ → f1JetIsNormalizedUnit N U C_old →
    let R_N := f4FiniteTripleChange N (f1FiniteOverlapMap N r B 0) W₁ W₂ W₃ C_old
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n R_N)) ∧
    f1JetIsNormalizedUnit N U R_N

end ProjectiveTwistorEinsteinGerms.Cards

end
