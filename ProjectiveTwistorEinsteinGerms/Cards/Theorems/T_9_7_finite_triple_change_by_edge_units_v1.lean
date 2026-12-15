module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Amplitude
open scoped BigOperators

/-- Exact re-expression of the finite triple of fundamental units in the old
overlap operators and the three F.7 comparison units. The target is the
same common overlap on which the fixed reference transports the middle edge. -/
def T_9_7_finite_triple_change_by_edge_units_v1 : Prop :=
  ∀ (N : ℕ) (U M : Set F1PhasePt)
    (r : F1ZSym → F1ZSym) (R₀ : (F1PhasePt → ℂ) → F1PhasePt → ℂ)
    (B₁ B₂ B₃ : F1JetSym N) (b₁ b₂ b₃ : ℕ → F1ZSym),
    let A₁ := f4FiniteFundUnit N b₁
    let A₂ := f4FiniteFundUnit N b₂
    let A₃ := f4FiniteFundUnit N b₃
    IsOpen U → f1IsConic U → IsOpen M → f1IsConic M →
    f1IsLocalOpMap M U r R₀ →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n B₁)) → f1JetInIdeal N U B₁ →
    (∀ n ≤ N, f1ZIsAnalytic 1 M (f1JetCoeff N n B₂)) → f1JetInIdeal N M B₂ →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n B₃)) → f1JetInIdeal N U B₃ →
    (∀ n, f1ZIsAnalytic 1 U (b₁ n)) → (∀ n, f1ZIsAnalytic 1 M (b₂ n)) →
    (∀ n, f1ZIsAnalytic 1 U (b₃ n)) →
    let W₁ := f4FiniteEquivUnit N A₁ B₁
    let W₂ := f4FiniteEquivUnit N A₂ B₂
    let W₃ := f4FiniteEquivUnit N A₃ B₃
    let old := f1FiniteOverlapMap N r B₁
    let C_old := f1FiniteTripleUnit N r B₁ B₂ B₃
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n C_old)) →
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n W₁)) →
    (∀ n ≤ N, f1ZIsAnalytic 0 M (f1JetCoeff N n W₂)) →
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n W₃)) →
    f1JetEqOn N U (f1JetProd N 0 N W₁ (f1JetExp N B₁)) A₁ →
    f1JetEqOn N M (f1JetProd N 0 N W₂ (f1JetExp N B₂)) A₂ →
    f1JetEqOn N U (f1JetProd N N 0 (f1JetExp N (f1JetNeg N B₃)) (f1JetAdjoint N 0 W₃))
      (f1JetAdjoint N N A₃) →
    f1JetEqOn N U
      (f4FiniteTripleChange N (old 0) W₁ W₂ W₃ C_old)
      (f1JetProd N ((N : ℤ) + N) N
        (f1JetProd N N N A₁ (f1JetExtend N r A₂)) (f1JetAdjoint N N A₃))

end ProjectiveTwistorEinsteinGerms.Cards

end
