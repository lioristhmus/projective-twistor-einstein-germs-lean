module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set Filter
open scoped Topology BigOperators

/-- The reverse old edge uses the inverse of its prescribed finite unit,
transported by the same reverse reference. Both full quantum compositions
are identities, and its principal action is the actual analytic inverse
phase as a finite amplitude jet. The principal tests use inner open
windows inside the two domains of the full operator identities. -/
def T_9_7_old_edge_same_analytic_inverse_on_window_v1 : Prop :=
  ∀ (N : ℕ) (U V Utest Vtest : Set F1PhasePt) (r s : F1ZSym → F1ZSym)
    (R S : (F1PhasePt → ℂ) → F1PhasePt → ℂ) (B : F1JetSym N)
    (A Ainv : ℂ → F1PhasePt → F1PhasePt),
    let Binv := f1JetNeg N (f1JetExtend N s B)
    let old := f1FiniteOverlapMap N r B
    let rev := f1FiniteOverlapMap N s Binv
    let Test := fun (Q : F1JetSym N) (ε : ℂ) (v : F1PhasePt) =>
      ∑ n ∈ Finset.range (N+1), ε ^ n * f1Principal 0 (f1JetCoeff N n Q) v
    IsOpen U → f1IsConic U → IsOpen V → f1IsConic V →
    IsOpen Utest → Utest ⊆ U → Vtest ⊆ V →
    f1IsLocalOpMap V U r R → f1IsLocalOpMap U V s S →
    (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (r (s P)) P) →
    (∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (s (r P)) P) →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n B)) → f1JetInIdeal N U B →
    f1JetEqOn N U (f1JetAdjoint N 1 B) (f1JetNeg N B) →
    (∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 V (f1JetCoeff N n Q)) →
      ∀ v ∈ Utest, f1JetPrincipal N 0 (old 0 Q) v =
        jetTrunc N (fun ε => Test Q ε (A ε v))) →
    (∀ v ∈ Vtest, Ainv 0 v ∈ Utest ∧
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => Ainv x.1 x.2) (0,v) ∧
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => A x.1 x.2) (0,Ainv 0 v) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), A ε (Ainv ε v) = v)) →
    (∀ n ≤ N, f1ZIsAnalytic 1 V (f1JetCoeff N n Binv)) ∧ f1JetInIdeal N V Binv ∧
    f1JetEqOn N V (f1JetAdjoint N 1 Binv) (f1JetNeg N Binv) ∧
    f1JetEqOn N V (f1JetExp N Binv) (f1JetExtend N s (f1JetExp N (f1JetNeg N B))) ∧
    (∀ m Q, (∀ n ≤ N, f1ZIsAnalytic m U (f1JetCoeff N n Q)) →
      f1JetEqOn N U (old m (rev m Q)) Q) ∧
    (∀ m Q, (∀ n ≤ N, f1ZIsAnalytic m V (f1JetCoeff N n Q)) →
      f1JetEqOn N V (rev m (old m Q)) Q) ∧
    ∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n Q)) →
      ∀ v ∈ Vtest, f1JetPrincipal N 0 (rev 0 Q) v =
        jetTrunc N (fun ε => Test Q ε (Ainv ε v))

end ProjectiveTwistorEinsteinGerms.Cards

end
