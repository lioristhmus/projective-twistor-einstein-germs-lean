module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_prescribed_stored_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_k5_reference_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter Metric
open scoped Topology BigOperators

/-- On a common nested triple window of the same normalized analytic
storage, the prescribed old edges have the actual normalized unitary
triple comparison. The three coordinate tests are obtained from the
actual phase cocycle on that window. -/
def T_9_7_old_operator_triple_on_stored_overlap_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k) (p : GenerationParam k)
    (N : ℕ) (i j l : K5Chart) (U V Z : Set F1PhasePt) (Bij Bjl Bil : F1JetSym N),
    let r := h5K5RefOp
    let R := h5TrialRefPhase
    let A := fun i j ε => f1ContactSymplect (storedPoint (B.Y p ε) i j) (B.Y p ε (.multiplier i j false))
    let Op := fun i j L => f1FiniteOverlapMap N (r i j) L 0
    let Test := fun (Q : F1JetSym N) (ε : ℂ) (q : F1PhasePt) =>
      ∑ n ∈ Finset.range (N+1), ε ^ n * f1Principal 0 (f1JetCoeff N n Q) q
    IsGenerationInput a → IsLaunchAnalyticNormalization P a W B → p ∈ B.nearby →
    IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
    IsOpen V → f1IsConic V → V ⊆ f1ConicSector →
    IsOpen Z → f1IsConic Z → Z ⊆ f1ConicSector →
    f1IsLocalOpMap V U (r i j) (fun f q => f (R i j q)) →
    f1IsLocalOpMap Z V (r j l) (fun f q => f (R j l q)) →
    f1IsLocalOpMap Z U (r i l) (fun f q => f (R i l q)) →
    f1IsLocalOpMap f1ConicSector Z (r l i) (fun f q => f (R l i q)) →
    (∀ q ∈ U, R i l q ∈ Z ∧ (i.1 ≠ j.1 ∨ j.1 ≠ l.1 ∨ i.1 ≠ l.1 → q.1 2 ≠ 0)) →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n Bij)) → f1JetInIdeal N U Bij →
    f1JetEqOn N U (f1JetAdjoint N 1 Bij) (f1JetNeg N Bij) →
    (∀ n ≤ N, f1ZIsAnalytic 1 V (f1JetCoeff N n Bjl)) → f1JetInIdeal N V Bjl →
    f1JetEqOn N V (f1JetAdjoint N 1 Bjl) (f1JetNeg N Bjl) →
    (∀ n ≤ N, f1ZIsAnalytic 1 U (f1JetCoeff N n Bil)) → f1JetInIdeal N U Bil →
    f1JetEqOn N U (f1JetAdjoint N 1 Bil) (f1JetNeg N Bil) →
    (∀ q ∈ U, A i j 0 q ∈ V ∧
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => A i j x.1 x.2) (0,q) ∧
      AnalyticAt ℂ (fun x : ℂ × F1PhasePt => A j l x.1 x.2) (0,A i j 0 q) ∧
      A i l 0 q ∈ Z ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall 0 B.Tc ∧
        f1PhaseToContact q ∈ (B.ray p ε).2.1 i j ∧ A i j ε q ∈ f1ConicSector ∧
        f1PhaseToContact (A i j ε q) ∈ (B.ray p ε).2.1 j l)) →
    (∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 V (f1JetCoeff N n Q)) → ∀ q ∈ U,
      f1JetPrincipal N 0 (Op i j Bij Q) q = jetTrunc N (fun ε => Test Q ε (A i j ε q))) →
    (∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 Z (f1JetCoeff N n Q)) → ∀ q ∈ V,
      f1JetPrincipal N 0 (Op j l Bjl Q) q = jetTrunc N (fun ε => Test Q ε (A j l ε q))) →
    (∀ Q : F1JetSym N, (∀ n ≤ N, f1ZIsAnalytic 0 Z (f1JetCoeff N n Q)) → ∀ q ∈ U,
      f1JetPrincipal N 0 (Op i l Bil Q) q = jetTrunc N (fun ε => Test Q ε (A i l ε q))) →
    let C := f1FiniteTripleUnit N (r i j) Bij Bjl Bil
    (∀ n ≤ N, f1ZIsAnalytic 0 U (f1JetCoeff N n C)) ∧
    f1JetIsNormalizedUnit N U C ∧ f1JetIsUnitary N 0 U C

end ProjectiveTwistorEinsteinGerms.Cards

end
