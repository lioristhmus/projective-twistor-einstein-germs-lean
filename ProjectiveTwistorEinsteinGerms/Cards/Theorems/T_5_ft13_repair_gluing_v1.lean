module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_zero_lift_defs_v1

/-!
# Section 5 Repair Gluing and Highest-Order Point Perturbation Laws (FT13)

Statement card (importing only `D_5_ft13_zero_lift_defs_v1`) bundling the paired-tube
gluing lemmas (`FT13RepairGluing1`) and the highest-order input/outer point evaluation
laws + `sec5RepairFromCochain_glues` (`FT13RepairGluing2`).
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

def T_5_ft13_repair_gluing_v1 : Prop :=
  -- Part 1: Gluing1 lemmas used downstream
  (∀ (N r : ℕ), r ≤ N → ∀ (c : ℕ → ℕ → ℂ),
    jetCoeff N (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (N + 1),
      algebraMap ℂ (JetAlgebra N) (c i j) * parameter N ^ (i + 1 + j)) r =
        hamiltonianLogSlice N r c) ∧
  (∀ (N : ℕ) (h : ℕ → P9Pt → ℂ) (f : P9Pt → JetAlgebra N) (z : P9Pt),
    ((generationLogAction N h)^[N + 1]) f z = 0) ∧
  (∀ (n : ℕ) (h h' : ℕ → P9Pt → ℂ) {U : Set P9Pt}, IsOpen U →
    (∀ w ∈ U, ∀ k ≤ n, h k w = h' k w) →
    ∀ (i j : K5Chart) (z : P9Pt), k5Transition i j z ∈ U → ∀ (d : Fin 5),
    restriction n (generationPointFromLog (n + 1) h i j z d) =
      generationPointFromLog n h' i j z d) ∧
  (∀ (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) (i j : K5Chart) (x : P9Pt) (r : ℕ), r ≤ n →
    (sec5RepairFromCochain n P C b).logCoeff i j r x = C.logCoeff i j r x) ∧
  (∀ (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ)
    (i j : K5Chart), P.independent i j → ∀ (x : P9Pt) {U : Set P9Pt},
    IsOpen U → k5Transition i j x ∈ U →
    DifferentiableAt ℂ (C.logCoeff i j (n + 1)) (k5Transition i j x) →
    DifferentiableAt ℂ (b i j) (k5Transition i j x) →
    C.point i j x = generationPointFromLog (n + 1) (C.logCoeff i j) i j x →
    let D := sec5RepairFromCochain n P C b
    D.point i j x = generationPointFromLog (n + 1) (D.logCoeff i j) i j x) ∧
  (∀ (δ R : ℝ) (i j : K5Chart), IsOpen (sec5TubeOverlap δ R i j)) ∧
  (∀ (N : ℕ) (D : GenerationStage N) (δ R : ℝ), 0 < δ → 1 < R →
    (∀ i j q, JetHolomorphicOn N (fun x => D.point i j x q) (sec5TubeOverlap δ R i j)) →
    (∀ i, ∀ x ∈ k5Tube δ R, ∀ q, D.point i i x q = algebraMap ℂ _ (x q)) →
    (∀ i j, ∀ x ∈ sec5TubeOverlap δ R i j,
      (fun q => residue N (D.point i j x q)) = k5Transition i j x) →
    (∀ i j k, ∀ x ∈ sec5TubeOverlap δ R i j, x ∈ sec5TubeOverlap δ R i k →
      k5Transition i j x ∈ sec5TubeOverlap δ R j k → ∀ q,
        generationPointComp N (D.point j k) (D.point i j) x q = D.point i k x q) →
    IsFiniteContactStage { D with chart := fun _ => k5Tube δ R, overlap := sec5TubeOverlap δ R }) ∧
  (∀ (N : ℕ) (a : JetAlgebra N), jetLift N a 0 = residue N a) ∧
  (∀ {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X] [Fintype κ]
    (N : ℕ) (D : X → κ → JetAlgebra N) {U : Set X}, IsOpen U →
    (∀ j, JetHolomorphicOn N (fun x => D x j) U) → ∀ (x : X), x ∈ U → ∀ (ε : ℂ),
    AnalyticAt ℂ (finiteProjectionPolynomial N D) (ε, x)) ∧
  -- Part 2: Gluing2 lemmas used downstream
  (∀ (N : ℕ) (c t : ℂ), jetLift N (algebraMap ℂ (JetAlgebra N) c) t = c) ∧
  (∀ (N : ℕ) (f : P9Pt → Fin 5 → JetAlgebra N) (z : P9Pt),
    stagePointJetEval N f (fun d => algebraMap ℂ (JetAlgebra N) (z d)) = f z) ∧
  (∀ (n : ℕ), Sec5HighestPointInputLaw n → Sec5HighestPointOuterLaw n →
    ∀ (P : GenerationPresentation) (C : GenerationStage (n + 1))
      (b : K5Chart → K5Chart → P9Pt → ℂ) (δ R : ℝ), 0 < δ → 1 < R →
    let S := sec5TubeOverlap δ R
    let D := sec5RepairFromCochain n P C b
    (∀ i j d, JetHolomorphicOn (n + 1) (fun x => C.point i j x d) (S i j)) →
    (∀ i, ∀ x ∈ k5Tube δ R, ∀ d, C.point i i x d = algebraMap ℂ _ (x d)) →
    (∀ i j, ∀ x ∈ S i j, stagePointJetBody (n + 1) (C.point i j x) = k5Transition i j x) →
    (∀ i j, ∀ x ∈ S i j, AnalyticAt ℂ (b i j) (k5Transition i j x)) →
    (∀ i j k x, x ∈ S i j → x ∈ S i k → k5Transition i j x ∈ S j k →
      let y := k5Transition i j x
      let z := k5Transition i k x
      b j k z + k5Multiplier j k y * b i j y - b i k z = sec5TrialTripleHamiltonian n C i j k z) →
    (∀ i j k, ∀ x ∈ S i j, x ∈ S i k → k5Transition i j x ∈ S j k →
      let z := k5Transition i k x
      let V := sec5TrialTripleDisplacement n C i j k x
      (∀ q, generationPointComp (n + 1) (C.point j k) (C.point i j) x q - C.point i k x q =
        V q • highestGenerator n) ∧
      V = -p81ContactVector (sec5TrialTripleHamiltonian n C i j k) z) →
    IsFiniteContactStage { D with chart := fun _ => k5Tube δ R, overlap := S }) ∧
  (∀ (N : ℕ) (Z : Fin 5 → JetAlgebra N),
    AnalyticAt ℂ (fun ε : ℂ => fun d => jetLift N (Z d) ε) 0) ∧
  (∀ (N : ℕ) {f g : ℂ → ℂ}, f =ᶠ[𝓝 0] g → jetTrunc N f = jetTrunc N g) ∧
  (∀ (N : ℕ) {f g : ℂ → ℂ}, AnalyticAt ℂ f 0 → AnalyticAt ℂ g 0 →
    jetTrunc N (fun ε => f ε - g ε) = jetTrunc N f - jetTrunc N g) ∧
  (∀ (n : ℕ), Sec5HighestPointInputLaw n) ∧
  (∀ (n : ℕ), Sec5HighestPointOuterLaw n) ∧
  (∀ (i j : K5Chart) (z : P9Pt), z ∈ k5Overlap i j → k5Multiplier i j z ≠ 0)

end ProjectiveTwistorEinsteinGerms.Cards
