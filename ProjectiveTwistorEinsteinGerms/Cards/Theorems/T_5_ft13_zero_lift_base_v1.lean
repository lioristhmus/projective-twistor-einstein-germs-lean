module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_zero_lift_defs_v1

/-!
# Zero-New-Coefficient Lift Basic Properties and K5 2-Cocycle Law (FT13)

Statement card bundling the tube extraction, body/holomorphicity laws for
`generationPointFromLog` and `generationPointComp`, the zero-lift structural
properties `ft13_zeroLift_props`, and the K5 2-cocycle law `ft13_zeroLift_cocycle`
(`FT13ZeroLiftBase`).
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

def T_5_ft13_zero_lift_base_v1 : Prop :=
  (∀ {N : ℕ} {C : GenerationStage N}, IsFiniteContactStage C →
    ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
      (∀ i, k5Tube δ R ⊆ C.chart i) ∧
      (∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j)) ∧
  (∀ (M : ℕ) (f g : P9Pt → Fin 5 → JetAlgebra M) (z : P9Pt),
    stagePointJetBody M (generationPointComp M f g z) =
      stagePointJetBody M (f (stagePointJetBody M (g z)))) ∧
  (∀ (M : ℕ) (h : ℕ → P9Pt → ℂ) (i j : K5Chart) (z : P9Pt),
    stagePointJetBody M (generationPointFromLog M h i j z) = k5Transition i j z) ∧
  (∀ {N : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
    ∀ {C : GenerationStage N}, IsFiniteContactStage C →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog N (C.logCoeff i j) i j z q) →
    ∀ {δ R : ℝ}, (∀ i j, sec5TubeOverlap δ R i j ⊆ C.overlap i j) →
    ∀ (i j : K5Chart) {z : P9Pt}, z ∈ sec5TubeOverlap δ R i j →
    stagePointJetBody N (C.point i j z) = k5Transition i j z) ∧
  (∀ {i j : K5Chart} (M : ℕ) (h : ℕ → P9Pt → ℂ) {U V : Set P9Pt},
    IsOpen V → U ⊆ k5Overlap i j → MapsTo (k5Transition i j) U V →
    (∀ k, 1 ≤ k → k ≤ M → DifferentiableOn ℂ (h k) V) → ∀ (q : Fin 5),
    JetHolomorphicOn M (fun z => generationPointFromLog M h i j z q) U) ∧
  (∀ (M : ℕ) (f g : P9Pt → Fin 5 → JetAlgebra M) {U V : Set P9Pt},
    IsOpen U → IsOpen V →
    (∀ d, JetHolomorphicOn M (fun z => g z d) U) →
    (∀ d, JetHolomorphicOn M (fun w => f w d) V) →
    (∀ z ∈ U, stagePointJetBody M (g z) ∈ V) → ∀ (q : Fin 5),
    JetHolomorphicOn M (fun z => generationPointComp M f g z q) U) ∧
  (∀ {N : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
    ∀ {previous : GenerationStage N}, IsFiniteContactStage previous →
    (∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q) →
    (∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i)) →
    ∀ {δ R : ℝ}, (∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j) →
    let U := ft13ZeroLift P previous
    let S := sec5TubeOverlap δ R
    (∀ i j q, JetHolomorphicOn (N + 1) (fun z => U.point i j z q) (S i j)) ∧
    (∀ i j, ∀ z ∈ S i j, ∀ q, restriction N (U.point i j z q) = previous.point i j z q) ∧
    (∀ i j, ∀ z ∈ S i j, stagePointJetBody (N + 1) (U.point i j z) = k5Transition i j z) ∧
    (∀ i j, ∀ z ∈ S i j, ∀ q,
      generationPointComp (N + 1) (U.point j i) (U.point i j) z q = algebraMap ℂ _ (z q)) ∧
    (∀ i j, P.independent i j → ∀ z ∈ S i j, ∀ q,
      U.point i j z q = generationPointFromLog (N + 1) (U.logCoeff i j) i j z q) ∧
    (∀ i j k, ∀ x ∈ S i j, x ∈ S i k → k5Transition i j x ∈ S j k → ∀ q,
      generationPointComp (N + 1) (U.point j k) (U.point i j) x q - U.point i k x q =
        sec5TrialTripleDisplacement N U i j k x q • highestGenerator N)) ∧
  (∀ {N : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
    ∀ {previous : GenerationStage N}, IsFiniteContactStage previous →
    (∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
      previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q) →
    (∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i)) →
    ∀ {δ R : ℝ}, (∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j) →
    ∀ (i j k l : K5Chart) {x : P9Pt},
    x ∈ sec5TubeOverlap δ R i j → x ∈ sec5TubeOverlap δ R i k →
    x ∈ sec5TubeOverlap δ R i l →
    k5Transition i j x ∈ sec5TubeOverlap δ R j k →
    k5Transition i j x ∈ sec5TubeOverlap δ R j l →
    k5Transition i k x ∈ sec5TubeOverlap δ R k l →
    let U := ft13ZeroLift P previous
    let D := sec5TrialTripleHamiltonian N U
    D j k l (k5Transition i l x) - D i k l (k5Transition i l x) +
      D i j l (k5Transition i l x) -
      k5Multiplier k l (k5Transition i k x) * D i j k (k5Transition i k x) = 0)

end ProjectiveTwistorEinsteinGerms.Cards
