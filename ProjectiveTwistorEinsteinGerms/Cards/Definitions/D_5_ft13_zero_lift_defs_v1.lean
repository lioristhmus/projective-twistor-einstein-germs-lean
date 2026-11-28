module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_contact_log_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_scalar_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_finite_projection_polynomial
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_1_contact_section_push
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Definitions for Repair Gluing, Zero-Lift Stage Construction, and S-1 Contracts (FT13)

Pure definition card collecting:
* `sec5RepairFromCochain`, `sec5TubeOverlap`, `sec5TrialTripleDisplacement`,
  `sec5TrialTripleHamiltonian`, `Sec5HighestPointInputLaw`, `Sec5HighestPointOuterLaw`
  (reusing canonical `hamiltonianLogSlice`, `finiteProjectionPolynomial`, `stagePointJetBody`,
  and `stagePointJetEval`),
* `ft13ZeroLog`, `ft13ZeroInvPoint`, `ft13ZeroLift`,
* `FT13ZeroLiftCubicSpec`, `FT13ZeroLiftContactSpec`, and `FT13FirstLiftStage`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Set
open scoped Topology

/-! ## Repair gluing definitions -/

/-- Stage obtained from `C : GenerationStage (n + 1)` by shifting each chart transition at top
order by the contact vector field of `b i j` and subtracting `b i j` from the top independent
logarithm coefficient. -/
def sec5RepairFromCochain
    (n : ℕ) (P : GenerationPresentation) (C : GenerationStage (n + 1))
    (b : K5Chart → K5Chart → P9Pt → ℂ) : GenerationStage (n + 1) := by
  classical
  exact { C with
    point := fun i j x d => C.point i j x d +
      p81ContactVector (b i j) (k5Transition i j x) d • highestGenerator n
    logCoeff := fun i j k x =>
      if P.independent i j ∧ k = n + 1 then C.logCoeff i j k x - b i j x else C.logCoeff i j k x }

/-- Paired flat overlap tube `{x ∈ k5Tube δ R | x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube δ R}`. -/
def sec5TubeOverlap (δ R : ℝ) (i j : K5Chart) : Set P9Pt :=
  {x | x ∈ k5Tube δ R ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube δ R}

/-- Top-order triple displacement vector of `C : GenerationStage (n + 1)` at source point `x`. -/
def sec5TrialTripleDisplacement (n : ℕ) (C : GenerationStage (n + 1))
    (i j k : K5Chart) (x : P9Pt) : P9Pt :=
  fun d => jetCoeff (n + 1)
    (generationPointComp (n + 1) (C.point j k) (C.point i j) x d - C.point i k x d) (n + 1)

/-- Target-frame triple Hamiltonian `-k5Alpha y (sec5TrialTripleDisplacement ...)`. -/
def sec5TrialTripleHamiltonian (n : ℕ) (C : GenerationStage (n + 1))
    (i j k : K5Chart) (y : P9Pt) : ℂ :=
  -k5Alpha y (sec5TrialTripleDisplacement n C i j k (k5Transition k i y))

/-- Highest-order input perturbation law for `stagePointJetEval`. -/
def Sec5HighestPointInputLaw (n : ℕ) : Prop :=
  ∀ (f : P9Pt → Fin 5 → JetAlgebra (n + 1)) (U : Set P9Pt), IsOpen U →
    (∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U) →
    ∀ (Z W : Fin 5 → JetAlgebra (n + 1)) (v : P9Pt), stagePointJetBody (n + 1) Z ∈ U →
      (∀ d, Z d - W d = v d • highestGenerator n) → ∀ d,
        stagePointJetEval (n + 1) f Z d - stagePointJetEval (n + 1) f W d =
          fderiv ℂ (fun z => residue (n + 1) (f z d)) (stagePointJetBody (n + 1) Z) v •
            highestGenerator n

/-- Highest-order outer perturbation law for `stagePointJetEval`. -/
def Sec5HighestPointOuterLaw (n : ℕ) : Prop :=
  ∀ (f g : P9Pt → Fin 5 → JetAlgebra (n + 1)) (v : P9Pt → P9Pt) (U : Set P9Pt), IsOpen U →
    (∀ d, JetHolomorphicOn (n + 1) (fun z => f z d) U) →
    (∀ d, JetHolomorphicOn (n + 1) (fun z => g z d) U) →
    ∀ Z : Fin 5 → JetAlgebra (n + 1), stagePointJetBody (n + 1) Z ∈ U →
      (∀ z ∈ U, ∀ d, f z d - g z d = v z d • highestGenerator n) → ∀ d,
        AnalyticAt ℂ (fun z => v z d) (stagePointJetBody (n + 1) Z) →
        stagePointJetEval (n + 1) f Z d - stagePointJetEval (n + 1) g Z d =
          v (stagePointJetBody (n + 1) Z) d • highestGenerator n

/-! ## Zero-new-coefficient lift construction -/

/-- Zero-extended logarithm coefficients of `previous : GenerationStage N`. -/
def ft13ZeroLog {N : ℕ} (previous : GenerationStage N) (i j : K5Chart) (t : ℕ) : P9Pt → ℂ :=
  if t ≤ N then previous.logCoeff i j t else 0

/-- Corrected inverse point map on non-independent edges for the zero-new-coefficient lift. -/
def ft13ZeroInvPoint {N : ℕ} (previous : GenerationStage N) (i j : K5Chart)
    (w : P9Pt) (q : Fin 5) : JetAlgebra (N + 1) :=
  let F := generationPointFromLog (N + 1) (ft13ZeroLog previous j i) j i
  let G₀ : P9Pt → Fin 5 → JetAlgebra (N + 1) := fun y d => jetCoeffLift N (previous.point i j y d)
  let r : P9Pt → Fin 5 → ℂ := fun z d =>
    jetCoeff (N + 1) (generationPointComp (N + 1) G₀ F z d - algebraMap ℂ _ (z d)) (N + 1)
  G₀ w q - r (k5Transition i j w) q • highestGenerator N

/-- The zero-new-coefficient lift `GenerationStage (N + 1)` built from `previous : GenerationStage N`. -/
def ft13ZeroLift {N : ℕ} (P : GenerationPresentation) (previous : GenerationStage N) :
    GenerationStage (N + 1) := by
  classical
  exact {
    chart := previous.chart
    overlap := previous.overlap
    logCoeff := ft13ZeroLog previous
    point := fun i j =>
      if i = j then fun z q => algebraMap ℂ (JetAlgebra (N + 1)) (z q)
      else if P.independent i j then
        generationPointFromLog (N + 1) (ft13ZeroLog previous i j) i j
      else ft13ZeroInvPoint previous i j
    graph := fun i x d => jetCoeffLift N (previous.graph i x d)
    trialCauchy := fun i z q => jetCoeffLift N (previous.cauchy i z q)
    density := fun x => jetCoeffLift N (previous.density x)
    cauchy := fun i z q => jetCoeffLift N (previous.cauchy i z q)
    trialDefect := fun _ _ _ _ => 0
    trialSchouten := fun m => previous.trialSchouten m
    opticalClass := fun m => previous.opticalClass m
    trialRecord := fun m => previous.trialRecord m
    scalarBeforeConstantCorrection := 0
    densityBeforeConstantCorrection := fun x => jetCoeffLift N (previous.density x) }

/-! ## S-1 zero-lift contracts and first-lift interface -/

/-- Contract for cubic gauge and holomorphicity of the zero-lift triple Hamiltonian. -/
def FT13ZeroLiftCubicSpec : Prop :=
  ∀ {N : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
  ∀ {previous : GenerationStage N}, IsFiniteContactStage previous →
  (∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
    previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q) →
  (∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i)) →
  ∀ {δ R : ℝ}, (∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j) →
  ∀ i j k : K5Chart,
    let U := ft13ZeroLift P previous
    let S := sec5TubeOverlap δ R
    let W := S k i ∩ S k j ∩ (k5Transition k i) ⁻¹' (S i j)
    sec5TrialTripleHamiltonian N U i j k ∈ k5CubicGauge W ∧
    DifferentiableOn ℂ (sec5TrialTripleHamiltonian N U i j k) W

/-- Contract for the Hamiltonian contact-vector representation of the zero-lift triple displacement. -/
def FT13ZeroLiftContactSpec : Prop :=
  ∀ {N : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
  ∀ {previous : GenerationStage N}, IsFiniteContactStage previous →
  (∀ i j, P.independent i j → ∀ z ∈ previous.overlap i j, ∀ q,
    previous.point i j z q = generationPointFromLog N (previous.logCoeff i j) i j z q) →
  (∀ i j n, previous.logCoeff i j n ∈ k5CubicGauge (previous.overlap j i)) →
  ∀ {δ R : ℝ}, (∀ i j, sec5TubeOverlap δ R i j ⊆ previous.overlap i j) →
  ∀ (i j k : K5Chart) {x : P9Pt},
    x ∈ sec5TubeOverlap δ R i j → x ∈ sec5TubeOverlap δ R i k →
    k5Transition i j x ∈ sec5TubeOverlap δ R j k →
    let U := ft13ZeroLift P previous
    sec5TrialTripleDisplacement N U i j k x =
      -p81ContactVector (sec5TrialTripleHamiltonian N U i j k) (k5Transition i k x)

/-- Output interface of the `N = 0` unrepaired first lift. -/
def FT13FirstLiftStage (P : GenerationPresentation) (a : OriginalInputRep)
    (C₀ : GenerationStage 0) : Prop :=
  ∃ C : GenerationStage 1,
    IsFiniteContactStage C ∧
    IsUnrepairedSourceLift P a C₀ C C ∧
    C.trialDefect = 0 ∧
    ∀ i j n, C.logCoeff i j n ∈ k5CubicGauge (C.overlap j i)

end ProjectiveTwistorEinsteinGerms.Cards

end
