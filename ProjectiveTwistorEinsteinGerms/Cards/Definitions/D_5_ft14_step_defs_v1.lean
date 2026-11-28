module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_readout_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_launch_analytic_transcript_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_affine_operator

/-!
# Premise 1 Step-Assembly, Contracts, and Tractor Bundle Definitions (Section 5, v1)

Pure definitions for the §5 transcript step assembly, Moser-normalized stage invariant,
step-part contracts (`FT14StepS1Supply`, `FT14StepMoserGraphSupply`, `FT14StepS4Supply`,
`FT14StepS5Supply`, `FT14StepS6MetricSupply`), canonical readout predicate, and algebraic
tractor bundle. Definitions only; zero proof terms.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter
open scoped Topology BigOperators Classical

/-! ## Paired tube overlap and supplementary clauses of a §5 execution transcript -/

/-- The paired tube overlap: both reference points lie in `k5Tube δ R`. -/
def supplementTubeOverlap (δ R : ℝ) (i j : K5Chart) : Set P9Pt :=
  {x | x ∈ k5Tube δ R ∧ x ∈ k5Overlap i j ∧ k5Transition i j x ∈ k5Tube δ R}

/-- The supplementary clauses (a), (b), (c), (e2) of a §5 execution transcript. -/
def HasSec5TranscriptSupplementCore {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) : Prop :=
  (∀ p ∈ a.base, ∀ N : ℕ,
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
      jetTrunc N (fun ε =>
        generationTraceFreeSchouten ((E.trialReadout N p).lift.rawMetric ε) x a₁ b₁) = 0) ∧
    (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
      (E.trialReadout N p).lift.rawMetric q.1 q.2 a₁ b₁ =
        (E.trialReadout N p).lift.rawMetric q.1 q.2 b₁ a₁) ∧
    (∀ᶠ x in 𝓝 (0 : MPt), (E.trialReadout N p).lift.rawMetric 0 x = FixedTangent.metric)) ∧
  ∀ p ∈ a.base, ∀ i j, P.independent i j →
    (E.zeroLift 0 p).logCoeff i j 1 ∈ k5CubicGauge ((E.stage 1 p).overlap j i)

/-! ## §5 execution step interface -/

/-- The data produced by one step of the §5 execution from stage `N`. -/
structure Sec5StepOutput (N : ℕ) where
  next : GenerationStage (N + 1)
  nextReadout : SourceStageReadout
  zeroLift : GenerationStage (N + 1)
  trial : GenerationStage (N + 1)
  trialReadout : SourceStageReadout
  beforeConstant : GenerationStage (N + 1)
  beforeConstantReadout : SourceStageReadout

/-- The invariant of stage `N` carried by the induction. -/
def IsSec5StageInvariant {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout) : Prop :=
  IsCorrectedSourceStage (a.label p) (a.input p) C R ∧ IsFiniteContactStage C ∧
  (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
    C.point i j z q = generationPointFromLog N (C.logCoeff i j) i j z q) ∧
  (∀ i j n, C.logCoeff i j n ∈ k5CubicGauge (C.overlap j i))

/-- The base stage: the invariant at `N = 0`, flat point maps and density `1`. -/
def IsSec5BaseStage {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) (C : GenerationStage 0) (R : SourceStageReadout) : Prop :=
  IsSec5StageInvariant P a p C R ∧
  (∀ i j, ∀ z ∈ C.overlap i j, ∀ q, C.point i j z q = algebraMap ℂ _ (k5Transition i j z q)) ∧
  (∀ x, C.density x = 1)

/-- The clauses of `HasSec5ExecutionTranscript` for one step, after the two corrected-stage
clauses, with `previous` the stage `N` and the remaining data taken from `O`. -/
def IsSec5TranscriptStepClauses {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  let next := O.next
  let trial := O.trial
  let beforeConstant := O.beforeConstant
  let T := O.trialReadout
  let K := O.beforeConstantReadout
  IsUnrepairedSourceLift P (a.input p) previous next O.zeroLift ∧
  IsFiniteContactStage trial ∧ IsSourceStageReadout trial T ∧
  (∀ i j, next.overlap i j ⊆ trial.overlap i j) ∧
  (∀ i j, P.repair next.trialDefect i j ∈ k5CubicGauge (next.overlap j i)) ∧
  (∀ i j k, ∀ z ∈ next.overlap i j, z ∈ next.overlap i k →
    let w := k5Transition i j z
    let y := k5Transition i k z
    w ∈ next.overlap j k →
    P.repair next.trialDefect j k y + k5Multiplier j k w * P.repair next.trialDefect i j w -
      P.repair next.trialDefect i k y = next.trialDefect i j k y) ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i,
    trial.logCoeff i j (N + 1) z =
      O.zeroLift.logCoeff i j (N + 1) z - P.repair next.trialDefect i j z ∧
    ∀ t, t ≤ N → trial.logCoeff i j t z = previous.logCoeff i j t z) ∧
  (∀ i j, P.independent i j → ∀ z ∈ trial.overlap i j, ∀ q, trial.point i j z q =
    generationPointFromLog (N + 1) (trial.logCoeff i j) i j z q) ∧
  (∀ i, next.chart i ⊆ trial.chart i ∧ ∀ z ∈ next.chart i, ∀ q,
    trial.trialCauchy i z q = next.trialCauchy i z q) ∧
  (∀ x ∈ Metric.ball (0 : MPt) T.pointRadius,
    trial.density x = jetCoeffLift N (previous.density x)) ∧
  (∀ r : ℕ, ∀ a₁ b₁ : Index, ∀ v : MPt,
    MvPolynomial.eval v ((next.trialSchouten (r + 2)).1 a₁ b₁) =
    ampTaylorCoeff (fun ε =>
      ampTaylorCoeff (fun t =>
        generationTraceFreeSchouten (T.lift.rawMetric ε) (t • v) a₁ b₁) (r + 2 - 2)) (N + 1)) ∧
  (∀ r a₁ j : ℕ,
    residuePlusComp (r + 2 - 2) (next.trialRecord (r + 2)).1 a₁ j =
      ampTaylorCoeff (fun ε => residuePlusComp (r + 2 - 2)
        (germPlusRecord (generationEinsteinTrace (T.lift.rawMetric ε) 0)
          (T.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1) ∧
    residueMinusComp (r + 2 - 2) (next.trialRecord (r + 2)).2 a₁ j =
      ampTaylorCoeff (fun ε => residueMinusComp (r + 2 - 2)
        (germMinusRecord (generationEinsteinTrace (T.lift.rawMetric ε) 0)
          (T.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1)) ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i,
    HasSum
      (fun r : ℕ => P.liftCorrection (r + 2)
        (-d5L (r + 2) (next.opticalClass (r + 2)) + d5Iota (r + 2)
          ((if N = 0 then
            (generationPlus (a.input p) (r + 2 - 2), generationMinus (a.input p) (r + 2 - 2))
            else 0) - next.trialRecord (r + 2))) i j z)
      (next.logCoeff i j (N + 1) z - trial.logCoeff i j (N + 1) z)) ∧
  IsSourceStageReadout beforeConstant K ∧
  (∀ i j, next.overlap i j ⊆ beforeConstant.overlap i j ∧ ∀ z ∈ next.overlap i j, ∀ q,
    beforeConstant.point i j z q = next.point i j z q) ∧
  (∀ i x q, beforeConstant.graph i x q = next.graph i x q) ∧
  (∀ i j, ∀ z ∈ beforeConstant.overlap i j, ∀ q,
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0) ∧
  next.densityBeforeConstantCorrection = beforeConstant.density ∧
  beforeConstant.density 0 = jetCoeffLift N (previous.density 0) ∧
  (∀ v : MPt, generationJetDerivative (N + 1) beforeConstant.density 0 v =
    jetCoeffLift N (generationJetDerivative N previous.density 0 v)) ∧
  next.scalarBeforeConstantCorrection =
    ampTaylorCoeff (fun ε => generationEinsteinTrace (K.lift.rawMetric ε) 0) (N + 1)

/-- The generation step, the supplementary clauses (a)(b)(c) of the trial readout, and at
`N = 0` clause (e2) together with the two seed logarithms of stage one. -/
def IsSec5StepExtras {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  IsGenerationStep P (a.label p) previous O.next ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
    jetTrunc N (fun ε =>
      generationTraceFreeSchouten (O.trialReadout.lift.rawMetric ε) x a₁ b₁) = 0) ∧
  (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
    O.trialReadout.lift.rawMetric q.1 q.2 a₁ b₁ =
      O.trialReadout.lift.rawMetric q.1 q.2 b₁ a₁) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), O.trialReadout.lift.rawMetric 0 x = FixedTangent.metric) ∧
  (N = 0 →
    (∀ i j, P.independent i j →
      O.zeroLift.logCoeff i j 1 ∈ k5CubicGauge (O.next.overlap j i)) ∧
    (∀ z ∈ O.next.overlap (false, false) (true, false),
      O.next.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
    (∀ z ∈ O.next.overlap (false, false) (false, true),
      O.next.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z))

/-- One full step from stage `N`. -/
def IsSec5Step {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  IsSec5StageInvariant P a p O.next O.nextReadout ∧
  IsSec5TranscriptStepClauses P a p previous O ∧
  IsSec5StepExtras P a p previous O

/-- An arbitrary finite stage (used only outside the base). -/
def sec5JunkStage (N : ℕ) : GenerationStage N where
  chart := fun _ => ∅
  overlap := fun _ _ => ∅
  logCoeff := fun _ _ _ _ => 0
  point := fun _ _ _ _ => 0
  graph := fun _ _ _ => 0
  trialCauchy := fun _ _ _ => 0
  density := fun _ => 0
  cauchy := fun _ _ _ => 0
  trialDefect := fun _ _ _ _ => 0
  trialSchouten := fun _ => 0
  opticalClass := fun _ => 0
  trialRecord := fun _ => 0
  scalarBeforeConstantCorrection := 0
  densityBeforeConstantCorrection := fun _ => 0

/-- An arbitrary readout (used only outside the base). -/
def sec5JunkReadout : SourceStageReadout where
  pointRadius := 0
  directionRadius := 0
  lift :=
    { raw := fun _ => (fun _ => ∅, fun _ _ => ∅, fun _ _ z => z, fun _ _ => 0,
        fun _ _ _ => 0, fun _ _ _ _ => ((false, false), 0), fun _ _ _ => 0, fun _ _ => 0,
        fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
      graph := fun _ _ _ _ => 0
      density := fun _ _ => 0
      auxMetric := fun _ _ => 0
      rawMetric := fun _ _ => 0
      rayPoint := fun _ _ _ _ => 0
      rayDir := fun _ _ _ _ => 0
      hitTime := fun _ _ _ _ => 0
      fundamental := fun _ _ _ _ => 0 }
  rayDomain := fun _ _ => ∅

/-- An arbitrary step output (used only where the hypotheses of a step fail). -/
def sec5JunkOutput (N : ℕ) : Sec5StepOutput N :=
  ⟨sec5JunkStage _, sec5JunkReadout, sec5JunkStage _, sec5JunkStage _, sec5JunkReadout,
    sec5JunkStage _, sec5JunkReadout⟩

/-! ## Seven-part step split and stored-field reductions -/

/-- The marked readout metric at stage `N`: one stage of `HasMarkedReadoutMetrics`. -/
def IsSec5ReadoutMarked (N : ℕ) (R : SourceStageReadout) : Prop :=
  (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
      R.lift.rawMetric q.1 q.2 a₁ b₁ = R.lift.rawMetric q.1 q.2 b₁ a₁) ∧
    ∀ a₁ b₁ : Index, jetTrunc N (fun ε => R.lift.rawMetric ε 0 a₁ b₁) =
      metricOver (JetAlgebra N) a₁ b₁

/-- S-1: domains, zero-new-coefficient lift, cocycle repair, trial logarithms and points. -/
def Sec5StepRepair {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  let next := O.next
  let trial := O.trial
  IsUnrepairedSourceLift P (a.input p) previous next O.zeroLift ∧
  IsFiniteContactStage trial ∧
  (∀ i j, next.overlap i j ⊆ trial.overlap i j) ∧
  (∀ i j, P.repair next.trialDefect i j ∈ k5CubicGauge (next.overlap j i)) ∧
  (∀ i j k, ∀ z ∈ next.overlap i j, z ∈ next.overlap i k →
    let w := k5Transition i j z
    let y := k5Transition i k z
    w ∈ next.overlap j k →
    P.repair next.trialDefect j k y + k5Multiplier j k w * P.repair next.trialDefect i j w -
      P.repair next.trialDefect i k y = next.trialDefect i j k y) ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i,
    trial.logCoeff i j (N + 1) z =
      O.zeroLift.logCoeff i j (N + 1) z - P.repair next.trialDefect i j z ∧
    ∀ t, t ≤ N → trial.logCoeff i j t z = previous.logCoeff i j t z) ∧
  (∀ i j, P.independent i j → ∀ z ∈ trial.overlap i j, ∀ q, trial.point i j z q =
    generationPointFromLog (N + 1) (trial.logCoeff i j) i j z q) ∧
  (∀ i, next.chart i ⊆ trial.chart i) ∧
  (∀ i j, next.overlap i j ⊆ previous.overlap i j) ∧
  (∀ i, next.chart i ⊆ previous.chart i) ∧
  (N = 0 → ∀ i j, P.independent i j →
    O.zeroLift.logCoeff i j 1 ∈ k5CubicGauge (next.overlap j i))

/-- R′ for the trial: trial readout, trial density, and supplementary clauses (a)(b)(c). -/
def Sec5StepTrialReadout {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  IsSourceStageReadout O.trial O.trialReadout ∧
  (∀ x ∈ Metric.ball (0 : MPt) O.trialReadout.pointRadius,
    O.trial.density x = jetCoeffLift N (previous.density x)) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
    jetTrunc N (fun ε =>
      generationTraceFreeSchouten (O.trialReadout.lift.rawMetric ε) x a₁ b₁) = 0) ∧
  (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
    O.trialReadout.lift.rawMetric q.1 q.2 a₁ b₁ =
      O.trialReadout.lift.rawMetric q.1 q.2 b₁ a₁) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), O.trialReadout.lift.rawMetric 0 x = FixedTangent.metric)

/-- S-3: stored trial Schouten polynomials, trial records, and optical class. -/
def Sec5StepTrialCurvature {N : ℕ} (O : Sec5StepOutput N) : Prop :=
  let next := O.next
  let T := O.trialReadout
  (∀ r : ℕ, ∀ a₁ b₁ : Index, ∀ v : MPt,
    MvPolynomial.eval v ((next.trialSchouten (r + 2)).1 a₁ b₁) =
    ampTaylorCoeff (fun ε =>
      ampTaylorCoeff (fun t =>
        generationTraceFreeSchouten (T.lift.rawMetric ε) (t • v) a₁ b₁) (r + 2 - 2)) (N + 1)) ∧
  (∀ r a₁ j : ℕ,
    residuePlusComp (r + 2 - 2) (next.trialRecord (r + 2)).1 a₁ j =
      ampTaylorCoeff (fun ε => residuePlusComp (r + 2 - 2)
        (germPlusRecord (generationEinsteinTrace (T.lift.rawMetric ε) 0)
          (T.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1) ∧
    residueMinusComp (r + 2 - 2) (next.trialRecord (r + 2)).2 a₁ j =
      ampTaylorCoeff (fun ε => residueMinusComp (r + 2 - 2)
        (germMinusRecord (generationEinsteinTrace (T.lift.rawMetric ε) 0)
          (T.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1)) ∧
  (∀ m, 2 ≤ m → next.opticalClass m = Submodule.Quotient.mk (next.trialSchouten m)) ∧
  (∀ m, 2 ≤ m → d5SymbolD m (next.opticalClass m) = 0)

/-- S-4: corrected logarithms and point atlas of the next stage. -/
def Sec5StepCorrectedAtlas {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  let next := O.next
  let trial := O.trial
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i,
    HasSum
      (fun r : ℕ => P.liftCorrection (r + 2)
        (-d5L (r + 2) (next.opticalClass (r + 2)) + d5Iota (r + 2)
          ((if N = 0 then
            (generationPlus (a.input p) (r + 2 - 2), generationMinus (a.input p) (r + 2 - 2))
            else 0) - next.trialRecord (r + 2))) i j z)
      (next.logCoeff i j (N + 1) z - trial.logCoeff i j (N + 1) z)) ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i, ∀ n, n ≤ N →
    next.logCoeff i j n z = previous.logCoeff i j n z) ∧
  IsFiniteContactStage next ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap i j, ∀ q,
    next.point i j z q = generationPointFromLog (N + 1) (next.logCoeff i j) i j z q) ∧
  (∀ i j n, next.logCoeff i j n ∈ k5CubicGauge (next.overlap j i)) ∧
  (N = 0 →
    (∀ z ∈ next.overlap (false, false) (true, false),
      next.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
    (∀ z ∈ next.overlap (false, false) (false, true),
      next.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z))

/-- S-5: stage before constant correction. -/
def Sec5StepBeforeConstant {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  let next := O.next
  let beforeConstant := O.beforeConstant
  let K := O.beforeConstantReadout
  IsSourceStageReadout beforeConstant K ∧
  (∀ i j, next.overlap i j ⊆ beforeConstant.overlap i j ∧ ∀ z ∈ next.overlap i j, ∀ q,
    beforeConstant.point i j z q = next.point i j z q) ∧
  (∀ i x q, beforeConstant.graph i x q = next.graph i x q) ∧
  (∀ i j, ∀ z ∈ beforeConstant.overlap i j, ∀ q,
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0) ∧
  next.densityBeforeConstantCorrection = beforeConstant.density ∧
  beforeConstant.density 0 = jetCoeffLift N (previous.density 0) ∧
  (∀ v : MPt, generationJetDerivative (N + 1) beforeConstant.density 0 v =
    jetCoeffLift N (generationJetDerivative N previous.density 0 v))

/-- S-6: constant correction and corrected next stage with marked readout metric. -/
def Sec5StepConstantCorrection {k : ℕ} (a : GenerationInput k) (p : GenerationParam k)
    {N : ℕ} (O : Sec5StepOutput N) : Prop :=
  let next := O.next
  next.scalarBeforeConstantCorrection =
    ampTaylorCoeff (fun ε => generationEinsteinTrace (O.beforeConstantReadout.lift.rawMetric ε) 0)
      (N + 1) ∧
  IsCorrectedSourceStage (a.label p) (a.input p) next O.nextReadout ∧
  (∀ x, next.density x = next.densityBeforeConstantCorrection x +
    (highestGenerator N) * algebraMap ℂ _
      (((if N = 0 then a.label p else 0) - next.scalarBeforeConstantCorrection) / 12 *
        metricPair FixedTangent.metric x x)) ∧
  IsSec5ReadoutMarked (N + 1) O.nextReadout

/-- S-7: stored trial Cauchy data. -/
def Sec5StepCauchy {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) : Prop :=
  (∀ i, ∀ z ∈ O.next.chart i, ∀ q, O.trial.trialCauchy i z q = O.next.trialCauchy i z q) ∧
  (∀ i, ∀ z ∈ O.next.chart i, ∀ q,
    O.next.trialCauchy i z q = jetCoeffLift N (previous.cauchy i z q))

/-- Overwrite the stored fields of a step output by their defining values. -/
def ft3FillStoredFields {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Sec5StepOutput N :=
  { O with
    next := { O.next with
      trialCauchy := fun i z q => jetCoeffLift N (previous.cauchy i z q),
      scalarBeforeConstantCorrection :=
        ampTaylorCoeff
          (fun ε => generationEinsteinTrace (O.beforeConstantReadout.lift.rawMetric ε) 0) (N + 1),
      densityBeforeConstantCorrection := O.beforeConstant.density },
    trial := { O.trial with trialCauchy := fun i z q => jetCoeffLift N (previous.cauchy i z q) } }

/-- S-5 without the stored density clause. -/
def Sec5StepBeforeConstantCore {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  let next := O.next
  let beforeConstant := O.beforeConstant
  let K := O.beforeConstantReadout
  IsSourceStageReadout beforeConstant K ∧
  (∀ i j, next.overlap i j ⊆ beforeConstant.overlap i j ∧ ∀ z ∈ next.overlap i j, ∀ q,
    beforeConstant.point i j z q = next.point i j z q) ∧
  (∀ i x q, beforeConstant.graph i x q = next.graph i x q) ∧
  (∀ i j, ∀ z ∈ beforeConstant.overlap i j, ∀ q,
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0) ∧
  beforeConstant.density 0 = jetCoeffLift N (previous.density 0) ∧
  (∀ v : MPt, generationJetDerivative (N + 1) beforeConstant.density 0 v =
    jetCoeffLift N (generationJetDerivative N previous.density 0 v))

/-- S-6 with stored scalar and density before constant correction replaced by defining values. -/
def Sec5StepConstantCorrectionCore {k : ℕ} (a : GenerationInput k) (p : GenerationParam k)
    {N : ℕ} (O : Sec5StepOutput N) : Prop :=
  let next := O.next
  IsCorrectedSourceStage (a.label p) (a.input p) next O.nextReadout ∧
  (∀ x, next.density x = O.beforeConstant.density x +
    (highestGenerator N) * algebraMap ℂ _
      (((if N = 0 then a.label p else 0) -
          ampTaylorCoeff
            (fun ε => generationEinsteinTrace (O.beforeConstantReadout.lift.rawMetric ε) 0)
            (N + 1)) / 12 *
        metricPair FixedTangent.metric x x)) ∧
  IsSec5ReadoutMarked (N + 1) O.nextReadout

/-- Overwrite the stored optical class by the class of the stored trial Schouten polynomials. -/
def ft3FillOpticalClass {N : ℕ} (O : Sec5StepOutput N) : Sec5StepOutput N :=
  { O with
    next := { O.next with
      opticalClass := fun m => Submodule.Quotient.mk (O.next.trialSchouten m) } }

/-- S-3 without the stored optical class clause. -/
def Sec5StepTrialCurvatureCore {N : ℕ} (O : Sec5StepOutput N) : Prop :=
  let next := O.next
  let T := O.trialReadout
  (∀ r : ℕ, ∀ a₁ b₁ : Index, ∀ v : MPt,
    MvPolynomial.eval v ((next.trialSchouten (r + 2)).1 a₁ b₁) =
    ampTaylorCoeff (fun ε =>
      ampTaylorCoeff (fun t =>
        generationTraceFreeSchouten (T.lift.rawMetric ε) (t • v) a₁ b₁) (r + 2 - 2)) (N + 1)) ∧
  (∀ r a₁ j : ℕ,
    residuePlusComp (r + 2 - 2) (next.trialRecord (r + 2)).1 a₁ j =
      ampTaylorCoeff (fun ε => residuePlusComp (r + 2 - 2)
        (germPlusRecord (generationEinsteinTrace (T.lift.rawMetric ε) 0)
          (T.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1) ∧
    residueMinusComp (r + 2 - 2) (next.trialRecord (r + 2)).2 a₁ j =
      ampTaylorCoeff (fun ε => residueMinusComp (r + 2 - 2)
        (germMinusRecord (generationEinsteinTrace (T.lift.rawMetric ε) 0)
          (T.lift.rawMetric ε) (r + 2 - 2)) a₁ j) (N + 1)) ∧
  (∀ m, 2 ≤ m →
    d5SymbolD m (Submodule.Quotient.mk (next.trialSchouten m) : D5Q m) = 0)

/-- S-4 with the class of the trial Schouten polynomials in the correction series. -/
def Sec5StepCorrectedAtlasCore {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) {N : ℕ} (previous : GenerationStage N) (O : Sec5StepOutput N) :
    Prop :=
  let next := O.next
  let trial := O.trial
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i,
    HasSum
      (fun r : ℕ => P.liftCorrection (r + 2)
        (-d5L (r + 2) (Submodule.Quotient.mk (next.trialSchouten (r + 2)) : D5Q (r + 2)) +
          d5Iota (r + 2)
          ((if N = 0 then
            (generationPlus (a.input p) (r + 2 - 2), generationMinus (a.input p) (r + 2 - 2))
            else 0) - next.trialRecord (r + 2))) i j z)
      (next.logCoeff i j (N + 1) z - trial.logCoeff i j (N + 1) z)) ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap j i, ∀ n, n ≤ N →
    next.logCoeff i j n z = previous.logCoeff i j n z) ∧
  IsFiniteContactStage next ∧
  (∀ i j, P.independent i j → ∀ z ∈ next.overlap i j, ∀ q,
    next.point i j z q = generationPointFromLog (N + 1) (next.logCoeff i j) i j z q) ∧
  (∀ i j n, next.logCoeff i j n ∈ k5CubicGauge (next.overlap j i)) ∧
  (N = 0 →
    (∀ z ∈ next.overlap (false, false) (true, false),
      next.logCoeff (true, false) (false, false) 1 z = generationInitialPlus (a.input p) z) ∧
    (∀ z ∈ next.overlap (false, false) (false, true),
      next.logCoeff (false, true) (false, false) 1 z = generationInitialMinus (a.input p) z))

/-- Trial-record scalar coefficients read from a metric family. -/
def trialPlusCoefficient (g : ℂ → MetricField) (n r i j : ℕ) : ℂ :=
  ampTaylorCoeff (fun t => residuePlusComp r (germPlusRecord (generationEinsteinTrace (g t) 0) (g t) r) i j) n

def trialMinusCoefficient (g : ℂ → MetricField) (n r i j : ℕ) : ℂ :=
  ampTaylorCoeff (fun t => residueMinusComp r (germMinusRecord (generationEinsteinTrace (g t) 0) (g t) r) i j) n

def trialCoefficientRecord (g : ℂ → MetricField) (n r : ℕ) :
    Spinor.FreePlus ℂ r × Spinor.FreeMinus ℂ r :=
  ((Spinor.mixedRecordLinearEquiv ℂ (r + 4) r).symm (fun ij => trialPlusCoefficient g n r ij.1 ij.2),
   (Spinor.mixedRecordLinearEquiv ℂ r (r + 4)).symm (fun ij => trialMinusCoefficient g n r ij.1 ij.2))

/-- Store the trial Schouten symbols and trial records read from the trial metric. -/
def ft3FillTrialCurvature {N : ℕ} (O : Sec5StepOutput N) : Sec5StepOutput N :=
  { O with
    next := { O.next with
      trialSchouten := ft3TrialSchoutenOf N O.trialReadout.lift.rawMetric,
      trialRecord := fun m => trialCoefficientRecord O.trialReadout.lift.rawMetric (N + 1) (m - 2) } }

/-! ## Canonical readout predicate and algebraic tractor bundle -/

/-- Exact canonical readout properties guaranteed by `FT14LightStageReadoutSpec`. -/
def FT14CanonicalReadoutData {N : ℕ} (C : GenerationStage (N + 1))
    (r_pt r_dir ρ₀ : ℝ) (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R : SourceStageReadout) :
    Prop :=
  R.pointRadius = r_pt ∧ R.directionRadius = r_dir ∧
  R.rayDomain = (fun _ _ => ball (0 : ℂ) ρ₀) ∧
  R.lift.graph = ft4GraphLift C.graph ∧
  R.lift.density = d ∧
  R.lift.auxMetric = trialMetricOfGraph (fun e => ft4GraphLift C.graph e (false, false)) ∧
  R.lift.rawMetric = ft5RawOfAux (fun e => ft4GraphLift C.graph e (false, false)) d ∧
  R.lift.raw = ft14LightBundleRaw B (ft4PolyTransition C.point) ∧
  R.lift.rayDir = (fun _ _ z _ => (z 2, z 4)) ∧
  IsSourceStageReadout
    { C with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState R.lift ε i z q) }
    R ∧
  IsAnalyticSourceReadout C R ∧
  (∀ ε x a b, R.lift.rawMetric ε x a b = R.lift.rawMetric ε x b a) ∧
  (∀ x ∈ ball (0 : MPt) r_pt, d 0 x ^ 2 = 1 → R.lift.rawMetric 0 x = FixedTangent.metric) ∧
  (∀ i j, ∀ z ∈ C.overlap i j, R.lift.hitTime 0 i j z = ft2HitTime i j z) ∧
  (∀ i, ∀ z ∈ C.chart i, R.lift.rayPoint 0 i z 0 = ft2RayBase i z) ∧
  (∀ i, ∀ z ∈ C.chart i, ∀ᶠ ε in 𝓝 (0 : ℂ),
    IsOpticalFundamentalOn (ball (0 : ℂ) ρ₀) (ft14LightStageOptPot R.lift ε i z)
      (fun t => R.lift.fundamental ε i t z))

/-- Constant nondegenerate symmetric 6×6 quadratic form swapping slots `0 ↔ 1`. -/
def ft14TractorH : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun a b =>
    if a = 0 ∧ b = 1 then 1
    else if a = 1 ∧ b = 0 then 1
    else if a = b ∧ a ≠ 0 ∧ a ≠ 1 then 1
    else 0

/-- Linear-in-`ε` tractor section `I(ε)`. -/
def ft14TractorI (Λ ε : ℂ) : Fin 6 → ℂ := ![1, -(ε * Λ) / 6, 0, 0, 0, 0]

/-- Constant affine basepoint `Y = e₁`. -/
def ft14TractorY : Fin 6 → ℂ := Pi.single 1 1

/-- Constant affine translation generator `T = e₂`. -/
def ft14TractorT : Fin 6 → ℂ := Pi.single 2 1

/-- Overlap tractor transition shearing `Y + α • T ↦ Y` and scaling `T ↦ c⁻¹ • T`. -/
def ft14TractorG (c α : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun a b =>
    (if a = b then (if a = 2 then c⁻¹ else 1) else 0) -
    (if a = 2 ∧ b = 1 then α * c⁻¹ else 0)

/-- The complete algebraic tractor bundle `FT14LightRawBundle`. -/
def ft14TractorBundle (Λ : ℂ) (c α_hit : ℂ → K5Chart → K5Chart → P9Pt → ℂ) : FT14LightRawBundle where
  c := c
  G := fun ε i j z => ft14TractorG (c ε i j z) (α_hit ε i j z)
  H := fun _ _ _ => ft14TractorH
  I := fun ε _ _ => ft14TractorI Λ ε
  Y := fun _ _ _ => ft14TractorY
  T := fun _ _ _ => ft14TractorT

/-! ## Moser-normalized stage invariant and step-part contracts (S-1, Moser, S-4, S-5, S-6) -/

/-- Full analytic + Moser-normalized stage invariant propagated from stage `N` to `N + 1`. -/
def IsFT14MoserStageInvariant {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (p : GenerationParam k) {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout) : Prop :=
  IsSec5StageInvariant P a p C R ∧
  (∀ i j, ∀ z ∈ C.overlap i j, (fun q => residue N (C.point i j z q)) = k5Transition i j z) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), residue N (C.density x) = 1) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
    residue N (C.graph i x q) = ft2FlatScalar i x q) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
    C.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
      algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
  IsAnalyticSourceReadout C R ∧
  IsSec5ReadoutMarked N R

/-- **S-1 contract**: paired-tube unrepaired lift, cocycle repair, and trial stage. -/
def FT14StepS1Supply {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ) (a : GenerationInput k) :
    Prop :=
  ∀ p ∈ a.base, ∀ (N : ℕ) (C : GenerationStage N) (R : SourceStageReadout),
    IsFT14MoserStageInvariant P a p C R →
    ∃ (δ r : ℝ) (zeroLift trial : GenerationStage (N + 1))
      (D_trial : K5Chart → K5Chart → K5Chart → P9Pt → ℂ),
      0 < δ ∧ 1 < r ∧ r < R_guard ∧
      trial.chart = (fun _ => k5Tube δ r) ∧
      trial.overlap = supplementTubeOverlap δ r ∧
      (∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (trial.overlap j i)) ∧
      (N = 0 → D_trial = 0) ∧
      Sec5StepRepair P a p C
        ⟨{ trial with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial,
          sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩

/-- Open-ball cutoff graph extending `ε = 0` flatness to all `q : K5Dir`. -/
def ft14MoserCutoffGraph {M : ℕ} (r : ℝ) (f' : K5Chart → MPt → K5Dir → JetAlgebra M) :
    K5Chart → MPt → K5Dir → JetAlgebra M :=
  fun i x q => if q ∈ ball (0 : K5Dir) r then f' i x q else
    algebraMap ℂ (JetAlgebra M) (ft2FlatScalar i x q)

/-- **Sound Moser-graph contract**: paired-tube shrinking + cutoff Moser scalar graphs. -/
def FT14StepMoserGraphSupply (P : GenerationPresentation) : Prop :=
  ∀ {N : ℕ} (C_prev : GenerationStage N) (R_prev : SourceStageReadout) (r_cap : ℝ),
    0 < r_cap →
    IsSourceStageReadout C_prev R_prev →
    IsAnalyticSourceReadout C_prev R_prev →
    IsFiniteContactStage C_prev →
    (∀ i j, P.independent i j → ∀ z ∈ C_prev.overlap i j, ∀ q,
      C_prev.point i j z q = generationPointFromLog N (C_prev.logCoeff i j) i j z q) →
    (∀ i j, ∀ z ∈ C_prev.overlap i j,
      (fun q => residue N (C_prev.point i j z q)) = k5Transition i j z) →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
      residue N (C_prev.graph i x q) = ft2FlatScalar i x q) →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
      C_prev.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
    ∀ (δ r : ℝ) (S : GenerationStage (N + 1)),
      0 < δ → 1 < r →
      S.chart = (fun _ => k5Tube δ r) →
      S.overlap = supplementTubeOverlap δ r →
      (∀ i j, S.overlap i j ⊆ C_prev.overlap i j) →
      IsFiniteContactStage S →
      (∀ i j, P.independent i j → ∀ z ∈ S.overlap i j, ∀ q,
        S.point i j z q = generationPointFromLog (N + 1) (S.logCoeff i j) i j z q) →
      (∀ i j, P.independent i j → ∀ z ∈ S.overlap j i, ∀ t, t ≤ N →
        S.logCoeff i j t z = C_prev.logCoeff i j t z) →
      (∀ i j m, S.logCoeff i j m ∈ k5CubicGauge (S.overlap j i)) →
      ∃ (δ' r' : ℝ) (g_fin : K5Chart → MPt → K5Dir → JetAlgebra (N + 1)) (r_pt r_dir ρ₀ : ℝ),
        0 < δ' ∧ δ' ≤ δ ∧ 1 < r' ∧ r' ≤ r ∧ r_pt ≤ r_cap ∧
        let S' : GenerationStage (N + 1) :=
          { S with
            chart := fun _ => k5Tube δ' r'
            overlap := supplementTubeOverlap δ' r'
            graph := g_fin }
        FT14LightStageGraphHyp P S' r_pt r_dir ρ₀ ∧
        (∀ x ∈ ball (0 : MPt) r_pt, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir,
          restriction N (g_fin i x q) = C_prev.graph i x q) ∧
        (∀ x ∈ ball (0 : MPt) r_pt, ∀ a₁ b₁ : Bool,
          g_fin (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))

/-- **S-4 contract**: corrected contact atlas with contact Hamiltonian displacement `H`. -/
def FT14StepS4Supply {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ) (a : GenerationInput k) :
    Prop :=
  ∀ p ∈ a.base, ∀ (N : ℕ) (C : GenerationStage N) (R : SourceStageReadout),
    IsFT14MoserStageInvariant P a p C R →
    ∀ (δ r : ℝ) (zeroLift trial : GenerationStage (N + 1))
      (D_trial : K5Chart → K5Chart → K5Chart → P9Pt → ℂ)
      (r_pt_t r_dir_t ρ₀_t : ℝ) (T : SourceStageReadout),
      0 < δ → 1 < r → r < R_guard →
      trial.chart = (fun _ => k5Tube δ r) →
      trial.overlap = supplementTubeOverlap δ r →
      (∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (trial.overlap j i)) →
      (N = 0 → D_trial = 0) →
      Sec5StepRepair P a p C
        ⟨{ trial with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial,
          sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩ →
      FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t →
      (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
        restriction N (trial.graph i x q) = C.graph i x q) →
      (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ a₁ b₁ : Bool,
        trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
      (∀ i j, ∀ w ∈ supplementTubeOverlap δ r i j,
        (fun q => residue (N + 1) (trial.point i j w q)) = k5Transition i j w) →
      let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false))
        (ft4LiftedDensity C)
      FT14CanonicalReadoutData { trial with density := fun x => jetCoeffLift N (C.density x) }
        r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity C) ft14LightConstBundle T →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
        jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b₁) = 0) →
      (∀ m, 2 ≤ m →
        ft3TrialSchoutenReadout N g_trial m (ft3TrialSchoutenOf N g_trial m) ∧
        d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) : D5Q m) = 0) →
      ∃ (e : ℝ) (next : GenerationStage (N + 1)) (H : K5Chart → K5Chart → P9Pt → ℂ),
        0 < e ∧ e ≤ δ ∧
        next.chart = (fun _ => k5Tube e r) ∧
        next.overlap = supplementTubeOverlap e r ∧
        next.trialDefect = D_trial ∧
        (∀ i j, H i j ∈ k5CubicGauge (next.overlap j i)) ∧
        (∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
          next.point i j z d - trial.point i j z d =
            -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N) ∧
        (∀ i j, ∀ w ∈ next.overlap j i,
          H i j w = ∑' m : ℕ, P.liftCorrection (m + 2)
            (-d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) +
              d5Iota (m + 2)
                ((if N = 0 then
                  (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                  else 0) - trialCoefficientRecord g_trial (N + 1) (m + 2 - 2))) i j w) ∧
        Sec5StepCorrectedAtlasCore P a p C
          ⟨{ next with
              trialSchouten := ft3TrialSchoutenOf N g_trial,
              trialRecord := fun m => trialCoefficientRecord g_trial (N + 1) (m - 2) },
            sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
            sec5JunkStage (N + 1), sec5JunkReadout⟩

/-- **S-5 contract**: pre-constant density and optical-defect-canceling contact multiplier. -/
def FT14StepS5Supply {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ) (a : GenerationInput k) :
    Prop :=
  ∀ p ∈ a.base, ∀ (N : ℕ) (C : GenerationStage N) (R : SourceStageReadout),
    IsFT14MoserStageInvariant P a p C R →
    ∀ (δ e r_t r_n : ℝ) (zeroLift trial next : GenerationStage (N + 1))
      (H : K5Chart → K5Chart → P9Pt → ℂ)
      (r_pt_t r_dir_t ρ₀_t r_pt_n r_dir_n ρ₀_n : ℝ) (T : SourceStageReadout),
      0 < e → e ≤ δ → 1 < r_n → r_n ≤ r_t → r_t < R_guard →
      r_pt_t ≤ R.pointRadius → r_pt_n ≤ r_pt_t →
      trial.chart = (fun _ => k5Tube δ r_t) →
      trial.overlap = supplementTubeOverlap δ r_t →
      next.chart = (fun _ => k5Tube e r_n) →
      next.overlap = supplementTubeOverlap e r_n →
      let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false))
        (ft4LiftedDensity C)
      Sec5StepRepair P a p C
        ⟨next, sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
          sec5JunkStage (N + 1), sec5JunkReadout⟩ →
      FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t →
      (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
        restriction N (trial.graph i x q) = C.graph i x q) →
      (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ a₁ b₁ : Bool,
        trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
      FT14CanonicalReadoutData { trial with density := fun x => jetCoeffLift N (C.density x) }
        r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity C) ft14LightConstBundle T →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
        jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b₁) = 0) →
      (∀ m, 2 ≤ m →
        ft3TrialSchoutenReadout N g_trial m (ft3TrialSchoutenOf N g_trial m) ∧
        d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) : D5Q m) = 0) →
      (∀ i j, H i j ∈ k5CubicGauge (next.overlap j i)) →
      (∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
        next.point i j z d - trial.point i j z d =
          -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N) →
      (∀ i j, ∀ w ∈ next.overlap j i,
        H i j w = ∑' m : ℕ, P.liftCorrection (m + 2)
          (-d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) +
            d5Iota (m + 2)
              ((if N = 0 then
                (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                else 0) - trialCoefficientRecord g_trial (N + 1) (m + 2 - 2))) i j w) →
      Sec5StepCorrectedAtlasCore P a p C
        ⟨{ next with
            trialSchouten := ft3TrialSchoutenOf N g_trial,
            trialRecord := fun m => trialCoefficientRecord g_trial (N + 1) (m - 2) },
          sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
          sec5JunkStage (N + 1), sec5JunkReadout⟩ →
      FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n →
      (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_n,
        restriction N (next.graph i x q) = C.graph i x q) →
      (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Bool,
        next.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
      ∃ (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ),
        let before0 : GenerationStage (N + 1) := { next with density := den_pre }
        let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
        FT14LightStageDensityHyp before0 r_pt_n d_pre ∧
        (∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (den_pre x) = 1) ∧
        (∀ x ∈ ball (0 : MPt) r_pt_n, restriction N (den_pre x) = C.density x) ∧
        (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
          jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) = 0) ∧
        den_pre 0 = jetCoeffLift N (C.density 0) ∧
        (∀ v : MPt, generationJetDerivative (N + 1) den_pre 0 v =
          jetCoeffLift N (generationJetDerivative N C.density 0 v)) ∧
        ∀ K_base : SourceStageReadout,
          FT14CanonicalReadoutData before0 r_pt_n r_dir_n ρ₀_n d_pre ft14LightConstBundle K_base →
          ∃ c_pre : ℂ → K5Chart → K5Chart → P9Pt → ℂ,
            (∀ i j, ∀ z ∈ next.overlap i j,
              AnalyticAt ℂ (fun v : ℂ × P9Pt => c_pre v.1 i j v.2) (0, z) ∧
              c_pre 0 i j z = k5Multiplier i j z) ∧
            let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
            let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
            ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
              jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0

/-- **S-6 pure metric contract**: Einstein + free records + marked Gram only. -/
def FT14StepS6MetricSupply {k : ℕ} (P : GenerationPresentation) (R_guard : ℝ)
    (a : GenerationInput k) : Prop :=
  ∀ p ∈ a.base, ∀ (N : ℕ) (C : GenerationStage N) (R : SourceStageReadout),
    IsFT14MoserStageInvariant P a p C R →
    ∀ (δ e r_t r_n : ℝ) (zeroLift trial next : GenerationStage (N + 1))
      (H : K5Chart → K5Chart → P9Pt → ℂ)
      (r_pt_t r_dir_t ρ₀_t r_pt_n r_dir_n ρ₀_n : ℝ) (T : SourceStageReadout)
      (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ),
      0 < e → e ≤ δ → 1 < r_n → r_n ≤ r_t → r_t < R_guard →
      r_pt_t ≤ R.pointRadius → r_pt_n ≤ r_pt_t →
      trial.chart = (fun _ => k5Tube δ r_t) →
      trial.overlap = supplementTubeOverlap δ r_t →
      next.chart = (fun _ => k5Tube e r_n) →
      next.overlap = supplementTubeOverlap e r_n →
      let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false))
        (ft4LiftedDensity C)
      let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
      let c_corr : ℂ :=
        ((if N = 0 then a.label p else 0) -
          ampTaylorCoeff (fun ε => generationEinsteinTrace (g_pre ε) 0) (N + 1)) / 12
      let d_next : ℂ → MPt → ℂ := fun ε x =>
        d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)
      let g_next := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_next
      let before0 : GenerationStage (N + 1) := { next with density := den_pre }
      Sec5StepRepair P a p C
        ⟨next, sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
          sec5JunkStage (N + 1), sec5JunkReadout⟩ →
      FT14LightStageGraphHyp P trial r_pt_t r_dir_t ρ₀_t →
      (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_t,
        restriction N (trial.graph i x q) = C.graph i x q) →
      (∀ x ∈ ball (0 : MPt) r_pt_t, ∀ a₁ b₁ : Bool,
        trial.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
      FT14CanonicalReadoutData { trial with density := fun x => jetCoeffLift N (C.density x) }
        r_pt_t r_dir_t ρ₀_t (ft4LiftedDensity C) ft14LightConstBundle T →
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
        jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b₁) = 0) →
      (∀ m, 2 ≤ m →
        ft3TrialSchoutenReadout N g_trial m (ft3TrialSchoutenOf N g_trial m) ∧
        d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) : D5Q m) = 0) →
      (∀ i j, H i j ∈ k5CubicGauge (next.overlap j i)) →
      (∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
        next.point i j z d - trial.point i j z d =
          -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N) →
      (∀ i j, ∀ w ∈ next.overlap j i,
        H i j w = ∑' m : ℕ, P.liftCorrection (m + 2)
          (-d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) +
            d5Iota (m + 2)
              ((if N = 0 then
                (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                else 0) - trialCoefficientRecord g_trial (N + 1) (m + 2 - 2))) i j w) →
      Sec5StepCorrectedAtlasCore P a p C
        ⟨{ next with
            trialSchouten := ft3TrialSchoutenOf N g_trial,
            trialRecord := fun m => trialCoefficientRecord g_trial (N + 1) (m - 2) },
          sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
          sec5JunkStage (N + 1), sec5JunkReadout⟩ →
      FT14LightStageGraphHyp P next r_pt_n r_dir_n ρ₀_n →
      (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ i : K5Chart, ∀ q ∈ ball (0 : K5Dir) r_dir_n,
        restriction N (next.graph i x q) = C.graph i x q) →
      (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ a₁ b₁ : Bool,
        next.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) →
      FT14LightStageDensityHyp before0 r_pt_n d_pre →
      (∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (den_pre x) = 1) →
      (∀ x ∈ ball (0 : MPt) r_pt_n, restriction N (den_pre x) = C.density x) →
      (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
        jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g_pre ε) x b c) = 0) →
      den_pre 0 = jetCoeffLift N (C.density 0) →
      (∀ v : MPt, generationJetDerivative (N + 1) den_pre 0 v =
        jetCoeffLift N (generationJetDerivative N C.density 0 v)) →
      (∀ K_base : SourceStageReadout,
        FT14CanonicalReadoutData before0 r_pt_n r_dir_n ρ₀_n d_pre ft14LightConstBundle K_base →
        ∃ c_pre : ℂ → K5Chart → K5Chart → P9Pt → ℂ,
          (∀ i j, ∀ z ∈ next.overlap i j,
            AnalyticAt ℂ (fun v : ℂ × P9Pt => c_pre v.1 i j v.2) (0, z) ∧
            c_pre 0 i j z = k5Multiplier i j z) ∧
          let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
          let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
          ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
            jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0) →
      (∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c : Index,
        jetTrunc (N + 1) (fun ε => generationRicci (g_next ε) x b c) =
        jetTrunc (N + 1) (fun ε => (ε * a.label p) * g_next ε x b c)) ∧
      (∀ r a₁ j : ℕ,
        jetTrunc (N + 1) (fun ε =>
          residuePlusComp r (germPlusRecord (ε * a.label p) (g_next ε) r) a₁ j) =
          parameter (N + 1) * algebraMap ℂ _ (residuePlusComp r (generationPlus (a.input p) r) a₁ j) ∧
        jetTrunc (N + 1) (fun ε =>
          residueMinusComp r (germMinusRecord (ε * a.label p) (g_next ε) r) a₁ j) =
          parameter (N + 1) * algebraMap ℂ _ (residueMinusComp r (generationMinus (a.input p) r) a₁ j)) ∧
      ∀ a₁ b₁ : Index,
        jetTrunc (N + 1) (fun ε => g_next ε 0 a₁ b₁) = metricOver (JetAlgebra (N + 1)) a₁ b₁

end ProjectiveTwistorEinsteinGerms.Cards

end
