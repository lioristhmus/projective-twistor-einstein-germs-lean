module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1

/-!
# Proposition 5.9 Block I-D Definitions: Fixed-Trial-Rule Transcript & Audit-Hardened V2 Jet Predicates

Pure definition card (zero proof terms) for Block I-D (`D1`–`D4`), keeping read-only
`D_5_9_finite_source_interfaces_v1.lean` untouched:

* `SpatialJetEqAtMarkV2`, `StageTransverseJetEqV2`, and `StoredTupleTransverseJetEqV2`:
  audit-hardened order-`(N, d)` transverse jet equality predicates adding explicit `AnalyticAt ℂ`
  guards at the mark `0` / `StoredSkyCore (.moser i true q)` / `(z, 0)` on `CompactModelSkyOverlap`,
  removing the dead binder `r` from `StageTransverseJetEq`, and using a non-vacuous open
  neighborhood `U ⊇ CompactModelSkyOverlap i j` inside `C₁.overlap i j ∩ C₂.overlap i j` for
  `C.point` (preventing disconnected far-component fragility).
* `p59FirstLiftLog`: canonical first-order Čech contact-Hamiltonian lift determined by
  `(generationPlus a, generationMinus a)` across all chart pairs (matching `S_5_ft14_first_lift_stage_v1`
  and Block I-A `S_5_9_family_s1_step_v1`).
* `HasFixedRuleSec5Transcript`: minimal manuscript L1082–1086 fixed-trial-rule contract upgrading
  `HasStrictSec5ExecutionTranscriptV2` with `HasAnalyticSec5Readouts`, `HasMarkedReadoutMetrics`,
  `HasSec5TranscriptSupplementCore`, the `N = 0` canonical first-lift log rule, four-evaluation
  normalization & flat `ε = 0` residue on `stage.graph` and `trial.graph`, flat `ε = 0` density
  residue, holomorphic `zeroLift.point` on overlaps, and the chart-`i` transverse ray-origin slice
  for `E.readout`. Every clause is satisfied by the transcript constructed in Block I-A.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric
open scoped Topology BigOperators

/-! ## Audit-hardened V2 transverse jet equality predicates -/

/-- Equality of two `A_N`-valued functions on `MPt` up to spatial Taylor order `d` at the mark `0`,
with explicit `AnalyticAt ℂ` guards at `0` for every coefficient `l ≤ N`. -/
def SpatialJetEqAtMarkV2 (N d : ℕ) (f g : MPt → JetAlgebra N) : Prop :=
  (∀ l ≤ N,
    AnalyticAt ℂ (fun x => jetCoeff N (f x) l) 0 ∧
    AnalyticAt ℂ (fun x => jetCoeff N (g x) l) 0) ∧
  ∀ l ≤ N, ∀ m ≤ d,
    iteratedFDeriv ℂ m (fun x => jetCoeff N (f x) l) 0 =
      iteratedFDeriv ℂ m (fun x => jetCoeff N (g x) l) 0

/-- Audit-hardened order-`(N, d)` transverse jet agreement of two corrected finite stages `C₁, C₂`
(Proposition 5.9, manuscript L1159–1170): contact maps agree modulo `𝓘_Q^{d+1}` on an open
neighborhood `U ⊇ CompactModelSkyOverlap i j` inside `C₁.overlap i j ∩ C₂.overlap i j`, scalar
graphs and selected densities agree via `SpatialJetEqAtMarkV2`, and Cauchy states agree modulo
`𝓘_Q^{d+1}` on `k5Tube δ R`. -/
def StageTransverseJetEqV2 (N d : ℕ) (C₁ C₂ : GenerationStage N) : Prop :=
  ∃ (δ R : ℝ), 0 < δ ∧ 1 < R ∧
    (∀ i, k5Tube δ R ⊆ C₁.chart i ∩ C₂.chart i) ∧
    (∀ i j, ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
      U ⊆ C₁.overlap i j ∩ C₂.overlap i j ∧
      ∀ q : Fin 5,
        ContactNormalJetEq N d U (fun z => C₁.point i j z q) (fun z => C₂.point i j z q)) ∧
    (∀ i, ∀ q : K5Dir, ‖q‖ < R →
      SpatialJetEqAtMarkV2 N d (fun x => C₁.graph i x q) (fun x => C₂.graph i x q)) ∧
    SpatialJetEqAtMarkV2 N d C₁.density C₂.density ∧
    (∀ i, ∀ s : Fin 2,
      ContactNormalJetEq N d (k5Tube δ R) (fun z => C₁.cauchy i z s) (fun z => C₂.cauchy i z s))

/-- Audit-hardened order-`(N, d)` transverse jet agreement of two stored normalized tuples `X₁, X₂`
along the reference compact sky and marked central incidence (Proposition 5.9, L1159 & L1172),
with explicit `AnalyticAt ℂ` guards on all `iteratedFDeriv` clauses. -/
def StoredTupleTransverseJetEqV2 (N d : ℕ) (X₁ X₂ : StoredRayTuple (JetAlgebra N)) : Prop :=
  ∀ s : StoredRayComponent,
    match s with
    | .moser i false q =>
        ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
          ContactNormalJetEq N d (k5Tube δ R) (X₁ (.moser i false q)) (X₂ (.moser i false q))
    | .moser i true q =>
        ∀ l ≤ N, ∀ z : P9Pt, z ∈ StoredSkyCore (.moser i true q) →
          AnalyticAt ℂ (fun w : P9Pt => jetCoeff N (X₁ (.moser i true q) w) l) z ∧
          AnalyticAt ℂ (fun w : P9Pt => jetCoeff N (X₂ (.moser i true q) w) l) z ∧
          ∀ m ≤ d,
            iteratedFDeriv ℂ m (fun w : P9Pt => jetCoeff N (X₁ (.moser i true q) w) l) z =
              iteratedFDeriv ℂ m (fun w : P9Pt => jetCoeff N (X₂ (.moser i true q) w) l) z
    | .moserMultiplier i inv =>
        ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
          ContactNormalJetEq N d (k5Tube δ R)
            (X₁ (.moserMultiplier i inv)) (X₂ (.moserMultiplier i inv))
    | .contact i j q =>
        ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
          ContactNormalJetEq N d U (X₁ (.contact i j q)) (X₂ (.contact i j q))
    | .multiplier i j inv =>
        ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
          ContactNormalJetEq N d U (X₁ (.multiplier i j inv)) (X₂ (.multiplier i j inv))
    | .graph i =>
        ∀ q : K5Dir, ‖q‖ ≤ 1 →
          SpatialJetEqAtMarkV2 N d (fun x => X₁ (.graph i) (x, q)) (fun x => X₂ (.graph i) (x, q))
    | .graphBeforeEvaluation i =>
        ∀ q : K5Dir, ‖q‖ ≤ 1 →
          SpatialJetEqAtMarkV2 N d
            (fun x => X₁ (.graphBeforeEvaluation i) (x, q))
            (fun x => X₂ (.graphBeforeEvaluation i) (x, q))
    | .graphDirectionInverse i q' =>
        ∀ q : K5Dir, ‖q‖ ≤ 1 →
          SpatialJetEqAtMarkV2 N d
            (fun x => X₁ (.graphDirectionInverse i q') (x, q))
            (fun x => X₂ (.graphDirectionInverse i q') (x, q))
    | .evaluation inv q =>
        SpatialJetEqAtMarkV2 N d (X₁ (.evaluation inv q)) (X₂ (.evaluation inv q))
    | .density inv =>
        SpatialJetEqAtMarkV2 N d (X₁ (.density inv)) (X₂ (.density inv))
    | .cauchy i q =>
        ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
          ContactNormalJetEq N d (k5Tube δ R) (X₁ (.cauchy i q)) (X₂ (.cauchy i q))
    | .hit i j q =>
        ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
          ContactNormalJetEq N d U (X₁ (.hit i j q)) (X₂ (.hit i j q))
    | .hitTime i j =>
        ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
          ContactNormalJetEq N d U (X₁ (.hitTime i j)) (X₂ (.hitTime i j))
    | .optical i j inv a b =>
        ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
          ContactNormalJetEq N d U (X₁ (.optical i j inv a b)) (X₂ (.optical i j inv a b))
    | .affine i j q =>
        ∀ l ≤ N, ∀ z : P9Pt, CompactModelSkyOverlap i j z →
          AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (X₁ (.affine i j q) u) l) (z, 0) ∧
          AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (X₂ (.affine i j q) u) l) (z, 0) ∧
          ∀ m ≤ d,
            iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (X₁ (.affine i j q) u) l) (z, 0) =
              iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (X₂ (.affine i j q) u) l) (z, 0)

/-! ## Canonical `N = 0` first-lift contact Hamiltonian & fixed-trial-rule transcript contract -/

/-- Linear pairing of a spinor pair with the local angular coordinate in chart flag `s`. -/
def p59SpinLinearRead (s : Bool) (z : ℂ) (L : ℂ × ℂ) : ℂ :=
  if s then z * L.1 + L.2 else L.1 + z * L.2

/-- North-chart angular coordinate corresponding to flag `s`. -/
def p59SpinNorthAngle (s : Bool) (z : ℂ) : ℂ :=
  if s then z⁻¹ else z

/-- North-chart line-bundle weight corresponding to flag `s`. -/
def p59SpinNorthWeight (s : Bool) (z : ℂ) : ℂ :=
  if s then z else (1 : ℂ)

/-- Indicator `0` (`false`) / `1` (`true`) of a `ℙ¹` chart flag. -/
def p59SpinChartIndex (s : Bool) : ℂ :=
  if s then 1 else 0

/-- Pullback projection from the contact chart `σ` to the `T₀` (`neg = false`) or dual
(`neg = true`) 3D base chart. -/
def p59AmbientSpinFoot (neg : Bool) (σ : P1P1Chart) (z : P9Pt) : P9Base :=
  if neg then
    let e := -z 0 - z 2 * z 1 - z 4 * z 3
    let u := if σ.2 then z 3 else e
    let v := if σ.2 then e else z 3
    ![if σ.1 then u / z 2 else u, if σ.1 then v / z 2 else v, p59SpinNorthAngle σ.1 (z 2)]
  else
    let u := if σ.1 then z 1 else z 0
    let v := if σ.1 then z 0 else z 1
    ![if σ.2 then u / z 4 else u, if σ.2 then v / z 4 else v, p59SpinNorthAngle σ.2 (z 4)]

/-- Positive/negative bare-lift derivative pair evaluated on the 3D base chart. -/
def p59OriginalSpinPair (a : OriginalInputRep) (neg : Bool) (z : P9Base) : ℂ × ℂ :=
  if neg then
    let G := fun w : P9Base =>
      derivedDualClass (residueMinusArray (generationMinus a)) (![w 0, w 1], w 2)
    (-p9BaseD 1 G z, p9BaseD 0 G z)
  else
    let F := fun w : P9Base =>
      residueEncoderPlus (generationPlus a) (![w 0, w 1], w 2)
    (p9BaseD 1 F z, -p9BaseD 0 F z)

/-- Canonical first-order contact Hamiltonian lift determined by `(generationPlus a, generationMinus a)`
across all chart pairs `(i, j)` (exact algebraic lift constructed by `T_5_ft14_first_lift_stage_v1`
and Block I-A `S_5_9_family_s1_step_v1`). -/
def p59FirstLiftLog (a : OriginalInputRep) (i j : K5Chart) (z : P9Pt) : ℂ :=
  let σ := j.swap
  let τ := i.swap
  (p59SpinChartIndex τ.2 - p59SpinChartIndex σ.2) * p59SpinNorthWeight σ.2 (z 4) *
    p59SpinLinearRead σ.1 (z 2) (p59OriginalSpinPair a false (p59AmbientSpinFoot false σ z)) +
  (p59SpinChartIndex τ.1 - p59SpinChartIndex σ.1) * p59SpinNorthWeight σ.1 (z 2) *
    p59SpinLinearRead σ.2 (z 4) (p59OriginalSpinPair a true (p59AmbientSpinFoot true σ z))

/-- Minimal fixed-trial-rule §5 execution contract (manuscript L1082–1086 & Proposition 5.9,
L1159–1170) eliminating all raw-gauge freedoms left unconstrained by `HasStrictSec5ExecutionTranscriptV2`:
1. canonical `N = 0` first-order lift `p59FirstLiftLog` on all independent pairs;
2. four-evaluation normalization and flat `ε = 0` residue on both `stage.graph` and `trial.graph`,
   together with flat `ε = 0` residue of `stage.density`;
3. holomorphic `zeroLift.point` with flat `ε = 0` residue on `next.overlap`;
4. chart-`i` transverse ray-origin slice (`x (p1Other i.2, p1Other i.1) = 0 mod ε^{N+1}`,
   `rayPoint 0 i z 0 = ft2RayBase i z`, `rayDir 0 i z 0 = (z 2, z 4)`) for `E.readout`.
Every clause is directly satisfied by the transcript constructed in Block I-A. -/
def HasFixedRuleSec5Transcript {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k) : Prop :=
  HasStrictSec5ExecutionTranscriptV2 P a E ∧
  HasAnalyticSec5Readouts a E ∧
  HasMarkedReadoutMetrics a E ∧
  HasSec5TranscriptSupplementCore P a E ∧
  ∀ p ∈ a.base,
    (∀ i j, P.independent i j → ∀ z ∈ (E.stage 1 p).overlap j i,
      (E.zeroLift 0 p).logCoeff i j 1 z = p59FirstLiftLog (a.input p) i j z) ∧
    ∀ N : ℕ,
      (∀ x ∈ Metric.ball (0 : MPt) (E.readout N p).pointRadius,
        residue N ((E.stage N p).density x) = 1 ∧
        (∀ i (q : K5Dir), ‖q‖ < (E.readout N p).directionRadius →
          residue N ((E.stage N p).graph i x q) = ft2FlatScalar i x q) ∧
        ∀ a₁ b₁ : Bool,
          (E.stage N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
      (∀ x ∈ Metric.ball (0 : MPt) (E.trialReadout N p).pointRadius,
        (∀ i (q : K5Dir), ‖q‖ < (E.trialReadout N p).directionRadius →
          residue (N + 1) ((E.trial N p).graph i x q) = ft2FlatScalar i x q) ∧
        ∀ a₁ b₁ : Bool,
          (E.trial N p).graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
      (∀ i j,
        (∀ q : Fin 5, JetHolomorphicOn (N + 1) (fun z => (E.zeroLift N p).point i j z q)
          ((E.stage (N + 1) p).overlap i j)) ∧
        ∀ z ∈ (E.stage (N + 1) p).overlap i j,
          (fun q => residue (N + 1) ((E.zeroLift N p).point i j z q)) = k5Transition i j z) ∧
      (∀ i, ∀ z ∈ (E.stage N p).chart i,
        (E.readout N p).lift.rayPoint 0 i z 0 = ft2RayBase i z ∧
        (E.readout N p).lift.rayDir 0 i z 0 = (z 2, z 4) ∧
        jetTrunc N (fun ε => (E.readout N p).lift.rayPoint ε i z 0 (p1Other i.2, p1Other i.1)) = 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
