module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_strict_source_tractor_v2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Part I Interfaces: Proposition 5.9 and Option B-2 (N1 & N2)

Pure definition card (zero proof terms) separated from the Part I portion of
`D_6_gap_interfaces_v1`:

* `HasFamilyUniformSec5TranscriptV2`: upgrades `HasStrictSec5ExecutionTranscriptV2` +
  `HasAnalyticSec5Readouts` + `HasMarkedReadoutMetrics` with stage-wise local `p`-uniformity
  and joint `(p, ε, x)`-analyticity of stage tubes, readouts, `rawMetric`, and `density`
  (closing audit A-6 / M4 for a `W`-free construction of `F.jointCore N s`).
* `IsFullFiniteSourceNormalizationV2`: Option B-2 finite-side normalization uniting all v10
  launch clauses (`IsLaunchChartNormalization`, `IsActualCentralStorage`,
  `IsPushedForwardSkies`, `IsConjugateNormalizedOverlaps`, `IsLaunchFreshStoredOptics`,
  `CentralDirectionStorage`, `CentralHitTimeStorage`) with all restored v9 clauses from
  `D_2_4_generation_interfaces_v2`: full `IsFinitePhysicalRayTransport` (all 7 fields of
  `FiniteSourceMetricLift`), `IsFiniteRehitOpticalComparison` (direct raw-stage optical
  comparison), and `IsFiniteStoredCauchySection N Y normalized` (modulo-`ε^{N+1}` gluing,
  mathematically faithful to off-shell non-Einstein `L.metric`).
* `ContactNormalJetEq`, `SpatialJetEqAtMark`, `StageTransverseJetEq`, and
  `StoredTupleTransverseJetEq`: order-`(N, d)` transverse jet equality along the reference
  compact sky `k5Sky` (normal ideal `k5Ideal U (d + 1)`) and marked central incidence
  (Proposition 5.9, manuscript L1159–1172).

Manuscript: `source/paper-v1.0/manuscript.md`, §5.9 (L1155–1175), §6.2–6.3 (L1245, L1283).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology BigOperators

/-- Stage-wise local `p`-uniformity and joint `(p, ε, x)`-analyticity of the V2 strict §5
execution transcript (closing audit A-6 / M4 so that `W`-free finite-side normalization N1 can
build open joint cores `F.jointCore N s` directly from `E.readout N p`). -/
def HasFamilyUniformSec5TranscriptV2 {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k) : Prop :=
  HasStrictSec5ExecutionTranscriptV2 P a E ∧
  HasAnalyticSec5Readouts a E ∧
  HasMarkedReadoutMetrics a E ∧
  ∀ N : ℕ, ∃ (U : Set (GenerationParam k)) (rPt rDir δTube RTube : ℝ),
    IsOpen U ∧ a.retained ⊆ U ∧ U ⊆ a.base ∧
    0 < rPt ∧ 1 < rDir ∧ 0 < δTube ∧ 1 < RTube ∧
    (∀ p ∈ U,
      rPt ≤ (E.readout N p).pointRadius ∧
      rDir ≤ (E.readout N p).directionRadius ∧
      ∀ i, k5Tube δTube RTube ⊆ (E.stage N p).chart i) ∧
    (∀ a₁ b₁ : Index, ∃ η : ℝ, 0 < η ∧
      AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt =>
          (E.readout N v.1).lift.rawMetric v.2.1 v.2.2 a₁ b₁)
        (U ×ˢ (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) rPt))) ∧
    (∃ η : ℝ, 0 < η ∧
      AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt =>
          (E.readout N v.1).lift.density v.2.1 v.2.2)
        (U ×ˢ (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) rPt)))

/-- Option B-2 full finite-side normalization (N1 + N2): restores all 7 fields of
`FiniteSourceMetricLift` via full v9 `IsFinitePhysicalRayTransport`, direct raw-stage comparison
`IsFiniteRehitOpticalComparison`, and modulo-`ε^{N+1}` section gluing `IsFiniteStoredCauchySection`
(faithful to off-shell `L.metric` whose physical optical potential is `O(ε^{N+1})`), alongside all
v10 launch clauses. -/
def IsFullFiniteSourceNormalizationV2 {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (F : FiniteGenerationNormalization k) : Prop :=
  (IsOpen F.nearby ∧ a.retained ⊆ F.nearby ∧ F.nearby ⊆ a.base) ∧
  (∀ N s, IsOpen (F.jointCore N s) ∧ F.nearby ×ˢ StoredSkyCore s ⊆ F.jointCore N s ∧
    ∀ z ∈ F.jointCore N s, z.1 ∈ F.nearby ∧ z.2 ∈ (F.domain N z.1).core s) ∧
  ∀ N p, p ∈ F.nearby →
    HasCommonSkyBuffer (F.domain N p) ∧
    IsFiniteGenerationMetric N (a.label p) (a.input p) (F.formalMetric N p) ∧
    ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow) (normalized : ℂ → RayTuple K5Chart)
      (Y : ℂ → StoredRayTuple ℂ),
      let physical := generationPhysicalRay P (a.label p) L A
      L.toRawSourceOpticalLift = (E.readout N p).lift ∧
      (F.domain N p).pointRadius ≤ (E.readout N p).pointRadius ∧
      (F.domain N p).directionRadius ≤ (E.readout N p).directionRadius ∧
      -- Restored v9 full physical ray transport (all 7 unused fields of `FiniteSourceMetricLift`)
      IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) (F.domain N p) L A (E.readout N p) ∧
      -- Restored v9 direct raw-stage rehit optical comparison
      IsFiniteRehitOpticalComparison (E.stage N p) L Y normalized ∧
      -- Restored v9 modulo-`ε^{N+1}` stored Cauchy section gluing (off-shell faithful, L1283)
      IsFiniteStoredCauchySection N Y normalized ∧
      IsActualCentralStorage (F.domain N p) (Y 0) (normalized 0) ∧
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 (F.domain N p)
        (fun _ => Y) s) ∧
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        IsPrescribedMoser P (generationRayForms (physical ε)) (F.domain N p) (Y ε) ∧
        IsLaunchChartNormalization P (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
        IsPrescribedAuxiliaryMetric (F.domain N p) (Y ε) (L.metric ε) ∧
        IsStoredRayGeometry (F.domain N p) (Y ε) (normalized ε) ∧
        IsLaunchFreshStoredOptics P (F.domain N p) (Y ε) (normalized ε) (L.metric ε) ∧
        IsActualCentralStorage (F.domain N p) (Y ε) (normalized ε) ∧
        IsPushedForwardSkies (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
        IsConjugateNormalizedOverlaps (F.domain N p) (Y ε) (physical ε) (normalized ε) ∧
        CentralDirectionStorage (Y ε) ∧
        CentralHitTimeStorage (F.domain N p) (Y ε)) ∧
      (∀ i j d,
        ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
          (∀ᶠ ε in 𝓝 (0 : ℂ),
            ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
          MvPowerSeries.coeff d (F.formalMetric N p i j) =
            jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) ∧
      ∀ s x, x ∈ (F.domain N p).core s → F.X N p s x = jetTrunc N (fun ε => Y ε s x)

/-- Equality of two `A_N`-valued functions on a five-chart open neighborhood up to normal jet
order `d` along the reference compact sky `k5Sky` (difference lies in `𝓘_Q^{d+1}`, L1159). -/
def ContactNormalJetEq (N d : ℕ) (U : Set P9Pt) (f g : P9Pt → JetAlgebra N) : Prop :=
  ∀ l ≤ N, (fun z => jetCoeff N (f z - g z) l) ∈ k5Ideal U (d + 1)

/-- Equality of two `A_N`-valued functions on `MPt` up to spatial Taylor order `d` at the mark `0`. -/
def SpatialJetEqAtMark (N d : ℕ) (f g : MPt → JetAlgebra N) : Prop :=
  ∀ l ≤ N, ∀ m ≤ d,
    iteratedFDeriv ℂ m (fun x => jetCoeff N (f x) l) 0 =
      iteratedFDeriv ℂ m (fun x => jetCoeff N (g x) l) 0

/-- Order-`(N, d)` transverse jet agreement of two corrected finite stages `C₁, C₂` (Proposition
5.9, L1159–1170): contact maps, scalar graphs, selected densities, and Cauchy states agree modulo
the `(d + 1)`-st power of the normal/marked ideal on a common neighborhood of the reference sky. -/
def StageTransverseJetEq (N d : ℕ) (C₁ C₂ : GenerationStage N) : Prop :=
  ∃ (δ R r : ℝ), 0 < δ ∧ 1 < R ∧ 0 < r ∧
    (∀ i, k5Tube δ R ⊆ C₁.chart i ∩ C₂.chart i) ∧
    (∀ i j, ∀ q : Fin 5,
      ContactNormalJetEq N d
        (C₁.overlap i j ∩ C₂.overlap i j) (fun z => C₁.point i j z q) (fun z => C₂.point i j z q)) ∧
    (∀ i, ∀ q : K5Dir, ‖q‖ < R →
      SpatialJetEqAtMark N d (fun x => C₁.graph i x q) (fun x => C₂.graph i x q)) ∧
    SpatialJetEqAtMark N d C₁.density C₂.density ∧
    (∀ i, ∀ s : Fin 2,
      ContactNormalJetEq N d (k5Tube δ R) (fun z => C₁.cauchy i z s) (fun z => C₂.cauchy i z s))

/-- Order-`(N, d)` transverse jet agreement of two stored normalized tuples `X₁, X₂` along the
reference compact sky / marked central incidence (Proposition 5.9, L1159 & L1172). -/
def StoredTupleTransverseJetEq (N d : ℕ) (X₁ X₂ : StoredRayTuple (JetAlgebra N)) : Prop :=
  (∀ s : StoredRayComponent,
    match s with
    | .moser i false q =>
        ∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
          ContactNormalJetEq N d (k5Tube δ R) (X₁ (.moser i false q)) (X₂ (.moser i false q))
    | .moser i true q =>
        ∀ l ≤ N, ∀ m ≤ d, ∀ z : P9Pt, z ∈ StoredSkyCore (.moser i true q) →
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
          SpatialJetEqAtMark N d (fun x => X₁ (.graph i) (x, q)) (fun x => X₂ (.graph i) (x, q))
    | .graphBeforeEvaluation i =>
        ∀ q : K5Dir, ‖q‖ ≤ 1 →
          SpatialJetEqAtMark N d
            (fun x => X₁ (.graphBeforeEvaluation i) (x, q))
            (fun x => X₂ (.graphBeforeEvaluation i) (x, q))
    | .graphDirectionInverse i q' =>
        ∀ q : K5Dir, ‖q‖ ≤ 1 →
          SpatialJetEqAtMark N d
            (fun x => X₁ (.graphDirectionInverse i q') (x, q))
            (fun x => X₂ (.graphDirectionInverse i q') (x, q))
    | .evaluation inv q =>
        SpatialJetEqAtMark N d (X₁ (.evaluation inv q)) (X₂ (.evaluation inv q))
    | .density inv =>
        SpatialJetEqAtMark N d (X₁ (.density inv)) (X₂ (.density inv))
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
        ∀ l ≤ N, ∀ m ≤ d, ∀ z : P9Pt, CompactModelSkyOverlap i j z →
          iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (X₁ (.affine i j q) u) l) (z, 0) =
            iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (X₂ (.affine i j q) u) l) (z, 0))

end ProjectiveTwistorEinsteinGerms.Cards

end
