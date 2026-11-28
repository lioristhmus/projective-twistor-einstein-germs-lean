module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_chart_defs_v2

/-!
# Block I-B Off-Shell General-Metric Normalizer Definitions (Section 5, Prop 5.9 / Option B-2, v1)

Pure definition card (zero proof terms) supporting Block I-B (Checkpoint 2):
* `IsMarkedRadialNormalOn`: Einstein-free marked symmetric radial-geodesic-normal metric on
  `Metric.ball 0 ρ` (identical to `IsMarkedNormalEinsteinOn` with the Einstein equation omitted).
* `IsOffshellNormalDev`: family-uniform exact-marked geodesic-normal off-shell metric development
  `g_off`, exponential/normal coordinate maps `fromNormal`/`toNormal`, `rawGeodesic`, and formal
  metric `formalMetric` on `U ×ˢ ball 0 η ×ˢ ball 0 r`.
* `IsOffshellHitFlow`: family-uniform `IsHitFlowData`, `IsTractorTransportOn`, `IsHitTransition`,
  joint material sky branches, and flat `ε = 0` limits over `Ω = U ×ˢ ball 0 η`.
* `IsOffshellMoserSupply`: general-metric `W`-free real-time Moser contact flow supply on
  `Ω ×ˢ k5Tube δ D` around compact `C ⊆ Ω`.
* `IsOffshellStageNormalization`: stage-`N` off-shell finite normalization bundle over `U₀ ×ˢ ball 0 η`
  delivering all v10 launch clauses, `IsFiniteStoredCauchySection N`, `StoredRayAnalyticOn` at
  `Tc = 0`, `IsFiniteGenerationMetric`, and all jointly analytic geometric/flow objects needed by
  Block I-C (N2) for `IsFinitePhysicalRayTransport` and `IsFiniteRehitOpticalComparison`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Einstein-free marked symmetric radial-geodesic-normal metric on `Metric.ball 0 ρ`. -/
def IsMarkedRadialNormalOn (g : MetricField) (ρ : ℝ) : Prop :=
  0 < ρ ∧ g 0 = FixedTangent.metric ∧
  ∀ x ∈ Metric.ball (0 : Point) ρ,
    (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) ∧
    (g x).det ≠ 0 ∧
    (∀ i j, g x i j = g x j i) ∧
    ∀ m : Index, (∑ a : Index, ∑ b : Index,
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m *
        x a * x b) = 0

/-- Family-uniform off-shell exact-marked geodesic-normal development of stage-`N` raw metrics
`g_raw(p, ε)` over an open parameter neighborhood `U₁` and amplitude/spatial radii `(η₁, r₁)`. -/
def IsOffshellNormalDev {k N : ℕ} (a : GenerationInput k) (U₁ : Set (GenerationParam k))
    (η₁ r₁ ρg Kg Tg : ℝ)
    (g_raw g_off : GenerationParam k → ℂ → MetricField)
    (fromNormal toNormal : GenerationParam k → ℂ → MPt → MPt)
    (rawGeodesic : GenerationParam k → ℂ → Point → Point → ℂ → Point)
    (formalMetric : GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N)) : Prop :=
  IsOpen U₁ ∧ 0 < η₁ ∧ 0 < r₁ ∧ 0 < ρg ∧ 0 < Kg ∧ 1 < Tg ∧
  (∀ i j, AnalyticOnNhd ℂ
    (fun v : (GenerationParam k × ℂ) × Point => g_off v.1.1 v.1.2 v.2 i j)
    ((U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : Point) r₁)) ∧
  AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × MPt => fromNormal v.1.1 v.1.2 v.2)
    ((U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : MPt) r₁) ∧
  AnalyticOnNhd ℂ (fun v : (GenerationParam k × ℂ) × MPt => toNormal v.1.1 v.1.2 v.2)
    ((U₁ ×ˢ ball (0 : ℂ) η₁) ×ˢ ball (0 : MPt) r₁) ∧
  (∀ p ∈ U₁, ∀ x ∈ ball (0 : Point) r₁,
    g_off p 0 x = FixedTangent.metric ∧ fromNormal p 0 x = x ∧ toNormal p 0 x = x) ∧
  (∀ p ∈ U₁, ∀ ε ∈ ball (0 : ℂ) η₁,
    IsMarkedRadialNormalOn (g_off p ε) r₁ ∧
    fromNormal p ε 0 = 0 ∧ toNormal p ε 0 = 0 ∧
    (∀ x ∈ ball (0 : MPt) r₁,
      toNormal p ε (fromNormal p ε x) = x ∧ fromNormal p ε (toNormal p ε x) = x) ∧
    (∀ x ∈ ball (0 : MPt) r₁, ∀ i j : Index,
      ActualNonlinearMetricPullback.pullback (fromNormal p ε) (g_raw p ε) x i j = g_off p ε x i j ∧
      ActualNonlinearMetricPullback.pullback (toNormal p ε) (g_off p ε) x i j = g_raw p ε x i j)) ∧
  (∀ p ∈ U₁,
    IsFiniteGenerationMetric N (a.label p) (a.input p) (formalMetric p) ∧
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsGeodesicFlowOn (g_raw p ε) ρg Kg Tg (rawGeodesic p ε)) ∧
    (∀ x ∈ ball (0 : MPt) (min r₁ Kg), ∀ q : Index,
      jetTrunc N (fun ε => fromNormal p ε x q) = jetTrunc N (fun ε => rawGeodesic p ε 0 x 1 q) ∧
      jetTrunc N (fun ε => toNormal p ε (fromNormal p ε x) q) = algebraMap ℂ _ (x q) ∧
      jetTrunc N (fun ε => fromNormal p ε (toNormal p ε x) q) = algebraMap ℂ _ (x q)) ∧
    (∀ q : Index,
      jetTrunc N (fun ε => fromNormal p ε 0 q) = 0 ∧
      jetTrunc N (fun ε => toNormal p ε 0 q) = 0) ∧
    (∀ v : MPt, ∀ q : Index,
      jetTrunc N (fun ε => fderiv ℂ (fromNormal p ε) 0 v q) = algebraMap ℂ _ (v q) ∧
      jetTrunc N (fun ε => fderiv ℂ (toNormal p ε) 0 v q) = algebraMap ℂ _ (v q)) ∧
    (∀ x ∈ ball (0 : MPt) r₁, ∀ i j : Index,
      jetTrunc N (fun ε => generationRicci (g_off p ε) x i j) =
        jetTrunc N (fun ε => (ε * a.label p) * g_off p ε x i j)) ∧
    (∀ i j d,
      ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
        (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (g_off p ε) h) ∧
        MvPowerSeries.coeff d (formalMetric p i j) =
          jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))))

/-- Family-uniform off-shell hit flow, initialized tractor transport, hit transitions, joint
material sky branches, and flat `ε = 0` limits over `Ω = U₁ ×ˢ ball 0 η₁`. -/
def IsOffshellHitFlow {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (U₁ : Set (GenerationParam k)) (η₁ ρ₀ R_hit T_hit : ℝ)
    (g_off : GenerationParam k → ℂ → MetricField)
    (F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ)
    (γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
    (A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  let Ω : Set (GenerationParam k × ℂ) := U₁ ×ˢ ball (0 : ℂ) η₁
  IsOpen U₁ ∧ 0 < η₁ ∧ 0 < R_hit ∧ 3 * R_hit ≤ T_hit ∧ R_hit < ρ₀ ∧
  (∀ i j, AnalyticOnNhd ℂ (fun q => F_hit q i j) (Ω ×ˢ ball (0 : Point) R_hit)) ∧
  AnalyticOnNhd ℂ γ_hit (Ω ×ˢ flowDom R_hit 5 T_hit) ∧
  (∀ l m, AnalyticOnNhd ℂ (fun q => A_tr q l m) (Ω ×ˢ flowDom R_hit 5 T_hit)) ∧
  (∀ i, AnalyticOnNhd ℂ (materialSkyBranch F_hit γ_hit T_hit R_hit (P.physicalChart i))
    (materialSkyDomain Ω R_hit)) ∧
  (∀ p ∈ U₁, ∀ x ∈ ball (0 : Point) R_hit, F_hit ((p, 0), x) = 1) ∧
  (∀ p ∈ U₁, ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit,
    γ_hit ((p, 0), x, v, t) = x + t • v) ∧
  ∀ q ∈ Ω,
    IsHitFlowData (g_off q.1 q.2) (fun x => F_hit (q, x))
      (fun x v t => γ_hit (q, x, v, t)) ρ₀ R_hit 5 T_hit ∧
    IsTractorTransportOn (q.2 * a.label q.1) (g_off q.1 q.2) R_hit 5 T_hit
      (fun x v t => γ_hit (q, x, v, t)) (fun x v t => A_tr (q, x, v, t)) ∧
    IsHitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
      T_hit R_hit P.physicalChart
      (hitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        T_hit R_hit P.physicalChart)

/-- General-metric `W`-free real-time Moser contact flow supply on `Ω ×ˢ k5Tube δ D` around a
compact parameter set `C ⊆ Ω`. -/
def IsOffshellMoserSupply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : GenerationPresentation) (Ω C : Set E)
    (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
    (δ D : ℝ) (M : K5Chart → E × P9Pt → P9Pt) (μ : K5Chart → E × P9Pt → ℂ) : Prop :=
  IsOpen Ω ∧ C ⊆ Ω ∧ 0 < δ ∧ 1 < D ∧
  (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube δ D)) ∧
  (∀ i, AnalyticOnNhd ℂ (μ i) (Ω ×ˢ k5Tube δ D)) ∧
  IsJointPhysicalContactEndpoint (P := P) (F := F) (M := M) (O := fun _ => Ω ×ˢ k5Tube δ D) g μ ∧
  (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube δ D ∩ k5Sky,
    M i (p, z) = generationFlatToPhysical z ∧
    fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z) ∧
  ∀ p ∈ Ω,
    ∃ flow field : K5Chart → ℝ → P9Pt → P9Pt,
      ∀ i, ∀ z ∈ k5Tube δ D,
        flow i 0 z = z ∧ P.toPhysical i (flow i 1 z) = M i (p, z) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let u := flow i t z
          let α := hilbertForm (g p) (fun y => F (p, y)) P.physicalChart
          let physicalForm := fun w =>
            (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp
              (fderiv ℂ (P.toPhysical i) w)
          let form := fun w => k5AlphaCLM w + (t : ℂ) • (physicalForm w - k5AlphaCLM w)
          P.fromPhysical i (P.toPhysical i u) = u ∧
          HasDerivAt (fun s => flow i s z) (field i t u) t ∧
          form u (field i t u) = 0 ∧
          ∀ v : P9Pt, form u v = 0 →
            formDeriv form u (field i t u) v = -(physicalForm u - k5AlphaCLM u) v

/-- Complete Block I-B off-shell stage-`N` finite normalization data over an open precompact
parameter neighborhood `U₀` (everything in `IsFullFiniteSourceNormalizationV2` except the two
Block I-C N2 clauses `IsFinitePhysicalRayTransport` and `IsFiniteRehitOpticalComparison`,
together with all jointly analytic metric/flow witnesses needed by Block I-C). -/
def IsOffshellStageNormalization {k N : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (U₀ : Set (GenerationParam k)) (S_N : GenerationParam k → GenerationStage N × SourceStageReadout)
    (D_N : GenerationDomains) (η_N ρ₀ R_hit T_hit ρg Kg Tg : ℝ)
    (g_off : GenerationParam k → ℂ → MetricField)
    (fromNormal toNormal : GenerationParam k → ℂ → MPt → MPt)
    (rawGeodesic : GenerationParam k → ℂ → Point → Point → ℂ → Point)
    (F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ)
    (γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point)
    (A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (formalMetric : GenerationParam k → FormalNormalMetric.Metric (JetAlgebra N))
    (normalized : GenerationParam k → ℂ → RayTuple K5Chart)
    (Y : GenerationParam k → ℂ → StoredRayTuple ℂ) : Prop :=
  IsOpen U₀ ∧ 0 < η_N ∧
  HasCommonSkyBuffer D_N ∧
  (∀ s, StoredSkyCore s ⊆ D_N.core s) ∧
  (∀ p ∈ U₀, D_N.pointRadius ≤ (S_N p).2.pointRadius ∧
    D_N.directionRadius ≤ (S_N p).2.directionRadius) ∧
  IsOffshellNormalDev a U₀ η_N ρ₀ ρg Kg Tg (fun p => (S_N p).2.lift.rawMetric)
    g_off fromNormal toNormal rawGeodesic formalMetric ∧
  IsOffshellHitFlow P a U₀ η_N ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr ∧
  (∀ s, StoredRayAnalyticOn U₀ 0 D_N Y s) ∧
  ∀ p ∈ U₀,
    let physical : ℂ → RayTuple K5Chart := fun ε =>
      generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
        (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit
    IsFiniteStoredCauchySection N (Y p) (normalized p) ∧
    IsActualCentralStorage D_N (Y p 0) (normalized p 0) ∧
    (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D_N (fun _ => Y p) s) ∧
    ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (physical ε)) D_N (Y p ε) ∧
      IsLaunchChartNormalization P D_N (Y p ε) (physical ε) (normalized p ε) ∧
      IsPrescribedAuxiliaryMetric D_N (Y p ε) (g_off p ε) ∧
      IsStoredRayGeometry D_N (Y p ε) (normalized p ε) ∧
      IsLaunchFreshStoredOptics P D_N (Y p ε) (normalized p ε) (g_off p ε) ∧
      IsActualCentralStorage D_N (Y p ε) (normalized p ε) ∧
      IsPushedForwardSkies D_N (Y p ε) (physical ε) (normalized p ε) ∧
      IsConjugateNormalizedOverlaps D_N (Y p ε) (physical ε) (normalized p ε) ∧
      CentralDirectionStorage (Y p ε) ∧
      CentralHitTimeStorage D_N (Y p ε)

end ProjectiveTwistorEinsteinGerms.Cards

end
