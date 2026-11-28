module

public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameConnection
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinConnectionAlgebra
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_4_normal_prolongation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_option_b2_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice

/-!
# Section 6.3 Definitions: Initialized Radial Spin Frame and Finite Six-Component Tractor Prolongation (`D_6_3_section_spin_defs_v1`)

Pure definition card (zero proof terms; zero `T_*`, `C_*`, or `S_*` imports; all imported project
modules are in the verified `p41l32` profile) defining:

1. **Priority 3 (Plan A — Radial `SL(2,ℂ) × SL(2,ℂ)` Spin Frame)**:
   - `spinTensorMatrix`: Kronecker product `(P, Q) ↦ (i, j) ↦ P i.1 j.1 * Q i.2 j.2` (definitionally
     equal to `ActualSolderRadialFrameCalculus.tensorMatrix`).
   - `spinUnprimed` / `spinPrimed`: the two half-partial traces `alpha` / `beta` of
     `MetricFrameConnection.frameConnection` (definitionally equal to
     `ActualSpinConnection.unprimed` / `ActualSpinConnection.primed`).
   - `spinInducedFrame`: the tangent frame `x ↦ solderMatrix (g x) * spinTensorMatrix (Sp x) (Sm x)`.
   - `IsInitializedRadialSpinFrameOn`: base-identity-initialized radial `SL(2,ℂ) × SL(2,ℂ)` spin
     frame `(Sp, Sm)` on `Metric.ball (0 : Point) R`, satisfying admissibility, entrywise
     analyticity, `det = 1`, radial parallel transport `HasDerivWithinAt` on `[0, 1]`, radial
     `fderiv` Euler equations for `spinUnprimed` / `spinPrimed`, and exact binding
     `spinInducedFrame g Sp Sm x = F x` on the ball.
   - `RayTupleEqOnDomain`: exact agreement of all 11 components of `generationRayTupleWithFrame`
     on their full geometric domains (`U`, `O`, `φ` on `U`, `α` on `U`, `c` and `G` on `O`, `Q` on
     `Metric.ball 0 r`, and `H, I, Y, T` globally).

2. **Priority 2 (Six-Component Normal Tractor Prolongation & `normalized'` Bundle Completion)**:
   - `normalizedTractorCompletion`: equips a normalized `RayTuple K5Chart` with the true rank-6
     tractor bundle slots 7–11 `(G, H, I, Y_pos, T)` pulled back from `physical` via
     `storedMoser Y i false`, leaving slots 1–6 untouched.
   - `IsFiniteSixComponentProlongationWitness`, `IsFiniteRehitCauchyPushforward`,
     `HasFiniteSixComponentSectionProlongationCore`, and
     `HasFiniteSixComponentSectionProlongation`: full Priority 2 specification on a common marked
     ball `Metric.ball (0 : MPt) rSec`, modulo `ε^(N+1)`, preserving the exact same `F.X`,
     `F.domain`, and `F.formalMetric`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-! ### Part 1: Initialized Radial Spin Frame Definitions (Priority 3) -/

/-- The tensor product `P ⊗ Q` on four-vector indices `Index = SpinIndex × SpinIndex`
(definitionally equal to `ActualSolderRadialFrameCalculus.tensorMatrix`). -/
def spinTensorMatrix (P Q : SpinConnectionAlgebra.SpinMatrix) : Matrix Index Index ℂ :=
  fun i j => P i.1 j.1 * Q i.2 j.2

/-- The unprimed `𝔰𝔩(2,ℂ)` spin connection `alpha (frameConnection g inverse x a)`
(definitionally equal to `ActualSpinConnection.unprimed`). -/
def spinUnprimed (g inverse : MetricField) (x : Point) (a : Index) :
    SpinConnectionAlgebra.SpinMatrix :=
  SpinConnectionAlgebra.alpha (MetricFrameConnection.frameConnection g inverse x a)

/-- The primed `𝔰𝔩(2,ℂ)` spin connection `beta (frameConnection g inverse x a)`
(definitionally equal to `ActualSpinConnection.primed`). -/
def spinPrimed (g inverse : MetricField) (x : Point) (a : Index) :
    SpinConnectionAlgebra.SpinMatrix :=
  SpinConnectionAlgebra.beta (MetricFrameConnection.frameConnection g inverse x a)

/-- The tangent frame field induced by a pair of `SL(2,ℂ)` spin frame fields `(Sp, Sm)` via the
metric solder `solderMatrix (g x) * spinTensorMatrix (Sp x) (Sm x)`. -/
def spinInducedFrame (g : MetricField)
    (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix) : Point → Matrix Index Index ℂ :=
  fun x => MetricFrameConnection.solderMatrix (g x) * spinTensorMatrix (Sp x) (Sm x)

/-- Base-identity-initialized radial `SL(2,ℂ) × SL(2,ℂ)` spin frame `(Sp, Sm)` on
`Metric.ball (0 : Point) R` for a metric field `g`, strictly bound to an actual frame `F` via
`solderMatrix (g x) * spinTensorMatrix (Sp x) (Sm x) = F x` on the ball. -/
def IsInitializedRadialSpinFrameOn (g : MetricField) (R : ℝ)
    (F : Point → Matrix Index Index ℂ)
    (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix) : Prop :=
  0 < R ∧
  Sp 0 = 1 ∧ Sm 0 = 1 ∧
  ∀ x ∈ Metric.ball (0 : Point) R,
    IndefiniteMetricFrame.Admissible (g x) ∧
    (∀ i j : SpinIndex, AnalyticAt ℂ (fun z => Sp z i j) x) ∧
    (∀ i j : SpinIndex, AnalyticAt ℂ (fun z => Sm z i j) x) ∧
    (Sp x).det = 1 ∧ (Sm x).det = 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : SpinIndex,
      HasDerivWithinAt (fun s : ℝ => Sp ((s : ℂ) • x) i j)
        (-((∑ a : Index, x a • spinUnprimed g
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) ((t : ℂ) • x) a *
            Sp ((t : ℂ) • x)) i j))
        (Set.Icc (0 : ℝ) 1) t ∧
      HasDerivWithinAt (fun s : ℝ => Sm ((s : ℂ) • x) i j)
        (-((∑ a : Index, x a • spinPrimed g
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) ((t : ℂ) • x) a *
            Sm ((t : ℂ) • x)) i j))
        (Set.Icc (0 : ℝ) 1) t) ∧
    (∀ i j : SpinIndex,
      fderiv ℂ (fun z => Sp z i j) x x =
        -((∑ a : Index, x a • spinUnprimed g
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a * Sp x) i j) ∧
      fderiv ℂ (fun z => Sm z i j) x x =
        -((∑ a : Index, x a • spinPrimed g
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a * Sm x) i j)) ∧
    MetricFrameConnection.solderMatrix (g x) * spinTensorMatrix (Sp x) (Sm x) = F x

/-- Exact agreement of all 11 components of two `RayTuple K5Chart` objects on their full geometric
domains at chart/sky radius `r`: chart sets `U`, overlap sets `O`, transitions `φ` and contact
forms `α` on `U`, contact scales `c` and tractor transitions `G` on `O` (whenever the transition
lands in the target chart), sky maps `Q` on `Metric.ball (0 : Point) r`, and the bundle data
`(H, I, Y, T)` globally. -/
def RayTupleEqOnDomain (r : ℝ) (S₁ S₂ : RayTuple K5Chart) : Prop :=
  match S₁, S₂ with
  | (U₁, O₁, φ₁, α₁, c₁, Q₁, G₁, H₁, I₁, Y₁, T₁),
    (U₂, O₂, φ₂, α₂, c₂, Q₂, G₂, H₂, I₂, Y₂, T₂) =>
    U₁ = U₂ ∧ O₁ = O₂ ∧
    (∀ i j, ∀ w ∈ U₁ i, φ₁ i j w = φ₂ i j w) ∧
    (∀ i, ∀ w ∈ U₁ i, α₁ i w = α₂ i w) ∧
    (∀ i j, ∀ w ∈ O₁ i j, φ₁ i j w ∈ U₁ j → c₁ i j w = c₂ i j w ∧ G₁ i j w = G₂ i j w) ∧
    (∀ x ∈ Metric.ball (0 : MPt) r, ∀ a b z, Q₁ x a b z = Q₂ x a b z) ∧
    H₁ = H₂ ∧ I₁ = I₂ ∧ Y₁ = Y₂ ∧ T₁ = T₂

/-! ### Part 2: Normalized Tractor Bundle Completion and Six-Component Prolongation (Priority 2) -/

/-- Pull back the rank-6 tractor bundle slots 7–11 `(G, H, I, Y_pos, T)` of `physical` along the
stored Moser maps `M_i := storedMoser Y i false`, keeping the first six normalized incidence slots
`(U, O, φ, α, c, Q)` of `normalized` unchanged. -/
def normalizedTractorCompletion (Y : StoredRayTuple ℂ)
    (physical normalized : RayTuple K5Chart) : RayTuple K5Chart :=
  match physical, normalized with
  | (_, _, _, _, _, _, G₀, H₀, I₀, Y₀, T₀), (U, O, φ, α, c, Q, _, _, _, _, _) =>
    (U, O, φ, α, c, Q,
      fun i j z => G₀ i j (storedMoser Y i false z),
      fun i z => H₀ i (storedMoser Y i false z),
      fun i z => I₀ i (storedMoser Y i false z),
      fun i z => Y₀ i (storedMoser Y i false z),
      fun i z => T₀ i (storedMoser Y i false z))

/-- Witness-level six-component normal tractor prolongation and `normalized'` rank-6 tractor
bundle completion for a single finite stage `(N, p)` of `(P, a, E, F)`, preserving the exact same
`F.X N p`, `F.domain N p`, and `F.formalMetric N p` (modulo `ε^(N+1)`). -/
def IsFiniteSixComponentProlongationWitness {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (F : FiniteGenerationNormalization k) (N : ℕ) (p : GenerationParam k)
    (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
    (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ) : Prop :=
  let physical := generationPhysicalRay P (a.label p) L A
  let Λ := a.label p
  let g_aux : ℂ → MetricField := fun ε => generationAuxMetric (Y ε) (L.metric ε)
  let σ : ℂ → MPt → ℂ := fun ε => Y ε (.density false)
  let χ : ℂ → MPt → MPt := fun ε => storedEval (Y ε) true
  -- (0) Exact preservation of all `IsFullFiniteSourceNormalizationV2` witness clauses and `F.X`
  L.toRawSourceOpticalLift = (E.readout N p).lift ∧
  (F.domain N p).pointRadius ≤ (E.readout N p).pointRadius ∧
  (F.domain N p).directionRadius ≤ (E.readout N p).directionRadius ∧
  IsFinitePhysicalRayTransport P Λ (E.stage N p) (F.domain N p) L A (E.readout N p) ∧
  IsFiniteRehitOpticalComparison (E.stage N p) L Y normalized' ∧
  IsFiniteStoredCauchySection N Y normalized' ∧
  IsActualCentralStorage (F.domain N p) (Y 0) (normalized' 0) ∧
  (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 (F.domain N p)
    (fun _ => Y) s) ∧
  (∀ᶠ ε in 𝓝 (0 : ℂ),
    IsPrescribedMoser P (generationRayForms (physical ε)) (F.domain N p) (Y ε) ∧
    IsLaunchChartNormalization P (F.domain N p) (Y ε) (physical ε) (normalized' ε) ∧
    IsPrescribedAuxiliaryMetric (F.domain N p) (Y ε) (L.metric ε) ∧
    IsStoredRayGeometry (F.domain N p) (Y ε) (normalized' ε) ∧
    IsLaunchFreshStoredOptics P (F.domain N p) (Y ε) (normalized' ε) (L.metric ε) ∧
    IsActualCentralStorage (F.domain N p) (Y ε) (normalized' ε) ∧
    IsPushedForwardSkies (F.domain N p) (Y ε) (physical ε) (normalized' ε) ∧
    IsConjugateNormalizedOverlaps (F.domain N p) (Y ε) (physical ε) (normalized' ε) ∧
    CentralDirectionStorage (Y ε) ∧
    CentralHitTimeStorage (F.domain N p) (Y ε)) ∧
  (∀ i j d,
    ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) h) ∧
      MvPowerSeries.coeff d (F.formalMetric N p i j) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) ∧
  (∀ s x, x ∈ (F.domain N p).core s → F.X N p s x = jetTrunc N (fun ε => Y ε s x)) ∧
  -- (i) True rank-6 tractor bundle completion on slots 7–11 of `normalized'`
  (∀ ε, normalized' ε = normalizedTractorCompletion (Y ε) (physical ε) (normalized' ε)) ∧
  (∀ ε : ℂ, match normalized' ε with
    | (_, _, _, _, _, _, _, H_norm, I_norm, Y_norm, _) =>
      ∀ i, ∀ z ∈ (F.domain N p).chart i,
        H_norm i z = trFormMatAt FixedTangent.metric ∧
        I_norm i z = trI (ε * Λ) ∧
        Y_norm i z = trX ∧
        bundleForm (H_norm i z) (I_norm i z) (I_norm i z) = -(ε * Λ) / 3 ∧
        bundleForm (H_norm i z) (I_norm i z) (Y_norm i z) = 1 ∧
        bundleForm (H_norm i z) (Y_norm i z) (Y_norm i z) = 0 ∧
        bundleForm (H_norm i z) (I_norm i z) (I_norm i z) *
          bundleForm (H_norm i z) (Y_norm i z) (Y_norm i z) -
          bundleForm (H_norm i z) (I_norm i z) (Y_norm i z) *
          bundleForm (H_norm i z) (Y_norm i z) (I_norm i z) = -1) ∧
  (∀ i, ∀ z ∈ (E.stage N p).chart i, ∀ q : Fin 6,
    jetTrunc N (fun ε => match (E.readout N p).lift.raw ε with
      | (_, _, _, _, _, _, _, _, I_src, _, _) => ((L.bundleToPhysical ε i z).mulVec (I_src i z)) q) =
      jetTrunc N (fun ε => match physical ε with
        | (_, _, _, _, _, _, _, _, I_phys, _, _) => I_phys i (L.chartToPhysical ε i z) q) ∧
    jetTrunc N (fun ε => match physical ε with
      | (_, _, _, _, _, _, _, _, I_phys, _, _) => I_phys i (L.chartToPhysical ε i z) q) =
      jetTrunc N (fun ε => match normalized' ε with
        | (_, _, _, _, _, _, _, _, I_norm, _, _) =>
          I_norm i (storedMoser (Y ε) i true (L.chartToPhysical ε i z)) q)) ∧
  -- (ii) Common marked ball `ball (0 : MPt) rSec`: six-component prolongation, Einstein & free records
  ∃ rSec : ℝ, 0 < rSec ∧ rSec ≤ (F.domain N p).pointRadius ∧
    -- Marked value and `F.X (.density false)` agreement
    (∀ᶠ ε in 𝓝 (0 : ℂ), σ ε 0 = 1) ∧
    (∀ x ∈ Metric.ball (0 : MPt) rSec,
      F.X N p (.density false) x = jetTrunc N (fun ε => σ ε x) ∧
      -- Six-component equality mod `ε^(N+1)`
      (∀ q : Fin 6,
        jetTrunc N (fun ε => selectedAuxiliaryTractor (χ ε) (L.metric ε) (σ ε) (ε * Λ) x q) =
          jetTrunc N (fun ε => normalProlongationI (g_aux ε) (σ ε) x q)) ∧
      -- Middle 4-component gradient vs 1-component ray directional derivative
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        trMu (normalProlongationI (g_aux ε) (σ ε) x) = normalGradient (g_aux ε) (σ ε) x ∧
        ∀ v : MPt, metricPair (g_aux ε x) v (trMu (normalProlongationI (g_aux ε) (σ ε) x)) =
          fderiv ℂ (σ ε) x v) ∧
      -- Tractor norm = `-εΛ/3` mod `ε^(N+1)`
      jetTrunc N (fun ε => trFormAt (g_aux ε x)
        (normalProlongationI (g_aux ε) (σ ε) x)
        (normalProlongationI (g_aux ε) (σ ε) x)) =
        jetTrunc N (fun ε => -(ε * Λ) / 3) ∧
      -- Numerical scalar `λ_σ ≡ εΛ` mod `ε^(N+1)`
      jetTrunc N (fun ε => normalProlongationLambda (g_aux ε) (σ ε) x) =
        jetTrunc N (fun ε => ε * Λ) ∧
      -- Trace-free Hessian-Schouten vanishing mod `ε^(N+1)`
      (∀ a₁ b₁ : Index,
        jetTrunc N (fun ε => normalTraceFreeHessianSchouten (g_aux ε) (σ ε) x a₁ b₁) = 0) ∧
      -- Normal parallelism `normalTractorD ≡ 0` mod `ε^(N+1)`
      (∀ v : MPt, ∀ q : Fin 6,
        jetTrunc N (fun ε => normalTractorD (g_aux ε) (normalProlongationI (g_aux ε) (σ ε)) x v q) = 0) ∧
      -- Inverse scale change `≡ trI(εΛ)` mod `ε^(N+1)`
      (∀ q : Fin 6,
        jetTrunc N (fun ε => normalTractorScaleChange (g_aux ε) (fun y => (σ ε y)⁻¹) x
          (normalProlongationI (g_aux ε) (σ ε) x) q) =
          jetTrunc N (fun ε => trI (ε * Λ) q)) ∧
      -- Position pairing = `F.X N p (.density false) x`
      jetTrunc N (fun ε => trFormAt (g_aux ε x)
        (normalProlongationI (g_aux ε) (σ ε) x) trX) =
        F.X N p (.density false) x ∧
      -- Finite-order Einstein equation on `L.metric`
      (∀ a₁ b₁ : Index,
        jetTrunc N (fun ε => generationRicci (L.metric ε) x a₁ b₁) =
          jetTrunc N (fun ε => (ε * Λ) * L.metric ε x a₁ b₁)) ∧
      -- Spatial 2-jets of `F.X (.density false)` match the amplitude coefficients of `σ`
      (∀ l ≤ N, ∀ m ≤ 2,
        iteratedFDeriv ℂ m (fun y : MPt => jetCoeff N (F.X N p (.density false) y) l) x =
          iteratedFDeriv ℂ m (fun y : MPt => ampTaylorCoeff (fun ε => σ ε y) l) x)) ∧
    -- Connection of 4-component gradient `trMu I_σ` to 1-component ray Cauchy slope `Y(.cauchy i 1)`
    (∀ᶠ ε in 𝓝 (0 : ℂ), ∀ i : K5Chart, ∀ z : P9Pt,
      ∀ x_ray : ℂ → MPt,
        x_ray 0 ∈ Metric.ball (0 : MPt) rSec →
        DifferentiableAt ℂ x_ray 0 →
        (fun q => Y ε (.cauchy i q) z) = opticalCauchyJet (σ ε ∘ x_ray) 0 →
        Y ε (.cauchy i 0) z = σ ε (x_ray 0) ∧
        Y ε (.cauchy i 1) z =
          metricPair (g_aux ε (x_ray 0)) (deriv x_ray 0)
            (trMu (normalProlongationI (g_aux ε) (σ ε) (x_ray 0)))) ∧
    -- Complete free records of `L.metric` mod `ε^(N+1)` for all orders `r : ℕ`
    (∀ r a₁ j : ℕ,
      jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (ε * Λ) (L.metric ε) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residuePlusComp r (generationPlus (a.input p) r) a₁ j) ∧
      jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (ε * Λ) (L.metric ε) r) a₁ j) =
        parameter N * algebraMap ℂ _ (residueMinusComp r (generationMinus (a.input p) r) a₁ j)) ∧
    -- Metric spatial Taylor jets match `F.formalMetric N p`
    (∀ i j d,
      MvPowerSeries.coeff d (F.formalMetric N p i j) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d
          (spatialTaylorSlice (fun u : ℂ × Point => L.metric u.1 u.2 i j) ε)))

/-- Witness-level `C_Ω` ray Cauchy pushforward along the explicit rehit frame-change witness on
every chart point `z ∈ C.chart i`, together with the full single-chart rehit ray comparison,
analyticity, and invertibility of `frameChange`. (The companion overlap optical matrix conjugation
`storedOptical ≡ frameChange_j * finiteSourceOpticalMatrix * frameChange_i⁻¹` is simultaneously
certified by `IsFiniteRehitOpticalComparison` inside `IsFiniteSixComponentProlongationWitness`,
proved from the exact same `p59RehitTimeChange` / `p59RehitAngle` / `p59UnitOrOne` witness.) -/
def IsFiniteRehitCauchyPushforward {N : ℕ} (C : GenerationStage N)
    (L : FiniteSourceMetricLift) (Y : ℂ → StoredRayTuple ℂ)
    (normalized' : ℂ → RayTuple K5Chart) : Prop :=
  ∃ (timeChange : ℂ → K5Chart → P9Pt → ℂ → ℂ)
    (angle : ℂ → K5Chart → P9Pt → ℂ → ℂ × ℂ)
    (clockUnit rootUnit : ℂ → K5Chart → P9Pt → ℂˣ),
    let storedZ := fun ε i z => storedMoser (Y ε) i true (L.chartToPhysical ε i z)
    let normalizedPoint := fun ε i z t =>
      storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε i z t))
    let densityChange := fun ε i z t =>
      Y ε (.density false) (normalizedPoint ε i z t) / L.density ε (L.rayPoint ε i z t)
    let frameChange := fun ε i z =>
      let t := L.physicalHitTime ε i z
      opticalJetChange (clockUnit ε i z) (rootUnit ε i z) (deriv (densityChange ε i z) t) *
        L.fundamental ε i t z
    ∀ i, ∀ z ∈ C.chart i,
      let τ := L.physicalHitTime 0 i z
      (∀ a b : Fin 2, AnalyticAt ℂ (fun ε => frameChange ε i z a b) 0) ∧
      (frameChange 0 i z).det ≠ 0 ∧
      (∀ q : Fin 2,
        jetTrunc N (fun ε => Y ε (.cauchy i q) (storedZ ε i z)) =
          jetTrunc N (fun ε => ((frameChange ε i z).mulVec
            (finiteSourceState L.toRawSourceOpticalLift ε i z)) q)) ∧
      ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ 0 ∈ U ∧ τ ∈ U ∧
        jetTrunc N (fun ε => timeChange ε i z (L.physicalHitTime ε i z)) = 0 ∧
        jetTrunc N (fun ε => (clockUnit ε i z : ℂ)) =
          jetTrunc N (fun ε => deriv (timeChange ε i z) (L.physicalHitTime ε i z)) ∧
        jetTrunc N (fun ε => (rootUnit ε i z : ℂ)) =
          jetTrunc N (fun ε => densityChange ε i z (L.physicalHitTime ε i z)) ∧
        ∀ t ∈ U,
          (∀ q : Fin 5, jetTrunc N (fun ε => match normalized' ε with
            | (_, _, φ, _, _, Q, _, _, _, _, _) =>
              atlasCoord φ (Q (normalizedPoint ε i z t) i.2 i.1 (angle ε i z t)) i q) =
            jetTrunc N (fun ε => storedZ ε i z q)) ∧
          ∀ v : MPt,
            jetTrunc N (fun ε => metricPair (generationAuxMetric (Y ε) (L.metric ε) (normalizedPoint ε i z t))
              (deriv (normalizedPoint ε i z) t) v) =
            jetTrunc N (fun ε => match normalized' ε with
              | (_, _, φ, α, _, Q, _, _, _, _, _) =>
                deriv (timeChange ε i z) t *
                  skyKod φ α Q (normalizedPoint ε i z t) v i.2 i.1 (angle ε i z t) i)

/-- Core finite six-component normal tractor prolongation + `normalized'` rank-6 tractor bundle
completion for `(P, a, E, F)` across every `(N, p)` with `p ∈ F.nearby` (without requiring the
rehit Cauchy pushforward analyticity on arbitrary abstract witnesses). -/
def HasFiniteSixComponentSectionProlongationCore {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (F : FiniteGenerationNormalization k) : Prop :=
  ∀ N p, p ∈ F.nearby →
    ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y

/-- Full Priority 2 finite six-component normal tractor prolongation, `normalized'` rank-6 tractor
bundle completion, and `C_Ω` ray Cauchy pushforward for `(P, a, E, F)` across every `(N, p)` with
`p ∈ F.nearby`, preserving the exact same `F.X`, `F.domain`, and `F.formalMetric`. -/
def HasFiniteSixComponentSectionProlongation {k : ℕ} (P : GenerationPresentation)
    (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (F : FiniteGenerationNormalization k) : Prop :=
  ∀ N p, p ∈ F.nearby →
    ∃ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (normalized' : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      IsFiniteSixComponentProlongationWitness P a E F N p L A normalized' Y ∧
      IsFiniteRehitCauchyPushforward (E.stage N p) L Y normalized'

end ProjectiveTwistorEinsteinGerms.Cards

end
