module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_transcript_analyticity_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_sky_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

/-!
# Readout, flat base-stage, polynomial-lift, and trial-Schouten definitions (Section 5, v1)

Pure definition card consolidating the non-colliding transparent definitions shared by the
Premise 1 (`FNCTranscriptSupplyA`) readout, trial-Schouten, and light-stage-readout formal cards:
* flat base-stage data (`ft2FlatScalar`, `ft2Coord`, `ft2Sign`, `ft2RayBase`, `ft2RayDir`,
  `ft2RayPoint`, `ft2HitTime`, `ft2ScalarCLM`, `ft2Fund`, `ft2I`, `ft2Y`, `ft2T`, `ft2Shear`,
  `ft2Raw`, `ft2Lift`, `ft2Readout`, `ft2BaseStage`);
* polynomial transition/graph/density lifts (`ft4PolyTransition`, `ft4SubstTransition`,
  `ft4GraphLift`, `FT4FiveCoordinateLaw`, `FT4OverlapInAnnulus`, `ft4PolyReadout`,
  `FT4ReadoutCore`, `ft4LiftedDensity`);
* nine-direction raw metric (`ft5RawOfAux`, `ft5NineRadius`) built directly on
  `D_5_moser_sky_defs_v1.trialMetricOfGraph`;
* trial Schouten readout and vanishing specs (`ft3TrialSchoutenReadout`, `ft3TrialSchoutenOf`,
  `FT3TrialSchoutenSupply`, `FT14TrialSchoutenZeroSpec`);
* light stage readout contract (`ft14LightStageEik`, `ft14LightStageOptPot`,
  `FT14LightStageChartFit`, `FT14LightRawBundle`, `ft14LightConstBundle`, `ft14LightBundleRaw`,
  `ft14LightRebundle`, `FT14LightBundleAnalytic`, `FT14LightStageGraphHyp`,
  `FT14LightStageDensityHyp`, `FT14LightStageReadoutSpec`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix
open scoped Topology

/-! ## Flat base-stage data (`FT2`) -/

/-- The flat scalar graph of chart `i` at the point `x`. -/
def ft2FlatScalar (i : K5Chart) (x : MPt) (q : K5Dir) : ℂ :=
  x (p1Hat i.2, p1Hat i.1) + q 0 * x (p1Other i.2, p1Hat i.1) +
  q 1 * x (p1Hat i.2, p1Other i.1) + q 0 * q 1 * x (p1Other i.2, p1Other i.1)

/-- A point of `M` by its four coordinates in the order of the flat graph of chart `i`. -/
def ft2Coord (i : K5Chart) (a b c d : ℂ) : MPt := fun u =>
  if u = (p1Hat i.2, p1Hat i.1) then a else
  if u = (p1Other i.2, p1Hat i.1) then b else
  if u = (p1Hat i.2, p1Other i.1) then c else d

/-- `+1` on the charts with equal flags and `-1` otherwise. -/
def ft2Sign (i : K5Chart) : ℂ := if i.1 = i.2 then 1 else -1

def ft2RayBase (i : K5Chart) (z : P9Pt) : MPt :=
  ft2Coord i (z 0 + z 4 * z 3) (z 1) (-z 3) 0

def ft2RayDir (i : K5Chart) (z : P9Pt) : MPt :=
  ft2Sign i • ft2Coord i (z 2 * z 4) (-z 4) (-z 2) 1

/-- The flat null ray of the sky point `z` of chart `i`. -/
def ft2RayPoint (i : K5Chart) (z : P9Pt) (t : ℂ) : MPt :=
  ft2RayBase i z + t • ft2RayDir i z

/-- The hit time of the chart-`i` ray of `z` at the chart-`j` ray of `k5Transition i j z`. -/
def ft2HitTime (i j : K5Chart) (z : P9Pt) : ℂ :=
  ft2Sign i * ft2RayPoint j (k5Transition i j z) 0 (p1Other i.2, p1Other i.1)

/-- The linear form `v ↦ s_v(q)` of the flat graph. -/
def ft2ScalarCLM (i : K5Chart) (q : K5Dir) : MPt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (p1Hat i.2, p1Hat i.1) +
    q 0 • ContinuousLinearMap.proj (p1Other i.2, p1Hat i.1) +
    q 1 • ContinuousLinearMap.proj (p1Hat i.2, p1Other i.1) +
    (q 0 * q 1) • ContinuousLinearMap.proj (p1Other i.2, p1Other i.1)

def ft2Fund (t : ℂ) : P57Matrix ℂ := !![1, t; 0, 1]

def ft2I : Fin 6 → ℂ := ![1, Complex.I, 0, 0, 0, 0]

def ft2Y : Fin 6 → ℂ := Pi.single 0 1

def ft2T : Fin 6 → ℂ := Pi.single 2 1

/-- The shear moving the affine point back to `Y` across an overlap. -/
def ft2Shear (τ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun a b => (if a = b then 1 else 0) - (if a = 2 ∧ b = 0 then τ else 0)

def ft2Raw : RayTuple K5Chart :=
  (fun _ => Set.univ, k5Overlap, k5Transition, fun _ z => k5AlphaCLM z, fun _ _ _ => 1,
    fun _ _ _ _ => ((false, false), 0), fun i j z => ft2Shear (ft2HitTime i j z),
    fun _ _ => 1, fun _ _ => ft2I, fun _ _ => ft2Y, fun _ _ => ft2T)

def ft2Lift : RawSourceOpticalLift where
  raw := fun _ => ft2Raw
  graph := fun _ i x q => ft2FlatScalar i x q
  density := fun _ _ => 1
  auxMetric := fun _ _ => FixedTangent.metric
  rawMetric := fun _ _ => FixedTangent.metric
  rayPoint := fun _ i z t => ft2RayPoint i z t
  rayDir := fun _ _ z _ => (z 2, z 4)
  hitTime := fun _ i j z => ft2HitTime i j z
  fundamental := fun _ _ t _ => ft2Fund t

def ft2Readout : SourceStageReadout where
  pointRadius := 1
  directionRadius := 2
  lift := ft2Lift
  rayDomain := fun _ _ => Set.univ

/-- The flat stage `C_0`. -/
def ft2BaseStage : GenerationStage 0 where
  chart := fun _ => Set.univ
  overlap := k5Overlap
  point := fun i j z d => algebraMap ℂ _ (k5Transition i j z d)
  graph := fun i x q => algebraMap ℂ _ (ft2FlatScalar i x q)
  logCoeff := 0
  trialCauchy := fun _ _ => ![1, 0]
  cauchy := fun _ _ => ![1, 0]
  density := 1
  trialDefect := 0
  trialSchouten := 0
  opticalClass := 0
  trialRecord := 0
  scalarBeforeConstantCorrection := 0
  densityBeforeConstantCorrection := 1

/-! ## Polynomial transitions, graph lifts, and lifted density (`FT4`) -/

def ft4PolyTransition {M : ℕ} (pt : K5Chart → K5Chart → P9Pt → Fin 5 → JetAlgebra M) (ε : ℂ) :
    K5Chart → K5Chart → P9Pt → P9Pt :=
  fun i j w q => jetLift M (pt i j w q) ε

def ft4SubstTransition (t : RayTuple K5Chart) (φ : K5Chart → K5Chart → P9Pt → P9Pt) :
    RayTuple K5Chart :=
  (t.1, t.2.1, φ, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2)

def ft4GraphLift {M : ℕ} (f : K5Chart → MPt → K5Dir → JetAlgebra M) :
    ℂ → K5Chart → MPt → K5Dir → ℂ :=
  fun ε i x q => jetLift M (f i x q) ε

def FT4FiveCoordinateLaw {M : ℕ} (C : GenerationStage M)
    (f : K5Chart → MPt → K5Dir → JetAlgebra M) (U : Set MPt) (r : ℝ) : Prop :=
  ∀ x ∈ U, ∀ σ τ : P1P1Chart, ∀ p, p ∈ p1p1Overlap r σ τ → ∀ m : Fin 5,
    jetTrunc M (fun ε => ft4PolyTransition C.point ε σ.swap τ.swap
      (k5Jet1 (ft4GraphLift f ε σ.swap x) ![p.1, p.2]) m) =
    jetTrunc M (fun ε => k5Jet1 (ft4GraphLift f ε τ.swap x)
      (k5DirProj (ft4PolyTransition C.point ε σ.swap τ.swap) (ft4GraphLift f ε σ.swap x)
        ![p.1, p.2]) m)

def FT4OverlapInAnnulus {M : ℕ} (C : GenerationStage M) (r : ℝ) : Prop :=
  ∀ i j, ∀ z ∈ C.overlap i j, (i.2 ≠ j.2 → r⁻¹ < ‖z 2‖) ∧ (i.1 ≠ j.1 → r⁻¹ < ‖z 4‖)

/-- The readout `R` with raw transitions replaced by the polynomial lifts of `pt`. -/
def ft4PolyReadout {M : ℕ} (pt : K5Chart → K5Chart → P9Pt → Fin 5 → JetAlgebra M)
    (R : SourceStageReadout) : SourceStageReadout :=
  { R with lift := { R.lift with
      raw := fun ε => ft4SubstTransition (R.lift.raw ε) (ft4PolyTransition pt ε) } }

/-- `IsSourceStageReadout` without its last clause (the analytic transitions). -/
def FT4ReadoutCore {M : ℕ} (C : GenerationStage M) (R : SourceStageReadout) : Prop :=
  0 < R.pointRadius ∧ 1 < R.directionRadius ∧
  IsRawIncidenceOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain ∧
  (∀ x ∈ Metric.ball (0 : MPt) R.pointRadius,
    AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.density p.1 p.2) (0, x) ∧
    ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => R.lift.rawMetric p.1 p.2 a b) (0, x))

/-- The polynomial lift of `jetCoeffLift N (C.density x)`. -/
def ft4LiftedDensity {N : ℕ} (C : GenerationStage N) : ℂ → MPt → ℂ :=
  fun ε x => jetLift (N + 1) (jetCoeffLift N (C.density x)) ε

/-! ## Nine-direction raw metric (`FT5`) -/

/-- The raw metric `d⁻² · aux` of the nine-direction metric of `f` with density `d`. -/
def ft5RawOfAux (f : ℂ → MPt → K5Dir → ℂ) (d : ℂ → MPt → ℂ) : ℂ → MetricField :=
  fun ε x => ((d ε x ^ 2)⁻¹ : ℂ) • trialMetricOfGraph f ε x

/-- A point radius for the nine-direction readout. -/
def ft5NineRadius (f : ℂ → MPt → K5Dir → ℂ) (d : ℂ → MPt → ℂ) : ℝ :=
  Classical.epsilon fun r : ℝ => 0 < r ∧ ∀ ρ : ℝ, ρ ≤ r →
    (∀ᶠ e in 𝓝 (0 : ℂ), IsNineDirectionMetric ρ (f e) (trialMetricOfGraph f e)) ∧
    (∀ x ∈ ball (0 : MPt) ρ, ∀ (M : ℕ) (a b : Index),
      jetTrunc M (fun ε => trialMetricOfGraph f ε x a b) =
        jetTrunc M (fun ε => d ε x ^ 2 * ft5RawOfAux f d ε x a b)) ∧
    (∀ x ∈ ball (0 : MPt) ρ, ∀ a b : Index,
      AnalyticAt ℂ (fun p : ℂ × MPt => ft5RawOfAux f d p.1 p.2 a b) (0, x)) ∧
    ∀ (ε : ℂ) (x : MPt) (a b : Index), ft5RawOfAux f d ε x a b = ft5RawOfAux f d ε x b a

/-! ## Stored trial Schouten readout and vanishing specs (`FT3`, `FT14`) -/

def ft3TrialSchoutenReadout (N : ℕ) (g : ℂ → CoordinateFields.MetricField) (m : ℕ)
    (A : d5SymTF (m - 2)) : Prop :=
  ∀ a₁ b₁ : Index, ∀ v : MPt, MvPolynomial.eval v (A.1 a₁ b₁) =
    ampTaylorCoeff (fun ε => ampTaylorCoeff (fun t =>
      generationTraceFreeSchouten (g ε) (t • v) a₁ b₁) (m - 2)) (N + 1)

def ft3TrialSchoutenOf (N : ℕ) (g : ℂ → CoordinateFields.MetricField) (m : ℕ) :
    d5SymTF (m - 2) :=
  Classical.epsilon (ft3TrialSchoutenReadout N g m)

def FT3TrialSchoutenSupply : Prop :=
  ∀ (N : ℕ) (C : GenerationStage (N + 1)) (T : SourceStageReadout),
    IsSourceStageReadout C T →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (T.lift.rawMetric ε) x a₁ b₁) = 0) →
    (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a₁ b₁ : Index,
      T.lift.rawMetric q.1 q.2 a₁ b₁ = T.lift.rawMetric q.1 q.2 b₁ a₁) →
    (∀ᶠ x in 𝓝 (0 : MPt), T.lift.rawMetric 0 x = FixedTangent.metric) →
    ∀ m, 2 ≤ m →
      ft3TrialSchoutenReadout N T.lift.rawMetric m (ft3TrialSchoutenOf N T.lift.rawMetric m) ∧
      d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N T.lift.rawMetric m) : D5Q m) = 0

/-- Exact contract type of `ft14_trial_schouten_zero_of_graph_lift`, stated directly on
`nineDirectionGrid` and `ft5RawOfAux` (defeq to `FT14TrialSchoutenInterface`). -/
def FT14TrialSchoutenZeroSpec : Prop :=
  ∀ {N : ℕ} (Λ : ℂ) (a_in : OriginalInputRep)
    (C : GenerationStage N) (R : SourceStageReadout)
    (f : ℂ → MPt → K5Dir → ℂ),
    IsCorrectedSourceStage Λ a_in C R →
    IsAnalyticSourceReadout C R →
    (∀ᶠ q in 𝓝 ((0 : ℂ), (0 : MPt)), ∀ a b : Index,
      R.lift.rawMetric q.1 q.2 a b = R.lift.rawMetric q.1 q.2 b a) →
    (∀ᶠ x in 𝓝 (0 : MPt), residue N (C.density x) = 1) →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ q : K5Dir,
      residue N (C.graph (false, false) x q) = ft2FlatScalar (false, false) x q) →
    (∀ j : Fin 9, AnalyticAt ℂ
      (fun p : ℂ × MPt => f p.1 p.2 ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) (0, 0)) →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ j : Fin 9,
      jetTrunc N (fun ε => f ε x ![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2]) =
        C.graph (false, false) x ![(nineDirectionGrid (K := ℂ) j).1,
          (nineDirectionGrid (K := ℂ) j).2]) →
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b : Index,
      jetTrunc N (fun ε =>
        generationTraceFreeSchouten (ft5RawOfAux f (ft4LiftedDensity C) ε) x a b) = 0

/-! ## Light stage readout contract (`FT14`) -/

def ft14LightStageEik (G : MPt × K5Dir → ℂ) (A : Matrix Index Index ℂ) (y : MPt) (q' : K5Dir) : ℂ :=
  ∑ a : Index, fderiv ℂ (fun y' => G (y', q')) y (Pi.single a 1) *
    ∑ b : Index, A a b * fderiv ℂ (fun y' => G (y', q')) y (Pi.single b 1)

def ft14LightStageOptPot (L : RawSourceOpticalLift) (ε : ℂ) (i : K5Chart) (z : P9Pt)
    (t : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ a : Index, ∑ b : Index,
    generationRicci (L.auxMetric ε) (L.rayPoint ε i z t) a b *
      deriv (L.rayPoint ε i z) t a * deriv (L.rayPoint ε i z) t b

def FT14LightStageChartFit {M : ℕ} (C : GenerationStage M) (r_pt r_dir ρ₀ : ℝ) : Prop :=
  0 < ρ₀ ∧
  (∀ i, ∀ z ∈ C.chart i,
    ‖z 2‖ < r_dir ∧ ‖z 4‖ < r_dir ∧
    ‖ft2RayBase i z‖ + (2 * ρ₀) * ‖ft2RayDir i z‖ < r_pt) ∧
  ∀ i j, ∀ z ∈ C.overlap i j, ‖ft2HitTime i j z‖ < ρ₀

structure FT14LightRawBundle where
  c : ℂ → K5Chart → K5Chart → P9Pt → ℂ
  G : ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ
  H : ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ
  I : ℂ → K5Chart → P9Pt → Fin 6 → ℂ
  Y : ℂ → K5Chart → P9Pt → Fin 6 → ℂ
  T : ℂ → K5Chart → P9Pt → Fin 6 → ℂ

def ft14LightConstBundle : FT14LightRawBundle where
  c := fun _ _ _ _ => 1
  G := fun _ _ _ _ => 1
  H := fun _ _ _ => 1
  I := fun _ _ _ => ft2I
  Y := fun _ _ _ => ft2Y
  T := fun _ _ _ => ft2T

def ft14LightBundleRaw (B : FT14LightRawBundle) (φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt)
    (ε : ℂ) : RayTuple K5Chart :=
  (fun _ => Set.univ, k5Overlap, φ ε, fun _ z => k5AlphaCLM z, B.c ε,
    fun _ _ _ _ => ((false, false), 0), B.G ε, B.H ε, B.I ε, B.Y ε, B.T ε)

def ft14LightRebundle (B : FT14LightRawBundle) (φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt)
    (R₀ : SourceStageReadout) : SourceStageReadout :=
  { R₀ with lift := { R₀.lift with raw := ft14LightBundleRaw B φ } }

def FT14LightBundleAnalytic {M : ℕ} (C : GenerationStage M) (B : FT14LightRawBundle) : Prop :=
  (∀ i j, ∀ z ∈ C.overlap i j,
    AnalyticAt ℂ (fun v : ℂ × P9Pt => B.c v.1 i j v.2) (0, z) ∧
    ∀ q r : Fin 6, AnalyticAt ℂ (fun v : ℂ × P9Pt => B.G v.1 i j v.2 q r) (0, z)) ∧
  ∀ i, ∀ z ∈ C.chart i, ∀ q : Fin 6,
    (∀ r : Fin 6, AnalyticAt ℂ (fun v : ℂ × P9Pt => B.H v.1 i v.2 q r) (0, z)) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => B.I v.1 i v.2 q) (0, z) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => B.Y v.1 i v.2 q) (0, z) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => B.T v.1 i v.2 q) (0, z)

def FT14LightStageGraphHyp {N : ℕ} (P : GenerationPresentation) (C : GenerationStage (N + 1))
    (r_pt r_dir ρ₀ : ℝ) : Prop :=
  IsFiniteContactStage C ∧
  (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
    C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q) ∧
  0 < r_pt ∧ 1 < r_dir ∧
  FT4FiveCoordinateLaw C C.graph (ball (0 : MPt) r_pt) r_dir ∧
  FT4OverlapInAnnulus C r_dir ∧
  (∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => C.graph i p.1 p.2)
    (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) ∧
  (∀ i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
    residue (N + 1) (C.graph i y q) = ft2FlatScalar i y q) ∧
  (∀ i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
    jetTrunc (N + 1) (fun ε => ft14LightStageEik
      (fun p : MPt × K5Dir => ft4GraphLift C.graph ε i p.1 p.2)
      (trialMetricOfGraph (fun e => ft4GraphLift C.graph e (false, false)) ε y)⁻¹ y q) = 0) ∧
  FT14LightStageChartFit C r_pt r_dir ρ₀

def FT14LightStageDensityHyp {N : ℕ} (C : GenerationStage (N + 1)) (r_pt : ℝ)
    (d : ℂ → MPt → ℂ) : Prop :=
  ∀ x ∈ ball (0 : MPt) r_pt,
    AnalyticAt ℂ (fun p : ℂ × MPt => d p.1 p.2) (0, x) ∧
    d 0 x ≠ 0 ∧
    C.density x = jetTrunc (N + 1) (fun ε => d ε x)

def FT14LightStageReadoutSpec : Prop :=
  ∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1))
    {r_pt r_dir ρ₀ : ℝ} (d : ℂ → MPt → ℂ) (B : FT14LightRawBundle),
    IsGenerationPresentation P →
    FT14LightStageGraphHyp P C r_pt r_dir ρ₀ →
    FT14LightStageDensityHyp C r_pt d →
    FT14LightBundleAnalytic C B →
    ∃ R : SourceStageReadout,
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

end ProjectiveTwistorEinsteinGerms.Cards
