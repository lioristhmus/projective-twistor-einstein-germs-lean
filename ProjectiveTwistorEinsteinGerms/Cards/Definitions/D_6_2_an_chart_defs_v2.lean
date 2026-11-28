module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_original_family_defs_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_core_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an12_domains_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_core_defs_v1

/-!
# Chart-level and stored-supply interface definitions (Section 6.2, version 2)

Pure definition card collecting the chart-level structures and proposition interfaces shared by
the internal lemmas of Supplier #1 (`T_6_2_an49_core_construction`):
* `JointMarkedMoserChart`, `materialSkyAngleCore`, `JointPhysicalDirectionChart`,
  `familyNorthGraphPoint`, `familyFourPointEvaluation`, `JointFourSkyCharts`,
  `HasJointFourSkyEvaluation`, `MaterialGraphInput`, `JointFourSkyCharts.{angleCoordinates,
  rawGraphDomain, rawAngle, rawPhysicalHit, rawNormalizedHit, rawScalar, evaluate}`,
  `IsJointPhysicalContactEndpoint`;
* `AN12PointReadout`, `AN12ReadoutSupply`, `AN12SkyTargetProp`, `AN30SelectionProp`;
* `AN12EvaluationBlock`, `AN12GraphPart`, `AN12SkyBlock`, `AN30ChartSupply`,
  `AN38StoredSupplyOnM`.

All shared core symbols (`AN49GraphClause`, `AN49OuterClause`, `AN49NormalizerInputs`,
`AN49SuppliedComponent`, `an49NormalizedMultiplier`, `an49Transition`, `an49Scale`,
`an49Overlap`, `an49Normalizer`) come directly from `D_6_2_an49_core_defs_v1`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1277.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Filter
open scoped Topology BigOperators

/-- A parameter-preserving inverse of the supplied forward Moser endpoint,
with its domain restricted to the same forward chart parent. -/
structure JointMarkedMoserChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω C : Set E) (M : E × P9Pt → P9Pt) (O : Set (E × P9Pt)) where
  base : Set E
  source : Set (E × P9Pt)
  target : Set (E × P9Pt)
  pull : E × P9Pt → P9Pt
  openBase : IsOpen base
  openSource : IsOpen source
  openTarget : IsOpen target
  containsParams : C ⊆ base
  baseWithin : base ⊆ Ω
  sourceWithin : source ⊆ O
  markedSource : ∀ p ∈ base, ∀ z, CompactModelSky z → (p, z) ∈ source
  markedTarget : ∀ p ∈ base, ∀ z, CompactModelSky z → (p, M (p, z)) ∈ target
  pullMaps : MapsTo (fun z => (z.1, pull z)) target source
  left : ∀ z ∈ source, pull (z.1, M z) = z.2
  right : ∀ z ∈ target, M (z.1, pull z) = z.2
  analytic : AnalyticOnNhd ℂ pull target

/-- Compact unit polydisc of spin directions in one sky chart. -/
def materialSkyAngleCore : Set (ℂ × ℂ) := Metric.closedBall 0 1

/-- One choice of joint angular inverse on a product neighborhood of all
retained parameters, original marks and retained angles of a single chart. -/
structure JointPhysicalDirectionChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω C : Set E) (M : E × P9Pt → P9Pt) (O : Set (E × P9Pt))
    (moser : JointMarkedMoserChart Ω C M O)
    (F : E × Point → Matrix Index Index ℂ) (Γ : E × (Point × Point × ℂ) → Point)
    (R T : ℝ) (c : Bool × Bool) where
  base : Set E
  points : Set MPt
  directions : Set (ℂ × ℂ)
  oldDirection : MaterialSkyParameter E → ℂ × ℂ
  openBase : IsOpen base
  openPoints : IsOpen points
  openDirections : IsOpen directions
  containsParams : C ⊆ base
  baseWithin : base ⊆ moser.base
  containsMark : 0 ∈ points
  containsDirections : materialSkyAngleCore ⊆ directions
  analytic : AnalyticOnNhd ℂ oldDirection (base ×ˢ (points ×ˢ directions))
  mark : ∀ p ∈ base, ∀ q ∈ materialSkyAngleCore, oldDirection (p, 0, q) = -q
  readsHit : ∀ p ∈ base, ∀ x ∈ points, ∀ q ∈ directions,
    let t : MaterialSkyParameter E := (p, x, oldDirection (p, x, q))
    let w := (materialSkyBranch F Γ T R c t).1
    let z := moser.pull (p, w)
    t ∈ materialSkyDomain Ω R ∧ (p, w) ∈ moser.target ∧
      (p, z) ∈ O ∧ M (p, z) = w ∧ (z 2, z 4) = q

/-- North-chart graph point read through a joint Moser inverse and direction inverse. -/
def familyNorthGraphPoint {E : Type} (P : GenerationPresentation)
    (F : E × Point → Matrix Index Index ℂ) (Γ : E × (Point × Point × ℂ) → Point)
    (R T : ℝ) (J : E × P9Pt → P9Pt) (G : E × (MPt × K5Dir) → ℂ × ℂ)
    (p : E × MPt) (q : K5Dir) : P9Pt :=
  J (p.1, (materialSkyBranch F Γ T R (P.physicalChart (false, false)) (p.1, p.2, G (p.1, p.2, q))).1)

/-- Four-point evaluation readout in original physical coordinates. -/
def familyFourPointEvaluation {E : Type} (P : GenerationPresentation)
    (F : E × Point → Matrix Index Index ℂ) (Γ : E × (Point × Point × ℂ) → Point)
    (R T : ℝ) (J : E × P9Pt → P9Pt) (G : E × (MPt × K5Dir) → ℂ × ℂ) (p : E × MPt) : MPt :=
  generationEvaluation (fun q => k5GraphU (familyNorthGraphPoint P F Γ R T J G p q))

/-- A single product neighborhood for the four marked spin charts on the
same compact parameter set. -/
structure JointFourSkyCharts {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω C : Set E) (P : GenerationPresentation)
    (F : E × Point → Matrix Index Index ℂ) (Γ : E × (Point × Point × ℂ) → Point)
    (R T : ℝ) (M : K5Chart → E × P9Pt → P9Pt) (O : K5Chart → Set (E × P9Pt)) where
  moser : ∀ i, JointMarkedMoserChart Ω C (M i) (O i)
  chart : ∀ i, JointPhysicalDirectionChart Ω C (M i) (O i) (moser i) F Γ R T (P.physicalChart i)
  base : Set E
  points : Set MPt
  angles : Set (ℂ × ℂ)
  openBase : IsOpen base
  openPoints : IsOpen points
  openAngles : IsOpen angles
  containsParams : C ⊆ base
  containsMark : 0 ∈ points
  containsDirections : materialSkyAngleCore ⊆ angles
  baseWithin : ∀ i, base ⊆ (chart i).base
  pointsWithin : ∀ i, points ⊆ (chart i).points
  anglesWithin : ∀ i, angles ⊆ (chart i).directions

/-- The evaluation readout of these same joint charts in original physical
coordinates, with a two-sided inverse keeping the family parameter fixed. -/
def HasJointFourSkyEvaluation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O) : Prop :=
  let i : K5Chart := (false, false)
  let J := (charts.moser i).pull
  let G := fun w : E × (MPt × K5Dir) =>
    (charts.chart i).oldDirection (w.1, w.2.1, (w.2.2 0, w.2.2 1))
  let E4 := familyFourPointEvaluation P F Γ R T J G
  AnalyticOnNhd ℂ E4 (charts.base ×ˢ charts.points) ∧
  (∀ p ∈ charts.base, E4 (p, 0) = 0 ∧ HasFDerivAt (fun x => E4 (p, x)) (ContinuousLinearMap.id ℂ MPt) 0) ∧
  ∃ (U V : Set (E × MPt)) (inverse : E × MPt → MPt),
    IsOpen U ∧ IsOpen V ∧ C ×ˢ ({0} : Set MPt) ⊆ U ∧ C ×ˢ ({0} : Set MPt) ⊆ V ∧
    U ⊆ charts.base ×ˢ charts.points ∧ AnalyticOnNhd ℂ inverse V ∧
    (∀ p ∈ C, inverse (p, 0) = 0) ∧ (∀ z ∈ U, inverse (z.1, E4 z) = z.2) ∧
    ∀ z ∈ V, (z.1, inverse z) ∈ U ∧ E4 (z.1, inverse z) = z.2

/-- Input space for the raw material graph readout. -/
abbrev MaterialGraphInput (E : Type) := E × (MPt × K5Dir)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}

def JointFourSkyCharts.angleCoordinates (charts : JointFourSkyCharts Ω C P F Γ R T M O) : Set K5Dir :=
  {q | (q 0, q 1) ∈ charts.angles}

def JointFourSkyCharts.rawGraphDomain (charts : JointFourSkyCharts Ω C P F Γ R T M O) :
    Set (MaterialGraphInput E) :=
  charts.base ×ˢ (charts.points ×ˢ charts.angleCoordinates)

def JointFourSkyCharts.rawAngle (charts : JointFourSkyCharts Ω C P F Γ R T M O) (i : K5Chart)
    (z : MaterialGraphInput E) : ℂ × ℂ :=
  (charts.chart i).oldDirection (z.1, z.2.1, (z.2.2 0, z.2.2 1))

def JointFourSkyCharts.rawPhysicalHit (charts : JointFourSkyCharts Ω C P F Γ R T M O) (i : K5Chart)
    (z : MaterialGraphInput E) : P9Pt :=
  (materialSkyBranch F Γ T R (P.physicalChart i) (z.1, z.2.1, charts.rawAngle i z)).1

def JointFourSkyCharts.rawNormalizedHit (charts : JointFourSkyCharts Ω C P F Γ R T M O) (i : K5Chart)
    (z : MaterialGraphInput E) : P9Pt :=
  (charts.moser i).pull (z.1, charts.rawPhysicalHit i z)

def JointFourSkyCharts.rawScalar (charts : JointFourSkyCharts Ω C P F Γ R T M O) (i : K5Chart)
    (z : MaterialGraphInput E) : ℂ :=
  k5GraphU (charts.rawNormalizedHit i z)

def JointFourSkyCharts.evaluate (charts : JointFourSkyCharts Ω C P F Γ R T M O) (z : E × MPt) : MPt :=
  generationEvaluation (fun q => charts.rawScalar (false, false) (z.1, z.2, q))

end

/-- The exact signed pullback law for the forward Moser endpoints. -/
def IsJointPhysicalContactEndpoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (g : E → MetricField) (m : K5Chart → E × P9Pt → ℂ) : Prop :=
  ∀ (i : K5Chart) (z : E × P9Pt), z ∈ O i → m i z ≠ 0 ∧
    ∀ v : P9Pt, generationHilbertFrameSign i *
      hilbertForm (g z.1) (fun y => F (z.1, y)) P.physicalChart i (M i z)
        (fderiv ℂ (fun w => M i (z.1, w)) z.2 v) = m i z * k5AlphaCLM z.2 v

/-- Pointwise facts of the marked readout on a raw graph point. -/
def AN12PointReadout {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω C : Set E} {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {R T : ℝ} {M : K5Chart → E × P9Pt → P9Pt}
    {O : K5Chart → Set (E × P9Pt)} (charts : JointFourSkyCharts Ω C P F Γ R T M O)
    (p : E) (x : MPt) : Prop :=
  ∀ i (q : K5Dir), (p, x, q) ∈ charts.rawGraphDomain →
    charts.rawNormalizedHit i (p, x, q) = k5Jet1 (fun v => charts.rawScalar i (p, x, v)) q ∧
    ∃ (a : K5Chart) (b u : P9Pt),
      skyFamily (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R P.physicalChart x
          (P.physicalChart i).1 (P.physicalChart i).2 (charts.rawAngle i (p, x, q)) =
        (a, M a (p, b)) ∧
      (∃ w : ℂ × ℂ, ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧
        M a (p, b) = (materialSkyBranch F Γ T R (P.physicalChart a) (p, x, w)).1) ∧
      (p, b) ∈ (charts.moser a).source ∧ (p, M a (p, b)) ∈ (charts.moser a).target ∧
      M a (p, b) ∈ hitOverlap (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R
        (P.physicalChart a) (P.physicalChart i) ∧
      (p, u) ∈ (charts.moser i).source ∧ (p, M i (p, u)) ∈ (charts.moser i).target ∧
      M i (p, u) = hitTransition (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R
        P.physicalChart a i (M a (p, b)) ∧
      (charts.moser i).pull (p, hitTransition (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t))
        T R P.physicalChart a i (M a (p, b))) = k5Jet1 (fun v => charts.rawScalar i (p, x, v)) q

/-- Readout supply on joint four sky charts with the contact identity. -/
def AN12ReadoutSupply : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] {Ω C : Set E} {P : GenerationPresentation}
    {F : E × Point → Matrix Index Index ℂ} {Γ : E × (Point × Point × ℂ) → Point}
    {ρ R K T : ℝ} {M : K5Chart → E × P9Pt → P9Pt} {O : K5Chart → Set (E × P9Pt)}
    (charts : JointFourSkyCharts Ω C P F Γ R T M O), IsCompact C →
    IsGenerationPresentation P → ∀ (g : E → MetricField),
    (∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) ρ R K T) →
    (∀ p ∈ Ω, IsHitTransition (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R
      P.physicalChart
      (hitTransition (fun y => F (p, y)) (fun y k t => Γ (p, y, k, t)) T R P.physicalChart)) →
    (∀ i, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i))
      (materialSkyDomain Ω R)) →
    (∀ i, AnalyticOnNhd ℂ (M i) (O i)) → ∀ (m : K5Chart → E × P9Pt → ℂ),
    IsJointPhysicalContactEndpoint (P := P) (F := F) (M := M) (O := O) g m →
    ∃ (B : Set E) (X : Set MPt), IsOpen B ∧ C ⊆ B ∧ B ⊆ charts.base ∧ IsOpen X ∧
      (0 : MPt) ∈ X ∧ ∀ p ∈ B, ∀ x ∈ X, AN12PointReadout charts p x

/-- Sky target tube property for joint four sky charts. -/
def AN12SkyTargetProp : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω C : Set E}
    {P : GenerationPresentation} {F : E × Point → Matrix Index Index ℂ}
    {Γ : E × (Point × Point × ℂ) → Point} {ρ R K T : ℝ} {M : K5Chart → E × P9Pt → P9Pt}
    {O : K5Chart → Set (E × P9Pt)} (charts : JointFourSkyCharts Ω C P F Γ R T M O),
    IsCompact C → ∀ (g : E → MetricField),
    (∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) ρ R K T) →
    (∀ i, ∀ p ∈ Ω, ∀ z, CompactModelSky z → M i (p, z) = generationFlatToPhysical z) →
    (∀ i, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i))
      (materialSkyDomain Ω R)) →
    ∃ (B : Set E) (X : Set MPt), IsOpen B ∧ C ⊆ B ∧ IsOpen X ∧ (0 : MPt) ∈ X ∧
      ∀ p ∈ B, ∀ x ∈ X, ∀ i (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
        (p, (materialSkyBranch F Γ T R (P.physicalChart i) (p, x, u)).1) ∈
          (charts.moser i).target

/-- Reordered chart selection with the physical direction bound `R₁ ≤ 1 + δ₁cap` (AN30). -/
def AN30SelectionProp : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] (Ω C : Set E), IsOpen Ω → IsCompact C → C ⊆ Ω →
    ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (g : E → MetricField) (F : E × Point → Matrix Index Index ℂ)
      (Γ : E × (Point × Point × ℂ) → Point) (ρ R K T : ℝ),
    (∀ p ∈ Ω, IsHitFlowData (g p) (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t))
      ρ R K T) →
    (∀ p ∈ Ω, IsHitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t))
      T R P.physicalChart
      (hitTransition (fun y => F (p, y)) (fun x k t => Γ (p, x, k, t)) T R P.physicalChart)) →
    (∀ i, AnalyticOnNhd ℂ (materialSkyBranch F Γ T R (P.physicalChart i))
      (materialSkyDomain Ω R)) →
    ∀ (M : K5Chart → E × P9Pt → P9Pt) (nR dR : ℝ), 0 < nR → 1 < dR →
    (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) →
    (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
      M i (p, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z) →
    0 < R →
    ∃ charts : JointFourSkyCharts Ω C P F Γ R T M (fun _ => Ω ×ˢ k5Tube nR dR),
      HasJointFourSkyEvaluation charts ∧
      ∀ (ρc ρg δcap δ₁cap : ℝ), 0 < ρc → ρc ≤ 1 → 0 < ρg → 0 < δcap → 0 < δ₁cap →
      ∃ (A : Set E) (X : Set MPt) (δ Rd δ₁ R₁ η m : ℝ),
        (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R c) ∧
        δ ≤ δcap ∧ δ₁ ≤ δ₁cap ∧ η = 1 - ρc / 2 ∧ Rd ≤ 1 + ρc / 4 ∧
        IsOpen A ∧ C ⊆ A ∧ IsOpen X ∧ (0 : MPt) ∈ X ∧
        0 < δ ∧ 1 < Rd ∧ Rd ≤ 2 ∧ 0 < δ₁ ∧ 1 < R₁ ∧ 0 < m ∧
        η < 1 ∧ 1 - η + m < ρc ∧ δ + m < ρc ∧ Rd - 1 + m < ρc ∧ η + ρc / 4 ≤ 1 / Rd ∧
        0 < η ∧ m < ρg ∧
        (∀ i, ∀ p ∈ A, ∀ z ∈ k5Tube δ Rd,
          (p, z) ∈ (charts.moser i).source ∧ (p, M i (p, z)) ∈ (charts.moser i).target) ∧
        (∀ p ∈ A, ∀ x ∈ X,
          (∀ i (q : K5Dir), ‖q‖ < Rd → (p, x, q) ∈ charts.rawGraphDomain ∧
            charts.rawNormalizedHit i (p, x, q) ∈ k5Tube δ Rd) ∧
          ∀ i (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
            (charts.moser i).pull
              (p, (materialSkyBranch F Γ T R (P.physicalChart i) (p, x, u)).1) ∈
              k5Tube δ Rd) ∧
        (∀ _ : K5Chart, ∀ p ∈ A, ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
          (p, z) ∈ Ω ×ˢ k5Tube nR dR) ∧
        (∀ i, ∀ p ∈ A, ∀ w ∈ Metric.thickening m (launchPhysicalTube δ₁ R₁),
          (p, w) ∈ (charts.moser i).target) ∧
        (∀ i, ∀ p ∈ A, ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
          M i (p, z) ∈ launchPhysicalTube δ₁ R₁) ∧
        (∀ p ∈ A, ∀ x ∈ charts.points, ∀ q : K5Dir, ‖q‖ < Rd + m →
          (p, x, q) ∈ charts.rawGraphDomain) ∧
        R₁ ≤ 1 + δ₁cap

/-- Evaluation block interface for chart-side assembly (definitionally equal to `AN49EvaluationBlock`). -/
def AN12EvaluationBlock (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius,
    storedEval Y false (storedEval Y true x) = x ∧
    storedEval Y false x = generationEvaluation
      (fun q => Y (.graphBeforeEvaluation (false, false)) (x, q)) ∧
    Y (.density false) x * Y (.density true) x = 1 ∧
    (x = 0 → Y (.density false) x = 1)) ∧
  (storedEval Y false 0 = 0 ∧ storedEval Y true 0 = 0 ∧
    HasFDerivAt (storedEval Y false) (ContinuousLinearMap.id ℂ MPt) 0 ∧
    HasFDerivAt (storedEval Y true) (ContinuousLinearMap.id ℂ MPt) 0) ∧
  CentralDirectionStorage Y

/-- First two conjuncts of `AN49GraphBlock`. -/
def AN12GraphPart {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  AN49GraphClause P D Y D.chart
    (fun i j => hitOverlap (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
      (P.physicalChart i) (P.physicalChart j))
    (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart)
    (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius P.physicalChart) ∧
  ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ i (q : K5Dir),
    ‖q‖ < D.directionRadius →
    atlasCoord (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        P.physicalChart)
      (launchOldPoint P Y (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        P.physicalChart) i x q) i ∈ canonChart W.chartRadius (P.physicalChart i) ∧
    (∀ s, atlasCoord (hitTransition (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        P.physicalChart)
      (launchOldPoint P Y (skyFamily (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        P.physicalChart) i x q) i ∈ D.core (.moser i true s)) ∧
    (storedEval Y true x, q) ∈ D.core (.graphBeforeEvaluation i) ∧
    Y (.graph i) (x, q) = Y (.graphBeforeEvaluation i) (storedEval Y true x, q)

/-- Sky block interface for chart-side assembly (definitionally equal to `AN49SkyBlock`). -/
def AN12SkyBlock {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k) (ε : ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  ∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, ∀ (c : Bool × Bool) (u : ℂ × ℂ),
    ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
    ∃ v ∈ D.chart (P.physicalChart.symm c), storedMoser Y (P.physicalChart.symm c) false v =
      (skyBranch (W.frame p ε) (W.geodesic p ε) W.timeRadius W.chartRadius
        (storedEval Y true x) c u).1

/-- Chart-side supply with domain margins and uniform biholomorphic evaluation ball (AN30). -/
def AN30ChartSupply : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∀ W : CartanGenerationWitness k, IsCartanGenerationWitness P a W → W.Tb = 2 →
      (∀ p ∈ a.base ×ˢ Metric.ball (0 : ℂ) 3,
        IsHitFlowData (W.metric p.1 p.2) (fun y => W.frame p.1 p.2 y)
          (fun x v t => W.geodesic p.1 p.2 x v t)
          W.radius W.chartRadius W.velocityBound W.timeRadius ∧
        IsHitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
          W.timeRadius W.chartRadius P.physicalChart
          (hitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
            W.timeRadius W.chartRadius P.physicalChart)) →
      (∀ i, AnalyticOnNhd ℂ (materialSkyBranch
          (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
          (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
            W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
          W.timeRadius W.chartRadius (P.physicalChart i))
        (materialSkyDomain (a.base ×ˢ Metric.ball (0 : ℂ) 3) W.chartRadius)) →
      AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
          W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
        ((a.base ×ˢ Metric.ball (0 : ℂ) W.Tin) ×ˢ
          flowDom W.chartRadius W.velocityBound W.timeRadius) →
      ∀ (Ω : Set (GenerationParam k × ℂ)) (nR dR : ℝ)
        (M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
        (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ),
        IsOpen Ω → a.retained ×ˢ Metric.closedBall (0 : ℂ) (7 / 4) ⊆ Ω →
        Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) 3 → 0 < nR → 1 < dR →
        (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) →
        (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
          M i (p, z) = generationFlatToPhysical z ∧
          fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z) →
        (∀ i, ∀ z ∈ Ω ×ˢ k5Tube nR dR, μ i z ≠ 0 ∧ ∀ v : P9Pt,
          generationHilbertFrameSign i *
            hilbertForm (W.metric z.1.1 z.1.2) (fun y => W.frame z.1.1 z.1.2 y) P.physicalChart i
              (M i z) (fderiv ℂ (fun w => M i (z.1, w)) z.2 v) = μ i z * k5AlphaCLM z.2 v) →
        (∀ i, ContinuousOn (μ i) (Ω ×ˢ k5Tube nR dR)) →
        ∃ (A₀ : Set (GenerationParam k × ℂ)) (I E4 : (GenerationParam k × ℂ) × MPt → MPt)
          (ρE : ℝ),
          IsOpen A₀ ∧ a.retained ×ˢ Metric.closedBall (0 : ℂ) (7 / 4) ⊆ A₀ ∧ 0 < ρE ∧
          (∀ p ∈ A₀, ∀ y ∈ Metric.ball (0 : MPt) ρE,
            AnalyticAt ℂ I (p, y) ∧ AnalyticAt ℂ E4 (p, y) ∧
            AnalyticAt ℂ I (p, E4 (p, y)) ∧ AnalyticAt ℂ E4 (p, I (p, y)) ∧
            I (p, E4 (p, y)) = y ∧ E4 (p, I (p, y)) = y) ∧
          ∀ cap : ℝ, 0 < cap →
          ∃ (A : Set (GenerationParam k × ℂ)) (δ Rd r rg aff δ₁ R₁ η m : ℝ)
            (J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
            (G : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k × ℂ →
              StoredRayTuple ℂ),
            A ⊆ A₀ ∧ δ₁ ≤ cap ∧ 12 * δ₁ ≤ ρE ∧ δ₁ ≤ W.chartRadius ∧
            (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (q : GenerationParam k × ℂ)
                (x : MPt),
              storedEval (G dens q) true x = I (q, x) ∧
              storedEval (G dens q) false x = E4 (q, x)) ∧
            IsOpen A ∧ a.retained ×ˢ Metric.closedBall (0 : ℂ) (7 / 4) ⊆ A ∧ A ⊆ Ω ∧
            0 < δ ∧ δ ≤ nR ∧ 1 < Rd ∧ Rd ≤ dR ∧ Rd ≤ 5 / 4 ∧ 0 < r ∧ r ≤ rg ∧ 0 < aff ∧
            0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (q : GenerationParam k × ℂ)
                (x : MPt),
              G dens q (.density false) x = dens (q, x) ∧
              G dens q (.density true) x = (dens (q, x))⁻¹) ∧
            (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart W.chartRadius c) ∧
            R₁ ≤ 1 + cap ∧ δ + m < nR ∧ Rd + m < dR ∧
            (∃ lam : ℝ, 0 < lam ∧ ∀ p ∈ A, ∀ i, ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
              lam < ‖μ i (p, z)‖) ∧
            (∀ p ∈ A, ∀ i j, ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
              (i.2 ≠ j.2 → 1 / 2 < ‖M i (p, z) 3‖) ∧ (i.1 ≠ j.1 → 1 / 2 < ‖M i (p, z) 4‖)) ∧
            (∀ p ∈ A, ∀ i j, ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
              M j (p, J j (p, hitTransition (fun y => W.frame p.1 p.2 y)
                (fun x v t => W.geodesic p.1 p.2 x v t) W.timeRadius W.chartRadius
                P.physicalChart i j (M i (p, z)))) =
              hitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
                W.timeRadius W.chartRadius P.physicalChart i j (M i (p, z))) ∧
            (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ₁ ∧ ∀ p ∈ A, ∀ (i : K5Chart) (y : P9Pt),
              ‖y 0‖ < δ' → ‖y 1‖ < δ' → ‖y 2‖ < δ' → ‖y 3‖ ≤ 1 → ‖y 4‖ ≤ 1 →
              ∃ z ∈ k5Tube δ Rd, M i (p, z) = y ∧ J i (p, y) = z) ∧
            ∀ p ∈ A,
              ((∀ z ∈ Metric.thickening m (k5Tube δ Rd), (p, z) ∈ Ω ×ˢ k5Tube nR dR) ∧
                (∀ i, ∀ w ∈ Metric.thickening m (launchPhysicalTube δ₁ R₁),
                  AnalyticAt ℂ (J i) (p, w)) ∧
                (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
                  ∀ x ∈ Metric.ball (0 : MPt) r, ∀ q : K5Dir, ‖q‖ < Rd + m →
                  AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
                    G dens w.1 (.graph i) w.2) (p, (x, q)) ∧
                  ∀ s, AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
                    G dens w.1 (.graphDirectionInverse i s) w.2) (p, (x, q))) ∧
                (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
                  ∀ x ∈ Metric.ball (0 : MPt) (2 * rg), ∀ q : K5Dir, ‖q‖ < Rd + m →
                  AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
                    G dens w.1 (.graphBeforeEvaluation i) w.2) (p, (x, q))) ∧
                (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i j : K5Chart) (inv : Bool)
                  (z : P9Pt), G dens p (.multiplier i j inv) z = 0) ∧
                (∀ i j, ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
                  AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt => J j (w.1,
                    hitTransition (fun y => W.frame w.1.1 w.1.2 y)
                      (fun x v t => W.geodesic w.1.1 w.1.2 x v t)
                      W.timeRadius W.chartRadius P.physicalChart i j (M i w))) (p, z) ∧
                  (p, J j (p, hitTransition (fun y => W.frame p.1 p.2 y)
                      (fun x v t => W.geodesic p.1 p.2 x v t)
                      W.timeRadius W.chartRadius P.physicalChart i j (M i (p, z)))) ∈
                    Ω ×ˢ k5Tube nR dR ∧
                  AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt => hitContactScale
                    (fun y => W.frame w.1.1 w.1.2 y) (fun x v t => W.geodesic w.1.1 w.1.2 x v t)
                    W.timeRadius P.physicalChart (hitTransition (fun y => W.frame w.1.1 w.1.2 y)
                      (fun x v t => W.geodesic w.1.1 w.1.2 x v t) W.timeRadius W.chartRadius
                      P.physicalChart) i j (M i w)) (p, z) ∧
                  hitContactScale (fun y => W.frame p.1 p.2 y)
                    (fun x v t => W.geodesic p.1 p.2 x v t) W.timeRadius P.physicalChart
                    (hitTransition (fun y => W.frame p.1 p.2 y)
                      (fun x v t => W.geodesic p.1 p.2 x v t) W.timeRadius W.chartRadius
                      P.physicalChart) i j (M i (p, z)) ≠ 0)) ∧
              (∀ i, ∀ z ∈ k5Tube δ Rd, J i (p, M i (p, z)) = z) ∧
              (∀ i, ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
                M i (p, z) ∈ launchPhysicalTube δ₁ R₁) ∧
              (∀ Y : GenerationParam k × ℂ → StoredRayTuple ℂ,
                (∀ e i z, storedMoser (Y e) i false z = M i (e, z)) →
                ∀ i j, launchConjugateOverlap (Y p) (fun _ => k5Tube δ Rd)
                    (fun i j => hitOverlap (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
                      W.chartRadius (P.physicalChart i) (P.physicalChart j))
                    (hitTransition (W.frame p.1 p.2) (W.geodesic p.1 p.2) W.timeRadius
                      W.chartRadius P.physicalChart) i j ⊆
                  launchOverlapCore δ Rd η i j) ∧
              (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ y ∈ Metric.ball (0 : MPt) r,
                AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
                  storedEval (G dens w.1) true w.2) (p, y) ∧
                AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
                  storedEval (G dens w.1) false w.2) (p, y) ∧
                storedEval (G dens p) false (storedEval (G dens p) true y) = y) ∧
              ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ m' : ℝ, 0 < m' → m' ≤ m →
              ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), (∀ x, dens (p, x) ≠ 0) →
                dens (p, 0) = 1 →
              ∀ (μ' : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ)
                (φ₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt),
                AN12EvaluationBlock (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
                  (launchMoserFields M J μ' φ₀ (G dens p) p) ∧
                AN12GraphPart P W p.1 p.2 (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
                  (launchMoserFields M J μ' φ₀ (G dens p) p) ∧
                AN12SkyBlock P W p.1 p.2 (an11Domains δ Rd r' rg aff δ₁ R₁ η m')
                  (launchMoserFields M J μ' φ₀ (G dens p) p)

/-- Stored supply with quantitative nearness bounds on `dom` (AN38), expressed directly in the
`AN49*` core symbols of `D_6_2_an49_core_defs_v1`. -/
def AN38StoredSupplyOnM
    (dom : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → GenerationDomains) : Prop :=
  ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      ∀ W : CartanGenerationWitness k, IsCartanGenerationWitness P a W → W.Tb = 2 →
      (∀ p ∈ a.base ×ˢ Metric.ball (0 : ℂ) 3,
        IsHitFlowData (W.metric p.1 p.2) (fun y => W.frame p.1 p.2 y)
          (fun x v t => W.geodesic p.1 p.2 x v t)
          W.radius W.chartRadius W.velocityBound W.timeRadius ∧
        IsHitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
          W.timeRadius W.chartRadius P.physicalChart
          (hitTransition (fun y => W.frame p.1 p.2 y) (fun x v t => W.geodesic p.1 p.2 x v t)
            W.timeRadius W.chartRadius P.physicalChart)) →
      (∀ i, AnalyticOnNhd ℂ (materialSkyBranch
          (fun py : (GenerationParam k × ℂ) × Point => W.frame py.1.1 py.1.2 py.2)
          (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
            W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
          W.timeRadius W.chartRadius (P.physicalChart i))
        (materialSkyDomain (a.base ×ˢ Metric.ball (0 : ℂ) 3) W.chartRadius)) →
      AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
          W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
        ((a.base ×ˢ Metric.ball (0 : ℂ) W.Tin) ×ˢ
          flowDom W.chartRadius W.velocityBound W.timeRadius) →
      ∀ (Ω : Set (GenerationParam k × ℂ)) (nR dR : ℝ)
        (M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
        (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ),
        IsOpen Ω → a.retained ×ˢ Metric.closedBall (0 : ℂ) 2 ⊆ Ω →
        Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) 3 → 0 < nR → 1 < dR →
        (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) →
        (∀ i, AnalyticOnNhd ℂ (μ i) (Ω ×ˢ k5Tube nR dR)) →
        (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
          M i (p, z) = generationFlatToPhysical z ∧
          fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z) →
        (∀ p ∈ Ω, AN9MoserFlowAt P W p (k5Tube nR dR) M μ) →
        ∃ (I E4 : (GenerationParam k × ℂ) × MPt → MPt) (ρE : ℝ), 0 < ρE ∧
        ∀ cap : ℝ, 0 < cap →
        ∃ (N : Set (GenerationParam k)) (δ Rd r rg aff δ₁ R₁ η m : ℝ)
          (J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
          (G : ((GenerationParam k × ℂ) × MPt → ℂ) → GenerationParam k × ℂ →
            StoredRayTuple ℂ),
          δ₁ ≤ cap ∧ 12 * δ₁ ≤ ρE ∧ δ₁ ≤ W.chartRadius ∧
          (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ y ∈ Metric.ball (0 : MPt) ρE,
            AnalyticAt ℂ I ((p, ε), y) ∧ AnalyticAt ℂ E4 ((p, ε), y) ∧
            AnalyticAt ℂ I ((p, ε), E4 ((p, ε), y)) ∧ AnalyticAt ℂ E4 ((p, ε), I ((p, ε), y)) ∧
            I ((p, ε), E4 ((p, ε), y)) = y ∧ E4 ((p, ε), I ((p, ε), y)) = y) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
            storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) true x =
              I ((p, ε), x) ∧
            storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) false x =
              E4 ((p, ε), x)) ∧
          0 < δ ∧ δ ≤ nR ∧ 1 < Rd ∧ Rd ≤ dR ∧ Rd ≤ 5 / 4 ∧ 0 < r ∧ r ≤ rg ∧ 0 < aff ∧
          0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (p : GenerationParam k) (ε : ℂ) (x : MPt),
            launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)
              (.density false) x = dens ((p, ε), x) ∧
            launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)
              (.density true) x = (dens ((p, ε), x))⁻¹) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ y ∈ Metric.ball (0 : MPt) r,
            AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens w.1)
              w.1) true w.2)
              ((p, ε), y) ∧
            AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × MPt => storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens w.1)
              w.1) false w.2)
              ((p, ε), y) ∧
            storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
              (G dens (p, ε)) (p, ε)) false (storedEval (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
              (G dens (p, ε)) (p, ε)) true y) = y) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
            m' ≤ rg → ∀ s, AN49SuppliedComponent s →
            StoredRayAnalyticOn N (3 / 2) (dom δ Rd r' rg aff δ₁ R₁ η m')
              (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) s) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (r' m' : ℝ), r' + m' ≤ r → m' ≤ m →
            m' ≤ rg → ∀ i j,
            (∀ q, StoredRayAnalyticOn N (3 / 2) (dom δ Rd r' rg aff δ₁ R₁ η m')
              (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) (.contact i j q)) ∧
            componentAnalyticOn (E := P9Pt) N (3 / 2)
              ((dom δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false))
              (fun p ε => an49NormalizedMultiplier (launchMoserFields M J μ
                (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε))
                (an49Transition P W p ε) (an49Scale P W p ε) i j) ∧
            ∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ z : P9Pt,
              z ∈ (dom δ Rd r' rg aff δ₁ R₁ η m').parent (.multiplier i j false) →
              an49NormalizedMultiplier (launchMoserFields M J μ
                (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε))
                (an49Transition P W p ε) (an49Scale P W p ε) i j z ≠ 0) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ i j,
            launchConjugateOverlap (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) (fun _ => k5Tube δ Rd) (an49Overlap P W p ε)
                (an49Transition P W p ε) i j ⊆
              launchOverlapCore δ Rd η i j) ∧
          (∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ m' : ℝ, 0 < m' → m' ≤ m →
          ∀ dens : (GenerationParam k × ℂ) × MPt → ℂ, (∀ q x, dens (q, x) ≠ 0) →
            (∀ q, dens (q, 0) = 1) →
          ∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ) (bound : ℝ)
            (Gt : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
            (Ht : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
            (It Xt Tt : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ))
            (comparison : GenerationParam k → ℂ → RayHom K5Chart K5Chart),
            AN49OuterClause a W (an49Normalizer P W N (dom δ Rd r' rg aff δ₁ R₁ η m')
              (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) opt bound Gt Ht It Xt Tt comparison) ∧
            AN49NormalizerInputs P W (an49Normalizer P W N (dom δ Rd r' rg aff δ₁ R₁ η m')
              (fun p ε => launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2)
                (G dens (p, ε)) (p, ε)) opt bound Gt Ht It Xt Tt comparison)) ∧
          R₁ ≤ 1 + cap ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i : K5Chart),
            ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
            storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z ∈ launchPhysicalTube δ₁ R₁) ∧
          (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i j : K5Chart),
            ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
            (i.2 ≠ j.2 → 1 / 2 < ‖storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z 3‖) ∧
            (i.1 ≠ j.1 → 1 / 2 < ‖storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z 4‖)) ∧
          (∃ lam : ℝ, 0 < lam ∧ ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i : K5Chart),
            ∀ z ∈ Metric.thickening m (k5Tube δ Rd),
            lam < ‖(launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) (.moserMultiplier i false) z‖) ∧
          (∃ nJ dJ : ℝ, δ + m < nJ ∧ Rd + m < dJ ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
              ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i j : K5Chart),
              ∀ z ∈ Metric.thickening m (launchOverlapCore δ Rd η i j),
              storedPoint (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i j z ∈ k5Tube nJ dJ ∧
              storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) j false (storedPoint (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i j z) =
                an49Transition P W p ε i j (storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z)) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart) (q : Fin 5),
              componentAnalyticOn (E := P9Pt) N (3 / 2) (k5Tube nJ dJ)
                (fun p ε => (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) (.moser i false q))) ∧
            (∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ) (i : K5Chart),
              componentAnalyticOn (E := P9Pt) N (3 / 2) (k5Tube nJ dJ)
                (fun p ε => (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) (.moserMultiplier i false))) ∧
            ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
              ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i : K5Chart), ∀ z ∈ k5Tube nJ dJ,
              (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) (.moserMultiplier i false) z ≠ 0) ∧
          (∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ₁ ∧ ∀ (dens : (GenerationParam k × ℂ) × MPt → ℂ), ∀ p ∈ N,
            ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ (i : K5Chart) (y : P9Pt),
            ‖y 0‖ < δ' → ‖y 1‖ < δ' → ‖y 2‖ < δ' → ‖y 3‖ ≤ 1 → ‖y 4‖ ≤ 1 →
            ∃ z ∈ k5Tube δ Rd, storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i false z = y ∧ storedMoser (launchMoserFields M J μ (fun q => an49Transition P W q.1 q.2) (G dens (p, ε)) (p, ε)) i true y = z) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ y : MPt,
            ‖y‖ < ρE → ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖) ∧
          r ≤ ρE ∧
          (∃ S : Set ((GenerationParam k × ℂ) × MPt), IsOpen S ∧
            (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2),
              ∀ x ∈ Metric.ball (0 : MPt) ρE, ((p, ε), x) ∈ S) ∧
            AnalyticOnNhd ℂ (fun w : (GenerationParam k × ℂ) × MPt =>
              ∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
                ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
                  (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) S ∧
            (∀ w ∈ S, ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
                FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
                  (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) / 4 - 1‖ < 1 / 2) ∧
            (∀ w ∈ S, (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x))
                (W.metric w.1.1 w.1.2) w.2).det ≠ 0) ∧
            (∀ w ∈ S, w.2 = 0 → (∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index,
                FixedTangent.metric i j * ((ActualNonlinearMetricPullback.pullback
                  (fun x => I (w.1, x)) (W.metric w.1.1 w.1.2) w.2)⁻¹) i j) = 4)) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2),
            ∀ x ∈ Metric.ball (0 : MPt) ρE, ‖I ((p, ε), x)‖ < W.chartRadius / 5) ∧
          (∀ p ∈ N, ∀ ε ∈ Metric.closedBall (0 : ℂ) (3 / 2), ∀ y : MPt, ‖y‖ < ρE →
            ‖E4 ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧ ‖I ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
            ‖(∑ i : FixedTangent.Index, ∑ j : FixedTangent.Index, FixedTangent.metric i j *
                ((ActualNonlinearMetricPullback.pullback (fun x => I ((p, ε), x))
                  (W.metric p ε) y)⁻¹) i j) / 4 - 1‖ ≤ ‖y‖ / ρE)

end ProjectiveTwistorEinsteinGerms.Cards
