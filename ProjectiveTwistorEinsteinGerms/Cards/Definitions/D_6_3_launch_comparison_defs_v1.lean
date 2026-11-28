module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_physical_hit_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_radial_frame_column
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts
public import Mathlib.Topology.ContinuousMap.Compact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hilbert_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_a_3_coeff_native_system
public import Mathlib.Analysis.Analytic.Constructions
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_angular_graph_jet
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_frame_algebra
public import Mathlib.Analysis.Analytic.Composition
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_clocked_optical_hessian

/-! Definitions used in the component proofs of Theorem 6.3. -/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section ActualGeodesicPhase

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open GenericAnalyticGeodesic (State inverseField vectorField acceleration)

open scoped Topology

/-- The phase of the actual geodesic supplied by the physical hit data
consists of its position and its ordinary complex time derivative. -/
def physicalGeodesicPhase (γ : ℂ → Point → Point → ℂ → Point) (x v : Point)
    (z : ℂ × ℂ) : State := (γ z.1 x v z.2, deriv (γ z.1 x v) z.2)

/-- The same physical phase with a launch velocity depending on amplitude. -/
def physicalMovingGeodesicPhase (γ : ℂ → Point → Point → ℂ → Point) (x : Point) (v : ℂ → Point)
    (z : ℂ × ℂ) : State := physicalGeodesicPhase γ x (v z.1) z

end ActualGeodesicPhase

section MarkedHilbertJet

open FixedTangent PlaneWaves CoordinateFields ActualMetricCovariantSlotCommutator

open scoped Topology BigOperators

/-- The actual signed pullback Hilbert form minus the fixed flat form which
enters the §6.2 Moser path. -/
def actualHilbertGap (P : GenerationPresentation) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (i : K5Chart) (z : P9Pt) : P9Pt →L[ℂ] ℂ :=
  (generationHilbertFrameSign i • hilbertForm g F P.physicalChart i (P.toPhysical i z)).comp
    (fderiv ℂ (P.toPhysical i) z) - k5AlphaCLM z

end MarkedHilbertJet

section PrescribedMoserField

open Filter Amplitude

open scoped Topology BigOperators

abbrev PrescribedMoserField.Basis5 := Fin 5

open PrescribedMoserField

def PrescribedMoserField.basis (i : Basis5) : P9Pt := Pi.single i 1

/-- Use e₀ as transverse vector. The four remaining tests a₀eᵣ − aᵣe₀
lie in the kernel of the actual contact form. Row zero imposes horizontality. -/
def PrescribedMoserField.system {K : Type} [CommRing K] (a : Basis5 → K) (ω : Matrix Basis5 Basis5 K) :
    Matrix Basis5 Basis5 K := fun i j =>
  Fin.cases (a j) (fun r => a 0 * ω j r.succ - a r.succ * ω j 0) i

def PrescribedMoserField.rhs {K : Type} [CommRing K] (a γ : Basis5 → K) : Basis5 → K :=
  Fin.cases 0 (fun r => -(a 0 * γ r.succ - a r.succ * γ 0))

def PrescribedMoserField.flatRows (r s : ℂ) : Matrix Basis5 Basis5 ℂ :=
  ![![1,r,0,0,s], ![0,0,1,0,0], ![0,-1,0,0,0], ![0,0,0,0,-1], ![0,0,0,1,0]]

/-- A single coordinate formula on the chosen chart for every path time and
amplitude. On its invertible locus this is the unique horizontal field. -/
def PrescribedMoserField.canonicalField
    (α : P9Pt → P9Pt →L[ℂ] ℂ) (γ : P9Pt →L[ℂ] ℂ) (x : P9Pt) : P9Pt :=
  let a := fun i => α x (basis i)
  let ω : Matrix Basis5 Basis5 ℂ := fun j i => formDeriv α x (basis j) (basis i)
  ((system a ω)⁻¹).mulVec (rhs a (fun i => γ (basis i)))

end PrescribedMoserField

section ActualMoserFieldJet

open FixedTangent PlaneWaves CoordinateFields Filter PrescribedMoserField

open scoped Topology BigOperators

local notation "ChartCovector" => (P9Pt →L[ℂ] ℂ)

/-- The exact Moser interpolating form of §6.2 in a fixed model chart. -/
def generationMoserPathForm (γ : P9Pt → ChartCovector) (t : ℂ) (z : P9Pt) : ChartCovector :=
  k5AlphaCLM z + t • γ z

/-- The prescribed horizontal field with the actual Hilbert gap as forcing.
The complex path time is restricted to the real interval when used in the
Moser equation. -/
def actualGenerationMoserField {U : Type*} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (v : U × ℂ × P9Pt) : P9Pt :=
  let gap := actualHilbertGap P (g v.1) (F v.1) i
  canonicalField (generationMoserPathForm gap v.2.1) (gap v.2.2) v.2.2

/-- The actual signed Hilbert equations tested on a candidate velocity. -/
def actualMoserHorizontal {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (q : U × ℂ × P9Pt) (y : P9Pt) : Prop :=
  let gap := actualHilbertGap P (g q.1) (F q.1) i
  let form := generationMoserPathForm gap q.2.1
  form q.2.2 y = 0 ∧ ∀ w, form q.2.2 w = 0 →
    formDeriv form q.2.2 y w = -gap q.2.2 w

end ActualMoserFieldJet

section ActualMaterialSkyJets

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology Matrix

/-- The fixed material point and old angle in the actual physical sky. -/
def fixedMaterialSkyPath (F : ℂ × Point → Matrix Index Index ℂ)
    (Γ : ℂ × (Point × Point × ℂ) → Point) (c : Bool × Bool)
    (x : Point) (z : ℂ × ℂ) (u : ℂ × ℂ) : Point :=
  materialSkyFlow F Γ c ((u.1,x,z),u.2)

def fixedMaterialSkyVelocity (F : ℂ × Point → Matrix Index Index ℂ)
    (Γ : ℂ × (Point × Point × ℂ) → Point) (c : Bool × Bool)
    (x : Point) (z : ℂ × ℂ) (u : ℂ × ℂ) : Point :=
  deriv (fun t => fixedMaterialSkyPath F Γ c x z (u.1,t)) u.2

end ActualMaterialSkyJets

section AnalyticMoserPathLift

open AnalyticRadialLift Filter

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

/-- Constant trajectory with its marked initial value. -/
def constantMoserPath : P9Pt →L[ℂ] MoserPath :=
  ({ toFun := ContinuousMap.const Segment
     map_add' := fun _ _ => by ext t; rfl
     map_smul' := fun _ _ => by ext t; rfl } : P9Pt →ₗ[ℂ] MoserPath).mkContinuous 1 (fun z => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg z)).mpr (fun _ => le_rfl))

/-- Integral of the continuous path from the specified initial time. -/
def moserPrimitiveFrom (initial : Segment) : MoserPath →L[ℂ] MoserPath :=
  let P := VolterraPrimitive.primitiveCLM (F := P9Pt)
  P - (constantMoserPath.comp ((ContinuousMap.evalCLM ℂ initial).comp P))

end AnalyticMoserPathLift

section MoserContactPullback

open Set Filter

open scoped Topology Interval BigOperators

local notation "Covector" => (P9Pt →L[ℂ] ℂ)

/-- The scalar in the contact Moser equation. The same fixed transverse
coordinate reads the contact-line frame along the full path. -/
def contactMoserRate (γ : P9Pt → Covector) (θ ν : ℂ)
    (field : P9Pt → P9Pt) (x : P9Pt) : ℂ :=
  let α := generationMoserPathForm γ θ
  let e := PrescribedMoserField.basis 0
  (ν * γ x e + formDeriv α x (field x) e) / α x e

/-- Exponentiate the integral of the scalar coefficient along the same
real trajectory starting at the prescribed time. -/
def contactMoserMultiplier (a : ℝ) (rate : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (∫ s in a..t, rate s)

end MoserContactPullback

section MoserTrajectoryUniqueness

open Set Filter AnalyticRadialLift

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

/-- The actual times zero and one are interior to the analytic path segment. -/
def moserInitialTime : Segment := ⟨1 / 3, by norm_num, by norm_num⟩

def moserFinalTime : Segment := ⟨2 / 3, by norm_num, by norm_num⟩

/-- Extend evaluation past the ends of the rescaled time segment by clipping. -/
def moserPathAt (f : MoserPath) (t : ℝ) : P9Pt :=
  f (Set.projIcc 0 1 zero_le_one t)

/-- Each path uses the same identity initial data and the actual
nonautonomous equation on the real time interval. The field is analytic
jointly at its trajectory points, yielding time-local Lipschitz control. -/
def MoserPathSolves {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (Y : U × ℂ × P9Pt → P9Pt) (q : U × P9Pt) (f : MoserPath) : Prop :=
  f moserInitialTime = q.2 ∧
    (∀ s : Segment, AnalyticAt ℂ Y (q.1,((s : ℝ) : ℂ),f s)) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (moserPathAt f) (Y (q.1,(t : ℂ),moserPathAt f t)) t

end MoserTrajectoryUniqueness

section ActualMoserPathData

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Set Filter

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

def actualMoserRescaledField {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ) (q : U × ℂ × P9Pt) : P9Pt :=
  (3 : ℂ) • actualGenerationMoserField P i g F (q.1, 3 * q.2.1 - 1, q.2.2)

def actualMoserRealFlow (f : MoserPath) (t : ℝ) : P9Pt :=
  moserPathAt f ((t + 1) / 3)

/-- The rate of the same trajectory used in the physical normalizing map. -/
def actualMoserPathMultiplier {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ) (q : U × P9Pt)
    (f : MoserPath) : ℂ :=
  contactMoserMultiplier (moserInitialTime : ℝ)
    (fun t => contactMoserRate (actualHilbertGap P (g q.1) (F q.1) i) (3 * (t : ℂ) - 1) 3
      (fun w => actualMoserRescaledField P i g F (q.1,(t : ℂ),w)) (moserPathAt f t))
    (moserFinalTime : ℝ)

def actualMoserFieldEquations {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (q : U × ℂ × P9Pt) : Prop :=
  actualMoserHorizontal P i g F q (actualGenerationMoserField P i g F q)

/-- The actual field is analytic and the invertible horizontal system
determines the velocity throughout a neighborhood of this point. -/
def ActualMoserRegularAt {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (q : U × ℂ × P9Pt) : Prop :=
  AnalyticAt ℂ (actualGenerationMoserField P i g F) q ∧
    ∀ᶠ w in 𝓝 q, ∀ y, y = actualGenerationMoserField P i g F w ↔
      actualMoserHorizontal P i g F w y

/-- The pointwise data of one actual path and its contact multiplier.
There is only one such pair at a parameter and initial point. -/
structure ActualMoserPathData {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (P : GenerationPresentation) (i : K5Chart) (g : U → MetricField)
    (F : U → Point → Matrix Index Index ℂ) (q : U × P9Pt) (f : MoserPath) (m : ℂ) : Prop where
  solves : MoserPathSolves (actualMoserRescaledField P i g F) q f
  multiplier : m = actualMoserPathMultiplier P i g F q f
  unit : m ≠ 0
  equations : ∀ t ∈ Icc (0 : ℝ) 1,
    let u := actualMoserRealFlow f t
    P.fromPhysical i (P.toPhysical i u) = u ∧
      actualMoserFieldEquations P i g F (q.1, (t : ℂ), u)
  regular : ∀ t ∈ Icc (0 : ℝ) 1,
    ActualMoserRegularAt P i g F (q.1,(t : ℂ),actualMoserRealFlow f t)

/-- Use the pullback by the actual normalizing map at one initial point. -/
def actualMoserPullback {U : Type} (P : GenerationPresentation) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (M : U × P9Pt → P9Pt) (m : U × P9Pt → ℂ) (q : U × P9Pt) : Prop :=
  ∀ v : P9Pt, generationHilbertFrameSign i *
    hilbertForm (g q.1) (F q.1) P.physicalChart i (M q)
      (fderiv ℂ (fun w => M (q.1,w)) q.2 v) = m q * k5AlphaCLM q.2 v

end ActualMoserPathData

section MoserInverseComparison

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

def moserAtAmplitude (Y : ℂ → StoredRayTuple ℂ) (i : K5Chart) (inv : Bool)
    (z : ℂ × P9Pt) : P9Pt := storedMoser (Y z.1) i inv z.2

end MoserInverseComparison

section ActualMoserOverlapDomains

open Filter

open scoped Topology

/-- The part of a physically conjugated overlap on which the stored target
inverse has its buffered domain and belongs to the image of the same Moser chart. -/
def bufferedConjugatedOverlap (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (physical : RayTuple K5Chart) (i j : K5Chart) : Set P9Pt :=
  {z | let w := storedMoser Y i false z
       let target := physical.2.2.1 i j w
       z ∈ D.chart i ∧ w ∈ physical.2.1 i j ∧
       (∀ q : Fin 5, target ∈ D.core (.moser j true q)) ∧
       target ∈ storedMoser Y j false '' D.chart j}

/-- The local reverse inclusion for the actual conjugated overlap.
The forward inclusion belongs to the existing chart-normalization law. -/
def HasConjugatedOverlapNearMarkedSky (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ)
    (physical normalized : ℂ → RayTuple K5Chart) : Prop :=
  ∀ (i j : K5Chart) (z : P9Pt), CompactModelSkyOverlap i j z →
    ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
      u.2 ∈ bufferedConjugatedOverlap D (Y u.1) (physical u.1) i j →
      u.2 ∈ (normalized u.1).2.1 i j

end ActualMoserOverlapDomains

section MarkedDirectionInverse

open FixedTangent PlaneWaves CoordinateFields Set Filter

open scoped Topology

def retainedPhysicalAngles : Set (ℂ × ℂ) :=
  Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1

def materialDirectionProjection (J : P9Pt → P9Pt)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (T R : ℝ) (c : Bool × Bool) (p : Point × (ℂ × ℂ)) : ℂ × ℂ :=
  let y := J (skyBranch F γ T R p.1 c p.2).1
  (y 2,y 4)

end MarkedDirectionInverse

section StoredMaterialEvaluation

open FixedTangent PlaneWaves CoordinateFields Filter Set

open scoped Topology

/-- The direction stored by the finite or analytic normalization is read at
the *evaluated* coordinate. Its source is still the original physical launch. -/
def preEvaluationOldAngle (Y : StoredRayTuple ℂ) (i : K5Chart) (x : MPt) (q : K5Dir) : K5Dir :=
  fun j => Y (.graphDirectionInverse i j) (storedEval Y false x,q)

end StoredMaterialEvaluation

section CentralStoredGradient

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

abbrev storedNorthChart : K5Chart := (false, false)

def storedNorthOldAngle (Y : StoredRayTuple ℂ) (x : MPt) (q : K5Dir) : ℂ × ℂ :=
  (Y (.graphDirectionInverse (false, false) 0) (x, q),
    Y (.graphDirectionInverse (false, false) 1) (x, q))

def storedNorthPhysicalPoint (P : GenerationPresentation) (Y : StoredRayTuple ℂ)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (R T : ℝ)
    (x : MPt) (q : K5Dir) : P9Pt :=
  let e := P.physicalChart
  let c := e storedNorthChart
  atlasCoord (hitTransition F γ T R e)
    (skyFamily F γ T R e (storedEval Y true x) c.1 c.2 (storedNorthOldAngle Y x q)) storedNorthChart

/-- The prescribed forward Moser map is inverse to the stored inverse on
the actual physical sky branch used by the same normalized scalar graph. -/
def IsActualNorthInverse (P : GenerationPresentation) (Y : StoredRayTuple ℂ)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (R T : ℝ)
    (q : K5Dir) : Prop :=
  ∀ᶠ x in 𝓝 (0 : MPt),
    let w := storedNorthPhysicalPoint P Y F γ R T x q
    storedMoser Y storedNorthChart false (storedMoser Y storedNorthChart true w) = w

def IsNorthStorageAnalytic (D : GenerationDomains) (Y : StoredRayTuple ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun p : MPt × K5Dir => Y (.graph storedNorthChart) p)
    (D.parent (.graph storedNorthChart)) ∧
  (∀ s, AnalyticOnNhd ℂ (fun p : MPt × K5Dir => Y (.graphDirectionInverse storedNorthChart s) p)
    (D.parent (.graphDirectionInverse storedNorthChart s))) ∧
  ∀ s, AnalyticOnNhd ℂ (fun z : P9Pt => Y (.moser storedNorthChart false s) z)
    (D.parent (.moser storedNorthChart false s))

def northGraphCovector (q : K5Dir) : MPt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (0, 0)) +
    q 0 • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (1, 0)) +
    q 1 • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (0, 1)) +
    (q 0 * q 1) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (1, 1))

end CentralStoredGradient

section StoredCentralAngleBranches

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

def centralStoredAngle (Y : StoredRayTuple ℂ) (i : K5Chart) (q : K5Dir) : K5Dir :=
  fun j => Y (.graphDirectionInverse i j) (0,q)

def centralStoredPhysicalHit (P : GenerationPresentation) (Y : StoredRayTuple ℂ)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (R T : ℝ)
    (i : K5Chart) (q : K5Dir) : P9Pt :=
  let c := P.physicalChart i
  let u := centralStoredAngle Y i q
  atlasCoord (hitTransition F γ T R P.physicalChart)
    (skyFamily F γ T R P.physicalChart 0 c.1 c.2 (u 0,u 1)) i

end StoredCentralAngleBranches

section ActualStoredSkyReadback

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

def storedSkyOldAngleHit (P : GenerationPresentation) (i : K5Chart)
    (F : ℂ → Point → Matrix Index Index ℂ) (γ : ℂ → Point → Point → ℂ → Point)
    (R T : ℝ) (v : ℂ × (Point × K5Dir)) : P9Pt :=
  (skyBranch (F v.1) (γ v.1) T R v.2.1 (P.physicalChart i) (v.2.2 0,v.2.2 1)).1

end ActualStoredSkyReadback

section NineDirectionGeometry

open FixedTangent CoordinateFields Filter

open scoped Topology BigOperators

/-- Four-evaluation order: constant, ϱ, ζ, ϱζ. The first spin index varies first. -/
def nineSpinEntries (v : Index → ℂ) : Fin 4 → ℂ :=
  ![v (0,0),v (1,0),v (0,1),v (1,1)]

def nineInverseEntries (A : Matrix Index Index ℂ) : Fin 10 → ℂ :=
  ![A (0,0) (0,0), A (0,0) (1,0), A (0,0) (0,1), A (0,0) (1,1),
    A (1,0) (1,0), A (1,0) (0,1), A (1,0) (1,1),
    A (0,1) (0,1), A (0,1) (1,1), A (1,1) (1,1)]

def nineGraphCovectors (graph : MPt → K5Dir → ℂ) (x : MPt) (j : Fin 9) : Index → ℂ :=
  let u : ℂ × ℂ := nineDirectionGrid j
  fun i => fderiv ℂ (fun y => graph y ![u.1,u.2]) x (Pi.single i 1)

def nineTraceRhs : Fin 10 → ℂ := Fin.lastCases 4 (fun _ => 0)

end NineDirectionGeometry

section PhysicalOverlapBySkyGluing

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

def rechartHitAngle (a b : Bool) (s : ℂ) : ℂ := if a = b then s else s⁻¹

def rechartHitDirection (c d : Bool × Bool) (w : P9Pt) : ℂ × ℂ :=
  (rechartHitAngle c.1 d.1 (w 3), rechartHitAngle c.2 d.2 (w 4))

/-- A spatial domain independent of the metric and of the amplitude, in the
physical hit chart. Both affine spin representatives must be in their buffers. -/
def physicalSkyOverlapBuffer (r : ℝ) (c d : Bool × Bool) (w : P9Pt) : Prop :=
  ‖hitBase c w‖ < r / 5 ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4 ∧
  (c.1 ≠ d.1 → w 3 ≠ 0) ∧ (c.2 ≠ d.2 → w 4 ≠ 0) ∧
  ‖(rechartHitDirection c d w).1‖ < 5 / 4 ∧ ‖(rechartHitDirection c d w).2‖ < 5 / 4

end PhysicalOverlapBySkyGluing

section StoredOverlapMultiplierRead

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- The local read of the stored overlap multiplier by the exact contact
law. Both stored scalar entries and the normalized point coordinates are
read on their own cores. -/
def StoredInterchartMultiplierRead (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ)
    (i j : K5Chart) (z : P9Pt) : Prop :=
  let Q := fun u : ℂ × P9Pt => storedPoint (Y u.1) i j u.2
  let e₀ : P9Pt := Pi.single 0 1
  AnalyticAt ℂ Q (0,z) ∧
  ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z),
    (∀ q, u.2 ∈ D.core (.contact i j q)) ∧
    (∀ inv, u.2 ∈ D.core (.multiplier i j inv)) ∧
    Y u.1 (.multiplier i j false) u.2 =
      k5AlphaCLM (Q u) (fderiv ℂ (fun w => Q (u.1,w)) u.2 e₀) ∧
    Y u.1 (.multiplier i j false) u.2 * Y u.1 (.multiplier i j true) u.2 = 1

end StoredOverlapMultiplierRead

section FiniteMarkedDensityFromTrace

open Amplitude Filter

open scoped Topology

/-- Reconstruct the marked density in the finite coefficient algebra from its
squared value and the chosen nonzero residue. The divisor stays at the mark. -/
def markedDensityIter (N : ℕ) (s : JetAlgebra N) (a : ℂ) : ℕ → JetAlgebra N
  | 0 => algebraMap ℂ _ a
  | n + 1 =>
    let x := markedDensityIter N s a n
    x + algebraMap ℂ _ (2*a)⁻¹ * (s-x^2)

end FiniteMarkedDensityFromTrace

section FourEvaluationJet

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

/-- The four evaluations in exactly the order of the source formula. -/
def fourPointDirection (j : Fin 4) : K5Dir :=
  ![(![0,0] : K5Dir), ![1,0], ![0,1], ![1,1]] j

def preEvalGraph (Y : ℂ → StoredRayTuple ℂ) (i : K5Chart) (q : K5Dir) (z : ℂ × MPt) : ℂ :=
  Y z.1 (.graphBeforeEvaluation i) (z.2,q)

def storedEvalFamily (Y : ℂ → StoredRayTuple ℂ) (inverse : Bool) (z : ℂ × MPt) : MPt :=
  storedEval (Y z.1) inverse z.2

structure StoredFourEvaluationLaws (Y : ℂ → StoredRayTuple ℂ) : Prop where
  evalAnalytic : ∀ inv, AnalyticAt ℂ (storedEvalFamily Y inv) (0,0)
  graphAnalytic : ∀ i q, ‖q‖ ≤ 1 → AnalyticAt ℂ (preEvalGraph Y i q) (0,0)
  inverseOrigin : storedEval (Y 0) true 0 = 0
  forwardDerivative : HasFDerivAt (storedEval (Y 0) false) (ContinuousLinearMap.id ℂ MPt) 0
  returns : ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ s in 𝓝 (0 : ℂ),
    storedEval (Y s) false (storedEval (Y s) true x) = x
  reads : ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ s in 𝓝 (0 : ℂ),
    storedEval (Y s) false x = generationEvaluation (fun q => preEvalGraph Y (false,false) q (s,x))
  composed : ∀ i q, ‖q‖ ≤ 1 → ∀ᶠ x in 𝓝 (0 : MPt), ∀ᶠ s in 𝓝 (0 : ℂ),
    Y s (.graph i) (x,q) = preEvalGraph Y i q (s,storedEval (Y s) true x)

end FourEvaluationJet

section LaunchSlopeJets

open Amplitude Filter Metric

open scoped Topology

/-- The outer function of the slope: `dσ_ε(x)((A_ε(x)ᵀ)⁻¹ ∇ₓ f_ε(x))`. -/
def to7SlopeOuter {ι : Type} [Fintype ι] [DecidableEq ι] (σ f : ℂ × (ι → ℂ) → ℂ)
    (A : ℂ × (ι → ℂ) → Matrix ι ι ℂ) (p : ℂ × (ι → ℂ)) : ℂ :=
  fderiv ℂ (fun y => σ (p.1, y)) p.2
    ((Matrix.transpose (A p))⁻¹.mulVec
      (fun k => fderiv ℂ (fun y => f (p.1, y)) p.2 (Pi.single k 1)))

end LaunchSlopeJets

section PhysicalTransitionJets

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude

open scoped Topology

/-- Launch at the physical source slice; change only the affine spin
representatives, keeping the point and the projective null direction. -/
def overlapBranchArgument (c d : Bool × Bool) (u : ℂ × P9Pt) : ℂ × (Point × (ℂ × ℂ)) :=
  (u.1,hitBase c u.2,rechartHitDirection c d u.2)

end PhysicalTransitionJets

section StoredContactConjugacy

open FixedTangent CoordinateFields PlaneWaves Amplitude Filter

open scoped Topology

/-- A chart transition is evaluated only on its actual overlap. -/
def contactOverlapGerm (S : ℂ → RayTuple K5Chart) (i j : K5Chart) (z : P9Pt) : Prop :=
  ∀ᶠ u : ℂ × P9Pt in 𝓝 (0,z), u.2 ∈ (S u.1).2.1 i j

def physicalContactMap (R : ℂ → RayTuple K5Chart) (i j : K5Chart) (u : ℂ × P9Pt) : P9Pt :=
  (R u.1).2.2.1 i j u.2

def contactFrameMap (Y : ℂ → StoredRayTuple ℂ) (i : K5Chart) (inv : Bool)
    (u : ℂ × P9Pt) : P9Pt := storedMoser (Y u.1) i inv u.2

end StoredContactConjugacy

section StoredOverlapSeed

open Filter Metric Set

open scoped Topology

/-- A fixed marked point of each overlap persists at small amplitudes. The
actual coordinate maps are supplied separately by the same normalization. -/
def HasMarkedOverlapSeeds (S : ℂ → RayTuple K5Chart) : Prop :=
  ∀ (i j : K5Chart) (z : P9Pt), CompactModelSkyOverlap i j z →
    ∀ᶠ ε in 𝓝 (0 : ℂ), z ∈ (S ε).2.1 i j

end StoredOverlapSeed

section StoredForwardBridge

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- From marked residue metrics, joint germs and the finite metric/frame jet
comparison to the actual finite stored Moser components. This interface is
shared byte for byte by its proof and the finite-stage application. -/
def StoredForwardOfMarkedMetricJets : Prop :=
  ∀ (N : ℕ) (P : GenerationPresentation) (_hP : IsGenerationPresentation P)
    (g h : ℂ → MetricField) (F G : ℂ → Point → Matrix Index Index ℂ)
    {l l' : ℂ} {ρ σ R S : ℝ} (_normal : IsMarkedNormalEinsteinOn l (g 0) ρ)
    (_normal' : IsMarkedNormalEinsteinOn l' (h 0) σ)
    (_hR : 0 < R) (_rad : IsRadialFrameOn (g 0) R (F 0))
    (_hS : 0 < S) (_rad' : IsRadialFrameOn (h 0) S (G 0))
    (_joint : ∀ j l, AnalyticAt ℂ (fun q : ℂ × Point => g q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => h q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => F q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => G q.1 q.2 j l) (0,0))
    (_phys : ∀ᶠ x in 𝓝 (0:Point), ∀ j l, jetTrunc N (fun ε => g ε x j l) = jetTrunc N (fun ε => h ε x j l) ∧
      jetTrunc N (fun ε => F ε x j l) = jetTrunc N (fun ε => G ε x j l))
    (D E : GenerationDomains) (_bufD : HasCommonSkyBuffer D) (_bufE : HasCommonSkyBuffer E)
    (Y Z : ℂ → StoredRayTuple ℂ),
    (∀ᶠ ε in 𝓝 (0:ℂ), IsPrescribedMoser P (hilbertForm (g ε) (F ε) P.physicalChart) D (Y ε) ∧
      IsPrescribedMoser P (hilbertForm (h ε) (G ε) P.physicalChart) E (Z ε)) →
    ∀ (X : StoredRayTuple (JetAlgebra N)),
      (∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x)) →
      ∀ (i : K5Chart) (j : Fin 5) (z : P9Pt), CompactModelSky z →
        X (.moser i false j) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => Z ε (.moser i false j) x)

end StoredForwardBridge

section LaunchRayIdentify

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology NNReal

/-- The change of `ℙ¹` chart from the boolean chart `a` to `a'`. -/
def tr3P1Conv (a a' : Bool) (u : ℂ) : ℂ := if a = a' then u else u⁻¹

/-- The change of `ℙ¹ × ℙ¹` chart from `(A, B)` to `(a', b')`. -/
def tr3Conv (A B a' b' : Bool) (u : ℂ × ℂ) : ℂ × ℂ :=
  (tr3P1Conv A a' u.1, tr3P1Conv B b' u.2)

end LaunchRayIdentify

section LaunchRayCore

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- The contribution of one side to `LaunchRayJetAgreement` at `z`. -/
def tr3RaySide (P : GenerationPresentation) (Y : ℂ → StoredRayTuple ℂ)
    (S : ℂ → RayTuple K5Chart) (g : ℂ → MetricField) (i : K5Chart) (z : P9Pt) : Prop :=
  (∃ (ρ : ℝ) (X : ℂ → P9Pt → ℂ → MPt), 0 < ρ ∧
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
        IsLaunchStoredRay P (Y y.1) (g y.1) i y.2 ρ (X y.1 y.2)) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) ρ,
        AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X y.1 y.2.1 y.2.2) ((0 : ℂ), z, u)) ∧
    AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2)
      (((0 : ℂ), launchRayAngle z), launchRayStart P (Y 0) i z) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) ((0 : ℂ), z) ∧
    launchRayStart P (Y 0) i z = 0 ∧
    ∀ (ρ : ℝ) (X : ℂ → P9Pt → ℂ → MPt), 0 < ρ →
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
        IsLaunchStoredRay P (Y y.1) (g y.1) i y.2 ρ (X y.1 y.2)) →
      ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z), ∀ (x : ℂ → MPt) (U : Set ℂ),
        IsLaunchOpticsRay P (Y y.1) (S y.1) (g y.1) i y.2 x U →
          Set.EqOn x (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ)

end LaunchRayCore

section TP3Affine

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- The last affine coordinate as a function of the time `t` and the four stored values
`(c_ij, (F_ij)_{01}, σ_i, σ_j ∘ φ_ij)` (Proposition 5.7). -/
def tp3aPhi (t : ℂ) (v : Fin 4 → ℂ) : ℂ :=
  (v 0)⁻¹ * (t - v 1 / (v 2 * v 3))

/-- The four stored values entering the last affine coordinate at the chart point `z`. -/
def tp3aVec (Y : ℂ → StoredRayTuple ℂ) (i j : K5Chart) (ε : ℂ) (z : P9Pt) : Fin 4 → ℂ :=
  ![Y ε (.multiplier i j false) z, Y ε (.optical i j false 0 1) z, Y ε (.cauchy i 0) z,
    Y ε (.cauchy j 0) (storedPoint (Y ε) i j z)]

end TP3Affine

section TPOpticalNativeAssembly

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology BigOperators

/-- **Interface (P1 and the ray identification).** The graph `T` on `V` reads, in the native
Darboux frame at `z`, the tangent sky along every ray with the ray clauses of the fresh optics
at `z` in chart `i`, on the common part of the parameter domains. -/
def TPNativeReadsRays (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (g : MetricField) (O : K5Chart → K5Chart → Set (Fin 5 → ℂ))
    (φ : K5Chart → K5Chart → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : K5Chart → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → K5Chart × (Fin 5 → ℂ)) (i : K5Chart) (z : P9Pt)
    (V : Set ℂ) (T : ℂ → Fin 2 → Fin 2 → ℂ) : Prop :=
  ∀ (A B : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (U : Set ℂ),
    IsOpen U → Convex ℝ U → (0 : ℂ) ∈ U →
    DifferentiableOn ℂ x U → DifferentiableOn ℂ w U →
    (∀ u ∈ U, AtlasInChart O (Q (x u) A B (w u)) i ∧
      atlasCoord φ (Q (x u) A B (w u)) i = z) →
    storedEval Y true (x 0) = hitBase (P.physicalChart i) (storedMoser Y i false z) →
    (∀ t ∈ U, ∀ v : MPt, metricPair (generationAuxMetric Y g (x t)) (deriv x t) v =
      skyKod φ α Q (x t) v A B (w t) i) →
    (∀ u ∈ U, x u ∈ Metric.ball (0 : MPt) D.pointRadius) →
    ∀ u ∈ U ∩ V, (∀ k l, T u k l = T u l k) ∧ ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) A B w') i) (w u) t =
        ∑ k, c k • (nativeOpticalE z k + ∑ l, T u k l • nativeOpticalF z l)

end TPOpticalNativeAssembly

section TP3OpticalGerm

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- One native graph on `V` with its fundamental matrix, reading the fresh-optics rays of the
chart point `z` of chart `i`. -/
def TP3NativeReads (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart) (g : MetricField) (i : K5Chart) (z : P9Pt)
    (V : Set ℂ) (T : ℂ → Fin 2 → Fin 2 → ℂ) (Fc : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  DifferentiableOn ℂ T V ∧ (∀ u ∈ V, (matDeriv 1 T u).det ≠ 0) ∧
    IsOpticalFundamentalOn V (opticalPotential T) Fc ∧
    TPNativeReadsRays P D Y g S.2.1 S.2.2.1 S.2.2.2.1 S.2.2.2.2.2.1 i z V T

/-- **Interface.** Native optical data of both sides near the core point `x` of chart `i`. -/
def TP3NativeOpticalAgreement (P : GenerationPresentation) (DF DB : GenerationDomains) (N : ℕ)
    (YF YB : ℂ → StoredRayTuple ℂ) (SF SB : ℂ → RayTuple K5Chart) (gF gB : ℂ → MetricField)
    (i : K5Chart) (x : P9Pt) : Prop :=
  ∃ (V : Set ℂ) (TF TB : ℂ → P9Pt → ℂ → Fin 2 → Fin 2 → ℂ)
    (FF FB : ℂ → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    IsOpen V ∧ Convex ℝ V ∧ (0 : ℂ) ∈ V ∧
    (∀ m n, AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => FF q.1 q.2.1 q.2.2 m n) ((0 : ℂ), x, (0 : ℂ))) ∧
    (∀ m n, AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => FB q.1 q.2.1 q.2.2 m n) ((0 : ℂ), x, (0 : ℂ))) ∧
    (∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), x),
      TP3NativeReads P DF (YF q.1) (SF q.1) (gF q.1) i q.2 V (TF q.1 q.2) (FF q.1 q.2) ∧
      TP3NativeReads P DB (YB q.1) (SB q.1) (gB q.1) i q.2 V (TB q.1 q.2) (FB q.1 q.2)) ∧
    ∀ᶠ y in 𝓝 x, ∀ t ∈ V, ∀ m n,
      jetTrunc N (fun ε => FF ε y t m n) = jetTrunc N (fun ε => FB ε y t m n)

/-- The analyticity facts of one side at the core point `x` that the assembly uses. -/
def TP3SideAnalytic (Y : ℂ → StoredRayTuple ℂ) (i j : K5Chart) (m n : Fin 2) (x : P9Pt) : Prop :=
  AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.optical i j false m n) e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.multiplier i j false) e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.hitTime i j) e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => storedPoint (Y e.1) i j e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (Y e.1) i false e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (Y e.1) j false e.2)
    ((0 : ℂ), k5Transition i j x) ∧
  AnalyticAt ℂ (fun e : ℂ × MPt => storedEval (Y e.1) false e.2) ((0 : ℂ), (0 : MPt))

end TP3OpticalGerm

section TP4NativeDet

open Filter Set

open scoped Topology BigOperators

/-- The explicit matrices of the frame change from a frame `(e, f)` to the native frame. -/
def tp4Am (e : Fin 2 → P9Pt) : Matrix (Fin 2) (Fin 2) ℂ := !![e 0 2, e 1 2; e 0 4, e 1 4]

def tp4Cm (e : Fin 2 → P9Pt) : Matrix (Fin 2) (Fin 2) ℂ := !![e 0 1, e 1 1; -e 0 3, -e 1 3]

end TP4NativeDet

section TP4OpticalGerm

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- The native graph `T` reads, near the start, the tangent sky along every fresh-optics ray of
the chart point `z` of chart `i` (the data of `IsLaunchOpticsRay`). -/
def TP4NativeReadsNear (P : GenerationPresentation) (Y : StoredRayTuple ℂ) (g : MetricField)
    (O : K5Chart → K5Chart → Set (Fin 5 → ℂ))
    (φ : K5Chart → K5Chart → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : K5Chart → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → K5Chart × (Fin 5 → ℂ)) (i : K5Chart) (z : P9Pt)
    (T : ℂ → Fin 2 → Fin 2 → ℂ) : Prop :=
  ∀ (A B : Bool) (x : ℂ → MPt) (w : ℂ → ℂ × ℂ) (e f : Fin 2 → P9Pt) (U : Set ℂ)
    (G : ℂ → Fin 2 → Fin 2 → ℂ),
    IsTangentSkyGraph O φ α Q i z A B x w e f U G → (0 : ℂ) ∈ U → Convex ℝ U →
    x 0 = launchRayStart P Y i z →
    (∀ t ∈ U, ∀ v : MPt, metricPair (generationAuxMetric Y g (x t)) (deriv x t) v =
      skyKod φ α Q (x t) v A B (w t) i) →
    ∀ᶠ u in 𝓝 (0 : ℂ), (∀ k l, T u k l = T u l k) ∧ ∀ t : ℂ × ℂ, ∃ c : Fin 2 → ℂ,
      fderiv ℂ (fun w' => atlasCoord φ (Q (x u) A B w') i) (w u) t =
        ∑ k, c k • (nativeOpticalE z k + ∑ l, T u k l • nativeOpticalF z l)

/-- One native graph on `V` with its fundamental matrix, reading the fresh-optics rays of the
chart point `z` of chart `i` near their start. -/
def TP4NativeReads (P : GenerationPresentation) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (g : MetricField) (i : K5Chart) (z : P9Pt) (V : Set ℂ) (T : ℂ → Fin 2 → Fin 2 → ℂ)
    (Fc : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  DifferentiableOn ℂ T V ∧ (∀ u ∈ V, (matDeriv 1 T u).det ≠ 0) ∧
    IsOpticalFundamentalOn V (opticalPotential T) Fc ∧
    TP4NativeReadsNear P Y g S.2.1 S.2.2.1 S.2.2.2.1 S.2.2.2.2.2.1 i z T

/-- **Interface.** Native optical data of both sides near the core point `x` of chart `i`
(same argument order as `LaunchRayJetAgreement`). -/
def TP4NativeOpticalAgreement (P : GenerationPresentation) (N : ℕ)
    (YF YB : ℂ → StoredRayTuple ℂ) (SF SB : ℂ → RayTuple K5Chart) (gF gB : ℂ → MetricField)
    (i : K5Chart) (x : P9Pt) : Prop :=
  ∃ (V : Set ℂ) (TF TB : ℂ → P9Pt → ℂ → Fin 2 → Fin 2 → ℂ)
    (FF FB : ℂ → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    IsOpen V ∧ Convex ℝ V ∧ (0 : ℂ) ∈ V ∧
    (∀ m n, AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => FF q.1 q.2.1 q.2.2 m n) ((0 : ℂ), x, (0 : ℂ))) ∧
    (∀ m n, AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => FB q.1 q.2.1 q.2.2 m n) ((0 : ℂ), x, (0 : ℂ))) ∧
    (∀ᶠ q : ℂ × P9Pt in 𝓝 ((0 : ℂ), x),
      TP4NativeReads P (YF q.1) (SF q.1) (gF q.1) i q.2 V (TF q.1 q.2) (FF q.1 q.2) ∧
      TP4NativeReads P (YB q.1) (SB q.1) (gB q.1) i q.2 V (TB q.1 q.2) (FB q.1 q.2)) ∧
    ∀ᶠ y in 𝓝 x, ∀ t ∈ V, ∀ m n,
      jetTrunc N (fun ε => FF ε y t m n) = jetTrunc N (fun ε => FB ε y t m n)

/-- The analyticity facts of one side at the core point `x` that the assembly uses. -/
def TP4SideAnalytic (Y : ℂ → StoredRayTuple ℂ) (i j : K5Chart) (m n : Fin 2) (x : P9Pt) : Prop :=
  AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.optical i j false m n) e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.multiplier i j false) e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => Y e.1 (.hitTime i j) e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => storedPoint (Y e.1) i j e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (Y e.1) i false e.2) ((0 : ℂ), x) ∧
  AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (Y e.1) j false e.2)
    ((0 : ℂ), k5Transition i j x) ∧
  AnalyticAt ℂ (fun e : ℂ × MPt => storedEval (Y e.1) false e.2) ((0 : ℂ), (0 : MPt))

end TP4OpticalGerm

section TP4NativeFamily

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- The native graph along the stored ray `X`. -/
def tp4T (Y : ℂ → StoredRayTuple ℂ) (X : ℂ → P9Pt → ℂ → MPt) (i : K5Chart) (ε : ℂ) (y : P9Pt)
    (u : ℂ) : Fin 2 → Fin 2 → ℂ :=
  nativeAngleHessian (fun q => Y ε (.graph i) (X ε y u, q)) (launchRayAngle y)

end TP4NativeFamily

section TP4NativeAgreement

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- The per-side hypotheses of `tp4_native_family_side` other than the stored ray. -/
def TP4SideInputs (P : GenerationPresentation) (D : GenerationDomains)
    (Y : ℂ → StoredRayTuple ℂ) (phys S : ℂ → RayTuple K5Chart) (g : ℂ → MetricField)
    (i : K5Chart) (z₀ : P9Pt) : Prop :=
  (∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε) ∧
    IsStoredRayGeometry D (Y ε) (S ε)) ∧
  0 < D.pointRadius ∧ ‖launchRayAngle z₀‖ < D.directionRadius ∧
  Tendsto (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) (𝓝 ((0 : ℂ), z₀)) (𝓝 0) ∧
  AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2)
    ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)) ∧
  (∀ s : Fin 2, AnalyticAt ℂ
    (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
    ((0 : ℂ), ((0 : MPt), launchRayAngle z₀))) ∧
  (∀ q : K5Dir, ‖q‖ < D.directionRadius → generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) ∧
  (∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
    v.2 = k5Jet1 (fun q' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'))
      (launchRayAngle v.2)) ∧
  (∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match S w.1 with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      IsSkyChartCompatible O φ (Q w.2) ∧
        ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
          P1P1Same a b u a' b' u') ∧
  launchRayStart P (Y 0) i z₀ = 0 ∧
  (∃ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (Y 0) (S 0) (g 0) i z₀ x U) ∧
  (S 0).2.2.2.1 i =ᶠ[𝓝 z₀] k5AlphaCLM

end TP4NativeAgreement

section TP4OpticalRays

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- The three side inputs that block TR4 v018 supplies inside its proof. -/
def TP4HeavyInputs (P : GenerationPresentation) (D : GenerationDomains)
    (Y : ℂ → StoredRayTuple ℂ) (S : ℂ → RayTuple K5Chart) (i : K5Chart) (z₀ : P9Pt) : Prop :=
  (∀ q : K5Dir, ‖q‖ < D.directionRadius → generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) ∧
  (∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
    v.2 = k5Jet1 (fun q' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'))
      (launchRayAngle v.2)) ∧
  (∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match S w.1 with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      IsSkyChartCompatible O φ (Q w.2) ∧
        ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
          P1P1Same a b u a' b' u')

end TP4OpticalRays

section TVLaunchRayFieldNonzero

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

/-- The covector of the chart `c` at the angle `q`:
`ℓ_{c,q}(v) = v(o,o) + q₀ v(h,o) + q₁ v(o,h) + q₀q₁ v(h,h)`. -/
def tvGraphCovector (c : Bool × Bool) (q : K5Dir) : MPt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (p1Other c.1, p1Other c.2)) +
    q 0 • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (p1Hat c.1, p1Other c.2)) +
    q 1 • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (p1Other c.1, p1Hat c.2)) +
    (q 0 * q 1) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (p1Hat c.1, p1Hat c.2))

/-- The chart-free form `H_q(w) = w 2 + q₀ w 1 + q₁ w 0` on hit coordinates. -/
def tvHitForm (q : K5Dir) : P9Pt →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj 2 : P9Pt →L[ℂ] ℂ) + q 0 • (ContinuousLinearMap.proj 1 : P9Pt →L[ℂ] ℂ) +
    q 1 • (ContinuousLinearMap.proj 0 : P9Pt →L[ℂ] ℂ)

end TVLaunchRayFieldNonzero

section TZGroupFiveOptical

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- The premise `hNative` of `tp3_launchOpticalSlices` at the chart `i` and the core point `x`. -/
def tzTP3Native : TZNativePremise := fun _k P _a _E F W B N p i x =>
  ∀ (Yf : ℂ → StoredRayTuple ℂ) (Sf : ℂ → RayTuple K5Chart) (gf : ℂ → MetricField),
    (∀ᶠ ε in 𝓝 (0 : ℂ), IsStoredRayGeometry (F.domain N p) (Yf ε) (Sf ε) ∧
      IsLaunchFreshStoredOptics P (F.domain N p) (Yf ε) (Sf ε) (gf ε)) →
    (∀ s y, y ∈ (F.domain N p).core s → F.X N p s y = jetTrunc N (fun ε => Yf ε s y)) →
    TP3NativeOpticalAgreement P (F.domain N p) B.D N Yf (B.Y p) Sf (B.ray p) gf (W.metric p)
      i x

end TZGroupFiveOptical

section TZHeavyInterface

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- Same text as `TP4HeavyInputs`. -/
def TZHeavyInputs (P : GenerationPresentation) (D : GenerationDomains)
    (Y : ℂ → StoredRayTuple ℂ) (S : ℂ → RayTuple K5Chart) (i : K5Chart) (z₀ : P9Pt) : Prop :=
  (∀ q : K5Dir, ‖q‖ < D.directionRadius → generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) ∧
  (∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
    v.2 = k5Jet1 (fun q' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'))
      (launchRayAngle v.2)) ∧
  (∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match S w.1 with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      IsSkyChartCompatible O φ (Q w.2) ∧
        ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
          P1P1Same a b u a' b' u')

/-- The side inputs on both sides at every point of the compact model sky. -/
def TZHeavyStatement : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (B : AnalyticGenerationNormalization k),
    IsLaunchFiniteSourceNormalization P a E F → IsCartanGenerationWitness P a W →
    IsLaunchAnalyticNormalization P a W B →
    ∀ N p, p ∈ storedJetComparisonBase F B → ∀ (i : K5Chart) (x : P9Pt), CompactModelSky x →
      (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
        (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
        TR4FiniteWitness P a E F N p L A Q Y → TZHeavyInputs P (F.domain N p) Y Q i x) ∧
      TZHeavyInputs P B.D (B.Y p) (B.ray p) i x

end TZHeavyInterface

section TZGroupFiveOpticalRays

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- The premise of the optical matrices at the chart `i` and the core point `x`: the hypotheses
`heavyF` and `heavyB` of `tp4_launchOpticalSlices_rays`. -/
def tzTP4Heavy : TZNativePremise := fun _k P a E F _W B N p i x =>
  (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y → TP4HeavyInputs P (F.domain N p) Y Q i x) ∧
    TP4HeavyInputs P B.D (B.Y p) (B.ray p) i x

/-- The trivial premise: no residual hypothesis on the optical matrices. -/
def tzNoPremise : TZNativePremise := fun _ _ _ _ _ _ _ _ _ _ _ => True

end TZGroupFiveOpticalRays

end ProjectiveTwistorEinsteinGerms.Cards
