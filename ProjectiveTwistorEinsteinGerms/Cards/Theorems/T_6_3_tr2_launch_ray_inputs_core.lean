module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Statement of `tr2_launchRay_inputs_core`. -/
def T_6_3_tr2_launch_ray_inputs_core : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {D : GenerationDomains}, ∀ {Y : ℂ → StoredRayTuple ℂ}, ∀ {g : ℂ → MetricField}, ∀ {S0 : RayTuple K5Chart}, (HasCommonSkyBuffer D) → (IsActualCentralStorage D (Y 0) S0) → (IsStoredRayGeometry D (Y 0) S0) → (IsPrescribedAuxiliaryMetric D (Y 0) (g 0)) → ∀ (i : K5Chart), ∀ {z₀ : P9Pt}, (CompactModelSky z₀) → (∀ (s : Fin 5) (z : P9Pt), z ∈ D.parent (.moser i false s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.moser i false s) v.2) ((0 : ℂ), z)) → (∀ (inv : Bool) (s : Index) (x : MPt), x ∈ D.parent (.evaluation inv s) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation inv s) v.2) ((0 : ℂ), x)) → (∀ x : MPt, x ∈ D.parent (.density false) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.density false) v.2) ((0 : ℂ), x)) → (∀ y : MPt × K5Dir, y ∈ D.parent (.graph i) →
      AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2) ((0 : ℂ), y)) → (∀ a b, AnalyticAt ℂ (fun v : ℂ × Point => g v.1 v.2 a b) ((0 : ℂ), (0 : Point))) → AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2)
        (((0 : ℂ), launchRayAngle z₀), launchRayStart P (Y 0) i z₀) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) ((0 : ℂ), z₀)

end ProjectiveTwistorEinsteinGerms.Cards
