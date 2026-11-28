module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields
open scoped Topology

/-- Statement of `tr_launchStoredRay_exists`. -/
def T_6_3_tr_launch_stored_ray_exists : Prop :=
  ∀ {P : GenerationPresentation}, ∀ {Y : ℂ → StoredRayTuple ℂ}, ∀ {g : ℂ → MetricField}, ∀ {i : K5Chart}, ∀ {z : P9Pt}, (AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2)
      (((0 : ℂ), launchRayAngle z), launchRayStart P (Y 0) i z)) → (AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) ((0 : ℂ), z)) → ∃ (ρ : ℝ) (X : ℂ → P9Pt → ℂ → MPt), 0 < ρ ∧
      (∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z),
        IsLaunchStoredRay P (Y y.1) (g y.1) i y.2 ρ (X y.1 y.2)) ∧
      ∀ u ∈ Metric.ball (0 : ℂ) ρ,
        AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X y.1 y.2.1 y.2.2) ((0 : ℂ), z, u)

end ProjectiveTwistorEinsteinGerms.Cards
