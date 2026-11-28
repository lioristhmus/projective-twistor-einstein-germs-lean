module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields
open scoped Topology

/-- The stored ray field is jointly analytic in `((ε, q), x)`. -/
def T_6_3_tr_launch_ray_field_analytic_at : Prop :=
  ∀ {Y : ℂ → StoredRayTuple ℂ}, ∀ {g : ℂ → MetricField}, ∀ {i : K5Chart}, ∀ {p₀ : (ℂ × K5Dir) × MPt}, (∀ a b, AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => generationAuxMetric (Y p.1.1) (g p.1.1) p.2 a b) p₀) → ((generationAuxMetric (Y p₀.1.1) (g p₀.1.1) p₀.2).det ≠ 0) → (AnalyticAt ℂ (fun p : (ℂ × K5Dir) × MPt => Y p.1.1 (.graph i) (p.2, p.1.2)) p₀) → AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2) p₀

end ProjectiveTwistorEinsteinGerms.Cards
