module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix



/-- Actual common-parent marked isometry for two independently read joint
metric families. Only the germ of each Einstein equation is needed. -/
def T_8_1_marked_isometry_family_v4 : Prop :=
  ∀ {k : ℕ} (p : GenerationParam k) (l : GenerationParam k → ℂ)
    (g h : GenerationParam k → MetricField),
    (∀ i j, AnalyticAt ℂ (fun t : R4Base k => g t.1 t.2 i j) (p,0)) →
    (∀ i j, AnalyticAt ℂ (fun t : R4Base k => h t.1 t.2 i j) (p,0)) →
    (∀ᶠ t : R4Base k in 𝓝 (p,0), (g t.1 t.2).det ≠ 0 ∧
      (∀ i j, g t.1 t.2 i j = g t.1 t.2 j i)) →
    (∀ᶠ t : R4Base k in 𝓝 (p,0), (h t.1 t.2).det ≠ 0 ∧
      (∀ i j, h t.1 t.2 i j = h t.1 t.2 j i)) →
    (∀ᶠ q in 𝓝 p, IsMarkedEinsteinGerm (l q) (g q) ∧ IsMarkedEinsteinGerm (l q) (h q) ∧
      germPlusRecord (l q) (g q) = germPlusRecord (l q) (h q) ∧
      germMinusRecord (l q) (g q) = germMinusRecord (l q) (h q)) →
    ∃ f : R4Base k → MPt, AnalyticAt ℂ f (p,0) ∧
      ∀ᶠ q in 𝓝 p, IsFixedMarkIsometryVia (fun x => f (q,x)) (g q) (h q)

end ProjectiveTwistorEinsteinGerms.Cards
