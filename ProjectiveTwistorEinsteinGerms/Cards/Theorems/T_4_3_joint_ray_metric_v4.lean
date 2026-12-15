module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_independent_ray_family_v4

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set TopologicalSpace
open scoped Topology BigOperators Matrix

/-- Joint recovery at an arbitrary member of an independent ray family.
All individual regular reconstruction frames give the same holomorphic
reading, without any prior common choice of the frames. -/
def T_4_3_joint_ray_metric_v4 : Prop :=
  ∀ {ι : Type} {k : ℕ} {Ω : Set (GenerationParam k)} {L : GenerationParam k → ℂ}
    (S : GenerationParam k → RayTuple ι),
    IsIndependentRayFamilyV4 Ω L S →
    ∀ p ∈ Ω,
    ∃ g : GenerationParam k → MPt → Matrix FixedTangent.Index FixedTangent.Index ℂ,
      (∀ i j, AnalyticAt ℂ (fun t : R4Base k => g t.1 t.2 i j) (p,0)) ∧
      ∀ᶠ q in 𝓝 p, RayRecoversT (S q) (g q) ∧
        ∀ f, RayRecoversT (S q) f → g q =ᶠ[𝓝 (0 : MPt)] f

end ProjectiveTwistorEinsteinGerms.Cards
