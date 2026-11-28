module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- The reverse round trip on the original physical launch germ follows from
the actual normalization and its marked derivative, uniformly before
fixing the amplitude. -/
def T_6_3_stored_physical_launch_round_trip : Prop :=
  ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (physical : ℂ → RayTuple K5Chart), ∀ (normalized : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (IsActualCentralStorage D (Y 0) (normalized 0)) → (∀ᶠ s in 𝓝 (0:ℂ), IsLaunchChartNormalization P D (Y s) (physical s) (normalized s)) → (AnalyticAt ℂ (fun z : ℂ × MPt => storedEval (Y z.1) false z.2) (0,0)) → (ContinuousAt (fun z : ℂ × MPt => storedEval (Y z.1) true z.2) (0,0)) → ∀ᶠ z : ℂ × MPt in 𝓝 (0,0), storedEval (Y z.1) true (storedEval (Y z.1) false z.2) = z.2

end ProjectiveTwistorEinsteinGerms.Cards
