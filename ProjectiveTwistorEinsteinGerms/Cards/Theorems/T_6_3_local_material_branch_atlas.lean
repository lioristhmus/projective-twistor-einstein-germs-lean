module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- Evaluate the sky incidence in the actual hit chart, even when the
normalization of the spin representatives chooses a different chart. -/
def T_6_3_local_material_branch_atlas : Prop :=
  ∀ (P : GenerationPresentation), ∀ (i : K5Chart), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → ∀ (x : Point), (‖x‖ < R/5) → ∀ (u : ℂ × ℂ), (‖u.1‖ < 5/4) → (‖u.2‖ < 5/4) → (let e := P.physicalChart
    let c := e i
    let S := skyFamily F γ T R e x c.1 c.2 u
    AtlasInChart (fun j l => hitOverlap F γ T R (e j) (e l)) S i ∧
    atlasCoord (hitTransition F γ T R e) S i = (skyBranch F γ T R x c u).1)

end ProjectiveTwistorEinsteinGerms.Cards
