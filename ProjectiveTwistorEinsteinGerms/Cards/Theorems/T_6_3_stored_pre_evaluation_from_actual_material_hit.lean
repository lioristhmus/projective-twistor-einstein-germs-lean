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

/-- Read the graph before evaluation at a fixed physical launch x, from the
actual hit in its own physical chart. The old angle is taken from the
stored inverse at E4(x), rather than being supplied independently. -/
def T_6_3_stored_pre_evaluation_from_actual_material_hit : Prop :=
  ∀ (P : GenerationPresentation), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → ∀ (D : GenerationDomains), ∀ (Y : StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), (IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S) → ∀ (i : K5Chart), ∀ (q : K5Dir), (‖q‖ < D.directionRadius) → ∀ (x : MPt), (‖x‖ < R/5) → (storedEval Y false x ∈ Metric.ball (0:MPt) D.pointRadius) → (storedEval Y true (storedEval Y false x) = x) → (‖preEvaluationOldAngle Y i x q 0‖ < 5/4) → (‖preEvaluationOldAngle Y i x q 1‖ < 5/4) → (let u := preEvaluationOldAngle Y i x q
    let H := (skyBranch F γ T R x (P.physicalChart i) (u 0,u 1)).1
    let Z := storedMoser Y i true H
    Z 2 = q 0 ∧ Z 4 = q 1 ∧ Y (.graphBeforeEvaluation i) (x,q) = k5GraphU Z)

end ProjectiveTwistorEinsteinGerms.Cards
