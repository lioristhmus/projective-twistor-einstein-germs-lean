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

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- All angles near a retained direction and all launches near the mark
share an open neighborhood in which the stored scalar is read at the
actual material hit. Joint analyticity of the stored tuple supplies all
continuity conditions, including that of the direction at E4(x). -/
def T_6_3_actual_pre_evaluation_read_on_joint_neighborhood : Prop :=
  ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (r : ℝ), (0 ≤ r) → ∀ (W : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (P : GenerationPresentation), ∀ (label : ℂ → ℂ), ∀ (g : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (A : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), ∀ (D : GenerationDomains), ∀ (S : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (∀ c, StoredRayAnalyticOn base r D W c) → (IsActualCentralStorage D (W p 0) (S 0)) → (∀ᶠ s in 𝓝 (0:ℂ), IsHitFlowData (g s) (F s) (γ s) ρ R K T ∧
      IsHitTransition (F s) (γ s) T R P.physicalChart (hitTransition (F s) (γ s) T R P.physicalChart)) → (∀ᶠ s in 𝓝 (0:ℂ), IsLaunchChartNormalization P D (W p s)
      (generationRayTupleWithFrame P (label s) (g s) (F s) (γ s) (A s) R T) (S s)) → ∀ (i : K5Chart), ∀ (q : K5Dir), (‖q‖ ≤ 1) → (‖preEvaluationOldAngle (W p 0) i 0 q‖ < 5/4) → (let b := ((0:ℂ),(0:MPt),q)
    let u := fun t : ℂ × (MPt × K5Dir) => preEvaluationOldAngle (W p t.1) i t.2.1 t.2.2
    AnalyticAt ℂ u b ∧ ∀ᶠ t in 𝓝 b,
      let v := u t
      let H := (skyBranch (F t.1) (γ t.1) T R t.2.1 (P.physicalChart i) (v 0,v 1)).1
      let Z := storedMoser (W p t.1) i true H
      Z 2 = t.2.2 0 ∧ Z 4 = t.2.2 1 ∧ W p t.1 (.graphBeforeEvaluation i) t.2 = k5GraphU Z)

end ProjectiveTwistorEinsteinGerms.Cards
