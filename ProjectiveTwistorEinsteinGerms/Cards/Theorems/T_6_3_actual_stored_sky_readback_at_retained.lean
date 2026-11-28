module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- The same ordinary chart slice supplies the physical hit at the selected
central angle, its actual Moser inverse germ, and the stored sky readback.
The central inverse branch is fixed by one old angle in the central tube. -/
def T_6_3_actual_stored_sky_readback_at_retained : Prop :=
  ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (r : ℝ), (0 ≤ r) → ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (label : ℂ → ℂ), ∀ (g : ℂ → MetricField), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (A : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), ∀ (S : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (∀ s, StoredRayAnalyticOn base r D Y s) → (IsActualCentralStorage D (Y p 0) (S 0)) → (IsStoredRayGeometry D (Y p 0) (S 0)) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (F ε) (γ ε) ρ R K T ∧
      IsHitTransition (F ε) (γ ε) T R P.physicalChart
        (hitTransition (F ε) (γ ε) T R P.physicalChart)) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y p ε)
      (generationRayTupleWithFrame P (label ε) (g ε) (F ε) (γ ε) (A ε) R T) (S ε)) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P (label ε) (g ε) (F ε) (γ ε) (A ε) R T)) D (Y p ε)) → ∀ (i : K5Chart), ∀ (q : K5Dir), (‖q‖ ≤ 1) → (∃ s : K5Dir, ‖s‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i s‖ < D.directionRadius) → (let z : P9Pt := ![0,0,q 0,0,q 1]
    let w := generationFlatToPhysical z
    let M := moserAtAmplitude (Y p) i false
    let J := moserAtAmplitude (Y p) i true
    let H := storedSkyOldAngleHit P i F γ R T
    let U := fun t : ℂ × (Point × K5Dir) => preEvaluationOldAngle (Y p t.1) i t.2.1 t.2.2
    let b := ((0 : ℂ),(0 : Point),q)
    H (0,0,-q) = w ∧
    (M (0,z) = w ∧ AnalyticAt ℂ M (0,z) ∧ AnalyticAt ℂ J (0,w) ∧
      ∀ᶠ t in 𝓝 ((0 : ℂ),z), J (t.1,M t) = t.2) ∧
    AnalyticAt ℂ U b ∧ U b = -q ∧ ∀ᶠ t in 𝓝 b,
      let v := J (t.1,H (t.1,t.2.1,U t))
      v 2 = t.2.2 0 ∧ v 4 = t.2.2 1 ∧ Y p t.1 (.graphBeforeEvaluation i) t.2 = k5GraphU v)

end ProjectiveTwistorEinsteinGerms.Cards
