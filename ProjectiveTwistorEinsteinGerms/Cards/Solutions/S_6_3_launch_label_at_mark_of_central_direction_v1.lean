module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_label_at_mark_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_angle_on_direction_ball
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_seed_of_central_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- `ℓ_i(0,q) = q` at the mark without the hypothesis `small` of `launchLabelAtMark`: the
central value and the connected direction ball put the stored direction inverse at the mark
on the central branch `w_i(0,q) = -q`. -/
private theorem launchLabelAtMark_of_centralDirection (centralStoredAngle_on_direction_ball : (open FixedTangent PlaneWaves CoordinateFields Filter Metric in open scoped Topology in ∀ {k : ℕ}, ∀ (base : Set (GenerationParam k)), ∀ (p : GenerationParam k), (p ∈ base) → ∀ (Tc : ℝ), (0 ≤ Tc) → (T_4_2_sky_branch) → (T_4_2_hit_estimates) → ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : GenerationParam k → ℂ → StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D (Y p 0) (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D (Y p 0) S) → (IsStoredRayGeometry D (Y p 0) S) → (∀ s, StoredRayAnalyticOn base Tc D Y s) → ∀ (i : K5Chart), (∃ q : K5Dir, ‖q‖ < D.directionRadius ∧ ‖centralStoredAngle (Y p 0) i q‖ < D.directionRadius) → ∀ q : K5Dir, ‖q‖ < D.directionRadius → centralStoredAngle (Y p 0) i q = -q ∧
      centralStoredPhysicalHit P (Y p 0) F γ R T i q ∈ storedMoser (Y p 0) i false '' D.chart i)) (launchSeedOfCentralDirection : T_6_3_launch_seed_of_central_direction)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (P : GenerationPresentation) (D : GenerationDomains) (Y : ℂ → StoredRayTuple ℂ)
    (S : RayTuple K5Chart) (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D (Y 0) (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D (Y 0) S) (geom : IsStoredRayGeometry D (Y 0) S)
    (regularity : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (central : CentralDirectionStorage (Y 0))
    (i : K5Chart) (q : K5Dir) (hq : ‖q‖ < D.directionRadius) :
    generationLaunchLabel (Y 0) i 0 q = (q 0, q 1) := by
  have ball := centralStoredAngle_on_direction_ball (k := 0) Set.univ 0 (Set.mem_univ _) 0 le_rfl
    branch est P D (fun _ => Y) S Λ g F γ A ρ R K T data tr dom stored center geom regularity i
    (launchSeedOfCentralDirection dom central i) q hq
  have e0 : Y 0 (.graphDirectionInverse i 0) (0, q) = -q 0 := congrFun ball.1 0
  have e1 : Y 0 (.graphDirectionInverse i 1) (0, q) = -q 1 := congrFun ball.1 1
  simp only [generationLaunchLabel, e0, e1, neg_neg]

/-- The card `T_6_3_launch_label_at_mark_of_central_direction`. -/
theorem S_6_3_launch_label_at_mark_of_central_direction_v1
    (h1 : T_6_3_central_stored_angle_on_direction_ball)
    (h2 : T_6_3_launch_seed_of_central_direction)
    (h3 : T_4_2_sky_branch)
    (h4 : T_4_2_hit_estimates) :
    T_6_3_launch_label_at_mark_of_central_direction := by
  unfold T_6_3_launch_label_at_mark_of_central_direction
  intro P D Y S Λ g F γ A ρ R K T data tr dom stored center geom regularity central i q hq
  exact @launchLabelAtMark_of_centralDirection (by unfold T_6_3_central_stored_angle_on_direction_ball at h1; intro a1 a2 a3 a4 a5 a6 _c7 _c8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30; exact @h1 a1 a2 a3 a4 a5 a6 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30) h2 h3 h4 P D Y S Λ g F γ A ρ R K T data tr dom stored center geom regularity central i q hq

end ProjectiveTwistorEinsteinGerms.Cards
