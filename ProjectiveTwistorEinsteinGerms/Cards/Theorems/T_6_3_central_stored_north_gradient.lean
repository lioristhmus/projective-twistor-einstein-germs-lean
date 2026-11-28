module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- In the four-evaluation coordinates, the normalized scalar graph has the
full flat spatial gradient at each north–north central direction of norm
at most one. The same physical inverse branch is specified on a germ. -/
def T_6_3_central_stored_north_gradient : Prop :=
  ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (D : GenerationDomains), ∀ (Y : StoredRayTuple ℂ), ∀ (normalized : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) normalized) → (IsActualCentralStorage D Y normalized) → (IsStoredRayGeometry D Y normalized) → (IsNorthStorageAnalytic D Y) → ∀ (q : K5Dir), (‖q‖ ≤ 1) → (‖storedNorthOldAngle Y 0 q‖ < D.directionRadius) → (IsActualNorthInverse P Y F γ R T q) → ∀ (v : MPt), fderiv ℂ (fun x => Y (.graph (false, false)) (x, q)) 0 v = northGraphCovector q v

end ProjectiveTwistorEinsteinGerms.Cards
