module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The actual old sky point, read in the prescribed target chart, is
continuous in the spatial variable. This uses only the physical atlas and
the stored direction inverse, including at the angle-selection boundary. -/
def T_6_3_central_stored_north_physical_continuous : Prop :=
  ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D Y S) → (IsNorthStorageAnalytic D Y) → ∀ (q : K5Dir), (‖q‖ < D.directionRadius) → ContinuousAt (fun x => storedNorthPhysicalPoint P Y F γ R T x q) 0

end ProjectiveTwistorEinsteinGerms.Cards
