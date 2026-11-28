module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- For the actual already stored tuple, the nine center memberships supply
the literal nine-direction covectors with no additional inverse or
regularity premise on the moving physical hit points. -/
def T_6_3_central_stored_nine_covectors_from_image : Prop :=
  ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (D : GenerationDomains), ∀ (Y : StoredRayTuple ℂ), ∀ (normalized : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) normalized) → (IsActualCentralStorage D Y normalized) → (IsStoredRayGeometry D Y normalized) → (IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P Λ g F γ A R T)) D Y) → (IsNorthStorageAnalytic D Y) → (∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      ‖storedNorthOldAngle Y 0 ![d.1, d.2]‖ < D.directionRadius) → (∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      storedNorthPhysicalPoint P Y F γ R T 0 ![d.1, d.2] ∈
        storedMoser Y storedNorthChart false '' D.chart storedNorthChart) → ∀ j i, nineSpinEntries (nineGraphCovectors
      (fun x q => Y (.graph (false, false)) (x, q)) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i)

end ProjectiveTwistorEinsteinGerms.Cards
