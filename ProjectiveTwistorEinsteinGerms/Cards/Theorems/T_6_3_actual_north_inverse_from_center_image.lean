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

/-- A germ of the right inverse at the correct model center is enough for
the actual stored branch. Membership of the physical center anywhere in
the forward chart image selects the correct point by the stored left inverse. -/
def T_6_3_actual_north_inverse_from_center_image : Prop :=
  ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (R : ℝ), ∀ (T : ℝ), (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D Y S) → (IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P Λ g F γ A R T)) D Y) → ∀ (q : K5Dir), (‖q‖ < D.directionRadius) → (‖storedNorthOldAngle Y 0 q‖ < D.directionRadius) → (storedNorthPhysicalPoint P Y F γ R T 0 q ∈
      storedMoser Y storedNorthChart false '' D.chart storedNorthChart) → (ContinuousAt (fun x => storedNorthPhysicalPoint P Y F γ R T x q) 0) → (∀ z ∈ D.chart storedNorthChart, ModelSkyIn D z →
      ∀ᶠ w in 𝓝 (storedMoser Y storedNorthChart false z),
        storedMoser Y storedNorthChart false (storedMoser Y storedNorthChart true w) = w) → IsActualNorthInverse P Y F γ R T q

end ProjectiveTwistorEinsteinGerms.Cards
