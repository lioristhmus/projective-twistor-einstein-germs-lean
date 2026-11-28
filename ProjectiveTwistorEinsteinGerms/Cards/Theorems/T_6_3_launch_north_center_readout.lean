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

/-- Block TC (successor). At the mark, the successor graph clause (the launch label
`ℓ = -w(0,q)` glued by `AtlasSame`, and `M⁻¹ old = j¹f`) together with the central
storage at `ℓ` reads the stored inverse at the old physical point as the central model
point. The hypothesis `small` (the old angle is in the stored direction ball) is what the
central clause needs at the label `ℓ`; the old graph clause did not need it because its
label was `q` itself. -/
def T_6_3_launch_north_center_readout : Prop :=
  ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (R : ℝ), ∀ (T : ℝ), (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D Y S) → ∀ (q : K5Dir), (‖q‖ < D.directionRadius) → (‖storedNorthOldAngle Y 0 q‖ < D.directionRadius) → storedMoser Y storedNorthChart true (storedNorthPhysicalPoint P Y F γ R T 0 q) =
      ![0, 0, q 0, 0, q 1] ∧
    k5Jet1 (fun q' => Y (.graph storedNorthChart) (0, q')) q = ![0, 0, q 0, 0, q 1]

end ProjectiveTwistorEinsteinGerms.Cards
