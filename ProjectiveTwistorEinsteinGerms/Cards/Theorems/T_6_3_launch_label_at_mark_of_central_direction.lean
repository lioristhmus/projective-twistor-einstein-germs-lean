module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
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
def T_6_3_launch_label_at_mark_of_central_direction : Prop :=
  ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D (Y 0) (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D (Y 0) S) → (IsStoredRayGeometry D (Y 0) S) → (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) → (CentralDirectionStorage (Y 0)) → ∀ (i : K5Chart), ∀ (q : K5Dir), (‖q‖ < D.directionRadius) → generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)

end ProjectiveTwistorEinsteinGerms.Cards
