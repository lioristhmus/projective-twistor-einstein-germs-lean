module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_angular_graph_jet
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

/-- At the marked physical point, the old angle of the stored north-north
scalar graph at zero direction is zero. The physical sky submersion is
used on the residue slice at the actual old angle. -/
def T_6_3_marked_stored_north_angle_eq_zero : Prop :=
  ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ (D : GenerationDomains), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (S : RayTuple K5Chart), ∀ (Λ : ℂ), ∀ (g : MetricField), ∀ (F : Point → Matrix Index Index ℂ), ∀ (γ : Point → Point → ℂ → Point), ∀ (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (IsHitFlowData g F γ ρ R K T) → (IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart)) → (HasCommonSkyBuffer D) → (IsLaunchChartNormalization P D (Y 0) (generationRayTupleWithFrame P Λ g F γ A R T) S) → (IsActualCentralStorage D (Y 0) S) → (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) → (Y 0 (.graphDirectionInverse (false,false) 0) (0,0),
      Y 0 (.graphDirectionInverse (false,false) 1) (0,0)) = (0 : ℂ × ℂ)

end ProjectiveTwistorEinsteinGerms.Cards
