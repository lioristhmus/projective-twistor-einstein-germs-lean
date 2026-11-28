module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Finite side: the slope of the stored Cauchy state, uniform in the amplitude. -/
def T_6_3_to7_launch_cauchy_slope_finite : Prop :=
  ∀ {N : ℕ}, ∀ {P : GenerationPresentation}, ∀ {Λ : ℂ}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, ∀ {normalized : ℂ → RayTuple K5Chart}, ∀ {Y : ℂ → StoredRayTuple ℂ}, (IsLaunchFiniteMetricTransport N P Λ D L A) → (HasCommonSkyBuffer D) → (IsActualCentralStorage D (Y 0) (normalized 0)) → (IsStoredRayGeometry D (Y 0) (normalized 0)) → (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D
      (fun _ => Y) s) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsConjugateNormalizedOverlaps D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      CentralDirectionStorage (Y ε) ∧ CentralHitTimeStorage D (Y ε)) → ∀ (i : K5Chart), (∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) → ∀ {z₀ : P9Pt}, (CompactModelSky z₀) → ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      Y v.1 (.cauchy i 1) v.2 = fderiv ℂ (fun y : MPt => Y v.1 (.density false) y)
        (launchRayStart P (Y v.1) i v.2)
        (launchRayField (Y v.1) (L.metric v.1) i (launchRayAngle v.2)
          (launchRayStart P (Y v.1) i v.2))

end ProjectiveTwistorEinsteinGerms.Cards
