module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open GenericAnalyticGeodesic (State inverseField vectorField acceleration)
open scoped Topology

/-- The position and velocity equations of the actual hit flow constitute
its first-order phase equation in the same affine time. -/
def T_6_3_physical_moving_geodesic_phase_law : Prop :=
  ∀ {g : ℂ → MetricField}, ∀ {B : ℂ → Point → Matrix Index Index ℂ}, ∀ {γ : ℂ → Point → Point → ℂ → Point}, ∀ {ρ : ℝ}, ∀ {R : ℝ}, ∀ {K : ℝ}, ∀ {T : ℝ}, (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (B ε) (γ ε) ρ R K T) → ∀ {x : Point}, ∀ {v : ℂ → Point}, (‖x‖ < R) → (∀ᶠ ε in 𝓝 (0 : ℂ), ‖v ε‖ < K) → ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      HasDerivAt (fun t => physicalMovingGeodesicPhase γ x v (p.1, t))
        (vectorField g (p.1, physicalMovingGeodesicPhase γ x v p)) p.2

end ProjectiveTwistorEinsteinGerms.Cards
