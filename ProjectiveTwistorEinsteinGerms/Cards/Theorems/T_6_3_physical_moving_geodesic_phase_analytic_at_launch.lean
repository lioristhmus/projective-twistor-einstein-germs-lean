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

/-- At the launch, joint analyticity of the actual physical phase follows
from that of the given metric. Unique actual geodesics identify a jointly
analytic solution with the already chosen hit-flow slices. -/
def T_6_3_physical_moving_geodesic_phase_analytic_at_launch : Prop :=
  ∀ (g : ℂ → MetricField), ∀ (B : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ {ρ : ℝ}, ∀ {R : ℝ}, ∀ {K : ℝ}, ∀ {T : ℝ}, (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (B ε) (γ ε) ρ R K T) → ∀ (x : Point), ∀ (v : ℂ → Point), (‖x‖ < R) → (∀ᶠ ε in 𝓝 (0 : ℂ), ‖v ε‖ < K) → (AnalyticAt ℂ v 0) → (∀ i j, AnalyticAt ℂ (fun y : ℂ × Point => g y.1 y.2 i j) (0, x)) → AnalyticAt ℂ (physicalMovingGeodesicPhase γ x v) (0, 0)

end ProjectiveTwistorEinsteinGerms.Cards
