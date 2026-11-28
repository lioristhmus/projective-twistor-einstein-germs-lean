module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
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
open GenericAnalyticGeodesic (State inverseField vectorField)
open scoped Topology

/-- The phase comparison applies to the actual physical paths from a
possibly nonzero fixed point and two analytic moving coordinate velocities.
Their initial jets are the inputs needed from the two radial frames. -/
def T_6_3_actual_moving_geodesic_jets_eq_of_connection_jets : Prop :=
  ∀ (N : ℕ), ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (B : ℂ → Point → Matrix Index Index ℂ), ∀ (E : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (η : ℂ → Point → Point → ℂ → Point), ∀ {ρ : ℝ}, ∀ {σ : ℝ}, ∀ {R : ℝ}, ∀ {S : ℝ}, ∀ {K : ℝ}, ∀ {L : ℝ}, ∀ {T : ℝ}, ∀ {V : ℝ}, (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (B ε) (γ ε) ρ R K T) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (h ε) (E ε) (η ε) σ S L V) → ∀ (x : Point), ∀ (v : ℂ → Point), ∀ (w : ℂ → Point), (‖x‖ < min R S) → (∀ᶠ ε in 𝓝 (0 : ℂ), ‖v ε‖ < K ∧ ‖w ε‖ < L) → (AnalyticAt ℂ v 0) → (AnalyticAt ℂ w 0) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, x)) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => h z.1 z.2 i j) (0, x)) → (∀ᶠ y in 𝓝 x, ∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) y a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) y a b m)) → (jetTruncVec N v = jetTruncVec N w) → (let f := physicalMovingGeodesicPhase γ x v
    let u := physicalMovingGeodesicPhase η x w
    AnalyticAt ℂ f (0, 0) ∧ AnalyticAt ℂ u (0, 0) ∧
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ i : Index,
      jetTrunc N (fun ε => (f (ε, t)).1 i) = jetTrunc N (fun ε => (u (ε, t)).1 i) ∧
      jetTrunc N (fun ε => (f (ε, t)).2 i) = jetTrunc N (fun ε => (u (ε, t)).2 i))

end ProjectiveTwistorEinsteinGerms.Cards
