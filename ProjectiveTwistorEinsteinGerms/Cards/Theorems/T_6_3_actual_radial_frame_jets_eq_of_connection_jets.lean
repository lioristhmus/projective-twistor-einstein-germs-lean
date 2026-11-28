module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_radial_frame_column
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open GenericAnalyticGeodesic (State inverseField)
open scoped Topology

/-- The prescribed radial frames have the same amplitude jets at every
sufficiently small fixed spatial point. Each column starts at the actual
marked identity. Parallel transport solves the linear radial equation for
the actual Christoffel coefficients before taking the amplitude jets. -/
def T_6_3_actual_radial_frame_jets_eq_of_connection_jets : Prop :=
  ∀ (N : ℕ), ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (E : ℂ → Point → Matrix Index Index ℂ), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (η : ℂ → Point → Point → ℂ → Point), ∀ {ρ : ℝ}, ∀ {σ : ℝ}, ∀ {R : ℝ}, ∀ {S : ℝ}, ∀ {K : ℝ}, ∀ {L : ℝ}, ∀ {T : ℝ}, ∀ {V : ℝ}, (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (h ε) (F ε) (η ε) σ S L V) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => h z.1 z.2 i j) (0, 0)) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => E z.1 z.2 i j) (0, 0)) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => F z.1 z.2 i j) (0, 0)) → (∀ᶠ y in 𝓝 (0 : Point), ∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) y a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) y a b m)) → ∀ (x : Point), (‖x‖ < min (R / 2) (S / 2)) → ∀ i j, jetTrunc N (fun ε => E ε x i j) = jetTrunc N (fun ε => F ε x i j)

end ProjectiveTwistorEinsteinGerms.Cards
