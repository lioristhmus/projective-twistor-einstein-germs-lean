module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_radial_frame_column
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_physical_hit_readout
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

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open GenericAnalyticGeodesic (inverseField)
open scoped Topology

/-- Compare the complete original physical sky selectors on a common
neighborhood of the mark. The physical base point and old angle are fixed
in the amplitude truncations. The input is joint metric regularity at the
mark and the equality of the actual Christoffel jets near the mark. -/
def T_6_3_actual_material_sky_jets_on_nearby_points : Prop :=
  ∀ (N : ℕ), ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (E : ℂ → Point → Matrix Index Index ℂ), ∀ (F : ℂ → Point → Matrix Index Index ℂ), ∀ (γ : ℂ → Point → Point → ℂ → Point), ∀ (η : ℂ → Point → Point → ℂ → Point), ∀ {ρ : ℝ}, ∀ {σ : ℝ}, ∀ {R : ℝ}, ∀ {S : ℝ}, ∀ {K : ℝ}, ∀ {L : ℝ}, ∀ {T : ℝ}, ∀ {V : ℝ}, (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (E ε) (γ ε) ρ R K T) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (h ε) (F ε) (η ε) σ S L V) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) → (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => h z.1 z.2 i j) (0, 0)) → (∀ᶠ y in 𝓝 (0 : Point), ∀ a b m : Index,
      jetTrunc N (fun ε => connection (g ε) (inverseField g ε) y a b m) =
      jetTrunc N (fun ε => connection (h ε) (inverseField h ε) y a b m)) → ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∀ c : Bool × Bool,
      let f := fun q : MaterialSkyParameter ℂ => skyBranch (E q.1) (γ q.1) T R q.2.1 c q.2.2
      let k := fun q : MaterialSkyParameter ℂ => skyBranch (F q.1) (η q.1) V S q.2.1 c q.2.2
      AnalyticOnNhd ℂ f (materialSkyDomain (ball 0 a) r) ∧
      AnalyticOnNhd ℂ k (materialSkyDomain (ball 0 a) r) ∧
      ∀ (x : Point) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        jetTruncVec N (fun ε => (f (ε,x,z)).1) = jetTruncVec N (fun ε => (k (ε,x,z)).1) ∧
        jetTrunc N (fun ε => (f (ε,x,z)).2.1) = jetTrunc N (fun ε => (k (ε,x,z)).2.1) ∧
        jetTrunc N (fun ε => (f (ε,x,z)).2.2) = jetTrunc N (fun ε => (k (ε,x,z)).2.2)

end ProjectiveTwistorEinsteinGerms.Cards
