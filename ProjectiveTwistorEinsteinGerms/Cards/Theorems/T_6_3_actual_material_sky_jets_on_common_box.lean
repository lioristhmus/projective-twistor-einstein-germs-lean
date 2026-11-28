module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_physical_hit_readout
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology Matrix

/-- With the two actual flow families on one common uniform small box, compare
the selected old-angle branches at the same physical launch point. The
residue clocks are forced to agree by the physical pivot's injectivity. -/
def T_6_3_actual_material_sky_jets_on_common_box : Prop :=
  ∀ (N : ℕ), ∀ {Ω : Set ℂ}, (IsOpen Ω) → ((0 : ℂ) ∈ Ω) → ∀ (g : ℂ → MetricField), ∀ (h : ℂ → MetricField), ∀ (F : ℂ × Point → Matrix Index Index ℂ), ∀ (G : ℂ × Point → Matrix Index Index ℂ), ∀ (Γ : ℂ × (Point × Point × ℂ) → Point), ∀ (Δ : ℂ × (Point × Point × ℂ) → Point), ∀ {ρ : ℝ}, ∀ {σ : ℝ}, ∀ {r : ℝ}, ∀ {K : ℝ}, ∀ {L : ℝ}, ∀ {T : ℝ}, (∀ ε ∈ Ω, IsHitFlowData (g ε) (fun y => F (ε,y)) (fun x v t => Γ (ε,x,v,t)) ρ r K T) → (∀ ε ∈ Ω, IsHitFlowData (h ε) (fun y => G (ε,y)) (fun x v t => Δ (ε,x,v,t)) σ r L T) → (∀ i j, AnalyticOnNhd ℂ (fun q => F q i j) (Ω ×ˢ ball 0 r)) → (∀ i j, AnalyticOnNhd ℂ (fun q => G q i j) (Ω ×ˢ ball 0 r)) → (AnalyticOnNhd ℂ Γ (Ω ×ˢ flowDom r K T)) → (AnalyticOnNhd ℂ Δ (Ω ×ˢ flowDom r L T)) → (∀ y ∈ ball (0 : Point) r, ∀ i j,
      jetTrunc N (fun ε => F (ε,y) i j) = jetTrunc N (fun ε => G (ε,y) i j)) → ∀ (c : Bool × Bool), ∀ (x : Point), ∀ (z : ℂ × ℂ), (‖x‖ < r / 5) → (‖z.1‖ < 5 / 4) → (‖z.2‖ < 5 / 4) → (∀ᶠ t in 𝓝 (0 : ℂ),
      jetTruncVec N (fun ε => fixedMaterialSkyPath F Γ c x z (ε,t)) =
        jetTruncVec N (fun ε => fixedMaterialSkyPath G Δ c x z (ε,t)) ∧
      jetTruncVec N (fun ε => fixedMaterialSkyVelocity F Γ c x z (ε,t)) =
        jetTruncVec N (fun ε => fixedMaterialSkyVelocity G Δ c x z (ε,t))) → (let f := fun ε => materialSkyBranch F Γ T r c (ε,x,z)
    let k := fun ε => materialSkyBranch G Δ T r c (ε,x,z)
    jetTruncVec N (fun ε => (f ε).1) = jetTruncVec N (fun ε => (k ε).1) ∧
    jetTrunc N (fun ε => (f ε).2.1) = jetTrunc N (fun ε => (k ε).2.1) ∧
    jetTrunc N (fun ε => (f ε).2.2) = jetTrunc N (fun ε => (k ε).2.2))

end ProjectiveTwistorEinsteinGerms.Cards
