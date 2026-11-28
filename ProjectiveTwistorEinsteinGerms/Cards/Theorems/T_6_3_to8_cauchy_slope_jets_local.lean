module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_jet_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Metric
open scoped Topology

/-- Statement of `to8_cauchySlopeJets_local`. -/
def T_6_3_to8_cauchy_slope_jets_local : Prop :=
  ∀ {ι : Type}, ∀ [Fintype ι], ∀ [DecidableEq ι], ∀ (N : ℕ), ∀ {Z : Type}, ∀ [TopologicalSpace Z], ∀ {z₀ : Z}, ∀ {K : Type}, ∀ [NormedAddCommGroup K], ∀ [NormedSpace ℂ K], ∀ {σF : ℂ × (ι → ℂ) → ℂ}, ∀ {σB : ℂ × (ι → ℂ) → ℂ}, ∀ {GF : ℂ × ((ι → ℂ) × K) → ℂ}, ∀ {GB : ℂ × ((ι → ℂ) × K) → ℂ}, ∀ {AF : ℂ × (ι → ℂ) → Matrix ι ι ℂ}, ∀ {AB : ℂ × (ι → ℂ) → Matrix ι ι ℂ}, ∀ {θ : Z → K}, ∀ {θ₀ : K}, ∀ {sF : Z → ℂ → ι → ℂ}, ∀ {sB : Z → ℂ → ι → ℂ}, ∀ {cF : Z → ℂ → ℂ}, ∀ {cB : Z → ℂ → ℂ}, (AnalyticAt ℂ σF ((0 : ℂ), (0 : ι → ℂ))) → (AnalyticAt ℂ σB ((0 : ℂ), (0 : ι → ℂ))) → (∀ a b, AnalyticAt ℂ (fun p => AF p a b) ((0 : ℂ), (0 : ι → ℂ))) → (∀ a b, AnalyticAt ℂ (fun p => AB p a b) ((0 : ℂ), (0 : ι → ℂ))) → (AnalyticAt ℂ GF ((0 : ℂ), ((0 : ι → ℂ), θ₀))) → (AnalyticAt ℂ GB ((0 : ℂ), ((0 : ι → ℂ), θ₀))) → (∀ᶠ y in 𝓝 (0 : ι → ℂ), (AF (0, y)).det ≠ 0) → (∀ᶠ y in 𝓝 (0 : ι → ℂ), (AB (0, y)).det ≠ 0) → (∀ᶠ y in 𝓝 (0 : ι → ℂ),
      jetTrunc N (fun ε => σF (ε, y)) = jetTrunc N (fun ε => σB (ε, y))) → (∀ᶠ y in 𝓝 (0 : ι → ℂ), ∀ a b,
      jetTrunc N (fun ε => AF (ε, y) a b) = jetTrunc N (fun ε => AB (ε, y) a b)) → (∀ᶠ w in 𝓝 ((0 : ι → ℂ), θ₀),
      jetTrunc N (fun ε => GF (ε, w)) = jetTrunc N (fun ε => GB (ε, w))) → (Tendsto θ (𝓝 z₀) (𝓝 θ₀)) → (∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ (sF z) 0 ∧ AnalyticAt ℂ (sB z) 0 ∧
      jetTruncVec N (sF z) = jetTruncVec N (sB z)) → (Tendsto (fun z => sF z 0) (𝓝 z₀) (𝓝 0)) → (∀ᶠ z in 𝓝 z₀,
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        cF z ε = to7SlopeOuter σF (fun p => GF (p.1, (p.2, θ z))) AF (ε, sF z ε)) ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ),
        cB z ε = to7SlopeOuter σB (fun p => GB (p.1, (p.2, θ z))) AB (ε, sB z ε)) → ∀ᶠ z in 𝓝 z₀, jetTrunc N (cF z) = jetTrunc N (cB z)

end ProjectiveTwistorEinsteinGerms.Cards
