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

/-- The jets of the slope of the Cauchy state agree near `z₀` (abstract form). The outer
functions are `to7SlopeOuter` with the density `σ`, the graph slice `f z` at the angle of `z` and
the auxiliary metric `A`; `s z` is the ray start and `c z` the stored slope at `z`. -/
def T_6_3_to7_cauchy_slope_jets_abstract : Prop :=
  ∀ {ι : Type}, ∀ [Fintype ι], ∀ [DecidableEq ι], ∀ (N : ℕ), ∀ {Z : Type}, ∀ [TopologicalSpace Z], ∀ {z₀ : Z}, ∀ {U : Set (ι → ℂ)}, (IsOpen U) → ∀ {r : ℝ}, (0 < r) → ∀ {σF : ℂ × (ι → ℂ) → ℂ}, ∀ {σB : ℂ × (ι → ℂ) → ℂ}, ∀ {fF : Z → ℂ × (ι → ℂ) → ℂ}, ∀ {fB : Z → ℂ × (ι → ℂ) → ℂ}, ∀ {AF : ℂ × (ι → ℂ) → Matrix ι ι ℂ}, ∀ {AB : ℂ × (ι → ℂ) → Matrix ι ι ℂ}, ∀ {sF : Z → ℂ → ι → ℂ}, ∀ {sB : Z → ℂ → ι → ℂ}, ∀ {cF : Z → ℂ → ℂ}, ∀ {cB : Z → ℂ → ℂ}, (AnalyticOnNhd ℂ σF (ball (0 : ℂ) r ×ˢ U)) → (AnalyticOnNhd ℂ σB (ball (0 : ℂ) r ×ˢ U)) → (∀ a b, AnalyticOnNhd ℂ (fun p => AF p a b) (ball (0 : ℂ) r ×ˢ U)) → (∀ a b, AnalyticOnNhd ℂ (fun p => AB p a b) (ball (0 : ℂ) r ×ˢ U)) → (∀ y ∈ U, (AF (0, y)).det ≠ 0) → (∀ y ∈ U, (AB (0, y)).det ≠ 0) → (∀ y ∈ U, jetTrunc N (fun ε => σF (ε, y)) = jetTrunc N (fun ε => σB (ε, y))) → (∀ y ∈ U, ∀ a b,
      jetTrunc N (fun ε => AF (ε, y) a b) = jetTrunc N (fun ε => AB (ε, y) a b)) → (∀ᶠ z in 𝓝 z₀, AnalyticOnNhd ℂ (fF z) (ball (0 : ℂ) r ×ˢ U) ∧
      AnalyticOnNhd ℂ (fB z) (ball (0 : ℂ) r ×ˢ U) ∧
      ∀ y ∈ U, jetTrunc N (fun ε => fF z (ε, y)) = jetTrunc N (fun ε => fB z (ε, y))) → (∀ᶠ z in 𝓝 z₀, AnalyticAt ℂ (sF z) 0 ∧ AnalyticAt ℂ (sB z) 0 ∧ sF z 0 ∈ U ∧
      jetTruncVec N (sF z) = jetTruncVec N (sB z)) → (∀ᶠ z in 𝓝 z₀,
      (∀ᶠ ε in 𝓝 (0 : ℂ), cF z ε = to7SlopeOuter σF (fF z) AF (ε, sF z ε)) ∧
      ∀ᶠ ε in 𝓝 (0 : ℂ), cB z ε = to7SlopeOuter σB (fB z) AB (ε, sB z ε)) → ∀ᶠ z in 𝓝 z₀, jetTrunc N (cF z) = jetTrunc N (cB z)

end ProjectiveTwistorEinsteinGerms.Cards
