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

/-- The jets of the outer function of the slope agree on `U`. -/
def T_6_3_to7_slope_outer_jets : Prop :=
  ∀ {ι : Type}, ∀ [Fintype ι], ∀ [DecidableEq ι], ∀ (N : ℕ), ∀ {U : Set (ι → ℂ)}, (IsOpen U) → ∀ {r : ℝ}, (0 < r) → ∀ {σF : ℂ × (ι → ℂ) → ℂ}, ∀ {σB : ℂ × (ι → ℂ) → ℂ}, ∀ {fF : ℂ × (ι → ℂ) → ℂ}, ∀ {fB : ℂ × (ι → ℂ) → ℂ}, ∀ {AF : ℂ × (ι → ℂ) → Matrix ι ι ℂ}, ∀ {AB : ℂ × (ι → ℂ) → Matrix ι ι ℂ}, (AnalyticOnNhd ℂ σF (ball (0 : ℂ) r ×ˢ U)) → (AnalyticOnNhd ℂ σB (ball (0 : ℂ) r ×ˢ U)) → (AnalyticOnNhd ℂ fF (ball (0 : ℂ) r ×ˢ U)) → (AnalyticOnNhd ℂ fB (ball (0 : ℂ) r ×ˢ U)) → (∀ a b, AnalyticOnNhd ℂ (fun p => AF p a b) (ball (0 : ℂ) r ×ˢ U)) → (∀ a b, AnalyticOnNhd ℂ (fun p => AB p a b) (ball (0 : ℂ) r ×ˢ U)) → (∀ y ∈ U, jetTrunc N (fun ε => σF (ε, y)) = jetTrunc N (fun ε => σB (ε, y))) → (∀ y ∈ U, jetTrunc N (fun ε => fF (ε, y)) = jetTrunc N (fun ε => fB (ε, y))) → (∀ y ∈ U, ∀ a b,
      jetTrunc N (fun ε => AF (ε, y) a b) = jetTrunc N (fun ε => AB (ε, y) a b)) → ∀ {x : ι → ℂ}, (x ∈ U) → ((AF (0, x)).det ≠ 0) → ((AB (0, x)).det ≠ 0) → jetTrunc N (fun ε => to7SlopeOuter σF fF AF (ε, x)) =
      jetTrunc N (fun ε => to7SlopeOuter σB fB AB (ε, x))

end ProjectiveTwistorEinsteinGerms.Cards
