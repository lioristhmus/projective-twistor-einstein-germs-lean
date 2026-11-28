module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

/-- Statement of `tr3_hitTime_jets_abstract`. -/
def T_6_3_tr3_hit_time_jets_abstract : Prop :=
  ∀ {Z : Type}, ∀ {E : Type}, ∀ [NormedAddCommGroup Z], ∀ [NormedSpace ℂ Z], ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ [CompleteSpace E], ∀ (N : ℕ), ∀ {XF : ℂ × Z × ℂ → E}, ∀ {XB : ℂ × Z × ℂ → E}, ∀ {TF : ℂ × Z → E}, ∀ {TB : ℂ × Z → E}, ∀ {τF : ℂ × Z → ℂ}, ∀ {τB : ℂ × Z → ℂ}, ∀ {z₀ : Z}, ∀ (ℓ : E →L[ℂ] ℂ), (AnalyticAt ℂ XF ((0 : ℂ), z₀, (0 : ℂ))) → (AnalyticAt ℂ XB ((0 : ℂ), z₀, (0 : ℂ))) → (AnalyticAt ℂ TF ((0 : ℂ), z₀)) → (AnalyticAt ℂ TB ((0 : ℂ), z₀)) → (AnalyticAt ℂ τF ((0 : ℂ), z₀)) → (AnalyticAt ℂ τB ((0 : ℂ), z₀)) → (τF ((0 : ℂ), z₀) = 0) → (τB ((0 : ℂ), z₀) = 0) → (ℓ (fderiv ℂ XB ((0 : ℂ), z₀, (0 : ℂ)) ((0 : ℂ), (0 : Z), (1 : ℂ))) ≠ 0) → (∀ᶠ w : Z × ℂ in 𝓝 (z₀, (0 : ℂ)), ∀ k ≤ N,
      ampTaylorCoeff (fun ε => XF (ε, w.1, w.2) - XB (ε, w.1, w.2)) k = 0) → (∀ᶠ z in 𝓝 z₀, ∀ k ≤ N, ampTaylorCoeff (fun ε => TF (ε, z) - TB (ε, z)) k = 0) → (∀ᶠ p : ℂ × Z in 𝓝 ((0 : ℂ), z₀), XF (p.1, p.2, τF p) = TF p) → (∀ᶠ p : ℂ × Z in 𝓝 ((0 : ℂ), z₀), XB (p.1, p.2, τB p) = TB p) → ∀ᶠ z in 𝓝 z₀, ∀ k ≤ N, ampTaylorCoeff (fun ε => τF (ε, z) - τB (ε, z)) k = 0

end ProjectiveTwistorEinsteinGerms.Cards
