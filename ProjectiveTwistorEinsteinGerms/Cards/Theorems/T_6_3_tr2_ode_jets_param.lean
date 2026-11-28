module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- Statement of `tr2_ode_jets_param`. -/
def T_6_3_tr2_ode_jets_param : Prop :=
  ∀ {Z : Type}, ∀ {S : Type}, ∀ [NormedAddCommGroup Z], ∀ [NormedSpace ℂ Z], ∀ [NormedAddCommGroup S], ∀ [NormedSpace ℂ S], ∀ [CompleteSpace S], ∀ (N : ℕ), ∀ (V : ℂ × S → S), ∀ (W : ℂ × S → S), ∀ (f : ℂ × Z × ℂ → S), ∀ (g : ℂ × Z × ℂ → S), ∀ (z₀ : Z), ∀ (u₀ : S), (AnalyticAt ℂ V (0, u₀)) → (AnalyticAt ℂ W (0, u₀)) → (AnalyticAt ℂ f (0, z₀, 0)) → (AnalyticAt ℂ g (0, z₀, 0)) → (f (0, z₀, 0) = u₀ ∧ g (0, z₀, 0) = u₀) → (∀ᶠ z in 𝓝 z₀, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => f (ε, z, 0) - g (ε, z, 0)) k = 0) → (∀ᶠ p : ℂ × Z × ℂ in 𝓝 (0, z₀, 0),
      HasDerivAt (fun t => f (p.1, p.2.1, t)) (V (p.1, f p)) p.2.2 ∧
      HasDerivAt (fun t => g (p.1, p.2.1, t)) (W (p.1, g p)) p.2.2) → (∀ᶠ u in 𝓝 u₀, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => V (ε, u) - W (ε, u)) k = 0) → ∃ b : ℝ, 0 < b ∧ ∀ z ∈ Metric.ball z₀ b, ∀ t ∈ Metric.ball (0 : ℂ) b, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => f (ε, z, t) - g (ε, z, t)) k = 0

end ProjectiveTwistorEinsteinGerms.Cards
