module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- Internal auxiliary card (§6.3). For a fixed initial state the initial amplitude jets agree in all orders. -/
def T_6_3_analytic_ode_jets_eq_near_launch : Prop :=
  ∀ {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S] (N : ℕ) (V W : ℂ × S → S) (f g : ℂ × ℂ → S) (u₀ : S),
    (AnalyticAt ℂ V (0, u₀)) →
    (AnalyticAt ℂ W (0, u₀)) →
    (AnalyticAt ℂ f (0, 0)) →
    (AnalyticAt ℂ g (0, 0)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ), f (ε, 0) = u₀ ∧ g (ε, 0) = u₀) →
    (∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      HasDerivAt (fun t => f (p.1, t)) (V (p.1, f p)) p.2 ∧
      HasDerivAt (fun t => g (p.1, t)) (W (p.1, g p)) p.2) →
    (∀ᶠ u in 𝓝 u₀, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => V (ε, u) - W (ε, u)) k = 0) →
    (∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ≤ N, ampTaylorCoeff (fun ε => f (ε, t) - g (ε, t)) k = 0)

end ProjectiveTwistorEinsteinGerms.Cards
