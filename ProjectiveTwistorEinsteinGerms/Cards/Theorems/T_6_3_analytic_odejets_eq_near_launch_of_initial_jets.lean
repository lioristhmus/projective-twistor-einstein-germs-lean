module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- Compare actual analytic solutions with the same initial amplitude jet.
Run the real ODE estimate on the straight segment to each complex time. -/
def T_6_3_analytic_odejets_eq_near_launch_of_initial_jets : Prop :=
  ∀ {S : Type}, ∀ [NormedAddCommGroup S], ∀ [NormedSpace ℂ S], ∀ [CompleteSpace S], ∀ (N : ℕ), ∀ (V : ℂ × S → S), ∀ (W : ℂ × S → S), ∀ (f : ℂ × ℂ → S), ∀ (g : ℂ × ℂ → S), ∀ (u₀ : S), (AnalyticAt ℂ V (0, u₀)) → (AnalyticAt ℂ W (0, u₀)) → (AnalyticAt ℂ f (0, 0)) → (AnalyticAt ℂ g (0, 0)) → (f (0, 0) = u₀ ∧ g (0, 0) = u₀) → (∀ k ≤ N, ampTaylorCoeff (fun ε => f (ε, 0) - g (ε, 0)) k = 0) → (∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0),
      HasDerivAt (fun t => f (p.1, t)) (V (p.1, f p)) p.2 ∧
      HasDerivAt (fun t => g (p.1, t)) (W (p.1, g p)) p.2) → (∀ᶠ u in 𝓝 u₀, ∀ k ≤ N,
      ampTaylorCoeff (fun ε => V (ε, u) - W (ε, u)) k = 0) → ∀ᶠ t in 𝓝 (0 : ℂ), ∀ k ≤ N, ampTaylorCoeff (fun ε => f (ε, t) - g (ε, t)) k = 0

end ProjectiveTwistorEinsteinGerms.Cards
