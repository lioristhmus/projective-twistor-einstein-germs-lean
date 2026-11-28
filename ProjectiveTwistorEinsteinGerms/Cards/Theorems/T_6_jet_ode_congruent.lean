module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Initialized time-dependent ODEs with an `ε`-parameter (manuscript 1234–1238; used at 1240,
1243, 1272): let `F₁, F₂ : ℂ → ℝ → S → S` differ by at most `C |ε|^{N+1}` on `[0, T] × D`, with
`F₂ ε t` `K`-Lipschitz on `D`; let `Φ₁ ε, Φ₂ ε : ℝ → S` solve `dΦᵢ/dt = Fᵢ ε t Φᵢ` on `[0, T]`
(derivatives within `[0, T]`) inside `D`, with initial values differing by at most
`C₀ |ε|^{N+1}`, and be holomorphic in `ε` on `|ε| < r` at every time. Then for all
`t ∈ [0, T]` and `|ε| < r`, `‖Φ₁ ε t − Φ₂ ε t‖ ≤ (C₀ + C T) e^{K T} |ε|^{N+1}` (an explicit
constant, uniform in `t`, `ε` and the solutions), and at every `t ∈ [0, T]` the Taylor
coefficients `a_0, …, a_N` of `Φ₁(·, t) − Φ₂(·, t)` at `0` vanish. -/
def T_6_jet_ode_congruent : Prop :=
  ∀ (S : Type) [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (N : ℕ) (F₁ F₂ : ℂ → ℝ → S → S) (Φ₁ Φ₂ : ℂ → ℝ → S) (D : Set S) (r T C C₀ : ℝ)
    (K : NNReal),
    0 < r →
    (∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ u ∈ D,
      ‖F₁ ε t u - F₂ ε t u‖ ≤ C * ‖ε‖ ^ (N + 1)) →
    (∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ t ∈ Set.Icc (0 : ℝ) T, LipschitzOnWith K (F₂ ε t) D) →
    (∀ ε ∈ Metric.ball (0 : ℂ) r, ‖Φ₁ ε 0 - Φ₂ ε 0‖ ≤ C₀ * ‖ε‖ ^ (N + 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (Φ₁ ε) (F₁ ε t (Φ₁ ε t)) (Set.Icc (0 : ℝ) T) t ∧
        HasDerivWithinAt (Φ₂ ε) (F₂ ε t (Φ₂ ε t)) (Set.Icc (0 : ℝ) T) t ∧
        Φ₁ ε t ∈ D ∧ Φ₂ ε t ∈ D) →
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentiableOn ℂ (fun ε => Φ₁ ε t) (Metric.ball 0 r) ∧
      DifferentiableOn ℂ (fun ε => Φ₂ ε t) (Metric.ball 0 r)) →
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ ε ∈ Metric.ball (0 : ℂ) r,
      ‖Φ₁ ε t - Φ₂ ε t‖ ≤ (C₀ + C * T) * Real.exp (K * T) * ‖ε‖ ^ (N + 1)) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ n ≤ N, ampTaylorCoeff (fun ε => Φ₁ ε t - Φ₂ ε t) n = 0

end ProjectiveTwistorEinsteinGerms.Cards
