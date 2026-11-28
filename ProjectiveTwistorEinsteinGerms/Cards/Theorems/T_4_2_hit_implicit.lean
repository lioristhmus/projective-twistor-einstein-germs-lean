module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Buffered hit times (manuscript 581, 587–590: `|(b∘γ)' - 1| ≤ 1/2` makes the hit unique and
holomorphic). Let `W` be open in a complex normed space `Q`, `Φ : Q × ℂ → ℂ` differentiable at
every `(q, t)` with `q ∈ W`, `‖t‖ < T`, and `a : Q → ℂ` with `μ ≤ ‖a q‖` (`μ > 0`) and
`‖∂ₜΦ(q, t) - a q‖ ≤ ‖a q‖ / 2` there. Then (i) for each `q ∈ W`, `t ↦ Φ(q, t)` is injective on
the disc `‖t‖ < T`; (ii) if moreover `2 ‖Φ(q, 0)‖ < ‖a q‖ T` on `W`, there is `τ : Q → ℂ`,
holomorphic on `W`, with `Φ(q, τ q) = 0` and `‖τ q‖ ≤ 2 ‖Φ(q, 0)‖ / ‖a q‖`. -/
def T_4_2_hit_implicit : Prop :=
  ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] (W : Set Q) (Φ : Q × ℂ → ℂ)
    (a : Q → ℂ) (T μ : ℝ),
    IsOpen W → 0 < μ →
    (∀ q ∈ W, ∀ t : ℂ, ‖t‖ < T → DifferentiableAt ℂ Φ (q, t)) →
    (∀ q ∈ W, μ ≤ ‖a q‖) →
    (∀ q ∈ W, ∀ t : ℂ, ‖t‖ < T → ‖deriv (fun s => Φ (q, s)) t - a q‖ ≤ ‖a q‖ / 2) →
    (∀ q ∈ W, ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T → Φ (q, t) = Φ (q, t') → t = t') ∧
    ((∀ q ∈ W, 2 * ‖Φ (q, 0)‖ < ‖a q‖ * T) →
      ∃ τ : Q → ℂ, DifferentiableOn ℂ τ W ∧
        ∀ q ∈ W, ‖τ q‖ ≤ 2 * ‖Φ (q, 0)‖ / ‖a q‖ ∧ Φ (q, τ q) = 0)

end ProjectiveTwistorEinsteinGerms.Cards
