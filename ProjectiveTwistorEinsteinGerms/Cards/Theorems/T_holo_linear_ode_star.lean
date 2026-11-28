module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphic linear ODE on a domain star-shaped in the time variable. Let `E` be a
finite-dimensional complex normed space, `Ω ⊆ E × ℂ` open and star-shaped in the last variable
(`(q, t) ∈ Ω` and `σ ∈ [0, 1]` give `(q, σ t) ∈ Ω`), and `A : E × ℂ → Matrix (Fin 6) (Fin 6) ℂ`
with entries complex differentiable on `Ω`. Then there is `Y` with entries complex
differentiable on `Ω`, `Y (q, 0) = 1` for `(q, t) ∈ Ω`, and, at every `(q, t) ∈ Ω` and for every
vector `u`, `τ ↦ Y (q, τ) u` has complex derivative `-(A (q, t) Y (q, t)) u` at `t`. -/
def T_holo_linear_ode_star : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : Set (E × ℂ)) (A : E × ℂ → Matrix (Fin 6) (Fin 6) ℂ),
    IsOpen Ω → (∀ p ∈ Ω, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ Ω) →
    (∀ l m, DifferentiableOn ℂ (fun p => A p l m) Ω) →
    ∃ Y : E × ℂ → Matrix (Fin 6) (Fin 6) ℂ,
      (∀ l m, DifferentiableOn ℂ (fun p => Y p l m) Ω) ∧
      (∀ p ∈ Ω, Y (p.1, 0) = 1) ∧
      ∀ p ∈ Ω, ∀ u : Fin 6 → ℂ,
        HasDerivAt (fun τ : ℂ => (Y (p.1, τ)).mulVec u) (-((A p * Y p).mulVec u)) p.2

end ProjectiveTwistorEinsteinGerms.Cards
