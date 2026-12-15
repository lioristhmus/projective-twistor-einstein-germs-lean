module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open scoped BigOperators

/-- A finite Fréchet jet of an analytic function on finitely many complex
coordinates has a finite representative in centered coordinate monomials. -/
def T_h_5_analytic_polynomial_jets_v1 : Prop :=
  ∀ (d k : ℕ) (x : Fin d → ℂ) (f : (Fin d → ℂ) → ℂ), AnalyticAt ℂ f x →
    ∃ a : (n : ℕ) → (Fin n → Fin d) → ℂ,
      h5JetEq k x f (fun y => ∑ n ∈ Finset.range (k+1),
        ∑ σ : Fin n → Fin d, a n σ * ∏ j : Fin n, (y (σ j) - x (σ j)))

end ProjectiveTwistorEinsteinGerms.Cards
end
