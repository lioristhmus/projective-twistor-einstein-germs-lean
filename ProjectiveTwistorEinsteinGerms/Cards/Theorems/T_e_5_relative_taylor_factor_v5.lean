module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_finite_analytic_jets_v1

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- If two jointly analytic functions have the same full parameter jets for
each space variable, division along any affine parameter line gives one
jointly analytic quotient on the whole product, including the central slice. -/
def T_e_5_relative_taylor_factor_v5 : Prop :=
  ∀ {P X : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    {I : Set P} {D : Set X} {p : P}, IsOpen I → IsOpen D → p ∈ I →
    ∀ (N : ℕ) (f g : P → X → ℂ),
      AnalyticOnNhd ℂ (fun q : P × X => f q.1 q.2) (I ×ˢ D) →
      AnalyticOnNhd ℂ (fun q : P × X => g q.1 q.2) (I ×ˢ D) →
      (∀ z ∈ D, h5JetEq N p (fun u => f u z) (fun u => g u z)) →
      ∀ v : P, ∃ h : ℂ → X → ℂ,
        AnalyticOnNhd ℂ (fun q : ℂ × X => h q.1 q.2) ({t : ℂ | p + t • v ∈ I} ×ˢ D) ∧
        ∀ t : ℂ, p + t • v ∈ I → ∀ z ∈ D, f (p + t • v) z - g (p + t • v) z =
          t ^ (N + 1) * h t z

end ProjectiveTwistorEinsteinGerms.Cards
end
