module

public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# `A_N`-valued holomorphic functions (§5, manuscript 727)

The finite stages of §5 are tuples of functions with values in
`A_N = ℂ[ε]/(ε^{N+1})` (`Amplitude.JetAlgebra N`). That algebra carries no norm instance, so
holomorphy is read coefficientwise:

* `jetCoeff N a k` is the `k`-th coefficient of the coefficient polynomial of `a ∈ A_N`
  (the unique representative of degree `≤ N`, `Amplitude.coefficientPolynomial`); it is `0` for
  `k > N`.
* `JetHolomorphicOn N f U` says that every coefficient function `x ↦ jetCoeff N (f x) k` is
  complex differentiable on `U`.
* `jetCoeffLift N a ∈ A_{N+1}` is the class of the same coefficient polynomial: the lift of `a`
  with zero new coefficient (the zero-new-coefficient trial rule, manuscript 1082–1084).

Restriction of the domain is `Set` inclusion; truncation `A_m → A_n` is `Amplitude.truncate`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open ProjectiveTwistorEinsteinGerms.Amplitude

/-- The `k`-th coefficient `[ε^k] a` of `a ∈ A_N`, read from its coefficient polynomial. -/
def jetCoeff (N : ℕ) (a : JetAlgebra N) (k : ℕ) : ℂ :=
  (coefficientPolynomial N a).coeff k

/-- An `A_N`-valued function is holomorphic on `U` if each coefficient function is. -/
def JetHolomorphicOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (N : ℕ)
    (f : E → JetAlgebra N) (U : Set E) : Prop :=
  ∀ k : ℕ, DifferentiableOn ℂ (fun x => jetCoeff N (f x) k) U

/-- The lift `A_N → A_{N+1}` keeping the coefficient polynomial (zero new coefficient). -/
def jetCoeffLift (N : ℕ) (a : JetAlgebra N) : JetAlgebra (N + 1) :=
  AdjoinRoot.mk (vanishingPolynomial (N + 1)) (coefficientPolynomial N a)

end ProjectiveTwistorEinsteinGerms.Cards
