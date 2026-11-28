module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Basic

/-!
# Finite nilpotent exponential and logarithm (§5, manuscript 727)

"Products, logarithms and exponentials relative to the reference atlas are finite nilpotent
operations" (manuscript 727). For an element `a` of a complex algebra `A` (for instance an
operator in `Module.End ℂ M`) and a truncation order `n`:

* `nilExp n a = Σ_{k<n} a^k / k!`;
* `nilLog n u = Σ_{k<n} (-1)^k (u - 1)^{k+1} / (k+1)`, the truncated series of `log u` at `1`.

These are literal finite sums. They are used as the exponential and the logarithm under the
hypothesis `a^n = 0`, respectively `(u - 1)^n = 0`, which the theorems carry.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The truncated exponential `Σ_{k<n} a^k / k!`. -/
def nilExp {A : Type*} [Ring A] [Algebra ℂ A] (n : ℕ) (a : A) : A :=
  ∑ k ∈ Finset.range n, ((k.factorial : ℂ))⁻¹ • a ^ k

/-- The truncated logarithm `Σ_{k<n} (-1)^k (u - 1)^{k+1} / (k+1)`. -/
def nilLog {A : Type*} [Ring A] [Algebra ℂ A] (n : ℕ) (u : A) : A :=
  ∑ k ∈ Finset.range n, ((-1 : ℂ) ^ k * (((k + 1 : ℕ) : ℂ))⁻¹) • (u - 1) ^ (k + 1)

end ProjectiveTwistorEinsteinGerms.Cards
