module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Amplitude Taylor coefficients and truncations (Theorem 6.3, manuscript 1289–1305)

For a function `Y : ℂ → E` of the amplitude `ε`, `a_n = [ε^n] Y = (n!)⁻¹ Y⁽ⁿ⁾(0)`, and
the degree-`N` coefficient polynomial is `X_N(ε) = Σ_{n ≤ N} ε^n a_n`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The Taylor coefficient `[ε^n] Y = (n!)⁻¹ • Y⁽ⁿ⁾(0)` at amplitude `0`. -/
def ampTaylorCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Y : ℂ → E)
    (n : ℕ) : E :=
  ((n.factorial : ℂ))⁻¹ • iteratedDeriv n Y 0

/-- The degree-`N` coefficient polynomial `Σ_{n ≤ N} z^n a_n`, evaluated at `z`. -/
def ampTaylorPoly {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Y : ℂ → E)
    (N : ℕ) (z : ℂ) : E :=
  ∑ n ∈ Finset.range (N + 1), z ^ n • ampTaylorCoeff Y n

end ProjectiveTwistorEinsteinGerms.Cards
