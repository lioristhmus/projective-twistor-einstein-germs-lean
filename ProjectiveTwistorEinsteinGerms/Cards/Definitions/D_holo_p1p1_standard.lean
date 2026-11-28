module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Standard charts of `ℙ¹` and `ℙ¹ × ℙ¹` and holomorphic sections of `𝒪(k)`, `𝒪(a,b)`

`ℙ¹` is covered by the north chart (coordinate `ζ`) and the south chart (coordinate
`ξ = 1/ζ`), as in the flat incidence (manuscript 136–143) and the Čech orientation of
Definition 2.1 (`ζ^m a_S(·, 1/ζ)`). A section of `𝒪(k)` is a pair of entire chart
functions with `s_N(ζ) = ζ^k s_S(1/ζ)` on the overlap; for `k = 1` the linear forms
`c₀π₀' + c₁π₁'` give `s_N(ζ) = c₀ + c₁ζ`, `s_S(ξ) = c₀ξ + c₁`.

`ℙ¹ × ℙ¹` is covered by the four product charts indexed by `Bool × Bool`
(`false` = north, `true` = south in each factor), with coordinates `(ζ, η) ∈ ℂ × ℂ`.
A section of `𝒪(a,b)` is a family of four entire chart functions related by the
first-factor transition with multiplier `ζ^a` and the second-factor transition with
multiplier `η^b`. These generate all chart changes.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A holomorphic section of `𝒪(k)` on `ℙ¹` in the two standard charts. -/
def IsP1Section (k : ℤ) (sN sS : ℂ → ℂ) : Prop :=
  Differentiable ℂ sN ∧ Differentiable ℂ sS ∧
    ∀ ζ : ℂ, ζ ≠ 0 → sN ζ = ζ ^ k * sS ζ⁻¹

/-- A holomorphic section of `𝒪(a,b)` on `ℙ¹ × ℙ¹` in the four standard product charts.
`s i j` is the chart function on the chart `(i, j)`; `false` is north, `true` is south. -/
def IsP1P1Section (a b : ℤ) (s : Bool → Bool → ℂ × ℂ → ℂ) : Prop :=
  (∀ i j : Bool, Differentiable ℂ (s i j)) ∧
  (∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → s false j p = p.1 ^ a * s true j (p.1⁻¹, p.2)) ∧
  (∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → s i false p = p.2 ^ b * s i true (p.1, p.2⁻¹))

end ProjectiveTwistorEinsteinGerms.Cards
