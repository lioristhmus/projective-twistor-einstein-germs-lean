module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Two-chart coordinates of `T_0 = Tot(O(1)^2) → P^1` (Theorem 3.1 Cech block)

North coordinates `(w, ζ)` with `w = (w⁰, w¹)`; the south chart is reached by
`(w, ζ) ↦ (w/ζ, 1/ζ)`. Both chart pieces of the standard neighborhood of the whole
zero line are the same coordinate set `‖w‖ < δ, |ζ| < ρ` (sup norm on `w`), read in
their own chart. The two-chart overlap, written in north coordinates, is the set of
points of the north piece whose south coordinates lie in the south piece.
The Cech differential is the source orientation
`(δa)_{NS}(w, ζ) = ζ^m a_S(w/ζ, 1/ζ) - a_N(w, ζ)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Fiber coordinates `w = (w⁰, w¹)`. -/
abbrev CechFiber := Fin 2 → ℂ

/-- A point `(w, ζ)` of one chart of `T_0`. -/
abbrev CechPt := CechFiber × ℂ

/-- The chart transition `(w, ζ) ↦ (w/ζ, 1/ζ)` from north to south coordinates. -/
def cechSouthCoord (p : CechPt) : CechPt := (fun i => p.1 i / p.2, p.2⁻¹)

/-- One chart piece of the standard neighborhood: `‖w‖ < δ` and `|ζ| < ρ`. -/
def cechChartDomain (δ ρ : ℝ) : Set CechPt := {p | ‖p.1‖ < δ ∧ ‖p.2‖ < ρ}

/-- The two-chart overlap in north coordinates. -/
def cechOverlapDomain (δ ρ : ℝ) : Set CechPt :=
  {p | p ∈ cechChartDomain δ ρ ∧ p.2 ≠ 0 ∧ cechSouthCoord p ∈ cechChartDomain δ ρ}

/-- The source Cech differential `ζ^m a_S(w/ζ, 1/ζ) - a_N(w, ζ)` of weight `m`. -/
def cechDiff (m : ℤ) (aN aS : CechPt → ℂ) (p : CechPt) : ℂ :=
  p.2 ^ m * aS (cechSouthCoord p) - aN p

end ProjectiveTwistorEinsteinGerms.Cards
