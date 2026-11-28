module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Contact Hamiltonians and the two bare contact lifts (§5, Proposition 9.1)

Chart `π_{0'} = κ_0 = 1` of the open incidence (manuscript 694–719), in the renamed
coordinates of the proof of Proposition 9.1 (manuscript 1725–1729):
`(a, b, r, s, ζ) = (w^0, w^1, ϱ, s, ζ)`, stored as the indices `0, 1, 2, 3, 4` of a point of
`ℂ^5`. The contact form is `α = da + r db + s dζ` (`eq:gg-cotangent-contact-form`), and

`X_h = (h − r h_r − s h_s) ∂_a + h_r ∂_b + h_s ∂_ζ + (r h_a − h_b) ∂_r + (s h_a − h_ζ) ∂_s`,
`{h, k} = X_h k − h_a k` (`eq:gg-contact-hamiltonians`).

The positive lift of a function `F(a, b, ζ)` on the `T_0` chart is `F_b − r F_a`, and the
negative lift of a function `G(e, s, r)` of the dual chart `(η^{0'}, η^{1'}, ϱ)`, with
`e = η^{0'} = −a − r b − ζ s`, is `−G_s + ζ G_e` (`eq:gg-two-contact-lifts`). Partial
derivatives are complex Fréchet derivatives in coordinate directions. A bare lift space on an
open set `U` consists of the functions that agree on `U` with the lift of some function
holomorphic (complex analytic) on an open set containing the corresponding chart image of
`U`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A point `(a, b, r, s, ζ)` of the contact chart. -/
abbrev P9Pt := Fin 5 → ℂ

/-- A point of a three-dimensional base chart: `(a, b, ζ)` for `T_0`, or `(e, s, r)` for the
dual chart. -/
abbrev P9Base := Fin 3 → ℂ

/-- The coordinate partial derivative `∂_i f` on the contact chart. -/
def p9D (i : Fin 5) (f : P9Pt → ℂ) : P9Pt → ℂ :=
  fun x => fderiv ℂ f x (Pi.single i 1)

/-- The coordinate partial derivative `∂_i F` on a base chart. -/
def p9BaseD (i : Fin 3) (F : P9Base → ℂ) : P9Base → ℂ :=
  fun y => fderiv ℂ F y (Pi.single i 1)

/-- The exact contact field applied to a function, `X_h k` (`eq:gg-contact-hamiltonians`). -/
def p9ContactField (h k : P9Pt → ℂ) : P9Pt → ℂ :=
  fun x =>
    (h x - x 2 * p9D 2 h x - x 3 * p9D 3 h x) * p9D 0 k x + p9D 2 h x * p9D 1 k x
      + p9D 3 h x * p9D 4 k x + (x 2 * p9D 0 h x - p9D 1 h x) * p9D 2 k x
      + (x 3 * p9D 0 h x - p9D 4 h x) * p9D 3 k x

/-- The contact bracket `{h, k} = X_h k − h_a k` (`eq:gg-contact-hamiltonians`). -/
def p9Bracket (h k : P9Pt → ℂ) : P9Pt → ℂ :=
  fun x => p9ContactField h k x - p9D 0 h x * k x

/-- The `T_0` chart `(a, b, r, s, ζ) ↦ (a, b, ζ)`. -/
def p9PosChart (x : P9Pt) : P9Base := ![x 0, x 1, x 4]

/-- The dual chart `(a, b, r, s, ζ) ↦ (e, s, r)`, `e = η^{0'} = −a − r b − ζ s`. -/
def p9NegChart (x : P9Pt) : P9Base := ![-x 0 - x 2 * x 1 - x 4 * x 3, x 3, x 2]

/-- The positive lift `h_+ = F_b − r F_a` of `F(a, b, ζ)`. -/
def p9PosLift (F : P9Base → ℂ) : P9Pt → ℂ :=
  fun x => p9BaseD 1 F (p9PosChart x) - x 2 * p9BaseD 0 F (p9PosChart x)

/-- The negative lift `h_- = −G_s + ζ G_e` of `G(e, s, r)`. -/
def p9NegLift (G : P9Base → ℂ) : P9Pt → ℂ :=
  fun x => -p9BaseD 1 G (p9NegChart x) + x 4 * p9BaseD 0 G (p9NegChart x)

/-- The bare positive lift space on `U`. -/
def p9PosLiftSpace (U : Set P9Pt) : Set (P9Pt → ℂ) :=
  {h | ∃ (F : P9Base → ℂ) (V : Set P9Base), IsOpen V ∧ Set.MapsTo p9PosChart U V ∧
    AnalyticOnNhd ℂ F V ∧ Set.EqOn h (p9PosLift F) U}

/-- The bare negative lift space on `U`. -/
def p9NegLiftSpace (U : Set P9Pt) : Set (P9Pt → ℂ) :=
  {h | ∃ (G : P9Base → ℂ) (V : Set P9Base), IsOpen V ∧ Set.MapsTo p9NegChart U V ∧
    AnalyticOnNhd ℂ G V ∧ Set.EqOn h (p9NegLift G) U}

/-- The sum of the two bare lift spaces on `U`. -/
def p9LiftSum (U : Set P9Pt) : Set (P9Pt → ℂ) :=
  {h | ∃ h₁ ∈ p9PosLiftSpace U, ∃ h₂ ∈ p9NegLiftSpace U, Set.EqOn h (h₁ + h₂) U}

/-- The overlap `r ≠ 0, ζ ≠ 0` on which the witnesses `a^4/ζ` and `e^4/r` are holomorphic. -/
def p9Overlap : Set P9Pt := {x | x 2 ≠ 0 ∧ x 4 ≠ 0}

/-- The base bracket `B(G, K) = G_s K_e − G_e K_s` (`eq:gg-negative-self-bracket`). -/
def p9NegSelfBracket (G K : P9Base → ℂ) : P9Base → ℂ :=
  fun y => p9BaseD 1 G y * p9BaseD 0 K y - p9BaseD 0 G y * p9BaseD 1 K y

/-- The operator `T ∂_s h = ∂_b ∂_s h − r ∂_a ∂_s h` used in the proof of Proposition 9.1. -/
def p9Obstruction (h : P9Pt → ℂ) : P9Pt → ℂ :=
  fun x => p9D 1 (p9D 3 h) x - x 2 * p9D 0 (p9D 3 h) x

end ProjectiveTwistorEinsteinGerms.Cards
