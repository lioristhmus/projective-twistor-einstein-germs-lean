module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `H¹(ℙ¹ × ℙ¹, 𝒪(a,b)) = 0` for `a, b ≥ -1`, at the level of Čech cocycles of the four-chart
product cover (conventions of `D_p1p1_cech`, matching `IsP1P1Section`): if `1 < R' < R`, every
holomorphic `1`-cocycle of `𝒪(a,b)` on the cover of radius `R` is, on the cover of radius `R'`,
the Čech differential `(δf)_{στ} = f_τ - f_σ` of a holomorphic `0`-cochain. -/
def T_p1p1_cech_H1_vanish : Prop :=
  ∀ (a b : ℤ) (R R' : ℝ) (c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
    -1 ≤ a → -1 ≤ b → 1 < R' → R' < R →
    IsP1P1Cochain1 R c → IsP1P1Cocycle1 a b R c →
      IsP1P1Coboundary1 a b R' c

end ProjectiveTwistorEinsteinGerms.Cards
