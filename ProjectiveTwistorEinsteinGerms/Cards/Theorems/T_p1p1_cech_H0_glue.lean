module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_p1p1_standard

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Bridge to the entire-chart sections of `D_holo_p1p1_standard`: a holomorphic `0`-cocycle of
`𝒪(a,b)` on the four-chart product cover of radius `R > 1` extends to a section in the sense of
`IsP1P1Section a b` (four entire chart functions), agreeing with it on every chart bidisc. -/
def T_p1p1_cech_H0_glue : Prop :=
  ∀ (a b : ℤ) (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ), 1 < R →
    IsP1P1Cochain0 R f → IsP1P1Cocycle0 a b R f →
      ∃ s : Bool → Bool → ℂ × ℂ → ℂ, IsP1P1Section a b s ∧
        ∀ (i j : Bool), ∀ p ∈ p1p1ChartDomain R, s i j p = f (i, j) p

end ProjectiveTwistorEinsteinGerms.Cards
