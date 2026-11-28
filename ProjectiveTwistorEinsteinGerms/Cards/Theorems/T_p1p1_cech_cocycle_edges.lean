module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A `1`-cocycle of `𝒪(a,b)` on the four-chart product cover of radius `R` is determined by its
four edge components: if it vanishes on the double overlaps `(NN, SN)`, `(NN, NS)`, `(NS, SS)`
and `(SN, SS)` (`N` = `false`, `S` = `true`, first letter for the first factor), then it
vanishes on every double overlap, in both orientations and on the diagonal. -/
def T_p1p1_cech_cocycle_edges : Prop :=
  ∀ (a b : ℤ) (R : ℝ) (c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ),
    IsP1P1Cocycle1 a b R c →
    (∀ p ∈ p1p1Overlap R (false, false) (true, false), c (false, false) (true, false) p = 0) →
    (∀ p ∈ p1p1Overlap R (false, false) (false, true), c (false, false) (false, true) p = 0) →
    (∀ p ∈ p1p1Overlap R (false, true) (true, true), c (false, true) (true, true) p = 0) →
    (∀ p ∈ p1p1Overlap R (true, false) (true, true), c (true, false) (true, true) p = 0) →
      ∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap R σ τ, c σ τ p = 0

end ProjectiveTwistorEinsteinGerms.Cards
