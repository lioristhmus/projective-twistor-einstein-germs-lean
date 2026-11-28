module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `δ ∘ δ = 0` on `1`-cochains: for every `0`-cochain `f` of `𝒪(a,b)` (no regularity needed),
`δ(δf)` vanishes at every point of every triple overlap of the cover of radius `R`. -/
def T_p1p1_cech_delta_delta : Prop :=
  ∀ (a b : ℤ) (R : ℝ) (f : P1P1Chart → ℂ × ℂ → ℂ) (σ τ υ : P1P1Chart),
    ∀ p ∈ p1p1Overlap3 R σ τ υ, p1p1CechDelta1 a b (p1p1CechDelta0 a b f) σ τ υ p = 0

end ProjectiveTwistorEinsteinGerms.Cards
