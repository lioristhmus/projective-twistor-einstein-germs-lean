module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Internal auxiliary card (§5.3). The stored solution can be identified with a newly constructed fundamental
matrix on their common connected time domain once the same potential is read. -/
def T_5_3_optical_fundamental_eq_on_same_potential : Prop :=
  ∀ (U : Set ℂ) (κ : ℂ → ℂ) (F H : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    (IsPreconnected U) →
    (IsOpticalFundamentalOn U κ F) →
    (IsOpticalFundamentalOn U κ H) →
    (EqOn F H U)

end ProjectiveTwistorEinsteinGerms.Cards
