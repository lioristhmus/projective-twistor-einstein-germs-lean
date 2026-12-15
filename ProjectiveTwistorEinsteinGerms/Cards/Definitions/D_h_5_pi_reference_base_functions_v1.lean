module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The normal order-zero multiplication symbol of a base function. -/
def h5BaseSymbol (b : F1Coord → ℂ) : F1DropSym :=
  f1DropQ0 fun q => b q.1

/-- Base function transported by the base component of the same π lift. -/
def h5PiBase (b : F1Coord → ℂ) (y : F1Coord) : ℂ :=
  b (h5PiRefPhase (y,0)).1

end ProjectiveTwistorEinsteinGerms.Cards
end
