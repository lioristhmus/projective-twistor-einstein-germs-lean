module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_pi_reference_left_product_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open scoped BigOperators

/-- The two terms of the π image of the third source derivative. -/
def h5PiMom2Symbol (k : ℕ) (y p : F1Coord) : ℂ :=
  if k = 0 then (h5PiRefPhase (y,p)).2 2
  else if k = 1 then -2 * y 2 else 0

/-- First drop of the right action, including the image's order-zero term. -/
def h5PiMom2First (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ :=
  -q.1 2 * (∑ i : Fin 3, q.2 i * f1DP i f q) -
    f1EulerK q * f1DP 2 f q - 2 * q.1 2 * f q

/-- Second drop of the right action. The momentum partials are in the
actual F.1 multiindex order. -/
def h5PiMom2Second (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ :=
  -(∑ i : Fin 3, q.2 i * f1DP 2 (f1DP i f) q) - 2 * f1DP 2 f q

end ProjectiveTwistorEinsteinGerms.Cards
end
