module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Peel one normal coordinate without altering the angular Laurent coefficient.
The pure second-coordinate monomial goes into the right summand. -/
def normalDivisionArray (right : Bool) (c : ℕ → ℕ → ℕ → ℂ) (n a j : ℕ) : ℂ :=
  if right then (if a = n then c (n+1) (n+1) j else 0)
  else (if a ≤ n then c (n+1) a j else 0)

end ProjectiveTwistorEinsteinGerms.Cards
