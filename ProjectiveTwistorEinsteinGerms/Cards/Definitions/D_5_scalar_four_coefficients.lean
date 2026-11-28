module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Four evaluations of the actual O(1,1) primitive determine the section
to subtract. This interpolation uses the paper's four northern directions. -/
def scalarFourCoefficients (f : ℂ × ℂ → ℂ) (m n : ℕ) : ℂ :=
  if m = 0 then (if n = 0 then f (0,0) else f (0,1) - f (0,0))
  else (if n = 0 then f (1,0) - f (0,0) else f (1,1) - f (1,0) - f (0,1) + f (0,0))

end ProjectiveTwistorEinsteinGerms.Cards
