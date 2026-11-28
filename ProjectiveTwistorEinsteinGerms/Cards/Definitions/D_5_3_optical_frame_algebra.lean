module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Two by two complex matrices used for graph frames. -/
abbrev OpticalFrameMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- The matrix Schwarzian from the first three derivatives of a graph frame. -/
def opticalSchwarzianFromDerivatives (X Y Z : OpticalFrameMatrix) : OpticalFrameMatrix :=
  (1/2 : ℂ) • (X⁻¹*Z) - (3/4 : ℂ) • ((X⁻¹*Y)*(X⁻¹*Y))

end ProjectiveTwistorEinsteinGerms.Cards
