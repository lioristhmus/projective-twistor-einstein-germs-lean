module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials
public import Mathlib.RingTheory.MvPowerSeries.Trunc

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

/-- The homogeneous degree `m` part of a spatial series, as a polynomial in
the four marked coordinates. -/
def appendixCSpatialHomogeneous (m : ℕ) : MvPowerSeries Index ℂ →ₗ[ℂ] D5Poly :=
  MvPowerSeries.truncTotal (m + 1) - MvPowerSeries.truncTotal m

end ProjectiveTwistorEinsteinGerms.Cards
