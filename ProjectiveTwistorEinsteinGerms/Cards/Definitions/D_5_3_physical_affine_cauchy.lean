module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_tractor_bundle

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Columns are the actual value and clock derivative of the physical
affine solutions `1` and `t`, multiplied by the selected auxiliary density. -/
def physicalAffineCauchyMatrix (density time : ℂ → ℂ) (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![density u, density u * time u; deriv density u, deriv (fun s => density s * time s) u]

/-- Normalize two actual Cauchy columns at the prescribed physical cut. -/
def physicalAffineOpticalFundamental (density time : ℂ → ℂ) (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  physicalAffineCauchyMatrix density time u * (physicalAffineCauchyMatrix density time 0)⁻¹

/-- The optical evaluation in the physical affine basis is the same
canonical position transported by the initialized Cartan connection. -/
def physicalAffineCanonicalPosition (density time : ℂ → ℂ) (k : Point) (u : ℂ) : Fin 6 → ℂ :=
  density u • (trX + time u • trTheta k)

end ProjectiveTwistorEinsteinGerms.Cards
