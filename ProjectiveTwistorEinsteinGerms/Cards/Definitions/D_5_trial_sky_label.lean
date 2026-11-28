module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude Matrix
open scoped BigOperators Matrix Topology

/-- The covector obtained by differentiating the same scalar sky in the
spacetime coordinates, in the saved direction chart. -/
def trialSkyCovector (f : Point × K5Dir → ℂ) (p : Point × K5Dir) : Point :=
  fun i => fderiv ℂ f p (Pi.single i 1,0)

/-- The actual quadratic contraction of the trial sky covector. -/
def trialSkyEnergy (f : Point × K5Dir → ℂ) (G : Matrix Index Index ℂ)
    (p : Point × K5Dir) : ℂ :=
  dotProduct (trialSkyCovector f p) (G.mulVec (trialSkyCovector f p))

/-- The five saved graph labels of the same scalar sky at its stated point
and direction. -/
def trialSkyLabel (f : Point × K5Dir → ℂ) (p : Point × K5Dir) : P9Pt :=
  k5Jet1 (fun θ => f (p.1,θ)) p.2

end ProjectiveTwistorEinsteinGerms.Cards
