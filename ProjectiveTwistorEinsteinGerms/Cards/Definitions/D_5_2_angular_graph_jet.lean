module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Filter
open scoped Topology BigOperators

/-- A scalar family read as its full angular one-jet. -/
def angularGraphJet (f : MPt × K5Dir → ℂ) (p : MPt × K5Dir) : P9Pt :=
  k5Jet1 (fun q => f (p.1,q)) p.2

end ProjectiveTwistorEinsteinGerms.Cards
