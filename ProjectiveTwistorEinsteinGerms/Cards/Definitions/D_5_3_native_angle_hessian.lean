module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

/-- The horizontal and vertical vectors of the Darboux frame at a fixed ray. -/
def nativeOpticalE (z : P9Pt) : Fin 2 → P9Pt :=
  ![(![0,0,1,0,0] : P9Pt), ![-z 3,0,0,0,1]]

def nativeOpticalF (z : P9Pt) : Fin 2 → P9Pt :=
  ![(![-z 2,1,0,0,0] : P9Pt), ![0,0,0,-1,0]]

def nativeAngleHessian (f : K5Dir → ℂ) (q : K5Dir) (a b : Fin 2) : ℂ :=
  fderiv ℂ (fun v => fderiv ℂ f v (Pi.single b 1)) q (Pi.single a 1)

/-- The two angular coordinate vectors in the product `E × K5Dir`; the `E` component is zero. -/
def jointAngleVector {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : Fin 2) : E × K5Dir := (0,Pi.single a 1)

end ProjectiveTwistorEinsteinGerms.Cards
