module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology Classical

/-- The embedding on a support chart is the first jet of the canonical
polynomial representative of the same finite scalar family. -/
def h5SupportChart {M : ℕ} {C : GenerationStage M}
    (R : JointFiniteScalarRepresentative C) (i : K5Chart)
    (w : ℂ × (MPt × K5Dir)) : P9Pt :=
  k5Jet1 (fun q => jetLift M (R.scalar i w.2.1 q) w.1) w.2.2

/-- Push the chosen support chart by the prescribed stage point polynomial. -/
def h5SupportPush {M : ℕ} {C : GenerationStage M}
    (R : JointFiniteScalarRepresentative C) (i j : K5Chart)
    (w : ℂ × (MPt × K5Dir)) : P9Pt :=
  finiteProjectionPolynomial M (C.point i j) (w.1,h5SupportChart R i w)

/-- The chart of the same support read in the actual image direction. -/
def h5SupportTarget {M : ℕ} {C : GenerationStage M}
    (R : JointFiniteScalarRepresentative C) (i j : K5Chart)
    (w : ℂ × (MPt × K5Dir)) : P9Pt :=
  h5SupportChart R j (w.1,w.2.1,k5GraphQ (h5SupportPush R i j w))

end ProjectiveTwistorEinsteinGerms.Cards

end
