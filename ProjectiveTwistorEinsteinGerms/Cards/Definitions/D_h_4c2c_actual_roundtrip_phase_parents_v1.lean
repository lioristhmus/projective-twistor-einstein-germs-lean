module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Phase points with a real admissible intermediate chart for the forward
affine comparison and its prescribed return comparison. -/
def h4RoundtripPhaseSideV1 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (W : ι → Set P9Pt) (i : ι) (j : κ) : Set F1PhasePt :=
  {q | q ∈ O1.UOp i ∧
    let x := f1PhaseToContact q
    let y := atlasCoord O2.phiY (h.f (i,x)) j
    AtlasIn O1.OY O1.phiY W (i,x) ∧
    x ∈ h.Vsrc i ∧ x ∈ g.Vtgt i ∧ AtlasInChart O2.OY (h.f (i,x)) j ∧
    y ∈ h.Vtgt j ∧ y ∈ g.Vsrc j ∧
    f1ContactToPhase y ((h.unit i j x)⁻¹ * q.2 0) ∈ O2.UOp j}


end ProjectiveTwistorEinsteinGerms.Cards

end
