module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Actual normal spin connection in an orthonormal tangent frame.
The Schouten tensor is raised with the coordinate metric before passing
to the frame. No projective-extension or Einstein test is made. -/
def j2RegularLTConnV6 (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (x v : Point) : Matrix (Fin 4) (Fin 4) ℂ :=
  let A := j6FrameConn g F x v
  j1FullSpinConn (SpinConnectionAlgebra.alpha A) (SpinConnectionAlgebra.beta A)
    (i3SolderMat ((F x)⁻¹.mulVec ((normalSchoutenSharp g x).mulVec v)))
    (i3SolderMat ((F x)⁻¹.mulVec v))

/-- The specified covariant form in the selected scale. Transform back
from the auxiliary metric at each point before taking the alternating
form. In this splitting the middle slot vanishes. -/
def j2SelectedCovV6 (g : MetricField) (ω : Point → ℂ) (x : Point) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let gAux := normalRescaledMetric g ω
  let I := normalProlongationI gAux ω
  i3ExteriorSquareOfTractor
    (normalTractorScaleChange gAux (fun y => (ω y)⁻¹) x (I x))

end ProjectiveTwistorEinsteinGerms.Cards
end
