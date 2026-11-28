module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_contact_repair_faces

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Metric

/-- The first C.1 contact-line contraction, evaluated in the actual source
frame of every ordered edge. The southern first-coordinate face uses the
inverse argument in the northern contour integral. -/
def contactRepairContourCochain (r : ℝ)
    (e : P1P1Chart → P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ)
    (i j : P1P1Chart) (p : ℂ × ℂ) : ℂ :=
  if i = j then e i i i p else if contactRepairFaceNumber i < contactRepairFaceNumber j
    then contactRepairNativeEdges r e i j p else
    e i j i p + e i i i p - p1p1Read 1 1 i j (contactRepairNativeEdges r e j i) p

end ProjectiveTwistorEinsteinGerms.Cards
