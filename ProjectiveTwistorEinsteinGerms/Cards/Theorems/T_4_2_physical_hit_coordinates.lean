module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_physical_hit_readout

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

/-- Internal auxiliary card (moser-field, Checks.CanonicalHitCoordinates.physicalHitCoordinates): at a valid hit the three position coordinates, the speed and the two velocity ratios read the five-coordinate target chart. -/
def T_4_2_physical_hit_coordinates : Prop :=
  ∀ (h : PhysicalHitReadout) (d : Bool × Bool),
    (h.valid d) →
    (let a := p1Hat d.1
    let b := p1Hat d.2
    let A := p1Other d.1
    let B := p1Other d.2
    h.point (A,b) = h.w 0 ∧ h.point (a,B) = h.w 1 ∧ h.point (A,B) = h.w 2 ∧
    h.velocity (a,b) = h.speed ∧
    h.velocity (A,b) / h.velocity (a,b) = h.w 3 ∧
    h.velocity (a,B) / h.velocity (a,b) = h.w 4)

end ProjectiveTwistorEinsteinGerms.Cards
