module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- Actual target data of a physical ray at the moving hit time, in the
fixed target chart. The parameters of the incoming ray may also vary. -/
structure PhysicalHitReadout where
  frame : Point → Matrix Index Index ℂ
  path : Point → Point → ℂ → Point
  x : Point
  k : Point
  w : Fin 5 → ℂ
  speed : ℂ
  time : ℂ
  buffer : ℝ

def PhysicalHitReadout.point (h : PhysicalHitReadout) := h.path h.x h.k h.time
def PhysicalHitReadout.velocity (h : PhysicalHitReadout) : Point :=
  ((h.frame h.point)⁻¹).mulVec (deriv (h.path h.x h.k) h.time)

def PhysicalHitReadout.valid (h : PhysicalHitReadout) (d : Bool × Bool) : Prop :=
  canonHitAt h.frame h.path h.buffer h.x h.k d h.w h.speed h.time ∧
  (h.frame h.point).det ≠ 0 ∧ h.speed ≠ 0

end ProjectiveTwistorEinsteinGerms.Cards
