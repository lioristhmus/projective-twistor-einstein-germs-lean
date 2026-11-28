module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Amplitude.LocalStructure
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Amplitude

/-- The sign of the tangent frame in the north and reciprocal charts. -/
def polarizedFrameSign (s : Bool) : ℂ := if s then -1 else 1

/-- Exact chart conversion in the finite coefficient algebra, without a
choice of inverse for a nonunit. The first coordinate uses chart s. -/
def polarizedReading {A : Type*} [CommRing A] (s t : Bool) (x y : A) : Prop :=
  if s = t then x = y else x*y = 1

end ProjectiveTwistorEinsteinGerms.Cards
