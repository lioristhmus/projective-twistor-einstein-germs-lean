module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Matrix

/-- The base projection of the inverse vertical derivative of the actual compact
lift. Its coordinates are taken in the indicated contact frame. -/
def h5VerticalDensityEval {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField)
    (x : MPt) (a b : Bool) (q : ℂ × ℂ) (i : ι) : MPt :=
  (g x).transpose⁻¹ *ᵥ fun k => skyKod C.phi C.alpha C.Q x (Pi.single k 1) a b q i

/-- Coordinates of projected density-line sections on one actual compact sky.
For each component the contact transition is the transition of the actual
contact line. The span condition expresses that the vector lies on the
incidence kernel after base projection. -/
def h5IsProjectedDensitySection {ι : Type} (C : CalibratedAffineTuple ι) (g : MetricField)
    (x : MPt) (S : Bool → Bool → ℂ × ℂ → ι → MPt) : Prop :=
  (∀ k : Index, IsSkyLineSection C.O C.phi C.c (C.Q x) 0 0 (fun a b q i => S a b q i k)) ∧
  ∀ a b q i, AtlasInChart C.O (C.Q x a b q) i →
    ∃ c : ℂ, S a b q i = c • h5VerticalDensityEval C g x a b q i

end ProjectiveTwistorEinsteinGerms.Cards
end
