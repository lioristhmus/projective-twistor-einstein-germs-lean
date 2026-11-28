module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_hit_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_hit_slices_of_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_contact_group
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

/-- `.hit i j s` from the contact group. -/
private theorem tz_hitGroupSlices (launchHitSlicesOfContact : T_6_3_launch_hit_slices_of_contact) (contactG : LaunchContactGroupSlices) : TZHitGroupSlices := by
  intro k P a E F W B J present hF hW hB hJ N p hp i j s x hx
  exact launchHitSlicesOfContact hF hB N p hp
    (contactG P a E F W B J present hF hW hB hJ N p hp).1 i j s x hx

/-- The card `T_6_3_launch_hit_group`. -/
theorem S_6_3_launch_hit_group_v1
    (h1 : T_6_3_launch_hit_slices_of_contact)
    (h2 : T_6_3_launch_contact_group) :
    T_6_3_launch_hit_group := by
  unfold T_6_3_launch_hit_group
  exact @tz_hitGroupSlices h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
