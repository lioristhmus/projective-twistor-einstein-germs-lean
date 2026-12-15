module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Common compact central sky cores are compatible with every oriented
edge between the retained model charts at the same point. -/
def T_9_7_compact_model_chart_core_v1 : Prop :=
  (∀ i j : K5Chart, IsCompact {z : P9Pt | CompactModelSkyOverlap i j z}) ∧
  ∀ (ι : Type) (i : K5Chart) (chart : ι → K5Chart),
    let K := {z : P9Pt | CompactModelSky z ∧ ∀ u, CompactModelSkyOverlap i (chart u) z}
    IsCompact K ∧ ∀ z ∈ K, ∀ u v : ι,
      let w := k5Transition i (chart u) z
      CompactModelSkyOverlap (chart u) (chart v) w ∧
      k5Transition (chart u) (chart v) w = k5Transition i (chart v) z

end ProjectiveTwistorEinsteinGerms.Cards

end
