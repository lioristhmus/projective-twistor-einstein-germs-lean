module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology

/-- The two presentations of the retained sky point use different
coordinates. In the physical chart the angles occupy slots 3 and 4. -/
def T_6_3_inverse_core_is_flat_image : Prop :=
  ∀ (i : K5Chart), ∀ (w : P9Pt), (w ∈ StoredSkyCore (.moser i true 0)) → ∃ z, CompactModelSky z ∧ generationFlatToPhysical z = w

end ProjectiveTwistorEinsteinGerms.Cards
