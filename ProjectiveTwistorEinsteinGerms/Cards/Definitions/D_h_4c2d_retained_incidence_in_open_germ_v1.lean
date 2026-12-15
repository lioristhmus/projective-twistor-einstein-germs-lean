module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

/-- The two Boolean indices label the original ordered angular rulings. -/
abbrev H4RetainedSkyDirectionV1 := Bool × Bool × (ℂ × ℂ)

abbrev H4RetainedSkyInputV1 (k : ℕ) := H1PassivePointV1 k × H4RetainedSkyDirectionV1

/-- Retain all angular presentations over the complex core, and those selected by the
supplied real-ray predicate over the real core. No identification of the real locus is assumed. -/
def h4c2dRetainedSkyInputsV1 {k : ℕ} (Kc Kr : Set (H1PassivePointV1 k))
    (realRay : H4RetainedSkyInputV1 k → Prop) : Set (H4RetainedSkyInputV1 k) :=
  {u | u.1 ∈ Kc ∨ (u.1 ∈ Kr ∧ realRay u)}

/-- The unmodified representative returned by the original sky atlas. -/
def h4c2dRetainedSkyReadV1 {k : ℕ} {ι : Type}
    (O : GenerationParam k → ℂ → IndependentOperatorTuple ι)
    (u : H4RetainedSkyInputV1 k) : ι × P9Pt :=
  (O u.1.1.1 u.1.1.2).Q u.1.2 u.2.1 u.2.2.1 u.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards
end
