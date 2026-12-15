module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Filter
open scoped Topology

/-- The same calibrated lift reads the normalized ray atlas in its original
contact charts and on the same nearby skies. -/
def HasH5StoredSkyRestriction (C : CalibratedAffineTuple K5Chart)
    (S : RayTuple K5Chart) : Prop :=
  match S with
  | (_,O,φ,α,_,Q,_,_,_,_,_) =>
    C.phi = φ ∧ C.alpha = α ∧
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b q, AtlasSame O φ (C.Q x a b q) (Q x a b q)

end ProjectiveTwistorEinsteinGerms.Cards
end
