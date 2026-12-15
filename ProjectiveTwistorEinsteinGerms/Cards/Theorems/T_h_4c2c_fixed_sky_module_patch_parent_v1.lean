module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The part of an actual contact chart retained by a chosen affine sky
coordinate patch can be cut out by an ambient open contact parent. The
same ambient parent works for all angular representatives of this sky. -/
def T_h_4c2c_fixed_sky_module_patch_parent_v1 : Prop :=
  ∀ {Lam : ℂ} {ι : Type} (C : CalibratedAffineTuple ι), IsCalibratedAffineObject Lam C →
    ∀ (j : ι) (τ : P1P1Chart), ∃ V : Set P9Pt,
      IsOpen V ∧ V ⊆ C.U j ∧
      ∀ (s t : Bool) (z : ℂ × ℂ), AtlasInChart C.O (C.Q 0 s t z) j →
        (atlasCoord C.phi (C.Q 0 s t z) j ∈ V ↔
          (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0))

end ProjectiveTwistorEinsteinGerms.Cards

end
