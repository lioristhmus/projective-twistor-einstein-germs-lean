module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- A second contact representative of a calibrated fibre may have different
chart boundaries. Agreement on the incidence germ in every retained chart
suffices for the same calibrated lift, projective extension and invariant. -/
def T_h_1_calibrated_incidence_germ_extension_v1 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} (C : CalibratedAffineTuple ι)
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (A : ι → ι → (Fin 5 → ℂ) → ℂ),
    IsCalibratedAffineObject Lam C →
    IsSkyIncidence U O C.phi C.alpha C.c Q →
    IsCalibratedAffineTorsor U O C.phi C.c A →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ b d z i, AtlasInChart O (Q x b d z) i →
      AtlasInChart C.O (C.Q x b d z) i ∧
      atlasCoord C.phi (Q x b d z) i = atlasCoord C.phi (C.Q x b d z) i ∧
      ∀ j, AtlasInChart O (Q x b d z) j →
        A i j (atlasCoord C.phi (C.Q x b d z) i) = C.a i j (atlasCoord C.phi (C.Q x b d z) i)) →
    IsCalibratedAffineObject Lam { C with U := U, O := O, Q := Q, a := A }

end ProjectiveTwistorEinsteinGerms.Cards
end
