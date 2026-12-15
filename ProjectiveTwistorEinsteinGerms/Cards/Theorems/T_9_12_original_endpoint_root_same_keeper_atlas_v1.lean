module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Two presentations of the same original root, identified with the
same keep predicate and the same actual atlas, are the same datum.
The proof fields do not allow a different choice of the β entry. -/
def T_9_12_original_endpoint_root_same_keeper_atlas_v1 : Prop :=
  ∀ {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι} {x : MPt}
    (R₁ R₂ : H4OriginalRootAtEndpointV1 (α := α) O x)
    {keep : MPt → ι → H3ModQ → Prop}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) keep),
    (∃ h : R₁.keep = keep, h ▸ R₁.atlas = A) →
    (∃ h : R₂.keep = keep, h ▸ R₂.atlas = A) →
    R₁ = R₂

end ProjectiveTwistorEinsteinGerms.Cards
end
