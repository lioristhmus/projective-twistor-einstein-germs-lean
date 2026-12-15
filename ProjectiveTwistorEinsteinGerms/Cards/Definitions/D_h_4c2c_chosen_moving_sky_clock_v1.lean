module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- The actual affine clock on the overlaps of one physical sky. -/
def h4MovingAffineClockAtV1 {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) : Prop :=
  ∀ (a b : Bool) (z : ℂ × ℂ) (i j : ι),
    AtlasInChart O.OY (O.Q x a b z) i → AtlasInChart O.OY (O.Q x a b z) j →
    let y := atlasCoord O.phiY (O.Q x a b z) i
    O.tau x a b z j = (O.cY i j y)⁻¹ * O.tau x a b z i + O.u1Shift i j y

/-- On the same restricted presentation, transport the actual moving sky,
clock, phase and local module data using the retained physical domains. -/
def h4ChosenMovingSkyClockV1 {Lam : ℂ} {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {ref : α → ι} {U : α → Set P9Pt}
    (R : H4C2cChosenRefinement Lam O ref U) : Prop :=
  (∀ x, R.object.coneFrame x = O.coneFrame x ∧ R.object.coneLocSys x = O.coneLocSys x) ∧
  ∀ x, h4HasLocalSkyModuleDataV1 O x → (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O u) →
    h4c2c_chartsCoverSky O x ref U →
    h4HasLocalSkyModuleDataV1 R.object x ∧ h4IsOpRefinementNear O R.object ref x ∧
    (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 R.object u) ∧
    (∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i →
      atlasCoord O.phiY (O.Q x a b z) i ∈ R.toHom.Vsrc i) ∧
    (∀ᶠ u in 𝓝 x,
      h4c2c_affineSkyMapAt (opToCalibratedAffine O) (opToCalibratedAffine R.object) R.toHom u)

end ProjectiveTwistorEinsteinGerms.Cards

end
