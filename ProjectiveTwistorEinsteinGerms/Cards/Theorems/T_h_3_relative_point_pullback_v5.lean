module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Return a generated presentation to the original point coordinates.
The given forward and backward atlas maps are used over the identity.
At each point all the module fields, including the frame, are those of
the same target at its image. The entire marked restriction is unchanged. -/
def T_h_3_relative_point_pullback_v5 : Prop :=
  ∀ {ι κ : Type} [Fintype κ] (Lam : ℂ)
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι) (F : MPt → MPt),
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    IsCalibratedAffineObject Lam C → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    h.base =ᶠ[𝓝 (0 : MPt)] F → (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id →
    let Y := h4ReindexPointV1 O2 F
    let D' := opToCalibratedAffine Y
    let h' := {h with base := id}
    let g' := {g with base := id}
    IsIndependentOperatorObjectV2 Lam Y ∧
    IsCalibratedAffineComparison C D' h' ∧ IsCalibratedAffineComparison D' C g' ∧
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D' h' g') (idCalibratedAffineHom C) ∧
    CalibratedAffineComparisonGermEq D' D' (h4CompAffHom C g' h') (idCalibratedAffineHom D') ∧
    h4ReindexPointV1 Y (fun _ => 0) = h4ReindexPointV1 O2 (fun _ => 0) ∧
    (∀ x, h4ReindexPointV1 Y (fun _ => x) = h4ReindexPointV1 O2 (fun _ => F x)) ∧
    ∀ x, Y.Q x = O2.Q (F x) ∧ Y.tau x = O2.tau (F x) ∧
      Y.modDom x = O2.modDom (F x) ∧ Y.modAct x = O2.modAct (F x) ∧
      Y.tauMod x = O2.tauMod (F x) ∧
      (∀ i j, Y.rootTrans i j x = O2.rootTrans i j (F x) ∧
        Y.rootSquareId i j x = O2.rootSquareId i j (F x) ∧
        Y.baseCanonFactor i j x = O2.baseCanonFactor i j (F x) ∧
        Y.totalCanonCocycle i j x = O2.totalCanonCocycle i j (F x)) ∧
      Y.coneLocSys x = O2.coneLocSys (F x) ∧ Y.coneFrame x = O2.coneFrame (F x) ∧
      Y.skyFrame x = O2.skyFrame (F x) ∧
      (OpIsLocallyStandardModuleAtV2 Y x ↔ OpIsLocallyStandardModuleAtV2 O2 (F x))

end ProjectiveTwistorEinsteinGerms.Cards
end
