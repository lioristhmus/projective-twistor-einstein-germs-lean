module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- The local geometric and module inputs of the existing physical
intertwiner constructor can be read at a retained source point in translated
point coordinates. The intrinsic operator phase map and actual chart
operator domains are identical. -/
def T_h_4c2b_recenter_retained_source_v1 : Prop :=
  ∀ {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (x : MPt),
    let R := h4RecenterPointV1 O1 x
    let g := h4RecenterArrowSourceV1 h x
    (OpIsLocallyStandardModuleAtV2 R 0 ↔ OpIsLocallyStandardModuleAtV2 O1 x) ∧
    (IsSkyAt R.OY R.phiY R.alphaY R.cY R.Q 0 ↔ IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q x) ∧
    R.Q 0 = O1.Q x ∧ R.modDom 0 = O1.modDom x ∧ R.modAct 0 = O1.modAct x ∧
    R.tauMod 0 = O1.tauMod x ∧ R.skyFrame 0 = O1.skyFrame x ∧
    R.coneLocSys 0 = O1.coneLocSys x ∧ R.coneFrame 0 = O1.coneFrame x ∧
    g.base 0 = h.base x ∧
    ∀ i j, opCompPhaseMap R g i j = opCompPhaseMap O1 h i j ∧
      opCompDtgt R O2 g i j = opCompDtgt O1 O2 h i j ∧
      opCompModDsrcV2 R O2 g i j = h4ModSrcAtV1 O1 O2 h x i j ∧
      opCompModDtgtV2 R O2 g i j = h4ModTgtAtV1 O1 O2 h x i j

end ProjectiveTwistorEinsteinGerms.Cards

end
