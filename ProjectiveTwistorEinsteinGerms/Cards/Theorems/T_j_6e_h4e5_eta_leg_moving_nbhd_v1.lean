module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H4e5: open moving neighbourhood `(W_L, hF_L)` for any valid
`J6eFixedMarkLegData` whose comparison base `h.base` need not be the identity (the `η`-version of
Clause (2) of `T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1`). Source-side data are read at `x`,
target-side data at `y = L.cTo.affHom.base x`. -/
def T_j_6e_h4e5_eta_leg_moving_nbhd_v1 : Prop :=
  ∀ {Λ : ℂ} {ι₁ ι₂ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
      {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
      {h : CalibratedAffineHom ι₁ ι₂} {g : CalibratedAffineHom ι₂ ι₁}
      {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0}
      {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂ 0}
      (L : J6eFixedMarkLegData Λ O₁ O₂),
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      IsValidJ6eFixedMarkLegData Λ O₁ O₂ h g oldS oldT L →
      ∃ (W_L : Set MPt) (hF_L : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
        IsOpen W_L ∧ (0 : MPt) ∈ W_L ∧
        (∀ x ∈ W_L,
          let y := L.cTo.affHom.base x
          h4HasLocalSkyModuleDataV1 L.srcObj x ∧
          h4MovingAffineClockAtV1 L.srcObj x ∧
          h4IsOpRefinementNear O₁ L.srcObj L.srcRef x ∧
          h4HasLocalSkyModuleDataV1 L.tgtObj y ∧
          h4IsOpRefinementNear O₂ L.tgtObj L.tgtRef y ∧
          h4MovingAffineClockAtV1 L.tgtObj y ∧
          h4c2c_chartsCoverSky L.srcObj x id L.cTo.affHom.Vsrc ∧
          IsAtlasNbhd L.srcObj.UY L.srcObj.OY L.srcObj.phiY L.cTo.affHom.Vsrc
            {p | ∃ a b z, p = L.srcObj.Q x a b z} ∧
          h4c2c_chartsCoverSky L.tgtObj y id L.cTo.affHom.Vtgt ∧
          IsAtlasNbhd L.tgtObj.UY L.tgtObj.OY L.tgtObj.phiY L.cTo.affHom.Vtgt
            {p | ∃ a b z, p = L.tgtObj.Q y a b z} ∧
          h4c2c_affineSkyMapAt (opToCalibratedAffine L.srcObj)
            (opToCalibratedAffine L.tgtObj) L.cTo.affHom x ∧
          L.srcObj.coneFrame x ≠ 0 ∧ L.tgtObj.coneFrame y ≠ 0 ∧
          f1IsConeLocalSystemIso (L.tgtObj.coneLocSys y) (L.srcObj.coneLocSys x) (hF_L x) ∧
          hF_L x ((false, false), false) f1CalibratedConePt * L.srcObj.coneFrame x =
            L.tgtObj.coneFrame y) ∧
        (∀ (F : MPt → MPt),
          AnalyticAt ℂ F 0 → F 0 ∈ W_L →
          IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine L.srcObj)) →
          IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 L.srcObj F) ∧
          h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 L.srcObj F) 0) ∧
        (∀ {κ : Type} [Fintype κ] (Q' : IndependentOperatorTuple κ) (r2 : κ → Fin L.m) (F : MPt → MPt),
          IsIndependentOperatorObjectV2 Λ Q' →
          IsOpFiniteRefinementV2 L.srcObj Q' r2 →
          AnalyticAt ℂ F 0 → F 0 ∈ W_L →
          IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine L.srcObj)) →
          h4HasLocalSkyModuleDataV1 Q' (F 0) →
          h4IsOpRefinementNear L.srcObj Q' r2 (F 0) →
          IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 Q' F) ∧
          h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 Q' F) 0)

end ProjectiveTwistorEinsteinGerms.Cards

end
