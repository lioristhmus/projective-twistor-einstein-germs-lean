module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# S4 Helper H3c1a: Refinement-Pullback Transfer of `IsIndependentOperatorObjectV2`
and Open Moving Leg Neighborhood (`T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`) providing
the two moving-neighborhood foundations needed by both `J6eTransportSquare` (Clause 1b) and
`J6ePastedCompositeSquare` (Clause 3a):

1. **Object reindexing neighborhood (`W_re`) with refinement-pullback transfer**:
   for any `IsIndependentOperatorObjectV2 Λ O`, an open `W_re ∋ 0` on which `O` has local sky
   module data and moving affine clock, and such that for any analytic `F : MPt → MPt` with
   `F 0 ∈ W_re` and `IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine O))`,
   BOTH `h4ReindexPointV1 O F` AND `h4ReindexPointV1 O' F` (for ANY finite refinement `O'` of `O`
   with `h4HasLocalSkyModuleDataV1 O' (F 0)` and `h4IsOpRefinementNear O O' ref (F 0)`) are
   admitted `IsIndependentOperatorObjectV2 Λ` objects with `h4HasLocalSkyModuleDataV1 ... 0`.
2. **Open moving leg neighborhood (`W_L`, `hF_L`)**:
   for any valid `L : J6eFixedMarkLegData Λ O₁ O₂` (with `h.base = id`), an open `W_L ∋ 0`
   on which `L.srcObj` and `L.tgtObj` retain local sky module data, refinement-nearness,
   moving affine clock, open sky covers by `L.cTo.affHom.Vsrc`/`Vtgt`, `h4c2c_affineSkyMapAt`,
   whole-parameter cone local-system isomorphism `hF_L`, and full `W_re` reindexing admission
   for `L.srcObj` and its refinements.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3c1a: refinement-pullback transfer of `IsCalibratedAffineObject` /
`IsIndependentOperatorObjectV2` on an open neighborhood `W_re ∋ 0`, and full moving open
neighborhood `(W_L, hF_L)` for any valid `J6eFixedMarkLegData`. -/
def T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1 : Prop :=
  -- (1) Object-level reindexing neighborhood with refinement-pullback transfer.
  (∀ {Λ : ℂ} {ι : Type} (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Λ O →
      ∃ W_re : Set MPt,
        IsOpen W_re ∧ (0 : MPt) ∈ W_re ∧
        (∀ x ∈ W_re, h4HasLocalSkyModuleDataV1 O x ∧ h4MovingAffineClockAtV1 O x) ∧
        (∀ (F : MPt → MPt),
          AnalyticAt ℂ F 0 → F 0 ∈ W_re →
          IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine O)) →
          IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O F) ∧
          h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O F) 0) ∧
        (∀ {κ : Type} [Fintype κ] (O' : IndependentOperatorTuple κ) (ref : κ → ι) (F : MPt → MPt),
          IsIndependentOperatorObjectV2 Λ O' →
          IsOpFiniteRefinementV2 O O' ref →
          AnalyticAt ℂ F 0 → F 0 ∈ W_re →
          IsCalibratedAffineObject Λ (calibratedAffineBasePullback F (opToCalibratedAffine O)) →
          h4HasLocalSkyModuleDataV1 O' (F 0) →
          h4IsOpRefinementNear O O' ref (F 0) →
          IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 O' F) ∧
          h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O' F) 0)) ∧
  -- (2) Open moving leg neighborhood `(W_L, hF_L)` for any valid `J6eFixedMarkLegData`.
  (∀ {Λ : ℂ} {ι₁ ι₂ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
      {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
      {h : CalibratedAffineHom ι₁ ι₂} {g : CalibratedAffineHom ι₂ ι₁}
      {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0}
      {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂ 0}
      (L : J6eFixedMarkLegData Λ O₁ O₂),
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      h.base = id →
      IsValidJ6eFixedMarkLegData Λ O₁ O₂ h g oldS oldT L →
      ∃ (W_L : Set MPt) (hF_L : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
        IsOpen W_L ∧ (0 : MPt) ∈ W_L ∧
        (∀ x ∈ W_L,
          h4HasLocalSkyModuleDataV1 L.srcObj x ∧
          h4IsOpRefinementNear O₁ L.srcObj L.srcRef x ∧
          h4HasLocalSkyModuleDataV1 L.tgtObj x ∧
          h4IsOpRefinementNear O₂ L.tgtObj L.tgtRef x ∧
          h4MovingAffineClockAtV1 L.tgtObj x ∧
          h4c2c_chartsCoverSky L.srcObj x id L.cTo.affHom.Vsrc ∧
          IsAtlasNbhd L.srcObj.UY L.srcObj.OY L.srcObj.phiY L.cTo.affHom.Vsrc
            {p | ∃ a b z, p = L.srcObj.Q x a b z} ∧
          h4c2c_chartsCoverSky L.tgtObj x id L.cTo.affHom.Vtgt ∧
          IsAtlasNbhd L.tgtObj.UY L.tgtObj.OY L.tgtObj.phiY L.cTo.affHom.Vtgt
            {p | ∃ a b z, p = L.tgtObj.Q x a b z} ∧
          h4c2c_affineSkyMapAt (opToCalibratedAffine L.srcObj)
            (opToCalibratedAffine L.tgtObj) L.cTo.affHom x ∧
          L.srcObj.coneFrame x ≠ 0 ∧ L.tgtObj.coneFrame x ≠ 0 ∧
          f1IsConeLocalSystemIso (L.tgtObj.coneLocSys x) (L.srcObj.coneLocSys x) (hF_L x) ∧
          hF_L x ((false, false), false) f1CalibratedConePt * L.srcObj.coneFrame x =
            L.tgtObj.coneFrame x) ∧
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
          h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 Q' F) 0))

end ProjectiveTwistorEinsteinGerms.Cards

end
