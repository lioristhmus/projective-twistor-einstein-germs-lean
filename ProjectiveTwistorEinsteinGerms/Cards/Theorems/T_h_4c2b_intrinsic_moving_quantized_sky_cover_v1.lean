module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_recenter_retained_source_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The retained contact arrow and its fixed quantized cells cover the actual
patch-aligned skies on one neighbourhood of the retained centre. The comparison
uses the original chart coordinates and the same cell quantizer at each
point. The inverse phase transports the entire nonzero radial fibre. -/
def T_h_4c2b_intrinsic_moving_quantized_sky_cover_v1 : Prop :=
  (∀ {ι : Type} {Lam : ℂ} (O : IndependentOperatorTuple ι),
    IsIndependentOperatorObjectV2 Lam O → ∀ᶠ x in 𝓝 (0 : MPt), h4HasLocalSkyModuleDataV1 O x) ∧
  ∀ {Lam : ℂ} {ι κ α β : Type} {O1 : IndependentOperatorTuple ι}
    {O2 : IndependentOperatorTuple κ} {rho : ℝ} {E : Point → Matrix Index Index ℂ}
    {phi psi : Point → Point} {h : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (x₀ : MPt) (ref1 : α → ι) (ref2 : β → κ) (V1 : α → Set P9Pt) (V2 : β → Set P9Pt)
    (k : α → β → F1ZSym → F1ZSym),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h A →
    ContinuousAt h.base x₀ →
    (∀ᶠ x in 𝓝 x₀,
      h4c2c_affineSkyMapAt (opToCalibratedAffine O1) (opToCalibratedAffine O2) h x) →
    h4HasLocalSkyModuleDataV1 O1 x₀ → h4HasLocalSkyModuleDataV1 O2 (h.base x₀) →
    (∀ a, IsOpen (V1 a)) → (∀ b, IsOpen (V2 b)) →
    h4c2c_chartsCoverSky O1 x₀ ref1 (fun a => V1 a ∩ h.Vsrc (ref1 a)) →
    h4c2c_chartsCoverSky O2 (h.base x₀) ref2 (fun b => V2 b ∩ h.Vtgt (ref2 b)) →
    (∀ a b, f1IsSheafLocalOpMap (O1.UOp (ref1 a))
      (h4c2c_cellPhase O1 O2 h (ref1 a) (ref2 b) (V1 a) (V2 b)) (k a b)
      (opCompPhaseMap O1 h (ref1 a) (ref2 b))) →
    ∃ W ∈ 𝓝 x₀, IsOpen W ∧ ∀ x ∈ W,
      OpIsLocallyStandardModuleAtV2 O1 x ∧ OpIsLocallyStandardModuleAtV2 O2 (h.base x) ∧
      ∀ a' b' w, ∃ (a : α) (b : β) (q q' : ℂ × ℂ),
        let i := ref1 a
        let j := ref2 b
        let σ := O1.modPatch i
        let τ := O2.modPatch j
        let P := O1.Q x σ.1 σ.2 q
        let P' := O2.Q (h.base x) τ.1 τ.2 q'
        let y := atlasCoord O1.phiY P i
        let y' := atlasCoord O2.phiY P' j
        let C := h4c2c_cellPhase O1 O2 h i j (V1 a) (V2 b)
        P1P1Same a' b' w τ.1 τ.2 q' ∧
        AtlasInChart O1.OY P i ∧ AtlasInChart O2.OY P' j ∧
        y ∈ V1 a ∧ y' ∈ V2 b ∧
        y ∈ h.Vsrc i ∧ y' ∈ h.Vtgt j ∧
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f P P' ∧
        AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv P' P ∧
        atlasCoord O2.phiY (h.f (i, y)) j = y' ∧
        atlasCoord O1.phiY (h.fInv (j, y')) i = y ∧ h.unit i j y ≠ 0 ∧
        f1IsSheafLocalOpMap (O1.UOp i) C (k a b) (opCompPhaseMap O1 h i j) ∧
        ∀ t : ℂ, t ≠ 0 →
          f1ContactToPhase y' t ∈ C ∧
          opCompPhaseMap O1 h i j (f1ContactToPhase y' t) =
            f1ContactToPhase y (h.unit i j y * t) ∧
          (q, t) ∈ h4ModSrcAtV1 O1 O2 h x i j ∧
          (q', t) ∈ h4ModTgtAtV1 O1 O2 h x i j

end ProjectiveTwistorEinsteinGerms.Cards

end
