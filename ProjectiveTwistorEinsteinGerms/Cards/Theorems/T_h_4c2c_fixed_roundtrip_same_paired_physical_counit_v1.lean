module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_operator_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Both fixed-mark counits use the same two finite refinements of the two
original objects. Each comparison with the canonical identity representative
uses the actual quantized composite, its descent units, and the composite of
the same originally rooted module maps on every designated pair. -/
def T_h_4c2c_fixed_roundtrip_same_paired_physical_counit_v1 : Prop :=
  ∀ {Lam : ℂ} {m n : ℕ} {α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple (Fin m)} {I : IndependentOperatorTuple (Fin n)}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom (Fin m) (Fin n)} {g : CalibratedAffineHom (Fin n) (Fin m)}
    {k : Fin m → Fin n → F1ZSym → F1ZSym} {l : Fin n → Fin m → F1ZSym → F1ZSym},
    ∀ (T : Fin m → Fin m → Fin n → Fin n → F1ZSym) (G : Fin n → Fin n → Fin m → Fin m → F1ZSym),
    let C := opToCalibratedAffine O
    let D := opToCalibratedAffine I
    IsIndependentOperatorObjectV2 Lam O → IsIndependentOperatorObjectV2 Lam I →
    h4c2cIsQuantizedOperatorArrow O I rho E phi psi h 1 k →
    h4c2cIsQuantizedOperatorArrow I O rho E phi psi g 1 l →
    h4c2cHasOperatorOverlapUnits O I h k T → h4c2cHasOperatorOverlapUnits I O g l G →
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    CalibratedAffineComparisonGermEq C C (h4CompAffHom D h g) (idCalibratedAffineHom C) →
    CalibratedAffineComparisonGermEq D D (h4CompAffHom C g h) (idCalibratedAffineHom D) →
    ∀ (h0 : h.base 0 = 0) (g0 : g.base 0 = 0)
      {rs : MPt → Fin m → H3ModQ → Prop} {rt : MPt → Fin n → H3ModQ → Prop}
      (NO : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) rs)
      (NI : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => (0 : MPt)) rt),
    let NI' : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => I) (fun _ => h.base 0) rt := h0.symm ▸ NI
    let NO' : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => g.base 0) rs := g0.symm ▸ NO
    h4RootSliceStandardAtV1 NO → h4RootSliceStandardAtV1 NI →
    ∀ (hTo : h4HasSliceGluedModuleMapsV1 O I h k T NO NI') (hFrom : h4HasSliceGluedModuleMapsV1 I O g l G NI NO'),
    let F := Classical.choose (Classical.choose_spec hTo)
    let H := Classical.choose (Classical.choose_spec hFrom)
    ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p)) (outer : Fin p → Fin m) (mid : Fin p → Fin n),
      IsOpFiniteRefinementV2 O R outer ∧ IsOpFiniteRefinementV2 I S mid ∧
      IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
      ∃ (W₀ : Fin m → Set P9Pt) (Z₀ : Fin n → Set P9Pt),
        IsAtlasNbhd C.U C.O C.phi W₀ {q | ∃ a b z, q = C.Q 0 a b z} ∧
        IsAtlasNbhd D.U D.O D.phi Z₀ {q | ∃ a b z, q = D.Q 0 a b z} ∧
      ∃ (P Q : Fin m → Fin n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
        (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
        let eR := idCalibratedAffineHom (opToCalibratedAffine R)
        let eS := idCalibratedAffineHom (opToCalibratedAffine S)
        let KR := fun a b q => l (mid b) (outer b) (k (outer a) (mid b) q)
        let KS := fun a b q => k (outer b) (mid b) (l (mid a) (outer b) q)
        let MR := fun a b v => H (mid b) (outer b) (F (outer a) (mid b) v)
        let MS := fun a b v => F (outer b) (mid b) (H (mid a) (outer b) v)
        let cR : OpPhysicalComparison (Fin p) (Fin p) := ⟨eR,1,KR,TR,MR⟩
        let cS : OpPhysicalComparison (Fin p) (Fin p) := ⟨eS,1,KS,TS,MS⟩
        (∀ b c, h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 O I h g W₀ b c ∩
            opCompPhaseMap I g c b ⁻¹' h4RoundtripPhaseSideV1 I O g h Z₀ c b) (l c b ∘ k b c) (P b c) ∧
          h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 I O g h Z₀ c b ∩
            opCompPhaseMap O h b c ⁻¹' h4RoundtripPhaseSideV1 O I h g W₀ b c) (k b c ∘ l c b) (Q b c)) ∧
        h4c2cIsQuantizedOperatorArrow R R rho E phi psi eR 1 KR ∧
        h4c2cIsQuantizedOperatorArrow S S rho E phi psi eS 1 KS ∧
        h4c2cHasOperatorOverlapUnits R R eR KR TR ∧ h4c2cHasOperatorOverlapUnits S S eS KS TS ∧
        IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧
        IsOpPhysicalComparisonV2 S S rho E phi psi (h4IdOpComparison S 1) ∧
        IsOpPhysicalComparisonV2 R R rho E phi psi cR ∧
        IsOpPhysicalComparisonV2 S S rho E phi psi cS ∧
        OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
        OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
        (∀ a b, UR a b = f1ZProd 0 0
          (l (mid b) (outer b) (f1ZProd 0 0 (f1ZAdjoint 0 (I.COp (mid b) (mid b) (mid b)))
            (f1ZAdjoint 0 (T (outer b) (outer a) (mid b) (mid b))))) (P (outer b) (mid b))) ∧
        ∀ a b, US a b = f1ZProd 0 0
          (k (outer b) (mid b) (f1ZProd 0 0 (f1ZAdjoint 0 (O.COp (outer b) (outer b) (outer b)))
            (f1ZAdjoint 0 (G (mid b) (mid a) (outer b) (outer b))))) (Q (outer b) (mid b))

end ProjectiveTwistorEinsteinGerms.Cards

end
