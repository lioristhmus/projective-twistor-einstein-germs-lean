module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_slice_designated_root_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_operator_overlap_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_fixed_roundtrip_inner_units_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_same_root_slice_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- From the two arbitrary independently admitted operator objects and their
original calibrated root atlases restricted at the marked sky, retain both original finite restrictions,
the actual lifted opposite arrows, and the same pair of further finite
contact refinements. Both resulting concrete operator/module composites are
physical and carry their normalized counits to the canonical identities. -/
def T_h_4c2c_fixed_mark_original_sliced_physical_counit_v2 : Prop :=
  ∀ (Lam : ℂ) (ι κ α β : Type) [Fintype α] [Fintype β]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι),
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    0 < rho → psi 0 = 0 → phi 0 = 0 → E 0 = 1 →
    HasFDerivAt phi (ContinuousLinearMap.id ℂ Point) 0 →
    let C := opToCalibratedAffine O1
    let D := opToCalibratedAffine O2
    IsCalibratedAffineComparison C D h → IsCalibratedAffineComparison D C g →
    (g.base ∘ h.base) =ᶠ[𝓝 (0 : MPt)] id →
    (h.base ∘ g.base) =ᶠ[𝓝 (0 : MPt)] id →
    ∀ (x_s x_t : MPt → MPt) {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) x_s rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) x_t rt),
    x_s 0 = 0 → x_t 0 = 0 →
    (∀ a, 0 ∈ Cs.X a → ∀ W, IsOpen W → W ⊆ Cs.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (Cs.standard a 0 v)) ∧
      (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (Cs.standard a 0 (opModSmul b v))
          (opModSmul b (Cs.standard a 0 v)))) →
    (∀ a, 0 ∈ Ct.X a → ∀ W, IsOpen W → W ⊆ Ct.V a →
      (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModIsAnalytic 0 (h1SymbolCone W) (Ct.standard a 0 v)) ∧
      (∀ b v, opModIsAnalytic 0 (h1SymbolCone W) v →
        opModEqOn (h1SymbolCone W) (Ct.standard a 0 (opModSmul b v))
          (opModSmul b (Ct.standard a 0 v)))) →
    (∀ i (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O1.modDom 0 i → rs 0 i ![q.1,q.2]) →
    (∀ j (q : ℂ × ℂ), (q,(1 : ℂ)) ∈ O2.modDom 0 j → rt 0 j ![q.1,q.2]) →
    Cs.flat 0 ((false,false),false) f1CalibratedConePt = O1.coneFrame 0 →
    Ct.flat 0 ((false,false),false) f1CalibratedConePt = O2.coneFrame 0 →
    ∃ (m n : ℕ) (ref1 : Fin m → ι) (ref2 : Fin n → κ)
      (U1 : Fin m → Set P9Pt) (U2 : Fin n → Set P9Pt)
      (R1 : H4C2cChosenRefinement Lam O1 ref1 U1) (R2 : H4C2cChosenRefinement Lam O2 ref2 U2)
      (hTo : CalibratedAffineHom (Fin m) (Fin n)) (hFrom : CalibratedAffineHom (Fin n) (Fin m))
      (kTo : Fin m → Fin n → F1ZSym → F1ZSym) (kFrom : Fin n → Fin m → F1ZSym → F1ZSym)
      (TTo : Fin m → Fin m → Fin n → Fin n → F1ZSym)
      (TFrom : Fin n → Fin n → Fin m → Fin m → F1ZSym),
      let C' := opToCalibratedAffine R1.object
      let D' := opToCalibratedAffine R2.object
      IsOpFiniteRefinementV2 O1 R1.object ref1 ∧ IsOpFiniteRefinementV2 O2 R2.object ref2 ∧
      h4c2cIsQuantizedOperatorArrow R1.object R2.object rho E phi psi hTo 1 kTo ∧
      h4c2cIsQuantizedOperatorArrow R2.object R1.object rho E phi psi hFrom 1 kFrom ∧
      h4c2cHasOperatorOverlapUnits R1.object R2.object hTo kTo TTo ∧
      h4c2cHasOperatorOverlapUnits R2.object R1.object hFrom kFrom TFrom ∧
      hTo.base = h.base ∧ hFrom.base = g.base ∧
      CalibratedAffinePhysicalArrowGermEq C' D' (hTo, 1)
        (h4CompAffHom D (h4CompAffHom C R1.fromHom h) R2.toHom, 1) ∧
      CalibratedAffinePhysicalArrowGermEq D' C' (hFrom, 1)
        (h4CompAffHom C (h4CompAffHom D R2.fromHom g) R1.toHom, 1) ∧
      CalibratedAffineComparisonGermEq C' C'
        (h4CompAffHom D' hTo hFrom) (idCalibratedAffineHom C') ∧
      CalibratedAffineComparisonGermEq D' D'
        (h4CompAffHom C' hFrom hTo) (idCalibratedAffineHom D') ∧
      ∃ (hTo0 : hTo.base 0 = 0) (hFrom0 : hFrom.base 0 = 0)
        (α' β' : Type) (fa : Fintype α') (fb : Fintype β'),
        letI := fa
        letI := fb
        let retain1 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R1.object.modDom 0 a
        let retain2 := fun (_ : MPt) a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R2.object.modDom 0 a
        ∃ (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => (0 : MPt)) retain1)
          (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => (0 : MPt)) retain2)
          (old1 : α' → α) (old2 : β' → β),
          let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β') (fun _ => R2.object) (fun _ => hTo.base 0) retain2 :=
            hTo0.symm ▸ N2
          let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α') (fun _ => R1.object) (fun _ => hFrom.base 0) retain1 :=
            hFrom0.symm ▸ N1
          (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
          (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
          (∀ a s q, (N1.line a).frame.line (s,q) = (Cs.line (old1 a)).frame.line (0,q)) ∧
          (∀ a s q, (N2.line a).frame.line (s,q) = (Ct.line (old2 a)).frame.line (0,q)) ∧
          (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
          h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
          h4RootSliceStandardAtV1 N1 ∧ h4RootSliceStandardAtV1 N2 ∧
          IsCalibratedAffineComparison C' D' hTo ∧ IsCalibratedAffineComparison D' C' hFrom ∧
          ∃ (hMTo : h4HasSliceGluedModuleMapsV1 R1.object R2.object hTo kTo TTo N1 Cto)
            (hMFrom : h4HasSliceGluedModuleMapsV1 R2.object R1.object hFrom kFrom TFrom N2 Cfrom),
          let F := Classical.choose (Classical.choose_spec hMTo)
          let H := Classical.choose (Classical.choose_spec hMFrom)
          ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p)) (outer : Fin p → Fin m) (mid : Fin p → Fin n),
            IsOpFiniteRefinementV2 R1.object R outer ∧ IsOpFiniteRefinementV2 R2.object S mid ∧
            IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
            ∃ (W : Fin m → Set P9Pt) (Z : Fin n → Set P9Pt),
              IsAtlasNbhd C'.U C'.O C'.phi W {q | ∃ a b z, q = C'.Q 0 a b z} ∧
              IsAtlasNbhd D'.U D'.O D'.phi Z {q | ∃ a b z, q = D'.Q 0 a b z} ∧
            ∃ (P Q : Fin m → Fin n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
              (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
              let eR := idCalibratedAffineHom (opToCalibratedAffine R)
              let eS := idCalibratedAffineHom (opToCalibratedAffine S)
              let KR := fun a b q => kFrom (mid b) (outer b) (kTo (outer a) (mid b) q)
              let KS := fun a b q => kTo (outer b) (mid b) (kFrom (mid a) (outer b) q)
              let MR := fun a b v => H (mid b) (outer b) (F (outer a) (mid b) v)
              let MS := fun a b v => F (outer b) (mid b) (H (mid a) (outer b) v)
              let cR : OpPhysicalComparison (Fin p) (Fin p) := ⟨eR,1,KR,TR,MR⟩
              let cS : OpPhysicalComparison (Fin p) (Fin p) := ⟨eS,1,KS,TS,MS⟩
              (∀ b c, h4IsRoundtripUnitOnV1
                (h4RoundtripPhaseSideV1 R1.object R2.object hTo hFrom W b c ∩
                  opCompPhaseMap R2.object hFrom c b ⁻¹' h4RoundtripPhaseSideV1 R2.object R1.object hFrom hTo Z c b)
                (kFrom c b ∘ kTo b c) (P b c) ∧
                h4IsRoundtripUnitOnV1
                (h4RoundtripPhaseSideV1 R2.object R1.object hFrom hTo Z c b ∩
                  opCompPhaseMap R1.object hTo b c ⁻¹' h4RoundtripPhaseSideV1 R1.object R2.object hTo hFrom W b c)
                (kTo b c ∘ kFrom c b) (Q b c)) ∧
              IsOpPhysicalComparisonV2 R R rho E phi psi (h4IdOpComparison R 1) ∧
              IsOpPhysicalComparisonV2 S S rho E phi psi (h4IdOpComparison S 1) ∧
              IsOpPhysicalComparisonV2 R R rho E phi psi cR ∧ IsOpPhysicalComparisonV2 S S rho E phi psi cS ∧
              OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
              OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
              (∀ a b, UR a b = f1ZProd 0 0
                (kFrom (mid b) (outer b) (f1ZProd 0 0 (f1ZAdjoint 0 (R2.object.COp (mid b) (mid b) (mid b)))
                  (f1ZAdjoint 0 (TTo (outer b) (outer a) (mid b) (mid b))))) (P (outer b) (mid b))) ∧
              ∀ a b, US a b = f1ZProd 0 0
                (kTo (outer b) (mid b) (f1ZProd 0 0 (f1ZAdjoint 0 (R1.object.COp (outer b) (outer b) (outer b)))
                  (f1ZAdjoint 0 (TFrom (mid b) (mid a) (outer b) (outer b))))) (Q (outer b) (mid b))

end ProjectiveTwistorEinsteinGerms.Cards

end
