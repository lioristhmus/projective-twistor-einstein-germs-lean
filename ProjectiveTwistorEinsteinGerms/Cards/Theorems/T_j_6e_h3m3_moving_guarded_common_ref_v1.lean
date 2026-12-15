module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H3m3: Moving Guarded Common-Refinement Comparator
(`T_j_6e_h3m3_moving_guarded_common_ref_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) upgrading `T_h_4c2c_common_refinement_and_arrow_lift_v1` Clause (1)
at arbitrary moving `(rho, E, phi, psi, x2)` with:
- `h4IsOpRefinementNear O2_A O2_C p2A x2`,
- exact target phase-domain inclusion `opCompDtgt O1_C O2_C c1_C.affHom a b ⊆ opCompDtgt O1_A O2_A c1.affHom (p1A a) (p2A b)`,
- full chart-change guard `j6eChartChangeDomainGuard` and exact `j6eChartChangeTOp` for `c2_C`,
- direct `Fin`-indexed `j6eRefRootSliceAnchoredTo` root atlases `(Cs_C, Ct_C)`,
- strengthened shadow 2-isomorphism `j6eUniqueCompIsoWithShadow O1_C O2_C c1_C c2_C`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3m3: moving guarded common-refinement comparator (with `opCompDtgt ⊆`,
`j6eChartChangeDomainGuard`, `j6eChartChangeTOp`, `h4IsOpRefinementNear`, `Fin`-indexed
anchored roots, and `j6eUniqueCompIsoWithShadow`). -/
def T_j_6e_h3m3_moving_guarded_common_ref_v1 : Prop :=
  ∀ (Lam : ℂ) {ι κ α₀ β₀ γ₁ δ₁ γ₂ δ₂ : Type}
      [Fintype α₀] [Fintype β₀] [Fintype γ₁] [Fintype δ₁] [Fintype γ₂] [Fintype δ₂]
      {mA nA mB nB : ℕ}
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (O1_A : IndependentOperatorTuple (Fin mA)) (O2_A : IndependentOperatorTuple (Fin nA))
      (O1_B : IndependentOperatorTuple (Fin mB)) (O2_B : IndependentOperatorTuple (Fin nB))
      (r1A : Fin mA → ι) (r2A : Fin nA → κ) (r1B : Fin mB → ι) (r2B : Fin nB → κ)
      (h_from1A : CalibratedAffineHom (Fin mA) ι) (h_to2A : CalibratedAffineHom κ (Fin nA))
      (h_from1B : CalibratedAffineHom (Fin mB) ι) (h_to2B : CalibratedAffineHom κ (Fin nB))
      (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
      (h1_O h2_O : CalibratedAffineHom ι κ)
      (c1 : OpPhysicalComparison (Fin mA) (Fin nA)) (c2 : OpPhysicalComparison (Fin mB) (Fin nB))
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (h1_O.base 0))
      {asrc : MPt → Fin mA → H3ModQ → Prop} {atgt : MPt → Fin nA → H3ModQ → Prop}
      {bsrc : MPt → Fin mB → H3ModQ → Prop} {btgt : MPt → Fin nB → H3ModQ → Prop}
      (A1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1_A) (fun _ => (0 : MPt)) asrc)
      (A2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A) (fun _ => c1.affHom.base 0) atgt)
      (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc)
      (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt)
      (hc10 : c1.affHom.base 0 = h1_O.base 0) (hc20 : c2.affHom.base 0 = h1_O.base 0),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      let x2 := h1_O.base 0
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1_A → IsIndependentOperatorObjectV2 Lam O2_A →
      IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O2_B →
      h4HasLocalSkyModuleDataV1 O2 x2 →
      (∀ᶠ u in 𝓝 x2, h4MovingAffineClockAtV1 O2 u) →
      IsOpFiniteRefinementV2 O1 O1_A r1A → IsOpFiniteRefinementV2 O2 O2_A r2A →
      IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O2 O2_B r2B →
      h4HasLocalSkyModuleDataV1 O2_A x2 → h4HasLocalSkyModuleDataV1 O2_B x2 →
      h4IsOpRefinementNear O2 O2_A r2A x2 → h4IsOpRefinementNear O2 O2_B r2B x2 →
      h_from1A.base = id → h_from1A.Vsrc = O1_A.UY → h_from1A.f = (fun p => (r1A p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1_A) C1 h_from1A →
      h_to2A.base = id → h_to2A.Vtgt = O2_A.UY → h_to2A.fInv = (fun p => (r2A p.1, p.2)) →
      IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_A) h_to2A →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
        atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2A.Vsrc j) →
      h_from1B.base = id → h_from1B.Vsrc = O1_B.UY → h_from1B.f = (fun p => (r1B p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1_B) C1 h_from1B →
      h_to2B.base = id → h_to2B.Vtgt = O2_B.UY → h_to2B.fInv = (fun p => (r2B p.1, p.2)) →
      IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_B) h_to2B →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
        atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2B.Vsrc j) →
      IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
      IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
        (c1.affHom, c1.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1_O) h_to2A, c1.spin) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
        (c2.affHom, c2.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2_O) h_to2B, c2.spin) →
      CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, c1.spin) (h2_O, c2.spin) →
      j6eRefRootSliceAnchoredTo r1A oldS A1 →
      j6eRefRootSliceAnchoredTo r2A oldT (hc10 ▸ A2) →
      j6eRefRootSliceAnchoredTo r1B oldS B1 →
      j6eRefRootSliceAnchoredTo r2B oldT (hc20 ▸ B2) →
      IsRootedOpPhysicalComparisonV1 O1_A O2_A rho E phi psi c1 A1 A2 →
      IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2 →
      ∃ (mC nC : ℕ)
        (O1_C : IndependentOperatorTuple (Fin mC)) (O2_C : IndependentOperatorTuple (Fin nC))
        (p1A : Fin mC → Fin mA) (p2A : Fin nC → Fin nA)
        (p1B : Fin mC → Fin mB) (p2B : Fin nC → Fin nB)
        (h_from1C : CalibratedAffineHom (Fin mC) ι) (h_to2C : CalibratedAffineHom κ (Fin nC))
        (c1_C c2_C : OpPhysicalComparison (Fin mC) (Fin nC))
        (kSC kTC : ℕ)
        (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSC) (fun _ : MPt => O1_C)
          (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
        (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTC) (fun _ : MPt => O2_C)
          (fun _ => x2) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
        (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
        let r1C : Fin mC → ι := r1A ∘ p1A
        let r2C : Fin nC → κ := r2A ∘ p2A
        IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
        IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
        IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
        h4HasLocalSkyModuleDataV1 O2_C x2 ∧
        h4IsOpRefinementNear O2 O2_C r2C x2 ∧
        h4IsOpRefinementNear O2_A O2_C p2A x2 ∧
        h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
        h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
        h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
        h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
        IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
        (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
          atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
        c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
        c1_C.affHom.base = c1.affHom.base ∧ c2_C.affHom.base = c2.affHom.base ∧
        (∀ a b, opCompDtgt O1_C O2_C c1_C.affHom a b ⊆
          opCompDtgt O1_A O2_A c1.affHom (p1A a) (p2A b)) ∧
        (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
        (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
        (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
        j6eChartChangeDomainGuard O1 O2 O1_B O2_B c2.affHom O1_C O2_C c2_C.affHom
          r1C (r1B ∘ p1B) r2C (r2B ∘ p2B) p1B p2B ∧
        (∀ a b, c2_C.kOp a b =
          O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
            O1.phiOp (r1B (p1B a)) (r1C a)) ∧
        (∀ a1 a2 b1 b2, c2_C.TOp a1 a2 b1 b2 =
          j6eChartChangeTOp O1 O2 c2 (r1C a1) (r1C a2) (r1B (p1B a1)) (r1B (p1B a2))
            (r2C b1) (r2C b2) (r2B (p2B b1)) (r2B (p2B b2))
            (p1B a1) (p1B a2) (p2B b1) (p2B b2)) ∧
        (∀ a b, c2_C.FMod a b =
          O2.tauMod x2 (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
            O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
        (∀ h1', IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1' c1.spin →
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
            (c1.affHom, c1.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1') h_to2A, c1.spin) →
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
            (c1_C.affHom, c1_C.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1') h_to2C, c1.spin)) ∧
        (∀ h2', IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2' c2.spin →
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
            (c2.affHom, c2.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2') h_to2B, c2.spin) →
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
            (c2_C.affHom, c2_C.spin) (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2') h_to2C, c2.spin)) ∧
        j6eRefRootSliceAnchoredTo r1C oldS Cs_C ∧
        j6eRefRootSliceAnchoredTo r2C oldT Ct_C ∧
        IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
        IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C) ∧
        j6eUniqueCompIsoWithShadow O1_C O2_C c1_C c2_C

end ProjectiveTwistorEinsteinGerms.Cards

end
