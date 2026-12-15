module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c: Rooted Literal Operator/Module Composition, Associativity & Unit Laws,
and Saturated Rooted Identity with Central-Spin Distinction
(`T_h_4c2c_rooted_composition_and_central_spin_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing the
unconditional categorical composition, coherence, and central-spin identity laws directly on
`IsRootedOpPhysicalComparisonV1` (manuscript H.4 L4719–4760, with ZERO `h4HasOrder0SymbolLaw`
and ZERO raw `opModGen0`):

1. **Rooted literal operator/module composition**: Given `IsRootedOpPhysicalComparisonV1`
   comparisons `c1 : O1 → O2` and `c2 : O2 → O3` matching on the middle slit-projective calibration
   atlas `C2`, compose `c1` and `c2` into a rooted comparison `c3 : O1 → O3'` on a saturated finite
   refinement `O3'` of `O3` (`kOp = k2 ∘ k1`, `TOp = k2(T1) * T2`, `FMod = F2 ∘ F1`,
   `spin = c2.spin * c1.spin`) preserving `IsRootedOpPhysicalComparisonV1` and the universal
   slit-calibrated root-mark comparison `h4GluedSliceWindowSlitMarkComparisonV1`.
2. **Associativity and left/right unit laws up to `OpPhysicalHomEquivV2`**:
   - Associativity `(c3 ∘ c2) ∘ c1 ~ c3 ∘ (c2 ∘ c1)` on rooted comparisons;
   - Left and right identity laws `id ∘ c ~ c` and `c ∘ id ~ c` on rooted comparisons.
3. **Saturated rooted identity and nontrivial central Spin `(-1, -1)` distinction**:
   For any finite-chart admitted `O` with `(id, 1)` a physical arrow and standard slit-projective
   root atlas `C0`, there exists a finite refinement `R` with restricted original root atlas `CR`
   on which BOTH `h4IdOpComparison R 1` and `h4IdOpComparison R FullSpinGroup.central` satisfy
   `IsRootedOpPhysicalComparisonV1 R R rho E phi psi _ CR CR`, with `FullSpinGroup.central ≠ 1`
   and `¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1) (h4IdOpComparison R FullSpinGroup.central)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c: unconditional rooted literal operator/module composition,
associativity and left/right unit laws up to `OpPhysicalHomEquivV2`, and saturated rooted identity
comparisons with nontrivial central-spin distinction (`FullSpinGroup.central ≠ 1`). -/
def T_h_4c2c_rooted_composition_and_central_spin_v1 : Prop :=
  -- (1) Rooted literal operator/module composition on a finite refinement.
  (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type}
      [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype α₁] [Fintype α₂] [Fintype α₃]
      {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
      {O3 : IndependentOperatorTuple ι₃}
      {rho1 rho2 rho3 : ℝ}
      {E1 E2 E3 : Point → Matrix Index Index ℂ} {phi1 psi1 phi2 psi2 phi3 psi3 : Point → Point}
      {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
      {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
      {r3 : MPt → ι₃ → H3ModQ → Prop}
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
      (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2) (fun _ => (0 : MPt)) r2)
      (C3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3) (fun _ => (0 : MPt)) r3)
      (h10 : c1.affHom.base 0 = 0) (h20 : c2.affHom.base 0 = 0),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O3 →
      h4RootSliceStandardAtV1 C1 → h4RootSliceStandardAtV1 C2 → h4RootSliceStandardAtV1 C3 →
      (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i → r1 0 i q) →
      (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 j → r2 0 j q) →
      (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom 0 k → r3 0 k q) →
      C1.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
      C2.flat 0 ((false, false), false) f1CalibratedConePt = O2.coneFrame 0 →
      C3.flat 0 ((false, false), false) f1CalibratedConePt = O3.coneFrame 0 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho1 E1 phi1 psi1 c1 C1 (h10.symm ▸ C2) →
      IsRootedOpPhysicalComparisonV1 O2 O3 rho2 E2 phi2 psi2 c2 C2 (h20.symm ▸ C3) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O3)
        rho3 E3 phi3 psi3 (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom)
        (c2.spin * c1.spin) →
      ∃ (m n : ℕ) (O1' : IndependentOperatorTuple (Fin m)) (O3' : IndependentOperatorTuple (Fin n))
        (p1 : Fin m → ι₁) (p3 : Fin n → ι₃) (mid : Fin n → ι₂)
        (h_from1 : CalibratedAffineHom (Fin m) ι₁) (h_to3 : CalibratedAffineHom ι₃ (Fin n))
        (c3 : OpPhysicalComparison (Fin m) (Fin n))
        (γ₁ γ₃ : Type) (fγ₁ : Fintype γ₁) (fγ₃ : Fintype γ₃),
        letI := fγ₁
        letI := fγ₃
        let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
          ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
        let keep3 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
          ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom 0 b
        ∃ (C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1') (fun _ => (0 : MPt))
            keep1)
          (C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ => O3') (fun _ => (0 : MPt))
            keep3)
          (old1 : γ₁ → α₁) (old3 : γ₃ → α₃) (h30 : c3.affHom.base 0 = 0),
          IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O3' ∧
          IsOpFiniteRefinementV2 O1 O1' p1 ∧ IsOpFiniteRefinementV2 O3 O3' p3 ∧
          h_from1.base = id ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 ∧
          (∃ h_to1 : CalibratedAffineHom ι₁ (Fin m), h_to1.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O1') h_to1 ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O1')
              (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_to1)
              (idCalibratedAffineHom (opToCalibratedAffine O1'))) ∧
          h_to3.base = id ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3 ∧
          (∃ h_from3 : CalibratedAffineHom (Fin n) ι₃, h_from3.base = id ∧
            IsCalibratedAffineComparison (opToCalibratedAffine O3') (opToCalibratedAffine O3) h_from3 ∧
            CalibratedAffineComparisonGermEq (opToCalibratedAffine O3') (opToCalibratedAffine O3')
              (h4CompAffHom (opToCalibratedAffine O3) h_from3 h_to3)
              (idCalibratedAffineHom (opToCalibratedAffine O3'))) ∧
          h4SameOriginalRootSliceV1 C1 C1' old1 ∧ h4SameOriginalRootSliceV1 C3 C3' old3 ∧
          C1'.flat 0 ((false, false), false) f1CalibratedConePt = O1'.coneFrame 0 ∧
          C3'.flat 0 ((false, false), false) f1CalibratedConePt = O3'.coneFrame 0 ∧
          c3.affHom.base = (fun x => c2.affHom.base (c1.affHom.base x)) ∧
          c3.spin = c2.spin * c1.spin ∧
          (∀ a b, c3.kOp a b = c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)) ∧
          (∀ a1 a2 b1 b2, c3.TOp a1 a2 b1 b2 =
            f1ZProd 0 0
              (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2)))
              (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))) ∧
          (∀ a b, c3.FMod a b = c2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)) ∧
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O3')
            (c3.affHom, c3.spin)
            (h4CompAffHom (opToCalibratedAffine O3)
              (h4CompAffHom (opToCalibratedAffine O1) h_from1
                (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom))
              h_to3,
              c2.spin * c1.spin) ∧
          IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c3 C1' (h30.symm ▸ C3') ∧
          (∀ R : H4RootedPhysicalSliceWindowV1 (h := c3.affHom) (k := c3.kOp) C1' (h30.symm ▸ C3'),
            h4GluedSliceWindowSlitMarkComparisonV1 R c3.FMod)) ∧
  -- (2) Associativity and left/right identity laws up to `OpPhysicalHomEquivV2`.
  ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ ι₄ α₁ α₄ : Type} [Fintype α₁] [Fintype α₄]
      {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
      {O3 : IndependentOperatorTuple ι₃} {O4 : IndependentOperatorTuple ι₄}
      {rho1 rho2 rho3 rho : ℝ}
      {E1 E2 E3 E : Point → Matrix Index Index ℂ}
      {phi1 psi1 phi2 psi2 phi3 psi3 phi psi : Point → Point}
      {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
      {c3 : OpPhysicalComparison ι₃ ι₄}
      {cL cR : OpPhysicalComparison ι₁ ι₄}
      {r1 : MPt → ι₁ → H3ModQ → Prop} {r4 : MPt → ι₄ → H3ModQ → Prop}
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
      (C4L : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4)
        (fun _ => cL.affHom.base 0) r4)
      (C4R : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4)
        (fun _ => cR.affHom.base 0) r4),
      let D1 := opToCalibratedAffine O1
      let D2 := opToCalibratedAffine O2
      let D3 := opToCalibratedAffine O3
      let D4 := opToCalibratedAffine O4
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O3 →
      IsIndependentOperatorObjectV2 Lam O4 →
      h4HasLocalSkyModuleDataV1 O4 (cL.affHom.base 0) →
      h4RootSliceStandardAtV1 C4L →
      (∀ h0 : cL.affHom.base 0 = cR.affHom.base 0, h0 ▸ C4L = C4R) →
      IsCalibratedAffinePhysicalArrow D1 D2 rho1 E1 phi1 psi1 c1.affHom c1.spin →
      c1.affHom.base 0 = 0 →
      IsCalibratedAffinePhysicalArrow D2 D3 rho2 E2 phi2 psi2 c2.affHom c2.spin →
      c2.affHom.base 0 = 0 →
      IsCalibratedAffinePhysicalArrow D3 D4 rho3 E3 phi3 psi3 c3.affHom c3.spin →
      IsRootedOpPhysicalComparisonV1 O1 O4 rho E phi psi cL C1 C4L →
      IsRootedOpPhysicalComparisonV1 O1 O4 rho E phi psi cR C1 C4R →
      CalibratedAffinePhysicalArrowGermEq D1 D4 (cL.affHom, cL.spin)
        (h4CompAffHom D3 (h4CompAffHom D2 c1.affHom c2.affHom) c3.affHom,
          (c3.spin * c2.spin) * c1.spin) →
      CalibratedAffinePhysicalArrowGermEq D1 D4 (cR.affHom, cR.spin)
        (h4CompAffHom D2 c1.affHom (h4CompAffHom D3 c2.affHom c3.affHom),
          c3.spin * (c2.spin * c1.spin)) →
      OpPhysicalHomEquivV2 O1 O4 cL cR) ∧
   (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c cL : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c.affHom.base 0) rt)
      (CtL : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => cL.affHom.base 0) rt),
      let D1 := opToCalibratedAffine O1
      let D2 := opToCalibratedAffine O2
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) →
      h4RootSliceStandardAtV1 Ct →
      (∀ h0 : c.affHom.base 0 = cL.affHom.base 0, h0 ▸ Ct = CtL) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cL Cs CtL →
      CalibratedAffinePhysicalArrowGermEq D1 D2 (cL.affHom, cL.spin)
        (h4CompAffHom D2 c.affHom (idCalibratedAffineHom D2), 1 * c.spin) →
      OpPhysicalHomEquivV2 O1 O2 cL c) ∧
   (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c cR : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c.affHom.base 0) rt)
      (CtR : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => cR.affHom.base 0) rt),
      let D1 := opToCalibratedAffine O1
      let D2 := opToCalibratedAffine O2
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) →
      h4RootSliceStandardAtV1 Ct →
      (∀ h0 : c.affHom.base 0 = cR.affHom.base 0, h0 ▸ Ct = CtR) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi cR Cs CtR →
      CalibratedAffinePhysicalArrowGermEq D1 D2 (cR.affHom, cR.spin)
        (h4CompAffHom D1 (idCalibratedAffineHom D1) c.affHom, c.spin * 1) →
      OpPhysicalHomEquivV2 O1 O2 cR c)) ∧
  -- (3) Saturated finite-refinement rooted identity comparison and central-spin distinction.
  (∀ {Lam : ℂ} {ι α : Type} [Fintype ι] [Fintype α]
      {O : IndependentOperatorTuple ι}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {r0 : MPt → ι → H3ModQ → Prop}
      (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) r0),
      IsIndependentOperatorObjectV2 Lam O →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O) (opToCalibratedAffine O)
        rho E phi psi (idCalibratedAffineHom (opToCalibratedAffine O)) 1 →
      h4RootSliceStandardAtV1 C0 →
      (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i → r0 0 i q) →
      C0.flat 0 ((false, false), false) f1CalibratedConePt = O.coneFrame 0 →
      ∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
        (γ : Type) (fγ : Fintype γ),
        letI := fγ
        let keepR : MPt → Fin n → H3ModQ → Prop := fun _ a q =>
          ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
        ∃ (CR : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (0 : MPt))
            keepR)
          (oldR : γ → α),
          IsIndependentOperatorObjectV2 Lam R ∧
          IsOpFiniteRefinementV2 O R ref ∧
          h4SameOriginalRootSliceV1 C0 CR oldR ∧
          CR.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 ∧
          IsRootedOpPhysicalComparisonV1 R R rho E phi psi (h4IdOpComparison R 1) CR CR ∧
          IsRootedOpPhysicalComparisonV1 R R rho E phi psi
            (h4IdOpComparison R FullSpinGroup.central) CR CR ∧
          FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin) ∧
          ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1)
              (h4IdOpComparison R FullSpinGroup.central))

end ProjectiveTwistorEinsteinGerms.Cards

end
