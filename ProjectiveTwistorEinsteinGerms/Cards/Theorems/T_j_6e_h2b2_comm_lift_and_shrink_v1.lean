module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# Appendix J.5 / Audit Item S4 Helper H2b2: Common-Refinement Arrow Lift and Guarded Shrinkage
(`T_j_6e_h2b2_comm_lift_and_shrink_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) implementing Steps 1–2 of the fixed-mark guarded common-refinement
comparator `T_j_6e_h2b_guarded_common_ref_v1`:

Given two fixed-mark anchored rooted comparisons `c1 : O1_A → O2_A` and `c2 : O1_B → O2_B`
representing germ-equivalent calibrated-affine comparisons `h1_O, h2_O : O1 → O2`, constructs:
1. the common finite refinement `(O1_C, O2_C)` with `Fin`-indexed root atlases `(Cs_C, Ct_C)`,
   rooted comparisons `(c1_C, c2_C)`, and `OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C`;
2. the phase- and domain-shrunk refinement `(R1_D, R2_D)` of `(O1_C, O2_C)` together with
   guarded calibrated-affine restrictions `(h1_good, h2_good, h1_C_D, h2_C_D)` and target
   germ-equality neighborhoods `(W_tgt1, W_tgt2)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H2b2: common-refinement arrow lift `(O1_C, O2_C, c1_C, c2_C)` plus guarded
shrinkage `(R1_D, R2_D, h1_good, h2_good, h1_C_D, h2_C_D, W_tgt1, W_tgt2)`. -/
def T_j_6e_h2b2_comm_lift_and_shrink_v1 : Prop :=
  ∀ (Lam : ℂ) {ι κ α₀ β₀ γ₁ δ₁ γ₂ δ₂ : Type}
    [Fintype α₀] [Fintype β₀] [Fintype γ₁] [Fintype δ₁] [Fintype γ₂] [Fintype δ₂]
    {mA nA mB nB : ℕ}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (O1_A : IndependentOperatorTuple (Fin mA)) (O2_A : IndependentOperatorTuple (Fin nA))
    (O1_B : IndependentOperatorTuple (Fin mB)) (O2_B : IndependentOperatorTuple (Fin nB))
    (r1A : Fin mA → ι) (r2A : Fin nA → κ) (r1B : Fin mB → ι) (r2B : Fin nB → κ)
    (h_from1A : CalibratedAffineHom (Fin mA) ι) (h_to2A : CalibratedAffineHom κ (Fin nA))
    (h_from1B : CalibratedAffineHom (Fin mB) ι) (h_to2B : CalibratedAffineHom κ (Fin nB))
    (h1_O h2_O : CalibratedAffineHom ι κ)
    (c1 : OpPhysicalComparison (Fin mA) (Fin nA)) (c2 : OpPhysicalComparison (Fin mB) (Fin nB))
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
    {asrc : MPt → Fin mA → H3ModQ → Prop} {atgt : MPt → Fin nA → H3ModQ → Prop}
    {bsrc : MPt → Fin mB → H3ModQ → Prop} {btgt : MPt → Fin nB → H3ModQ → Prop}
    (A1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1_A) (fun _ => (0 : MPt)) asrc)
    (A2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ₁) (fun _ => O2_A)
      (fun _ => c1.affHom.base 0) atgt)
    (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc)
    (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ₂) (fun _ => O2_B)
      (fun _ => c2.affHom.base 0) btgt)
    (hc10 : c1.affHom.base 0 = 0) (hc20 : c2.affHom.base 0 = 0),
    let C1 := opToCalibratedAffine O1
    let C2 := opToCalibratedAffine O2
    IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
    IsIndependentOperatorObjectV2 Lam O1_A → IsIndependentOperatorObjectV2 Lam O2_A →
    IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O2_B →
    IsOpFiniteRefinementV2 O1 O1_A r1A → IsOpFiniteRefinementV2 O2 O2_A r2A →
    IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O2 O2_B r2B →
    h_from1A.base = id → h_from1A.Vsrc = O1_A.UY → h_from1A.f = (fun p => (r1A p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine O1_A) C1 h_from1A →
    h_to2A.base = id → h_to2A.Vtgt = O2_A.UY → h_to2A.fInv = (fun p => (r2A p.1, p.2)) →
    IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_A) h_to2A →
    h_from1B.base = id → h_from1B.Vsrc = O1_B.UY → h_from1B.f = (fun p => (r1B p.1, p.2)) →
    IsCalibratedAffineComparison (opToCalibratedAffine O1_B) C1 h_from1B →
    h_to2B.base = id → h_to2B.Vtgt = O2_B.UY → h_to2B.fInv = (fun p => (r2B p.1, p.2)) →
    IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_B) h_to2B →
    IsCalibratedAffineComparison C1 C2 h1_O →
    IsCalibratedAffineComparison C1 C2 h2_O →
    h1_O.base =ᶠ[𝓝 (0 : MPt)] h2_O.base →
    c1.spin = 1 → c2.spin = 1 →
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
      (c1.affHom, 1) (h4CompAffHom C2 (h4CompAffHom C1 h_from1A h1_O) h_to2A, 1) →
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
      (c2.affHom, 1) (h4CompAffHom C2 (h4CompAffHom C1 h_from1B h2_O) h_to2B, 1) →
    j6eRefRootSliceAnchoredTo r1A oldS A1 →
    j6eRefRootSliceAnchoredTo r2A oldT (hc10 ▸ A2) →
    j6eRefRootSliceAnchoredTo r1B oldS B1 →
    j6eRefRootSliceAnchoredTo r2B oldT (hc20 ▸ B2) →
    IsRootedOpPhysicalComparisonV1 O1_A O2_A 1 (fun _ => 1) id id c1 A1 A2 →
    IsRootedOpPhysicalComparisonV1 O1_B O2_B 1 (fun _ => 1) id id c2 B1 B2 →
    ∃ (mC nC : ℕ)
      (O1_C : IndependentOperatorTuple (Fin mC)) (O2_C : IndependentOperatorTuple (Fin nC))
      (p1A : Fin mC → Fin mA) (p2A : Fin nC → Fin nA) (p1B : Fin mC → Fin mB) (p2B : Fin nC → Fin nB)
      (c1_C c2_C : OpPhysicalComparison (Fin mC) (Fin nC))
      (kSC kTC : ℕ)
      (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSC) (fun _ : MPt => O1_C)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
      (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTC) (fun _ : MPt => O2_C)
        (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom 0 b))
      (h1C0 : c1_C.affHom.base 0 = 0) (h2C0 : c2_C.affHom.base 0 = 0)
      (U1_D : Fin mC → Set P9Pt) (U2_D : Fin nC → Set P9Pt)
      (R1_D : H4C2cChosenRefinement Lam O1_C id U1_D)
      (R2_D : H4C2cChosenRefinement Lam O2_C id U2_D)
      (h1_good h2_good h1_C_D h2_C_D : CalibratedAffineHom (Fin mC) (Fin nC))
      (W_tgt1 W_tgt2 : Fin nC → Set P9Pt),
      let O1_D := R1_D.object
      let O2_D := R2_D.object
      (IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
       IsOpFiniteRefinementV2 O1 O1_C (r1A ∘ p1A) ∧ IsOpFiniteRefinementV2 O2 O2_C (r2A ∘ p2A) ∧
       IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
       (∀ a b, O1.OY (r1A (p1A a)) (r1A (p1A b)) ∩ O1_C.UY a ∩
         (O1.phiY (r1A (p1A a)) (r1A (p1A b))) ⁻¹' O1_C.UY b ⊆ O1_C.OY a b) ∧
       (∀ a b, O2.OY (r2A (p2A a)) (r2A (p2A b)) ∩ O2_C.UY a ∩
         (O2.phiY (r2A (p2A a)) (r2A (p2A b))) ⁻¹' O2_C.UY b ⊆ O2_C.OY a b) ∧
       c1_C.spin = 1 ∧ c2_C.spin = 1 ∧
       c1_C.affHom.base = c1.affHom.base ∧ c2_C.affHom.base = c2.affHom.base ∧
       (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
       (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
       (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
       (∀ a b, c2_C.kOp a b =
         O2.phiOp (r2A (p2A b)) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
           O1.phiOp (r1B (p1B a)) (r1A (p1A a))) ∧
       (∀ a1 a2 b1 b2, c2_C.TOp a1 a2 b1 b2 =
         j6eChartChangeTOp O1 O2 c2
           (r1A (p1A a1)) (r1A (p1A a2)) (r1B (p1B a1)) (r1B (p1B a2))
           (r2A (p2A b1)) (r2A (p2A b2)) (r2B (p2B b1)) (r2B (p2B b2))
           (p1B a1) (p1B a2) (p2B b1) (p2B b2)) ∧
       (∀ a b, c2_C.FMod a b =
         O2.tauMod 0 (r2A (p2A b)) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
           O1.tauMod 0 (r1B (p1B a)) (r1A (p1A a))) ∧
       IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
       IsRootedOpPhysicalComparisonV1 O1_C O2_C 1 (fun _ => 1) id id c2_C Cs_C (h2C0.symm ▸ Ct_C) ∧
       OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C) ∧
      ((∀ a, O1_D.UY a ⊆ c1_C.affHom.Vsrc a ∧ O1_D.UY a ⊆ c2_C.affHom.Vsrc a ∧
         O1_D.UY a ⊆ c1.affHom.Vsrc (p1A a)) ∧
       (∀ a, O1_D.UY a ⊆ O1.OY (r1A (p1A a)) (r1B (p1B a)) ∧
         Set.MapsTo (O1.phiY (r1A (p1A a)) (r1B (p1B a))) (O1_D.UY a) (O1_B.UY (p1B a))) ∧
       (∀ b, O2_D.UY b ⊆ O2.OY (r2A (p2A b)) (r2B (p2B b)) ∧
         Set.MapsTo (O2.phiY (r2A (p2A b)) (r2B (p2B b))) (O2_D.UY b) (O2_B.UY (p2B b))) ∧
       (∀ a, O1_D.UOp a ⊆ O1.OOp (r1A (p1A a)) (r1B (p1B a))) ∧
       (∀ b, O2_D.UOp b ⊆ O2.OOp (r2A (p2A b)) (r2B (p2B b))) ∧
       (∀ a, IsOpen (h1_good.Vsrc a) ∧ IsOpen (h1_C_D.Vsrc a) ∧
         IsOpen (h2_good.Vsrc a) ∧ IsOpen (h2_C_D.Vsrc a)) ∧
       (∀ a b z i, AtlasInChart O1_D.OY (O1_D.Q 0 a b z) i →
         atlasCoord O1_D.phiY (O1_D.Q 0 a b z) i ∈
           h1_good.Vsrc i ∩ h1_C_D.Vsrc i ∩ h2_good.Vsrc i ∩ h2_C_D.Vsrc i) ∧
       (∀ b, IsOpen (W_tgt1 b) ∧ W_tgt1 b ⊆ h1_good.Vtgt b ∩ h1_C_D.Vtgt b) ∧
       (∀ b, IsOpen (W_tgt2 b) ∧ W_tgt2 b ⊆ h2_good.Vtgt b ∩ h2_C_D.Vtgt b) ∧
       (∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j →
         atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ W_tgt1 j ∩ W_tgt2 j) ∧
       (∀ a b, opCompDtgt O1_D O2_D h1_good a b ⊆ opCompDtgt O1_A O2_A c1.affHom (p1A a) (p2A b)) ∧
       (∀ a b,
         Set.MapsTo
           (f1ContactSymplect (O2.phiY (r2A (p2A b)) (r2B (p2B b)))
             (O2.cY (r2A (p2A b)) (r2B (p2B b))))
           (opCompDtgt O1_D O2_D h2_good a b)
           (opCompDtgt O1_B O2_B c2.affHom (p1B a) (p2B b)) ∧
         Set.MapsTo
           (opCompPhaseMap O1_B c2.affHom (p1B a) (p2B b) ∘
             f1ContactSymplect (O2.phiY (r2A (p2A b)) (r2B (p2B b)))
               (O2.cY (r2A (p2A b)) (r2B (p2B b))))
           (opCompDtgt O1_D O2_D h2_good a b)
           (O1.OOp (r1B (p1B a)) (r1A (p1A a)))) ∧
       (h1_C_D.base = c1_C.affHom.base ∧
        (∀ a, h1_C_D.Vsrc a ⊆ O1_D.UY a ∩ c1_C.affHom.Vsrc a) ∧
        (∀ b, h1_C_D.Vtgt b ⊆ O2_D.UY b ∩ c1_C.affHom.Vtgt b) ∧
        (∀ b w, w ∈ h1_C_D.Vtgt b →
          AtlasSame O1_C.OY O1_C.phiY (c1_C.affHom.fInv (b, w)) (h1_C_D.fInv (b, w))) ∧
        (∀ p q, AtlasMapsTo O1_D.OY O1_D.phiY O2_D.OY O2_D.phiY h1_C_D.Vsrc h1_C_D.f p q →
          AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c1_C.affHom.Vsrc c1_C.affHom.f p q) ∧
        (∀ a b, h1_C_D.unit a b = c1_C.affHom.unit a b) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O1_D) (opToCalibratedAffine O2_D) h1_C_D ∧
        (∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j →
          atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ h1_C_D.Vtgt j)) ∧
       (h2_C_D.base = c2_C.affHom.base ∧
        (∀ a, h2_C_D.Vsrc a ⊆ O1_D.UY a ∩ c2_C.affHom.Vsrc a) ∧
        (∀ b, h2_C_D.Vtgt b ⊆ O2_D.UY b ∩ c2_C.affHom.Vtgt b) ∧
        (∀ b w, w ∈ h2_C_D.Vtgt b →
          AtlasSame O1_C.OY O1_C.phiY (c2_C.affHom.fInv (b, w)) (h2_C_D.fInv (b, w))) ∧
        (∀ p q, AtlasMapsTo O1_D.OY O1_D.phiY O2_D.OY O2_D.phiY h2_C_D.Vsrc h2_C_D.f p q →
          AtlasMapsTo O1_C.OY O1_C.phiY O2_C.OY O2_C.phiY c2_C.affHom.Vsrc c2_C.affHom.f p q) ∧
        (∀ a b, h2_C_D.unit a b = c2_C.affHom.unit a b) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O1_D) (opToCalibratedAffine O2_D) h2_C_D ∧
        (∀ a b z j, AtlasInChart O2_D.OY (O2_D.Q 0 a b z) j →
          atlasCoord O2_D.phiY (O2_D.Q 0 a b z) j ∈ h2_C_D.Vtgt j)) ∧
       (∀ i j w, w ∈ W_tgt1 j → AtlasInChart O1_D.OY (h1_C_D.fInv (j, w)) i →
         let y := atlasCoord O1_D.phiY (h1_C_D.fInv (j, w)) i
         y ∈ h1_good.Vsrc i → y ∈ h1_C_D.Vsrc i →
         AtlasInChart O1_D.OY (h1_good.fInv (j, w)) i ∧
         atlasCoord O1_D.phiY (h1_good.fInv (j, w)) i = y ∧
         h1_good.unit i j y = h1_C_D.unit i j y) ∧
       (∀ i j w, w ∈ W_tgt2 j → AtlasInChart O1_D.OY (h2_C_D.fInv (j, w)) i →
         let y := atlasCoord O1_D.phiY (h2_C_D.fInv (j, w)) i
         y ∈ h2_good.Vsrc i → y ∈ h2_C_D.Vsrc i →
         AtlasInChart O1_D.OY (h2_good.fInv (j, w)) i ∧
         atlasCoord O1_D.phiY (h2_good.fInv (j, w)) i = y ∧
         h2_good.unit i j y = h2_C_D.unit i j y))

end ProjectiveTwistorEinsteinGerms.Cards

end
