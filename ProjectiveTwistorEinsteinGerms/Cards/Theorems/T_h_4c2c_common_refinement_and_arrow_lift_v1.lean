module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c Helper 1D2b-b: Common-Refinement Existence & Unconditional Full-Spin
Arrow Lift (`T_h_4c2c_common_refinement_and_arrow_lift_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing Part 2 of
Theorem H.4's common-refinement physical Hom bijection for ALL `Lam : ℂ` (including `Lam = 0`,
zero `h4HasOrder0SymbolLaw`, zero raw `opModGen0` in hypotheses, zero division by `Lam`):

1. **Cross-refinement common-refinement existence & equivalence descent**:
   Given any two finite refinements `(O1_A, O2_A)` and `(O1_B, O2_B)` of independently admitted
   `(O1, O2)` carrying anchored rooted comparisons `c1 : O1_A → O2_A` and `c2 : O1_B → O2_B`
   representing germ-equivalent full-spin calibrated affine physical arrows `(h1_O, c1.spin)` and
   `(h2_O, c2.spin)`, there exists a common finite refinement `(O1_C, O2_C)` with compatible
   restriction/conjugation maps, anchored sky-covering root calibration atlases `(Cs_C, Ct_C)`,
   full rooted comparisons `c1_C, c2_C` on `(O1_C, O2_C)`, and `OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C`.
2. **Unconditional moving full-spin existence lift (surjectivity)**:
   For any `Lam : ℂ`, any independently admitted `(O1, O2)`, and any `IsCalibratedAffinePhysicalArrow`
   `(h, A)` (allowing moving basepoints `h.base 0 ≠ 0` and arbitrary `A : FullSpinGroup.Spin`
   including `FullSpinGroup.central`), there exists a finite refinement `(O1', O2')` with anchored
   original-root calibration atlases `(N1, N2)` and a full `IsRootedOpPhysicalComparisonV1` lifting
   `(h, A)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Appendix H.4 Block C2c Helper 1D2b-b: cross-refinement common-refinement existence &
`OpPhysicalHomEquivV2` descent, and unconditional moving full-spin existence lift to
`IsRootedOpPhysicalComparisonV1`. -/
def T_h_4c2c_common_refinement_and_arrow_lift_v1 : Prop :=
  -- (1) Cross-refinement common-refinement existence and equivalence descent.
  (∀ {Lam : ℂ} {ι κ α β γ δ α₀ β₀ α₁ β₁ α₂ β₂ : Type}
      [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      [Fintype α₀] [Fintype β₀] [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1_A : IndependentOperatorTuple α} {O2_A : IndependentOperatorTuple β}
      {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
      {r1A : α → ι} {r2A : β → κ} {r1B : γ → ι} {r2B : δ → κ}
      {h_from1A : CalibratedAffineHom α ι} {h_to2A : CalibratedAffineHom κ β}
      {h_from1B : CalibratedAffineHom γ ι} {h_to2B : CalibratedAffineHom κ δ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {h1_O h2_O : CalibratedAffineHom ι κ}
      {c1 : OpPhysicalComparison α β} {c2 : OpPhysicalComparison γ δ}
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (h1_O.base 0))
      {asrc : MPt → α → H3ModQ → Prop} {atgt : MPt → β → H3ModQ → Prop}
      {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
      (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := α × α₀) (fun _ => O1) (fun _ => (0 : MPt))
        (fun _ i q => (∃ a, r1A a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
      (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := β × β₀) (fun _ => O2)
        (fun _ => h1_O.base 0)
        (fun _ j q => (∃ b, r2A b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (h1_O.base 0) j))
      (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := γ × α₀) (fun _ => O1) (fun _ => (0 : MPt))
        (fun _ i q => (∃ a, r1B a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
      (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := δ × β₀) (fun _ => O2)
        (fun _ => h1_O.base 0)
        (fun _ j q => (∃ b, r2B b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom (h1_O.base 0) j))
      (A1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1_A) (fun _ => (0 : MPt)) asrc)
      (A2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2_A)
        (fun _ => c1.affHom.base 0) atgt)
      (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc)
      (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B)
        (fun _ => c2.affHom.base 0) btgt)
      (oldAS : α₁ → α × α₀) (oldAT : β₁ → β × β₀) (oldBS : α₂ → γ × α₀) (oldBT : β₂ → δ × β₀),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      let x2 := h1_O.base 0
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1_A → IsIndependentOperatorObjectV2 Lam O2_A →
      IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O2_B →
      h4HasLocalSkyModuleDataV1 O2 x2 →
      (∀ᶠ x in 𝓝 x2, h4MovingAffineClockAtV1 O2 x) →
      IsOpFiniteRefinementV2 O1 O1_A r1A → IsOpFiniteRefinementV2 O2 O2_A r2A →
      IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O2 O2_B r2B →
      h4HasLocalSkyModuleDataV1 O2_A x2 →
      h4HasLocalSkyModuleDataV1 O2_B x2 →
      h4IsOpRefinementNear O2 O2_A r2A x2 →
      h4IsOpRefinementNear O2 O2_B r2B x2 →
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
      h4AnchoredEndpointRootV1 (C := oldS) r1A CsA →
      h4AnchoredEndpointRootV1 (C := oldT) r2A CtA →
      h4AnchoredEndpointRootV1 (C := oldS) r1B CsB →
      h4AnchoredEndpointRootV1 (C := oldT) r2B CtB →
      (∀ a, CsA.index (oldAS a) = r1A (A1.index a)) →
      (∀ a, CtA.index (oldAT a) = r2A (A2.index a)) →
      (∀ a, CsB.index (oldBS a) = r1B (B1.index a)) →
      (∀ a, CtB.index (oldBT a) = r2B (B2.index a)) →
      (∀ s, A1.flat s = CsA.flat 0) → (∀ s, A2.flat s = CtA.flat 0) →
      (∀ s, B1.flat s = CsB.flat 0) → (∀ s, B2.flat s = CtB.flat 0) →
      (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1_A.modDom 0 a → asrc 0 a q) →
      (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2_A.modDom (c1.affHom.base 0) b → atgt (c1.affHom.base 0) b q) →
      h4SameOriginalRootSliceV1 CsA A1 oldAS → h4SameOriginalRootSliceV1 CtA A2 oldAT →
      h4SameOriginalRootSliceV1 CsB B1 oldBS → h4SameOriginalRootSliceV1 CtB B2 oldBT →
      IsRootedOpPhysicalComparisonV1 O1_A O2_A rho E phi psi c1 A1 A2 →
      IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2 →
      CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, c1.spin) (h2_O, c2.spin) →
      ∃ (m n : ℕ)
        (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
        (p1A : Fin m → α) (p2A : Fin n → β) (p1B : Fin m → γ) (p2B : Fin n → δ)
        (h_from1C : CalibratedAffineHom (Fin m) ι) (h_to2C : CalibratedAffineHom κ (Fin n))
        (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n))
        (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
        letI := fγC
        letI := fδC
        let r1C : Fin m → ι := r1A ∘ p1A
        let r2C : Fin n → κ := r2A ∘ p2A
        let keep1C : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
          ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a
        let keep2C : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
          ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b
        ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt))
            keep1C)
          (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
            keep2C)
          (old1C : γC → α₁) (old2C : δC → β₁)
          (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
          IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
          IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
          IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
          h4HasLocalSkyModuleDataV1 O1_C 0 ∧ h4HasLocalSkyModuleDataV1 O2_C x2 ∧
          h4IsOpRefinementNear O1 O1_C r1C 0 ∧ h4IsOpRefinementNear O2 O2_C r2C x2 ∧
          (∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
            Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a))) ∧
          (∀ b, O2_C.UY b ⊆ O2.OY (r2C b) (r2B (p2B b)) ∧
            Set.MapsTo (O2.phiY (r2C b) (r2B (p2B b))) (O2_C.UY b) (O2_B.UY (p2B b))) ∧
          h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
          h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
          h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
          h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
          IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
          (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
            atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
          h4SameOriginalRootSliceV1 A1 Cs_C old1C ∧ h4SameOriginalRootSliceV1 CtA Ct_C (oldAT ∘ old2C) ∧
          (∀ a, A1.index (old1C a) = p1A (Cs_C.index a)) ∧
          (∀ b, A2.index (old2C b) = p2A (Ct_C.index b)) ∧
          (∀ b, x2 ∈ A2.X (old2C b) ∧ Ct_C.V b ⊆ A2.V (old2C b)) ∧
          c1_C.spin = c1.spin ∧ c1_C.affHom.base = c1.affHom.base ∧
          (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
          (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
          (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
            (c1_C.affHom, c1_C.spin)
            (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin) ∧
          c2_C.spin = c2.spin ∧ c2_C.affHom.base = c2.affHom.base ∧
          (∀ a b, c2_C.kOp a b =
            O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
              O1.phiOp (r1B (p1B a)) (r1C a)) ∧
          (∀ a1 a2 b1 b2,
            let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
              (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
            let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
              (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
            c2_C.TOp a1 a2 b1 b2 =
              f1ZProd 0 0
                (O2.phiOp (r2C b1) (r2B (p2B b1))
                  (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
                    (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2))))
                dT) ∧
          (∀ a b, c2_C.FMod a b =
            O2.tauMod x2 (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
              O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
          CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
            (c2_C.affHom, c2_C.spin)
            (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin) ∧
          IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
          IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C) ∧
          OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C) ∧
  -- (2) Unconditional moving full-spin existence lift to `IsRootedOpPhysicalComparisonV1`.
  (∀ {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
      (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin)
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 (h.base 0)),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      let x2 := h.base 0
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A →
      h4HasLocalSkyModuleDataV1 O2 x2 →
      (∀ᶠ u in 𝓝 x2, h4MovingAffineClockAtV1 O2 u) →
      (∃ (W2 : Set MPt) (f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
        W2 ∈ 𝓝 x2 ∧ IsOpen W2 ∧
        (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
          f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
          O2.coneFrame x ≠ 0) ∧
        ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
      ∃ (m n : ℕ)
        (O1' : IndependentOperatorTuple (Fin m)) (O2' : IndependentOperatorTuple (Fin n))
        (ref1 : Fin m → ι) (ref2 : Fin n → κ)
        (h_from1 : CalibratedAffineHom (Fin m) ι) (h_to2 : CalibratedAffineHom κ (Fin n))
        (comp : OpPhysicalComparison (Fin m) (Fin n))
        (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
        letI := fγ
        letI := fδ
        let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
          (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
        let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
          (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
        let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
          ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
        let keep2 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
          ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
        ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₀) (fun _ => O1)
            (fun _ => (0 : MPt)) keepS)
          (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₀) (fun _ => O2)
            (fun _ => x2) keepT)
          (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
            keep1)
          (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2)
          (old1 : γ → Fin m × α₀) (old2 : δ → Fin n × β₀)
          (hc0 : comp.affHom.base 0 = x2),
          IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O2' ∧
          IsOpFiniteRefinementV2 O1 O1' ref1 ∧ IsOpFiniteRefinementV2 O2 O2' ref2 ∧
          h4HasLocalSkyModuleDataV1 O2' x2 ∧
          h4IsOpRefinementNear O2 O2' ref2 x2 ∧
          h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
          h_from1.f = (fun p => (ref1 p.1, p.2)) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 ∧
          h_to2.base = id ∧ h_to2.Vtgt = O2'.UY ∧
          h_to2.fInv = (fun p => (ref2 p.1, p.2)) ∧
          IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 ∧
          (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
            atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) ∧
          comp.affHom.base = h.base ∧ comp.spin = A ∧
          CalibratedAffinePhysicalArrowGermEq
            (opToCalibratedAffine O1') (opToCalibratedAffine O2')
            (comp.affHom, comp.spin)
            (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h) h_to2, A) ∧
          h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
          h4AnchoredEndpointRootV1 (C := oldT) ref2 Ct ∧
          (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
          (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
          (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
          h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
          IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 (hc0.symm ▸ N2))

end ProjectiveTwistorEinsteinGerms.Cards

end
