module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c Helper 1D2b-a: Finite-Refinement Restriction Compatibility,
`OpPhysicalHomEquivV2` Preservation, and Affine Germ Cancellation
(`T_h_4c2c_refinement_restriction_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) providing Part 1 of
Theorem H.4's common-refinement physical Hom bijection for ALL `Lam : ℂ` (including `Lam = 0`,
zero `h4HasOrder0SymbolLaw`, zero raw `opModGen0`):

1. **Affine germ cancellation & physical arrow composition congruence**:
   - (1a) Refinement-map cancellation on `CalibratedAffinePhysicalArrowGermEq`;
   - (1b) Fixed-mark/moving physical arrow composition naturality on `CalibratedAffinePhysicalArrowGermEq`.
2. **Nested finite-refinement restriction of `IsRootedOpPhysicalComparisonV1`**:
   any `IsRootedOpPhysicalComparisonV1` between independently admitted `O1, O2` restricts literally
   (`kOp`, `TOp`, `FMod`, `spin`) to any finite refinement `(O1', O2')` preserving full
   `IsRootedOpPhysicalComparisonV1` with restricted root atlases obeying `h4SameOriginalRootSliceV1`.
3. **Bidirectional `OpPhysicalHomEquivV2` preservation under finite refinement**:
   two rooted comparisons on `(O1, O2)` satisfy `OpPhysicalHomEquivV2` if and only if their
   restrictions on `(O1', O2')` satisfy `OpPhysicalHomEquivV2` (with full `FMod` intertwining and
   central Spin `(-1, -1)` fidelity).
4. **Cross-refinement converse**:
   if two rooted comparisons on a common finite refinement `(O1_C, O2_C)` representing `(h1_O, s1)`
   and `(h2_O, s2)` satisfy `OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C`, then
   `CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, s1) (h2_O, s2)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c Helper 1D2b-a: affine germ refinement cancellation & composition
naturality, finite-refinement restriction of `IsRootedOpPhysicalComparisonV1`, bidirectional
`OpPhysicalHomEquivV2` preservation, and cross-refinement converse. -/
def T_h_4c2c_refinement_restriction_v1 : Prop :=
  -- (1) Refinement-map cancellation & physical arrow composition congruence on CalibratedAffinePhysicalArrowGermEq.
  ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {ref1 : α → ι} {ref2 : β → κ}
      {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {h1 h2 : CalibratedAffineHom ι κ} {s1 s2 : FullSpinGroup.Spin},
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' ref1 →
      h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (ref1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 →
      h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (ref2 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O2) (opToCalibratedAffine O2') h_to2 →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (h1.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (h1.base 0) a b z) j ∈ h_to2.Vsrc j) →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h1 s1 →
      IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho E phi psi h2 s2 →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O2')
        (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h1) h_to2, s1)
        (h4CompAffHom (opToCalibratedAffine O2) (h4CompAffHom (opToCalibratedAffine O1) h_from1 h2) h_to2, s2) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        (h1, s1) (h2, s2)) ∧
   (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
      (O1 : IndependentOperatorTuple ι₁) (O2 : IndependentOperatorTuple ι₂)
      (O3 : IndependentOperatorTuple ι₃)
      (rho2 rho3 : ℝ)
      (E2 E3 : Point → Matrix Index Index ℂ) (phi2 psi2 phi3 psi3 : Point → Point),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      let C3 := opToCalibratedAffine O3
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O3 →
      ∀ (h12 h12' : CalibratedAffineHom ι₁ ι₂) (h23 h23' : CalibratedAffineHom ι₂ ι₃)
        (s12 s12' s23 s23' : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12 s12 →
        IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12' s12' →
        IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 h23 s23 →
        IsCalibratedAffinePhysicalArrow C2 C3 rho3 E3 phi3 psi3 h23' s23' →
        h12.base 0 = 0 →
        CalibratedAffinePhysicalArrowGermEq C1 C2 (h12, s12) (h12', s12') →
        CalibratedAffinePhysicalArrowGermEq C2 C3 (h23, s23) (h23', s23') →
        CalibratedAffinePhysicalArrowGermEq C1 C3
          (h4CompAffHom C2 h12 h23, s23 * s12)
          (h4CompAffHom C2 h12' h23', s23' * s12'))) ∧
  -- (2) Nested finite-refinement restriction preserves IsRootedOpPhysicalComparisonV1.
  (∀ {Lam : ℂ} {ι κ α β α₁ β₁ : Type}
      [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {ref1 : α → ι} {ref2 : β → κ}
      {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
        (fun _ => c.affHom.base 0) rt),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      let x2 := c.affHom.base 0
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
      h4HasLocalSkyModuleDataV1 O1 0 → h4HasLocalSkyModuleDataV1 O2 x2 →
      h4HasLocalSkyModuleDataV1 O1' 0 → h4HasLocalSkyModuleDataV1 O2' x2 →
      h4IsOpRefinementNear O1 O1' ref1 0 → h4IsOpRefinementNear O2 O2' ref2 x2 →
      h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (ref1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 →
      h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (ref2 p.1, p.2)) →
      IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
        atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2.Vsrc j) →
      (∀ a, O1'.UY a ⊆ c.affHom.Vsrc (ref1 a)) →
      h4RootSliceStandardAtV1 Cs → h4RootSliceStandardAtV1 Ct →
      (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a → rs 0 (ref1 a) q) →
      (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b → rt x2 (ref2 b) q) →
      Cs.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
      Ct.flat x2 ((false, false), false) f1CalibratedConePt = O2.coneFrame x2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
      ∃ (c' : OpPhysicalComparison α β) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
        letI := fγ
        letI := fδ
        ∃ (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
            (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a))
          (Ct' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2)
            (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b))
          (old1 : γ → α₁) (old2 : δ → β₁) (hc'0 : c'.affHom.base 0 = x2),
          c'.affHom.base = c.affHom.base ∧
          c'.spin = c.spin ∧
          (∀ a b, c'.kOp a b = c.kOp (ref1 a) (ref2 b)) ∧
          (∀ a1 a2 b1 b2, c'.TOp a1 a2 b1 b2 = c.TOp (ref1 a1) (ref1 a2) (ref2 b1) (ref2 b2)) ∧
          (∀ a b, c'.FMod a b = c.FMod (ref1 a) (ref2 b)) ∧
          CalibratedAffinePhysicalArrowGermEq
            (opToCalibratedAffine O1') (opToCalibratedAffine O2')
            (c'.affHom, c'.spin)
            (h4CompAffHom C2 (h4CompAffHom C1 h_from1 c.affHom) h_to2, c.spin) ∧
          h4SameOriginalRootSliceV1 Cs Cs' old1 ∧
          (∀ a, Cs.index (old1 a) = ref1 (Cs'.index a)) ∧
          (∀ s, Cs'.flat s = Cs.flat 0) ∧
          (∀ b, Ct.index (old2 b) = ref2 (Ct'.index b)) ∧
          (∀ b, x2 ∈ Ct.X (old2 b) ∧ Ct'.V b ⊆ Ct.V (old2 b)) ∧
          (∀ b s, Ct'.standard b s = Ct.standard (old2 b) x2) ∧
          (∀ s, Ct'.flat s = Ct.flat x2) ∧
          (∀ b s q, (Ct'.line b).frame.relativeSquare (s, q) = (Ct.line (old2 b)).frame.relativeSquare (x2, q)) ∧
          (∀ b s, (Ct'.line b).frame.baseFrame s = (Ct.line (old2 b)).frame.baseFrame x2) ∧
          (∀ b s (hs : s ∈ Ct'.X b) p (hp : p ∈ h1SymbolCone (Ct'.V b)),
            ∃ (hs₀ : x2 ∈ Ct.X (old2 b)) (hp₀ : p ∈ h1SymbolCone (Ct.V (old2 b)))
              (e : H1RootGermV1 O2' x2 (Ct'.index b) p ≃ H1RootGermV1 O2 x2 (Ct.index (old2 b)) p),
              (∀ v, h1GermAngularReadV1 (Ct'.line b) s hs p hp v =
                h1GermAngularReadV1 (Ct.line (old2 b)) x2 hs₀ p hp₀ (e v)) ∧
              (∀ v : H1RootGermRepV1 O2' x2 (Ct'.index b) p,
                ∃ L : OpModDomLiftsInto O2 x2 (Ct.index (old2 b)) v.U v.W,
                  e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
              ∀ v : H1RootGermRepV1 O2 x2 (Ct.index (old2 b)) p,
                let U := v.U ∩ O2'.UOp (Ct'.index b)
                let W := v.W ∩ O2'.modDom x2 (Ct'.index b)
                ∃ (L : OpModDomLiftsInto O2' x2 (Ct'.index b) U W) (hW : p ∈ W)
                  (hv : opModIsAnalytic 0 W v.rep.val),
                  e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩) ∧
          IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c' Cs' (hc'0.symm ▸ Ct')) ∧
  -- (3) Nested finite-refinement restriction preserves OpPhysicalHomEquivV2 bidirectionally.
  (∀ {Lam : ℂ} {ι κ α β α₁ β₁ γ δ : Type}
      [Fintype α] [Fintype β] [Fintype α₁] [Fintype β₁] [Fintype γ] [Fintype δ]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1' : IndependentOperatorTuple α} {O2' : IndependentOperatorTuple β}
      {ref1 : α → ι} {ref2 : β → κ}
      {h_from1 : CalibratedAffineHom α ι} {h_to2 : CalibratedAffineHom κ β}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c1 c2 : OpPhysicalComparison ι κ} {c1' c2' : OpPhysicalComparison α β}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      {rs' : MPt → α → H3ModQ → Prop} {rt' : MPt → β → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
        (fun _ => c1.affHom.base 0) rt)
      (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁) (fun _ => O2)
        (fun _ => c2.affHom.base 0) rt)
      (Cs' : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt)) rs')
      (Ct1' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2')
        (fun _ => c1'.affHom.base 0) rt')
      (Ct2' : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2')
        (fun _ => c2'.affHom.base 0) rt'),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1' → IsIndependentOperatorObjectV2 Lam O2' →
      IsOpFiniteRefinementV2 O1 O1' ref1 → IsOpFiniteRefinementV2 O2 O2' ref2 →
      h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) →
      h4HasLocalSkyModuleDataV1 O2' (c1'.affHom.base 0) →
      h_from1.base = id → h_from1.Vsrc = O1'.UY → h_from1.f = (fun p => (ref1 p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1') C1 h_from1 →
      h_to2.base = id → h_to2.Vtgt = O2'.UY → h_to2.fInv = (fun p => (ref2 p.1, p.2)) →
      IsCalibratedAffineComparison C2 (opToCalibratedAffine O2') h_to2 →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (c1.affHom.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (c1.affHom.base 0) a b z) j ∈ h_to2.Vsrc j) →
      h4RootSliceStandardAtV1 Ct1 → h4RootSliceStandardAtV1 Ct1' →
      (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
      (∀ h0 : c1'.affHom.base 0 = c2'.affHom.base 0, h0 ▸ Ct1' = Ct2') →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
      IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c1' Cs' Ct1' →
      IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi c2' Cs' Ct2' →
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine O1') (opToCalibratedAffine O2')
        (c1'.affHom, c1'.spin)
        (h4CompAffHom C2 (h4CompAffHom C1 h_from1 c1.affHom) h_to2, c1.spin) →
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine O1') (opToCalibratedAffine O2')
        (c2'.affHom, c2'.spin)
        (h4CompAffHom C2 (h4CompAffHom C1 h_from1 c2.affHom) h_to2, c2.spin) →
      (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ OpPhysicalHomEquivV2 O1' O2' c1' c2')) ∧
  -- (4) Cross-refinement converse: OpPhysicalHomEquivV2 on common refinement implies original arrow germ equality.
  (∀ {Lam : ℂ} {ι κ : Type} {m n : ℕ}
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
      {r1C : Fin m → ι} {r2C : Fin n → κ}
      {h_from1C : CalibratedAffineHom (Fin m) ι} {h_to2C : CalibratedAffineHom κ (Fin n)}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {h1_O h2_O : CalibratedAffineHom ι κ} {s1 s2 : FullSpinGroup.Spin}
      {c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)},
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      IsIndependentOperatorObjectV2 Lam O1 → IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O1_C → IsIndependentOperatorObjectV2 Lam O2_C →
      IsOpFiniteRefinementV2 O1 O1_C r1C → IsOpFiniteRefinementV2 O2 O2_C r2C →
      h_from1C.base = id → h_from1C.Vsrc = O1_C.UY →
      h_from1C.f = (fun p => (r1C p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C →
      h_to2C.base = id → h_to2C.Vtgt = O2_C.UY →
      h_to2C.fInv = (fun p => (r2C p.1, p.2)) →
      IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C →
      (∀ a b z j, AtlasInChart O2.OY (O2.Q (h1_O.base 0) a b z) j →
        atlasCoord O2.phiY (O2.Q (h1_O.base 0) a b z) j ∈ h_to2C.Vsrc j) →
      IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O s1 →
      IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O s2 →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
        (c1_C.affHom, c1_C.spin)
        (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, s1) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
        (c2_C.affHom, c2_C.spin)
        (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, s2) →
      OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C →
      CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, s1) (h2_O, s2))

end ProjectiveTwistorEinsteinGerms.Cards

end
