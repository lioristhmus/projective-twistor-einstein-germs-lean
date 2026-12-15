module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c: Common-Refinement Restriction Compatibility, Cross-Refinement Descent,
Unconditional Full-Spin Physical Hom Bijection, and Counit / Composition Naturality
(`T_h_4c2c_common_refinement_and_hom_bijection_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) closing Theorem H.4's
common-refinement physical Hom descent and unconditional full-spin physical Hom bijection directly
on `IsRootedOpPhysicalComparisonV1` for ALL `Lam : ℂ` (including `Lam = 0`, zero division by `Λ`),
with ZERO `h4HasOrder0SymbolLaw` hypothesis, ZERO `IsOpPhysicalComparisonV2` hypothesis, and ZERO
raw `opModGen0` frame clause (manuscript Definition H.1 L4557, L4567 and Theorem H.4 L4727–4760):

1. **Common-refinement existence & restriction compatibility for `IsRootedOpPhysicalComparisonV1`**:
   - (1a) **Nested finite-refinement restriction compatibility**: any `IsRootedOpPhysicalComparisonV1`
     between independently admitted `O1, O2` restricts literally (`kOp`, `TOp`, `FMod`, `spin`) to
     any finite refinement `(O1', O2')` preserving full `IsRootedOpPhysicalComparisonV1` (retaining
     original source/target slit-root slices at `0` and moving `x2 = c.affHom.base 0`) and preserving
     `OpPhysicalHomEquivV2` bidirectionally (with full `FMod` intertwining and central Spin `(-1,-1)`
     fidelity).
   - (1b) **Cross-refinement common-refinement descent (forward + converse)**: two rooted physical
     comparisons `c1` (on finite refinements `O1_A, O2_A` of `O1, O2`) and `c2` (on possibly
     different finite refinements `O1_B, O2_B` of `O1, O2`) anchored to the same original endpoint
     root calibrations `oldS, oldT` induce the same `CalibratedAffinePhysicalArrowGermEq` (same
     calibrated-affine germ and same full spin in `SL_2 × SL_2`) if and only if they restrict to
     full `IsRootedOpPhysicalComparisonV1` comparisons `c1_C, c2_C` on a common finite refinement
     `(O1_C, O2_C)` related by an explicit `OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C` witness.
2. **Unconditional existence lift (surjectivity) & explicit full-spin physical Hom bijection**:
   - (2a) **Surjectivity**: every calibrated-affine physical arrow `(h, A)` (including moving
     basepoints `h.base 0 ≠ 0` and arbitrary `A : FullSpinGroup.Spin` including
     `FullSpinGroup.central = (-1, -1)`) lifts to a full `IsRootedOpPhysicalComparisonV1` on a
     finite refinement `(O1', O2')` with sky-covering anchored slit-projective root atlases.
   - (2b) **Explicit `Equiv` bijection**: proves that `CommonRefOpEquiv` (requiring genuine
     `IsRootedOpPhysicalComparisonV1` common-refinement witnesses and `OpPhysicalHomEquivV2`) and
     `CalibratedAffinePhysicalArrowGermEq` are genuine equivalence relations, constructs the explicit
     forgetful bijection `e : QRootedOpRef ≃ QCalAff`, characterizes `e` and `CommonRefOpEquiv`
     bidirectionally, and explicitly separates `(h, 1)` from `(h, FullSpinGroup.central)` in BOTH
     quotients `QCalAff` and `QRootedOpRef`.
3. **Identity / central-spin distinction, composition naturality, and H.4 counit compatibility**:
   - (3a) On any admitted `O`, distinguishes `(id, 1)` and `(id, FullSpinGroup.central)` both in
     `QCalAff` and in any `QOp ≃ QCalAff` (in particular `QRootedOpRef`), proves
     `FullSpinGroup.central * FullSpinGroup.central = 1`, and produces a saturated finite refinement
     `R` carrying both `h4IdOpComparison R 1` and `h4IdOpComparison R FullSpinGroup.central` as full
     `IsRootedOpPhysicalComparisonV1` arrows with `¬ OpPhysicalHomEquivV2`.
   - (3b) Composition naturality: fixed-mark-first + moving-second quotient composition congruence,
     moving-first + fixed-second right-composition congruence, and operator-level rooted literal
     composition with associativity and left/right identity laws up to `OpPhysicalHomEquivV2`.
   - (3c) Universal metric-free direct quantizer `Q_C = Q(C)` (chosen from `C` alone before
     quantifying `O` with `opToCalibratedAffine O = C`), universal fixed-mark rooted physical
     counit `h4FixedRootChartSelectedPhysicalCounitV1` for ANY independently admitted `(O, Q_C)`
     linked by a calibrated-affine equivalence `(h_to, h_from)`, and genuine operator-level
     precomposition bijection `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ` on the exact Part 2 carrier
     types commuting with every Part 2 Hom-bijection `(eO, eQ)` and preserving central Spin
     `(-1, -1)` separation.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c: common-refinement restriction compatibility & cross-refinement descent
for `IsRootedOpPhysicalComparisonV1`, unconditional moving full-spin existence lift and explicit
`Equiv` bijection `QRootedOpRef ≃ QCalAff`, and compatibility with identity/central spin,
composition naturality, and the H.4 direct counit `O ≃ Q(F(O))`. -/
def T_h_4c2c_common_refinement_and_hom_bijection_v1 : Prop :=
  -- (1) Common-refinement existence & restriction compatibility for `IsRootedOpPhysicalComparisonV1`.
  (-- (1a.1) Nested finite-refinement restriction preserves `IsRootedOpPhysicalComparisonV1`.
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
          (∀ b s q, (Ct'.line b).frame.relativeSquare (s, q) =
            (Ct.line (old2 b)).frame.relativeSquare (x2, q)) ∧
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
   -- (1a.2) Nested finite-refinement restriction preserves `OpPhysicalHomEquivV2` bidirectionally.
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
   -- (1b.1) Cross-refinement common-refinement existence & `OpPhysicalHomEquivV2` descent (forward).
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
   -- (1b.2) Cross-refinement converse: `OpPhysicalHomEquivV2` on common refinement implies original arrow germ equality.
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
      CalibratedAffinePhysicalArrowGermEq C1 C2 (h1_O, s1) (h2_O, s2))) ∧
  -- (2) Unconditional existence lift (surjectivity) and explicit full-spin physical Hom bijection.
  (-- (2a) Unconditional moving full-spin existence lift to `IsRootedOpPhysicalComparisonV1`.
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
          IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 (hc0.symm ▸ N2)) ∧
   -- (2b) Genuine common-refinement equivalence relation and explicit `Equiv` bijection
   --      `QRootedOpRef ≃ QCalAff` (retaining central Spin `(-1, -1)` distinction in both quotients).
   (∀ {Lam : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
      (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
      (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
      (W2 : Set MPt)
      (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsOpen W2 →
      (∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u) →
      (∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
          f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
          O2.coneFrame x ≠ 0) ∧
        ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
      (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h A → h.base 0 ∈ W2) →
      let CalAff := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
        IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi q.1 q.2}
      let CalAffGermRel : CalAff → CalAff → Prop := fun q1 q2 =>
        CalibratedAffinePhysicalArrowGermEq C1 C2 q1.1 q2.1
      let QCalAff := Quot CalAffGermRel
      let RootedOpRef := {d : Σ (n1 n2 : ℕ),
          IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
          (Fin n1 → ι) × (Fin n2 → κ) ×
          CalibratedAffineHom (Fin n1) ι × CalibratedAffineHom κ (Fin n2) ×
          OpPhysicalComparison (Fin n1) (Fin n2) //
        let O1' := d.2.2.1
        let O2' := d.2.2.2.1
        let ref1 := d.2.2.2.2.1
        let ref2 := d.2.2.2.2.2.1
        let h_from1 := d.2.2.2.2.2.2.1
        let h_to2 := d.2.2.2.2.2.2.2.1
        let comp := d.2.2.2.2.2.2.2.2
        let x2 := comp.affHom.base 0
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
        (∃ (h_base : CalibratedAffineHom ι κ),
          IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h_base comp.spin ∧
          h_base.base 0 = x2 ∧
          CalibratedAffinePhysicalArrowGermEq
            (opToCalibratedAffine O1') (opToCalibratedAffine O2')
            (comp.affHom, comp.spin)
            (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h_base) h_to2, comp.spin)) ∧
        (∃ (hx2 : x2 ∈ W2) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
          letI := fγ
          letI := fδ
          let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
            (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
          let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
            (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
          let keep1 : MPt → Fin d.1 → H3ModQ → Prop := fun _ a q =>
            ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
          let keep2 : MPt → Fin d.2.1 → H3ModQ → Prop := fun _ b q =>
            ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
          ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.1 × α₀) (fun _ => O1)
              (fun _ => (0 : MPt)) keepS)
            (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.2.1 × β₀) (fun _ => O2)
              (fun _ => x2) keepT)
            (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1') (fun _ => (0 : MPt))
              keep1)
            (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2) keep2)
            (old1 : γ → Fin d.1 × α₀) (old2 : δ → Fin d.2.1 × β₀),
            h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
            h4AnchoredEndpointRootV1 (C := oldT x2 hx2) ref2 Ct ∧
            (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
            (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
            (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
            h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
            IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2)}
      let CommonRefOpEquiv : RootedOpRef → RootedOpRef → Prop := fun d1 d2 =>
        let O1_A := d1.1.2.2.1
        let O2_A := d1.1.2.2.2.1
        let r1A := d1.1.2.2.2.2.1
        let r2A := d1.1.2.2.2.2.2.1
        let c1 := d1.1.2.2.2.2.2.2.2.2
        let O1_B := d2.1.2.2.1
        let O2_B := d2.1.2.2.2.1
        let r1B := d2.1.2.2.2.2.1
        let r2B := d2.1.2.2.2.2.2.1
        let c2 := d2.1.2.2.2.2.2.2.2.2
        ∃ (m n : ℕ)
          (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
          (p1A : Fin m → Fin d1.1.1) (p2A : Fin n → Fin d1.1.2.1)
          (p1B : Fin m → Fin d2.1.1) (p2B : Fin n → Fin d2.1.2.1)
          (h_from1C : CalibratedAffineHom (Fin m) ι) (h_to2C : CalibratedAffineHom κ (Fin n))
          (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)),
          let r1C : Fin m → ι := r1A ∘ p1A
          let r2C : Fin n → κ := r2A ∘ p2A
          let x2 := c1.affHom.base 0
          IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
          IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
          IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
          h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
          h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
          h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
          h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
          IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
          (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
            atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
          c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
          (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
          (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
          (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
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
            O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
              O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
          (∀ h1_O,
            IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
              (c1.affHom, c1.spin)
              (h4CompAffHom C2 (h4CompAffHom C1 d1.1.2.2.2.2.2.2.1 h1_O) d1.1.2.2.2.2.2.2.2.1,
                c1.spin) →
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
              (c1_C.affHom, c1_C.spin)
              (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin)) ∧
          (∀ h2_O,
            IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
              (c2.affHom, c2.spin)
              (h4CompAffHom C2 (h4CompAffHom C1 d2.1.2.2.2.2.2.2.1 h2_O) d2.1.2.2.2.2.2.2.2.1,
                c2.spin) →
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
              (c2_C.affHom, c2_C.spin)
              (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin)) ∧
          (∃ (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
            letI := fγC
            letI := fδC
            ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C) (fun _ => (0 : MPt))
                (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
              (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
                (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
              (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
              IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
              IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C)) ∧
          OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C
      let QRootedOpRef := Quot CommonRefOpEquiv
      Equivalence CommonRefOpEquiv ∧
      Equivalence CalAffGermRel ∧
      ∃ e : QRootedOpRef ≃ QCalAff,
        (∀ (d : RootedOpRef) (q : CalAff),
          e (Quot.mk _ d) = Quot.mk _ q ↔
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
              (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
              (h4CompAffHom C2 (h4CompAffHom C1 d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                q.1.2)) ∧
        (∀ d1 d2 : RootedOpRef,
          CommonRefOpEquiv d1 d2 ↔ e (Quot.mk _ d1) = e (Quot.mk _ d2)) ∧
        (∀ (h : CalibratedAffineHom ι κ)
          (h1 : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h 1)
          (hC : IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h FullSpinGroup.central),
          (Quot.mk CalAffGermRel ⟨(h, 1), h1⟩ : QCalAff) ≠
            Quot.mk CalAffGermRel ⟨(h, FullSpinGroup.central), hC⟩ ∧
          e.symm (Quot.mk CalAffGermRel ⟨(h, 1), h1⟩) ≠
            e.symm (Quot.mk CalAffGermRel ⟨(h, FullSpinGroup.central), hC⟩)) ∧
        FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin))) ∧
  -- (3) Identity / central-spin distinction, composition naturality, and H.4 counit compatibility.
  (-- (3a) Identity vs central-spin twist distinction on `QRootedOpRef ≃ QCalAff` and saturated `h4IdOpComparison`.
   (∀ {Lam : ℂ} {ι α₀ : Type} [Fintype α₀]
      (O : IndependentOperatorTuple ι)
      (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
      (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0),
      let C := opToCalibratedAffine O
      IsIndependentOperatorObjectV2 Lam O →
      IsCalibratedAffinePhysicalArrow C C rho E phi psi (idCalibratedAffineHom C) 1 →
      let CalAff := {q : CalibratedAffineHom ι ι × FullSpinGroup.Spin //
        IsCalibratedAffinePhysicalArrow C C rho E phi psi q.1 q.2}
      let QCalAff := Quot (fun q1 q2 : CalAff => CalibratedAffinePhysicalArrowGermEq C C q1.1 q2.1)
      ∃ (hId1 : IsCalibratedAffinePhysicalArrow C C rho E phi psi (idCalibratedAffineHom C) 1)
        (hIdC : IsCalibratedAffinePhysicalArrow C C rho E phi psi
          (idCalibratedAffineHom C) FullSpinGroup.central),
        (Quot.mk (fun q1 q2 : CalAff => CalibratedAffinePhysicalArrowGermEq C C q1.1 q2.1)
          ⟨(idCalibratedAffineHom C, 1), hId1⟩ : QCalAff) ≠
        Quot.mk _ ⟨(idCalibratedAffineHom C, FullSpinGroup.central), hIdC⟩ ∧
        FullSpinGroup.central * FullSpinGroup.central = (1 : FullSpinGroup.Spin) ∧
        (∀ (QOp : Type) (e : QOp ≃ QCalAff),
          e.symm (Quot.mk _ ⟨(idCalibratedAffineHom C, 1), hId1⟩) ≠
          e.symm (Quot.mk _ ⟨(idCalibratedAffineHom C, FullSpinGroup.central), hIdC⟩)) ∧
        (∃ (n : ℕ) (R : IndependentOperatorTuple (Fin n)) (ref : Fin n → ι)
          (γ : Type) (fγ : Fintype γ),
          letI := fγ
          let keepS : MPt → ι → H3ModQ → Prop := fun _ i q =>
            (∃ a, ref a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom 0 i
          let keepR : MPt → Fin n → H3ModQ → Prop := fun _ a q =>
            ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 a
          ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × α₀) (fun _ => O)
              (fun _ => (0 : MPt)) keepS)
            (CR : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => R) (fun _ => (0 : MPt))
              keepR)
            (oldR : γ → Fin n × α₀),
            IsIndependentOperatorObjectV2 Lam R ∧
            IsOpFiniteRefinementV2 O R ref ∧
            h4AnchoredEndpointRootV1 (C := oldS) ref Cs ∧
            h4SameOriginalRootSliceV1 Cs CR oldR ∧
            IsRootedOpPhysicalComparisonV1 R R rho E phi psi (h4IdOpComparison R 1) CR CR ∧
            IsRootedOpPhysicalComparisonV1 R R rho E phi psi
              (h4IdOpComparison R FullSpinGroup.central) CR CR ∧
            ¬ OpPhysicalHomEquivV2 R R (h4IdOpComparison R 1)
                (h4IdOpComparison R FullSpinGroup.central))) ∧
   -- (3b) Composition naturality: fixed-mark-first + moving-second congruence, moving-first + fixed-second
   --      right congruence, and operator-level rooted composition / associativity / unit laws.
   ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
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
          (h4CompAffHom C2 h12' h23', s23' * s12')) ∧
    (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ : Type}
      (O1 : IndependentOperatorTuple ι₁) (O2 : IndependentOperatorTuple ι₂)
      (O3 : IndependentOperatorTuple ι₃)
      (rho2 : ℝ) (E2 : Point → Matrix Index Index ℂ) (phi2 psi2 : Point → Point),
      let C1 := opToCalibratedAffine O1
      let C2 := opToCalibratedAffine O2
      let C3 := opToCalibratedAffine O3
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O3 →
      ∀ (h12 h12' : CalibratedAffineHom ι₁ ι₂) (h23 : CalibratedAffineHom ι₂ ι₃)
        (s12 s12' s23 : FullSpinGroup.Spin),
        IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12 s12 →
        IsCalibratedAffinePhysicalArrow C1 C2 rho2 E2 phi2 psi2 h12' s12' →
        h23.base = id →
        IsCalibratedAffineComparison C2 C3 h23 →
        (∀ a b z j, AtlasInChart O2.OY (O2.Q (h12.base 0) a b z) j →
          atlasCoord O2.phiY (O2.Q (h12.base 0) a b z) j ∈ h23.Vsrc j) →
        CalibratedAffinePhysicalArrowGermEq C1 C2 (h12, s12) (h12', s12') →
        CalibratedAffinePhysicalArrowGermEq C1 C3
          (h4CompAffHom C2 h12 h23, s23 * s12)
          (h4CompAffHom C2 h12' h23, s23 * s12')) ∧
    -- Operator-level rooted literal composition on a finite refinement, plus associativity & unit laws.
    ((∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type}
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
        OpPhysicalHomEquivV2 O1 O2 cR c)))) ∧
   -- (3c) Universal direct quantizer `Q(C)`, universal fixed-mark rooted physical counit for any
   --      independently admitted `(O, Q_C)`, and genuine operator-level naturality on exact Part 2
   --      quotient carriers `QRootedOpRef` and `QCalAff`.
   (-- (3c.1) Universal direct quantizer `Q_C = Q(C)` depending ONLY on `C` (quantified before `O`),
    --        carrying the H.4 fixed-mark rooted physical counit for every admitted `O` over `C`.
    (∀ {Lam : ℂ} {ι : Type} (C : CalibratedAffineTuple ι),
       IsCalibratedAffineObject Lam C →
       ∃ (n : ℕ) (Q_C : IndependentOperatorTuple (Fin n))
         (h_to : CalibratedAffineHom ι (Fin n)) (h_from : CalibratedAffineHom (Fin n) ι)
         (oldQ : H4OriginalRootAtEndpointV1 (α := Fin n) Q_C 0),
         let C_Q := opToCalibratedAffine Q_C
         IsIndependentOperatorObjectV2 Lam Q_C ∧
         Q_C.e0 = C.e0 ∧ Q_C.beta0 = C.beta0 ∧
         h_to.base = id ∧ h_from.base = id ∧
         IsCalibratedAffineComparison C C_Q h_to ∧
         IsCalibratedAffineComparison C_Q C h_from ∧
         CalibratedAffineComparisonGermEq C C
           (h4CompAffHom C_Q h_to h_from) (idCalibratedAffineHom C) ∧
         CalibratedAffineComparisonGermEq C_Q C_Q
           (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Q) ∧
         (∀ {α₀ : Type} [Fintype α₀]
            (O : IndependentOperatorTuple ι)
            (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O 0),
            IsIndependentOperatorObjectV2 Lam O →
            opToCalibratedAffine O = C →
            h4FixedRootChartSelectedPhysicalCounitV1 Lam O Q_C 1 (fun _ => 1) id id
              h_to h_from (fun _ => 0) (fun _ => 0) oldS.atlas oldQ.atlas)) ∧
    -- (3c.2) Universal fixed-mark rooted physical counit for ANY two independently admitted
    --        operator objects `(O, Q_C)` linked by a fixed-mark calibrated-affine equivalence.
    (∀ {Lam : ℂ} {ι μ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
       (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
       (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
       (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
       (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι),
       let C := opToCalibratedAffine O
       let C_Q := opToCalibratedAffine Q_C
       IsIndependentOperatorObjectV2 Lam O →
       IsIndependentOperatorObjectV2 Lam Q_C →
       IsCalibratedAffineComparison C C_Q h_to →
       IsCalibratedAffineComparison C_Q C h_from →
       (h_from.base ∘ h_to.base) =ᶠ[𝓝 (0 : MPt)] id →
       (h_to.base ∘ h_from.base) =ᶠ[𝓝 (0 : MPt)] id →
       h4FixedRootChartSelectedPhysicalCounitV1 Lam O Q_C 1 (fun _ => 1) id id
         h_to h_from (fun _ => 0) (fun _ => 0) oldO.atlas oldQ.atlas) ∧
    -- (3c.3) Genuine operator-level precomposition bijection `Φ_op : QRootedOpRefO ≃ QRootedOpRefQ`
    --        on the EXACT Part 2 carrier types `QRootedOpRef` and `QCalAff`, commuting with every
    --        Part 2 Hom-bijection `(eO, eQ)` and preserving central Spin `(-1, -1)` separation.
    (∀ {Lam : ℂ} {ι μ κ α₀ β₀ γ₀ : Type} [Fintype α₀] [Fintype β₀] [Fintype γ₀]
       (O : IndependentOperatorTuple ι) (Q_C : IndependentOperatorTuple μ)
       (O2 : IndependentOperatorTuple κ)
       (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
       (oldO : H4OriginalRootAtEndpointV1 (α := α₀) O 0)
       (oldQ : H4OriginalRootAtEndpointV1 (α := β₀) Q_C 0)
       (W2 : Set MPt)
       (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := γ₀) O2 x)
       (h_to : CalibratedAffineHom ι μ) (h_from : CalibratedAffineHom μ ι),
       let C := opToCalibratedAffine O
       let C_Q := opToCalibratedAffine Q_C
       let C2 := opToCalibratedAffine O2
       IsIndependentOperatorObjectV2 Lam O →
       IsIndependentOperatorObjectV2 Lam Q_C →
       IsIndependentOperatorObjectV2 Lam O2 →
       h_to.base = id → h_from.base = id →
       IsCalibratedAffineComparison C C_Q h_to →
       IsCalibratedAffineComparison C_Q C h_from →
       CalibratedAffineComparisonGermEq C C
         (h4CompAffHom C_Q h_to h_from) (idCalibratedAffineHom C) →
       CalibratedAffineComparisonGermEq C_Q C_Q
         (h4CompAffHom C h_from h_to) (idCalibratedAffineHom C_Q) →
       IsOpen W2 →
       (∀ x ∈ W2, h4HasLocalSkyModuleDataV1 O2 x ∧ ∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O2 u) →
       (∃ f₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
         (∀ x ∈ W2, f1IsConeLocalSystemIso (O2.coneLocSys x) f1TrivialConeLocalSystem (f₂ x) ∧
           f₂ x ((false, false), false) f1CalibratedConePt = O2.coneFrame x ∧
           O2.coneFrame x ≠ 0) ∧
         ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂ x I z) W2) →
       (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
         IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h A → h.base 0 ∈ W2) →
       (∀ (h : CalibratedAffineHom μ κ) (A : FullSpinGroup.Spin),
         IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi h A → h.base 0 ∈ W2) →
       let CalAffO := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
         IsCalibratedAffinePhysicalArrow C C2 rho E phi psi q.1 q.2}
       let CalAffGermRelO : CalAffO → CalAffO → Prop := fun q1 q2 =>
         CalibratedAffinePhysicalArrowGermEq C C2 q1.1 q2.1
       let QCalAffO := Quot CalAffGermRelO
       let CalAffQ := {q : CalibratedAffineHom μ κ × FullSpinGroup.Spin //
         IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi q.1 q.2}
       let CalAffGermRelQ : CalAffQ → CalAffQ → Prop := fun q1 q2 =>
         CalibratedAffinePhysicalArrowGermEq C_Q C2 q1.1 q2.1
       let QCalAffQ := Quot CalAffGermRelQ
       let mkRootedOpRef : ∀ {ν α' : Type} [Fintype α']
           (O1 : IndependentOperatorTuple ν),
           H4OriginalRootAtEndpointV1 (α := α') O1 0 → Type :=
         fun {ν α'} fα' O1 oldS =>
           letI := fα'
           let C1 := opToCalibratedAffine O1
           {d : Σ (n1 n2 : ℕ),
              IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
              (Fin n1 → ν) × (Fin n2 → κ) ×
              CalibratedAffineHom (Fin n1) ν × CalibratedAffineHom κ (Fin n2) ×
              OpPhysicalComparison (Fin n1) (Fin n2) //
            let O1' := d.2.2.1
            let O2' := d.2.2.2.1
            let ref1 := d.2.2.2.2.1
            let ref2 := d.2.2.2.2.2.1
            let h_from1 := d.2.2.2.2.2.2.1
            let h_to2 := d.2.2.2.2.2.2.2.1
            let comp := d.2.2.2.2.2.2.2.2
            let x2 := comp.affHom.base 0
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
            (∃ (h_base : CalibratedAffineHom ν κ),
              IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h_base comp.spin ∧
              h_base.base 0 = x2 ∧
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O1') (opToCalibratedAffine O2')
                (comp.affHom, comp.spin)
                (h4CompAffHom C2 (h4CompAffHom C1 h_from1 h_base) h_to2, comp.spin)) ∧
            (∃ (hx2 : x2 ∈ W2) (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
              letI := fγ
              letI := fδ
              let keepS : MPt → ν → H3ModQ → Prop := fun _ i q =>
                (∃ a, ref1 a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i
              let keepT : MPt → κ → H3ModQ → Prop := fun _ j q =>
                (∃ b, ref2 b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j
              let keep1 : MPt → Fin d.1 → H3ModQ → Prop := fun _ a q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
              let keep2 : MPt → Fin d.2.1 → H3ModQ → Prop := fun _ b q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom x2 b
              ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.1 × α') (fun _ => O1)
                  (fun _ => (0 : MPt)) keepS)
                (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.2.1 × γ₀) (fun _ => O2)
                  (fun _ => x2) keepT)
                (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O1')
                  (fun _ => (0 : MPt)) keep1)
                (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O2') (fun _ => x2)
                  keep2)
                (old1 : γ → Fin d.1 × α') (old2 : δ → Fin d.2.1 × γ₀),
                h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
                h4AnchoredEndpointRootV1 (C := oldT x2 hx2) ref2 Ct ∧
                (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
                (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
                (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
                h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
                IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2)}
       let mkCommonRefOpEquiv : ∀ {ν α' : Type} [Fintype α']
           (O1 : IndependentOperatorTuple ν)
           (oldS : H4OriginalRootAtEndpointV1 (α := α') O1 0),
           mkRootedOpRef O1 oldS → mkRootedOpRef O1 oldS → Prop :=
         fun {ν _} _ O1 _ d1 d2 =>
           let C1 := opToCalibratedAffine O1
           let O1_A := d1.1.2.2.1
           let O2_A := d1.1.2.2.2.1
           let r1A := d1.1.2.2.2.2.1
           let r2A := d1.1.2.2.2.2.2.1
           let c1 := d1.1.2.2.2.2.2.2.2.2
           let O1_B := d2.1.2.2.1
           let O2_B := d2.1.2.2.2.1
           let r1B := d2.1.2.2.2.2.1
           let r2B := d2.1.2.2.2.2.2.1
           let c2 := d2.1.2.2.2.2.2.2.2.2
           ∃ (m n : ℕ)
             (O1_C : IndependentOperatorTuple (Fin m)) (O2_C : IndependentOperatorTuple (Fin n))
             (p1A : Fin m → Fin d1.1.1) (p2A : Fin n → Fin d1.1.2.1)
             (p1B : Fin m → Fin d2.1.1) (p2B : Fin n → Fin d2.1.2.1)
             (h_from1C : CalibratedAffineHom (Fin m) ν) (h_to2C : CalibratedAffineHom κ (Fin n))
             (c1_C c2_C : OpPhysicalComparison (Fin m) (Fin n)),
             let r1C : Fin m → ν := r1A ∘ p1A
             let r2C : Fin n → κ := r2A ∘ p2A
             let x2 := c1.affHom.base 0
             IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O2_C ∧
             IsOpFiniteRefinementV2 O1 O1_C r1C ∧ IsOpFiniteRefinementV2 O2 O2_C r2C ∧
             IsOpFiniteRefinementV2 O1_A O1_C p1A ∧ IsOpFiniteRefinementV2 O2_A O2_C p2A ∧
             h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
             h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
             IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
             h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
             h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
             IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
             (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
               atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
             c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
             (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
             (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
             (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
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
               O2.tauMod (c2.affHom.base 0) (r2C b) (r2B (p2B b)) ∘ c2.FMod (p1B a) (p2B b) ∘
                 O1.tauMod 0 (r1B (p1B a)) (r1C a)) ∧
             (∀ h1_O,
               IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h1_O c1.spin →
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1_A) (opToCalibratedAffine O2_A)
                 (c1.affHom, c1.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 d1.1.2.2.2.2.2.2.1 h1_O) d1.1.2.2.2.2.2.2.2.1,
                   c1.spin) →
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                 (c1_C.affHom, c1_C.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h1_O) h_to2C, c1.spin)) ∧
             (∀ h2_O,
               IsCalibratedAffinePhysicalArrow C1 C2 rho E phi psi h2_O c2.spin →
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1_B) (opToCalibratedAffine O2_B)
                 (c2.affHom, c2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 d2.1.2.2.2.2.2.2.1 h2_O) d2.1.2.2.2.2.2.2.2.1,
                   c2.spin) →
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C)
                 (c2_C.affHom, c2_C.spin)
                 (h4CompAffHom C2 (h4CompAffHom C1 h_from1C h2_O) h_to2C, c2.spin)) ∧
             (∃ (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
               letI := fγC
               letI := fδC
               ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C)
                   (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
                 (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O2_C) (fun _ => x2)
                   (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
                 (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
                 IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C
                   (h1C0.symm ▸ Ct_C) ∧
                 IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C
                   (h2C0.symm ▸ Ct_C)) ∧
             OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C
       let RootedOpRefO := mkRootedOpRef O oldO
       let CommonRefOpEquivO := mkCommonRefOpEquiv O oldO
       let QRootedOpRefO := Quot CommonRefOpEquivO
       let RootedOpRefQ := mkRootedOpRef Q_C oldQ
       let CommonRefOpEquivQ := mkCommonRefOpEquiv Q_C oldQ
       let QRootedOpRefQ := Quot CommonRefOpEquivQ
       ∃ (Φ_cal : QCalAffO ≃ QCalAffQ) (Φ_op : QRootedOpRefO ≃ QRootedOpRefQ),
         (∀ (q : CalAffO),
           ∃ hq : IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi
               (h4CompAffHom C h_from q.1.1) q.1.2,
             Φ_cal (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C h_from q.1.1, q.1.2), hq⟩) ∧
         (∀ (q : CalAffQ),
           ∃ hq : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi
               (h4CompAffHom C_Q h_to q.1.1) q.1.2,
             Φ_cal.symm (Quot.mk _ q) = Quot.mk _ ⟨(h4CompAffHom C_Q h_to q.1.1, q.1.2), hq⟩) ∧
         (∀ (dO : RootedOpRefO) (dQ : RootedOpRefQ),
           Φ_op (Quot.mk _ dO) = Quot.mk _ dQ ↔
             ∃ (hO : CalibratedAffineHom ι κ),
               IsCalibratedAffinePhysicalArrow C C2 rho E phi psi hO dO.1.2.2.2.2.2.2.2.2.spin ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine dO.1.2.2.1) (opToCalibratedAffine dO.1.2.2.2.1)
                 (dO.1.2.2.2.2.2.2.2.2.affHom, dO.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C dO.1.2.2.2.2.2.2.1 hO) dO.1.2.2.2.2.2.2.2.1,
                   dO.1.2.2.2.2.2.2.2.2.spin) ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine dQ.1.2.2.1) (opToCalibratedAffine dQ.1.2.2.2.1)
                 (dQ.1.2.2.2.2.2.2.2.2.affHom, dQ.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2
                   (h4CompAffHom C_Q dQ.1.2.2.2.2.2.2.1 (h4CompAffHom C h_from hO))
                   dQ.1.2.2.2.2.2.2.2.1,
                   dO.1.2.2.2.2.2.2.2.2.spin)) ∧
         (∀ (dQ : RootedOpRefQ) (dO : RootedOpRefO),
           Φ_op.symm (Quot.mk _ dQ) = Quot.mk _ dO ↔
             ∃ (hQ : CalibratedAffineHom μ κ),
               IsCalibratedAffinePhysicalArrow C_Q C2 rho E phi psi hQ dQ.1.2.2.2.2.2.2.2.2.spin ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine dQ.1.2.2.1) (opToCalibratedAffine dQ.1.2.2.2.1)
                 (dQ.1.2.2.2.2.2.2.2.2.affHom, dQ.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C_Q dQ.1.2.2.2.2.2.2.1 hQ) dQ.1.2.2.2.2.2.2.2.1,
                   dQ.1.2.2.2.2.2.2.2.2.spin) ∧
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine dO.1.2.2.1) (opToCalibratedAffine dO.1.2.2.2.1)
                 (dO.1.2.2.2.2.2.2.2.2.affHom, dO.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2
                   (h4CompAffHom C dO.1.2.2.2.2.2.2.1 (h4CompAffHom C_Q h_to hQ))
                   dO.1.2.2.2.2.2.2.2.1,
                   dQ.1.2.2.2.2.2.2.2.2.spin)) ∧
         (∀ (h : CalibratedAffineHom ι κ)
           (h1 : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h 1)
           (hC : IsCalibratedAffinePhysicalArrow C C2 rho E phi psi h FullSpinGroup.central)
           (d1 dC : RootedOpRefO),
           CalibratedAffinePhysicalArrowGermEq
             (opToCalibratedAffine d1.1.2.2.1) (opToCalibratedAffine d1.1.2.2.2.1)
             (d1.1.2.2.2.2.2.2.2.2.affHom, d1.1.2.2.2.2.2.2.2.2.spin)
             (h4CompAffHom C2 (h4CompAffHom C d1.1.2.2.2.2.2.2.1 h) d1.1.2.2.2.2.2.2.2.1, 1) →
           CalibratedAffinePhysicalArrowGermEq
             (opToCalibratedAffine dC.1.2.2.1) (opToCalibratedAffine dC.1.2.2.2.1)
             (dC.1.2.2.2.2.2.2.2.2.affHom, dC.1.2.2.2.2.2.2.2.2.spin)
             (h4CompAffHom C2 (h4CompAffHom C dC.1.2.2.2.2.2.2.1 h) dC.1.2.2.2.2.2.2.2.1,
               FullSpinGroup.central) →
           (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩ : QCalAffO) ≠
             Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩ ∧
           Φ_cal (Quot.mk CalAffGermRelO ⟨(h, 1), h1⟩) ≠
             Φ_cal (Quot.mk CalAffGermRelO ⟨(h, FullSpinGroup.central), hC⟩) ∧
           (Quot.mk CommonRefOpEquivO d1 : QRootedOpRefO) ≠ Quot.mk CommonRefOpEquivO dC ∧
           Φ_op (Quot.mk CommonRefOpEquivO d1) ≠ Φ_op (Quot.mk CommonRefOpEquivO dC)) ∧
         (∀ (eO : QRootedOpRefO ≃ QCalAffO) (eQ : QRootedOpRefQ ≃ QCalAffQ),
           (∀ (d : RootedOpRefO) (q : CalAffO),
             eO (Quot.mk _ d) = Quot.mk _ q ↔
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                 (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                   q.1.2)) →
           (∀ (d : RootedOpRefQ) (q : CalAffQ),
             eQ (Quot.mk _ d) = Quot.mk _ q ↔
               CalibratedAffinePhysicalArrowGermEq
                 (opToCalibratedAffine d.1.2.2.1) (opToCalibratedAffine d.1.2.2.2.1)
                 (d.1.2.2.2.2.2.2.2.2.affHom, d.1.2.2.2.2.2.2.2.2.spin)
                 (h4CompAffHom C2 (h4CompAffHom C_Q d.1.2.2.2.2.2.2.1 q.1.1) d.1.2.2.2.2.2.2.2.1,
                   q.1.2)) →
           ∀ z : QRootedOpRefO, eQ (Φ_op z) = Φ_cal (eO z)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
