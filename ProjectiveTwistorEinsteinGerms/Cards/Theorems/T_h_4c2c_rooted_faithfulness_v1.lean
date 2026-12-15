module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

/-!
# Appendix H.4 Block C2c: Unconditional Unrefined Faithfulness, Exact Counit Uniqueness, and
Equivalence Relation for Rooted Physical Operator Comparisons (`T_h_4c2c_rooted_faithfulness_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; single proposition) closing unrefined
full-spin physical Hom faithfulness directly on `IsRootedOpPhysicalComparisonV1` with ZERO
`h4HasOrder0SymbolLaw` hypothesis and ZERO raw `opModGen0` frame clause (manuscript H.4 L4756):

1. **Unconditional rooted faithfulness**: two `IsRootedOpPhysicalComparisonV1` comparisons
   `c1, c2 : OpPhysicalComparison ι κ` sharing the target slit-projective calibration atlas `Ct`
   when `c1.affHom.base 0 = c2.affHom.base 0` satisfy `OpPhysicalHomEquivV2 O1 O2 c1 c2` if and
   only if their underlying calibrated affine full-spin arrows agree as germs
   (`CalibratedAffinePhysicalArrowGermEq`, retaining the nontrivial central spin
   `FullSpinGroup.central ≠ 1`).
2. **Exact counit uniqueness**: any two normalized comparison isomorphisms `P, P'` between
   `c1` and `c2` agree on a sky-covering conic open germ neighborhood `W_eq i j`.
3. **Equivalence relation**: `OpPhysicalHomEquivV2` is reflexive, symmetric, and transitive on
   `IsRootedOpPhysicalComparisonV1`.
4. **Invariance under `OpNormalizedCompIsoV2`**: whenever `c1` satisfies
   `IsRootedOpPhysicalComparisonV1`, `c2.FMod` preserves analyticity on `OpCompModPair`, and
   `OpPhysicalHomEquivV2 O1 O2 c1 c2` holds, `c2.FMod` automatically satisfies
   `h4GluedSliceWindowSlitMarkComparisonV1 R2 c2.FMod` on every rooted slice window `R2` for `c2`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- Appendix H.4 Block C2c: unconditional unrefined faithfulness (`OpPhysicalHomEquivV2 ↔
CalibratedAffinePhysicalArrowGermEq`), exact normalized-unitary counit uniqueness, and
reflexivity/symmetry/transitivity of `OpPhysicalHomEquivV2` on `IsRootedOpPhysicalComparisonV1`. -/
def T_h_4c2c_rooted_faithfulness_v1 : Prop :=
  -- (1) Unconditional unrefined rooted faithfulness.
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c1 c2 : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c1.affHom.base 0) rt)
      (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c2.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) →
      h4RootSliceStandardAtV1 Ct1 →
      (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
      (OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔
        CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine O1) (opToCalibratedAffine O2)
          (c1.affHom, c1.spin) (c2.affHom, c2.spin))) ∧
  -- (2) Exact normalized-unitary counit uniqueness on a sky-covering conic open neighborhood.
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c1 c2 : OpPhysicalComparison ι κ} {P P' : ι → κ → F1ZSym}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c1.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      OpNormalizedCompIsoV2 O1 O2 c1 c2 P →
      OpNormalizedCompIsoV2 O1 O2 c1 c2 P' →
      ∃ W_eq : ι → κ → Set F1PhasePt,
        (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
          W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
          f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
        (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
          t' ≠ 0 →
          let p := O1.Q 0 ab1 ab2 z
          let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
          AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
          atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i →
          atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
          atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j →
          atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
          f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_eq i j)) ∧
  -- (3) Reflexivity, symmetry, and transitivity of `OpPhysicalHomEquivV2` on rooted comparisons.
  ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c Cs Ct →
      OpPhysicalHomEquivV2 O1 O2 c c) ∧
   (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c1 c2 : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c1.affHom.base 0) rt)
      (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c2.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 →
      OpPhysicalHomEquivV2 O1 O2 c2 c1) ∧
   (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c1 c2 c3 : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c1.affHom.base 0) rt)
      (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c2.affHom.base 0) rt)
      (Ct3 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c3.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c2 Cs Ct2 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c3 Cs Ct3 →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 →
      OpPhysicalHomEquivV2 O1 O2 c2 c3 →
      OpPhysicalHomEquivV2 O1 O2 c1 c3)) ∧
  -- (4) Invariance of rooted slit-mark comparison under `OpNormalizedCompIsoV2` (`OpPhysicalHomEquivV2`).
  (∀ {Lam : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {c1 c2 : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs)
      (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c1.affHom.base 0) rt)
      (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2)
        (fun _ => c2.affHom.base 0) rt),
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      h4HasLocalSkyModuleDataV1 O2 (c1.affHom.base 0) →
      (∀ h0 : c1.affHom.base 0 = c2.affHom.base 0, h0 ▸ Ct1 = Ct2) →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho E phi psi c1 Cs Ct1 →
      (∀ i j W_src W_tgt, OpCompModPair O1 O2 c2.affHom i j W_src W_tgt →
        ∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (c2.FMod i j v)) →
      OpPhysicalHomEquivV2 O1 O2 c1 c2 →
      ∀ R2 : H4RootedPhysicalSliceWindowV1 (h := c2.affHom) (k := c2.kOp) Cs Ct2,
        h4GluedSliceWindowSlitMarkComparisonV1 R2 c2.FMod)

end ProjectiveTwistorEinsteinGerms.Cards

end