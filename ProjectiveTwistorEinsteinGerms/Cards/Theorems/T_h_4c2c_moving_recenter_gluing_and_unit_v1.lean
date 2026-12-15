module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H1a2): Moving-Basepoint Root Transport `transportedRootAt`,
Direct Composite Physicality `h4CompAffHom`, Canonically Recentered Glued `FMod2_x2`, and `P = 1`
Consistency (`T_h_4c2c_moving_recenter_gluing_and_unit_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY 3 registered `D_*` cards;
single public proposition) for ALL `Lam : ℂ` (including `Lam = 0`, zero division by `Lam`, zero
legacy predicates) completing Clause (1) of S2 from the outputs of `H1a1`:

- Constant-in-`s` root-atlas transport `C2_pb` (`transportedRootAt C2_x2 C2_pb`), preserving
  `h4RootSliceStandardAtV1` and the calibrated cone framing;
- Direct `IsCalibratedAffinePhysicalArrow` for the composite `h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom`;
- Glued module maps `M2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 g2_pb c2.kOp c2.TOp C2_pb C3_x3`
  with universal `h4GluedSliceWindowSlitMarkComparisonV1 R FMod2_x2`;
- Rooted physical comparison `IsRootedOpPhysicalComparisonV1` for `c2_rec`, `uniqueCompIso`, and
  `P = 1` (`OpNormalizedCompIsoV2 ... (fun _ _ => f1ZOne)`) consistency against any supplied `c2_given`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H1a2): moving-basepoint root transport `transportedRootAt`,
direct physicality of `h4CompAffHom`, canonically recentered glued `FMod2_x2`, and `P = 1`
consistency against any `c2_given` across all `Lam : ℂ`. -/
def T_h_4c2c_moving_recenter_gluing_and_unit_v1 : Prop :=
  let uniqueCompIso :=
    fun {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
        (cA cB : OpPhysicalComparison ι κ) =>
      OpPhysicalHomEquivV2 O1 O2 cA cB ∧
      ∀ P P' : ι → κ → F1ZSym,
        OpNormalizedCompIsoV2 O1 O2 cA cB P →
        OpNormalizedCompIsoV2 O1 O2 cA cB P' →
        ∃ W_eq : ι → κ → Set F1PhasePt,
          (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
            W_eq i j ⊆ opCompDtgt O1 O2 cA.affHom i j ∩ opCompDtgt O1 O2 cB.affHom i j ∧
            f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
          (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
            t' ≠ 0 →
            let p := O1.Q 0 ab1 ab2 z
            let p' := O2.Q (cA.affHom.base 0) ab1' ab2' z'
            AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
            atlasCoord O1.phiY p i ∈ cA.affHom.Vsrc i →
            atlasCoord O1.phiY p i ∈ cB.affHom.Vsrc i →
            atlasCoord O2.phiY p' j ∈ cA.affHom.Vtgt j →
            atlasCoord O2.phiY p' j ∈ cB.affHom.Vtgt j →
            AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY cA.affHom.Vsrc cA.affHom.f p p' →
            AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY cB.affHom.Vsrc cB.affHom.f p p' →
            f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_eq i j)
  let transportedRootAt :=
    fun {ι α : Type} [Fintype α]
        {O O_pb : IndependentOperatorTuple ι}
        {x0 : MPt} {r r_pb : MPt → ι → H3ModQ → Prop}
        (C_x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => x0) r)
        (C_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O_pb)
          (fun _ => (0 : MPt)) r_pb) =>
      (∀ a, C_pb.index a = C_x.index a ∧ C_pb.V a = C_x.V a ∧
        ((0 : MPt) ∈ C_pb.X a ↔ x0 ∈ C_x.X a)) ∧
      (∀ a, C_pb.standard a 0 = C_x.standard a x0) ∧
      C_pb.flat 0 = C_x.flat x0 ∧
      (∀ a q, (C_pb.line a).frame.line (0, q) = (C_x.line a).frame.line (x0, q) ∧
        (C_pb.line a).frame.relativeSquare (0, q) = (C_x.line a).frame.relativeSquare (x0, q)) ∧
      (∀ a, (C_pb.line a).frame.baseFrame 0 = (C_x.line a).frame.baseFrame x0)
  ∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ α₂₀ α₃₀ : Type}
      [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
      [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₂₀] [Fintype α₃₀]
      {O1 : IndependentOperatorTuple ι₁}
      {O2 : IndependentOperatorTuple ι₂}
      {O3 : IndependentOperatorTuple ι₃}
      {rho2 rho3 : ℝ}
      {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
      {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
      {K_AB : FullSpinGroup.Spin}
      {r1 : MPt → ι₁ → H3ModQ → Prop}
      {r2₀ : MPt → ι₂ → H3ModQ → Prop} {r3₀ : MPt → ι₃ → H3ModQ → Prop}
      {r2x : MPt → ι₂ → H3ModQ → Prop} {r3x : MPt → ι₃ → H3ModQ → Prop}
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
      (C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂₀) (fun _ => O2) (fun _ => (0 : MPt)) r2₀)
      (C3_y3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃₀) (fun _ => O3)
        (fun _ => c2.affHom.base 0) r3₀)
      (C2_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O2)
        (fun _ => c1.affHom.base 0) r2x)
      (C3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3)
        (fun _ => c2.affHom.base (c1.affHom.base 0)) r3x),
      let x2 : MPt := c1.affHom.base 0
      let x3 : MPt := c2.affHom.base x2
      let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 c1.affHom.base
      let g2_pb : CalibratedAffineHom ι₂ ι₃ :=
        { c2.affHom with base := fun u => c2.affHom.base (c1.affHom.base u) }
      let h_comp : CalibratedAffineHom ι₁ ι₃ :=
        h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O2_pb →
      IsIndependentOperatorObjectV2 Lam O3 →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 C1 C2_x2 →
      IsRootedOpPhysicalComparisonV1 O2 O3 rho3 E3 phi3 psi3 c2 C2_0 C3_y3 →
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 g2_pb K_AB →
      h4HasLocalSkyModuleDataV1 O2_pb 0 →
      h4HasLocalSkyModuleDataV1 O3 x3 →
      h4c2c_chartsCoverSky O2_pb 0 id g2_pb.Vsrc →
      h4c2c_chartsCoverSky O3 x3 id g2_pb.Vtgt →
      (∀ᶠ u in 𝓝 (0 : MPt),
        h4c2c_affineSkyMapAt (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) g2_pb u) →
      h4RootSliceStandardAtV1 C2_x2 → h4RootSliceStandardAtV1 C3_x3 →
      (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j → r2x x2 j q) →
      (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom x3 k → r3x x3 k q) →
      C2_x2.flat x2 ((false, false), false) f1CalibratedConePt = O2.coneFrame x2 →
      C3_x3.flat x3 ((false, false), false) f1CalibratedConePt = O3.coneFrame x3 →
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h_comp K_AB ∧
      ∃ C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ : MPt => O2_pb)
          (fun _ => (0 : MPt)) (fun _ j q => r2x x2 j q),
        transportedRootAt C2_x2 C2_pb ∧
        h4RootSliceStandardAtV1 C2_pb ∧
        C2_pb.flat 0 ((false, false), false) f1CalibratedConePt = O2_pb.coneFrame 0 ∧
        ∃ M2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 g2_pb c2.kOp c2.TOp C2_pb C3_x3,
          let FMod2_x2 := Classical.choose (Classical.choose_spec M2)
          let c2_rec : OpPhysicalComparison ι₂ ι₃ :=
            ⟨g2_pb, K_AB, c2.kOp, c2.TOp, FMod2_x2⟩
          (∀ R : H4RootedPhysicalSliceWindowV1 (h := g2_pb) (k := c2.kOp) C2_pb C3_x3,
            h4GluedSliceWindowSlitMarkComparisonV1 R FMod2_x2) ∧
          (∀ (c2_given : OpPhysicalComparison ι₂ ι₃) (hc2g0 : c2_given.affHom.base 0 = x3),
            c2_given.affHom = g2_pb → c2_given.spin = K_AB →
            c2_given.kOp = c2.kOp → c2_given.TOp = c2.TOp →
            IsRootedOpPhysicalComparisonV1 O2_pb O3 rho3 E3 phi3 psi3
              c2_given C2_pb
              ((show c2.affHom.base (c1.affHom.base 0) = c2_given.affHom.base 0 from hc2g0.symm) ▸ C3_x3) →
            IsRootedOpPhysicalComparisonV1 O2_pb O3 rho3 E3 phi3 psi3 c2_rec C2_pb C3_x3 ∧
            uniqueCompIso O2_pb O3 c2_rec c2_given ∧
            OpNormalizedCompIsoV2 O2_pb O3 c2_rec c2_given (fun _ _ => f1ZOne))

end ProjectiveTwistorEinsteinGerms.Cards

end
