module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c (S2 Helper C1): Clause (1) Moving-Basepoint Recentering,
Double-Shift Spin Admission, and Decoupled `c2_rec` Rooted Validity
(`T_h_4c2c_moving_recenter_valid_helper_v1`)

Pure statement helper card (zero `Mathlib`, `source`, or `T_*` imports; imports ONLY the 4
registered `D_*` cards; single public proposition) packaging Clause (1) of
`T_h_4c2c_moving_rooted_composition_and_coherence_v1` verbatim — including the decoupled
moved-sky chart-coverage validity implication for `c2_rec` — so the top-level S2 milestone proof
`S_h_4c2c_moving_rooted_composition_and_coherence_v1_v1` stays strictly `< 19 MiB` `.olean.private`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper C1): Clause (1) of S2 (moving-basepoint recentering,
transport, §8.3 double-shift spin admission, direct composite physicality, decoupled moved-sky
chart-coverage rooted validity for `c2_rec`, and `P = 1` consistency against any `c2_given`)
across all `Lam : ℂ`. -/
def T_h_4c2c_moving_recenter_valid_helper_v1 : Prop :=
  let calPullbackAdm :=
    fun {ι : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι) (g hN : MetricField) (ρ : ℝ)
        (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point) =>
      IsCanonicalNormalChartOf Λ g hN ρ E φ ψ ∧
      ∀ (F : Point → Point) (A : FullSpinGroup.Spin),
        AnalyticAt ℂ F 0 →
        ψ (F 0) ∈ Metric.ball (0 : Point) ρ →
        φ (ψ (F 0)) = F 0 →
        HasFDerivAt F
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (F 0)) * E (ψ (F 0))) *
            FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
        IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C) ∧
        CalibratedAffineRecovers (calibratedAffineBasePullback F C)
          (ActualNonlinearMetricPullback.pullback F g)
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
  ∀ {Lam : ℂ} {ι₂ ι₃ α₂₀ α₃₀ : Type}
      [Fintype ι₂] [Fintype ι₃] [Fintype α₂₀] [Fintype α₃₀]
      {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
      {g2 g3 hN2 hN3 : MetricField} {rho2 rho3 : ℝ}
      {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
      {c2 : OpPhysicalComparison ι₂ ι₃}
      {r2₀ : MPt → ι₂ → H3ModQ → Prop} {r3₀ : MPt → ι₃ → H3ModQ → Prop}
      (C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂₀) (fun _ => O2) (fun _ => (0 : MPt)) r2₀)
      (C3_y3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃₀) (fun _ => O3)
        (fun _ => c2.affHom.base 0) r3₀),
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O3 →
      CalibratedAffineRecovers (opToCalibratedAffine O2) g2 →
      CalibratedAffineRecovers (opToCalibratedAffine O3) g3 →
      calPullbackAdm Lam (opToCalibratedAffine O2) g2 hN2 rho2 E2 phi2 psi2 →
      calPullbackAdm Lam (opToCalibratedAffine O3) g3 hN3 rho3 E3 phi3 psi3 →
      h4HasLocalSkyModuleDataV1 O3 (c2.affHom.base 0) →
      (∀ᶠ u in 𝓝 (c2.affHom.base 0), h4MovingAffineClockAtV1 O3 u) →
      IsRootedOpPhysicalComparisonV1 O2 O3 rho3 E3 phi3 psi3 c2 C2_0 C3_y3 →
      ∃ δ > 0, δ ≤ rho2 ∧
        ∀ {ι₁ α₁ α₂ α₃ : Type} [Fintype ι₁] [Fintype α₁] [Fintype α₂] [Fintype α₃]
          {O1 : IndependentOperatorTuple ι₁} {c1 : OpPhysicalComparison ι₁ ι₂}
          {r1 : MPt → ι₁ → H3ModQ → Prop}
          {r2x : MPt → ι₂ → H3ModQ → Prop}
          {r3x : MPt → ι₃ → H3ModQ → Prop}
          (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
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
          psi2 x2 ∈ Metric.ball (0 : Point) δ →
          h4RootSliceStandardAtV1 C2_x2 → h4RootSliceStandardAtV1 C3_x3 →
          (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j → r2x x2 j q) →
          (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom x3 k → r3x x3 k q) →
          C2_x2.flat x2 ((false, false), false) f1CalibratedConePt = O2.coneFrame x2 →
          C3_x3.flat x3 ((false, false), false) f1CalibratedConePt = O3.coneFrame x3 →
          IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 C1 C2_x2 →
          IsIndependentOperatorObjectV2 Lam O2_pb ∧
          opToCalibratedAffine O2_pb =
            calibratedAffineBasePullback c1.affHom.base (opToCalibratedAffine O2) ∧
          h4HasLocalSkyModuleDataV1 O3 x3 ∧
          (∀ᶠ u in 𝓝 x3, h4MovingAffineClockAtV1 O3 u) ∧
          (∀ j k,
            opCompPhaseMap O2_pb g2_pb j k = opCompPhaseMap O2 c2.affHom j k ∧
            opCompDtgt O2_pb O3 g2_pb j k = opCompDtgt O2 O3 c2.affHom j k ∧
            opCompModDsrcV2 O2_pb O3 g2_pb j k = h4ModSrcAtV1 O2 O3 c2.affHom x2 j k ∧
            opCompModDtgtV2 O2_pb O3 g2_pb j k = h4ModTgtAtV1 O2 O3 c2.affHom x2 j k) ∧
          ∃ (c_end : Point) (K_AB : FullSpinGroup.Spin)
            (C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ : MPt => O2_pb)
              (fun _ => (0 : MPt)) (fun _ j q => r2x x2 j q)),
            -- Unique §8.3 double-shift spin label K_AB = K * c2.spin * c1.spin and physicality.
            (∀ (c' : Point) (s' : FullSpinGroup.Spin),
              IsArrowComposite hN3 rho3 E3 (psi3 (c2.affHom.base 0)) c2.spin (psi2 x2) c1.spin c' s' →
              c' = c_end ∧ s' = K_AB) ∧
            IsArrowComposite hN3 rho3 E3 (psi3 (c2.affHom.base 0)) c2.spin (psi2 x2) c1.spin c_end K_AB ∧
            c_end = psi3 x3 ∧ c_end ∈ Metric.ball (0 : Point) rho3 ∧ phi3 c_end = x3 ∧
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine O2_pb) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 g2_pb K_AB ∧
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h_comp K_AB ∧
            -- Transported original root atlas on O2_pb at 0.
            transportedRootAt C2_x2 C2_pb ∧
            h4RootSliceStandardAtV1 C2_pb ∧
            C2_pb.flat 0 ((false, false), false) f1CalibratedConePt = O2_pb.coneFrame 0 ∧
            -- Canonically recentered module maps keeping c2.kOp and c2.TOp verbatim.
            ∃ M2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 g2_pb c2.kOp c2.TOp C2_pb C3_x3,
              let FMod2_x2 := Classical.choose (Classical.choose_spec M2)
              let c2_rec : OpPhysicalComparison ι₂ ι₃ :=
                ⟨g2_pb, K_AB, c2.kOp, c2.TOp, FMod2_x2⟩
              (∀ R : H4RootedPhysicalSliceWindowV1 (h := g2_pb) (k := c2.kOp) C2_pb C3_x3,
                h4GluedSliceWindowSlitMarkComparisonV1 R FMod2_x2) ∧
              -- Decoupled rooted physical comparison validity of c2_rec under moved-sky chart coverage.
              ((∀ ab1 ab2 z j, AtlasInChart O2.OY (O2.Q x2 ab1 ab2 z) j →
                  atlasCoord O2.phiY (O2.Q x2 ab1 ab2 z) j ∈ c2.affHom.Vsrc j) →
               (∀ ab1' ab2' z' k, AtlasInChart O3.OY (O3.Q x3 ab1' ab2' z') k →
                  atlasCoord O3.phiY (O3.Q x3 ab1' ab2' z') k ∈ c2.affHom.Vtgt k) →
               IsRootedOpPhysicalComparisonV1 O2_pb O3 rho3 E3 phi3 psi3 c2_rec C2_pb C3_x3) ∧
              -- Consistency with ANY supplied moving comparison on (O2_pb, O3) with same (g2_pb, kOp, TOp),
              -- in particular c2 itself when x2 = 0.
              (∀ (c2_given : OpPhysicalComparison ι₂ ι₃) (hc2g0 : c2_given.affHom.base 0 = x3),
                c2_given.affHom = g2_pb → c2_given.spin = K_AB →
                c2_given.kOp = c2.kOp → c2_given.TOp = c2.TOp →
                IsRootedOpPhysicalComparisonV1 O2_pb O3 rho3 E3 phi3 psi3
                  c2_given C2_pb
                  ((show c2.affHom.base (c1.affHom.base 0) = c2_given.affHom.base 0 from hc2g0.symm) ▸ C3_x3) →
                uniqueCompIso O2_pb O3 c2_rec c2_given ∧
                OpNormalizedCompIsoV2 O2_pb O3 c2_rec c2_given (fun _ _ => f1ZOne))

end ProjectiveTwistorEinsteinGerms.Cards

end
