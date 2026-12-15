module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c (S2 Helper H3): Moving-Basepoint Composite Refinement Assembly
(`T_h_4c2c_moving_comp_refinement_assembly_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY the 4 registered
`D_*` cards from `stmt-v002`; zero dependency on S4 / `D_j_6e_shared_beta_v1`; single public
proposition) proving full **Clauses (2a) and (2b)** of
`T_h_4c2c_moving_rooted_composition_and_coherence_v1` across all `Lam : ℂ` (including `Lam = 0`,
arbitrary moving `x2 = c1.affHom.base 0`, `x3 = c2.affHom.base x2`, and non-saturated moving
recentered second arrow `g2_pb`), and exposing the exact inline `opCompDtgt` domain-inclusion
guards on `mid` (`j6eCompDomainGuard` for S4) in both clauses:

1. **Clause (2a)** (canonically recentered `FMod2_x2`): from two arbitrary moving rooted
   comparisons `c1 : O1 → O2` and `c2 : O2 → O3` with admissible normal charts, chooses uniform
   `δ > 0` (`δ ≤ rho2`) BEFORE `(O1, c1)` and constructs finite refinements `(O1', O3')` covering
   both `O3.Q 0` and `O3.Q x3`, anchored original-root slices `(C1', C3')`, full spin `K_AB`,
   composite representative `c3` (`c3.FMod = FMod2_x2 ∘ c1.FMod`), full
   `IsRootedOpPhysicalComparisonV1`, universal `h4GluedSliceWindowSlitMarkComparisonV1`, and the
   exact `opCompDtgt` domain inclusions on `mid`.
2. **Clause (2b)** (literal supplied `c2_x2.FMod`): when `c2_x2 : O2_pb → O3` is already given
   on the recentered source `O2_pb`, constructs `(O1', O3')`, `(C1', C3')`, literal composite
   `c3` (`c3.FMod = c2_x2.FMod ∘ c1.FMod`), full `IsRootedOpPhysicalComparisonV1`, universal
   `h4GluedSliceWindowSlitMarkComparisonV1`, and the exact `opCompDtgt` domain inclusions on `mid`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Appendix H.4 Block C2c (S2 Helper H3): full Clauses (2a) and (2b) of S2 plus inline
`opCompDtgt` domain inclusions on `mid` for S4 across all `Lam : ℂ`. -/
def T_h_4c2c_moving_comp_refinement_assembly_v1 : Prop :=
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
  let sameOriginalRootAt :=
    fun {ι κ α β : Type} [Fintype α] [Fintype β]
        {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ}
        {x0 : MPt} {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
        (C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x0) rs)
        (N : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => R) (fun _ => x0) rt)
        (old : β → α) (ref : κ → ι) =>
      (∀ a, C.index (old a) = ref (N.index a)) ∧
      (∀ a, x0 ∈ C.X (old a) ∧ N.V a ⊆ C.V (old a)) ∧
      (∀ a, N.X a = Set.univ) ∧
      (∀ a s, N.standard a s = C.standard (old a) x0) ∧
      (∀ s, N.flat s = C.flat x0) ∧
      (∀ a s q, (N.line a).frame.line (s, q) = (C.line (old a)).frame.line (x0, q)) ∧
      (∀ a s q, (N.line a).frame.relativeSquare (s, q) =
        (C.line (old a)).frame.relativeSquare (x0, q)) ∧
      (∀ a s, (N.line a).frame.baseFrame s = (C.line (old a)).frame.baseFrame x0) ∧
      ∀ a s (hs : s ∈ N.X a) p (hp : p ∈ h1SymbolCone (N.V a)),
        ∃ (hs₀ : x0 ∈ C.X (old a)) (hp₀ : p ∈ h1SymbolCone (C.V (old a)))
          (e : H1RootGermV1 R x0 (N.index a) p ≃ H1RootGermV1 O x0 (C.index (old a)) p),
          (∀ v, h1GermAngularReadV1 (N.line a) s hs p hp v =
            h1GermAngularReadV1 (C.line (old a)) x0 hs₀ p hp₀ (e v)) ∧
          (∀ v : H1RootGermRepV1 R x0 (N.index a) p,
            ∃ L : OpModDomLiftsInto O x0 (C.index (old a)) v.U v.W,
              e (Quot.mk _ v) = Quot.mk _ ⟨v.U, v.W, L, v.at_point, v.rep⟩) ∧
          ∀ v : H1RootGermRepV1 O x0 (C.index (old a)) p,
            let U := v.U ∩ R.UOp (N.index a)
            let W := v.W ∩ R.modDom x0 (N.index a)
            ∃ (L : OpModDomLiftsInto R x0 (N.index a) U W) (hW : p ∈ W)
              (hv : opModIsAnalytic 0 W v.rep.val),
              e.symm (Quot.mk _ v) = Quot.mk _ ⟨U, W, L, hW, ⟨v.rep.val, hv⟩⟩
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
  -- (2a) From two arbitrary given moving rooted comparisons c1 : O1 → O2 and c2 : O2 → O3.
  (∀ {Lam : ℂ} {ι₂ ι₃ α₂₀ α₃₀ : Type}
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
          IsIndependentOperatorObjectV2 Lam O1 →
          psi2 x2 ∈ Metric.ball (0 : Point) δ →
          h4RootSliceStandardAtV1 C1 → h4RootSliceStandardAtV1 C2_x2 → h4RootSliceStandardAtV1 C3_x3 →
          (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i → r1 0 i q) →
          (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j → r2x x2 j q) →
          (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom x3 k → r3x x3 k q) →
          C1.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
          C2_x2.flat x2 ((false, false), false) f1CalibratedConePt = O2.coneFrame x2 →
          C3_x3.flat x3 ((false, false), false) f1CalibratedConePt = O3.coneFrame x3 →
          IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 C1 C2_x2 →
          ∃ (K_AB : FullSpinGroup.Spin)
            (C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ : MPt => O2_pb)
              (fun _ => (0 : MPt)) (fun _ j q => r2x x2 j q))
            (M2 : h4HasSliceGluedModuleMapsV1 O2_pb O3 g2_pb c2.kOp c2.TOp C2_pb C3_x3)
            (m n : ℕ)
            (O1' : IndependentOperatorTuple (Fin m)) (O3' : IndependentOperatorTuple (Fin n))
            (p1 : Fin m → ι₁) (p3 : Fin n → ι₃) (mid : Fin n → ι₂)
            (h_from1 : CalibratedAffineHom (Fin m) ι₁) (h_to3 : CalibratedAffineHom ι₃ (Fin n))
            (c3 : OpPhysicalComparison (Fin m) (Fin n))
            (γ₁ γ₃ : Type) (fγ₁ : Fintype γ₁) (fγ₃ : Fintype γ₃),
            letI := fγ₁
            letI := fγ₃
            let FMod2_x2 := Classical.choose (Classical.choose_spec M2)
            let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
              ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
            let keep3 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
              ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom x3 b
            ∃ (C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ : MPt => O1')
                (fun _ => (0 : MPt)) keep1)
              (C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ : MPt => O3')
                (fun _ => x3) keep3)
              (old1 : γ₁ → α₁) (old3 : γ₃ → α₃) (h30 : c3.affHom.base 0 = x3),
              transportedRootAt C2_x2 C2_pb ∧
              IsArrowComposite hN3 rho3 E3 (psi3 (c2.affHom.base 0)) c2.spin (psi2 x2) c1.spin
                (psi3 x3) K_AB ∧
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3
                (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom) K_AB ∧
              IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O3' ∧
              IsOpFiniteRefinementV2 O1 O1' p1 ∧ IsOpFiniteRefinementV2 O3 O3' p3 ∧
              h4HasLocalSkyModuleDataV1 O3' x3 ∧ h4IsOpRefinementNear O3 O3' p3 x3 ∧
              h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
              h_from1.f = (fun p => (p1 p.1, p.2)) ∧
              IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 ∧
              (∃ h_to1 : CalibratedAffineHom ι₁ (Fin m), h_to1.base = id ∧
                IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O1') h_to1 ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine O1') (opToCalibratedAffine O1')
                  (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_to1)
                  (idCalibratedAffineHom (opToCalibratedAffine O1'))) ∧
              h_to3.base = id ∧ h_to3.Vtgt = O3'.UY ∧
              h_to3.fInv = (fun p => (p3 p.1, p.2)) ∧
              IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3 ∧
              (∀ a b z j, AtlasInChart O3.OY (O3.Q x3 a b z) j →
                atlasCoord O3.phiY (O3.Q x3 a b z) j ∈ h_to3.Vsrc j) ∧
              (∃ h_from3 : CalibratedAffineHom (Fin n) ι₃, h_from3.base = id ∧
                IsCalibratedAffineComparison (opToCalibratedAffine O3') (opToCalibratedAffine O3) h_from3 ∧
                CalibratedAffineComparisonGermEq (opToCalibratedAffine O3') (opToCalibratedAffine O3')
                  (h4CompAffHom (opToCalibratedAffine O3) h_from3 h_to3)
                  (idCalibratedAffineHom (opToCalibratedAffine O3'))) ∧
              h4SameOriginalRootSliceV1 C1 C1' old1 ∧
              sameOriginalRootAt C1 C1' old1 p1 ∧
              sameOriginalRootAt C3_x3 C3' old3 p3 ∧
              C1'.flat 0 ((false, false), false) f1CalibratedConePt = O1'.coneFrame 0 ∧
              C3'.flat x3 ((false, false), false) f1CalibratedConePt = O3'.coneFrame x3 ∧
              -- Explicit composite representative formulas.
              c3.affHom.base = (fun u => c2.affHom.base (c1.affHom.base u)) ∧
              c3.spin = K_AB ∧
              (∀ a b, c3.kOp a b = c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)) ∧
              (∀ a1 a2 b1 b2, c3.TOp a1 a2 b1 b2 =
                f1ZProd 0 0
                  (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2)))
                  (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))) ∧
              (∀ a b, c3.FMod a b = FMod2_x2 (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)) ∧
              -- Physical lift, full rooted comparison, and universal slit-mark comparison.
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O1') (opToCalibratedAffine O3')
                (c3.affHom, c3.spin)
                (h4CompAffHom (opToCalibratedAffine O3)
                  (h4CompAffHom (opToCalibratedAffine O1) h_from1
                    (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom))
                  h_to3, K_AB) ∧
              IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c3 C1' (h30.symm ▸ C3') ∧
              (∀ R : H4RootedPhysicalSliceWindowV1 (h := c3.affHom) (k := c3.kOp) C1' (h30.symm ▸ C3'),
                h4GluedSliceWindowSlitMarkComparisonV1 R c3.FMod) ∧
              -- Explicit inline `opCompDtgt` domain inclusions on `mid` (for S4 `j6eCompDomainGuard`).
              (∀ a b,
                opCompDtgt O1' O3' c3.affHom a b ⊆ opCompDtgt O2_pb O3 g2_pb (mid b) (p3 b) ∧
                Set.MapsTo (opCompPhaseMap O2_pb g2_pb (mid b) (p3 b))
                  (opCompDtgt O1' O3' c3.affHom a b)
                  (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b)))) ∧
  -- (2b) Direct literal module composition c3.FMod = c2_x2.FMod ∘ c1.FMod when the second arrow
  --      c2_x2 is already given on the recentered source O2_pb at x2 → x3.
  (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₂ α₃ : Type}
      [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype α₁] [Fintype α₂] [Fintype α₃]
      {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
      {O3 : IndependentOperatorTuple ι₃}
      {rho2 rho3 : ℝ}
      {E2 E3 : Point → Matrix Index Index ℂ} {phi2 psi2 phi3 psi3 : Point → Point}
      {c1 : OpPhysicalComparison ι₁ ι₂} {c2_x2 : OpPhysicalComparison ι₂ ι₃}
      {r1 : MPt → ι₁ → H3ModQ → Prop}
      {r2x : MPt → ι₂ → H3ModQ → Prop}
      {r3x : MPt → ι₃ → H3ModQ → Prop}
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ : MPt => O1) (fun _ => (0 : MPt)) r1)
      (C2_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ : MPt => O2)
        (fun _ => c1.affHom.base 0) r2x)
      (C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂)
        (fun _ : MPt => h4ReindexPointV1 O2 c1.affHom.base) (fun _ => (0 : MPt))
        (fun _ j q => r2x (c1.affHom.base 0) j q))
      (C3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ : MPt => O3)
        (fun _ => c2_x2.affHom.base 0) r3x),
      let x2 : MPt := c1.affHom.base 0
      let x3 : MPt := c2_x2.affHom.base 0
      let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 c1.affHom.base
      let c1_pb_hom : CalibratedAffineHom ι₁ ι₂ := { c1.affHom with base := id }
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      IsIndependentOperatorObjectV2 Lam O3 →
      IsIndependentOperatorObjectV2 Lam O2_pb →
      h4HasLocalSkyModuleDataV1 O3 x3 →
      (∀ᶠ u in 𝓝 x3, h4MovingAffineClockAtV1 O3 u) →
      h4RootSliceStandardAtV1 C1 → h4RootSliceStandardAtV1 C2_x2 →
      h4RootSliceStandardAtV1 C2_pb → h4RootSliceStandardAtV1 C3_x3 →
      (∀ i q, ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i → r1 0 i q) →
      (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j → r2x x2 j q) →
      (∀ k q, ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom x3 k → r3x x3 k q) →
      C1.flat 0 ((false, false), false) f1CalibratedConePt = O1.coneFrame 0 →
      C2_x2.flat x2 ((false, false), false) f1CalibratedConePt = O2.coneFrame x2 →
      C2_pb.flat 0 ((false, false), false) f1CalibratedConePt = O2_pb.coneFrame 0 →
      C3_x3.flat x3 ((false, false), false) f1CalibratedConePt = O3.coneFrame x3 →
      transportedRootAt C2_x2 C2_pb →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c1 C1 C2_x2 →
      IsRootedOpPhysicalComparisonV1 O2_pb O3 rho3 E3 phi3 psi3 c2_x2 C2_pb C3_x3 →
      ∃ (m n : ℕ)
        (O1' : IndependentOperatorTuple (Fin m)) (O3' : IndependentOperatorTuple (Fin n))
        (p1 : Fin m → ι₁) (p3 : Fin n → ι₃) (mid : Fin n → ι₂)
        (h_from1 : CalibratedAffineHom (Fin m) ι₁) (h_to3 : CalibratedAffineHom ι₃ (Fin n))
        (c3 : OpPhysicalComparison (Fin m) (Fin n))
        (γ₁ γ₃ : Type) (fγ₁ : Fintype γ₁) (fγ₃ : Fintype γ₃),
        letI := fγ₁
        letI := fγ₃
        let keep1 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
          ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom 0 a
        let keep3 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
          ((q 0, q 1), (1 : ℂ)) ∈ O3'.modDom x3 b
        ∃ (C1' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₁) (fun _ => O1')
            (fun _ => (0 : MPt)) keep1)
          (C3' : H1SlitProjectiveCalibrationAtlasV1 (α := γ₃) (fun _ => O3')
            (fun _ => x3) keep3)
          (old1 : γ₁ → α₁) (old3 : γ₃ → α₃) (h30 : c3.affHom.base 0 = x3),
          IsCalibratedAffinePhysicalArrow
            (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3
            (h4CompAffHom (opToCalibratedAffine O2_pb) c1_pb_hom c2_x2.affHom) c2_x2.spin ∧
          IsIndependentOperatorObjectV2 Lam O1' ∧ IsIndependentOperatorObjectV2 Lam O3' ∧
          IsOpFiniteRefinementV2 O1 O1' p1 ∧ IsOpFiniteRefinementV2 O3 O3' p3 ∧
          h4HasLocalSkyModuleDataV1 O3' x3 ∧ h4IsOpRefinementNear O3 O3' p3 x3 ∧
          h_from1.base = id ∧ h_from1.Vsrc = O1'.UY ∧
          h_from1.f = (fun p => (p1 p.1, p.2)) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O1') (opToCalibratedAffine O1) h_from1 ∧
          h_to3.base = id ∧ h_to3.Vtgt = O3'.UY ∧
          h_to3.fInv = (fun p => (p3 p.1, p.2)) ∧
          IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3') h_to3 ∧
          (∀ a b z j, AtlasInChart O3.OY (O3.Q x3 a b z) j →
            atlasCoord O3.phiY (O3.Q x3 a b z) j ∈ h_to3.Vsrc j) ∧
          h4SameOriginalRootSliceV1 C1 C1' old1 ∧
          sameOriginalRootAt C1 C1' old1 p1 ∧
          sameOriginalRootAt C3_x3 C3' old3 p3 ∧
          c3.affHom.base = c2_x2.affHom.base ∧
          c3.spin = c2_x2.spin ∧
          (∀ a b, c3.kOp a b = c2_x2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)) ∧
          (∀ a1 a2 b1 b2, c3.TOp a1 a2 b1 b2 =
            f1ZProd 0 0
              (c2_x2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2)))
              (c2_x2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))) ∧
          (∀ a b, c3.FMod a b = c2_x2.FMod (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)) ∧
          CalibratedAffinePhysicalArrowGermEq
            (opToCalibratedAffine O1') (opToCalibratedAffine O3')
            (c3.affHom, c3.spin)
            (h4CompAffHom (opToCalibratedAffine O3)
              (h4CompAffHom (opToCalibratedAffine O1) h_from1
                (h4CompAffHom (opToCalibratedAffine O2_pb) c1_pb_hom c2_x2.affHom))
              h_to3, c2_x2.spin) ∧
          IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c3 C1' (h30.symm ▸ C3') ∧
          (∀ R : H4RootedPhysicalSliceWindowV1 (h := c3.affHom) (k := c3.kOp) C1' (h30.symm ▸ C3'),
            h4GluedSliceWindowSlitMarkComparisonV1 R c3.FMod) ∧
          -- Explicit inline `opCompDtgt` domain inclusions on `mid` (for S4 `j6eCompDomainGuard`).
          (∀ a b,
            opCompDtgt O1' O3' c3.affHom a b ⊆ opCompDtgt O2_pb O3 c2_x2.affHom (mid b) (p3 b) ∧
            Set.MapsTo (opCompPhaseMap O2_pb c2_x2.affHom (mid b) (p3 b))
              (opCompDtgt O1' O3' c3.affHom a b)
              (opCompDtgt O1 O2 c1.affHom (p1 a) (mid b))))

end ProjectiveTwistorEinsteinGerms.Cards

end
