module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

/-!
# Appendix H.4 Block C2c (S2): Moving-Basepoint Rooted Physical Operator Composition,
Selected-Lift Equivalence, Moving Inverse, Curved Associativity, and Conditioned Finite
Diagram Coherence (`T_h_4c2c_moving_rooted_composition_and_coherence_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY 4 registered `D_*` cards;
single public proposition) closing Paper 1 v1.1 `T_9_12` Audit Item S2
(manuscript
§8.3 L1625–1715, Theorem G.5 L4454–4506, Appendix H.4 / Theorem H.4 L4703–4761) for ALL
`Lam : ℂ` (including `Lam = 0`, zero division by `Lam`, zero `h4HasOrder0SymbolLaw`, zero raw
`opModGen0`, zero `IsOpPhysicalComparisonV2`, zero `h4IsOpLocalDataNear`, and ZERO fixed-mark
restrictions `c1.affHom.base 0 = 0` or `c2.affHom.base 0 = 0`):

0. **Object-level admissible canonical normal charts (chosen BEFORE morphisms)**:
   Every finite-chart admitted `O : IndependentOperatorTuple ι` admits a marked Einstein germ `g`
   and an admissible moving-base-pullback canonical normal chart `(hN, ρ, E, φ, ψ)` (`calPullbackAdm`),
   and any `IsCanonicalNormalChartOf Lam g hN ρ₀ E φ ψ` shrinks to a positive admissible radius.
1. **Moving-basepoint recentering, transport, §8.3 double-shift spin admission, and direct
   physicality of the composite (NO extra `IsCalibratedAffinePhysicalArrow` hypothesis)**:
   Given `O2, O3` with admissible normal charts and a moving rooted comparison `c2 : O2 → O3`,
   choose a uniform radius `δ > 0` (`δ ≤ ρ₂`) BEFORE `O1, c1`. For every admitted `O1` and moving
   rooted comparison `c1 : O1 → O2` with `ψ₂ (c1.affHom.base 0) ∈ ball 0 δ`:
   - `O2_pb := h4ReindexPointV1 O2 c1.affHom.base` is an admitted `IsIndependentOperatorObjectV2 Lam`
     with `opToCalibratedAffine O2_pb = calibratedAffineBasePullback c1.affHom.base (opToCalibratedAffine O2)`;
   - derives the unique §8.3 double-shift composite `(c_end, K_AB)` (`IsArrowComposite`, i.e.,
     `K_AB = K * c2.spin * c1.spin` with `IsDoubleShift`), and derives `IsCalibratedAffinePhysicalArrow`
     for BOTH the recentered `g2_pb : O2_pb → O3` AND `h4CompAffHom C2 c1.affHom c2.affHom : O1 → O3`
     with full spin `K_AB` directly from the original inputs;
   - transports `C2_x2` to `C2_pb` on `O2_pb` at `0`, preserves `c2.kOp` and `c2.TOp` verbatim, and
     constructs the canonically recentered glued module maps `FMod2_x2` at `x2 → x3` (agreeing via
     `P = 1` with any supplied moving module map at `x2`, in particular `c2.FMod` when `x2 = 0`).
2. **Actual moving-basepoint composite representative on finite refinements**:
   Constructs finite refinements `(O1', O3')` covering both `O3.Q 0` and the moved target sky
   `O3.Q x3`, original-root slices `(C1', C3')`, and the explicit composite representative `c3`
   (`c3.affHom.base = c2.affHom.base ∘ c1.affHom.base`, `c3.spin = K_AB`,
   `c3.kOp = c2.kOp ∘ c1.kOp`, `c3.TOp = c2.kOp(c1.TOp) * c2.TOp`, `c3.FMod = FMod2_x2 ∘ c1.FMod`
   in (2a), and literal `c2_x2.FMod ∘ c1.FMod` in (2b)), proving `IsRootedOpPhysicalComparisonV1`
   with full spin `K_AB` and universal `h4GluedSliceWindowSlitMarkComparisonV1`.
3. **Completion condition (actual composite vs ANY selected lift)**:
   Both on the same refinement `(O1', O3')` (3a) and across arbitrary finite refinements `(O1_B, O3_B)`
   anchored to the same original endpoint roots `(oldS, oldT)` via a common refinement `(O1_C, O3_C)`
   (3b), the actual composite `c3` and ANY selected lift `c_sel` of `(h4CompAffHom C2 c1.affHom c2.affHom, K_AB)`
   are related by `OpPhysicalHomEquivV2` with a normalized unitary `P` unique on a sky-covering
   conic open germ neighborhood (`uniqueCompIso`), while differing full spins (e.g. central
   `FullSpinGroup.central * K_AB`) remain strictly non-equivalent.
4. **Consequences deduced from uniqueness**:
   - (4a) Unbundled moving left/right identity laws, nontrivial central spin `(-1, -1)` separation,
     and saturated finite-refinement rooted identity / central-spin existence (exact parity with
     `T_h_4c2c_rooted_composition_and_central_spin_v1` Clause 3);
   - (4b) Moving-basepoint inverse law `(-A⁻¹ a, A⁻¹)` (with both forward and reverse
     `IsArrowComposite` cancellations) on actual rooted representatives with derived round-trip
     `CalibratedAffinePhysicalArrowGermEq` and `uniqueCompIso` to `h4IdOpComparison _ 1`;
   - (4c) Curved moving-basepoint associativity with exact §8.3 double-shift spin labels
     `dL = dR ∧ LL = LR` (zero `base 0 = 0` assumptions!), both same-refinement and cross-refinement;
   - (4d) Conditioned finite diagram coherence across explicit `Fin k` directed paths (iterated
     path determinism + same-refinement and cross-refinement `uniqueCompIso` whenever endpoint
     base germs and iterated §8.3 full-spin labels agree, and strict non-equivalence whenever
     full-spin labels differ).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Appendix H.4 Block C2c (S2): moving-basepoint recentering, §8.3 double-shift spin composition
and direct physical admission, actual composite representatives on finite refinements, normalized
unitary comparison against any selected lift, moving identity/inverse/associativity, and conditioned
finite diagram coherence across all `Lam : ℂ` (including `Lam = 0`). -/
def T_h_4c2c_moving_rooted_composition_and_coherence_v1 : Prop :=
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
  -- (0) Object-level admissible canonical normal charts (chosen BEFORE any morphisms).
  (∀ {Lam : ℂ} {ι : Type} [Fintype ι] (O : IndependentOperatorTuple ι),
      IsIndependentOperatorObjectV2 Lam O →
      let C := opToCalibratedAffine O
      (∃ (g hN : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
        CalibratedAffineRecovers C g ∧
        (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : MPt)] g) ∧
        calPullbackAdm Lam C g hN ρ E φ ψ) ∧
      (∀ (g hN : MetricField) (ρ₀ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point),
        CalibratedAffineRecovers C g →
        IsCanonicalNormalChartOf Lam g hN ρ₀ E φ ψ →
        ∃ ρ > 0, ρ ≤ ρ₀ ∧ calPullbackAdm Lam C g hN ρ E φ ψ)) ∧
  -- (1) Moving-basepoint recentering, transport, §8.3 double-shift spin admission, and direct
  --     physicality of the composite (NO fixed-mark restriction, NO extra physicality hypothesis).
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
                OpNormalizedCompIsoV2 O2_pb O3 c2_rec c2_given (fun _ _ => f1ZOne))) ∧
  -- (2) Actual moving-basepoint composite representative on finite refinements (O1', O3').
  (-- (2a) From two arbitrary given moving rooted comparisons c1 : O1 → O2 and c2 : O2 → O3.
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
                h4GluedSliceWindowSlitMarkComparisonV1 R c3.FMod)) ∧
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
            h4GluedSliceWindowSlitMarkComparisonV1 R c3.FMod))) ∧
  -- (3) Completion condition: actual composite c3 vs ANY selected lift c_sel of the physical
  --     composition with the §8.3 full spin label K_AB (same-refinement & cross-refinement).
  (-- (3a) Same-refinement normalized isomorphism and uniqueness + central-spin separation.
   (∀ {Lam : ℂ} {ι₁ ι₂ ι₃ α₁ α₃ : Type}
      [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype α₁] [Fintype α₃]
      {m n : ℕ}
      {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
      {O3 : IndependentOperatorTuple ι₃}
      {O1' : IndependentOperatorTuple (Fin m)} {O3' : IndependentOperatorTuple (Fin n)}
      {h_from1 : CalibratedAffineHom (Fin m) ι₁} {h_to3 : CalibratedAffineHom ι₃ (Fin n)}
      {rho3 : ℝ} {E3 : Point → Matrix Index Index ℂ} {phi3 psi3 : Point → Point}
      {c1 : OpPhysicalComparison ι₁ ι₂} {c2 : OpPhysicalComparison ι₂ ι₃}
      {c3 c_sel : OpPhysicalComparison (Fin m) (Fin n)} {K_AB : FullSpinGroup.Spin}
      {r1' : MPt → Fin m → H3ModQ → Prop} {r3' : MPt → Fin n → H3ModQ → Prop}
      (C1' : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1') (fun _ => (0 : MPt)) r1')
      (C3' : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3')
        (fun _ => c3.affHom.base 0) r3')
      (C3_sel' : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3')
        (fun _ => c_sel.affHom.base 0) r3'),
      let h_pull : CalibratedAffineHom (Fin m) (Fin n) :=
        h4CompAffHom (opToCalibratedAffine O3)
          (h4CompAffHom (opToCalibratedAffine O1) h_from1
            (h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom))
          h_to3
      IsIndependentOperatorObjectV2 Lam O1' →
      IsIndependentOperatorObjectV2 Lam O3' →
      h4HasLocalSkyModuleDataV1 O3' (c3.affHom.base 0) →
      h4RootSliceStandardAtV1 C3' →
      (∀ h0 : c3.affHom.base 0 = c_sel.affHom.base 0, h0 ▸ C3' = C3_sel') →
      IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c3 C1' C3' →
      IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c_sel C1' C3_sel' →
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine O1') (opToCalibratedAffine O3') (c3.affHom, c3.spin) (h_pull, K_AB) →
      (CalibratedAffinePhysicalArrowGermEq
          (opToCalibratedAffine O1') (opToCalibratedAffine O3')
          (c_sel.affHom, c_sel.spin) (h_pull, K_AB) →
        uniqueCompIso O1' O3' c3 c_sel) ∧
      (c_sel.spin ≠ K_AB → ¬ OpPhysicalHomEquivV2 O1' O3' c3 c_sel)) ∧
   -- (3b) Cross-refinement completion condition: anchored actual composite c3 on (O1', O3') vs
   --      ANY selected lift c_sel on ANY other anchored finite refinement (O1_B, O3_B) over a
   --      common finite refinement (O1_C, O3_C).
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
        ∀ {ι₁ α₀ β₀ α₂ : Type} [Fintype ι₁] [Fintype α₀] [Fintype β₀] [Fintype α₂]
          {O1 : IndependentOperatorTuple ι₁} {c1 : OpPhysicalComparison ι₁ ι₂}
          {r2x : MPt → ι₂ → H3ModQ → Prop}
          (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
          (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O3 (c2.affHom.base (c1.affHom.base 0)))
          (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := ι₁ × α₀) (fun _ : MPt => O1) (fun _ => (0 : MPt))
            (fun _ i q => (∃ n : ι₁, (id : ι₁ → ι₁) n = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
          (C2_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ : MPt => O2)
            (fun _ => c1.affHom.base 0) r2x)
          (C3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := ι₃ × β₀) (fun _ : MPt => O3)
            (fun _ => c2.affHom.base (c1.affHom.base 0))
            (fun _ j q => (∃ n : ι₃, (id : ι₃ → ι₃) n = j) ∧
              ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom (c2.affHom.base (c1.affHom.base 0)) j)),
          let x2 : MPt := c1.affHom.base 0
          let x3 : MPt := c2.affHom.base x2
          let O2_pb : IndependentOperatorTuple ι₂ := h4ReindexPointV1 O2 c1.affHom.base
          let g2_pb : CalibratedAffineHom ι₂ ι₃ :=
            { c2.affHom with base := fun u => c2.affHom.base (c1.affHom.base u) }
          let h_comp : CalibratedAffineHom ι₁ ι₃ :=
            h4CompAffHom (opToCalibratedAffine O2) c1.affHom c2.affHom
          IsIndependentOperatorObjectV2 Lam O1 →
          psi2 x2 ∈ Metric.ball (0 : Point) δ →
          h4AnchoredEndpointRootV1 (C := oldS) (id : ι₁ → ι₁) C1 →
          h4AnchoredEndpointRootV1 (C := oldT) (id : ι₃ → ι₃) C3_x3 →
          h4RootSliceStandardAtV1 C2_x2 →
          (∀ j q, ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom x2 j → r2x x2 j q) →
          C2_x2.flat x2 ((false, false), false) f1CalibratedConePt = O2.coneFrame x2 →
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
              (old1 : γ₁ → ι₁ × α₀) (old3 : γ₃ → ι₃ × β₀) (h30 : c3.affHom.base 0 = x3),
              transportedRootAt C2_x2 C2_pb ∧
              IsArrowComposite hN3 rho3 E3 (psi3 (c2.affHom.base 0)) c2.spin (psi2 x2) c1.spin
                (psi3 x3) K_AB ∧
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h_comp K_AB ∧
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
              c3.affHom.base = (fun u => c2.affHom.base (c1.affHom.base u)) ∧
              c3.spin = K_AB ∧
              (∀ a b, c3.kOp a b = c2.kOp (mid b) (p3 b) ∘ c1.kOp (p1 a) (mid b)) ∧
              (∀ a1 a2 b1 b2, c3.TOp a1 a2 b1 b2 =
                f1ZProd 0 0
                  (c2.kOp (mid b1) (p3 b1) (c1.TOp (p1 a1) (p1 a2) (mid b1) (mid b2)))
                  (c2.TOp (mid b1) (mid b2) (p3 b1) (p3 b2))) ∧
              (∀ a b, c3.FMod a b = FMod2_x2 (mid b) (p3 b) ∘ c1.FMod (p1 a) (mid b)) ∧
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O1') (opToCalibratedAffine O3')
                (c3.affHom, c3.spin)
                (h4CompAffHom (opToCalibratedAffine O3)
                  (h4CompAffHom (opToCalibratedAffine O1) h_from1 h_comp) h_to3, K_AB) ∧
              IsRootedOpPhysicalComparisonV1 O1' O3' rho3 E3 phi3 psi3 c3 C1' (h30.symm ▸ C3') ∧
              ∀ {γ δB α₂B β₂B : Type} [Fintype γ] [Fintype δB] [Fintype α₂B] [Fintype β₂B]
                {O1_B : IndependentOperatorTuple γ} {O3_B : IndependentOperatorTuple δB}
                {r1B : γ → ι₁} {r3B : δB → ι₃}
                {h_from1B : CalibratedAffineHom γ ι₁} {h_to3B : CalibratedAffineHom ι₃ δB}
                {h_sel_O : CalibratedAffineHom ι₁ ι₃} {c_sel : OpPhysicalComparison γ δB}
                {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δB → H3ModQ → Prop}
                (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := γ × α₀) (fun _ : MPt => O1) (fun _ => (0 : MPt))
                  (fun _ i q => (∃ a, r1B a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
                (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := δB × β₀) (fun _ : MPt => O3) (fun _ => x3)
                  (fun _ j q => (∃ b, r3B b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O3.modDom x3 j))
                (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂B) (fun _ : MPt => O1_B)
                  (fun _ => (0 : MPt)) bsrc)
                (B3 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂B) (fun _ : MPt => O3_B)
                  (fun _ => c_sel.affHom.base 0) btgt)
                (oldBS : α₂B → γ × α₀) (oldBT : β₂B → δB × β₀),
                IsIndependentOperatorObjectV2 Lam O1_B → IsIndependentOperatorObjectV2 Lam O3_B →
                IsOpFiniteRefinementV2 O1 O1_B r1B → IsOpFiniteRefinementV2 O3 O3_B r3B →
                h4HasLocalSkyModuleDataV1 O3_B x3 → h4IsOpRefinementNear O3 O3_B r3B x3 →
                h_from1B.base = id → h_from1B.Vsrc = O1_B.UY →
                h_from1B.f = (fun p => (r1B p.1, p.2)) →
                IsCalibratedAffineComparison (opToCalibratedAffine O1_B) (opToCalibratedAffine O1) h_from1B →
                h_to3B.base = id → h_to3B.Vtgt = O3_B.UY →
                h_to3B.fInv = (fun p => (r3B p.1, p.2)) →
                IsCalibratedAffineComparison (opToCalibratedAffine O3) (opToCalibratedAffine O3_B) h_to3B →
                (∀ a b z j, AtlasInChart O3.OY (O3.Q x3 a b z) j →
                  atlasCoord O3.phiY (O3.Q x3 a b z) j ∈ h_to3B.Vsrc j) →
                IsCalibratedAffinePhysicalArrow
                  (opToCalibratedAffine O1) (opToCalibratedAffine O3) rho3 E3 phi3 psi3
                  h_sel_O c_sel.spin →
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine O1_B) (opToCalibratedAffine O3_B)
                  (c_sel.affHom, c_sel.spin)
                  (h4CompAffHom (opToCalibratedAffine O3)
                    (h4CompAffHom (opToCalibratedAffine O1) h_from1B h_sel_O) h_to3B, c_sel.spin) →
                h4AnchoredEndpointRootV1 (C := oldS) r1B CsB →
                h4AnchoredEndpointRootV1 (C := oldT) r3B CtB →
                (∀ a, CsB.index (oldBS a) = r1B (B1.index a)) →
                (∀ b, CtB.index (oldBT b) = r3B (B3.index b)) →
                (∀ s, B1.flat s = CsB.flat 0) → (∀ s, B3.flat s = CtB.flat 0) →
                h4SameOriginalRootSliceV1 CsB B1 oldBS → h4SameOriginalRootSliceV1 CtB B3 oldBT →
                IsRootedOpPhysicalComparisonV1 O1_B O3_B rho3 E3 phi3 psi3 c_sel B1 B3 →
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine O1) (opToCalibratedAffine O3)
                  (h_comp, K_AB) (h_sel_O, c_sel.spin) →
                ∃ (mC nC : ℕ)
                  (O1_C : IndependentOperatorTuple (Fin mC))
                  (O3_C : IndependentOperatorTuple (Fin nC))
                  (p1A : Fin mC → Fin m) (p3A : Fin nC → Fin n)
                  (p1B : Fin mC → γ) (p3B : Fin nC → δB)
                  (c3_C c_sel_C : OpPhysicalComparison (Fin mC) (Fin nC))
                  (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
                  letI := fγC
                  letI := fδC
                  let keep1C : MPt → Fin mC → H3ModQ → Prop := fun _ a q =>
                    ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a
                  let keep3C : MPt → Fin nC → H3ModQ → Prop := fun _ b q =>
                    ((q 0, q 1), (1 : ℂ)) ∈ O3_C.modDom x3 b
                  ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ : MPt => O1_C)
                      (fun _ => (0 : MPt)) keep1C)
                    (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ : MPt => O3_C)
                      (fun _ => x3) keep3C)
                    (h3C0 : c3_C.affHom.base 0 = x3) (hselC0 : c_sel_C.affHom.base 0 = x3),
                    IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O3_C ∧
                    IsOpFiniteRefinementV2 O1 O1_C (p1 ∘ p1A) ∧
                    IsOpFiniteRefinementV2 O3 O3_C (p3 ∘ p3A) ∧
                    IsOpFiniteRefinementV2 O1' O1_C p1A ∧ IsOpFiniteRefinementV2 O3' O3_C p3A ∧
                    h4HasLocalSkyModuleDataV1 O3_C x3 ∧
                    h4IsOpRefinementNear O3 O3_C (p3 ∘ p3A) x3 ∧
                    c3_C.spin = K_AB ∧ c3_C.affHom.base = c3.affHom.base ∧
                    (∀ a b, c3_C.kOp a b = c3.kOp (p1A a) (p3A b)) ∧
                    (∀ a1 a2 b1 b2, c3_C.TOp a1 a2 b1 b2 =
                      c3.TOp (p1A a1) (p1A a2) (p3A b1) (p3A b2)) ∧
                    (∀ a b, c3_C.FMod a b = c3.FMod (p1A a) (p3A b)) ∧
                    c_sel_C.spin = K_AB ∧ c_sel_C.affHom.base = c_sel.affHom.base ∧
                    (∀ a b, c_sel_C.kOp a b =
                      O3.phiOp (p3 (p3A b)) (r3B (p3B b)) ∘ c_sel.kOp (p1B a) (p3B b) ∘
                        O1.phiOp (r1B (p1B a)) (p1 (p1A a))) ∧
                    (∀ a b, c_sel_C.FMod a b =
                      O3.tauMod x3 (p3 (p3A b)) (r3B (p3B b)) ∘ c_sel.FMod (p1B a) (p3B b) ∘
                        O1.tauMod 0 (r1B (p1B a)) (p1 (p1A a))) ∧
                    IsRootedOpPhysicalComparisonV1 O1_C O3_C rho3 E3 phi3 psi3
                      c3_C Cs_C (h3C0.symm ▸ Ct_C) ∧
                    IsRootedOpPhysicalComparisonV1 O1_C O3_C rho3 E3 phi3 psi3
                      c_sel_C Cs_C (hselC0.symm ▸ Ct_C) ∧
                    uniqueCompIso O1_C O3_C c3_C c_sel_C)) ∧
  -- (4) Consequences deduced from uniqueness: moving identity, moving inverse, curved moving
  --     associativity with §8.3 double-shift spin labels, and conditioned finite diagram coherence.
  (-- (4a) Moving left/right identity laws, central spin (-1, -1) separation (arbitrary base 0),
   --      and saturated finite-refinement rooted identity / central-spin existence.
   ((∀ {Lam : ℂ} {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
      {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
      {g2 hN2 : MetricField} {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
      {c : OpPhysicalComparison ι κ}
      {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
      (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O1) (fun _ => (0 : MPt)) rs)
      (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => O2)
        (fun _ => c.affHom.base 0) rt),
      let D1 := opToCalibratedAffine O1
      let D2 := opToCalibratedAffine O2
      let a := psi2 (c.affHom.base 0)
      IsIndependentOperatorObjectV2 Lam O1 →
      IsIndependentOperatorObjectV2 Lam O2 →
      CalibratedAffineRecovers D2 g2 →
      calPullbackAdm Lam D2 g2 hN2 rho2 E2 phi2 psi2 →
      h4HasLocalSkyModuleDataV1 O2 (c.affHom.base 0) →
      h4RootSliceStandardAtV1 Ct →
      IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c Cs Ct →
      IsArrowComposite hN2 rho2 E2 a c.spin 0 1 a c.spin ∧
      IsArrowComposite hN2 rho2 E2 0 1 a c.spin a c.spin ∧
      IsArrowComposite hN2 rho2 E2 0 FullSpinGroup.central a c.spin
        a (FullSpinGroup.central * c.spin) ∧
      (∀ {cL : OpPhysicalComparison ι κ}
        (CtL : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => O2)
          (fun _ => cL.affHom.base 0) rt),
        (∀ h0 : c.affHom.base 0 = cL.affHom.base 0, h0 ▸ Ct = CtL) →
        IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 cL Cs CtL →
        CalibratedAffinePhysicalArrowGermEq D1 D2 (cL.affHom, cL.spin)
          (h4CompAffHom D2 c.affHom (idCalibratedAffineHom D2), 1 * c.spin) →
        uniqueCompIso O1 O2 cL c) ∧
      (∀ {cR : OpPhysicalComparison ι κ}
        (CtR : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => O2)
          (fun _ => cR.affHom.base 0) rt),
        (∀ h0 : c.affHom.base 0 = cR.affHom.base 0, h0 ▸ Ct = CtR) →
        IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 cR Cs CtR →
        CalibratedAffinePhysicalArrowGermEq D1 D2 (cR.affHom, cR.spin)
          (h4CompAffHom D1 (idCalibratedAffineHom D1) c.affHom, c.spin * 1) →
        uniqueCompIso O1 O2 cR c) ∧
      (∀ {cCen : OpPhysicalComparison ι κ}
        (CtCen : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => O2)
          (fun _ => cCen.affHom.base 0) rt),
        (∀ h0 : c.affHom.base 0 = cCen.affHom.base 0, h0 ▸ Ct = CtCen) →
        IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 cCen Cs CtCen →
        cCen.spin = FullSpinGroup.central * c.spin →
        FullSpinGroup.central * c.spin ≠ c.spin ∧ ¬ OpPhysicalHomEquivV2 O1 O2 cCen c)) ∧
    (∀ {Lam : ℂ} {ι α : Type} [Fintype ι] [Fintype α]
      {O : IndependentOperatorTuple ι}
      {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
      {r0 : MPt → ι → H3ModQ → Prop}
      (C0 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => (0 : MPt)) r0),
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
        ∃ (CR : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R) (fun _ => (0 : MPt))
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
              (h4IdOpComparison R FullSpinGroup.central))) ∧
   -- (4b) Moving-basepoint inverse law (-A⁻¹ a, A⁻¹) on actual rooted representatives.
   (∀ {Lam : ℂ} {ι₂ : Type} [Fintype ι₂]
      {O2 : IndependentOperatorTuple ι₂}
      {g2 hN2 : MetricField} {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
      (A : FullSpinGroup.Spin),
      IsIndependentOperatorObjectV2 Lam O2 →
      CalibratedAffineRecovers (opToCalibratedAffine O2) g2 →
      calPullbackAdm Lam (opToCalibratedAffine O2) g2 hN2 rho2 E2 phi2 psi2 →
      ∃ δ_inv > 0, δ_inv ≤ rho2 ∧
        ∀ {ι₁ α₁₀ β₁₀ α₂₀ β₂₀ : Type}
          [Fintype ι₁] [Fintype α₁₀] [Fintype β₁₀] [Fintype α₂₀] [Fintype β₂₀]
          {O1 : IndependentOperatorTuple ι₁}
          {g1 hN1 : MetricField} {rho1 : ℝ}
          {E1 : Point → Matrix Index Index ℂ} {phi1 psi1 : Point → Point}
          {c : OpPhysicalComparison ι₁ ι₂}
          {r1 : MPt → ι₁ → H3ModQ → Prop} {r2 : MPt → ι₂ → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α₁₀) (fun _ => O1) (fun _ => (0 : MPt)) r1)
          (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β₂₀) (fun _ => O2)
            (fun _ => c.affHom.base 0) r2)
          (oldS2 : H4OriginalRootAtEndpointV1 (α := α₂₀) O2 0)
          (oldT1_inv : H4OriginalRootAtEndpointV1 (α := β₁₀) O1
            (phi1 (inverseInstruction (psi2 (c.affHom.base 0)) A).1)),
          let a : Point := psi2 (c.affHom.base 0)
          let a_inv : Point := (inverseInstruction a A).1
          let x1_inv : MPt := phi1 a_inv
          IsIndependentOperatorObjectV2 Lam O1 →
          CalibratedAffineRecovers (opToCalibratedAffine O1) g1 →
          calPullbackAdm Lam (opToCalibratedAffine O1) g1 hN1 rho1 E1 phi1 psi1 →
          c.spin = A →
          a ∈ Metric.ball (0 : Point) δ_inv →
          a_inv ∈ Metric.ball (0 : Point) rho1 →
          h4HasLocalSkyModuleDataV1 O1 x1_inv →
          (∀ᶠ u in 𝓝 x1_inv, h4MovingAffineClockAtV1 O1 u) →
          (∃ (W1 : Set MPt) (f₁ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
            W1 ∈ 𝓝 x1_inv ∧ IsOpen W1 ∧
            (∀ x ∈ W1, f1IsConeLocalSystemIso (O1.coneLocSys x) f1TrivialConeLocalSystem (f₁ x) ∧
              f₁ x ((false, false), false) f1CalibratedConePt = O1.coneFrame x ∧
              O1.coneFrame x ≠ 0) ∧
            ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₁ x I z) W1) →
          IsRootedOpPhysicalComparisonV1 O1 O2 rho2 E2 phi2 psi2 c Cs Ct →
          IsArrowComposite hN2 rho2 E2 a A a_inv A⁻¹ 0 1 ∧
          IsArrowComposite hN1 rho1 E1 a_inv A⁻¹ a A 0 1 ∧
          ∃ (hFwd : CalibratedAffineHom ι₁ ι₂) (hInv : CalibratedAffineHom ι₂ ι₁),
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O1) (opToCalibratedAffine O2) (c.affHom, A) (hFwd, A) ∧
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 hFwd A ∧
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine O2) (opToCalibratedAffine O1) rho1 E1 phi1 psi1 hInv A⁻¹ ∧
            hInv.base 0 = x1_inv ∧
            (fun x => hInv.base (c.affHom.base x)) =ᶠ[𝓝 (0 : Point)] id ∧
            (fun y => hFwd.base (hInv.base y)) =ᶠ[𝓝 (0 : Point)] id ∧
            -- Actual moving rooted inverse representative on anchored finite refinements (O2', O1').
            (∃ (m n : ℕ)
              (O2' : IndependentOperatorTuple (Fin m)) (O1' : IndependentOperatorTuple (Fin n))
              (ref2 : Fin m → ι₂) (ref1 : Fin n → ι₁)
              (h_from2 : CalibratedAffineHom (Fin m) ι₂) (h_to1 : CalibratedAffineHom ι₁ (Fin n))
              (cInv : OpPhysicalComparison (Fin m) (Fin n))
              (γ δ : Type) (fγ : Fintype γ) (fδ : Fintype δ),
              letI := fγ
              letI := fδ
              let keepS2 : MPt → ι₂ → H3ModQ → Prop := fun _ j q =>
                (∃ a, ref2 a = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O2.modDom 0 j
              let keepT1 : MPt → ι₁ → H3ModQ → Prop := fun _ i q =>
                (∃ b, ref1 b = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom x1_inv i
              let keep2 : MPt → Fin m → H3ModQ → Prop := fun _ a q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O2'.modDom 0 a
              let keep1 : MPt → Fin n → H3ModQ → Prop := fun _ b q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O1'.modDom x1_inv b
              ∃ (Cs2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin m × α₂₀) (fun _ => O2)
                  (fun _ => (0 : MPt)) keepS2)
                (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin n × β₁₀) (fun _ => O1)
                  (fun _ => x1_inv) keepT1)
                (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O2')
                  (fun _ => (0 : MPt)) keep2)
                (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ => O1')
                  (fun _ => x1_inv) keep1)
                (old2 : γ → Fin m × α₂₀) (old1 : δ → Fin n × β₁₀)
                (hinv0 : cInv.affHom.base 0 = x1_inv),
                IsIndependentOperatorObjectV2 Lam O2' ∧ IsIndependentOperatorObjectV2 Lam O1' ∧
                IsOpFiniteRefinementV2 O2 O2' ref2 ∧ IsOpFiniteRefinementV2 O1 O1' ref1 ∧
                h4HasLocalSkyModuleDataV1 O1' x1_inv ∧ h4IsOpRefinementNear O1 O1' ref1 x1_inv ∧
                h_from2.base = id ∧ h_from2.Vsrc = O2'.UY ∧
                h_from2.f = (fun p => (ref2 p.1, p.2)) ∧
                IsCalibratedAffineComparison (opToCalibratedAffine O2') (opToCalibratedAffine O2) h_from2 ∧
                h_to1.base = id ∧ h_to1.Vtgt = O1'.UY ∧
                h_to1.fInv = (fun p => (ref1 p.1, p.2)) ∧
                IsCalibratedAffineComparison (opToCalibratedAffine O1) (opToCalibratedAffine O1') h_to1 ∧
                (∀ a b z i, AtlasInChart O1.OY (O1.Q x1_inv a b z) i →
                  atlasCoord O1.phiY (O1.Q x1_inv a b z) i ∈ h_to1.Vsrc i) ∧
                cInv.affHom.base = hInv.base ∧ cInv.spin = A⁻¹ ∧
                CalibratedAffinePhysicalArrowGermEq
                  (opToCalibratedAffine O2') (opToCalibratedAffine O1')
                  (cInv.affHom, cInv.spin)
                  (h4CompAffHom (opToCalibratedAffine O1)
                    (h4CompAffHom (opToCalibratedAffine O2) h_from2 hInv) h_to1, A⁻¹) ∧
                h4AnchoredEndpointRootV1 (C := oldS2) ref2 Cs2 ∧
                h4AnchoredEndpointRootV1 (C := oldT1_inv) ref1 Ct1 ∧
                (∀ a, Cs2.index (old2 a) = ref2 (N2.index a)) ∧
                (∀ b, Ct1.index (old1 b) = ref1 (N1.index b)) ∧
                (∀ s, N2.flat s = Cs2.flat 0) ∧ (∀ s, N1.flat s = Ct1.flat 0) ∧
                h4SameOriginalRootSliceV1 Cs2 N2 old2 ∧
                h4SameOriginalRootSliceV1 Ct1 N1 old1 ∧
                IsRootedOpPhysicalComparisonV1 O2' O1' rho1 E1 phi1 psi1
                  cInv N2 (hinv0.symm ▸ N1)) ∧
            -- Round-trip uniqueness against saturated rooted identity (retaining central spin).
            (∀ {κ₁ σ₁ : Type} [Fintype κ₁] [Fintype σ₁]
              {O1'' : IndependentOperatorTuple κ₁} {c_rt1 : OpPhysicalComparison κ₁ κ₁}
              {r1'' : MPt → κ₁ → H3ModQ → Prop}
              (C1'' : H1SlitProjectiveCalibrationAtlasV1 (α := σ₁) (fun _ => O1'')
                (fun _ => (0 : MPt)) r1'')
              (C1''_rt : H1SlitProjectiveCalibrationAtlasV1 (α := σ₁) (fun _ => O1'')
                (fun _ => c_rt1.affHom.base 0) r1''),
              IsIndependentOperatorObjectV2 Lam O1'' →
              h4RootSliceStandardAtV1 C1'' →
              (∀ h0 : (0 : MPt) = c_rt1.affHom.base 0, h0 ▸ C1'' = C1''_rt) →
              IsRootedOpPhysicalComparisonV1 O1'' O1'' rho1 E1 phi1 psi1
                (h4IdOpComparison O1'' 1) C1'' C1'' →
              IsRootedOpPhysicalComparisonV1 O1'' O1'' rho1 E1 phi1 psi1
                (h4IdOpComparison O1'' FullSpinGroup.central) C1'' C1'' →
              IsRootedOpPhysicalComparisonV1 O1'' O1'' rho1 E1 phi1 psi1 c_rt1 C1'' C1''_rt →
              c_rt1.affHom.base =ᶠ[𝓝 (0 : Point)] (fun x => hInv.base (c.affHom.base x)) →
              c_rt1.spin = 1 →
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O1'') (opToCalibratedAffine O1'')
                (c_rt1.affHom, c_rt1.spin) (idCalibratedAffineHom (opToCalibratedAffine O1''), 1) ∧
              uniqueCompIso O1'' O1'' c_rt1 (h4IdOpComparison O1'' 1) ∧
              ¬ OpPhysicalHomEquivV2 O1'' O1'' c_rt1
                  (h4IdOpComparison O1'' FullSpinGroup.central)) ∧
            (∀ {κ₂ σ₂ : Type} [Fintype κ₂] [Fintype σ₂]
              {O2'' : IndependentOperatorTuple κ₂} {c_rt2 : OpPhysicalComparison κ₂ κ₂}
              {r2'' : MPt → κ₂ → H3ModQ → Prop}
              (C2'' : H1SlitProjectiveCalibrationAtlasV1 (α := σ₂) (fun _ : MPt => O2'')
                (fun _ => (0 : MPt)) r2'')
              (C2''_rt : H1SlitProjectiveCalibrationAtlasV1 (α := σ₂) (fun _ : MPt => O2'')
                (fun _ => c_rt2.affHom.base 0) r2''),
              IsIndependentOperatorObjectV2 Lam O2'' →
              h4RootSliceStandardAtV1 C2'' →
              (∀ h0 : (0 : MPt) = c_rt2.affHom.base 0, h0 ▸ C2'' = C2''_rt) →
              IsRootedOpPhysicalComparisonV1 O2'' O2'' rho2 E2 phi2 psi2
                (h4IdOpComparison O2'' 1) C2'' C2'' →
              IsRootedOpPhysicalComparisonV1 O2'' O2'' rho2 E2 phi2 psi2
                (h4IdOpComparison O2'' FullSpinGroup.central) C2'' C2'' →
              IsRootedOpPhysicalComparisonV1 O2'' O2'' rho2 E2 phi2 psi2 c_rt2 C2'' C2''_rt →
              c_rt2.affHom.base =ᶠ[𝓝 (0 : Point)] (fun y => hFwd.base (hInv.base y)) →
              c_rt2.spin = 1 →
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O2'') (opToCalibratedAffine O2'')
                (c_rt2.affHom, c_rt2.spin) (idCalibratedAffineHom (opToCalibratedAffine O2''), 1) ∧
              uniqueCompIso O2'' O2'' c_rt2 (h4IdOpComparison O2'' 1) ∧
              ¬ OpPhysicalHomEquivV2 O2'' O2'' c_rt2
                  (h4IdOpComparison O2'' FullSpinGroup.central))) ∧
   -- (4c) Curved moving-basepoint associativity with exact §8.3 double-shift spin labels LL = LR
   --      (ZERO base 0 = 0 assumptions; both same-refinement and cross-refinement).
   (∀ {Lam : ℂ} {ι₃ ι₄ : Type} [Fintype ι₃] [Fintype ι₄]
      {O3 : IndependentOperatorTuple ι₃} {O4 : IndependentOperatorTuple ι₄}
      {g3 g4 hN3 hN4 : MetricField} {rho3 rho4 : ℝ}
      {E3 E4 : Point → Matrix Index Index ℂ} {phi3 psi3 phi4 psi4 : Point → Point}
      {h34 : CalibratedAffineHom ι₃ ι₄} (A B C : FullSpinGroup.Spin),
      IsIndependentOperatorObjectV2 Lam O3 →
      IsIndependentOperatorObjectV2 Lam O4 →
      CalibratedAffineRecovers (opToCalibratedAffine O3) g3 →
      CalibratedAffineRecovers (opToCalibratedAffine O4) g4 →
      calPullbackAdm Lam (opToCalibratedAffine O3) g3 hN3 rho3 E3 phi3 psi3 →
      calPullbackAdm Lam (opToCalibratedAffine O4) g4 hN4 rho4 E4 phi4 psi4 →
      IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine O3) (opToCalibratedAffine O4) rho4 E4 phi4 psi4 h34 A →
      ∃ δ > 0, δ ≤ rho3 ∧
        ∀ {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
          {O1 : IndependentOperatorTuple ι₁} {O2 : IndependentOperatorTuple ι₂}
          {g2 hN2 : MetricField} {rho2 : ℝ}
          {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
          {h12 : CalibratedAffineHom ι₁ ι₂} {h23 : CalibratedAffineHom ι₂ ι₃},
          IsIndependentOperatorObjectV2 Lam O1 →
          IsIndependentOperatorObjectV2 Lam O2 →
          CalibratedAffineRecovers (opToCalibratedAffine O2) g2 →
          calPullbackAdm Lam (opToCalibratedAffine O2) g2 hN2 rho2 E2 phi2 psi2 →
          IsCalibratedAffinePhysicalArrow
            (opToCalibratedAffine O1) (opToCalibratedAffine O2) rho2 E2 phi2 psi2 h12 C →
          IsCalibratedAffinePhysicalArrow
            (opToCalibratedAffine O2) (opToCalibratedAffine O3) rho3 E3 phi3 psi3 h23 B →
          psi3 (h23.base 0) ∈ Metric.ball (0 : Point) δ →
          psi2 (h12.base 0) ∈ Metric.ball (0 : Point) δ →
          ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
            IsArrowComposite hN4 rho4 E4 (psi4 (h34.base 0)) A (psi3 (h23.base 0)) B ab AB ∧
            IsArrowComposite hN4 rho4 E4 ab AB (psi2 (h12.base 0)) C dL LL ∧
            IsArrowComposite hN3 rho3 E3 (psi3 (h23.base 0)) B (psi2 (h12.base 0)) C bc BC ∧
            IsArrowComposite hN4 rho4 E4 (psi4 (h34.base 0)) A bc BC dR LR ∧
            dL = dR ∧ LL = LR ∧
            -- Same-refinement associativity.
            (∀ {α₁ α₄ : Type} [Fintype α₁] [Fintype α₄]
              {cL cR : OpPhysicalComparison ι₁ ι₄}
              {r1 : MPt → ι₁ → H3ModQ → Prop} {r4 : MPt → ι₄ → H3ModQ → Prop}
              (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁) (fun _ => O1) (fun _ => (0 : MPt)) r1)
              (C4L : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4)
                (fun _ => cL.affHom.base 0) r4)
              (C4R : H1SlitProjectiveCalibrationAtlasV1 (α := α₄) (fun _ => O4)
                (fun _ => cR.affHom.base 0) r4),
              h4HasLocalSkyModuleDataV1 O4 (cL.affHom.base 0) →
              h4RootSliceStandardAtV1 C4L →
              (∀ h0 : cL.affHom.base 0 = cR.affHom.base 0, h0 ▸ C4L = C4R) →
              IsRootedOpPhysicalComparisonV1 O1 O4 rho4 E4 phi4 psi4 cL C1 C4L →
              IsRootedOpPhysicalComparisonV1 O1 O4 rho4 E4 phi4 psi4 cR C1 C4R →
              cL.affHom.base =ᶠ[𝓝 (0 : Point)] (fun u => h34.base (h23.base (h12.base u))) →
              cR.affHom.base =ᶠ[𝓝 (0 : Point)] (fun u => h34.base (h23.base (h12.base u))) →
              cL.spin = LL → cR.spin = LR →
              uniqueCompIso O1 O4 cL cR) ∧
            -- Cross-refinement associativity across arbitrary anchored refinements.
            (∀ {αL βL γR δR α₀ β₀ α₁L β₁L α₂R β₂R : Type}
              [Fintype αL] [Fintype βL] [Fintype γR] [Fintype δR]
              [Fintype α₀] [Fintype β₀] [Fintype α₁L] [Fintype β₁L] [Fintype α₂R] [Fintype β₂R]
              {O1_L : IndependentOperatorTuple αL} {O4_L : IndependentOperatorTuple βL}
              {O1_R : IndependentOperatorTuple γR} {O4_R : IndependentOperatorTuple δR}
              {r1L : αL → ι₁} {r4L : βL → ι₄} {r1R : γR → ι₁} {r4R : δR → ι₄}
              {h_from1L : CalibratedAffineHom αL ι₁} {h_to4L : CalibratedAffineHom ι₄ βL}
              {h_from1R : CalibratedAffineHom γR ι₁} {h_to4R : CalibratedAffineHom ι₄ δR}
              {hL_O hR_O : CalibratedAffineHom ι₁ ι₄}
              {cL : OpPhysicalComparison αL βL} {cR : OpPhysicalComparison γR δR}
              (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
              (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O4 (hL_O.base 0))
              {lsrc : MPt → αL → H3ModQ → Prop} {ltgt : MPt → βL → H3ModQ → Prop}
              {rsrc : MPt → γR → H3ModQ → Prop} {rtgt : MPt → δR → H3ModQ → Prop}
              (CsL : H1SlitProjectiveCalibrationAtlasV1 (α := αL × α₀) (fun _ : MPt => O1) (fun _ => (0 : MPt))
                (fun _ i q => (∃ a, r1L a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
              (CtL : H1SlitProjectiveCalibrationAtlasV1 (α := βL × β₀) (fun _ : MPt => O4)
                (fun _ => hL_O.base 0)
                (fun _ j q => (∃ b, r4L b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O4.modDom (hL_O.base 0) j))
              (CsR : H1SlitProjectiveCalibrationAtlasV1 (α := γR × α₀) (fun _ : MPt => O1) (fun _ => (0 : MPt))
                (fun _ i q => (∃ a, r1R a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O1.modDom 0 i))
              (CtR : H1SlitProjectiveCalibrationAtlasV1 (α := δR × β₀) (fun _ : MPt => O4)
                (fun _ => hL_O.base 0)
                (fun _ j q => (∃ b, r4R b = j) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O4.modDom (hL_O.base 0) j))
              (L1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁L) (fun _ => O1_L)
                (fun _ => (0 : MPt)) lsrc)
              (L4 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁L) (fun _ => O4_L)
                (fun _ => cL.affHom.base 0) ltgt)
              (R1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂R) (fun _ => O1_R)
                (fun _ => (0 : MPt)) rsrc)
              (R4 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂R) (fun _ => O4_R)
                (fun _ => cR.affHom.base 0) rtgt)
              (oldLS : α₁L → αL × α₀) (oldLT : β₁L → βL × β₀)
              (oldRS : α₂R → γR × α₀) (oldRT : β₂R → δR × β₀),
              let x4 := hL_O.base 0
              IsIndependentOperatorObjectV2 Lam O1_L → IsIndependentOperatorObjectV2 Lam O4_L →
              IsIndependentOperatorObjectV2 Lam O1_R → IsIndependentOperatorObjectV2 Lam O4_R →
              h4HasLocalSkyModuleDataV1 O4 x4 → (∀ᶠ u in 𝓝 x4, h4MovingAffineClockAtV1 O4 u) →
              IsOpFiniteRefinementV2 O1 O1_L r1L → IsOpFiniteRefinementV2 O4 O4_L r4L →
              IsOpFiniteRefinementV2 O1 O1_R r1R → IsOpFiniteRefinementV2 O4 O4_R r4R →
              h4HasLocalSkyModuleDataV1 O4_L x4 → h4HasLocalSkyModuleDataV1 O4_R x4 →
              h4IsOpRefinementNear O4 O4_L r4L x4 → h4IsOpRefinementNear O4 O4_R r4R x4 →
              h_from1L.base = id → h_from1L.Vsrc = O1_L.UY → h_from1L.f = (fun p => (r1L p.1, p.2)) →
              IsCalibratedAffineComparison (opToCalibratedAffine O1_L) (opToCalibratedAffine O1) h_from1L →
              h_to4L.base = id → h_to4L.Vtgt = O4_L.UY → h_to4L.fInv = (fun p => (r4L p.1, p.2)) →
              IsCalibratedAffineComparison (opToCalibratedAffine O4) (opToCalibratedAffine O4_L) h_to4L →
              (∀ a b z j, AtlasInChart O4.OY (O4.Q x4 a b z) j →
                atlasCoord O4.phiY (O4.Q x4 a b z) j ∈ h_to4L.Vsrc j) →
              h_from1R.base = id → h_from1R.Vsrc = O1_R.UY → h_from1R.f = (fun p => (r1R p.1, p.2)) →
              IsCalibratedAffineComparison (opToCalibratedAffine O1_R) (opToCalibratedAffine O1) h_from1R →
              h_to4R.base = id → h_to4R.Vtgt = O4_R.UY → h_to4R.fInv = (fun p => (r4R p.1, p.2)) →
              IsCalibratedAffineComparison (opToCalibratedAffine O4) (opToCalibratedAffine O4_R) h_to4R →
              (∀ a b z j, AtlasInChart O4.OY (O4.Q x4 a b z) j →
                atlasCoord O4.phiY (O4.Q x4 a b z) j ∈ h_to4R.Vsrc j) →
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine O1) (opToCalibratedAffine O4) rho4 E4 phi4 psi4 hL_O LL →
              IsCalibratedAffinePhysicalArrow
                (opToCalibratedAffine O1) (opToCalibratedAffine O4) rho4 E4 phi4 psi4 hR_O LR →
              hL_O.base =ᶠ[𝓝 (0 : Point)] (fun u => h34.base (h23.base (h12.base u))) →
              hR_O.base =ᶠ[𝓝 (0 : Point)] (fun u => h34.base (h23.base (h12.base u))) →
              cL.spin = LL → cR.spin = LR →
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O1_L) (opToCalibratedAffine O4_L) (cL.affHom, cL.spin)
                (h4CompAffHom (opToCalibratedAffine O4)
                  (h4CompAffHom (opToCalibratedAffine O1) h_from1L hL_O) h_to4L, LL) →
              CalibratedAffinePhysicalArrowGermEq
                (opToCalibratedAffine O1_R) (opToCalibratedAffine O4_R) (cR.affHom, cR.spin)
                (h4CompAffHom (opToCalibratedAffine O4)
                  (h4CompAffHom (opToCalibratedAffine O1) h_from1R hR_O) h_to4R, LR) →
              h4AnchoredEndpointRootV1 (C := oldS) r1L CsL →
              h4AnchoredEndpointRootV1 (C := oldT) r4L CtL →
              h4AnchoredEndpointRootV1 (C := oldS) r1R CsR →
              h4AnchoredEndpointRootV1 (C := oldT) r4R CtR →
              (∀ a, CsL.index (oldLS a) = r1L (L1.index a)) →
              (∀ b, CtL.index (oldLT b) = r4L (L4.index b)) →
              (∀ a, CsR.index (oldRS a) = r1R (R1.index a)) →
              (∀ b, CtR.index (oldRT b) = r4R (R4.index b)) →
              (∀ s, L1.flat s = CsL.flat 0) → (∀ s, L4.flat s = CtL.flat 0) →
              (∀ s, R1.flat s = CsR.flat 0) → (∀ s, R4.flat s = CtR.flat 0) →
              (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O1_L.modDom 0 a → lsrc 0 a q) →
              (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O4_L.modDom (cL.affHom.base 0) b →
                ltgt (cL.affHom.base 0) b q) →
              h4SameOriginalRootSliceV1 CsL L1 oldLS → h4SameOriginalRootSliceV1 CtL L4 oldLT →
              h4SameOriginalRootSliceV1 CsR R1 oldRS → h4SameOriginalRootSliceV1 CtR R4 oldRT →
              IsRootedOpPhysicalComparisonV1 O1_L O4_L rho4 E4 phi4 psi4 cL L1 L4 →
              IsRootedOpPhysicalComparisonV1 O1_R O4_R rho4 E4 phi4 psi4 cR R1 R4 →
              ∃ (mC nC : ℕ)
                (O1_C : IndependentOperatorTuple (Fin mC))
                (O4_C : IndependentOperatorTuple (Fin nC))
                (p1L : Fin mC → αL) (p4L : Fin nC → βL)
                (p1R : Fin mC → γR) (p4R : Fin nC → δR)
                (cL_C cR_C : OpPhysicalComparison (Fin mC) (Fin nC))
                (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
                letI := fγC
                letI := fδC
                let keep1C : MPt → Fin mC → H3ModQ → Prop := fun _ a q =>
                  ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a
                let keep4C : MPt → Fin nC → H3ModQ → Prop := fun _ b q =>
                  ((q 0, q 1), (1 : ℂ)) ∈ O4_C.modDom x4 b
                ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O1_C)
                    (fun _ => (0 : MPt)) keep1C)
                  (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O4_C)
                    (fun _ => x4) keep4C)
                  (hLC0 : cL_C.affHom.base 0 = x4) (hRC0 : cR_C.affHom.base 0 = x4),
                  IsIndependentOperatorObjectV2 Lam O1_C ∧ IsIndependentOperatorObjectV2 Lam O4_C ∧
                  IsOpFiniteRefinementV2 O1 O1_C (r1L ∘ p1L) ∧
                  IsOpFiniteRefinementV2 O4 O4_C (r4L ∘ p4L) ∧
                  IsOpFiniteRefinementV2 O1_L O1_C p1L ∧ IsOpFiniteRefinementV2 O4_L O4_C p4L ∧
                  h4HasLocalSkyModuleDataV1 O4_C x4 ∧
                  h4IsOpRefinementNear O4 O4_C (r4L ∘ p4L) x4 ∧
                  cL_C.spin = LL ∧ cL_C.affHom.base = cL.affHom.base ∧
                  (∀ a b, cL_C.kOp a b = cL.kOp (p1L a) (p4L b)) ∧
                  (∀ a1 a2 b1 b2, cL_C.TOp a1 a2 b1 b2 =
                    cL.TOp (p1L a1) (p1L a2) (p4L b1) (p4L b2)) ∧
                  (∀ a b, cL_C.FMod a b = cL.FMod (p1L a) (p4L b)) ∧
                  cR_C.spin = LR ∧ cR_C.affHom.base = cR.affHom.base ∧
                  (∀ a b, cR_C.kOp a b =
                    O4.phiOp (r4L (p4L b)) (r4R (p4R b)) ∘ cR.kOp (p1R a) (p4R b) ∘
                      O1.phiOp (r1R (p1R a)) (r1L (p1L a))) ∧
                  (∀ a b, cR_C.FMod a b =
                    O4.tauMod x4 (r4L (p4L b)) (r4R (p4R b)) ∘ cR.FMod (p1R a) (p4R b) ∘
                      O1.tauMod 0 (r1R (p1R a)) (r1L (p1L a))) ∧
                  IsRootedOpPhysicalComparisonV1 O1_C O4_C rho4 E4 phi4 psi4
                    cL_C Cs_C (hLC0.symm ▸ Ct_C) ∧
                  IsRootedOpPhysicalComparisonV1 O1_C O4_C rho4 E4 phi4 psi4
                    cR_C Cs_C (hRC0.symm ▸ Ct_C) ∧
                  uniqueCompIso O1_C O4_C cL_C cR_C)) ∧
   -- (4d) Conditioned finite diagram coherence across explicit Fin-indexed directed paths
   --      (same-refinement, cross-refinement, and central-spin obstruction).
   (∀ {Lam : ℂ} {V E : Type} [Fintype V] [Fintype E]
      (src tgt : E → V)
      (ι : V → Type) [∀ v : V, Fintype (ι v)]
      (O : ∀ v : V, IndependentOperatorTuple (ι v))
      (g hN : V → MetricField) (ρ : V → ℝ)
      (E_fr : V → Point → Matrix Index Index ℂ) (φ ψ : V → Point → Point)
      (h_e : ∀ e : E, CalibratedAffineHom (ι (src e)) (ι (tgt e)))
      (s_e : E → FullSpinGroup.Spin),
      (∀ v : V, IsIndependentOperatorObjectV2 Lam (O v) ∧
        CalibratedAffineRecovers (opToCalibratedAffine (O v)) (g v) ∧
        calPullbackAdm Lam (opToCalibratedAffine (O v)) (g v) (hN v) (ρ v) (E_fr v) (φ v) (ψ v)) →
      (∀ e : E, IsCalibratedAffinePhysicalArrow
        (opToCalibratedAffine (O (src e))) (opToCalibratedAffine (O (tgt e)))
        (ρ (tgt e)) (E_fr (tgt e)) (φ (tgt e)) (ψ (tgt e)) (h_e e) (s_e e)) →
      ∀ (v_s v_t : V)
        (k1 k2 : ℕ)
        (v1 : Fin (k1 + 1) → V) (e1 : Fin k1 → E)
        (base1 : Fin (k1 + 1) → MPt → MPt) (spin1 : Fin (k1 + 1) → FullSpinGroup.Spin)
        (v2 : Fin (k2 + 1) → V) (e2 : Fin k2 → E)
        (base2 : Fin (k2 + 1) → MPt → MPt) (spin2 : Fin (k2 + 1) → FullSpinGroup.Spin),
        v1 0 = v_s → v1 ⟨k1, Nat.lt_succ_self k1⟩ = v_t →
        (∀ i : Fin k1, src (e1 i) = v1 i.castSucc ∧ tgt (e1 i) = v1 i.succ) →
        base1 0 = id → spin1 0 = 1 →
        (∀ i : Fin k1,
          base1 i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e1 i)).base (base1 i.castSucc u)) ∧
          IsArrowComposite (hN (v1 i.succ)) (ρ (v1 i.succ)) (E_fr (v1 i.succ))
            (ψ (v1 i.succ) ((h_e (e1 i)).base 0)) (s_e (e1 i))
            (ψ (v1 i.castSucc) (base1 i.castSucc 0)) (spin1 i.castSucc)
            (ψ (v1 i.succ) (base1 i.succ 0)) (spin1 i.succ)) →
        v2 0 = v_s → v2 ⟨k2, Nat.lt_succ_self k2⟩ = v_t →
        (∀ i : Fin k2, src (e2 i) = v2 i.castSucc ∧ tgt (e2 i) = v2 i.succ) →
        base2 0 = id → spin2 0 = 1 →
        (∀ i : Fin k2,
          base2 i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e2 i)).base (base2 i.castSucc u)) ∧
          IsArrowComposite (hN (v2 i.succ)) (ρ (v2 i.succ)) (E_fr (v2 i.succ))
            (ψ (v2 i.succ) ((h_e (e2 i)).base 0)) (s_e (e2 i))
            (ψ (v2 i.castSucc) (base2 i.castSucc 0)) (spin2 i.castSucc)
            (ψ (v2 i.succ) (base2 i.succ 0)) (spin2 i.succ)) →
        let b1 := base1 ⟨k1, Nat.lt_succ_self k1⟩
        let s1 := spin1 ⟨k1, Nat.lt_succ_self k1⟩
        let b2 := base2 ⟨k2, Nat.lt_succ_self k2⟩
        let s2 := spin2 ⟨k2, Nat.lt_succ_self k2⟩
        -- (0) Path determinism: along each directed path (v1, e1) and (v2, e2), the iterated
        --     base germ and §8.3 full-spin label are uniquely determined.
        ((∀ (base1' : Fin (k1 + 1) → MPt → MPt) (spin1' : Fin (k1 + 1) → FullSpinGroup.Spin),
            base1' 0 = id → spin1' 0 = 1 →
            (∀ i : Fin k1,
              base1' i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e1 i)).base (base1' i.castSucc u)) ∧
              IsArrowComposite (hN (v1 i.succ)) (ρ (v1 i.succ)) (E_fr (v1 i.succ))
                (ψ (v1 i.succ) ((h_e (e1 i)).base 0)) (s_e (e1 i))
                (ψ (v1 i.castSucc) (base1' i.castSucc 0)) (spin1' i.castSucc)
                (ψ (v1 i.succ) (base1' i.succ 0)) (spin1' i.succ)) →
            base1' ⟨k1, Nat.lt_succ_self k1⟩ =ᶠ[𝓝 (0 : Point)] b1 ∧
            spin1' ⟨k1, Nat.lt_succ_self k1⟩ = s1) ∧
         (∀ (base2' : Fin (k2 + 1) → MPt → MPt) (spin2' : Fin (k2 + 1) → FullSpinGroup.Spin),
            base2' 0 = id → spin2' 0 = 1 →
            (∀ i : Fin k2,
              base2' i.succ =ᶠ[𝓝 (0 : Point)] (fun u => (h_e (e2 i)).base (base2' i.castSucc u)) ∧
              IsArrowComposite (hN (v2 i.succ)) (ρ (v2 i.succ)) (E_fr (v2 i.succ))
                (ψ (v2 i.succ) ((h_e (e2 i)).base 0)) (s_e (e2 i))
                (ψ (v2 i.castSucc) (base2' i.castSucc 0)) (spin2' i.castSucc)
                (ψ (v2 i.succ) (base2' i.succ 0)) (spin2' i.succ)) →
            base2' ⟨k2, Nat.lt_succ_self k2⟩ =ᶠ[𝓝 (0 : Point)] b2 ∧
            spin2' ⟨k2, Nat.lt_succ_self k2⟩ = s2)) ∧
        -- (i) Same-refinement path coherence & central-spin obstruction.
        (∀ {α_s α_t : Type} [Fintype α_s] [Fintype α_t]
          {c_p c_q : OpPhysicalComparison (ι v_s) (ι v_t)}
          {rs : MPt → ι v_s → H3ModQ → Prop} {rt : MPt → ι v_t → H3ModQ → Prop}
          (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α_s) (fun _ => O v_s) (fun _ => (0 : MPt)) rs)
          (Ct1 : H1SlitProjectiveCalibrationAtlasV1 (α := α_t) (fun _ => O v_t)
            (fun _ => c_p.affHom.base 0) rt)
          (Ct2 : H1SlitProjectiveCalibrationAtlasV1 (α := α_t) (fun _ => O v_t)
            (fun _ => c_q.affHom.base 0) rt),
          h4HasLocalSkyModuleDataV1 (O v_t) (c_p.affHom.base 0) →
          h4RootSliceStandardAtV1 Ct1 →
          (∀ h0 : c_p.affHom.base 0 = c_q.affHom.base 0, h0 ▸ Ct1 = Ct2) →
          IsRootedOpPhysicalComparisonV1 (O v_s) (O v_t) (ρ v_t) (E_fr v_t) (φ v_t) (ψ v_t)
            c_p Cs Ct1 →
          IsRootedOpPhysicalComparisonV1 (O v_s) (O v_t) (ρ v_t) (E_fr v_t) (φ v_t) (ψ v_t)
            c_q Cs Ct2 →
          c_p.affHom.base =ᶠ[𝓝 (0 : Point)] b1 → c_p.spin = s1 →
          c_q.affHom.base =ᶠ[𝓝 (0 : Point)] b2 → c_q.spin = s2 →
          ((b1 =ᶠ[𝓝 (0 : Point)] b2 ∧ s1 = s2) → uniqueCompIso (O v_s) (O v_t) c_p c_q) ∧
          (s1 ≠ s2 → ¬ OpPhysicalHomEquivV2 (O v_s) (O v_t) c_p c_q)) ∧
        -- (ii) Cross-refinement path coherence on arbitrary refinements anchored to (oldS, oldT).
        ((b1 =ᶠ[𝓝 (0 : Point)] b2 ∧ s1 = s2) →
          ∀ {αA βA γB δB α₀ β₀ α₁A β₁A α₂B β₂B : Type}
            [Fintype αA] [Fintype βA] [Fintype γB] [Fintype δB]
            [Fintype α₀] [Fintype β₀] [Fintype α₁A] [Fintype β₁A] [Fintype α₂B] [Fintype β₂B]
            {O_sA : IndependentOperatorTuple αA} {O_tA : IndependentOperatorTuple βA}
            {O_sB : IndependentOperatorTuple γB} {O_tB : IndependentOperatorTuple δB}
            {r_sA : αA → ι v_s} {r_tA : βA → ι v_t} {r_sB : γB → ι v_s} {r_tB : δB → ι v_t}
            {h_fromA : CalibratedAffineHom αA (ι v_s)} {h_toA : CalibratedAffineHom (ι v_t) βA}
            {h_fromB : CalibratedAffineHom γB (ι v_s)} {h_toB : CalibratedAffineHom (ι v_t) δB}
            {h_p h_q : CalibratedAffineHom (ι v_s) (ι v_t)}
            {c_p : OpPhysicalComparison αA βA} {c_q : OpPhysicalComparison γB δB}
            (oldS : H4OriginalRootAtEndpointV1 (α := α₀) (O v_s) 0)
            (oldT : H4OriginalRootAtEndpointV1 (α := β₀) (O v_t) (h_p.base 0))
            {asrc : MPt → αA → H3ModQ → Prop} {atgt : MPt → βA → H3ModQ → Prop}
            {bsrc : MPt → γB → H3ModQ → Prop} {btgt : MPt → δB → H3ModQ → Prop}
            (CsA : H1SlitProjectiveCalibrationAtlasV1 (α := αA × α₀) (fun _ : MPt => O v_s)
              (fun _ => (0 : MPt))
              (fun _ i q => (∃ a, r_sA a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ (O v_s).modDom 0 i))
            (CtA : H1SlitProjectiveCalibrationAtlasV1 (α := βA × β₀) (fun _ : MPt => O v_t)
              (fun _ => h_p.base 0)
              (fun _ j q => (∃ b, r_tA b = j) ∧
                ((q 0, q 1), (1 : ℂ)) ∈ (O v_t).modDom (h_p.base 0) j))
            (CsB : H1SlitProjectiveCalibrationAtlasV1 (α := γB × α₀) (fun _ : MPt => O v_s)
              (fun _ => (0 : MPt))
              (fun _ i q => (∃ a, r_sB a = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ (O v_s).modDom 0 i))
            (CtB : H1SlitProjectiveCalibrationAtlasV1 (α := δB × β₀) (fun _ : MPt => O v_t)
              (fun _ => h_p.base 0)
              (fun _ j q => (∃ b, r_tB b = j) ∧
                ((q 0, q 1), (1 : ℂ)) ∈ (O v_t).modDom (h_p.base 0) j))
            (A1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₁A) (fun _ => O_sA)
              (fun _ => (0 : MPt)) asrc)
            (A2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₁A) (fun _ => O_tA)
              (fun _ => c_p.affHom.base 0) atgt)
            (B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂B) (fun _ => O_sB)
              (fun _ => (0 : MPt)) bsrc)
            (B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂B) (fun _ => O_tB)
              (fun _ => c_q.affHom.base 0) btgt)
            (oldAS : α₁A → αA × α₀) (oldAT : β₁A → βA × β₀)
            (oldBS : α₂B → γB × α₀) (oldBT : β₂B → δB × β₀),
            let x_t := h_p.base 0
            IsIndependentOperatorObjectV2 Lam O_sA → IsIndependentOperatorObjectV2 Lam O_tA →
            IsIndependentOperatorObjectV2 Lam O_sB → IsIndependentOperatorObjectV2 Lam O_tB →
            h4HasLocalSkyModuleDataV1 (O v_t) x_t →
            (∀ᶠ u in 𝓝 x_t, h4MovingAffineClockAtV1 (O v_t) u) →
            IsOpFiniteRefinementV2 (O v_s) O_sA r_sA → IsOpFiniteRefinementV2 (O v_t) O_tA r_tA →
            IsOpFiniteRefinementV2 (O v_s) O_sB r_sB → IsOpFiniteRefinementV2 (O v_t) O_tB r_tB →
            h4HasLocalSkyModuleDataV1 O_tA x_t → h4HasLocalSkyModuleDataV1 O_tB x_t →
            h4IsOpRefinementNear (O v_t) O_tA r_tA x_t → h4IsOpRefinementNear (O v_t) O_tB r_tB x_t →
            h_fromA.base = id → h_fromA.Vsrc = O_sA.UY → h_fromA.f = (fun p => (r_sA p.1, p.2)) →
            IsCalibratedAffineComparison (opToCalibratedAffine O_sA) (opToCalibratedAffine (O v_s)) h_fromA →
            h_toA.base = id → h_toA.Vtgt = O_tA.UY → h_toA.fInv = (fun p => (r_tA p.1, p.2)) →
            IsCalibratedAffineComparison (opToCalibratedAffine (O v_t)) (opToCalibratedAffine O_tA) h_toA →
            (∀ a b z j, AtlasInChart (O v_t).OY ((O v_t).Q x_t a b z) j →
              atlasCoord (O v_t).phiY ((O v_t).Q x_t a b z) j ∈ h_toA.Vsrc j) →
            h_fromB.base = id → h_fromB.Vsrc = O_sB.UY → h_fromB.f = (fun p => (r_sB p.1, p.2)) →
            IsCalibratedAffineComparison (opToCalibratedAffine O_sB) (opToCalibratedAffine (O v_s)) h_fromB →
            h_toB.base = id → h_toB.Vtgt = O_tB.UY → h_toB.fInv = (fun p => (r_tB p.1, p.2)) →
            IsCalibratedAffineComparison (opToCalibratedAffine (O v_t)) (opToCalibratedAffine O_tB) h_toB →
            (∀ a b z j, AtlasInChart (O v_t).OY ((O v_t).Q x_t a b z) j →
              atlasCoord (O v_t).phiY ((O v_t).Q x_t a b z) j ∈ h_toB.Vsrc j) →
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine (O v_s)) (opToCalibratedAffine (O v_t))
              (ρ v_t) (E_fr v_t) (φ v_t) (ψ v_t) h_p s1 →
            IsCalibratedAffinePhysicalArrow
              (opToCalibratedAffine (O v_s)) (opToCalibratedAffine (O v_t))
              (ρ v_t) (E_fr v_t) (φ v_t) (ψ v_t) h_q s2 →
            h_p.base =ᶠ[𝓝 (0 : Point)] b1 → h_q.base =ᶠ[𝓝 (0 : Point)] b2 →
            c_p.spin = s1 → c_q.spin = s2 →
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O_sA) (opToCalibratedAffine O_tA) (c_p.affHom, c_p.spin)
              (h4CompAffHom (opToCalibratedAffine (O v_t))
                (h4CompAffHom (opToCalibratedAffine (O v_s)) h_fromA h_p) h_toA, s1) →
            CalibratedAffinePhysicalArrowGermEq
              (opToCalibratedAffine O_sB) (opToCalibratedAffine O_tB) (c_q.affHom, c_q.spin)
              (h4CompAffHom (opToCalibratedAffine (O v_t))
                (h4CompAffHom (opToCalibratedAffine (O v_s)) h_fromB h_q) h_toB, s2) →
            h4AnchoredEndpointRootV1 (C := oldS) r_sA CsA →
            h4AnchoredEndpointRootV1 (C := oldT) r_tA CtA →
            h4AnchoredEndpointRootV1 (C := oldS) r_sB CsB →
            h4AnchoredEndpointRootV1 (C := oldT) r_tB CtB →
            (∀ a, CsA.index (oldAS a) = r_sA (A1.index a)) →
            (∀ b, CtA.index (oldAT b) = r_tA (A2.index b)) →
            (∀ a, CsB.index (oldBS a) = r_sB (B1.index a)) →
            (∀ b, CtB.index (oldBT b) = r_tB (B2.index b)) →
            (∀ s, A1.flat s = CsA.flat 0) → (∀ s, A2.flat s = CtA.flat 0) →
            (∀ s, B1.flat s = CsB.flat 0) → (∀ s, B2.flat s = CtB.flat 0) →
            (∀ a q, ((q 0, q 1), (1 : ℂ)) ∈ O_sA.modDom 0 a → asrc 0 a q) →
            (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O_tA.modDom (c_p.affHom.base 0) b →
              atgt (c_p.affHom.base 0) b q) →
            h4SameOriginalRootSliceV1 CsA A1 oldAS → h4SameOriginalRootSliceV1 CtA A2 oldAT →
            h4SameOriginalRootSliceV1 CsB B1 oldBS → h4SameOriginalRootSliceV1 CtB B2 oldBT →
            IsRootedOpPhysicalComparisonV1 O_sA O_tA (ρ v_t) (E_fr v_t) (φ v_t) (ψ v_t) c_p A1 A2 →
            IsRootedOpPhysicalComparisonV1 O_sB O_tB (ρ v_t) (E_fr v_t) (φ v_t) (ψ v_t) c_q B1 B2 →
            ∃ (mC nC : ℕ)
              (O_sC : IndependentOperatorTuple (Fin mC))
              (O_tC : IndependentOperatorTuple (Fin nC))
              (p_sA : Fin mC → αA) (p_tA : Fin nC → βA)
              (p_sB : Fin mC → γB) (p_tB : Fin nC → δB)
              (c_p_C c_q_C : OpPhysicalComparison (Fin mC) (Fin nC))
              (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
              letI := fγC
              letI := fδC
              let keep1C : MPt → Fin mC → H3ModQ → Prop := fun _ a q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O_sC.modDom 0 a
              let keep2C : MPt → Fin nC → H3ModQ → Prop := fun _ b q =>
                ((q 0, q 1), (1 : ℂ)) ∈ O_tC.modDom x_t b
              ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ => O_sC)
                  (fun _ => (0 : MPt)) keep1C)
                (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ => O_tC)
                  (fun _ => x_t) keep2C)
                (hpC0 : c_p_C.affHom.base 0 = x_t) (hqC0 : c_q_C.affHom.base 0 = x_t),
                IsIndependentOperatorObjectV2 Lam O_sC ∧ IsIndependentOperatorObjectV2 Lam O_tC ∧
                IsOpFiniteRefinementV2 (O v_s) O_sC (r_sA ∘ p_sA) ∧
                IsOpFiniteRefinementV2 (O v_t) O_tC (r_tA ∘ p_tA) ∧
                IsOpFiniteRefinementV2 O_sA O_sC p_sA ∧ IsOpFiniteRefinementV2 O_tA O_tC p_tA ∧
                h4HasLocalSkyModuleDataV1 O_tC x_t ∧
                h4IsOpRefinementNear (O v_t) O_tC (r_tA ∘ p_tA) x_t ∧
                c_p_C.spin = s1 ∧ c_p_C.affHom.base = c_p.affHom.base ∧
                (∀ a b, c_p_C.kOp a b = c_p.kOp (p_sA a) (p_tA b)) ∧
                (∀ a1 a2 b1 b2, c_p_C.TOp a1 a2 b1 b2 =
                  c_p.TOp (p_sA a1) (p_sA a2) (p_tA b1) (p_tA b2)) ∧
                (∀ a b, c_p_C.FMod a b = c_p.FMod (p_sA a) (p_tA b)) ∧
                c_q_C.spin = s2 ∧ c_q_C.affHom.base = c_q.affHom.base ∧
                (∀ a b, c_q_C.kOp a b =
                  (O v_t).phiOp (r_tA (p_tA b)) (r_tB (p_tB b)) ∘ c_q.kOp (p_sB a) (p_tB b) ∘
                    (O v_s).phiOp (r_sB (p_sB a)) (r_sA (p_sA a))) ∧
                (∀ a b, c_q_C.FMod a b =
                  (O v_t).tauMod x_t (r_tA (p_tA b)) (r_tB (p_tB b)) ∘ c_q.FMod (p_sB a) (p_tB b) ∘
                    (O v_s).tauMod 0 (r_sB (p_sB a)) (r_sA (p_sA a))) ∧
                IsRootedOpPhysicalComparisonV1 O_sC O_tC (ρ v_t) (E_fr v_t) (φ v_t) (ψ v_t)
                  c_p_C Cs_C (hpC0.symm ▸ Ct_C) ∧
                IsRootedOpPhysicalComparisonV1 O_sC O_tC (ρ v_t) (E_fr v_t) (φ v_t) (ψ v_t)
                  c_q_C Cs_C (hqC0.symm ▸ Ct_C) ∧
                uniqueCompIso O_sC O_tC c_p_C c_q_C)))

end ProjectiveTwistorEinsteinGerms.Cards

end
