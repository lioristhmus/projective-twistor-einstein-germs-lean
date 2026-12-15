module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_rooted_physical_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_moving_full_spin_original_root_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6_simultaneous_diagram_v1

/-!
# Appendix J.5 / Audit Item S4 Pure Definitions: Pre-Chosen Objectwise Comparisons
`Can(g)` and `β_O = Q(θ_O) ∘ ρ_O`, Moving Naturality, and Shared Source-Side `α_A`
(`D_j_6e_shared_beta_v1`)

Pure definition card (zero `T_*`, `C_*`, or `S_*` imports; zero proof terms; imports ONLY 6
registered `D_*` cards ALREADY inside `T_9_12` statement transitive imports; zero division by `Λ`;
zero legacy V2 or raw `opModGen0` predicates) providing the shared objectwise data structures and
interfaces for Paper 1 v1.1 `T_9_12` Audit Item S4
(manuscript
Theorem J.6 L5269–5319 and Theorem 9.12 L2011–2024):

1. **S2-aligned helper predicates, domain-inclusion & `TOp`-wiring guards, and exact H.4 physical Hom-quotient carriers**:
   - `j6eCalPullbackAdm`, `j6eSkyCoversIso`, `j6eSkyCoversOv`, `j6eUniqueCompIso`,
     `j6eUniqueCompIsoWithShadow`, `j6eTransportedRootAt`, `j6eRefRootSliceAnchoredTo`,
     `j6eRootSliceAnchoredTo`, `j6eIsAnchoredRefLift`;
   - `j6eChartChangeTOp`, `j6eBridgedCompTOp`, `j6eCompDomainGuard`,
     `j6eBridgedCompDomainGuard`, `j6eChartChangeDomainGuard` (non-vacuous `opCompDtgt`/`OOp`
     domain-inclusion guards and exact `TOp` conjugation/composition formulas on every composition
     and chart-change step, preventing empty or off-sky chart bypasses);
   - `J6eCalAffArrow`, `J6eCalAffGermRel`, `J6eQCalAff`, `J6eRootedOpRef`, `J6eCommonRefOpEquiv`,
     `J6eQRootedOpRef` (definitionally aligned with `T_h_4c2c_common_refinement_and_hom_bijection_v1`
     Clause 2b / 3c.3).
2. **Explicit unpacked fixed-mark rooted comparison leg data (`J6eFixedMarkLegData`)**:
   - Bundles the actual chosen refinements `(O₁^leg, O₂^leg)`, finite `Fin`-indexed root atlases
     `(N1, N2)`, single-step refinement maps `(h_from_src, h_to_src, h_from_tgt, h_to_tgt)`, and
     explicit opposite rooted physical operator/module comparisons `(cTo, cFrom)` as DATA (not hidden
     behind an existential inside each morphism!), with `J6eFixedMarkLegData.symm`,
     `IsValidJ6eFixedMarkLegData`, `J6eFixedMarkLegComp`, and `J6eFixedMarkLegSquare`.
3. **Pre-chosen germ-invariant canonical model assignment `Can : (Λ, g) ↦ Can(g)`**:
   - `J6eCanonicalModelData`, `J6eCanonicalModelAssignment`, `IsValidJ6eCanonicalModelData`:
     packages a canonical germ representative `g_can =ᶠ[𝓝 0] g`, `S_can, C_can, Q_can, h_can_to,
     h_can_from` (`J6CanonicalModel` on `g_can` + `T_5_7` Clause 1a chart inclusions), admissible
     canonical normal chart `(hN_can, ρ_can, E_can, φ_can, ψ_can)` on `g_can`, open moving
     neighborhood `W_can ∋ 0`, analytic normalized cone flat `f_can`, and moving endpoint original
     root atlases `oldQ_can : ∀ x ∈ W_can, H4OriginalRootAtEndpointV1 Q_can x`.
4. **Pre-chosen objectwise simultaneous comparison assignment `β : (Λ, O, root) ↦ β_O`**:
   - `J6eObjectBetaData`, `J6eObjectBetaEntry`, `J6eObjectBetaAssignment`,
     `IsValidJ6eObjectBetaEntry`: chosen ONCE AND FOR ALL before any morphisms from `(Λ, O, root)`,
     evaluating `Can` at `ℛ(O)` and recording the exact `Q(θ_O) ∘ ρ_O` factorization (both
     calibrated-affine with literal `.base = id` and actual S2-composed rooted operator/module
     identification `J6eFixedMarkLegComp` equating `Q(θ_O).cTo ∘ ρ_O.cTo ≃ β_O.cTo`), unpacked legs
     `(rhoLeg, QthetaLeg, betaLeg)`, moving refinement neighborhood `W_beta`, and shared normal
     chart radius `ρ_O` for `(O, O^β, Q_can, Q_can^β)`.
5. **Actual S2-composed naturality square (`J6eActualNaturalitySquare`)**, **transport square
   (`J6eTransportSquare`)**, **pasted composable square (`J6ePastedCompositeSquare`)**, and
   **curved off-origin moving flag/pencil/infinity-pair covariance (`J6eOffOriginMovingFlagPencilCov`)**
   for the exact same pre-fixed objectwise comparisons `β(O₁)`, `β(O₂)`, `β(O₃)`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### 1. S2-Aligned Admissibility, Uniqueness, Anchoring, and Exact Physical Hom Quotients -/

/-- Moving-base-pullback admissibility of a canonical normal chart `(hN, ρ, E, φ, ψ)` for a
calibrated affine object `C` recovering `g` (identical to S2 `calPullbackAdm`). -/
def j6eCalPullbackAdm {ι : Type} (Λ : ℂ) (C : CalibratedAffineTuple ι)
    (g hN : MetricField) (ρ : ℝ)
    (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point) : Prop :=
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

/-- Conic open sky-covering comparison domain `W_eq` for two physical operator comparisons
`c₁, c₂ : O₁ → O₂` (matching `T_j_6d` / `T_9_12` `SkyCoversIso`). -/
def j6eSkyCoversIso {ι κ : Type}
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (c₁ c₂ : OpPhysicalComparison ι κ) (W_eq : ι → κ → Set F1PhasePt) : Prop :=
  (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
    W_eq i j ⊆ opCompDtgt O₁ O₂ c₁.affHom i j ∩ opCompDtgt O₁ O₂ c₂.affHom i j) ∧
  (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
    t' ≠ 0 →
    let p := O₁.Q 0 ab1 ab2 z
    let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
    AtlasInChart O₁.OY p i → AtlasInChart O₂.OY p' j →
    atlasCoord O₁.phiY p i ∈ c₁.affHom.Vsrc i →
    atlasCoord O₁.phiY p i ∈ c₂.affHom.Vsrc i →
    atlasCoord O₂.phiY p' j ∈ c₁.affHom.Vtgt j →
    atlasCoord O₂.phiY p' j ∈ c₂.affHom.Vtgt j →
    AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
    AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
    f1ContactToPhase (atlasCoord O₂.phiY p' j) t' ∈ W_eq i j)

/-- Conic open sky-covering pairwise overlap domain `W_ov` for two physical operator comparisons
`c₁, c₂ : O₁ → O₂` (matching `T_j_6d` / `T_9_12` `SkyCoversOv`). -/
def j6eSkyCoversOv {ι κ : Type}
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (c₁ c₂ : OpPhysicalComparison ι κ) (i₁ i₂ : ι) (j₁ j₂ : κ) (W_ov : Set F1PhasePt) : Prop :=
  IsOpen W_ov ∧ f1IsConic W_ov ∧
  W_ov ⊆ opCompDov O₁ O₂ c₁.affHom i₁ i₂ j₁ j₂ ∩ opCompDov O₁ O₂ c₂.affHom i₁ i₂ j₁ j₂ ∧
  ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
    t' ≠ 0 →
    let p := O₁.Q 0 ab1 ab2 z
    let p' := O₂.Q (c₁.affHom.base 0) ab1' ab2' z'
    AtlasInChart O₁.OY p i₁ → AtlasInChart O₁.OY p i₂ →
    AtlasInChart O₂.OY p' j₁ → AtlasInChart O₂.OY p' j₂ →
    AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₁.affHom.Vsrc c₁.affHom.f p p' →
    AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY c₂.affHom.Vsrc c₂.affHom.f p p' →
    f1ContactToPhase (atlasCoord O₂.phiY p' j₁) t' ∈ W_ov

/-- Normalized comparison equivalence plus uniqueness of the normalized unitary `P` on a
sky-covering conic open germ neighborhood (identical to S2 `uniqueCompIso`). -/
def j6eUniqueCompIso {ι κ : Type}
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (cA cB : OpPhysicalComparison ι κ) : Prop :=
  OpPhysicalHomEquivV2 O₁ O₂ cA cB ∧
  ∀ P P' : ι → κ → F1ZSym,
    OpNormalizedCompIsoV2 O₁ O₂ cA cB P →
    OpNormalizedCompIsoV2 O₁ O₂ cA cB P' →
    ∃ W_eq : ι → κ → Set F1PhasePt,
      j6eSkyCoversIso O₁ O₂ cA cB W_eq ∧
      ∀ i j, f1ZEqOn (W_eq i j) (P' i j) (P i j)

/-- Strengthened normalized 2-isomorphism package pairing `j6eUniqueCompIso` with the identity
rank-4 local-twistor shadow `j3RelativeLTMatrix cA cB = 1` and explicit `J6NormalizedRepComparison`
overlap descent (`T_j_6d` Clause 2 / readback L121). -/
def j6eUniqueCompIsoWithShadow {ι κ : Type}
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (cA cB : OpPhysicalComparison ι κ) : Prop :=
  ∃ P : ι → κ → F1ZSym,
    OpNormalizedCompIsoV2 O₁ O₂ cA cB P ∧
    j6eUniqueCompIso O₁ O₂ cA cB ∧
    j3RelativeLTMatrix cA cB = 1 ∧
    (∀ (i₁ i₂ : ι) (j₁ j₂ : κ),
      ∃ W_ov : Set F1PhasePt,
        j6eSkyCoversOv O₁ O₂ cA cB i₁ i₂ j₁ j₂ W_ov ∧
        J6NormalizedRepComparison W_ov (O₂.phiOp j₁ j₂)
          (cB.TOp i₁ i₂ j₁ j₂) (cA.TOp i₁ i₂ j₁ j₂) (P i₁ j₁) (P i₂ j₂)) ∧
    (∀ (i₁ i₂ : ι) (j₁ j₂ : κ) (l_i : F1ZSym → F1ZSym) (U_ij V_ij : F1ZSym),
      cA.TOp i₁ i₂ j₁ j₂ = j6CompUnit l_i U_ij V_ij →
      ∃ W_ov : Set F1PhasePt,
        j6eSkyCoversOv O₁ O₂ cA cB i₁ i₂ j₁ j₂ W_ov ∧
        J6NormalizedRepComparison W_ov (O₂.phiOp j₁ j₂)
          (cB.TOp i₁ i₂ j₁ j₂) (j6CompUnit l_i U_ij V_ij) (P i₁ j₁) (P i₂ j₂))

/-- Transported original root atlas from `(O, x0)` to the reindexed pullback `(O_pb, 0)`
(identical to S2 `stmt-v002` `transportedRootAt`). -/
def j6eTransportedRootAt {ι α : Type} [Fintype α]
    {O O_pb : IndependentOperatorTuple ι}
    {x0 : MPt} {r r_pb : MPt → ι → H3ModQ → Prop}
    (C_x : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => x0) r)
    (C_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O_pb)
      (fun _ => (0 : MPt)) r_pb) : Prop :=
  (∀ a, C_pb.index a = C_x.index a ∧ C_pb.V a = C_x.V a ∧
    ((0 : MPt) ∈ C_pb.X a ↔ x0 ∈ C_x.X a)) ∧
  (∀ a, C_pb.standard a 0 = C_x.standard a x0) ∧
  C_pb.flat 0 = C_x.flat x0 ∧
  (∀ a q, (C_pb.line a).frame.line (0, q) = (C_x.line a).frame.line (x0, q) ∧
    (C_pb.line a).frame.relativeSquare (0, q) = (C_x.line a).frame.relativeSquare (x0, q)) ∧
  (∀ a, (C_pb.line a).frame.baseFrame 0 = (C_x.line a).frame.baseFrame x0)

/-- A slit-projective root atlas `N` on a finite refinement `(O', ref)` of `O` at `x : MPt` is
anchored to the original endpoint root `old : H4OriginalRootAtEndpointV1 O x`. -/
def j6eRefRootSliceAnchoredTo {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {x : MPt}
    (ref : κ → ι)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) O x)
    {r : MPt → κ → H3ModQ → Prop}
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O') (fun _ => x) r) : Prop :=
  (∀ b q, ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x b → r x b q) ∧
  ∃ (C : H1SlitProjectiveCalibrationAtlasV1 (α := κ × α₀) (fun _ : MPt => O) (fun _ => x)
      (fun _ i q => (∃ b : κ, ref b = i) ∧ ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i))
    (oldN : γ → κ × α₀),
    h4AnchoredEndpointRootV1 (C := old) ref C ∧
    (∀ a, C.index (oldN a) = ref (N.index a)) ∧
    (∀ s, N.flat s = C.flat 0) ∧
    h4SameOriginalRootSliceV1 C N oldN

/-- Special case of `j6eRefRootSliceAnchoredTo` on the unrefined object (`ref = id`). -/
abbrev j6eRootSliceAnchoredTo {ι α₀ γ : Type} [Fintype ι] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {x : MPt}
    (old : H4OriginalRootAtEndpointV1 (α := α₀) O x)
    {r : MPt → ι → H3ModQ → Prop}
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ => x) r) : Prop :=
  j6eRefRootSliceAnchoredTo (id : ι → ι) old N

/-- Anchored finite-refinement rooted physical lift `c : O₁' → O₂'` of a calibrated-affine
physical arrow `(h, s) : O₁ → O₂` along refinements `(r1, r2)` anchored to `(oldS, oldT)`. -/
def j6eIsAnchoredRefLift {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀] {m n : ℕ}
    (O₁ : IndependentOperatorTuple ι) (O₂ : IndependentOperatorTuple κ)
    (O₁' : IndependentOperatorTuple (Fin m)) (O₂' : IndependentOperatorTuple (Fin n))
    (r1 : Fin m → ι) (r2 : Fin n → κ)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (h : CalibratedAffineHom ι κ) (s : FullSpinGroup.Spin)
    (x₂ : MPt)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂ x₂)
    (c : OpPhysicalComparison (Fin m) (Fin n)) : Prop :=
  c.affHom.base = h.base ∧ c.spin = s ∧
  h4HasLocalSkyModuleDataV1 O₂' x₂ ∧
  h4IsOpRefinementNear O₂ O₂' r2 x₂ ∧
  ∃ (hc0 : c.affHom.base 0 = x₂),
    (∃ (h_from1 : CalibratedAffineHom (Fin m) ι) (h_to2 : CalibratedAffineHom κ (Fin n)),
      h_from1.base = id ∧ h_from1.Vsrc = O₁'.UY ∧
      h_from1.f = (fun p => (r1 p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₁') (opToCalibratedAffine O₁) h_from1 ∧
      h_to2.base = id ∧ h_to2.Vtgt = O₂'.UY ∧
      h_to2.fInv = (fun p => (r2 p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₂) (opToCalibratedAffine O₂') h_to2 ∧
      (∀ a b z j, AtlasInChart O₂.OY (O₂.Q x₂ a b z) j →
        atlasCoord O₂.phiY (O₂.Q x₂ a b z) j ∈ h_to2.Vsrc j) ∧
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine O₁') (opToCalibratedAffine O₂')
        (c.affHom, c.spin)
        (h4CompAffHom (opToCalibratedAffine O₂)
          (h4CompAffHom (opToCalibratedAffine O₁) h_from1 h) h_to2, s)) ∧
    ∃ (k1 k2 : ℕ)
      (C1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ : MPt => O₁')
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁'.modDom 0 a))
      (C2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ : MPt => O₂')
        (fun _ => c.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₂'.modDom (c.affHom.base 0) b)),
      j6eRefRootSliceAnchoredTo r1 oldS C1 ∧
      j6eRefRootSliceAnchoredTo r2 oldT (hc0 ▸ C2) ∧
      IsRootedOpPhysicalComparisonV1 O₁' O₂' ρ E φ ψ c C1 C2

/-- Exact chart-conjugated overlap unitary `TOp` on a common refinement `(O1_C, O2_C)` induced from
`c2 : O1_B → O2_B` across ambient `(O1, O2)` (matching `T_h_4c2c_common_refinement_and_arrow_lift_v1`
Clause 1). -/
def j6eChartChangeTOp {ι κ γ δ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (c2 : OpPhysicalComparison γ δ)
    (iA1 iA2 iB1 iB2 : ι) (jA1 jA2 jB1 jB2 : κ)
    (u1 u2 : γ) (v1 v2 : δ) : F1ZSym :=
  let dS := f1ZProd 0 0 (O1.COp iB1 iA1 iA2) (f1ZAdjoint 0 (O1.COp iB1 iB2 iA2))
  let dT := f1ZProd 0 0 (O2.COp jA1 jB1 jB2) (f1ZAdjoint 0 (O2.COp jA1 jA2 jB2))
  f1ZProd 0 0
    (O2.phiOp jA1 jB1
      (f1ZProd 0 0 (c2.kOp u1 v1 dS) (c2.TOp u1 u2 v1 v2)))
    dT

/-- Exact bridged-composition overlap unitary `TOp` for `c₂ ∘ O_m.phiOp m2 m1 ∘ c₁`, where `c₁`
lands in chart `m1` of ambient `O_m` and `c₂` starts from chart `m2` of `O_m` (matching
`T_h_4c2c_common_refinement_op_conjugation_v1` followed by `j6CompUnit`). -/
def j6eBridgedCompTOp {ι₁ ι₂₁ ι₂₂ ι₃ ι_m : Type}
    (O_m : IndependentOperatorTuple ι_m)
    (c₁ : OpPhysicalComparison ι₁ ι₂₁) (c₂ : OpPhysicalComparison ι₂₂ ι₃)
    (i1_1 i1_2 : ι₁) (j1_1 j1_2 : ι₂₁) (i2_1 i2_2 : ι₂₂) (j2_1 j2_2 : ι₃)
    (m1_1 m1_2 m2_1 m2_2 : ι_m) : F1ZSym :=
  let dM := f1ZProd 0 0 (O_m.COp m2_1 m1_1 m1_2) (f1ZAdjoint 0 (O_m.COp m2_1 m2_2 m1_2))
  j6CompUnit (c₂.kOp i2_1 j2_1)
    (f1ZProd 0 0 (O_m.phiOp m2_1 m1_1 (c₁.TOp i1_1 i1_2 j1_1 j1_2)) dM)
    (c₂.TOp i2_1 i2_2 j2_1 j2_2)

/-- Exact domain-inclusion guard for a direct operator/module composition `c_comp = c₂ ∘ c₁`:
every point `q ∈ opCompDtgt O_s' O_t' h_comp a b` lies inside the verified domain
`opCompDtgt O_m2 O_t2 h₂ (i2 b) (j2 b)` of `c₂` and maps via `opCompPhaseMap O_m2 h₂ (i2 b) (j2 b)`
into the verified domain `opCompDtgt O_s1 O_m1 h₁ (i1 a) (j1 b)` of `c₁`.
Prevents empty or off-sky intermediate charts from bypassing `c₁` or `c₂`. -/
def j6eCompDomainGuard {ι₁ ι₂₁ ι₂₂ ι₃ α β : Type}
    (O_s1 : IndependentOperatorTuple ι₁) (O_m1 : IndependentOperatorTuple ι₂₁)
    (h₁ : CalibratedAffineHom ι₁ ι₂₁)
    (O_m2 : IndependentOperatorTuple ι₂₂) (O_t2 : IndependentOperatorTuple ι₃)
    (h₂ : CalibratedAffineHom ι₂₂ ι₃)
    (O_s' : IndependentOperatorTuple α) (O_t' : IndependentOperatorTuple β)
    (h_comp : CalibratedAffineHom α β)
    (i1 : α → ι₁) (j1 : β → ι₂₁) (i2 : β → ι₂₂) (j2 : β → ι₃) : Prop :=
  ∀ a b,
    opCompDtgt O_s' O_t' h_comp a b ⊆ opCompDtgt O_m2 O_t2 h₂ (i2 b) (j2 b) ∧
    Set.MapsTo (opCompPhaseMap O_m2 h₂ (i2 b) (j2 b))
      (opCompDtgt O_s' O_t' h_comp a b)
      (opCompDtgt O_s1 O_m1 h₁ (i1 a) (j1 b))

/-- Exact domain-inclusion guard for a bridged operator/module composition
`c_comp = c₂ ∘ O_m.phiOp m2 m1 ∘ c₁`: every `q ∈ opCompDtgt O_s' O_t' h_comp a b` lies inside
`opCompDtgt O_m2 O_t2 h₂ (i2 b) (j2 b)`, maps via `opCompPhaseMap O_m2 h₂ (i2 b) (j2 b)` into the
verified ambient overlap `O_m.OOp (m2 b) (m1 b)`, and maps via
`f1ContactSymplect (O_m.phiY (m2 b) (m1 b)) (O_m.cY (m2 b) (m1 b))` into
`opCompDtgt O_s1 O_m1 h₁ (i1 a) (j1 b)`. -/
def j6eBridgedCompDomainGuard {ι₁ ι₂₁ ι₂₂ ι₃ ι_m α β : Type}
    (O_s1 : IndependentOperatorTuple ι₁) (O_m1 : IndependentOperatorTuple ι₂₁)
    (h₁ : CalibratedAffineHom ι₁ ι₂₁)
    (O_m : IndependentOperatorTuple ι_m)
    (O_m2 : IndependentOperatorTuple ι₂₂) (O_t2 : IndependentOperatorTuple ι₃)
    (h₂ : CalibratedAffineHom ι₂₂ ι₃)
    (O_s' : IndependentOperatorTuple α) (O_t' : IndependentOperatorTuple β)
    (h_comp : CalibratedAffineHom α β)
    (i1 : α → ι₁) (j1 : β → ι₂₁) (m1 m2 : β → ι_m) (i2 : β → ι₂₂) (j2 : β → ι₃) : Prop :=
  ∀ a b,
    opCompDtgt O_s' O_t' h_comp a b ⊆ opCompDtgt O_m2 O_t2 h₂ (i2 b) (j2 b) ∧
    Set.MapsTo (opCompPhaseMap O_m2 h₂ (i2 b) (j2 b))
      (opCompDtgt O_s' O_t' h_comp a b)
      (O_m.OOp (m2 b) (m1 b)) ∧
    Set.MapsTo (f1ContactSymplect (O_m.phiY (m2 b) (m1 b)) (O_m.cY (m2 b) (m1 b)) ∘
        opCompPhaseMap O_m2 h₂ (i2 b) (j2 b))
      (opCompDtgt O_s' O_t' h_comp a b)
      (opCompDtgt O_s1 O_m1 h₁ (i1 a) (j1 b))

/-- Exact domain-inclusion guard for a common-refinement chart-change conjugation
`c_C = O_t.phiOp jA jB ∘ c_B ∘ O_s.phiOp iB iA`: enforces both the chart-domain inclusions
(`T_h_4c2c_common_refinement_and_arrow_lift_v1` Clause 1) and the phase-domain inclusions into
`O_t.OOp`, `opCompDtgt O_sB O_tB h_B`, and `O_s.OOp` (`T_h_4c2c_conjugate_aff_hom_v1`). -/
def j6eChartChangeDomainGuard {ι_s ι_t γ δ α β : Type}
    (O_s : IndependentOperatorTuple ι_s) (O_t : IndependentOperatorTuple ι_t)
    (O_sB : IndependentOperatorTuple γ) (O_tB : IndependentOperatorTuple δ)
    (h_B : CalibratedAffineHom γ δ)
    (O_sC : IndependentOperatorTuple α) (O_tC : IndependentOperatorTuple β)
    (h_C : CalibratedAffineHom α β)
    (iA iB : α → ι_s) (jA jB : β → ι_t) (q1 : α → γ) (q2 : β → δ) : Prop :=
  (∀ a, O_sC.UY a ⊆ O_s.OY (iA a) (iB a) ∧
    Set.MapsTo (O_s.phiY (iA a) (iB a)) (O_sC.UY a) (O_sB.UY (q1 a))) ∧
  (∀ b, O_tC.UY b ⊆ O_t.OY (jA b) (jB b) ∧
    Set.MapsTo (O_t.phiY (jA b) (jB b)) (O_tC.UY b) (O_tB.UY (q2 b))) ∧
  ∀ a b,
    opCompDtgt O_sC O_tC h_C a b ⊆ O_t.OOp (jA b) (jB b) ∧
    Set.MapsTo (f1ContactSymplect (O_t.phiY (jA b) (jB b)) (O_t.cY (jA b) (jB b)))
      (opCompDtgt O_sC O_tC h_C a b)
      (opCompDtgt O_sB O_tB h_B (q1 a) (q2 b)) ∧
    Set.MapsTo (opCompPhaseMap O_sB h_B (q1 a) (q2 b) ∘
        f1ContactSymplect (O_t.phiY (jA b) (jB b)) (O_t.cY (jA b) (jB b)))
      (opCompDtgt O_sC O_tC h_C a b)
      (O_s.OOp (iB a) (iA a))

/-- Calibrated-affine physical arrow carrier (`T_h_4c2c_common_refinement_and_hom_bijection_v1` 2b). -/
abbrev J6eCalAffArrow {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point) : Type :=
  {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      rho E phi psi q.1 q.2}

/-- Germ equivalence on calibrated-affine physical arrows. -/
abbrev J6eCalAffGermRel {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point) :
    J6eCalAffArrow O1 O2 rho E phi psi → J6eCalAffArrow O1 O2 rho E phi psi → Prop :=
  fun q1 q2 =>
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      q1.1 q2.1

/-- Calibrated-affine physical Hom quotient `QCalAff`. -/
abbrev J6eQCalAff {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point) : Type :=
  Quot (J6eCalAffGermRel O1 O2 rho E phi psi)

/-- Anchored finite-refinement rooted physical operator representative carrier (`RootedOpRef`,
verbatim from `T_h_4c2c_common_refinement_and_hom_bijection_v1` Clause 2b / 3c.3). -/
abbrev J6eRootedOpRef (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (W2 : Set MPt)
    (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x) : Type :=
  {d : Σ (n1 n2 : ℕ),
      IndependentOperatorTuple (Fin n1) × IndependentOperatorTuple (Fin n2) ×
      (Fin n1 → ι) × (Fin n2 → κ) ×
      CalibratedAffineHom (Fin n1) ι × CalibratedAffineHom κ (Fin n2) ×
      OpPhysicalComparison (Fin n1) (Fin n2) //
    let C1 := opToCalibratedAffine O1
    let C2 := opToCalibratedAffine O2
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
      ∃ (Cs : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.1 × α₀) (fun _ : MPt => O1)
          (fun _ => (0 : MPt)) keepS)
        (Ct : H1SlitProjectiveCalibrationAtlasV1 (α := Fin d.2.1 × β₀) (fun _ : MPt => O2)
          (fun _ => x2) keepT)
        (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O1')
          (fun _ => (0 : MPt)) keep1)
        (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := δ) (fun _ : MPt => O2')
          (fun _ => x2) keep2)
        (old1 : γ → Fin d.1 × α₀) (old2 : δ → Fin d.2.1 × β₀),
        h4AnchoredEndpointRootV1 (C := oldS) ref1 Cs ∧
        h4AnchoredEndpointRootV1 (C := oldT x2 hx2) ref2 Ct ∧
        (∀ a, Cs.index (old1 a) = ref1 (N1.index a)) ∧
        (∀ a, Ct.index (old2 a) = ref2 (N2.index a)) ∧
        (∀ s, N1.flat s = Cs.flat 0) ∧ (∀ s, N2.flat s = Ct.flat 0) ∧
        h4SameOriginalRootSliceV1 Cs N1 old1 ∧ h4SameOriginalRootSliceV1 Ct N2 old2 ∧
        IsRootedOpPhysicalComparisonV1 O1' O2' rho E phi psi comp N1 N2)}

/-- Common-refinement equivalence relation `CommonRefOpEquiv` on `J6eRootedOpRef` (verbatim from
`T_h_4c2c_common_refinement_and_hom_bijection_v1` Clause 2b / 3c.3). -/
abbrev J6eCommonRefOpEquiv (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (W2 : Set MPt)
    (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x) :
    J6eRootedOpRef Lam O1 O2 rho E phi psi oldS W2 oldT →
    J6eRootedOpRef Lam O1 O2 rho E phi psi oldS W2 oldT → Prop :=
  fun d1 d2 =>
    let C1 := opToCalibratedAffine O1
    let C2 := opToCalibratedAffine O2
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
      h4HasLocalSkyModuleDataV1 O2_C x2 ∧
      h4IsOpRefinementNear O2 O2_C r2C x2 ∧
      h4IsOpRefinementNear O2_A O2_C p2A x2 ∧
      h_from1C.base = id ∧ h_from1C.Vsrc = O1_C.UY ∧
      h_from1C.f = (fun p => (r1C p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O1_C) C1 h_from1C ∧
      h_to2C.base = id ∧ h_to2C.Vtgt = O2_C.UY ∧
      h_to2C.fInv = (fun p => (r2C p.1, p.2)) ∧
      IsCalibratedAffineComparison C2 (opToCalibratedAffine O2_C) h_to2C ∧
      (∀ a b z j, AtlasInChart O2.OY (O2.Q x2 a b z) j →
        atlasCoord O2.phiY (O2.Q x2 a b z) j ∈ h_to2C.Vsrc j) ∧
      c1_C.spin = c1.spin ∧ c2_C.spin = c2.spin ∧
      (∀ a b, opCompDtgt O1_C O2_C c1_C.affHom a b ⊆
        opCompDtgt O1_A O2_A c1.affHom (p1A a) (p2A b)) ∧
      (∀ a b, c1_C.kOp a b = c1.kOp (p1A a) (p2A b)) ∧
      (∀ a1 a2 b1 b2, c1_C.TOp a1 a2 b1 b2 = c1.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
      (∀ a b, c1_C.FMod a b = c1.FMod (p1A a) (p2A b)) ∧
      j6eChartChangeDomainGuard O1 O2 O1_B O2_B c2.affHom O1_C O2_C c2_C.affHom
        r1C (r1B ∘ p1B) r2C (r2B ∘ p2B) p1B p2B ∧
      (∀ a b, c2_C.kOp a b =
        O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘
          O1.phiOp (r1B (p1B a)) (r1C a)) ∧
      (∀ a1 a2 b1 b2, c2_C.TOp a1 a2 b1 b2 =
        j6eChartChangeTOp O1 O2 c2 (r1C a1) (r1C a2) (r1B (p1B a1)) (r1B (p1B a2))
          (r2C b1) (r2C b2) (r2B (p2B b1)) (r2B (p2B b2))
          (p1B a1) (p1B a2) (p2B b1) (p2B b2)) ∧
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
      (∃ (hx2 : x2 ∈ W2) (γC δC : Type) (fγC : Fintype γC) (fδC : Fintype δC),
        letI := fγC
        letI := fδC
        ∃ (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := γC) (fun _ : MPt => O1_C)
            (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O1_C.modDom 0 a))
          (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := δC) (fun _ : MPt => O2_C)
            (fun _ => x2) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O2_C.modDom x2 b))
          (h1C0 : c1_C.affHom.base 0 = x2) (h2C0 : c2_C.affHom.base 0 = x2),
          j6eRefRootSliceAnchoredTo r1C oldS Cs_C ∧
          j6eRefRootSliceAnchoredTo r2C (oldT x2 hx2) Ct_C ∧
          IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c1_C Cs_C (h1C0.symm ▸ Ct_C) ∧
          IsRootedOpPhysicalComparisonV1 O1_C O2_C rho E phi psi c2_C Cs_C (h2C0.symm ▸ Ct_C)) ∧
      OpPhysicalHomEquivV2 O1_C O2_C c1_C c2_C

/-- Exact common-refinement physical operator Hom quotient `QRootedOpRef`. -/
abbrev J6eQRootedOpRef (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (rho : ℝ) (E : Point → Matrix Index Index ℂ) (phi psi : Point → Point)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (W2 : Set MPt)
    (oldT : ∀ x, x ∈ W2 → H4OriginalRootAtEndpointV1 (α := β₀) O2 x) : Type :=
  Quot (J6eCommonRefOpEquiv Lam O1 O2 rho E phi psi oldS W2 oldT)

/-! ### 2. Explicit Pre-Chosen Fixed-Mark Rooted Comparison Leg Data -/

/-- Explicit DATA of one unpacked fixed-mark rooted physical operator/module comparison leg
between `O1` and `O2`: stores the chosen finite refinements, `Fin`-indexed root atlases,
single-step refinement maps, and opposite rooted comparisons `(cTo, cFrom)` as DATA so the exact
same representatives can be reused syntactically across composable morphisms and source-side `α_A`. -/
structure J6eFixedMarkLegData (Lam : ℂ) {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ) where
  m₀ : ℕ
  n₀ : ℕ
  ref₁ : Fin m₀ → ι
  ref₂ : Fin n₀ → κ
  U₁ : Fin m₀ → Set P9Pt
  U₂ : Fin n₀ → Set P9Pt
  R₁ : H4C2cChosenRefinement Lam O1 ref₁ U₁
  R₂ : H4C2cChosenRefinement Lam O2 ref₂ U₂
  m : ℕ
  n : ℕ
  ref1 : Fin m → Fin m₀
  ref2 : Fin n → Fin n₀
  U1 : Fin m → Set P9Pt
  U2 : Fin n → Set P9Pt
  R1 : H4C2cChosenRefinement Lam R₁.object ref1 U1
  R2 : H4C2cChosenRefinement Lam R₂.object ref2 U2
  h_from_src : CalibratedAffineHom (Fin m) ι
  h_to_src : CalibratedAffineHom ι (Fin m)
  h_from_tgt : CalibratedAffineHom (Fin n) κ
  h_to_tgt : CalibratedAffineHom κ (Fin n)
  k1 : ℕ
  k2 : ℕ
  N1 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k1) (fun _ : MPt => R1.object)
    (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ R1.object.modDom 0 a)
  N2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k2) (fun _ : MPt => R2.object)
    (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ R2.object.modDom 0 b)
  cTo : OpPhysicalComparison (Fin m) (Fin n)
  cFrom : OpPhysicalComparison (Fin n) (Fin m)

/-- Combined source refinement map `Fin L.m → ι` of an unpacked leg `L`. -/
abbrev J6eFixedMarkLegData.srcRef {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (L : J6eFixedMarkLegData Lam O1 O2) : Fin L.m → ι :=
  L.ref₁ ∘ L.ref1

/-- Combined target refinement map `Fin L.n → κ` of an unpacked leg `L`. -/
abbrev J6eFixedMarkLegData.tgtRef {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (L : J6eFixedMarkLegData Lam O1 O2) : Fin L.n → κ :=
  L.ref₂ ∘ L.ref2

/-- Refined source operator object `O1^leg` of an unpacked leg `L`. -/
abbrev J6eFixedMarkLegData.srcObj {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (L : J6eFixedMarkLegData Lam O1 O2) : IndependentOperatorTuple (Fin L.m) :=
  L.R1.object

/-- Refined target operator object `O2^leg` of an unpacked leg `L`. -/
abbrev J6eFixedMarkLegData.tgtObj {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (L : J6eFixedMarkLegData Lam O1 O2) : IndependentOperatorTuple (Fin L.n) :=
  L.R2.object

/-- Symmetric reversal of an unpacked fixed-mark rooted comparison leg `L : O1 ↔ O2`, swapping
source/target refinements, root atlases, and `(cTo, cFrom)` syntactically. -/
def J6eFixedMarkLegData.symm {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    (L : J6eFixedMarkLegData Lam O1 O2) : J6eFixedMarkLegData Lam O2 O1 where
  m₀ := L.n₀
  n₀ := L.m₀
  ref₁ := L.ref₂
  ref₂ := L.ref₁
  U₁ := L.U₂
  U₂ := L.U₁
  R₁ := L.R₂
  R₂ := L.R₁
  m := L.n
  n := L.m
  ref1 := L.ref2
  ref2 := L.ref1
  U1 := L.U2
  U2 := L.U1
  R1 := L.R2
  R2 := L.R1
  h_from_src := L.h_from_tgt
  h_to_src := L.h_to_tgt
  h_from_tgt := L.h_from_src
  h_to_tgt := L.h_to_src
  k1 := L.k2
  k2 := L.k1
  N1 := L.N2
  N2 := L.N1
  cTo := L.cFrom
  cFrom := L.cTo

/-- Validity of an unpacked fixed-mark rooted comparison leg `L` lifting mutually inverse
fixed-mark calibrated-affine comparisons `(h, g) : O1 ↔ O2` anchored to `(oldS, oldT)`.
Purely rooted (zero `IsOpPhysicalComparisonV2`, zero uncoupled existentials). -/
def IsValidJ6eFixedMarkLegData (Lam : ℂ) {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (g : CalibratedAffineHom κ ι)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O1 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) O2 0)
    (L : J6eFixedMarkLegData Lam O1 O2) : Prop :=
  let C := opToCalibratedAffine O1
  let D := opToCalibratedAffine O2
  let CO₁ := opToCalibratedAffine L.R₁.object
  let CO₂ := opToCalibratedAffine L.R₂.object
  let CO₁' := opToCalibratedAffine L.srcObj
  let CO₂' := opToCalibratedAffine L.tgtObj
  let h₀ := h4CompAffHom D (h4CompAffHom C L.R₁.fromHom h) L.R₂.toHom
  let g₀ := h4CompAffHom C (h4CompAffHom D L.R₂.fromHom g) L.R₁.toHom
  IsIndependentOperatorObjectV2 Lam L.srcObj ∧
  IsIndependentOperatorObjectV2 Lam L.tgtObj ∧
  IsOpFiniteRefinementV2 O1 L.srcObj L.srcRef ∧
  IsOpFiniteRefinementV2 O2 L.tgtObj L.tgtRef ∧
  IsOpFiniteRefinementV2 L.R₁.object L.srcObj L.ref1 ∧
  IsOpFiniteRefinementV2 L.R₂.object L.tgtObj L.ref2 ∧
  IsCalibratedAffineComparison CO₁ CO₂ h₀ ∧
  IsCalibratedAffineComparison CO₂ CO₁ g₀ ∧
  h₀.base = h.base ∧ g₀.base = g.base ∧
  L.h_from_src.base = id ∧ L.h_from_src.Vsrc = L.srcObj.UY ∧
  L.h_from_src.f = (fun p => (L.srcRef p.1, p.2)) ∧
  IsCalibratedAffineComparison CO₁' C L.h_from_src ∧
  L.h_to_src.base = id ∧ L.h_to_src.Vtgt = L.srcObj.UY ∧
  L.h_to_src.fInv = (fun p => (L.srcRef p.1, p.2)) ∧
  IsCalibratedAffineComparison C CO₁' L.h_to_src ∧
  CalibratedAffineComparisonGermEq CO₁' CO₁'
    (h4CompAffHom C L.h_from_src L.h_to_src) (idCalibratedAffineHom CO₁') ∧
  L.h_from_tgt.base = id ∧ L.h_from_tgt.Vsrc = L.tgtObj.UY ∧
  L.h_from_tgt.f = (fun p => (L.tgtRef p.1, p.2)) ∧
  IsCalibratedAffineComparison CO₂' D L.h_from_tgt ∧
  L.h_to_tgt.base = id ∧ L.h_to_tgt.Vtgt = L.tgtObj.UY ∧
  L.h_to_tgt.fInv = (fun p => (L.tgtRef p.1, p.2)) ∧
  IsCalibratedAffineComparison D CO₂' L.h_to_tgt ∧
  CalibratedAffineComparisonGermEq CO₂' CO₂'
    (h4CompAffHom D L.h_from_tgt L.h_to_tgt) (idCalibratedAffineHom CO₂') ∧
  h4RootSliceStandardAtV1 L.N1 ∧ h4RootSliceStandardAtV1 L.N2 ∧
  j6eRefRootSliceAnchoredTo L.srcRef oldS L.N1 ∧
  j6eRefRootSliceAnchoredTo L.tgtRef oldT L.N2 ∧
  L.cTo.spin = 1 ∧ L.cFrom.spin = 1 ∧
  L.cTo.affHom.base = h.base ∧ L.cFrom.affHom.base = g.base ∧
  IsCalibratedAffineComparison CO₁' CO₂' L.cTo.affHom ∧
  IsCalibratedAffineComparison CO₂' CO₁' L.cFrom.affHom ∧
  CalibratedAffinePhysicalArrowGermEq CO₁' CO₂'
    (L.cTo.affHom, 1) (h4CompAffHom D (h4CompAffHom C L.h_from_src h) L.h_to_tgt, 1) ∧
  CalibratedAffinePhysicalArrowGermEq CO₂' CO₁'
    (L.cFrom.affHom, 1) (h4CompAffHom C (h4CompAffHom D L.h_from_tgt g) L.h_to_src, 1) ∧
  CalibratedAffineComparisonGermEq CO₁' CO₁'
    (h4CompAffHom CO₂' L.cTo.affHom L.cFrom.affHom) (idCalibratedAffineHom CO₁') ∧
  CalibratedAffineComparisonGermEq CO₂' CO₂'
    (h4CompAffHom CO₁' L.cFrom.affHom L.cTo.affHom) (idCalibratedAffineHom CO₂') ∧
  ∃ (hTo0 : L.cTo.affHom.base 0 = 0) (hFrom0 : L.cFrom.affHom.base 0 = 0),
    IsRootedOpPhysicalComparisonV1 L.srcObj L.tgtObj 1 (fun _ => 1) id id
      L.cTo L.N1 (hTo0.symm ▸ L.N2) ∧
    IsRootedOpPhysicalComparisonV1 L.tgtObj L.srcObj 1 (fun _ => 1) id id
      L.cFrom L.N2 (hFrom0.symm ▸ L.N1) ∧
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := L.cTo.affHom) (k := L.cTo.kOp)
        L.N1 (hTo0.symm ▸ L.N2),
      h4GluedSliceWindowSlitMarkComparisonV1 R L.cTo.FMod) ∧
    (∀ R : H4RootedPhysicalSliceWindowV1 (h := L.cFrom.affHom) (k := L.cFrom.kOp)
        L.N2 (hFrom0.symm ▸ L.N1),
      h4GluedSliceWindowSlitMarkComparisonV1 R L.cFrom.FMod) ∧
    -- Explicit literal roundtrip normalized 2-isomorphisms on refined (R, S)
    ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p))
      (outer : Fin p → Fin L.m) (mid : Fin p → Fin L.n)
      (W : Fin L.m → Set P9Pt) (Z : Fin L.n → Set P9Pt)
      (P Q : Fin L.m → Fin L.n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
      (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
      let cR : OpPhysicalComparison (Fin p) (Fin p) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
          fun a b q => L.cFrom.kOp (mid b) (outer b) (L.cTo.kOp (outer a) (mid b) q), TR,
          fun a b v => L.cFrom.FMod (mid b) (outer b) (L.cTo.FMod (outer a) (mid b) v)⟩
      let cS : OpPhysicalComparison (Fin p) (Fin p) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
          fun a b q => L.cTo.kOp (outer b) (mid b) (L.cFrom.kOp (mid a) (outer b) q), TS,
          fun a b v => L.cTo.FMod (outer b) (mid b) (L.cFrom.FMod (mid a) (outer b) v)⟩
      IsOpFiniteRefinementV2 L.srcObj R outer ∧ IsOpFiniteRefinementV2 L.tgtObj S mid ∧
      IsIndependentOperatorObjectV2 Lam R ∧ IsIndependentOperatorObjectV2 Lam S ∧
      IsAtlasNbhd CO₁'.U CO₁'.O CO₁'.phi W {q | ∃ a b z, q = CO₁'.Q 0 a b z} ∧
      IsAtlasNbhd CO₂'.U CO₂'.O CO₂'.phi Z {q | ∃ a b z, q = CO₂'.Q 0 a b z} ∧
      (∀ b c,
        h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 L.srcObj L.tgtObj L.cTo.affHom L.cFrom.affHom W b c ∩
            opCompPhaseMap L.tgtObj L.cFrom.affHom c b ⁻¹'
              h4RoundtripPhaseSideV1 L.tgtObj L.srcObj L.cFrom.affHom L.cTo.affHom Z c b)
          (L.cFrom.kOp c b ∘ L.cTo.kOp b c) (P b c) ∧
        h4IsRoundtripUnitOnV1
          (h4RoundtripPhaseSideV1 L.tgtObj L.srcObj L.cFrom.affHom L.cTo.affHom Z c b ∩
            opCompPhaseMap L.srcObj L.cTo.affHom b c ⁻¹'
              h4RoundtripPhaseSideV1 L.srcObj L.tgtObj L.cTo.affHom L.cFrom.affHom W b c)
          (L.cTo.kOp b c ∘ L.cFrom.kOp c b) (Q b c)) ∧
      OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
      OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
      (∀ a b, UR a b = f1ZProd 0 0
        (L.cFrom.kOp (mid b) (outer b) (f1ZProd 0 0
          (f1ZAdjoint 0 (L.tgtObj.COp (mid b) (mid b) (mid b)))
          (f1ZAdjoint 0 (L.cTo.TOp (outer b) (outer a) (mid b) (mid b)))))
        (P (outer b) (mid b))) ∧
      (∀ a b, US a b = f1ZProd 0 0
        (L.cTo.kOp (outer b) (mid b) (f1ZProd 0 0
          (f1ZAdjoint 0 (L.srcObj.COp (outer b) (outer b) (outer b)))
          (f1ZAdjoint 0 (L.cFrom.TOp (mid b) (mid a) (outer b) (outer b)))))
        (Q (outer b) (mid b))) ∧
      j3RelativeLTMatrix (h4IdOpComparison R 1) cR = 1 ∧
      j3RelativeLTMatrix (h4IdOpComparison S 1) cS = 1

/-- Actual S2 operator/module composition identification `L₂ ∘ L₁ ≃ L₃` of fixed-mark unpacked
rooted comparison legs `L₁ : O₁ → O₂`, `L₂ : O₂ → O₃`, `L₃ : O₁ → O₃`, bridged across `O₂.phiOp` /
`O₂.tauMod 0` and equated to `L₃.cTo` on a common finite refinement `(O₁_C, O₃_C)` via
`j6eUniqueCompIsoWithShadow` (reused for `β_O ≃ Q(θ_O) ∘ ρ_O`, `τ_O ∘ β₁(O) ≃ β₂(O)`, and
`Can(η_A) ∘ β_{O_A} ≃ α_A`). -/
def J6eFixedMarkLegComp (Λ : ℂ) {ι₁ ι₂ ι₃ α₁ α₃ : Type} [Fintype α₁] [Fintype α₃]
    (O₁ : IndependentOperatorTuple ι₁)
    (O₂ : IndependentOperatorTuple ι₂)
    (O₃ : IndependentOperatorTuple ι₃)
    (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (old₃ : H4OriginalRootAtEndpointV1 (α := α₃) O₃ 0)
    (L₁ : J6eFixedMarkLegData Λ O₁ O₂)
    (L₂ : J6eFixedMarkLegData Λ O₂ O₃)
    (L₃ : J6eFixedMarkLegData Λ O₁ O₃) : Prop :=
  ∃ (m_comp n_comp mC nC : ℕ)
    (O₁_comp : IndependentOperatorTuple (Fin m_comp))
    (O₃_comp : IndependentOperatorTuple (Fin n_comp))
    (p_s : Fin m_comp → Fin L₁.m)
    (mid₁ : Fin n_comp → Fin L₁.n)
    (mid₂ : Fin n_comp → Fin L₂.m)
    (p_t : Fin n_comp → Fin L₂.n)
    (c_comp : OpPhysicalComparison (Fin m_comp) (Fin n_comp))
    (kS_comp kT_comp : ℕ)
    (Cs_comp : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS_comp) (fun _ : MPt => O₁_comp)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_comp.modDom 0 a))
    (Ct_comp : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT_comp) (fun _ : MPt => O₃_comp)
      (fun _ => c_comp.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₃_comp.modDom (c_comp.affHom.base 0) b))
    (O₁_C : IndependentOperatorTuple (Fin mC))
    (O₃_C : IndependentOperatorTuple (Fin nC))
    (p1A : Fin mC → Fin m_comp) (p2A : Fin nC → Fin n_comp)
    (p1B : Fin mC → Fin L₃.m) (p2B : Fin nC → Fin L₃.n)
    (c_comp_C c_L3_C : OpPhysicalComparison (Fin mC) (Fin nC))
    (kSC kTC : ℕ)
    (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSC) (fun _ : MPt => O₁_C)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_C.modDom 0 a))
    (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTC) (fun _ : MPt => O₃_C)
      (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O₃_C.modDom 0 b))
    (hCompC0 : c_comp_C.affHom.base 0 = 0) (hL3C0 : c_L3_C.affHom.base 0 = 0),
    (IsIndependentOperatorObjectV2 Λ O₁_comp ∧ IsIndependentOperatorObjectV2 Λ O₃_comp ∧
     IsOpFiniteRefinementV2 L₁.srcObj O₁_comp p_s ∧
     IsOpFiniteRefinementV2 L₂.tgtObj O₃_comp p_t ∧
     IsOpFiniteRefinementV2 O₁ O₁_comp (L₁.srcRef ∘ p_s) ∧
     IsOpFiniteRefinementV2 O₃ O₃_comp (L₂.tgtRef ∘ p_t) ∧
     c_comp.spin = 1 ∧
     c_comp.affHom.base = (fun u => L₂.cTo.affHom.base (L₁.cTo.affHom.base u)) ∧
     j6eBridgedCompDomainGuard L₁.srcObj L₁.tgtObj L₁.cTo.affHom O₂
       L₂.srcObj L₂.tgtObj L₂.cTo.affHom O₁_comp O₃_comp c_comp.affHom
       p_s mid₁ (L₁.tgtRef ∘ mid₁) (L₂.srcRef ∘ mid₂) mid₂ p_t ∧
     (∀ a b, c_comp.kOp a b =
       L₂.cTo.kOp (mid₂ b) (p_t b) ∘
         O₂.phiOp (L₂.srcRef (mid₂ b)) (L₁.tgtRef (mid₁ b)) ∘
         L₁.cTo.kOp (p_s a) (mid₁ b)) ∧
     (∀ a1 a2 b1 b2, c_comp.TOp a1 a2 b1 b2 =
       j6eBridgedCompTOp O₂ L₁.cTo L₂.cTo
         (p_s a1) (p_s a2) (mid₁ b1) (mid₁ b2) (mid₂ b1) (mid₂ b2) (p_t b1) (p_t b2)
         (L₁.tgtRef (mid₁ b1)) (L₁.tgtRef (mid₁ b2))
         (L₂.srcRef (mid₂ b1)) (L₂.srcRef (mid₂ b2))) ∧
     (∀ a b, c_comp.FMod a b =
       L₂.cTo.FMod (mid₂ b) (p_t b) ∘
         O₂.tauMod 0 (L₂.srcRef (mid₂ b)) (L₁.tgtRef (mid₁ b)) ∘
         L₁.cTo.FMod (p_s a) (mid₁ b)) ∧
     j6eRefRootSliceAnchoredTo (L₁.srcRef ∘ p_s) root₁ Cs_comp ∧
     (∃ hComp0 : c_comp.affHom.base 0 = 0,
       j6eRefRootSliceAnchoredTo (L₂.tgtRef ∘ p_t) old₃ (hComp0 ▸ Ct_comp)) ∧
     IsRootedOpPhysicalComparisonV1 O₁_comp O₃_comp 1 (fun _ => 1) id id
       c_comp Cs_comp Ct_comp) ∧
    (IsIndependentOperatorObjectV2 Λ O₁_C ∧ IsIndependentOperatorObjectV2 Λ O₃_C ∧
     IsOpFiniteRefinementV2 O₁_comp O₁_C p1A ∧ IsOpFiniteRefinementV2 O₃_comp O₃_C p2A ∧
     IsOpFiniteRefinementV2 O₁ O₁_C ((L₁.srcRef ∘ p_s) ∘ p1A) ∧
     IsOpFiniteRefinementV2 O₃ O₃_C ((L₂.tgtRef ∘ p_t) ∘ p2A) ∧
     c_comp_C.spin = 1 ∧ c_L3_C.spin = 1 ∧
     c_comp_C.affHom.base = c_comp.affHom.base ∧ c_L3_C.affHom.base = L₃.cTo.affHom.base ∧
     (∀ a b, opCompDtgt O₁_C O₃_C c_comp_C.affHom a b ⊆
       opCompDtgt O₁_comp O₃_comp c_comp.affHom (p1A a) (p2A b)) ∧
     (∀ a b, c_comp_C.kOp a b = c_comp.kOp (p1A a) (p2A b)) ∧
     (∀ a1 a2 b1 b2, c_comp_C.TOp a1 a2 b1 b2 =
       c_comp.TOp (p1A a1) (p1A a2) (p2A b1) (p2A b2)) ∧
     (∀ a b, c_comp_C.FMod a b = c_comp.FMod (p1A a) (p2A b)) ∧
     j6eChartChangeDomainGuard O₁ O₃ L₃.srcObj L₃.tgtObj L₃.cTo.affHom O₁_C O₃_C c_L3_C.affHom
       ((L₁.srcRef ∘ p_s) ∘ p1A) (L₃.srcRef ∘ p1B)
       ((L₂.tgtRef ∘ p_t) ∘ p2A) (L₃.tgtRef ∘ p2B) p1B p2B ∧
     (∀ a b, c_L3_C.kOp a b =
       O₃.phiOp (L₂.tgtRef (p_t (p2A b))) (L₃.tgtRef (p2B b)) ∘
         L₃.cTo.kOp (p1B a) (p2B b) ∘
         O₁.phiOp (L₃.srcRef (p1B a)) (L₁.srcRef (p_s (p1A a)))) ∧
     (∀ a1 a2 b1 b2, c_L3_C.TOp a1 a2 b1 b2 =
       j6eChartChangeTOp O₁ O₃ L₃.cTo
         (L₁.srcRef (p_s (p1A a1))) (L₁.srcRef (p_s (p1A a2)))
         (L₃.srcRef (p1B a1)) (L₃.srcRef (p1B a2))
         (L₂.tgtRef (p_t (p2A b1))) (L₂.tgtRef (p_t (p2A b2)))
         (L₃.tgtRef (p2B b1)) (L₃.tgtRef (p2B b2))
         (p1B a1) (p1B a2) (p2B b1) (p2B b2)) ∧
     (∀ a b, c_L3_C.FMod a b =
       O₃.tauMod 0 (L₂.tgtRef (p_t (p2A b))) (L₃.tgtRef (p2B b)) ∘
         L₃.cTo.FMod (p1B a) (p2B b) ∘
         O₁.tauMod 0 (L₃.srcRef (p1B a)) (L₁.srcRef (p_s (p1A a)))) ∧
     j6eRefRootSliceAnchoredTo ((L₁.srcRef ∘ p_s) ∘ p1A) root₁ Cs_C ∧
     j6eRefRootSliceAnchoredTo ((L₂.tgtRef ∘ p_t) ∘ p2A) old₃ Ct_C ∧
     IsRootedOpPhysicalComparisonV1 O₁_C O₃_C 1 (fun _ => 1) id id
       c_comp_C Cs_C (hCompC0.symm ▸ Ct_C) ∧
     IsRootedOpPhysicalComparisonV1 O₁_C O₃_C 1 (fun _ => 1) id id
       c_L3_C Cs_C (hL3C0.symm ▸ Ct_C) ∧
     j6eUniqueCompIsoWithShadow O₁_C O₃_C c_comp_C c_L3_C)

/-- Actual S2 operator/module commuting square `L_right ∘ L_top ≃ L_bot ∘ L_left` of four
fixed-mark unpacked rooted comparison legs (`L_top : O₁ → O₂`, `L_bot : Q₁ → Q₂`,
`L_left : O₁ → Q₁`, `L_right : O₂ → Q₂`), equated on a common finite refinement `(O₁_C, Q₂_C)` via
`j6eUniqueCompIsoWithShadow` (used for both directions of the Theorem 9.10 counit). -/
def J6eFixedMarkLegSquare (Λ : ℂ) {ι₁ ι₂ κ₁ κ₂ α₁ β₂ : Type} [Fintype α₁] [Fintype β₂]
    (O₁ : IndependentOperatorTuple ι₁) (O₂ : IndependentOperatorTuple ι₂)
    (Q₁ : IndependentOperatorTuple κ₁) (Q₂ : IndependentOperatorTuple κ₂)
    (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (oldQ₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂ 0)
    (L_top : J6eFixedMarkLegData Λ O₁ O₂)
    (L_bot : J6eFixedMarkLegData Λ Q₁ Q₂)
    (L_left : J6eFixedMarkLegData Λ O₁ Q₁)
    (L_right : J6eFixedMarkLegData Λ O₂ Q₂) : Prop :=
  ∃ (m_top n_top m_bot n_bot mC nC : ℕ)
    (O₁_top : IndependentOperatorTuple (Fin m_top))
    (Q₂_top : IndependentOperatorTuple (Fin n_top))
    (p1_top : Fin m_top → Fin L_top.m)
    (mid_t1 : Fin n_top → Fin L_top.n)
    (mid_t2 : Fin n_top → Fin L_right.m)
    (p2_top : Fin n_top → Fin L_right.n)
    (c_top : OpPhysicalComparison (Fin m_top) (Fin n_top))
    (kS_top kT_top : ℕ)
    (Cs_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS_top) (fun _ : MPt => O₁_top)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_top.modDom 0 a))
    (Ct_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT_top) (fun _ : MPt => Q₂_top)
      (fun _ => c_top.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_top.modDom (c_top.affHom.base 0) b))
    (O₁_bot : IndependentOperatorTuple (Fin m_bot))
    (Q₂_bot : IndependentOperatorTuple (Fin n_bot))
    (p1_bot : Fin m_bot → Fin L_left.m)
    (mid_b1 : Fin n_bot → Fin L_left.n)
    (mid_b2 : Fin n_bot → Fin L_bot.m)
    (p2_bot : Fin n_bot → Fin L_bot.n)
    (c_bot : OpPhysicalComparison (Fin m_bot) (Fin n_bot))
    (kS_bot kT_bot : ℕ)
    (Cs_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kS_bot) (fun _ : MPt => O₁_bot)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_bot.modDom 0 a))
    (Ct_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kT_bot) (fun _ : MPt => Q₂_bot)
      (fun _ => c_bot.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_bot.modDom (c_bot.affHom.base 0) b))
    (O₁_C : IndependentOperatorTuple (Fin mC))
    (Q₂_C : IndependentOperatorTuple (Fin nC))
    (q1_top : Fin mC → Fin m_top) (q2_top : Fin nC → Fin n_top)
    (q1_bot : Fin mC → Fin m_bot) (q2_bot : Fin nC → Fin n_bot)
    (c_top_C c_bot_C : OpPhysicalComparison (Fin mC) (Fin nC))
    (kSC kTC : ℕ)
    (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kSC) (fun _ : MPt => O₁_C)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_C.modDom 0 a))
    (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kTC) (fun _ : MPt => Q₂_C)
      (fun _ => (0 : MPt)) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_C.modDom 0 b))
    (hTopC0 : c_top_C.affHom.base 0 = 0) (hBotC0 : c_bot_C.affHom.base 0 = 0),
    (IsIndependentOperatorObjectV2 Λ O₁_top ∧ IsIndependentOperatorObjectV2 Λ Q₂_top ∧
     IsOpFiniteRefinementV2 L_top.srcObj O₁_top p1_top ∧
     IsOpFiniteRefinementV2 L_right.tgtObj Q₂_top p2_top ∧
     IsOpFiniteRefinementV2 O₁ O₁_top (L_top.srcRef ∘ p1_top) ∧
     IsOpFiniteRefinementV2 Q₂ Q₂_top (L_right.tgtRef ∘ p2_top) ∧
     c_top.spin = 1 ∧
     c_top.affHom.base = (fun u => L_right.cTo.affHom.base (L_top.cTo.affHom.base u)) ∧
     j6eBridgedCompDomainGuard L_top.srcObj L_top.tgtObj L_top.cTo.affHom O₂
       L_right.srcObj L_right.tgtObj L_right.cTo.affHom O₁_top Q₂_top c_top.affHom
       p1_top mid_t1 (L_top.tgtRef ∘ mid_t1) (L_right.srcRef ∘ mid_t2) mid_t2 p2_top ∧
     (∀ a b, c_top.kOp a b =
       L_right.cTo.kOp (mid_t2 b) (p2_top b) ∘
         O₂.phiOp (L_right.srcRef (mid_t2 b)) (L_top.tgtRef (mid_t1 b)) ∘
         L_top.cTo.kOp (p1_top a) (mid_t1 b)) ∧
     (∀ a1 a2 b1 b2, c_top.TOp a1 a2 b1 b2 =
       j6eBridgedCompTOp O₂ L_top.cTo L_right.cTo
         (p1_top a1) (p1_top a2) (mid_t1 b1) (mid_t1 b2) (mid_t2 b1) (mid_t2 b2)
         (p2_top b1) (p2_top b2)
         (L_top.tgtRef (mid_t1 b1)) (L_top.tgtRef (mid_t1 b2))
         (L_right.srcRef (mid_t2 b1)) (L_right.srcRef (mid_t2 b2))) ∧
     (∀ a b, c_top.FMod a b =
       L_right.cTo.FMod (mid_t2 b) (p2_top b) ∘
         O₂.tauMod 0 (L_right.srcRef (mid_t2 b)) (L_top.tgtRef (mid_t1 b)) ∘
         L_top.cTo.FMod (p1_top a) (mid_t1 b)) ∧
     j6eRefRootSliceAnchoredTo (L_top.srcRef ∘ p1_top) root₁ Cs_top ∧
     (∃ hTop0 : c_top.affHom.base 0 = 0,
       j6eRefRootSliceAnchoredTo (L_right.tgtRef ∘ p2_top) oldQ₂ (hTop0 ▸ Ct_top)) ∧
     IsRootedOpPhysicalComparisonV1 O₁_top Q₂_top 1 (fun _ => 1) id id
       c_top Cs_top Ct_top) ∧
    (IsIndependentOperatorObjectV2 Λ O₁_bot ∧ IsIndependentOperatorObjectV2 Λ Q₂_bot ∧
     IsOpFiniteRefinementV2 L_left.srcObj O₁_bot p1_bot ∧
     IsOpFiniteRefinementV2 L_bot.tgtObj Q₂_bot p2_bot ∧
     IsOpFiniteRefinementV2 O₁ O₁_bot (L_left.srcRef ∘ p1_bot) ∧
     IsOpFiniteRefinementV2 Q₂ Q₂_bot (L_bot.tgtRef ∘ p2_bot) ∧
     c_bot.spin = 1 ∧
     c_bot.affHom.base = (fun u => L_bot.cTo.affHom.base (L_left.cTo.affHom.base u)) ∧
     j6eBridgedCompDomainGuard L_left.srcObj L_left.tgtObj L_left.cTo.affHom Q₁
       L_bot.srcObj L_bot.tgtObj L_bot.cTo.affHom O₁_bot Q₂_bot c_bot.affHom
       p1_bot mid_b1 (L_left.tgtRef ∘ mid_b1) (L_bot.srcRef ∘ mid_b2) mid_b2 p2_bot ∧
     (∀ a b, c_bot.kOp a b =
       L_bot.cTo.kOp (mid_b2 b) (p2_bot b) ∘
         Q₁.phiOp (L_bot.srcRef (mid_b2 b)) (L_left.tgtRef (mid_b1 b)) ∘
         L_left.cTo.kOp (p1_bot a) (mid_b1 b)) ∧
     (∀ a1 a2 b1 b2, c_bot.TOp a1 a2 b1 b2 =
       j6eBridgedCompTOp Q₁ L_left.cTo L_bot.cTo
         (p1_bot a1) (p1_bot a2) (mid_b1 b1) (mid_b1 b2) (mid_b2 b1) (mid_b2 b2)
         (p2_bot b1) (p2_bot b2)
         (L_left.tgtRef (mid_b1 b1)) (L_left.tgtRef (mid_b1 b2))
         (L_bot.srcRef (mid_b2 b1)) (L_bot.srcRef (mid_b2 b2))) ∧
     (∀ a b, c_bot.FMod a b =
       L_bot.cTo.FMod (mid_b2 b) (p2_bot b) ∘
         Q₁.tauMod 0 (L_bot.srcRef (mid_b2 b)) (L_left.tgtRef (mid_b1 b)) ∘
         L_left.cTo.FMod (p1_bot a) (mid_b1 b)) ∧
     j6eRefRootSliceAnchoredTo (L_left.srcRef ∘ p1_bot) root₁ Cs_bot ∧
     (∃ hBot0 : c_bot.affHom.base 0 = 0,
       j6eRefRootSliceAnchoredTo (L_bot.tgtRef ∘ p2_bot) oldQ₂ (hBot0 ▸ Ct_bot)) ∧
     IsRootedOpPhysicalComparisonV1 O₁_bot Q₂_bot 1 (fun _ => 1) id id
       c_bot Cs_bot Ct_bot) ∧
    (IsIndependentOperatorObjectV2 Λ O₁_C ∧ IsIndependentOperatorObjectV2 Λ Q₂_C ∧
     IsOpFiniteRefinementV2 O₁_top O₁_C q1_top ∧ IsOpFiniteRefinementV2 Q₂_top Q₂_C q2_top ∧
     IsOpFiniteRefinementV2 O₁ O₁_C ((L_top.srcRef ∘ p1_top) ∘ q1_top) ∧
     IsOpFiniteRefinementV2 Q₂ Q₂_C ((L_right.tgtRef ∘ p2_top) ∘ q2_top) ∧
     c_top_C.spin = 1 ∧ c_bot_C.spin = 1 ∧
     c_top_C.affHom.base = c_top.affHom.base ∧ c_bot_C.affHom.base = c_bot.affHom.base ∧
     (∀ a b, opCompDtgt O₁_C Q₂_C c_top_C.affHom a b ⊆
       opCompDtgt O₁_top Q₂_top c_top.affHom (q1_top a) (q2_top b)) ∧
     (∀ a b, c_top_C.kOp a b = c_top.kOp (q1_top a) (q2_top b)) ∧
     (∀ a1 a2 b1 b2, c_top_C.TOp a1 a2 b1 b2 =
       c_top.TOp (q1_top a1) (q1_top a2) (q2_top b1) (q2_top b2)) ∧
     (∀ a b, c_top_C.FMod a b = c_top.FMod (q1_top a) (q2_top b)) ∧
     j6eChartChangeDomainGuard O₁ Q₂ O₁_bot Q₂_bot c_bot.affHom O₁_C Q₂_C c_bot_C.affHom
       ((L_top.srcRef ∘ p1_top) ∘ q1_top) ((L_left.srcRef ∘ p1_bot) ∘ q1_bot)
       ((L_right.tgtRef ∘ p2_top) ∘ q2_top) ((L_bot.tgtRef ∘ p2_bot) ∘ q2_bot)
       q1_bot q2_bot ∧
     (∀ a b, c_bot_C.kOp a b =
       Q₂.phiOp (L_right.tgtRef (p2_top (q2_top b))) (L_bot.tgtRef (p2_bot (q2_bot b))) ∘
         c_bot.kOp (q1_bot a) (q2_bot b) ∘
         O₁.phiOp (L_left.srcRef (p1_bot (q1_bot a))) (L_top.srcRef (p1_top (q1_top a)))) ∧
     (∀ a1 a2 b1 b2, c_bot_C.TOp a1 a2 b1 b2 =
       j6eChartChangeTOp O₁ Q₂ c_bot
         (L_top.srcRef (p1_top (q1_top a1))) (L_top.srcRef (p1_top (q1_top a2)))
         (L_left.srcRef (p1_bot (q1_bot a1))) (L_left.srcRef (p1_bot (q1_bot a2)))
         (L_right.tgtRef (p2_top (q2_top b1))) (L_right.tgtRef (p2_top (q2_top b2)))
         (L_bot.tgtRef (p2_bot (q2_bot b1))) (L_bot.tgtRef (p2_bot (q2_bot b2)))
         (q1_bot a1) (q1_bot a2) (q2_bot b1) (q2_bot b2)) ∧
     (∀ a b, c_bot_C.FMod a b =
       Q₂.tauMod 0 (L_right.tgtRef (p2_top (q2_top b))) (L_bot.tgtRef (p2_bot (q2_bot b))) ∘
         c_bot.FMod (q1_bot a) (q2_bot b) ∘
         O₁.tauMod 0 (L_left.srcRef (p1_bot (q1_bot a))) (L_top.srcRef (p1_top (q1_top a)))) ∧
     j6eRefRootSliceAnchoredTo ((L_top.srcRef ∘ p1_top) ∘ q1_top) root₁ Cs_C ∧
     j6eRefRootSliceAnchoredTo ((L_right.tgtRef ∘ p2_top) ∘ q2_top) oldQ₂ Ct_C ∧
     IsRootedOpPhysicalComparisonV1 O₁_C Q₂_C 1 (fun _ => 1) id id
       c_top_C Cs_C (hTopC0.symm ▸ Ct_C) ∧
     IsRootedOpPhysicalComparisonV1 O₁_C Q₂_C 1 (fun _ => 1) id id
       c_bot_C Cs_C (hBotC0.symm ▸ Ct_C) ∧
     j6eUniqueCompIsoWithShadow O₁_C Q₂_C c_top_C c_bot_C)

/-! ### 3. Pre-Chosen Germ-Invariant Canonical Model Assignment `Can : (Λ, g) ↦ Can(g)` -/

/-- Canonical model data `Can(g)` for a marked Einstein germ `g` (carrying its canonical germ
representative `g_can` and not indexed by `g` in its type, so germ-invariance
`g₁ =ᶠ[𝓝 0] g₂ → Can Λ g₁ hg₁ = Can Λ g₂ hg₂` is literal equality!). -/
structure J6eCanonicalModelData (Λ : ℂ) : Type 1 where
  g_can : MetricField
  κ_can : Type
  fintype_can : Fintype κ_can
  n_can : ℕ
  S_can : RayTuple κ_can
  C_can : CalibratedAffineTuple κ_can
  Q_can : IndependentOperatorTuple (Fin n_can)
  h_can_to : CalibratedAffineHom κ_can (Fin n_can)
  h_can_from : CalibratedAffineHom (Fin n_can) κ_can
  W_can : Set MPt
  oldQ_can : ∀ x : MPt, x ∈ W_can → H4OriginalRootAtEndpointV1 (α := Fin n_can) Q_can x
  f_can : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ
  hN_can : MetricField
  ρ_can : ℝ
  E_can : Point → Matrix Index Index ℂ
  φ_can : Point → Point
  ψ_can : Point → Point

/-- Global pre-chosen canonical model assignment `Can : (Λ, g) ↦ Can(g)`, chosen BEFORE all
operator objects `O`, morphisms `f`, and source presentations `(P, pick)`. -/
abbrev J6eCanonicalModelAssignment : Type 1 :=
  ∀ (Λ : ℂ) (gE : MetricField), IsMarkedEinsteinGerm Λ gE → J6eCanonicalModelData Λ

/-- Validity of a canonical model choice `M : J6eCanonicalModelData Λ` for `(Λ, gE)`:
ties `M.g_can =ᶠ[𝓝 0] gE` as a marked Einstein germ (strictly germ-invariant in `gE`), evaluates
fixed-radius predicates (`J6CanonicalModel` and `j6eCalPullbackAdm`) on `M.g_can`, preserves the 3
`T_5_7` Clause 1a compatibility fields enabling canonical recognition `h_theta` over `id`, keeps
germ-invariant `CalibratedAffineRecovers (opToCalibratedAffine M.Q_can) gE`, and supplies the open
moving neighborhood `W_can ∋ 0`, analytic normalized cone flat `f_can`, and moving endpoint
original root atlases `oldQ_can x` (with `J6SkyCoveringRootAtlas` at `x = 0`). -/
def IsValidJ6eCanonicalModelData (Λ : ℂ) (gE : MetricField)
    (M : J6eCanonicalModelData Λ) : Prop :=
  letI := M.fintype_can
  M.g_can =ᶠ[𝓝 (0 : Point)] gE ∧
  IsMarkedEinsteinGerm Λ M.g_can ∧
  J6CanonicalModel Λ M.g_can M.S_can M.C_can M.Q_can M.h_can_to M.h_can_from ∧
  (match M.S_can with
   | (U_S, O_S, phi_S, _, _, Q_S, _, _, _, _, _) =>
     (∀ j, M.C_can.U j ⊆ U_S j) ∧
     (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : M.κ_can), AtlasInChart O_S (Q_S 0 ab1 ab2 z0) j →
       atlasCoord phi_S (Q_S 0 ab1 ab2 z0) j ∈ M.C_can.U j) ∧
     M.C_can.O = (fun i j => O_S i j ∩ M.C_can.U i ∩ (phi_S i j) ⁻¹' M.C_can.U j)) ∧
  CalibratedAffineRecovers (opToCalibratedAffine M.Q_can) gE ∧
  j6eCalPullbackAdm Λ (opToCalibratedAffine M.Q_can) M.g_can M.hN_can M.ρ_can M.E_can M.φ_can M.ψ_can ∧
  IsOpen M.W_can ∧ (0 : MPt) ∈ M.W_can ∧
  (∀ x ∈ M.W_can,
    h4HasLocalSkyModuleDataV1 M.Q_can x ∧
    (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 M.Q_can u) ∧
    f1IsConeLocalSystemIso (M.Q_can.coneLocSys x) f1TrivialConeLocalSystem (M.f_can x) ∧
    M.f_can x ((false, false), false) f1CalibratedConePt = M.Q_can.coneFrame x ∧
    M.Q_can.coneFrame x ≠ 0) ∧
  (∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => M.f_can x I z) M.W_can) ∧
  (∀ (h0 : (0 : MPt) ∈ M.W_can),
    J6SkyCoveringRootAtlas M.Q_can (fun _ : MPt => (0 : MPt)) (M.oldQ_can 0 h0).atlas) ∧
  (∀ (x : MPt) (hx : x ∈ M.W_can),
    (M.oldQ_can x hx).keep = fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ M.Q_can.modDom x i)

/-! ### 4. Pre-Chosen Objectwise Simultaneous Comparison Assignment `β : (Λ, O, root) ↦ β_O` -/

/-- Objectwise comparison data `β_O = Q(θ_O) ∘ ρ_O` for a fixed `(Λ, O, root)` against a fixed
canonical model `M : J6eCanonicalModelData Λ`. -/
structure J6eObjectBetaData (Λ : ℂ) {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (M : J6eCanonicalModelData Λ) : Type where
  n_FO : ℕ
  Q_FO : IndependentOperatorTuple (Fin n_FO)
  old_FO : H4OriginalRootAtEndpointV1 (α := Fin n_FO) Q_FO 0
  h_FO_to : CalibratedAffineHom ι (Fin n_FO)
  h_FO_from : CalibratedAffineHom (Fin n_FO) ι
  h_theta : CalibratedAffineHom ι M.κ_can
  h_thetaInv : CalibratedAffineHom M.κ_can ι
  h_Qtheta : CalibratedAffineHom (Fin n_FO) (Fin M.n_can)
  h_QthetaInv : CalibratedAffineHom (Fin M.n_can) (Fin n_FO)
  h_beta : CalibratedAffineHom ι (Fin M.n_can)
  h_betaInv : CalibratedAffineHom (Fin M.n_can) ι
  rhoLeg : J6eFixedMarkLegData Λ O Q_FO
  QthetaLeg : J6eFixedMarkLegData Λ Q_FO M.Q_can
  betaLeg : J6eFixedMarkLegData Λ O M.Q_can
  W_beta : Set MPt
  ρ_O : ℝ

/-- Complete objectwise entry `β(Λ, O, root)` bundling the uniquely recovered marked Einstein germ
`gE = ℛ(O)` and its comparison data into `Can Λ gE hgE`. -/
structure J6eObjectBetaEntry (Λ : ℂ) {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (Can : J6eCanonicalModelAssignment) : Type where
  gE : MetricField
  hgE : IsMarkedEinsteinGerm Λ gE
  data : J6eObjectBetaData Λ O root (Can Λ gE hgE)

/-- Global pre-chosen objectwise simultaneous comparison assignment `β : (Λ, O, root) ↦ β_O`,
chosen ONCE AND FOR ALL before any morphisms `f : O₁ → O₂` or source comparisons `α_A`. -/
abbrev J6eObjectBetaAssignment (Can : J6eCanonicalModelAssignment) : Type 1 :=
  ∀ (Λ : ℂ) {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0),
    IsIndependentOperatorObjectV2 Λ O →
    J6eObjectBetaEntry Λ O root Can

/-- Validity of a pre-chosen objectwise entry `B : J6eObjectBetaEntry Λ O root Can`:
1. Recovers the unique marked Einstein germ `B.gE = ℛ(O)` with `J6SimultaneousOutputDiagram` and
   `J6SimultaneousBetaComparison`;
2. Exact calibrated-affine `β_O = Q(θ_O) ∘ ρ_O` factorization with literal `.base = id`,
   `h_betaInv.Vsrc = h_beta.Vtgt`, `h_betaInv.f = h_beta.fInv`, and mutual-inverse roundtrips;
3. Valid unpacked fixed-mark rooted legs for ALL THREE (`rhoLeg`, `QthetaLeg`, `betaLeg`);
4. **Actual operator-level identification `β_O ≃ Q(θ_O) ∘ ρ_O`** via `J6eFixedMarkLegComp`;
5. Open moving neighborhood `W_beta ⊆ M.W_can` on which `(O, betaLeg.srcObj, betaLeg.tgtObj)`
   carry moving local sky module data, moving affine clocks, analytic normalized cone flat on `O`,
   and moving refinements with sky coverage, plus ONE shared normal chart radius `ρ_O ≤ M.ρ_can`
   for all four of `(O, O^β, M.Q_can, Q_can^β)`. -/
def IsValidJ6eObjectBetaEntry (Λ : ℂ) {ι α : Type} [Fintype α]
    (O : IndependentOperatorTuple ι)
    (root : H4OriginalRootAtEndpointV1 (α := α) O 0)
    (Can : J6eCanonicalModelAssignment)
    (B : J6eObjectBetaEntry Λ O root Can) : Prop :=
  let M := Can Λ B.gE B.hgE
  let D := B.data
  let C := opToCalibratedAffine O
  let C_FO := opToCalibratedAffine D.Q_FO
  let C_Qcan := opToCalibratedAffine M.Q_can
  CalibratedAffineRecovers C B.gE ∧
  (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : MPt)] B.gE) ∧
  J6SimultaneousOutputDiagram Λ O B.gE ∧
  J6SimultaneousBetaComparison Λ O (fun _ : MPt => (0 : MPt)) root.atlas B.gE ∧
  -- Direct quantizer Q_FO = Q(F(O))
  IsIndependentOperatorObjectV2 Λ D.Q_FO ∧
  h4HasOrder0SymbolLaw D.Q_FO ∧
  D.Q_FO.e0 = O.e0 ∧ D.Q_FO.beta0 = O.beta0 ∧
  CalibratedAffineRecovers C_FO B.gE ∧
  J6SkyCoveringRootAtlas D.Q_FO (fun _ : MPt => (0 : MPt)) D.old_FO.atlas ∧
  -- Exact calibrated-affine factorizations β_O = Q(θ_O) ∘ ρ_O with literal base = id
  IsCalibratedAffineComparison C C_FO D.h_FO_to ∧ D.h_FO_to.base = id ∧
  IsCalibratedAffineComparison C_FO C D.h_FO_from ∧ D.h_FO_from.base = id ∧
  CalibratedAffineComparisonGermEq C C
    (h4CompAffHom C_FO D.h_FO_to D.h_FO_from) (idCalibratedAffineHom C) ∧
  CalibratedAffineComparisonGermEq C_FO C_FO
    (h4CompAffHom C D.h_FO_from D.h_FO_to) (idCalibratedAffineHom C_FO) ∧
  IsCalibratedAffineComparison C M.C_can D.h_theta ∧ D.h_theta.base = id ∧
  IsCalibratedAffineComparison M.C_can C D.h_thetaInv ∧ D.h_thetaInv.base = id ∧
  CalibratedAffineComparisonGermEq C C
    (h4CompAffHom M.C_can D.h_theta D.h_thetaInv) (idCalibratedAffineHom C) ∧
  CalibratedAffineComparisonGermEq M.C_can M.C_can
    (h4CompAffHom C D.h_thetaInv D.h_theta) (idCalibratedAffineHom M.C_can) ∧
  D.h_Qtheta = h4CompAffHom M.C_can (h4CompAffHom C D.h_FO_from D.h_theta) M.h_can_to ∧
  IsCalibratedAffineComparison C_FO C_Qcan D.h_Qtheta ∧ D.h_Qtheta.base = id ∧
  IsCalibratedAffineComparison C_Qcan C_FO D.h_QthetaInv ∧ D.h_QthetaInv.base = id ∧
  CalibratedAffineComparisonGermEq C_FO C_FO
    (h4CompAffHom C_Qcan D.h_Qtheta D.h_QthetaInv) (idCalibratedAffineHom C_FO) ∧
  CalibratedAffineComparisonGermEq C_Qcan C_Qcan
    (h4CompAffHom C_FO D.h_QthetaInv D.h_Qtheta) (idCalibratedAffineHom C_Qcan) ∧
  D.h_beta = h4CompAffHom C_FO D.h_FO_to D.h_Qtheta ∧
  IsCalibratedAffineComparison C C_Qcan D.h_beta ∧ D.h_beta.base = id ∧
  IsCalibratedAffineComparison C_Qcan C D.h_betaInv ∧ D.h_betaInv.base = id ∧
  D.h_betaInv.Vsrc = D.h_beta.Vtgt ∧ D.h_betaInv.Vtgt = D.h_beta.Vsrc ∧
  D.h_betaInv.f = D.h_beta.fInv ∧ D.h_betaInv.fInv = D.h_beta.f ∧
  CalibratedAffineComparisonGermEq C C
    (h4CompAffHom C_Qcan D.h_beta D.h_betaInv) (idCalibratedAffineHom C) ∧
  CalibratedAffineComparisonGermEq C_Qcan C_Qcan
    (h4CompAffHom C D.h_betaInv D.h_beta) (idCalibratedAffineHom C_Qcan) ∧
  -- Valid unpacked rooted legs on ρ_O, Q(θ_O), and β_O + actual S2 operator-level β_O ≃ Q(θ_O) ∘ ρ_O
  IsValidJ6eFixedMarkLegData Λ O D.Q_FO D.h_FO_to D.h_FO_from root D.old_FO D.rhoLeg ∧
  (∃ h0 : (0 : MPt) ∈ M.W_can,
    IsValidJ6eFixedMarkLegData Λ D.Q_FO M.Q_can D.h_Qtheta D.h_QthetaInv
      D.old_FO (M.oldQ_can 0 h0) D.QthetaLeg ∧
    IsValidJ6eFixedMarkLegData Λ O M.Q_can D.h_beta D.h_betaInv
      root (M.oldQ_can 0 h0) D.betaLeg ∧
    J6eFixedMarkLegComp Λ O D.Q_FO M.Q_can root (M.oldQ_can 0 h0)
      D.rhoLeg D.QthetaLeg D.betaLeg) ∧
  -- Moving refinement neighborhood W_beta, analytic normalized cone flat on O, and ONE shared ρ_O
  IsOpen D.W_beta ∧ (0 : MPt) ∈ D.W_beta ∧ D.W_beta ⊆ M.W_can ∧
  (∃ f_O : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
    (∀ x ∈ D.W_beta,
      f1IsConeLocalSystemIso (O.coneLocSys x) f1TrivialConeLocalSystem (f_O x) ∧
      f_O x ((false, false), false) f1CalibratedConePt = O.coneFrame x ∧
      O.coneFrame x ≠ 0) ∧
    ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f_O x I z) D.W_beta) ∧
  (∀ x ∈ D.W_beta,
    h4HasLocalSkyModuleDataV1 O x ∧ (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 O u) ∧
    h4HasLocalSkyModuleDataV1 D.betaLeg.srcObj x ∧
    (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 D.betaLeg.srcObj u) ∧
    h4IsOpRefinementNear O D.betaLeg.srcObj D.betaLeg.srcRef x ∧
    h4HasLocalSkyModuleDataV1 D.betaLeg.tgtObj x ∧
    (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 D.betaLeg.tgtObj u) ∧
    h4IsOpRefinementNear M.Q_can D.betaLeg.tgtObj D.betaLeg.tgtRef x ∧
    (∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i →
      atlasCoord O.phiY (O.Q x a b z) i ∈ D.betaLeg.h_to_src.Vsrc i) ∧
    (∀ a b z j, AtlasInChart M.Q_can.OY (M.Q_can.Q x a b z) j →
      atlasCoord M.Q_can.phiY (M.Q_can.Q x a b z) j ∈ D.betaLeg.h_to_tgt.Vsrc j)) ∧
  0 < D.ρ_O ∧ D.ρ_O ≤ M.ρ_can ∧
  j6eCalPullbackAdm Λ C B.gE M.hN_can D.ρ_O M.E_can M.φ_can M.ψ_can ∧
  j6eCalPullbackAdm Λ (opToCalibratedAffine D.betaLeg.srcObj) B.gE
    M.hN_can D.ρ_O M.E_can M.φ_can M.ψ_can ∧
  j6eCalPullbackAdm Λ C_Qcan B.gE M.hN_can D.ρ_O M.E_can M.φ_can M.ψ_can ∧
  j6eCalPullbackAdm Λ (opToCalibratedAffine D.betaLeg.tgtObj) B.gE
    M.hN_can D.ρ_O M.E_can M.φ_can M.ψ_can

/-! ### 5. Actual S2-Composed Naturality Square & Off-Origin Curved `B i w` Covariance -/

/-- Actual S2-composed moving naturality square for a moving rooted comparison `f : O₁ → O₂`
against two pre-fixed fixed-mark legs `L₁ : O₁ → Q₁` and `L₂ : O₂ → Q₂` (instantiated with
`L₁ = β(O₁).data.betaLeg`, `L₂ = β(O₂).data.betaLeg`, or source-side `α`):
1. Top path `c_top` = S2 moving composition of `L₂.cTo` with `f` (preserving `f.kOp/TOp/FMod` and
   `L₂.cTo.kOp/TOp` verbatim, with S2's canonically recentered `FMod_{L₂, y₂}` built on `C₂_pb`
   explicitly tied to `C₂_x2` via `j6eTransportedRootAt` and anchored to `(oldO₂_x2, oldQ₂_y2)`);
2. Bottom path `c_bot` = S2 literal composition of a moving rooted lift `c_can` of `(h_can, f.spin)`
   with `L₁.cTo` (preserving `L₁.cTo.kOp/TOp/FMod` and `c_can.kOp/TOp/FMod` verbatim);
3. Explicit common finite refinement `(O₁_C, Q₂_C)` on which `c_top_C` and `c_bot_C` are equated by
   `j6eUniqueCompIsoWithShadow` (unique normalized unitary `P`, `j3RelativeLTMatrix = 1`,
   `J6NormalizedRepComparison`), while central Spin `(-1, -1)` twists remain strictly separated. -/
def J6eActualNaturalitySquare (Λ : ℂ) {ι₁ ι₂ κ₁ κ₂ α₁ α₂ β₁ β₂ : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    (O₁ : IndependentOperatorTuple ι₁) (O₂ : IndependentOperatorTuple ι₂)
    (Q₁ : IndependentOperatorTuple κ₁) (Q₂ : IndependentOperatorTuple κ₂)
    (f : OpPhysicalComparison ι₁ ι₂)
    (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (oldO₂_x2 : H4OriginalRootAtEndpointV1 (α := α₂) O₂ (f.affHom.base 0))
    (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
    (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (h_leg₁ : CalibratedAffineHom ι₁ κ₁) (h_leg₂ : CalibratedAffineHom ι₂ κ₂)
    (oldQ₂_y2 : H4OriginalRootAtEndpointV1 (α := β₂) Q₂ (h_leg₂.base (f.affHom.base 0)))
    (L₁ : J6eFixedMarkLegData Λ O₁ Q₁) (L₂ : J6eFixedMarkLegData Λ O₂ Q₂)
    (h_can : CalibratedAffineHom κ₁ κ₂) : Prop :=
  let x₂ : MPt := f.affHom.base 0
  let y₂ : MPt := h_leg₂.base x₂
  let C_O₁ := opToCalibratedAffine O₁
  let C_O₂ := opToCalibratedAffine O₂
  let C_Q₁ := opToCalibratedAffine Q₁
  let C_Q₂ := opToCalibratedAffine Q₂
  -- Calibrated-affine full-spin naturality square
  IsCalibratedAffinePhysicalArrow C_Q₁ C_Q₂ ρ₂ E₂ φ₂ ψ₂ h_can f.spin ∧
  IsCalibratedAffinePhysicalArrow C_O₁ C_Q₂ ρ₂ E₂ φ₂ ψ₂
    (h4CompAffHom C_O₂ f.affHom h_leg₂) f.spin ∧
  IsCalibratedAffinePhysicalArrow C_O₁ C_Q₂ ρ₂ E₂ φ₂ ψ₂
    (h4CompAffHom C_Q₁ h_leg₁ h_can) f.spin ∧
  CalibratedAffinePhysicalArrowGermEq C_O₁ C_Q₂
    (h4CompAffHom C_O₂ f.affHom h_leg₂, f.spin)
    (h4CompAffHom C_Q₁ h_leg₁ h_can, f.spin) ∧
  -- Top path (S2 Clause 2a): L₂.cTo ∘ f with C₂_pb explicitly tied to anchored C₂_x2
  let O₂_pb := h4ReindexPointV1 L₂.srcObj f.affHom.base
  let g₂_pb : CalibratedAffineHom (Fin L₂.m) (Fin L₂.n) :=
    { L₂.cTo.affHom with base := fun u => L₂.cTo.affHom.base (f.affHom.base u) }
  ∃ (k_pb k_y2 : ℕ)
    (C₂_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ : MPt => L₂.srcObj)
      (fun _ => x₂) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.srcObj.modDom x₂ j))
    (C₂_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ : MPt => O₂_pb)
      (fun _ => (0 : MPt)) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O₂_pb.modDom 0 j))
    (C_Q₂_y2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_y2) (fun _ : MPt => L₂.tgtObj)
      (fun _ => g₂_pb.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L₂.tgtObj.modDom (g₂_pb.base 0) b))
    (M₂ : h4HasSliceGluedModuleMapsV1 O₂_pb L₂.tgtObj g₂_pb L₂.cTo.kOp L₂.cTo.TOp C₂_pb C_Q₂_y2)
    (m_top n_top : ℕ)
    (O₁_top : IndependentOperatorTuple (Fin m_top))
    (Q₂_top : IndependentOperatorTuple (Fin n_top))
    (p1_top : Fin m_top → ι₁) (p2_top : Fin n_top → Fin L₂.n) (mid_top : Fin n_top → Fin L₂.m)
    (c_top : OpPhysicalComparison (Fin m_top) (Fin n_top))
    (k_top1 k_top2 : ℕ)
    (Cs_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top1) (fun _ : MPt => O₁_top)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_top.modDom 0 a))
    (Ct_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top2) (fun _ : MPt => Q₂_top)
      (fun _ => c_top.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_top.modDom (c_top.affHom.base 0) b))
    -- Bottom path (S2 Clause 2b): c_can ∘ L₁.cTo
    (m_c n_c : ℕ)
    (Q₁_c : IndependentOperatorTuple (Fin m_c))
    (Q₂_c : IndependentOperatorTuple (Fin n_c))
    (r1_c : Fin m_c → Fin L₁.n) (r2_c : Fin n_c → κ₂)
    (c_can : OpPhysicalComparison (Fin m_c) (Fin n_c))
    (m_bot n_bot : ℕ)
    (O₁_bot : IndependentOperatorTuple (Fin m_bot))
    (Q₂_bot : IndependentOperatorTuple (Fin n_bot))
    (p1_bot : Fin m_bot → Fin L₁.m) (p2_bot : Fin n_bot → Fin n_c) (mid_bot : Fin n_bot → Fin m_c)
    (c_bot : OpPhysicalComparison (Fin m_bot) (Fin n_bot))
    (k_bot1 k_bot2 : ℕ)
    (Cs_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_bot1) (fun _ : MPt => O₁_bot)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_bot.modDom 0 a))
    (Ct_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_bot2) (fun _ : MPt => Q₂_bot)
      (fun _ => c_bot.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_bot.modDom (c_bot.affHom.base 0) b))
    -- Common finite refinement (O₁_C, Q₂_C) equating c_top and c_bot
    (mC nC : ℕ)
    (O₁_C : IndependentOperatorTuple (Fin mC))
    (Q₂_C : IndependentOperatorTuple (Fin nC))
    (q1_top : Fin mC → Fin m_top) (q2_top : Fin nC → Fin n_top)
    (q1_bot : Fin mC → Fin m_bot) (q2_bot : Fin nC → Fin n_bot)
    (c_top_C c_bot_C : OpPhysicalComparison (Fin mC) (Fin nC))
    (kC1 kC2 : ℕ)
    (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kC1) (fun _ : MPt => O₁_C)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_C.modDom 0 a))
    (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kC2) (fun _ : MPt => Q₂_C)
      (fun _ => y₂) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_C.modDom y₂ b))
    (hTopC0 : c_top_C.affHom.base 0 = y₂) (hBotC0 : c_bot_C.affHom.base 0 = y₂),
    let FMod_L2_y2 := Classical.choose (Classical.choose_spec M₂)
    -- Tied recentered root atlases on L₂ and Top path properties
    (j6eRefRootSliceAnchoredTo L₂.srcRef oldO₂_x2 C₂_x2 ∧
     j6eTransportedRootAt C₂_x2 C₂_pb ∧
     (∃ hg0 : g₂_pb.base 0 = y₂,
       j6eRefRootSliceAnchoredTo L₂.tgtRef oldQ₂_y2 (hg0 ▸ C_Q₂_y2)) ∧
     IsIndependentOperatorObjectV2 Λ O₁_top ∧ IsIndependentOperatorObjectV2 Λ Q₂_top ∧
     IsOpFiniteRefinementV2 O₁ O₁_top p1_top ∧
     IsOpFiniteRefinementV2 L₂.tgtObj Q₂_top p2_top ∧
     IsOpFiniteRefinementV2 Q₂ Q₂_top (L₂.tgtRef ∘ p2_top) ∧
     h4HasLocalSkyModuleDataV1 L₂.srcObj x₂ ∧
     h4IsOpRefinementNear O₂ L₂.srcObj L₂.srcRef x₂ ∧
     h4HasLocalSkyModuleDataV1 L₂.tgtObj y₂ ∧
     h4IsOpRefinementNear Q₂ L₂.tgtObj L₂.tgtRef y₂ ∧
     h4HasLocalSkyModuleDataV1 Q₂_top y₂ ∧
     h4IsOpRefinementNear Q₂ Q₂_top (L₂.tgtRef ∘ p2_top) y₂ ∧
     c_top.affHom.base = (fun u => L₂.cTo.affHom.base (f.affHom.base u)) ∧
     c_top.spin = f.spin ∧
     j6eCompDomainGuard O₁ O₂ f.affHom L₂.srcObj L₂.tgtObj L₂.cTo.affHom
       O₁_top Q₂_top c_top.affHom p1_top (L₂.srcRef ∘ mid_top) mid_top p2_top ∧
     (∀ a b, c_top.kOp a b =
       L₂.cTo.kOp (mid_top b) (p2_top b) ∘ f.kOp (p1_top a) (L₂.srcRef (mid_top b))) ∧
     (∀ a1 a2 b1 b2, c_top.TOp a1 a2 b1 b2 =
       j6CompUnit (L₂.cTo.kOp (mid_top b1) (p2_top b1))
         (f.TOp (p1_top a1) (p1_top a2) (L₂.srcRef (mid_top b1)) (L₂.srcRef (mid_top b2)))
         (L₂.cTo.TOp (mid_top b1) (mid_top b2) (p2_top b1) (p2_top b2))) ∧
     (∀ a b, c_top.FMod a b =
       FMod_L2_y2 (mid_top b) (p2_top b) ∘ f.FMod (p1_top a) (L₂.srcRef (mid_top b))) ∧
     j6eRefRootSliceAnchoredTo p1_top root₁ Cs_top ∧
     (∃ htop0 : c_top.affHom.base 0 = y₂,
       j6eRefRootSliceAnchoredTo (L₂.tgtRef ∘ p2_top) oldQ₂_y2 (htop0 ▸ Ct_top)) ∧
     IsRootedOpPhysicalComparisonV1 O₁_top Q₂_top ρ₂ E₂ φ₂ ψ₂ c_top Cs_top Ct_top ∧
     (∀ R : H4RootedPhysicalSliceWindowV1 (h := c_top.affHom) (k := c_top.kOp) Cs_top Ct_top,
       h4GluedSliceWindowSlitMarkComparisonV1 R c_top.FMod)) ∧
    -- Bottom path properties (literal composition c_can ∘ L₁.cTo)
    (IsIndependentOperatorObjectV2 Λ Q₁_c ∧ IsIndependentOperatorObjectV2 Λ Q₂_c ∧
     IsOpFiniteRefinementV2 L₁.tgtObj Q₁_c r1_c ∧
     IsOpFiniteRefinementV2 Q₁ Q₁_c (L₁.tgtRef ∘ r1_c) ∧
     IsOpFiniteRefinementV2 Q₂ Q₂_c r2_c ∧
     j6eIsAnchoredRefLift Q₁ Q₂ Q₁_c Q₂_c (L₁.tgtRef ∘ r1_c) r2_c
       ρ₂ E₂ φ₂ ψ₂ h_can f.spin y₂ oldQ₁ oldQ₂_y2 c_can ∧
     IsIndependentOperatorObjectV2 Λ O₁_bot ∧ IsIndependentOperatorObjectV2 Λ Q₂_bot ∧
     IsOpFiniteRefinementV2 L₁.srcObj O₁_bot p1_bot ∧
     IsOpFiniteRefinementV2 O₁ O₁_bot (L₁.srcRef ∘ p1_bot) ∧
     IsOpFiniteRefinementV2 Q₂_c Q₂_bot p2_bot ∧
     IsOpFiniteRefinementV2 Q₂ Q₂_bot (r2_c ∘ p2_bot) ∧
     h4HasLocalSkyModuleDataV1 Q₂_bot y₂ ∧
     h4IsOpRefinementNear Q₂ Q₂_bot (r2_c ∘ p2_bot) y₂ ∧
     c_bot.affHom.base = (fun u => c_can.affHom.base (L₁.cTo.affHom.base u)) ∧
     c_bot.spin = f.spin ∧
     j6eCompDomainGuard L₁.srcObj L₁.tgtObj L₁.cTo.affHom Q₁_c Q₂_c c_can.affHom
       O₁_bot Q₂_bot c_bot.affHom p1_bot (r1_c ∘ mid_bot) mid_bot p2_bot ∧
     (∀ a b, c_bot.kOp a b =
       c_can.kOp (mid_bot b) (p2_bot b) ∘ L₁.cTo.kOp (p1_bot a) (r1_c (mid_bot b))) ∧
     (∀ a1 a2 b1 b2, c_bot.TOp a1 a2 b1 b2 =
       j6CompUnit (c_can.kOp (mid_bot b1) (p2_bot b1))
         (L₁.cTo.TOp (p1_bot a1) (p1_bot a2) (r1_c (mid_bot b1)) (r1_c (mid_bot b2)))
         (c_can.TOp (mid_bot b1) (mid_bot b2) (p2_bot b1) (p2_bot b2))) ∧
     (∀ a b, c_bot.FMod a b =
       c_can.FMod (mid_bot b) (p2_bot b) ∘ L₁.cTo.FMod (p1_bot a) (r1_c (mid_bot b))) ∧
     j6eRefRootSliceAnchoredTo (L₁.srcRef ∘ p1_bot) root₁ Cs_bot ∧
     (∃ hbot0 : c_bot.affHom.base 0 = y₂,
       j6eRefRootSliceAnchoredTo (r2_c ∘ p2_bot) oldQ₂_y2 (hbot0 ▸ Ct_bot)) ∧
     IsRootedOpPhysicalComparisonV1 O₁_bot Q₂_bot ρ₂ E₂ φ₂ ψ₂ c_bot Cs_bot Ct_bot ∧
     (∀ R : H4RootedPhysicalSliceWindowV1 (h := c_bot.affHom) (k := c_bot.kOp) Cs_bot Ct_bot,
       h4GluedSliceWindowSlitMarkComparisonV1 R c_bot.FMod)) ∧
    -- Common finite refinement (O₁_C, Q₂_C) & unique normalized 2-isomorphism P + central-spin sep
    (IsIndependentOperatorObjectV2 Λ O₁_C ∧ IsIndependentOperatorObjectV2 Λ Q₂_C ∧
     IsOpFiniteRefinementV2 O₁_top O₁_C q1_top ∧
     IsOpFiniteRefinementV2 Q₂_top Q₂_C q2_top ∧
     IsOpFiniteRefinementV2 O₁ O₁_C (p1_top ∘ q1_top) ∧
     IsOpFiniteRefinementV2 Q₂ Q₂_C ((L₂.tgtRef ∘ p2_top) ∘ q2_top) ∧
     h4HasLocalSkyModuleDataV1 Q₂_C y₂ ∧
     h4IsOpRefinementNear Q₂ Q₂_C ((L₂.tgtRef ∘ p2_top) ∘ q2_top) y₂ ∧
     c_top_C.spin = f.spin ∧ c_bot_C.spin = f.spin ∧
     c_top_C.affHom.base = c_top.affHom.base ∧ c_bot_C.affHom.base = c_bot.affHom.base ∧
     (∀ a b, opCompDtgt O₁_C Q₂_C c_top_C.affHom a b ⊆
       opCompDtgt O₁_top Q₂_top c_top.affHom (q1_top a) (q2_top b)) ∧
     (∀ a b, c_top_C.kOp a b = c_top.kOp (q1_top a) (q2_top b)) ∧
     (∀ a1 a2 b1 b2, c_top_C.TOp a1 a2 b1 b2 =
       c_top.TOp (q1_top a1) (q1_top a2) (q2_top b1) (q2_top b2)) ∧
     (∀ a b, c_top_C.FMod a b = c_top.FMod (q1_top a) (q2_top b)) ∧
     j6eChartChangeDomainGuard O₁ Q₂ O₁_bot Q₂_bot c_bot.affHom O₁_C Q₂_C c_bot_C.affHom
       (p1_top ∘ q1_top) ((L₁.srcRef ∘ p1_bot) ∘ q1_bot)
       ((L₂.tgtRef ∘ p2_top) ∘ q2_top) ((r2_c ∘ p2_bot) ∘ q2_bot)
       q1_bot q2_bot ∧
     (∀ a b, c_bot_C.kOp a b =
       Q₂.phiOp (L₂.tgtRef (p2_top (q2_top b))) (r2_c (p2_bot (q2_bot b))) ∘
         c_bot.kOp (q1_bot a) (q2_bot b) ∘
         O₁.phiOp (L₁.srcRef (p1_bot (q1_bot a))) (p1_top (q1_top a))) ∧
     (∀ a1 a2 b1 b2, c_bot_C.TOp a1 a2 b1 b2 =
       j6eChartChangeTOp O₁ Q₂ c_bot
         (p1_top (q1_top a1)) (p1_top (q1_top a2))
         (L₁.srcRef (p1_bot (q1_bot a1))) (L₁.srcRef (p1_bot (q1_bot a2)))
         (L₂.tgtRef (p2_top (q2_top b1))) (L₂.tgtRef (p2_top (q2_top b2)))
         (r2_c (p2_bot (q2_bot b1))) (r2_c (p2_bot (q2_bot b2)))
         (q1_bot a1) (q1_bot a2) (q2_bot b1) (q2_bot b2)) ∧
     (∀ a b, c_bot_C.FMod a b =
       Q₂.tauMod y₂ (L₂.tgtRef (p2_top (q2_top b))) (r2_c (p2_bot (q2_bot b))) ∘
         c_bot.FMod (q1_bot a) (q2_bot b) ∘
         O₁.tauMod 0 (L₁.srcRef (p1_bot (q1_bot a))) (p1_top (q1_top a))) ∧
     j6eRefRootSliceAnchoredTo (p1_top ∘ q1_top) root₁ Cs_C ∧
     j6eRefRootSliceAnchoredTo ((L₂.tgtRef ∘ p2_top) ∘ q2_top) oldQ₂_y2 Ct_C ∧
     IsRootedOpPhysicalComparisonV1 O₁_C Q₂_C ρ₂ E₂ φ₂ ψ₂ c_top_C Cs_C (hTopC0.symm ▸ Ct_C) ∧
     IsRootedOpPhysicalComparisonV1 O₁_C Q₂_C ρ₂ E₂ φ₂ ψ₂ c_bot_C Cs_C (hBotC0.symm ▸ Ct_C) ∧
     j6eUniqueCompIsoWithShadow O₁_C Q₂_C c_top_C c_bot_C ∧
     (∀ (c_cen : OpPhysicalComparison (Fin mC) (Fin nC)),
       c_cen.spin = FullSpinGroup.central * f.spin →
       ¬ OpPhysicalHomEquivV2 O₁_C Q₂_C c_top_C c_cen ∧
       ¬ OpPhysicalHomEquivV2 O₁_C Q₂_C c_bot_C c_cen))

/-- Coherent S2 moving transport square `tauLeg₂.cTo ∘ c_CanRf₁ ≃ c_CanRf₂ ∘ tauLeg₁.cTo`
on anchored finite-refinement canonical lifts between two valid `(Can, β)` choices, equated on a
common finite refinement via `j6eUniqueCompIsoWithShadow`. -/
def J6eTransportSquare (Λ : ℂ) {α₁ α₂ β₁ β₂ : Type}
    [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    {n₁₁ n₁₂ n₂₁ n₂₂ : ℕ}
    (Q₁₁ : IndependentOperatorTuple (Fin n₁₁)) (Q₁₂ : IndependentOperatorTuple (Fin n₁₂))
    (Q₂₁ : IndependentOperatorTuple (Fin n₂₁)) (Q₂₂ : IndependentOperatorTuple (Fin n₂₂))
    (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
    (old₂₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₂₁ 0)
    (x₂ : MPt)
    (old₁₂ : H4OriginalRootAtEndpointV1 (α := α₂) Q₁₂ x₂)
    (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂₂ x₂)
    (ρ₁ ρ_tr : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (s : FullSpinGroup.Spin)
    (tauLeg₁ : J6eFixedMarkLegData Λ Q₁₁ Q₂₁)
    (tauLeg₂ : J6eFixedMarkLegData Λ Q₁₂ Q₂₂)
    (h_CanRf₁ : CalibratedAffineHom (Fin n₁₁) (Fin n₁₂))
    (h_CanRf₂ : CalibratedAffineHom (Fin n₂₁) (Fin n₂₂)) : Prop :=
  ∃ (m₁ n₁ : ℕ)
    (Q₁₁' : IndependentOperatorTuple (Fin m₁))
    (Q₁₂' : IndependentOperatorTuple (Fin n₁))
    (r1₁ : Fin m₁ → Fin n₁₁) (r2₁ : Fin n₁ → Fin tauLeg₂.m)
    (c_CanRf₁ : OpPhysicalComparison (Fin m₁) (Fin n₁))
    (h_tau2_r : CalibratedAffineHom (Fin n₁) (Fin tauLeg₂.n))
    (k_tr_pb k_tr_x2 : ℕ)
    (C_tr_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb) (fun _ : MPt => Q₁₂')
      (fun _ => c_CanRf₁.affHom.base 0)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₂'.modDom (c_CanRf₁.affHom.base 0) j))
    (C_tr_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb)
      (fun _ : MPt => h4ReindexPointV1 Q₁₂' c_CanRf₁.affHom.base)
      (fun _ => (0 : MPt))
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈
        (h4ReindexPointV1 Q₁₂' c_CanRf₁.affHom.base).modDom 0 j))
    (C_tr_tgt : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_x2)
      (fun _ : MPt => tauLeg₂.tgtObj)
      (fun _ => h_tau2_r.base (c_CanRf₁.affHom.base 0))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈
        tauLeg₂.tgtObj.modDom (h_tau2_r.base (c_CanRf₁.affHom.base 0)) b))
    (M_tr : h4HasSliceGluedModuleMapsV1
      (h4ReindexPointV1 Q₁₂' c_CanRf₁.affHom.base) tauLeg₂.tgtObj
      { h_tau2_r with base := fun u => h_tau2_r.base (c_CanRf₁.affHom.base u) }
      (fun u b => tauLeg₂.cTo.kOp (r2₁ u) b)
      (fun u1 u2 b1 b2 => tauLeg₂.cTo.TOp (r2₁ u1) (r2₁ u2) b1 b2)
      C_tr_pb C_tr_tgt)
    (m_tr1 n_tr1 : ℕ)
    (Q₁₁_top : IndependentOperatorTuple (Fin m_tr1))
    (Q₂₂_top : IndependentOperatorTuple (Fin n_tr1))
    (p1_tr : Fin m_tr1 → Fin m₁) (p2_tr : Fin n_tr1 → Fin tauLeg₂.n)
    (mid_tr : Fin n_tr1 → Fin n₁)
    (c_tr_top : OpPhysicalComparison (Fin m_tr1) (Fin n_tr1))
    (k_tr_t1 k_tr_t2 : ℕ)
    (Cs_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t1) (fun _ : MPt => Q₁₁_top)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁_top.modDom 0 a))
    (Ct_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t2) (fun _ : MPt => Q₂₂_top)
      (fun _ => c_tr_top.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_top.modDom (c_tr_top.affHom.base 0) b)),
    let FMod_tr := Classical.choose (Classical.choose_spec M_tr)
    (IsIndependentOperatorObjectV2 Λ Q₁₁' ∧ IsIndependentOperatorObjectV2 Λ Q₁₂' ∧
     IsOpFiniteRefinementV2 Q₁₁ Q₁₁' r1₁ ∧
     IsOpFiniteRefinementV2 tauLeg₂.srcObj Q₁₂' r2₁ ∧
     IsOpFiniteRefinementV2 Q₁₂ Q₁₂' (tauLeg₂.srcRef ∘ r2₁) ∧
     h4HasLocalSkyModuleDataV1 tauLeg₂.srcObj x₂ ∧
     h4IsOpRefinementNear Q₁₂ tauLeg₂.srcObj tauLeg₂.srcRef x₂ ∧
     h4HasLocalSkyModuleDataV1 tauLeg₂.tgtObj x₂ ∧
     h4IsOpRefinementNear Q₂₂ tauLeg₂.tgtObj tauLeg₂.tgtRef x₂ ∧
     h4IsOpRefinementNear tauLeg₂.srcObj Q₁₂' r2₁ x₂ ∧
     j6eIsAnchoredRefLift Q₁₁ Q₁₂ Q₁₁' Q₁₂' r1₁ (tauLeg₂.srcRef ∘ r2₁)
       ρ₁ E φ ψ h_CanRf₁ s x₂ old₁₁ old₁₂ c_CanRf₁ ∧
     IsCalibratedAffineComparison (opToCalibratedAffine Q₁₂')
       (opToCalibratedAffine tauLeg₂.tgtObj) h_tau2_r ∧
     h_tau2_r.base = tauLeg₂.cTo.affHom.base ∧
     (∃ h_from_r2 : CalibratedAffineHom (Fin n₁) (Fin tauLeg₂.m),
       h_from_r2.base = id ∧ h_from_r2.Vsrc = Q₁₂'.UY ∧
       h_from_r2.f = (fun p => (r2₁ p.1, p.2)) ∧
       IsCalibratedAffineComparison (opToCalibratedAffine Q₁₂')
         (opToCalibratedAffine tauLeg₂.srcObj) h_from_r2 ∧
       CalibratedAffineComparisonGermEq (opToCalibratedAffine Q₁₂')
         (opToCalibratedAffine tauLeg₂.tgtObj) h_tau2_r
         (h4CompAffHom (opToCalibratedAffine tauLeg₂.srcObj) h_from_r2 tauLeg₂.cTo.affHom)) ∧
     (∃ hc10 : c_CanRf₁.affHom.base 0 = x₂,
       j6eRefRootSliceAnchoredTo (tauLeg₂.srcRef ∘ r2₁) old₁₂ (hc10 ▸ C_tr_x2)) ∧
     j6eTransportedRootAt C_tr_x2 C_tr_pb ∧
     (∃ htg0 : h_tau2_r.base (c_CanRf₁.affHom.base 0) = x₂,
       j6eRefRootSliceAnchoredTo tauLeg₂.tgtRef old₂₂ (htg0 ▸ C_tr_tgt))) ∧
    (IsIndependentOperatorObjectV2 Λ Q₁₁_top ∧ IsIndependentOperatorObjectV2 Λ Q₂₂_top ∧
     IsOpFiniteRefinementV2 Q₁₁' Q₁₁_top p1_tr ∧
     IsOpFiniteRefinementV2 tauLeg₂.tgtObj Q₂₂_top p2_tr ∧
     IsOpFiniteRefinementV2 Q₁₁ Q₁₁_top (r1₁ ∘ p1_tr) ∧
     IsOpFiniteRefinementV2 Q₂₂ Q₂₂_top (tauLeg₂.tgtRef ∘ p2_tr) ∧
     h4HasLocalSkyModuleDataV1 Q₂₂_top x₂ ∧
     h4IsOpRefinementNear Q₂₂ Q₂₂_top (tauLeg₂.tgtRef ∘ p2_tr) x₂ ∧
     c_tr_top.spin = s ∧
     c_tr_top.affHom.base = (fun u => tauLeg₂.cTo.affHom.base (c_CanRf₁.affHom.base u)) ∧
     j6eCompDomainGuard Q₁₁' Q₁₂' c_CanRf₁.affHom tauLeg₂.srcObj tauLeg₂.tgtObj tauLeg₂.cTo.affHom
       Q₁₁_top Q₂₂_top c_tr_top.affHom p1_tr mid_tr (r2₁ ∘ mid_tr) p2_tr ∧
     (∀ a b, c_tr_top.kOp a b =
       tauLeg₂.cTo.kOp (r2₁ (mid_tr b)) (p2_tr b) ∘ c_CanRf₁.kOp (p1_tr a) (mid_tr b)) ∧
     (∀ a1 a2 b1 b2, c_tr_top.TOp a1 a2 b1 b2 =
       j6CompUnit (tauLeg₂.cTo.kOp (r2₁ (mid_tr b1)) (p2_tr b1))
         (c_CanRf₁.TOp (p1_tr a1) (p1_tr a2) (mid_tr b1) (mid_tr b2))
         (tauLeg₂.cTo.TOp (r2₁ (mid_tr b1)) (r2₁ (mid_tr b2)) (p2_tr b1) (p2_tr b2))) ∧
     (∀ a b, c_tr_top.FMod a b =
       FMod_tr (mid_tr b) (p2_tr b) ∘ c_CanRf₁.FMod (p1_tr a) (mid_tr b)) ∧
     j6eRefRootSliceAnchoredTo (r1₁ ∘ p1_tr) old₁₁ Cs_tr_top ∧
     (∃ htrt0 : c_tr_top.affHom.base 0 = x₂,
       j6eRefRootSliceAnchoredTo (tauLeg₂.tgtRef ∘ p2_tr) old₂₂ (htrt0 ▸ Ct_tr_top)) ∧
     IsRootedOpPhysicalComparisonV1 Q₁₁_top Q₂₂_top ρ_tr E φ ψ c_tr_top Cs_tr_top Ct_tr_top) ∧
    ∃ (m₂ n₂ : ℕ)
      (Q₂₁' : IndependentOperatorTuple (Fin m₂))
      (Q₂₂' : IndependentOperatorTuple (Fin n₂))
      (r1₂ : Fin m₂ → Fin tauLeg₁.n) (r2₂ : Fin n₂ → Fin n₂₂)
      (c_CanRf₂ : OpPhysicalComparison (Fin m₂) (Fin n₂))
      (m_tr2 n_tr2 : ℕ)
      (Q₁₁_bot : IndependentOperatorTuple (Fin m_tr2))
      (Q₂₂_bot : IndependentOperatorTuple (Fin n_tr2))
      (p1_tb : Fin m_tr2 → Fin tauLeg₁.m) (p2_tb : Fin n_tr2 → Fin n₂)
      (mid_tb : Fin n_tr2 → Fin m₂)
      (c_tr_bot : OpPhysicalComparison (Fin m_tr2) (Fin n_tr2))
      (k_tr_b1 k_tr_b2 : ℕ)
      (Cs_tr_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_b1) (fun _ : MPt => Q₁₁_bot)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁_bot.modDom 0 a))
      (Ct_tr_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_b2) (fun _ : MPt => Q₂₂_bot)
        (fun _ => c_tr_bot.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_bot.modDom (c_tr_bot.affHom.base 0) b))
      (mC nC : ℕ)
      (Q₁₁_C : IndependentOperatorTuple (Fin mC))
      (Q₂₂_C : IndependentOperatorTuple (Fin nC))
      (q1_t : Fin mC → Fin m_tr1) (q2_t : Fin nC → Fin n_tr1)
      (q1_b : Fin mC → Fin m_tr2) (q2_b : Fin nC → Fin n_tr2)
      (c_tr_top_C c_tr_bot_C : OpPhysicalComparison (Fin mC) (Fin nC))
      (kC1 kC2 : ℕ)
      (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kC1) (fun _ : MPt => Q₁₁_C)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁_C.modDom 0 a))
      (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kC2) (fun _ : MPt => Q₂₂_C)
        (fun _ => x₂) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_C.modDom x₂ b))
      (hTrT0 : c_tr_top_C.affHom.base 0 = x₂) (hTrB0 : c_tr_bot_C.affHom.base 0 = x₂),
      (IsIndependentOperatorObjectV2 Λ Q₂₁' ∧ IsIndependentOperatorObjectV2 Λ Q₂₂' ∧
       IsOpFiniteRefinementV2 tauLeg₁.tgtObj Q₂₁' r1₂ ∧
       IsOpFiniteRefinementV2 Q₂₁ Q₂₁' (tauLeg₁.tgtRef ∘ r1₂) ∧
       IsOpFiniteRefinementV2 Q₂₂ Q₂₂' r2₂ ∧
       j6eIsAnchoredRefLift Q₂₁ Q₂₂ Q₂₁' Q₂₂' (tauLeg₁.tgtRef ∘ r1₂) r2₂
         ρ_tr E φ ψ h_CanRf₂ s x₂ old₂₁ old₂₂ c_CanRf₂ ∧
       IsIndependentOperatorObjectV2 Λ Q₁₁_bot ∧ IsIndependentOperatorObjectV2 Λ Q₂₂_bot ∧
       IsOpFiniteRefinementV2 tauLeg₁.srcObj Q₁₁_bot p1_tb ∧
       IsOpFiniteRefinementV2 Q₂₂' Q₂₂_bot p2_tb ∧
       IsOpFiniteRefinementV2 Q₁₁ Q₁₁_bot (tauLeg₁.srcRef ∘ p1_tb) ∧
       IsOpFiniteRefinementV2 Q₂₂ Q₂₂_bot (r2₂ ∘ p2_tb) ∧
       h4HasLocalSkyModuleDataV1 Q₂₂_bot x₂ ∧
       h4IsOpRefinementNear Q₂₂ Q₂₂_bot (r2₂ ∘ p2_tb) x₂ ∧
       c_tr_bot.spin = s ∧
       c_tr_bot.affHom.base = (fun u => c_CanRf₂.affHom.base (tauLeg₁.cTo.affHom.base u)) ∧
       j6eCompDomainGuard tauLeg₁.srcObj tauLeg₁.tgtObj tauLeg₁.cTo.affHom
         Q₂₁' Q₂₂' c_CanRf₂.affHom Q₁₁_bot Q₂₂_bot c_tr_bot.affHom
         p1_tb (r1₂ ∘ mid_tb) mid_tb p2_tb ∧
       (∀ a b, c_tr_bot.kOp a b =
         c_CanRf₂.kOp (mid_tb b) (p2_tb b) ∘ tauLeg₁.cTo.kOp (p1_tb a) (r1₂ (mid_tb b))) ∧
       (∀ a1 a2 b1 b2, c_tr_bot.TOp a1 a2 b1 b2 =
         j6CompUnit (c_CanRf₂.kOp (mid_tb b1) (p2_tb b1))
           (tauLeg₁.cTo.TOp (p1_tb a1) (p1_tb a2) (r1₂ (mid_tb b1)) (r1₂ (mid_tb b2)))
           (c_CanRf₂.TOp (mid_tb b1) (mid_tb b2) (p2_tb b1) (p2_tb b2))) ∧
       (∀ a b, c_tr_bot.FMod a b =
         c_CanRf₂.FMod (mid_tb b) (p2_tb b) ∘ tauLeg₁.cTo.FMod (p1_tb a) (r1₂ (mid_tb b))) ∧
       j6eRefRootSliceAnchoredTo (tauLeg₁.srcRef ∘ p1_tb) old₁₁ Cs_tr_bot ∧
       (∃ htrb0 : c_tr_bot.affHom.base 0 = x₂,
         j6eRefRootSliceAnchoredTo (r2₂ ∘ p2_tb) old₂₂ (htrb0 ▸ Ct_tr_bot)) ∧
       IsRootedOpPhysicalComparisonV1 Q₁₁_bot Q₂₂_bot ρ_tr E φ ψ c_tr_bot Cs_tr_bot Ct_tr_bot) ∧
      (IsIndependentOperatorObjectV2 Λ Q₁₁_C ∧ IsIndependentOperatorObjectV2 Λ Q₂₂_C ∧
       IsOpFiniteRefinementV2 Q₁₁_top Q₁₁_C q1_t ∧
       IsOpFiniteRefinementV2 Q₂₂_top Q₂₂_C q2_t ∧
       IsOpFiniteRefinementV2 Q₁₁ Q₁₁_C ((r1₁ ∘ p1_tr) ∘ q1_t) ∧
       IsOpFiniteRefinementV2 Q₂₂ Q₂₂_C ((tauLeg₂.tgtRef ∘ p2_tr) ∘ q2_t) ∧
       h4HasLocalSkyModuleDataV1 Q₂₂_C x₂ ∧
       h4IsOpRefinementNear Q₂₂ Q₂₂_C ((tauLeg₂.tgtRef ∘ p2_tr) ∘ q2_t) x₂ ∧
       c_tr_top_C.spin = s ∧ c_tr_bot_C.spin = s ∧
       c_tr_top_C.affHom.base = c_tr_top.affHom.base ∧
       c_tr_bot_C.affHom.base = c_tr_bot.affHom.base ∧
       (∀ a b, opCompDtgt Q₁₁_C Q₂₂_C c_tr_top_C.affHom a b ⊆
         opCompDtgt Q₁₁_top Q₂₂_top c_tr_top.affHom (q1_t a) (q2_t b)) ∧
       (∀ a b, c_tr_top_C.kOp a b = c_tr_top.kOp (q1_t a) (q2_t b)) ∧
       (∀ a1 a2 b1 b2, c_tr_top_C.TOp a1 a2 b1 b2 =
         c_tr_top.TOp (q1_t a1) (q1_t a2) (q2_t b1) (q2_t b2)) ∧
       (∀ a b, c_tr_top_C.FMod a b = c_tr_top.FMod (q1_t a) (q2_t b)) ∧
       j6eChartChangeDomainGuard Q₁₁ Q₂₂ Q₁₁_bot Q₂₂_bot c_tr_bot.affHom
         Q₁₁_C Q₂₂_C c_tr_bot_C.affHom
         ((r1₁ ∘ p1_tr) ∘ q1_t) ((tauLeg₁.srcRef ∘ p1_tb) ∘ q1_b)
         ((tauLeg₂.tgtRef ∘ p2_tr) ∘ q2_t) ((r2₂ ∘ p2_tb) ∘ q2_b)
         q1_b q2_b ∧
       (∀ a b, c_tr_bot_C.kOp a b =
         Q₂₂.phiOp (tauLeg₂.tgtRef (p2_tr (q2_t b))) (r2₂ (p2_tb (q2_b b))) ∘
           c_tr_bot.kOp (q1_b a) (q2_b b) ∘
           Q₁₁.phiOp (tauLeg₁.srcRef (p1_tb (q1_b a))) (r1₁ (p1_tr (q1_t a)))) ∧
       (∀ a1 a2 b1 b2, c_tr_bot_C.TOp a1 a2 b1 b2 =
         j6eChartChangeTOp Q₁₁ Q₂₂ c_tr_bot
           (r1₁ (p1_tr (q1_t a1))) (r1₁ (p1_tr (q1_t a2)))
           (tauLeg₁.srcRef (p1_tb (q1_b a1))) (tauLeg₁.srcRef (p1_tb (q1_b a2)))
           (tauLeg₂.tgtRef (p2_tr (q2_t b1))) (tauLeg₂.tgtRef (p2_tr (q2_t b2)))
           (r2₂ (p2_tb (q2_b b1))) (r2₂ (p2_tb (q2_b b2)))
           (q1_b a1) (q1_b a2) (q2_b b1) (q2_b b2)) ∧
       (∀ a b, c_tr_bot_C.FMod a b =
         Q₂₂.tauMod x₂ (tauLeg₂.tgtRef (p2_tr (q2_t b))) (r2₂ (p2_tb (q2_b b))) ∘
           c_tr_bot.FMod (q1_b a) (q2_b b) ∘
           Q₁₁.tauMod 0 (tauLeg₁.srcRef (p1_tb (q1_b a))) (r1₁ (p1_tr (q1_t a)))) ∧
       j6eRefRootSliceAnchoredTo ((r1₁ ∘ p1_tr) ∘ q1_t) old₁₁ Cs_C ∧
       j6eRefRootSliceAnchoredTo ((tauLeg₂.tgtRef ∘ p2_tr) ∘ q2_t) old₂₂ Ct_C ∧
       IsRootedOpPhysicalComparisonV1 Q₁₁_C Q₂₂_C ρ_tr E φ ψ
         c_tr_top_C Cs_C (hTrT0.symm ▸ Ct_C) ∧
       IsRootedOpPhysicalComparisonV1 Q₁₁_C Q₂₂_C ρ_tr E φ ψ
         c_tr_bot_C Cs_C (hTrB0.symm ▸ Ct_C) ∧
       j6eUniqueCompIsoWithShadow Q₁₁_C Q₂₂_C c_tr_top_C c_tr_bot_C ∧
       (∀ (c_cen : OpPhysicalComparison (Fin mC) (Fin nC)),
         c_cen.spin = FullSpinGroup.central * s →
         ¬ OpPhysicalHomEquivV2 Q₁₁_C Q₂₂_C c_tr_top_C c_cen ∧
         ¬ OpPhysicalHomEquivV2 Q₁₁_C Q₂₂_C c_tr_bot_C c_cen))

/-- Pasted S2 moving actual composite square
`L₃.cTo ∘ (g ∘ f) ≃ (c_{Can(ℛ(g))} ∘ c_{Can(ℛ(f))}) ∘ L₁.cTo` for composable moving rooted
comparisons `f : O₁ → O₂` and `g : O₂ → O₃`, with every intermediate `kOp`, `TOp`, `FMod`,
anchored root lift, and base map explicitly pinned and equated on a common finite refinement via
`j6eUniqueCompIsoWithShadow`. -/
def J6ePastedCompositeSquare (Λ : ℂ)
    {ι₁ ι₂ ι₃ α₁ α₃'' σ₂ β₁ β₂₀ β₂x β₃y β₃x : Type}
    [Fintype ι₃] [Fintype α₁] [Fintype α₃''] [Fintype σ₂]
    [Fintype β₁] [Fintype β₂₀] [Fintype β₂x] [Fintype β₃y] [Fintype β₃x]
    {n₁ n₂ n₃ : ℕ}
    (O₁ : IndependentOperatorTuple ι₁) (O₂ : IndependentOperatorTuple ι₂)
    (O₃ : IndependentOperatorTuple ι₃)
    (Q₁ : IndependentOperatorTuple (Fin n₁)) (Q₂ : IndependentOperatorTuple (Fin n₂))
    (Q₃ : IndependentOperatorTuple (Fin n₃))
    (f : OpPhysicalComparison ι₁ ι₂) (g : OpPhysicalComparison ι₂ ι₃)
    (K_gf : FullSpinGroup.Spin)
    (root₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (oldO₃_x3 : H4OriginalRootAtEndpointV1 (α := α₃'') O₃ (g.affHom.base (f.affHom.base 0)))
    {r2f : MPt → ι₂ → H3ModQ → Prop}
    (C2_f : H1SlitProjectiveCalibrationAtlasV1 (α := σ₂) (fun _ : MPt => O₂)
      (fun _ => f.affHom.base 0) r2f)
    (oldQ₁_0 : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
    (oldQ₂_0 : H4OriginalRootAtEndpointV1 (α := β₂₀) Q₂ 0)
    (oldQ₂_x2 : H4OriginalRootAtEndpointV1 (α := β₂x) Q₂ (f.affHom.base 0))
    (oldQ₃_y3 : H4OriginalRootAtEndpointV1 (α := β₃y) Q₃ (g.affHom.base 0))
    (oldQ₃_x3 : H4OriginalRootAtEndpointV1 (α := β₃x) Q₃ (g.affHom.base (f.affHom.base 0)))
    (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (ρ₃ : ℝ) (E₃ : Point → Matrix Index Index ℂ) (φ₃ ψ₃ : Point → Point)
    (L₁ : J6eFixedMarkLegData Λ O₁ Q₁) (L₃ : J6eFixedMarkLegData Λ O₃ Q₃)
    (h_CanRf : CalibratedAffineHom (Fin n₁) (Fin n₂))
    (h_CanRg : CalibratedAffineHom (Fin n₂) (Fin n₃)) : Prop :=
  let x₂ : MPt := f.affHom.base 0
  let y₃ : MPt := g.affHom.base 0
  let x₃ : MPt := g.affHom.base x₂
  let C_O₂ := opToCalibratedAffine O₂
  let O₂_gf_pb := h4ReindexPointV1 O₂ f.affHom.base
  let g_gf_pb : CalibratedAffineHom ι₂ ι₃ :=
    { g.affHom with base := fun u => g.affHom.base (f.affHom.base u) }
  ∃ (C2_gf_pb : H1SlitProjectiveCalibrationAtlasV1 (α := σ₂) (fun _ : MPt => O₂_gf_pb)
      (fun _ => (0 : MPt)) (fun _ j q => r2f x₂ j q))
    (k_gf_x3 : ℕ)
    (C3_gf_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_gf_x3) (fun _ : MPt => O₃)
      (fun _ => x₃) (fun _ k q => ((q 0, q 1), (1 : ℂ)) ∈ O₃.modDom x₃ k))
    (M_gf : h4HasSliceGluedModuleMapsV1 O₂_gf_pb O₃ g_gf_pb g.kOp g.TOp C2_gf_pb C3_gf_x3)
    (m_gf n_gf : ℕ)
    (O₁_gf : IndependentOperatorTuple (Fin m_gf))
    (O₃_gf : IndependentOperatorTuple (Fin n_gf))
    (p1_gf : Fin m_gf → ι₁) (p3_gf : Fin n_gf → ι₃) (mid_gf : Fin n_gf → ι₂)
    (c_gf : OpPhysicalComparison (Fin m_gf) (Fin n_gf)),
    let FMod_g_x3 := Classical.choose (Classical.choose_spec M_gf)
    -- Actual S2 composite c_gf = g ∘ f (with pinned kOp, TOp, FMod & rooted germ lift)
    (j6eTransportedRootAt C2_f C2_gf_pb ∧
     j6eRootSliceAnchoredTo oldO₃_x3 C3_gf_x3 ∧
     IsIndependentOperatorObjectV2 Λ O₁_gf ∧ IsIndependentOperatorObjectV2 Λ O₃_gf ∧
     IsOpFiniteRefinementV2 O₁ O₁_gf p1_gf ∧ IsOpFiniteRefinementV2 O₃ O₃_gf p3_gf ∧
     j6eIsAnchoredRefLift O₁ O₃ O₁_gf O₃_gf p1_gf p3_gf
       ρ₃ E₃ φ₃ ψ₃ (h4CompAffHom C_O₂ f.affHom g.affHom) K_gf x₃ root₁ oldO₃_x3 c_gf ∧
     j6eCompDomainGuard O₁ O₂ f.affHom O₂ O₃ g.affHom O₁_gf O₃_gf c_gf.affHom
       p1_gf mid_gf mid_gf p3_gf ∧
     (∀ a b, c_gf.kOp a b = g.kOp (mid_gf b) (p3_gf b) ∘ f.kOp (p1_gf a) (mid_gf b)) ∧
     (∀ a1 a2 b1 b2, c_gf.TOp a1 a2 b1 b2 =
       j6CompUnit (g.kOp (mid_gf b1) (p3_gf b1))
         (f.TOp (p1_gf a1) (p1_gf a2) (mid_gf b1) (mid_gf b2))
         (g.TOp (mid_gf b1) (mid_gf b2) (p3_gf b1) (p3_gf b2))) ∧
     (∀ a b, c_gf.FMod a b = FMod_g_x3 (mid_gf b) (p3_gf b) ∘ f.FMod (p1_gf a) (mid_gf b))) ∧
    let O₃_beta_pb := h4ReindexPointV1 L₃.srcObj c_gf.affHom.base
    let g_beta3_pb : CalibratedAffineHom (Fin L₃.m) (Fin L₃.n) :=
      { L₃.cTo.affHom with base := fun u => L₃.cTo.affHom.base (c_gf.affHom.base u) }
    -- Top pasted composite: L₃.cTo ∘ c_gf
    ∃ (k_top_pb k_top_x3 : ℕ)
      (C3_beta_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top_pb)
        (fun _ : MPt => L₃.srcObj) (fun _ => c_gf.affHom.base 0)
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L₃.srcObj.modDom (c_gf.affHom.base 0) j))
      (C3_beta_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top_pb)
        (fun _ : MPt => O₃_beta_pb) (fun _ => (0 : MPt))
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O₃_beta_pb.modDom 0 j))
      (C_Q3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top_x3)
        (fun _ : MPt => L₃.tgtObj) (fun _ => g_beta3_pb.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L₃.tgtObj.modDom (g_beta3_pb.base 0) b))
      (M_top : h4HasSliceGluedModuleMapsV1 O₃_beta_pb L₃.tgtObj
        g_beta3_pb L₃.cTo.kOp L₃.cTo.TOp C3_beta_pb C_Q3_x3)
      (m_top n_top : ℕ)
      (O₁_top : IndependentOperatorTuple (Fin m_top))
      (Q₃_top : IndependentOperatorTuple (Fin n_top))
      (p1_top : Fin m_top → Fin m_gf) (p3_top : Fin n_top → Fin L₃.n)
      (r_mid : Fin n_top → Fin n_gf) (mid_top : Fin n_top → Fin L₃.m)
      (c_top_gf : OpPhysicalComparison (Fin m_top) (Fin n_top))
      (k_top1 k_top2 : ℕ)
      (Cs_top_gf : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top1) (fun _ : MPt => O₁_top)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_top.modDom 0 a))
      (Ct_top_gf : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_top2) (fun _ : MPt => Q₃_top)
        (fun _ => c_top_gf.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₃_top.modDom (c_top_gf.affHom.base 0) b)),
      let FMod_beta3_x3 := Classical.choose (Classical.choose_spec M_top)
      ((∃ hgf0 : c_gf.affHom.base 0 = x₃,
          j6eRefRootSliceAnchoredTo L₃.srcRef oldO₃_x3 (hgf0 ▸ C3_beta_x3)) ∧
       j6eTransportedRootAt C3_beta_x3 C3_beta_pb ∧
       (∃ hgb0 : g_beta3_pb.base 0 = x₃,
          j6eRefRootSliceAnchoredTo L₃.tgtRef oldQ₃_x3 (hgb0 ▸ C_Q3_x3)) ∧
       IsIndependentOperatorObjectV2 Λ O₁_top ∧ IsIndependentOperatorObjectV2 Λ Q₃_top ∧
       IsOpFiniteRefinementV2 O₁_gf O₁_top p1_top ∧
       IsOpFiniteRefinementV2 L₃.tgtObj Q₃_top p3_top ∧
       IsOpFiniteRefinementV2 O₁ O₁_top (p1_gf ∘ p1_top) ∧
       IsOpFiniteRefinementV2 Q₃ Q₃_top (L₃.tgtRef ∘ p3_top) ∧
       h4HasLocalSkyModuleDataV1 L₃.srcObj x₃ ∧
       h4IsOpRefinementNear O₃ L₃.srcObj L₃.srcRef x₃ ∧
       h4HasLocalSkyModuleDataV1 L₃.tgtObj x₃ ∧
       h4IsOpRefinementNear Q₃ L₃.tgtObj L₃.tgtRef x₃ ∧
       h4HasLocalSkyModuleDataV1 Q₃_top x₃ ∧
       h4IsOpRefinementNear Q₃ Q₃_top (L₃.tgtRef ∘ p3_top) x₃ ∧
       c_top_gf.spin = K_gf ∧
       c_top_gf.affHom.base = (fun u => L₃.cTo.affHom.base (c_gf.affHom.base u)) ∧
       j6eBridgedCompDomainGuard O₁_gf O₃_gf c_gf.affHom O₃
         L₃.srcObj L₃.tgtObj L₃.cTo.affHom O₁_top Q₃_top c_top_gf.affHom
         p1_top r_mid (p3_gf ∘ r_mid) (L₃.srcRef ∘ mid_top) mid_top p3_top ∧
       (∀ a b, c_top_gf.kOp a b =
         L₃.cTo.kOp (mid_top b) (p3_top b) ∘
           O₃.phiOp (L₃.srcRef (mid_top b)) (p3_gf (r_mid b)) ∘
           c_gf.kOp (p1_top a) (r_mid b)) ∧
       (∀ a1 a2 b1 b2, c_top_gf.TOp a1 a2 b1 b2 =
         j6eBridgedCompTOp O₃ c_gf L₃.cTo
           (p1_top a1) (p1_top a2) (r_mid b1) (r_mid b2) (mid_top b1) (mid_top b2)
           (p3_top b1) (p3_top b2)
           (p3_gf (r_mid b1)) (p3_gf (r_mid b2))
           (L₃.srcRef (mid_top b1)) (L₃.srcRef (mid_top b2))) ∧
       (∀ a b, c_top_gf.FMod a b =
         FMod_beta3_x3 (mid_top b) (p3_top b) ∘
           O₃.tauMod x₃ (L₃.srcRef (mid_top b)) (p3_gf (r_mid b)) ∘
           c_gf.FMod (p1_top a) (r_mid b)) ∧
       j6eRefRootSliceAnchoredTo (p1_gf ∘ p1_top) root₁ Cs_top_gf ∧
       (∃ htgf0 : c_top_gf.affHom.base 0 = x₃,
         j6eRefRootSliceAnchoredTo (L₃.tgtRef ∘ p3_top) oldQ₃_x3 (htgf0 ▸ Ct_top_gf)) ∧
       IsRootedOpPhysicalComparisonV1 O₁_top Q₃_top ρ₃ E₃ φ₃ ψ₃
         c_top_gf Cs_top_gf Ct_top_gf) ∧
      -- Bottom pasted composite: (c_CanRg ∘ c_CanRf) ∘ L₁.cTo
      ∃ (m_f n_f m_g n_g : ℕ)
        (Q₁_f : IndependentOperatorTuple (Fin m_f))
        (Q₂_f : IndependentOperatorTuple (Fin n_f))
        (r1_f : Fin m_f → Fin L₁.n) (r2_f : Fin n_f → Fin n₂)
        (c_CanRf : OpPhysicalComparison (Fin m_f) (Fin n_f))
        (Q₂_g : IndependentOperatorTuple (Fin m_g))
        (Q₃_g : IndependentOperatorTuple (Fin n_g))
        (r2_g : Fin m_g → Fin n₂) (r3_g : Fin n_g → Fin n₃)
        (c_CanRg : OpPhysicalComparison (Fin m_g) (Fin n_g)),
        (IsIndependentOperatorObjectV2 Λ Q₁_f ∧ IsIndependentOperatorObjectV2 Λ Q₂_f ∧
         IsOpFiniteRefinementV2 L₁.tgtObj Q₁_f r1_f ∧
         IsOpFiniteRefinementV2 Q₁ Q₁_f (L₁.tgtRef ∘ r1_f) ∧
         IsOpFiniteRefinementV2 Q₂ Q₂_f r2_f ∧
         j6eIsAnchoredRefLift Q₁ Q₂ Q₁_f Q₂_f (L₁.tgtRef ∘ r1_f) r2_f
           ρ₂ E₂ φ₂ ψ₂ h_CanRf f.spin x₂ oldQ₁_0 oldQ₂_x2 c_CanRf ∧
         IsIndependentOperatorObjectV2 Λ Q₂_g ∧ IsIndependentOperatorObjectV2 Λ Q₃_g ∧
         IsOpFiniteRefinementV2 Q₂ Q₂_g r2_g ∧
         IsOpFiniteRefinementV2 Q₃ Q₃_g r3_g ∧
         j6eIsAnchoredRefLift Q₂ Q₃ Q₂_g Q₃_g r2_g r3_g
           ρ₃ E₃ φ₃ ψ₃ h_CanRg g.spin y₃ oldQ₂_0 oldQ₃_y3 c_CanRg ∧
         h4HasLocalSkyModuleDataV1 Q₂_g x₂ ∧
         h4IsOpRefinementNear Q₂ Q₂_g r2_g x₂ ∧
         h4HasLocalSkyModuleDataV1 Q₃_g x₃ ∧
         h4IsOpRefinementNear Q₃ Q₃_g r3_g x₃) ∧
        let Q₂_g_pb := h4ReindexPointV1 Q₂_g c_CanRf.affHom.base
        let g_can_pb : CalibratedAffineHom (Fin m_g) (Fin n_g) :=
          { c_CanRg.affHom with base := fun u => c_CanRg.affHom.base (c_CanRf.affHom.base u) }
        ∃ (k_cg_pb k_cg_x3 : ℕ)
          (C_cg_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_cg_pb)
            (fun _ : MPt => Q₂_g) (fun _ => c_CanRf.affHom.base 0)
            (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_g.modDom (c_CanRf.affHom.base 0) j))
          (C_cg_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_cg_pb)
            (fun _ : MPt => Q₂_g_pb) (fun _ => (0 : MPt))
            (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂_g_pb.modDom 0 j))
          (C_cg_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_cg_x3)
            (fun _ : MPt => Q₃_g) (fun _ => g_can_pb.base 0)
            (fun _ k q => ((q 0, q 1), (1 : ℂ)) ∈ Q₃_g.modDom (g_can_pb.base 0) k))
          (M_can_g : h4HasSliceGluedModuleMapsV1 Q₂_g_pb Q₃_g g_can_pb
            c_CanRg.kOp c_CanRg.TOp C_cg_pb C_cg_x3)
          (m_cgf n_cgf : ℕ)
          (Q₁_cgf : IndependentOperatorTuple (Fin m_cgf))
          (Q₃_cgf : IndependentOperatorTuple (Fin n_cgf))
          (p1_cgf : Fin m_cgf → Fin m_f) (p3_cgf : Fin n_cgf → Fin n_g)
          (mid_f : Fin n_cgf → Fin n_f) (mid_g : Fin n_cgf → Fin m_g)
          (c_CanRgf_comp : OpPhysicalComparison (Fin m_cgf) (Fin n_cgf))
          (k_cgf1 k_cgf2 : ℕ)
          (Cs_cgf : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_cgf1) (fun _ : MPt => Q₁_cgf)
            (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁_cgf.modDom 0 a))
          (Ct_cgf : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_cgf2) (fun _ : MPt => Q₃_cgf)
            (fun _ => c_CanRgf_comp.affHom.base 0)
            (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₃_cgf.modDom (c_CanRgf_comp.affHom.base 0) b))
          (m_bot n_bot : ℕ)
          (O₁_bot : IndependentOperatorTuple (Fin m_bot))
          (Q₃_bot : IndependentOperatorTuple (Fin n_bot))
          (p1_bot : Fin m_bot → Fin L₁.m)
          (p3_bot : Fin n_bot → Fin n_cgf) (mid_bot : Fin n_bot → Fin m_cgf)
          (c_bot_gf : OpPhysicalComparison (Fin m_bot) (Fin n_bot))
          (k_bot1 k_bot2 : ℕ)
          (Cs_bot_gf : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_bot1) (fun _ : MPt => O₁_bot)
            (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_bot.modDom 0 a))
          (Ct_bot_gf : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_bot2) (fun _ : MPt => Q₃_bot)
            (fun _ => c_bot_gf.affHom.base 0)
            (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₃_bot.modDom (c_bot_gf.affHom.base 0) b)),
          let FMod_can_g := Classical.choose (Classical.choose_spec M_can_g)
          ((∃ hrf0 : c_CanRf.affHom.base 0 = x₂,
              j6eRefRootSliceAnchoredTo r2_g oldQ₂_x2 (hrf0 ▸ C_cg_x2)) ∧
           j6eTransportedRootAt C_cg_x2 C_cg_pb ∧
           (∃ hcg0 : g_can_pb.base 0 = x₃,
              j6eRefRootSliceAnchoredTo r3_g oldQ₃_x3 (hcg0 ▸ C_cg_x3)) ∧
           IsIndependentOperatorObjectV2 Λ Q₁_cgf ∧ IsIndependentOperatorObjectV2 Λ Q₃_cgf ∧
           IsOpFiniteRefinementV2 Q₁_f Q₁_cgf p1_cgf ∧
           IsOpFiniteRefinementV2 Q₃_g Q₃_cgf p3_cgf ∧
           IsOpFiniteRefinementV2 Q₁ Q₁_cgf ((L₁.tgtRef ∘ r1_f) ∘ p1_cgf) ∧
           IsOpFiniteRefinementV2 Q₃ Q₃_cgf (r3_g ∘ p3_cgf) ∧
           h4HasLocalSkyModuleDataV1 Q₃_cgf x₃ ∧
           h4IsOpRefinementNear Q₃ Q₃_cgf (r3_g ∘ p3_cgf) x₃ ∧
           c_CanRgf_comp.spin = K_gf ∧
           c_CanRgf_comp.affHom.base = (fun u => c_CanRg.affHom.base (c_CanRf.affHom.base u)) ∧
           j6eBridgedCompDomainGuard Q₁_f Q₂_f c_CanRf.affHom Q₂
             Q₂_g Q₃_g c_CanRg.affHom Q₁_cgf Q₃_cgf c_CanRgf_comp.affHom
             p1_cgf mid_f (r2_f ∘ mid_f) (r2_g ∘ mid_g) mid_g p3_cgf ∧
           (∀ a b, c_CanRgf_comp.kOp a b =
             c_CanRg.kOp (mid_g b) (p3_cgf b) ∘
               Q₂.phiOp (r2_g (mid_g b)) (r2_f (mid_f b)) ∘
               c_CanRf.kOp (p1_cgf a) (mid_f b)) ∧
           (∀ a1 a2 b1 b2, c_CanRgf_comp.TOp a1 a2 b1 b2 =
             j6eBridgedCompTOp Q₂ c_CanRf c_CanRg
               (p1_cgf a1) (p1_cgf a2) (mid_f b1) (mid_f b2) (mid_g b1) (mid_g b2)
               (p3_cgf b1) (p3_cgf b2)
               (r2_f (mid_f b1)) (r2_f (mid_f b2))
               (r2_g (mid_g b1)) (r2_g (mid_g b2))) ∧
           (∀ a b, c_CanRgf_comp.FMod a b =
             FMod_can_g (mid_g b) (p3_cgf b) ∘
               Q₂.tauMod x₂ (r2_g (mid_g b)) (r2_f (mid_f b)) ∘
               c_CanRf.FMod (p1_cgf a) (mid_f b)) ∧
           j6eRefRootSliceAnchoredTo ((L₁.tgtRef ∘ r1_f) ∘ p1_cgf) oldQ₁_0 Cs_cgf ∧
           (∃ hcgf0 : c_CanRgf_comp.affHom.base 0 = x₃,
             j6eRefRootSliceAnchoredTo (r3_g ∘ p3_cgf) oldQ₃_x3 (hcgf0 ▸ Ct_cgf)) ∧
           IsRootedOpPhysicalComparisonV1 Q₁_cgf Q₃_cgf ρ₃ E₃ φ₃ ψ₃
             c_CanRgf_comp Cs_cgf Ct_cgf) ∧
          (IsIndependentOperatorObjectV2 Λ O₁_bot ∧ IsIndependentOperatorObjectV2 Λ Q₃_bot ∧
           IsOpFiniteRefinementV2 L₁.srcObj O₁_bot p1_bot ∧
           IsOpFiniteRefinementV2 Q₃_cgf Q₃_bot p3_bot ∧
           IsOpFiniteRefinementV2 O₁ O₁_bot (L₁.srcRef ∘ p1_bot) ∧
           IsOpFiniteRefinementV2 Q₃ Q₃_bot ((r3_g ∘ p3_cgf) ∘ p3_bot) ∧
           h4HasLocalSkyModuleDataV1 Q₃_bot x₃ ∧
           h4IsOpRefinementNear Q₃ Q₃_bot ((r3_g ∘ p3_cgf) ∘ p3_bot) x₃ ∧
           c_bot_gf.spin = K_gf ∧
           c_bot_gf.affHom.base =
             (fun u => c_CanRgf_comp.affHom.base (L₁.cTo.affHom.base u)) ∧
           j6eCompDomainGuard L₁.srcObj L₁.tgtObj L₁.cTo.affHom
             Q₁_cgf Q₃_cgf c_CanRgf_comp.affHom O₁_bot Q₃_bot c_bot_gf.affHom
             p1_bot ((r1_f ∘ p1_cgf) ∘ mid_bot) mid_bot p3_bot ∧
           (∀ a b, c_bot_gf.kOp a b =
             c_CanRgf_comp.kOp (mid_bot b) (p3_bot b) ∘
               L₁.cTo.kOp (p1_bot a) (r1_f (p1_cgf (mid_bot b)))) ∧
           (∀ a1 a2 b1 b2, c_bot_gf.TOp a1 a2 b1 b2 =
             j6CompUnit (c_CanRgf_comp.kOp (mid_bot b1) (p3_bot b1))
               (L₁.cTo.TOp (p1_bot a1) (p1_bot a2)
                 (r1_f (p1_cgf (mid_bot b1))) (r1_f (p1_cgf (mid_bot b2))))
               (c_CanRgf_comp.TOp (mid_bot b1) (mid_bot b2)
                 (p3_bot b1) (p3_bot b2))) ∧
           (∀ a b, c_bot_gf.FMod a b =
             c_CanRgf_comp.FMod (mid_bot b) (p3_bot b) ∘
               L₁.cTo.FMod (p1_bot a) (r1_f (p1_cgf (mid_bot b)))) ∧
           j6eRefRootSliceAnchoredTo (L₁.srcRef ∘ p1_bot) root₁ Cs_bot_gf ∧
           (∃ hbgf0 : c_bot_gf.affHom.base 0 = x₃,
             j6eRefRootSliceAnchoredTo ((r3_g ∘ p3_cgf) ∘ p3_bot) oldQ₃_x3 (hbgf0 ▸ Ct_bot_gf)) ∧
           IsRootedOpPhysicalComparisonV1 O₁_bot Q₃_bot ρ₃ E₃ φ₃ ψ₃
             c_bot_gf Cs_bot_gf Ct_bot_gf) ∧
          -- Common finite refinement equating top and bottom pasted composites
          ∃ (mC nC : ℕ)
            (O₁_C : IndependentOperatorTuple (Fin mC))
            (Q₃_C : IndependentOperatorTuple (Fin nC))
            (q1_top : Fin mC → Fin m_top) (q3_top : Fin nC → Fin n_top)
            (q1_bot : Fin mC → Fin m_bot) (q3_bot : Fin nC → Fin n_bot)
            (c_top_C c_bot_C : OpPhysicalComparison (Fin mC) (Fin nC))
            (kC1 kC3 : ℕ)
            (Cs_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kC1) (fun _ : MPt => O₁_C)
              (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_C.modDom 0 a))
            (Ct_C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin kC3) (fun _ : MPt => Q₃_C)
              (fun _ => x₃) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₃_C.modDom x₃ b))
            (hTopC0 : c_top_C.affHom.base 0 = x₃) (hBotC0 : c_bot_C.affHom.base 0 = x₃),
            IsIndependentOperatorObjectV2 Λ O₁_C ∧ IsIndependentOperatorObjectV2 Λ Q₃_C ∧
            IsOpFiniteRefinementV2 O₁_top O₁_C q1_top ∧
            IsOpFiniteRefinementV2 Q₃_top Q₃_C q3_top ∧
            IsOpFiniteRefinementV2 O₁ O₁_C ((p1_gf ∘ p1_top) ∘ q1_top) ∧
            IsOpFiniteRefinementV2 Q₃ Q₃_C ((L₃.tgtRef ∘ p3_top) ∘ q3_top) ∧
            h4HasLocalSkyModuleDataV1 Q₃_C x₃ ∧
            h4IsOpRefinementNear Q₃ Q₃_C ((L₃.tgtRef ∘ p3_top) ∘ q3_top) x₃ ∧
            c_top_C.spin = K_gf ∧ c_bot_C.spin = K_gf ∧
            c_top_C.affHom.base = c_top_gf.affHom.base ∧
            c_bot_C.affHom.base = c_bot_gf.affHom.base ∧
            (∀ a b, opCompDtgt O₁_C Q₃_C c_top_C.affHom a b ⊆
              opCompDtgt O₁_top Q₃_top c_top_gf.affHom (q1_top a) (q3_top b)) ∧
            (∀ a b, c_top_C.kOp a b = c_top_gf.kOp (q1_top a) (q3_top b)) ∧
            (∀ a1 a2 b1 b2, c_top_C.TOp a1 a2 b1 b2 =
              c_top_gf.TOp (q1_top a1) (q1_top a2) (q3_top b1) (q3_top b2)) ∧
            (∀ a b, c_top_C.FMod a b = c_top_gf.FMod (q1_top a) (q3_top b)) ∧
            j6eChartChangeDomainGuard O₁ Q₃ O₁_bot Q₃_bot c_bot_gf.affHom
              O₁_C Q₃_C c_bot_C.affHom
              ((p1_gf ∘ p1_top) ∘ q1_top) ((L₁.srcRef ∘ p1_bot) ∘ q1_bot)
              ((L₃.tgtRef ∘ p3_top) ∘ q3_top) (((r3_g ∘ p3_cgf) ∘ p3_bot) ∘ q3_bot)
              q1_bot q3_bot ∧
            (∀ a b, c_bot_C.kOp a b =
              Q₃.phiOp (L₃.tgtRef (p3_top (q3_top b)))
                  (r3_g (p3_cgf (p3_bot (q3_bot b)))) ∘
                c_bot_gf.kOp (q1_bot a) (q3_bot b) ∘
                O₁.phiOp (L₁.srcRef (p1_bot (q1_bot a)))
                  (p1_gf (p1_top (q1_top a)))) ∧
            (∀ a1 a2 b1 b2, c_bot_C.TOp a1 a2 b1 b2 =
              j6eChartChangeTOp O₁ Q₃ c_bot_gf
                (p1_gf (p1_top (q1_top a1))) (p1_gf (p1_top (q1_top a2)))
                (L₁.srcRef (p1_bot (q1_bot a1))) (L₁.srcRef (p1_bot (q1_bot a2)))
                (L₃.tgtRef (p3_top (q3_top b1))) (L₃.tgtRef (p3_top (q3_top b2)))
                (r3_g (p3_cgf (p3_bot (q3_bot b1)))) (r3_g (p3_cgf (p3_bot (q3_bot b2))))
                (q1_bot a1) (q1_bot a2) (q3_bot b1) (q3_bot b2)) ∧
            (∀ a b, c_bot_C.FMod a b =
              Q₃.tauMod x₃ (L₃.tgtRef (p3_top (q3_top b)))
                  (r3_g (p3_cgf (p3_bot (q3_bot b)))) ∘
                c_bot_gf.FMod (q1_bot a) (q3_bot b) ∘
                O₁.tauMod 0 (L₁.srcRef (p1_bot (q1_bot a)))
                  (p1_gf (p1_top (q1_top a)))) ∧
            j6eRefRootSliceAnchoredTo ((p1_gf ∘ p1_top) ∘ q1_top) root₁ Cs_C ∧
            j6eRefRootSliceAnchoredTo ((L₃.tgtRef ∘ p3_top) ∘ q3_top) oldQ₃_x3 Ct_C ∧
            IsRootedOpPhysicalComparisonV1 O₁_C Q₃_C ρ₃ E₃ φ₃ ψ₃
              c_top_C Cs_C (hTopC0.symm ▸ Ct_C) ∧
            IsRootedOpPhysicalComparisonV1 O₁_C Q₃_C ρ₃ E₃ φ₃ ψ₃
              c_bot_C Cs_C (hBotC0.symm ▸ Ct_C) ∧
            j6eUniqueCompIsoWithShadow O₁_C Q₃_C c_top_C c_bot_C ∧
            (∀ c_cen : OpPhysicalComparison (Fin mC) (Fin nC),
              c_cen.spin = FullSpinGroup.central * K_gf →
              ¬ OpPhysicalHomEquivV2 O₁_C Q₃_C c_top_C c_cen ∧
              ¬ OpPhysicalHomEquivV2 O₁_C Q₃_C c_bot_C c_cen)

/-- Off-origin moving curved flag, optical pencil, and infinity-pair covariance under `B i w`
(`T_j_6d` Part 3 / `T_9_12` `OffOriginMovingFlagPencilCov`, valid for all `Λ : ℂ` incl. `0`). -/
def J6eOffOriginMovingFlagPencilCov (Λ : ℂ) {ι κ : Type}
    (g₁ g₂ : MetricField)
    (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (comp : OpPhysicalComparison ι κ) : Prop :=
  ∃ (F₁ : Point → Matrix Index Index ℂ) (γ₁ : Point → Point → ℂ → Point)
    (ρ₁ r₁ K₁ T₁ : ℝ) (P_LT₁ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (F₂ : Point → Matrix Index Index ℂ) (γ₂ : Point → Point → ℂ → Point)
    (ρ₂ r₂ K₂ T₂ : ℝ) (P_LT₂ : Point → Point → ℂ → Matrix (Fin 4) (Fin 4) ℂ)
    (U₁' : (Bool × Bool) × (Bool × Bool) → Set (Fin 5 → ℂ))
    (f_ray : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (B : (Bool × Bool) × (Bool × Bool) → (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    (r_Q : ℝ) (S_Φ S_Q₂ : Point → FullSpinGroup.Spin),
    let e : Bool × Bool ≃ Bool × Bool := Equiv.refl (Bool × Bool)
    let φ₁ := hitTransition F₁ γ₁ T₁ r₁ e
    let U₁ := fun i => canonChart r₁ (e i)
    let O_hit₁ := fun i j => hitOverlap F₁ γ₁ T₁ r₁ (e i) (e j)
    let T_LT₁ := j2RayLTTransition (fun _ => 1) F₁ γ₁ P_LT₁ T₁ e φ₁
    let φ₂_hit := hitTransition F₂ γ₂ T₂ r₂ e
    let U₂ := fun i => canonChart r₂ (e i)
    let O_hit₂ := fun i j => hitOverlap F₂ γ₂ T₂ r₂ (e i) (e j)
    let T_LT₂ := j2RayLTTransition (fun _ => 1) F₂ γ₂ P_LT₂ T₂ e φ₂_hit
    let φ₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
        (Fin 5 → ℂ) → (Fin 5 → ℂ) := fun i j w => φ₁ i.1 j.1 w
    let O_hit₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
        Set (Fin 5 → ℂ) := fun i j =>
      {w | w ∈ U₁' i ∧ w ∈ O_hit₁ i.1 j.1 ∧ φ₁ i.1 j.1 w ∈ U₁' j}
    let T_LT₁' : ((Bool × Bool) × (Bool × Bool)) → ((Bool × Bool) × (Bool × Bool)) →
        (Fin 5 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun i j w => T_LT₁ i.1 j.1 w
    IsHitFlowData g₁ F₁ γ₁ ρ₁ r₁ K₁ T₁ ∧ IsRadialFrameOn g₁ ρ₁ F₁ ∧ IsHitTransition F₁ γ₁ T₁ r₁ e φ₁ ∧
    (∀ x k : Point, ‖x‖ < r₁ → ‖k‖ < K₁ →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₁)
        (fun t => j6EinsteinLTConn Λ g₁ F₁ (γ₁ x k t) (deriv (γ₁ x k) t)) (fun t => P_LT₁ x k t)) ∧
    J2IsDescendedLTBundleCocycle U₁ O_hit₁ φ₁ T_LT₁ ∧
    IsHitFlowData g₂ F₂ γ₂ ρ₂ r₂ K₂ T₂ ∧ IsRadialFrameOn g₂ ρ₂ F₂ ∧ IsHitTransition F₂ γ₂ T₂ r₂ e φ₂_hit ∧
    (∀ x k : Point, ‖x‖ < r₂ → ‖k‖ < K₂ →
      J2IsRayMatrixODEOn (Metric.ball (0 : ℂ) T₂)
        (fun t => j6EinsteinLTConn Λ g₂ F₂ (γ₂ x k t) (deriv (γ₂ x k) t)) (fun t => P_LT₂ x k t)) ∧
    J2IsDescendedLTBundleCocycle U₂ O_hit₂ φ₂_hit T_LT₂ ∧
    0 < r_Q ∧ r_Q ≤ r₂ / 5 ∧ ‖comp.affHom.base 0‖ < r_Q ∧ S_Q₂ 0 = 1 ∧
    (∀ a b : Fin 2, DifferentiableOn ℂ (fun y => (S_Q₂ y).1.val a b) (Metric.ball (0 : Point) r_Q) ∧
      DifferentiableOn ℂ (fun y => (S_Q₂ y).2.val a b) (Metric.ball (0 : Point) r_Q)) ∧
    (∀ y : Point, ‖y‖ < r_Q → φ₂ (ψ₂ y) = y ∧
      FullSpinGroup.vectorMatrix (S_Q₂ y) =
        (F₂ y)⁻¹ * (ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ y) * E₂ (ψ₂ y))) ∧
    S_Φ 0 = S_Q₂ (comp.affHom.base 0) * comp.spin ∧
    (i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)))⁻¹ * i3FullSpinMatrix (S_Φ 0) =
      j3InducedLTMatrix comp ∧
    (∀ a b : Fin 2, DifferentiableOn ℂ (fun y => (S_Φ y).1.val a b) (Metric.ball (0 : Point) r₁) ∧
      DifferentiableOn ℂ (fun y => (S_Φ y).2.val a b) (Metric.ball (0 : Point) r₁)) ∧
    (∀ y : Point, ‖y‖ < r₁ → ‖comp.affHom.base y‖ < r₂ / 5 ∧
      FullSpinGroup.vectorMatrix (S_Φ y) =
        (F₂ (comp.affHom.base y))⁻¹ * ActualNonlinearMetricPullback.jacobian comp.affHom.base y * F₁ y) ∧
    (∀ i, IsOpen (U₁' i) ∧ U₁' i ⊆ U₁ i.1 ∧
      DifferentiableOn ℂ (f_ray i) (U₁' i) ∧ Set.MapsTo (f_ray i) (U₁' i) (U₂ i.2)) ∧
    (∀ (c₁ : Bool × Bool) (z : ℂ × ℂ), ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
      ∃ c₂ : Bool × Bool, (![0, 0, 0, z.1, z.2] : Fin 5 → ℂ) ∈ U₁' (c₁, c₂)) ∧
    (∀ i j, ∀ w ∈ O_hit₁' i j,
      f_ray i w ∈ O_hit₂ i.2 j.2 ∧ f_ray j (φ₁' i j w) = φ₂_hit i.2 j.2 (f_ray i w)) ∧
    J6MovingBundleComparison U₁' O_hit₁' φ₁' T_LT₁' T_LT₂ Prod.snd f_ray B ∧
    ∀ i, ∀ w ∈ U₁' i,
      let y₁ := hitBase i.1 w; let k₁ := canonDir F₁ i.1 w; let w₂ := f_ray i w
      let κ₁ := p1Spinor i.1.1 (w 3); let π₁ := p1Spinor i.1.2 (w 4)
      let κ₂ := p1Spinor i.2.1 (w₂ 3); let π₂ := p1Spinor i.2.2 (w₂ 4)
      let μ₁ := i3SolderMat (nullDir i.1 (hitDir w)); let μ₂ := i3SolderMat (nullDir i.2 (hitDir w₂))
      ∃ (k₂ : Point) (lam s τ : ℂ), lam ≠ 0 ∧ s ≠ 0 ∧ ‖k₂‖ < K₂ ∧ ‖τ‖ < T₂ ∧
        (ActualNonlinearMetricPullback.jacobian comp.affHom.base y₁).mulVec k₁ = lam • k₂ ∧
        (∀ t : ℂ, ‖t‖ < T₁ → ‖lam * t‖ < T₂ ∧
          comp.affHom.base (γ₁ y₁ k₁ t) = γ₂ (comp.affHom.base y₁) k₂ (lam * t)) ∧
        canonHitAt F₂ γ₂ T₂ (comp.affHom.base y₁) k₂ i.2 w₂ s τ ∧
        B i w = P_LT₂ (comp.affHom.base y₁) k₂ τ * i3FullSpinMatrix (S_Φ y₁) ∧
        (y₁ = 0 →
          B i w = P_LT₂ (comp.affHom.base 0) k₂ τ *
            i3FullSpinMatrix (S_Q₂ (comp.affHom.base 0)) * j3InducedLTMatrix comp ∧
          (comp.affHom.base 0 = 0 → τ = 0 ∧ B i w = j3InducedLTMatrix comp)) ∧
        (B i w).det = 1 ∧
        (∃ α β : ℂ, α ≠ 0 ∧ β ≠ 0 ∧ α * β = lam * s ∧
          (B i w).mulVec (j2FlagVec π₁) = β • j2FlagVec π₂ ∧
          Matrix.vecMul (j2FlagCovec κ₁) (B i w)⁻¹ = α • j2FlagCovec κ₂) ∧
        (Matrix.toLin' (B i w) '' (j2FlagLine π₁ : Set (Fin 4 → ℂ)) =
          (j2FlagLine π₂ : Set (Fin 4 → ℂ))) ∧
        (Matrix.toLin' (B i w) '' (j2FlagHyperplane κ₁ : Set (Fin 4 → ℂ)) =
          (j2FlagHyperplane κ₂ : Set (Fin 4 → ℂ))) ∧
        (∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
          Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
            j6TransportedPencilPlane (P_LT₂ (comp.affHom.base y₁) k₂ τ)
              (i3SolderMat ((F₂ (comp.affHom.base y₁))⁻¹.mulVec k₂)) a (lam * b) ∧
          Module.finrank ℂ (Submodule.map (Matrix.toLin' (B i w))
            (j6TransportedPencilPlane 1 μ₁ a b)) = 2 ∧
          j2FlagLine π₂ ≤ Submodule.map (Matrix.toLin' (B i w))
            (j6TransportedPencilPlane 1 μ₁ a b) ∧
          Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) ≤
            j2FlagHyperplane κ₂ ∧
          ∃ a' b' : ℂ, (a' ≠ 0 ∨ b' ≠ 0) ∧
            Submodule.map (Matrix.toLin' (B i w)) (j6TransportedPencilPlane 1 μ₁ a b) =
              j6TransportedPencilPlane 1 μ₂ a' b') ∧
        j3PullbackTwoForm (B i w) (i3InfinityCov (Λ / 6)) = i3InfinityCov (Λ / 6) ∧
        j3PushforwardContraTwoForm (B i w) (i3InfinityContra (Λ / 6)) = i3InfinityContra (Λ / 6)

end ProjectiveTwistorEinsteinGerms.Cards

end
