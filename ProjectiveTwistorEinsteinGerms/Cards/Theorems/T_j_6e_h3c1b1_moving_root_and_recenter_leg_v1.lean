module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

/-!
# S4 Helper H3c1b1: Moving Root Promotion, Direct Recentered Leg Gluing, and Source-Refined
Recentered Leg Gluing + S2 Composition (`T_j_6e_h3c1b1_moving_root_and_recenter_leg_v1`)

Pure statement helper card (zero `T_*`, `C_*`, or `S_*` imports; imports ONLY
`D_j_6e_shared_beta_v1`; single public proposition; `set_option autoImplicit false`;
zero division by `Λ`) providing three reusable moving-basepoint leg-recentering primitives
for `h3c` (`J6eTransportSquare` / Clause 1b) and `h3d` (`J6ePastedCompositeSquare` / Clause 3a):

1. **Moving-basepoint `H4OriginalRootAtEndpointV1` builder on a finite refinement at any `x`**:
   given `old : H4OriginalRootAtEndpointV1 O x` and a finite refinement `O'` of `O` near `x`,
   builds a `Fin`-indexed anchored root slice `N` on `O'` at `x` together with its promoted
   `old' : H4OriginalRootAtEndpointV1 O' x`.
2. **Direct recentered leg gluing (`h4ReindexPointV1 L.srcObj F → L.tgtObj`)**:
   for any valid `L : J6eFixedMarkLegData Λ O₁ O₂` (with `h.base = id`) and moving neighborhood
   `(W_L, hF_L)` from `h3c1a.2`, given analytic `F` with `F 0 ∈ W_L` and normal-chart derivative
   data `(ρ, E, φ, ψ, K)`, constructs `(C_x, C_pb, C_tgt, M_top)` and the recentered
   `IsRootedOpPhysicalComparisonV1` with `FMod := Classical.choose (Classical.choose_spec M_top)`.
3. **Source-refined recentered leg gluing + S2 Clause 2b composition (`L.cTo ∘ c₁`)**:
   builds the entire top path of `J6eTransportSquare`: basepoint-independent `h_from_r2`,
   restricted `h_tau2_r` (with `CalibratedAffineComparisonGermEq` to `h4CompAffHom ... h_from_r2 L.cTo.affHom`),
   glued `M_tr`, and S2-composed `c_tr_top` with exact `j6eCompDomainGuard`, `kOp`, `TOp`, `FMod`,
   anchored `Fin`-indexed roots, `CalibratedAffinePhysicalArrowGermEq`, and full
   `IsRootedOpPhysicalComparisonV1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- S4 Helper H3c1b: moving endpoint original-root promotion, direct recentered leg gluing,
and source-refined recentered leg gluing + S2 Clause 2b composition across all `Λ : ℂ`. -/
def T_j_6e_h3c1b1_moving_root_and_recenter_leg_v1 : Prop :=
  -- (1) Moving-basepoint Fin-indexed anchored root slice + promoted H4OriginalRootAtEndpointV1 at any x.
  (∀ {Λ : ℂ} {ι α₀ : Type} [Fintype α₀] {m : ℕ}
      (O : IndependentOperatorTuple ι) (O' : IndependentOperatorTuple (Fin m))
      (ref : Fin m → ι) (x : MPt)
      (old : H4OriginalRootAtEndpointV1 (α := α₀) O x),
      IsIndependentOperatorObjectV2 Λ O →
      IsIndependentOperatorObjectV2 Λ O' →
      IsOpFiniteRefinementV2 O O' ref →
      h4HasLocalSkyModuleDataV1 O x →
      h4HasLocalSkyModuleDataV1 O' x →
      h4IsOpRefinementNear O O' ref x →
      ∃ (k : ℕ)
        (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ => O') (fun _ => x)
          (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a))
        (old' : H4OriginalRootAtEndpointV1 (α := Fin k) O' x),
        old'.keep = (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x a) ∧
        HEq old'.atlas N ∧
        j6eRefRootSliceAnchoredTo ref old N ∧
        h4RootSliceStandardAtV1 N ∧
        N.flat x ((false, false), false) f1CalibratedConePt = O'.coneFrame x) ∧
  -- (2) Direct recentered leg gluing on `h4ReindexPointV1 L.srcObj F → L.tgtObj`.
  (∀ {Λ : ℂ} {ι₁ ι₂ α₀ β₀ α₁ β₁ : Type}
      [Fintype α₀] [Fintype β₀] [Fintype α₁] [Fintype β₁]
      {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
      {h : CalibratedAffineHom ι₁ ι₂} {g : CalibratedAffineHom ι₂ ι₁}
      {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0}
      {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂ 0}
      (L : J6eFixedMarkLegData Λ O₁ O₂)
      (W_L : Set MPt) (hF_L : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (F : MPt → MPt)
      (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
      (K : FullSpinGroup.Spin)
      (old₁_x : H4OriginalRootAtEndpointV1 (α := α₁) O₁ (F 0))
      (old₂_x : H4OriginalRootAtEndpointV1 (α := β₁) O₂ (F 0)),
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      h.base = id →
      IsValidJ6eFixedMarkLegData Λ O₁ O₂ h g oldS oldT L →
      IsOpen W_L → (0 : MPt) ∈ W_L →
      (∀ x ∈ W_L,
        h4HasLocalSkyModuleDataV1 L.srcObj x ∧
        h4IsOpRefinementNear O₁ L.srcObj L.srcRef x ∧
        h4HasLocalSkyModuleDataV1 L.tgtObj x ∧
        h4IsOpRefinementNear O₂ L.tgtObj L.tgtRef x ∧
        h4MovingAffineClockAtV1 L.tgtObj x ∧
        h4c2c_chartsCoverSky L.srcObj x id L.cTo.affHom.Vsrc ∧
        IsAtlasNbhd L.srcObj.UY L.srcObj.OY L.srcObj.phiY L.cTo.affHom.Vsrc
          {p | ∃ a b z, p = L.srcObj.Q x a b z} ∧
        h4c2c_chartsCoverSky L.tgtObj x id L.cTo.affHom.Vtgt ∧
        IsAtlasNbhd L.tgtObj.UY L.tgtObj.OY L.tgtObj.phiY L.cTo.affHom.Vtgt
          {p | ∃ a b z, p = L.tgtObj.Q x a b z} ∧
        h4c2c_affineSkyMapAt (opToCalibratedAffine L.srcObj)
          (opToCalibratedAffine L.tgtObj) L.cTo.affHom x ∧
        L.srcObj.coneFrame x ≠ 0 ∧ L.tgtObj.coneFrame x ≠ 0 ∧
        f1IsConeLocalSystemIso (L.tgtObj.coneLocSys x) (L.srcObj.coneLocSys x) (hF_L x) ∧
        hF_L x ((false, false), false) f1CalibratedConePt * L.srcObj.coneFrame x =
          L.tgtObj.coneFrame x) →
      h4HasLocalSkyModuleDataV1 O₁ (F 0) →
      h4HasLocalSkyModuleDataV1 O₂ (F 0) →
      AnalyticAt ℂ F 0 → F 0 ∈ W_L →
      IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 L.srcObj F) →
      h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 L.srcObj F) 0 →
      ψ (F 0) ∈ Metric.ball (0 : Point) ρ →
      φ (ψ (F 0)) = F 0 →
      HasFDerivAt F
        (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ (ψ (F 0)) * E (ψ (F 0))) *
          FullSpinGroup.vectorMatrix K)).toContinuousLinearMap 0 →
      let O_pb := h4ReindexPointV1 L.srcObj F
      let g_pb : CalibratedAffineHom (Fin L.m) (Fin L.n) :=
        { L.cTo.affHom with base := fun u => L.cTo.affHom.base (F u) }
      ∃ (k_pb k_tgt : ℕ)
        (C_x : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ => L.srcObj)
          (fun _ => F 0) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ L.srcObj.modDom (F 0) j))
        (C_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_pb) (fun _ => O_pb)
          (fun _ => (0 : MPt)) (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O_pb.modDom 0 j))
        (C_tgt : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tgt) (fun _ => L.tgtObj)
          (fun _ => g_pb.base 0) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ L.tgtObj.modDom (g_pb.base 0) b))
        (_M_top : h4HasSliceGluedModuleMapsV1 O_pb L.tgtObj g_pb L.cTo.kOp L.cTo.TOp C_pb C_tgt),
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O_pb)
          (opToCalibratedAffine L.tgtObj) ρ E φ ψ g_pb K ∧
        j6eRefRootSliceAnchoredTo L.srcRef old₁_x C_x ∧
        h4RootSliceStandardAtV1 C_x ∧
        C_x.flat (F 0) ((false, false), false) f1CalibratedConePt = L.srcObj.coneFrame (F 0) ∧
        j6eTransportedRootAt C_x C_pb ∧
        h4RootSliceStandardAtV1 C_pb ∧
        C_pb.flat 0 ((false, false), false) f1CalibratedConePt = O_pb.coneFrame 0 ∧
        (∃ hgb0 : g_pb.base 0 = F 0,
          j6eRefRootSliceAnchoredTo L.tgtRef old₂_x (hgb0 ▸ C_tgt)) ∧
        h4RootSliceStandardAtV1 C_tgt ∧
        C_tgt.flat (g_pb.base 0) ((false, false), false) f1CalibratedConePt =
          L.tgtObj.coneFrame (g_pb.base 0)) ∧
  -- (3) Basepoint-independent h_from_r2 and source-refined h_tau2_r with germ eq.
  ((∀ {Λ : ℂ} {m k : ℕ}
      {O_s : IndependentOperatorTuple (Fin m)} {Q' : IndependentOperatorTuple (Fin k)}
      {r2 : Fin k → Fin m},
      IsIndependentOperatorObjectV2 Λ O_s → IsIndependentOperatorObjectV2 Λ Q' →
      IsOpFiniteRefinementV2 O_s Q' r2 →
      (∀ u1 u2 y, y ∈ O_s.OY (r2 u1) (r2 u2) → y ∈ Q'.UY u1 →
        O_s.phiY (r2 u1) (r2 u2) y ∈ Q'.UY u2 → y ∈ Q'.OY u1 u2) →
      ∃ h_from_r2 : CalibratedAffineHom (Fin k) (Fin m),
        h_from_r2.base = id ∧ h_from_r2.Vsrc = Q'.UY ∧ h_from_r2.f = (fun p => (r2 p.1, p.2)) ∧
        (∀ u j y, h_from_r2.unit u j y = O_s.cY (r2 u) j y) ∧
        (∀ u j y, h_from_r2.shift u j y = O_s.u1Shift (r2 u) j y) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine Q') (opToCalibratedAffine O_s) h_from_r2) ∧
   (∀ {Λ : ℂ} {m n k : ℕ}
      {O_s : IndependentOperatorTuple (Fin m)} {O_t : IndependentOperatorTuple (Fin n)}
      {Q' : IndependentOperatorTuple (Fin k)} {r2 : Fin k → Fin m}
      {h_leg : CalibratedAffineHom (Fin m) (Fin n)} {h_from_r2 : CalibratedAffineHom (Fin k) (Fin m)}
      {x₂ : MPt},
      IsIndependentOperatorObjectV2 Λ O_s → IsIndependentOperatorObjectV2 Λ O_t →
      IsIndependentOperatorObjectV2 Λ Q' →
      IsOpFiniteRefinementV2 O_s Q' r2 →
      (∀ u1 u2 y, y ∈ O_s.OY (r2 u1) (r2 u2) → y ∈ Q'.UY u1 →
        O_s.phiY (r2 u1) (r2 u2) y ∈ Q'.UY u2 → y ∈ Q'.OY u1 u2) →
      (∀ u, Q'.UY u ⊆ h_leg.Vsrc (r2 u)) →
      h4IsOpRefinementNear O_s Q' r2 x₂ →
      IsCalibratedAffineComparison (opToCalibratedAffine O_s) (opToCalibratedAffine O_t) h_leg →
      h_leg.base = id →
      h_from_r2.base = id → h_from_r2.Vsrc = Q'.UY →
      h_from_r2.f = (fun p => (r2 p.1, p.2)) →
      (∀ u j y, h_from_r2.unit u j y = O_s.cY (r2 u) j y) →
      (∀ u j y, h_from_r2.shift u j y = O_s.u1Shift (r2 u) j y) →
      (∀ a b z, ∃ a' b' z', AtlasMapsTo O_t.OY O_t.phiY O_s.OY O_s.phiY h_leg.Vtgt h_leg.fInv
        (O_t.Q 0 a b z) (O_s.Q 0 a' b' z')) →
      (∀ a b z, ∃ a' b' z', AtlasMapsTo O_t.OY O_t.phiY O_s.OY O_s.phiY h_leg.Vtgt h_leg.fInv
        (O_t.Q x₂ a b z) (O_s.Q x₂ a' b' z')) →
      ∃ h_tau2_r : CalibratedAffineHom (Fin k) (Fin n),
        IsCalibratedAffineComparison (opToCalibratedAffine Q') (opToCalibratedAffine O_t) h_tau2_r ∧
        h_tau2_r.base = h_leg.base ∧
        h_tau2_r.Vsrc = Q'.UY ∧
        (∀ b, h_tau2_r.Vtgt b ⊆ h_leg.Vtgt b) ∧
        (∀ u y, h_tau2_r.f (u, y) = h_leg.f (r2 u, y)) ∧
        (∀ u b, h_tau2_r.unit u b = h_leg.unit (r2 u) b) ∧
        (∀ b w, w ∈ h_tau2_r.Vtgt b →
          AtlasSame O_s.OY O_s.phiY (h_leg.fInv (b, w)) (r2 (h_tau2_r.fInv (b, w)).1, (h_tau2_r.fInv (b, w)).2)) ∧
        (∀ a b z j, AtlasInChart O_t.OY (O_t.Q x₂ a b z) j →
          atlasCoord O_t.phiY (O_t.Q x₂ a b z) j ∈ h_leg.Vtgt j →
          atlasCoord O_t.phiY (O_t.Q x₂ a b z) j ∈ h_tau2_r.Vtgt j) ∧
        (∀ x, h4c2c_affineSkyMapAt (opToCalibratedAffine O_s) (opToCalibratedAffine O_t) h_leg x →
          h4IsOpRefinementNear O_s Q' r2 x →
          h4c2c_affineSkyMapAt (opToCalibratedAffine Q') (opToCalibratedAffine O_t) h_tau2_r x) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine Q') (opToCalibratedAffine O_t)
          h_tau2_r (h4CompAffHom (opToCalibratedAffine O_s) h_from_r2 h_leg)))

end ProjectiveTwistorEinsteinGerms.Cards

end
