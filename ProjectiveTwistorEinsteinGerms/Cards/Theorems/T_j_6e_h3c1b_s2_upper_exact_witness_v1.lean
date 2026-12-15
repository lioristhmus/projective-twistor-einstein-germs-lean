module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- H3c1b(3) with two additional properties of its very same witnesses: the
unrestricted intermediate upper S2 physical arrow, and the moving-near relation
for the top target refinement relative to the actual fixed leg's target. -/
def T_j_6e_h3c1b_s2_upper_exact_witness_v1 : Prop :=
  ∀ {Λ : ℂ} {ι₁ ι₂ α₀ β₀ α₁ α₂ β₂ : Type}
      [Fintype α₀] [Fintype β₀] [Fintype α₁] [Fintype α₂] [Fintype β₂]
      {n₁₁ m₁ n₁ k₁ k₂ : ℕ}
      {Q₁₁ : IndependentOperatorTuple (Fin n₁₁)}
      {O₁ : IndependentOperatorTuple ι₁} {O₂ : IndependentOperatorTuple ι₂}
      {h : CalibratedAffineHom ι₁ ι₂} {g : CalibratedAffineHom ι₂ ι₁}
      {oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0}
      {oldT : H4OriginalRootAtEndpointV1 (α := β₀) O₂ 0}
      (L : J6eFixedMarkLegData Λ O₁ O₂)
      (W_L : Set MPt) (hF_L : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ)
      (Q₁₁' : IndependentOperatorTuple (Fin m₁))
      (Q₁₂' : IndependentOperatorTuple (Fin n₁))
      (r1₁ : Fin m₁ → Fin n₁₁) (r2₁ : Fin n₁ → Fin L.m)
      (c₁ : OpPhysicalComparison (Fin m₁) (Fin n₁))
      (ρ₁ ρ_tr : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
      (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
      (old₁₂ : H4OriginalRootAtEndpointV1 (α := α₂) O₁ (c₁.affHom.base 0))
      (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) O₂ (c₁.affHom.base 0))
      (Cs₁ : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k₁) (fun _ => Q₁₁') (fun _ => (0 : MPt))
        (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁'.modDom 0 a))
      (Ct₁ : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k₂) (fun _ => Q₁₂')
        (fun _ => c₁.affHom.base 0)
        (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₂'.modDom (c₁.affHom.base 0) j)),
      let x₂ : MPt := c₁.affHom.base 0
      IsIndependentOperatorObjectV2 Λ Q₁₁ →
      IsIndependentOperatorObjectV2 Λ O₁ →
      IsIndependentOperatorObjectV2 Λ O₂ →
      IsIndependentOperatorObjectV2 Λ Q₁₁' →
      IsIndependentOperatorObjectV2 Λ Q₁₂' →
      IsOpFiniteRefinementV2 Q₁₁ Q₁₁' r1₁ →
      IsOpFiniteRefinementV2 L.srcObj Q₁₂' r2₁ →
      (∀ u1 u2 y, y ∈ L.srcObj.OY (r2₁ u1) (r2₁ u2) → y ∈ Q₁₂'.UY u1 →
        L.srcObj.phiY (r2₁ u1) (r2₁ u2) y ∈ Q₁₂'.UY u2 → y ∈ Q₁₂'.OY u1 u2) →
      (∀ u, Q₁₂'.UY u ⊆ L.cTo.affHom.Vsrc (r2₁ u)) →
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
      x₂ ∈ W_L →
      (∀ (s t : Bool) (z : ℂ × ℂ), ∃ k : Fin L.n,
        let τ := L.tgtObj.modPatch k
        let p := L.tgtObj.Q 0 τ.1 τ.2 (p1p1Coord (s, t) τ z)
        (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart L.tgtObj.OY p k ∧
        ((∃ s' t' z', AtlasSame L.tgtObj.OY L.tgtObj.phiY (L.tgtObj.Q x₂ s' t' z') p) →
          atlasCoord L.tgtObj.phiY p k ∈ L.cTo.affHom.Vtgt k)) →
      h4HasLocalSkyModuleDataV1 O₁ x₂ →
      h4HasLocalSkyModuleDataV1 O₂ x₂ →
      h4HasLocalSkyModuleDataV1 Q₁₂' x₂ →
      h4IsOpRefinementNear L.srcObj Q₁₂' r2₁ x₂ →
      IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 L.srcObj c₁.affHom.base) →
      h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 L.srcObj c₁.affHom.base) 0 →
      IsIndependentOperatorObjectV2 Λ (h4ReindexPointV1 Q₁₂' c₁.affHom.base) →
      h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 Q₁₂' c₁.affHom.base) 0 →
      ψ x₂ ∈ Metric.ball (0 : Point) ρ_tr →
      j6eRefRootSliceAnchoredTo r1₁ old₁₁ Cs₁ →
      j6eRefRootSliceAnchoredTo (L.srcRef ∘ r2₁) old₁₂ Ct₁ →
      Cs₁.flat 0 ((false, false), false) f1CalibratedConePt = Q₁₁'.coneFrame 0 →
      Ct₁.flat x₂ ((false, false), false) f1CalibratedConePt = Q₁₂'.coneFrame x₂ →
      IsRootedOpPhysicalComparisonV1 Q₁₁' Q₁₂' ρ₁ E φ ψ c₁ Cs₁ Ct₁ →
      ∃ (h_tau2_r : CalibratedAffineHom (Fin n₁) (Fin L.n))
        (h_from_r2 : CalibratedAffineHom (Fin n₁) (Fin L.m))
        (k_tr_pb k_tr_x2 : ℕ)
        (C_tr_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb) (fun _ : MPt => Q₁₂')
          (fun _ => c₁.affHom.base 0)
          (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₂'.modDom (c₁.affHom.base 0) j))
        (C_tr_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb)
          (fun _ : MPt => h4ReindexPointV1 Q₁₂' c₁.affHom.base)
          (fun _ => (0 : MPt))
          (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈
            (h4ReindexPointV1 Q₁₂' c₁.affHom.base).modDom 0 j))
        (C_tr_tgt : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_x2)
          (fun _ : MPt => L.tgtObj)
          (fun _ => h_tau2_r.base (c₁.affHom.base 0))
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈
            L.tgtObj.modDom (h_tau2_r.base (c₁.affHom.base 0)) b))
        (M_tr : h4HasSliceGluedModuleMapsV1
          (h4ReindexPointV1 Q₁₂' c₁.affHom.base) L.tgtObj
          { h_tau2_r with base := fun u => h_tau2_r.base (c₁.affHom.base u) }
          (fun u b => L.cTo.kOp (r2₁ u) b)
          (fun u1 u2 b1 b2 => L.cTo.TOp (r2₁ u1) (r2₁ u2) b1 b2)
          C_tr_pb C_tr_tgt)
        (m_tr1 n_tr1 : ℕ)
        (Q₁₁_top : IndependentOperatorTuple (Fin m_tr1))
        (Q₂₂_top : IndependentOperatorTuple (Fin n_tr1))
        (p1_tr : Fin m_tr1 → Fin m₁) (p2_tr : Fin n_tr1 → Fin L.n)
        (mid_tr : Fin n_tr1 → Fin n₁)
        (h_from1_top : CalibratedAffineHom (Fin m_tr1) (Fin m₁))
        (h_to2_top : CalibratedAffineHom (Fin L.n) (Fin n_tr1))
        (c_tr_top : OpPhysicalComparison (Fin m_tr1) (Fin n_tr1))
        (k_tr_t1 k_tr_t2 : ℕ)
        (Cs_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t1) (fun _ : MPt => Q₁₁_top)
          (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ Q₁₁_top.modDom 0 a))
        (Ct_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t2) (fun _ : MPt => Q₂₂_top)
          (fun _ => c_tr_top.affHom.base 0)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_top.modDom (c_tr_top.affHom.base 0) b)),
        let FMod_tr := Classical.choose (Classical.choose_spec M_tr)
        IsCalibratedAffineComparison (opToCalibratedAffine Q₁₂')
          (opToCalibratedAffine L.tgtObj) h_tau2_r ∧
        h_tau2_r.base = L.cTo.affHom.base ∧
        h_from_r2.base = id ∧ h_from_r2.Vsrc = Q₁₂'.UY ∧
        h_from_r2.f = (fun p => (r2₁ p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine Q₁₂')
          (opToCalibratedAffine L.srcObj) h_from_r2 ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine Q₁₂')
          (opToCalibratedAffine L.tgtObj) h_tau2_r
          (h4CompAffHom (opToCalibratedAffine L.srcObj) h_from_r2 L.cTo.affHom) ∧
        j6eRefRootSliceAnchoredTo (L.srcRef ∘ r2₁) old₁₂ C_tr_x2 ∧
        j6eTransportedRootAt C_tr_x2 C_tr_pb ∧
        (∃ htg0 : h_tau2_r.base (c₁.affHom.base 0) = x₂,
          j6eRefRootSliceAnchoredTo L.tgtRef old₂₂ (htg0 ▸ C_tr_tgt)) ∧
        IsIndependentOperatorObjectV2 Λ Q₁₁_top ∧ IsIndependentOperatorObjectV2 Λ Q₂₂_top ∧
        IsOpFiniteRefinementV2 Q₁₁' Q₁₁_top p1_tr ∧
        IsOpFiniteRefinementV2 L.tgtObj Q₂₂_top p2_tr ∧
        IsOpFiniteRefinementV2 Q₁₁ Q₁₁_top (r1₁ ∘ p1_tr) ∧
        IsOpFiniteRefinementV2 O₂ Q₂₂_top (L.tgtRef ∘ p2_tr) ∧
        h4HasLocalSkyModuleDataV1 Q₂₂_top x₂ ∧
        h4IsOpRefinementNear O₂ Q₂₂_top (L.tgtRef ∘ p2_tr) x₂ ∧
        h_from1_top.base = id ∧ h_from1_top.Vsrc = Q₁₁_top.UY ∧
        h_from1_top.f = (fun p => (p1_tr p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁_top) (opToCalibratedAffine Q₁₁') h_from1_top ∧
        h_to2_top.base = id ∧ h_to2_top.Vtgt = Q₂₂_top.UY ∧
        h_to2_top.fInv = (fun p => (p2_tr p.1, p.2)) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine L.tgtObj) (opToCalibratedAffine Q₂₂_top) h_to2_top ∧
        (∀ a b z j, AtlasInChart L.tgtObj.OY (L.tgtObj.Q x₂ a b z) j →
          atlasCoord L.tgtObj.phiY (L.tgtObj.Q x₂ a b z) j ∈ h_to2_top.Vsrc j) ∧
        c_tr_top.spin = c₁.spin ∧
        c_tr_top.affHom.base = (fun u => L.cTo.affHom.base (c₁.affHom.base u)) ∧
        j6eCompDomainGuard Q₁₁' Q₁₂' c₁.affHom L.srcObj L.tgtObj L.cTo.affHom
          Q₁₁_top Q₂₂_top c_tr_top.affHom p1_tr mid_tr (r2₁ ∘ mid_tr) p2_tr ∧
        (∀ a b, c_tr_top.kOp a b =
          L.cTo.kOp (r2₁ (mid_tr b)) (p2_tr b) ∘ c₁.kOp (p1_tr a) (mid_tr b)) ∧
        (∀ a1 a2 b1 b2, c_tr_top.TOp a1 a2 b1 b2 =
          j6CompUnit (L.cTo.kOp (r2₁ (mid_tr b1)) (p2_tr b1))
            (c₁.TOp (p1_tr a1) (p1_tr a2) (mid_tr b1) (mid_tr b2))
            (L.cTo.TOp (r2₁ (mid_tr b1)) (r2₁ (mid_tr b2)) (p2_tr b1) (p2_tr b2))) ∧
        (∀ a b, c_tr_top.FMod a b =
          FMod_tr (mid_tr b) (p2_tr b) ∘ c₁.FMod (p1_tr a) (mid_tr b)) ∧
        CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q₁₁_top) (opToCalibratedAffine Q₂₂_top)
          (c_tr_top.affHom, c_tr_top.spin)
          (h4CompAffHom (opToCalibratedAffine L.tgtObj)
            (h4CompAffHom (opToCalibratedAffine Q₁₁') h_from1_top
              (h4CompAffHom (opToCalibratedAffine Q₁₂') c₁.affHom h_tau2_r))
            h_to2_top, c₁.spin) ∧
        j6eRefRootSliceAnchoredTo (r1₁ ∘ p1_tr) old₁₁ Cs_tr_top ∧
        (∃ htrt0 : c_tr_top.affHom.base 0 = x₂,
          j6eRefRootSliceAnchoredTo (L.tgtRef ∘ p2_tr) old₂₂ (htrt0 ▸ Ct_tr_top)) ∧
        IsRootedOpPhysicalComparisonV1 Q₁₁_top Q₂₂_top ρ_tr E φ ψ c_tr_top Cs_tr_top Ct_tr_top ∧
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁') (opToCalibratedAffine L.tgtObj)
          ρ_tr E φ ψ (h4CompAffHom (opToCalibratedAffine Q₁₂') c₁.affHom h_tau2_r) c₁.spin ∧
        h4IsOpRefinementNear L.tgtObj Q₂₂_top p2_tr x₂

end ProjectiveTwistorEinsteinGerms.Cards

end
