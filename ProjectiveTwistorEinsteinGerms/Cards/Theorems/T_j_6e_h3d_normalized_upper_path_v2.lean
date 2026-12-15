module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1


@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- J.6, upper path over the original operator objects.  The supplied
fixed leg is preserved. The moving affine arrow is lifted into its source
cover, with both original anchors. On a finite refinement the forward
operator, unit and module maps are the literal S2 composite with this lift.
The comparison of this lift with the input S2 composite is a separate step. -/
def T_j_6e_h3d_normalized_upper_path_v2 : Prop :=
  ∀ {Λ : ℂ} {ι₁₂ : Type} {n₂₂ : ℕ} {α₀ β₀ κT : Type} [Fintype α₀] [Fintype β₀] [Fintype κT]
    (Q₁₂ : IndependentOperatorTuple ι₁₂) (Q₂₂ : IndependentOperatorTuple (Fin n₂₂))
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) Q₁₂ 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) Q₂₂ 0)
    (h_tau₂ : CalibratedAffineHom ι₁₂ (Fin n₂₂))
    (h_tauInv₂ : CalibratedAffineHom (Fin n₂₂) ι₁₂)
    (tauLeg₂ : J6eFixedMarkLegData Λ Q₁₂ Q₂₂)
    (ST : RayTuple κT) (gT hN : MetricField) (ρ₁ ρ_tr ρRay : ℝ)
    (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (W_aux : Set MPt),
    IsIndependentOperatorObjectV2 Λ Q₁₂ → IsIndependentOperatorObjectV2 Λ Q₂₂ →
    h_tau₂.base = id →
    IsValidJ6eFixedMarkLegData Λ Q₁₂ Q₂₂ h_tau₂ h_tauInv₂ oldS oldT tauLeg₂ →
    0 < ρ_tr →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q₁₂) gT hN ρ₁ E φ ψ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine tauLeg₂.srcObj) gT hN ρ₁ E φ ψ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q₂₂) gT hN ρ_tr E φ ψ →
    j6eCalPullbackAdm Λ (opToCalibratedAffine tauLeg₂.tgtObj) gT hN ρ_tr E φ ψ →
    IsRayObjectT Λ ST → RayRecoversT ST gT →
    IsRayPullbackAdmissible Λ ST gT hN ρRay E φ ψ →
    IsOpen W_aux → (0 : MPt) ∈ W_aux →
    (∀ x ∈ W_aux,
      ∃ (W : Set MPt) (f : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
        W ∈ 𝓝 x ∧ IsOpen W ∧
        (∀ u ∈ W, f1IsConeLocalSystemIso (Q₁₂.coneLocSys u) f1TrivialConeLocalSystem (f u) ∧
          f u ((false, false), false) f1CalibratedConePt = Q₁₂.coneFrame u ∧
          Q₁₂.coneFrame u ≠ 0) ∧
        ∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun u => f u I z) W) →
    ∃ (W : Set MPt) (δ : ℝ), IsOpen W ∧ (0 : MPt) ∈ W ∧ 0 < δ ∧ δ ≤ ρ_tr ∧
      ∀ {ι₁₁ : Type} {α₁ α₂ β₂ κS : Type} [Fintype α₁] [Fintype α₂] [Fintype β₂] [Fintype κS]
      (Q₁₁ : IndependentOperatorTuple ι₁₁)
      (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
      (h_CanRf₁ : CalibratedAffineHom ι₁₁ ι₁₂),
      let x₂ := h_CanRf₁.base 0
      let h_top := h4CompAffHom (opToCalibratedAffine Q₁₂) h_CanRf₁ h_tau₂
      ∀ (old₁₂ : H4OriginalRootAtEndpointV1 (α := α₂) Q₁₂ x₂)
        (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂₂ x₂)
        (SS : RayTuple κS) (gS : MetricField) (s : FullSpinGroup.Spin),
        IsIndependentOperatorObjectV2 Λ Q₁₁ →
        CalibratedAffineRecovers (opToCalibratedAffine Q₁₁) gS →
        IsRayObjectT Λ SS → RayRecoversT SS gS →
        x₂ ∈ W → ψ x₂ ∈ Metric.ball (0 : Point) δ →
        h4HasLocalSkyModuleDataV1 Q₁₂ x₂ → h4HasLocalSkyModuleDataV1 Q₂₂ x₂ →
        IsCalibratedAffineObject Λ
          (calibratedAffineBasePullback h_CanRf₁.base (opToCalibratedAffine tauLeg₂.srcObj)) →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₁₂)
          ρ₁ E φ ψ h_CanRf₁ s →
        IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₂₂)
          ρ_tr E φ ψ h_top s →
    ∃ (m₁ n₁ : ℕ)
    (Q₁₁' : IndependentOperatorTuple (Fin m₁))
    (Q₁₂' : IndependentOperatorTuple (Fin n₁))
    (r1₁ : Fin m₁ → ι₁₁) (r2₁ : Fin n₁ → Fin tauLeg₂.m)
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
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₂₂_top.modDom (c_tr_top.affHom.base 0) b))
    (h_from_top : CalibratedAffineHom (Fin m_tr1) ι₁₁)
    (h_to_top : CalibratedAffineHom (Fin n₂₂) (Fin n_tr1)),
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
      h_from_top.base = id ∧ h_from_top.Vsrc = Q₁₁_top.UY ∧
      h_from_top.f = (fun p => ((r1₁ ∘ p1_tr) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁_top) (opToCalibratedAffine Q₁₁) h_from_top ∧
      h_to_top.base = id ∧ h_to_top.Vtgt = Q₂₂_top.UY ∧
      h_to_top.fInv = (fun p => ((tauLeg₂.tgtRef ∘ p2_tr) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂₂) (opToCalibratedAffine Q₂₂_top) h_to_top ∧
      (∀ a b z j, AtlasInChart Q₂₂.OY (Q₂₂.Q x₂ a b z) j →
        atlasCoord Q₂₂.phiY (Q₂₂.Q x₂ a b z) j ∈ h_to_top.Vsrc j) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q₁₁_top) (opToCalibratedAffine Q₂₂_top)
        (c_tr_top.affHom, c_tr_top.spin)
        (h4CompAffHom (opToCalibratedAffine Q₂₂)
          (h4CompAffHom (opToCalibratedAffine Q₁₁) h_from_top h_top) h_to_top, s)

end ProjectiveTwistorEinsteinGerms.Cards
end
