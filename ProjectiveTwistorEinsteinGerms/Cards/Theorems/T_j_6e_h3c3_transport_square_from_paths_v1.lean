module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_shared_beta_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Exact H3c3 terminal assembly. The two already-built, geometrically
pinned paths are premises, not the common-refinement result. Construct
the common actual maps from the moving comparison theorem, preserving
their original transitions, their common ambient endpoint and spin,
and the non-identification with the central-spin translate. -/
def T_j_6e_h3c3_transport_square_from_paths_v1 : Prop :=
  ∀ (Λ : ℂ) {α₁ α₂ β₁ β₂ : Type}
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
    (h_CanRf₂ : CalibratedAffineHom (Fin n₂₁) (Fin n₂₂))
    (h_tau₁ : CalibratedAffineHom (Fin n₁₁) (Fin n₂₁))
    (h_tau₂ : CalibratedAffineHom (Fin n₁₂) (Fin n₂₂)),
    let h_top := h4CompAffHom (opToCalibratedAffine Q₁₂) h_CanRf₁ h_tau₂
    let h_bot := h4CompAffHom (opToCalibratedAffine Q₂₁) h_tau₁ h_CanRf₂
    h_top.base 0 = x₂ →
    IsIndependentOperatorObjectV2 Λ Q₁₁ → IsIndependentOperatorObjectV2 Λ Q₂₂ →
    h4HasLocalSkyModuleDataV1 Q₂₂ x₂ →
    (∀ᶠ u in 𝓝 x₂, h4MovingAffineClockAtV1 Q₂₂ u) →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₂₂)
      ρ_tr E φ ψ h_top s →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₂₂)
      ρ_tr E φ ψ h_bot s →
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₂₂)
      (h_top, s) (h_bot, s) →
    ∀ (m₁ n₁ : ℕ)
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
    ((IsIndependentOperatorObjectV2 Λ Q₁₁' ∧ IsIndependentOperatorObjectV2 Λ Q₁₂' ∧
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
     IsRootedOpPhysicalComparisonV1 Q₁₁_top Q₂₂_top ρ_tr E φ ψ c_tr_top Cs_tr_top Ct_tr_top)) →
    ∀ (m₂ n₂ : ℕ)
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
      (h_from_top : CalibratedAffineHom (Fin m_tr1) (Fin n₁₁))
      (h_to_top : CalibratedAffineHom (Fin n₂₂) (Fin n_tr1))
      (h_from_bot : CalibratedAffineHom (Fin m_tr2) (Fin n₁₁))
      (h_to_bot : CalibratedAffineHom (Fin n₂₂) (Fin n_tr2)),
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
       IsRootedOpPhysicalComparisonV1 Q₁₁_bot Q₂₂_bot ρ_tr E φ ψ c_tr_bot Cs_tr_bot Ct_tr_bot) →
      h_from_top.base = id → h_from_top.Vsrc = Q₁₁_top.UY →
      h_from_top.f = (fun p => ((r1₁ ∘ p1_tr) p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁_top) (opToCalibratedAffine Q₁₁) h_from_top →
      h_to_top.base = id → h_to_top.Vtgt = Q₂₂_top.UY →
      h_to_top.fInv = (fun p => ((tauLeg₂.tgtRef ∘ p2_tr) p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂₂) (opToCalibratedAffine Q₂₂_top) h_to_top →
      (∀ a b z j, AtlasInChart Q₂₂.OY (Q₂₂.Q x₂ a b z) j →
        atlasCoord Q₂₂.phiY (Q₂₂.Q x₂ a b z) j ∈ h_to_top.Vsrc j) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q₁₁_top) (opToCalibratedAffine Q₂₂_top)
        (c_tr_top.affHom, c_tr_top.spin)
        (h4CompAffHom (opToCalibratedAffine Q₂₂)
          (h4CompAffHom (opToCalibratedAffine Q₁₁) h_from_top h_top) h_to_top, s) →
      h_from_bot.base = id → h_from_bot.Vsrc = Q₁₁_bot.UY →
      h_from_bot.f = (fun p => ((tauLeg₁.srcRef ∘ p1_tb) p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁_bot) (opToCalibratedAffine Q₁₁) h_from_bot →
      h_to_bot.base = id → h_to_bot.Vtgt = Q₂₂_bot.UY →
      h_to_bot.fInv = (fun p => ((r2₂ ∘ p2_tb) p.1, p.2)) →
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂₂) (opToCalibratedAffine Q₂₂_bot) h_to_bot →
      (∀ a b z j, AtlasInChart Q₂₂.OY (Q₂₂.Q x₂ a b z) j →
        atlasCoord Q₂₂.phiY (Q₂₂.Q x₂ a b z) j ∈ h_to_bot.Vsrc j) →
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q₁₁_bot) (opToCalibratedAffine Q₂₂_bot)
        (c_tr_bot.affHom, c_tr_bot.spin)
        (h4CompAffHom (opToCalibratedAffine Q₂₂)
          (h4CompAffHom (opToCalibratedAffine Q₁₁) h_from_bot h_bot) h_to_bot, s) →
    J6eTransportSquare Λ Q₁₁ Q₁₂ Q₂₁ Q₂₂ old₁₁ old₂₁ x₂ old₁₂ old₂₂
      ρ₁ ρ_tr E φ ψ s tauLeg₁ tauLeg₂ h_CanRf₁ h_CanRf₂

end ProjectiveTwistorEinsteinGerms.Cards

end
