module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b4_moving_bottom_path_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_pullback_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6a_curved_lt_bundle_and_beta_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_normalized_upper_path_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_exact_final_common_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_classical_prefix_exact_integrated_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_clause_3a_normalized_composite_v2


@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma reanchorAfterTransport {κ α₀ : Type} [Fintype α₀] {n k : ℕ}
    {Q : IndependentOperatorTuple κ} {B : IndependentOperatorTuple (Fin n)}
    {x y : MPt} (e : x = y) (r : Fin n → κ)
    (old : H4OriginalRootAtEndpointV1 (α := α₀) Q y)
    (C : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => B)
      (fun _ => x) (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom x b))
    (h : j6eRefRootSliceAnchoredTo r old (e ▸ C)) :
    j6eRefRootSliceAnchoredTo r old
      (Eq.rec (motive := fun u _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin k)
        (fun _ : MPt => B) (fun _ => u)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom x b)) C e) := by
  cases e
  exact h

private lemma compareAnchored (hFinal : T_j_6e_h3d_exact_final_common_refinement_v1)
    {Λ : ℂ} {ι κ α₀ β₀ : Type} [Fintype α₀] [Fintype β₀]
    {mt nt : ℕ}
    (O₁ : IndependentOperatorTuple ι) (Q₃ : IndependentOperatorTuple κ)
    (O₁t : IndependentOperatorTuple (Fin mt)) (Q₃t : IndependentOperatorTuple (Fin nt))
    (r1t : Fin mt → ι) (r3t : Fin nt → κ)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (K : FullSpinGroup.Spin) (hTop : CalibratedAffineHom ι κ)
    (cTop : OpPhysicalComparison (Fin mt) (Fin nt))
    (x₃ : MPt)
    (oldS : H4OriginalRootAtEndpointV1 (α := α₀) O₁ 0)
    (oldT : H4OriginalRootAtEndpointV1 (α := β₀) Q₃ x₃)
    (hTop0 : hTop.base 0 = x₃)
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hQ₃ : IsIndependentOperatorObjectV2 Λ Q₃)
    (hO₁t : IsIndependentOperatorObjectV2 Λ O₁t) (hQ₃t : IsIndependentOperatorObjectV2 Λ Q₃t)
    (hLoc : h4HasLocalSkyModuleDataV1 Q₃ x₃)
    (hClk : ∀ᶠ u in 𝓝 x₃, h4MovingAffineClockAtV1 Q₃ u)
    (hR1t : IsOpFiniteRefinementV2 O₁ O₁t r1t) (hR3t : IsOpFiniteRefinementV2 Q₃ Q₃t r3t)
    (hPhysTop : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁)
      (opToCalibratedAffine Q₃) ρ E φ ψ hTop K)
    (hLift : j6eIsAnchoredRefLift O₁ Q₃ O₁t Q₃t r1t r3t ρ E φ ψ hTop K x₃ oldS oldT cTop) :
    J6eAllAnchoredComparisons Λ O₁ Q₃ O₁t Q₃t r1t r3t ρ E φ ψ K hTop cTop x₃ oldS oldT := by
  intro mb nb O₁b Q₃b r1b r3b hBot cBot hO₁b hQ₃b hR1b hR3b hPhysBot hGerm hLiftB
  rcases hLift with ⟨_, hSpinTop, hLoct, hNeart, ht0, ⟨fromTop, toTop, pt⟩, kt, lt, ST, TT, hST, hTT, hRootTop⟩
  rcases hLiftB with ⟨_, hSpinBot, hLocb, hNearb, hb0, ⟨fromBot, toBot, pb⟩, kb, lb, SB, TB, hSB, hTB, hRootBot⟩
  exact hFinal Λ O₁ Q₃ O₁t Q₃t O₁b Q₃b r1t r3t r1b r3b fromTop toTop fromBot toBot
    ρ E φ ψ K hTop hBot cTop cBot x₃ hTop0 oldS oldT ST TT SB TB ht0 hb0
    hO₁ hQ₃ hO₁t hQ₃t hO₁b hQ₃b hLoc hClk hR1t hR3t hR1b hR3b
    hLoct hLocb hNeart hNearb
    pt.1 pt.2.1 pt.2.2.1 pt.2.2.2.1 pt.2.2.2.2.1 pt.2.2.2.2.2.1
    pt.2.2.2.2.2.2.1 pt.2.2.2.2.2.2.2.1 pt.2.2.2.2.2.2.2.2.1
    pb.1 pb.2.1 pb.2.2.1 pb.2.2.2.1 pb.2.2.2.2.1 pb.2.2.2.2.2.1
    pb.2.2.2.2.2.2.1 pb.2.2.2.2.2.2.2.1 pb.2.2.2.2.2.2.2.2.1
    hSpinTop hSpinBot hPhysTop hPhysBot hGerm
    pt.2.2.2.2.2.2.2.2.2.1 pb.2.2.2.2.2.2.2.2.2.1 hST
    (reanchorAfterTransport ht0 r3t oldT TT hTT) hSB (reanchorAfterTransport hb0 r3b oldT TB hTB)
    hRootTop hRootBot

private def bottomHalf : Prop :=
  ∀ {Λ : ℂ} {n₂₂ : ℕ} {κT : Type} [Fintype κT]
    (Q₂₂ : IndependentOperatorTuple (Fin n₂₂))
    (ST : RayTuple κT) (gT hN : MetricField) (ρ_tr ρRay : ℝ)
    (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (W₂₂ : Set MPt) (f₂₂ : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ),
    IsIndependentOperatorObjectV2 Λ Q₂₂ → 0 < ρ_tr →
    j6eCalPullbackAdm Λ (opToCalibratedAffine Q₂₂) gT hN ρ_tr E φ ψ →
    IsRayObjectT Λ ST → RayRecoversT ST gT →
    IsRayPullbackAdmissible Λ ST gT hN ρRay E φ ψ →
    IsOpen W₂₂ → (0 : MPt) ∈ W₂₂ →
    (∀ x ∈ W₂₂, h4HasLocalSkyModuleDataV1 Q₂₂ x ∧
      (∀ᶠ u in 𝓝 x, h4MovingAffineClockAtV1 Q₂₂ u) ∧
      f1IsConeLocalSystemIso (Q₂₂.coneLocSys x) f1TrivialConeLocalSystem (f₂₂ x) ∧
      f₂₂ x ((false, false), false) f1CalibratedConePt = Q₂₂.coneFrame x ∧ Q₂₂.coneFrame x ≠ 0) →
    (∀ I z, z ∈ f1SkyConeSlitDom I → AnalyticOnNhd ℂ (fun x => f₂₂ x I z) W₂₂) →
    ∃ δ > 0, δ ≤ ρ_tr ∧
      ∀ {ι₁₁ : Type} {n₂₁ : ℕ} {α₁ β₁ β₂ κS : Type} [Fintype α₁] [Fintype β₁] [Fintype β₂] [Fintype κS]
        (Q₁₁ : IndependentOperatorTuple ι₁₁) (Q₂₁ : IndependentOperatorTuple (Fin n₂₁))
        (old₁₁ : H4OriginalRootAtEndpointV1 (α := α₁) Q₁₁ 0)
        (old₂₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₂₁ 0)
        (h_tau₁ : CalibratedAffineHom ι₁₁ (Fin n₂₁))
        (h_tauInv₁ : CalibratedAffineHom (Fin n₂₁) ι₁₁)
        (tauLeg₁ : J6eFixedMarkLegData Λ Q₁₁ Q₂₁),
        IsIndependentOperatorObjectV2 Λ Q₁₁ → IsIndependentOperatorObjectV2 Λ Q₂₁ →
        IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₂₁) h_tau₁ →
        h_tau₁.base = id →
        IsCalibratedAffineComparison (opToCalibratedAffine Q₂₁) (opToCalibratedAffine Q₁₁) h_tauInv₁ →
        h_tauInv₁.base = id →
        IsValidJ6eFixedMarkLegData Λ Q₁₁ Q₂₁ h_tau₁ h_tauInv₁ old₁₁ old₂₁ tauLeg₁ →
        ∀ (h_CanRf₂ : CalibratedAffineHom (Fin n₂₁) (Fin n₂₂))
          (SS : RayTuple κS) (gS : MetricField) (s : FullSpinGroup.Spin),
          let x₂ := h_CanRf₂.base 0
          let h_bot := h4CompAffHom (opToCalibratedAffine Q₂₁) h_tau₁ h_CanRf₂
          ∀ (old₂₂ : H4OriginalRootAtEndpointV1 (α := β₂) Q₂₂ x₂),
          CalibratedAffineRecovers (opToCalibratedAffine Q₁₁) gS →
          IsRayObjectT Λ SS → RayRecoversT SS gS →
          ψ x₂ ∈ Metric.ball (0 : Point) δ →
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₂₁) (opToCalibratedAffine Q₂₂)
            ρ_tr E φ ψ h_CanRf₂ s →
          h_bot.base = h_CanRf₂.base ∧
          IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁₁) (opToCalibratedAffine Q₂₂)
            ρ_tr E φ ψ h_bot s ∧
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
      (h_from_bot : CalibratedAffineHom (Fin m_tr2) ι₁₁)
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
       IsRootedOpPhysicalComparisonV1 Q₁₁_bot Q₂₂_bot ρ_tr E φ ψ c_tr_bot Cs_tr_bot Ct_tr_bot) ∧
      h_from_bot.base = id ∧ h_from_bot.Vsrc = Q₁₁_bot.UY ∧
      h_from_bot.f = (fun p => ((tauLeg₁.srcRef ∘ p1_tb) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₁₁_bot) (opToCalibratedAffine Q₁₁) h_from_bot ∧
      h_to_bot.base = id ∧ h_to_bot.Vtgt = Q₂₂_bot.UY ∧
      h_to_bot.fInv = (fun p => ((r2₂ ∘ p2_tb) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₂₂) (opToCalibratedAffine Q₂₂_bot) h_to_bot ∧
      (∀ a b z j, AtlasInChart Q₂₂.OY (Q₂₂.Q x₂ a b z) j →
        atlasCoord Q₂₂.phiY (Q₂₂.Q x₂ a b z) j ∈ h_to_bot.Vsrc j) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine Q₁₁_bot) (opToCalibratedAffine Q₂₂_bot)
        (c_tr_bot.affHom, c_tr_bot.spin)
        (h4CompAffHom (opToCalibratedAffine Q₂₂)
          (h4CompAffHom (opToCalibratedAffine Q₁₁) h_from_bot h_bot) h_to_bot, s)

private lemma h3c3_bot_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c3_bot_radius {ι κ : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {ρ δ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hBall : ψ (h.base 0) ∈ Metric.ball (0 : Point) δ)
    (hPhysical : IsCalibratedAffinePhysicalArrow C D ρ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C D δ E φ ψ h s :=
  ⟨hPhysical.1, hBall, hPhysical.2.2⟩

private abbrev H3c3BotAtlas {ι γ : Type} [Fintype γ]
    (O : IndependentOperatorTuple ι) (x : MPt) :=
  H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ => x)
    (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i)

private lemma h3c3_bot_anchor_cast {ι κ α γ : Type} [Fintype κ] [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {B : IndependentOperatorTuple κ}
    {x y : MPt} (e : y = x) (r : κ → ι)
    (old : H4OriginalRootAtEndpointV1 (α := α) O x) (Ct : H3c3BotAtlas (γ := γ) B x)
    (h : j6eRefRootSliceAnchoredTo r old Ct) :
    j6eRefRootSliceAnchoredTo r old (e ▸ (e.symm ▸ Ct)) := by
  cases e
  exact h

private lemma realizeBottom
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (h3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (h3b4 : T_j_6e_h3b4_moving_bottom_path_v1) :
    bottomHalf := by
  intro Λ n22 κT _ Q22 ST gT hN ρtr ρRay E φ ψ W22 f22
    hQ22 hρtr hAdm22 hRayT hRecRayT hRayAdm hW22 h022 hData hFan
  have hCal22 := h3c3_bot_cal hQ22
  have hRec22 := h3b2.2.2.1 hρtr hAdm22
  obtain ⟨ρT, hρT, _, _, hEquiv22, _⟩ :=
    h57.2.1.2 Λ (Fin n22) κT (inferInstance : Fintype κT)
      (opToCalibratedAffine Q22) ST gT hCal22 hRec22 hRayT hRecRayT
      hN ρRay E φ ψ hRayAdm
  have hPre : φ ⁻¹' W22 ∈ 𝓝 (0 : Point) :=
    hAdm22.1.2.2.1.continuousAt.preimage_mem_nhds
      (by rw [hAdm22.1.2.2.2.1]; exact hW22.mem_nhds h022)
  obtain ⟨ρW, hρW, hBallW⟩ := Metric.mem_nhds_iff.mp hPre
  let δ := min ρtr (min ρT ρW)
  have hδ : 0 < δ := lt_min hρtr (lt_min hρT hρW)
  have hδT : δ ≤ ρT := (min_le_right _ _).trans (min_le_left _ _)
  have hδW : δ ≤ ρW := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro i11 n21 α₁ β₁ β₂ κS _ _ _ _ Q11 Q21 old11 old21 hTau hTauInv L
    hQ11 hQ21 hTauC hTauB hTauInvC hTauInvB hL hCan SS gS s
  dsimp only
  intro old22 hRec11 hRayS hRecRayS hBall hCanA
  let x2 := hCan.base 0
  have hx22 : x2 ∈ W22 := by
    have hφψ : φ (ψ x2) = x2 := hCanA.2.2.1
    rw [← hφψ]
    exact hBallW (Metric.ball_subset_ball hδW hBall)
  have hCal11 := h3c3_bot_cal hQ11
  have hCal21 := h3c3_bot_cal hQ21
  have hBotA := h3a1.1.2 hCal11 hCal21 hTauC hTauB hAdm22 le_rfl hCanA
  obtain ⟨hSky22, hClock22, _, _, _⟩ := hData x2 hx22
  rcases h3b4 Λ Q11 Q21 Q22 old11 old21 hTau hTauInv L gT hN ρtr E φ ψ hCan s x2 old22 W22 f22
    hQ11 hQ21 hQ22 hTauC hTauB hTauInvC hTauInvB hL
    hρtr hAdm22 hW22 hx22 hSky22 hClock22
    (fun x hx => (hData x hx).2.2) hFan rfl hCanA hBotA.2
    (fun Ob hFrom h1 h2 hOb hFromC hFromB hA1 hA2 hB1 hB2 => by
      have hCalOb := h3c3_bot_cal hOb
      have hRecOb := h3b2.2.1 hCalOb hCal11 hRec11 hFromC hFromB
      exact ((hEquiv22 _ κS (inferInstance : Fintype κS) (opToCalibratedAffine Ob) SS gS
          hCalOb hRecOb hRayS hRecRayS δ hδ hδT).2.1 h1 h2 s s
        (h3c3_bot_radius (by rw [hB1]; exact hBall) hA1)
        (h3c3_bot_radius (by rw [hB2]; exact hBall) hA2)
        (Filter.EventuallyEq.of_eq (hB1.trans hB2.symm)) rfl).1)
    with ⟨mC, nC, QC21, QC22, r1, r2, cCan,
      mB, nB, QB11, QB22, p1, p2, pMid, hFrom, hTo, cBot, kS, kT, Cs, Ct0, hBot0,
      hQC21, hQC22, hRefLC, hRefC21, hRefC22, hAnchCan,
      hQB11, hQB22, hRefLB, hRefB11, hRefCB, hRefB22, hSkyB, hNearB,
      hFromB, hFromV, hFromF, hFromC, hToB, hToV, hToI, hToC, hCovB,
      hBotBase, hBotSpin, hGuard, hK, hT, hMod, hBotGerm, hAncS, hAncT, hRootB, _⟩
  let Ct : H3c3BotAtlas (γ := Fin kT) QB22 (cBot.affHom.base 0) := hBot0.symm ▸ Ct0
  exact ⟨hBotA.1, hBotA.2,
    mC, nC, QC21, QC22, r1, r2, cCan, mB, nB, QB11, QB22, p1, p2, pMid, cBot, kS, kT, Cs, Ct, hFrom, hTo,
    ⟨hQC21, hQC22, hRefLC, hRefC21, hRefC22, hAnchCan, hQB11, hQB22, hRefLB, hRefCB,
      hRefB11, hRefB22, hSkyB, hNearB, hBotSpin, hBotBase, hGuard, hK, hT, hMod, hAncS,
      ⟨hBot0, h3c3_bot_anchor_cast hBot0 (r2 ∘ p2) old22 Ct0 hAncT⟩, hRootB⟩,
    hFromB, hFromV, hFromF, hFromC, hToB, hToV, hToI, hToC, hCovB, hBotGerm⟩

private lemma finishMixed (hFinal : T_j_6e_h3d_exact_final_common_refinement_v1)
    (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (Λ : ℂ) {ι₁ ι₃ α₁ α₃ β₁ β₃ : Type}
    [Fintype α₁] [Fintype α₃] [Fintype β₁] [Fintype β₃] {n₁ n₃ m n : ℕ}
    (O₁ : IndependentOperatorTuple ι₁) (O₃ : IndependentOperatorTuple ι₃)
    (Q₁ : IndependentOperatorTuple (Fin n₁)) (Q₃ : IndependentOperatorTuple (Fin n₃))
    (old₁ : H4OriginalRootAtEndpointV1 (α := α₁) O₁ 0)
    (oldQ₁ : H4OriginalRootAtEndpointV1 (α := β₁) Q₁ 0)
    (x₃ : MPt) (old₃ : H4OriginalRootAtEndpointV1 (α := α₃) O₃ x₃)
    (oldQ₃ : H4OriginalRootAtEndpointV1 (α := β₃) Q₃ x₃)
    (ρ : ℝ) (E : Point → Matrix Index Index ℂ) (φ ψ : Point → Point)
    (K : FullSpinGroup.Spin) (hgf : CalibratedAffineHom ι₁ ι₃)
    (hCan : CalibratedAffineHom (Fin n₁) (Fin n₃))
    (h₁ : CalibratedAffineHom ι₁ (Fin n₁)) (h₃ : CalibratedAffineHom ι₃ (Fin n₃))
    (L₁ : J6eFixedMarkLegData Λ O₁ Q₁) (L₃ : J6eFixedMarkLegData Λ O₃ Q₃)
    (A : IndependentOperatorTuple (Fin m)) (B : IndependentOperatorTuple (Fin n))
    (p : Fin m → ι₁) (q : Fin n → ι₃) (c : OpPhysicalComparison (Fin m) (Fin n))
    (hO₁ : IsIndependentOperatorObjectV2 Λ O₁) (hQ₁ : IsIndependentOperatorObjectV2 Λ Q₁)
    (hO₃ : IsIndependentOperatorObjectV2 Λ O₃) (hQ₃ : IsIndependentOperatorObjectV2 Λ Q₃)
    (hL₁ : L₁.cTo.affHom.base = h₁.base) (hL₃ : L₃.cTo.affHom.base = h₃.base)
    (h₃B : h₃.base = id) (hgf0 : hgf.base 0 = x₃) (hCan0 : hCan.base 0 = x₃)
    (hLoc : h4HasLocalSkyModuleDataV1 O₃ x₃)
    (hClk : ∀ᶠ u in 𝓝 x₃, h4MovingAffineClockAtV1 O₃ u)
    (hLocQ : h4HasLocalSkyModuleDataV1 Q₃ x₃)
    (hClkQ : ∀ᶠ u in 𝓝 x₃, h4MovingAffineClockAtV1 Q₃ u)
    (hA : IsIndependentOperatorObjectV2 Λ A) (hB : IsIndependentOperatorObjectV2 Λ B)
    (hrA : IsOpFiniteRefinementV2 O₁ A p) (hrB : IsOpFiniteRefinementV2 O₃ B q)
    (hRaw : j6eIsAnchoredRefLift O₁ O₃ A B p q ρ E φ ψ hgf K x₃ old₁ old₃ c)
    (hG : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine O₃)
      ρ E φ ψ hgf K)
    (hC : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Q₁) (opToCalibratedAffine Q₃)
      ρ E φ ψ hCan K) :
    let ht := h4CompAffHom (opToCalibratedAffine O₃) hgf h₃
    let hb := h4CompAffHom (opToCalibratedAffine Q₁) h₁ hCan
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine Q₃)
      ρ E φ ψ ht K →
    IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O₁) (opToCalibratedAffine Q₃)
      ρ E φ ψ hb K →
    CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁) (opToCalibratedAffine Q₃)
      (ht, K) (hb, K) →
    (∃ (m₁ n₁ : ℕ)
    (O₁' : IndependentOperatorTuple (Fin m₁))
    (O₃' : IndependentOperatorTuple (Fin n₁))
    (r1₁ : Fin m₁ → ι₁) (r2₁ : Fin n₁ → Fin L₃.m)
    (c_CanRf₁ : OpPhysicalComparison (Fin m₁) (Fin n₁))
    (h_tau2_r : CalibratedAffineHom (Fin n₁) (Fin L₃.n))
    (k_tr_pb k_tr_x2 : ℕ)
    (C_tr_x2 : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb) (fun _ : MPt => O₃')
      (fun _ => c_CanRf₁.affHom.base 0)
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈ O₃'.modDom (c_CanRf₁.affHom.base 0) j))
    (C_tr_pb : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_pb)
      (fun _ : MPt => h4ReindexPointV1 O₃' c_CanRf₁.affHom.base)
      (fun _ => (0 : MPt))
      (fun _ j q => ((q 0, q 1), (1 : ℂ)) ∈
        (h4ReindexPointV1 O₃' c_CanRf₁.affHom.base).modDom 0 j))
    (C_tr_tgt : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_x2)
      (fun _ : MPt => L₃.tgtObj)
      (fun _ => h_tau2_r.base (c_CanRf₁.affHom.base 0))
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈
        L₃.tgtObj.modDom (h_tau2_r.base (c_CanRf₁.affHom.base 0)) b))
    (M_tr : h4HasSliceGluedModuleMapsV1
      (h4ReindexPointV1 O₃' c_CanRf₁.affHom.base) L₃.tgtObj
      { h_tau2_r with base := fun u => h_tau2_r.base (c_CanRf₁.affHom.base u) }
      (fun u b => L₃.cTo.kOp (r2₁ u) b)
      (fun u1 u2 b1 b2 => L₃.cTo.TOp (r2₁ u1) (r2₁ u2) b1 b2)
      C_tr_pb C_tr_tgt)
    (m_tr1 n_tr1 : ℕ)
    (O₁_top : IndependentOperatorTuple (Fin m_tr1))
    (Q₃_top : IndependentOperatorTuple (Fin n_tr1))
    (p1_tr : Fin m_tr1 → Fin m₁) (p2_tr : Fin n_tr1 → Fin L₃.n)
    (mid_tr : Fin n_tr1 → Fin n₁)
    (c_tr_top : OpPhysicalComparison (Fin m_tr1) (Fin n_tr1))
    (k_tr_t1 k_tr_t2 : ℕ)
    (Cs_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t1) (fun _ : MPt => O₁_top)
      (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_top.modDom 0 a))
    (Ct_tr_top : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_t2) (fun _ : MPt => Q₃_top)
      (fun _ => c_tr_top.affHom.base 0)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₃_top.modDom (c_tr_top.affHom.base 0) b))
    (h_from_top : CalibratedAffineHom (Fin m_tr1) ι₁)
    (h_to_top : CalibratedAffineHom (Fin n₃) (Fin n_tr1)),
    let FMod_tr := Classical.choose (Classical.choose_spec M_tr)
    (IsIndependentOperatorObjectV2 Λ O₁' ∧ IsIndependentOperatorObjectV2 Λ O₃' ∧
     IsOpFiniteRefinementV2 O₁ O₁' r1₁ ∧
     IsOpFiniteRefinementV2 L₃.srcObj O₃' r2₁ ∧
     IsOpFiniteRefinementV2 O₃ O₃' (L₃.srcRef ∘ r2₁) ∧
     h4HasLocalSkyModuleDataV1 L₃.srcObj x₃ ∧
     h4IsOpRefinementNear O₃ L₃.srcObj L₃.srcRef x₃ ∧
     h4HasLocalSkyModuleDataV1 L₃.tgtObj x₃ ∧
     h4IsOpRefinementNear Q₃ L₃.tgtObj L₃.tgtRef x₃ ∧
     h4IsOpRefinementNear L₃.srcObj O₃' r2₁ x₃ ∧
     j6eIsAnchoredRefLift O₁ O₃ O₁' O₃' r1₁ (L₃.srcRef ∘ r2₁)
       ρ E φ ψ hgf K x₃ old₁ old₃ c_CanRf₁ ∧
     IsCalibratedAffineComparison (opToCalibratedAffine O₃')
       (opToCalibratedAffine L₃.tgtObj) h_tau2_r ∧
     h_tau2_r.base = L₃.cTo.affHom.base ∧
     (∃ h_from_r2 : CalibratedAffineHom (Fin n₁) (Fin L₃.m),
       h_from_r2.base = id ∧ h_from_r2.Vsrc = O₃'.UY ∧
       h_from_r2.f = (fun p => (r2₁ p.1, p.2)) ∧
       IsCalibratedAffineComparison (opToCalibratedAffine O₃')
         (opToCalibratedAffine L₃.srcObj) h_from_r2 ∧
       CalibratedAffineComparisonGermEq (opToCalibratedAffine O₃')
         (opToCalibratedAffine L₃.tgtObj) h_tau2_r
         (h4CompAffHom (opToCalibratedAffine L₃.srcObj) h_from_r2 L₃.cTo.affHom)) ∧
     (∃ hc10 : c_CanRf₁.affHom.base 0 = x₃,
       j6eRefRootSliceAnchoredTo (L₃.srcRef ∘ r2₁) old₃ (hc10 ▸ C_tr_x2)) ∧
     j6eTransportedRootAt C_tr_x2 C_tr_pb ∧
     (∃ htg0 : h_tau2_r.base (c_CanRf₁.affHom.base 0) = x₃,
       j6eRefRootSliceAnchoredTo L₃.tgtRef oldQ₃ (htg0 ▸ C_tr_tgt))) ∧
    (IsIndependentOperatorObjectV2 Λ O₁_top ∧ IsIndependentOperatorObjectV2 Λ Q₃_top ∧
     IsOpFiniteRefinementV2 O₁' O₁_top p1_tr ∧
     IsOpFiniteRefinementV2 L₃.tgtObj Q₃_top p2_tr ∧
     IsOpFiniteRefinementV2 O₁ O₁_top (r1₁ ∘ p1_tr) ∧
     IsOpFiniteRefinementV2 Q₃ Q₃_top (L₃.tgtRef ∘ p2_tr) ∧
     h4HasLocalSkyModuleDataV1 Q₃_top x₃ ∧
     h4IsOpRefinementNear Q₃ Q₃_top (L₃.tgtRef ∘ p2_tr) x₃ ∧
     c_tr_top.spin = K ∧
     c_tr_top.affHom.base = (fun u => L₃.cTo.affHom.base (c_CanRf₁.affHom.base u)) ∧
     j6eCompDomainGuard O₁' O₃' c_CanRf₁.affHom L₃.srcObj L₃.tgtObj L₃.cTo.affHom
       O₁_top Q₃_top c_tr_top.affHom p1_tr mid_tr (r2₁ ∘ mid_tr) p2_tr ∧
     (∀ a b, c_tr_top.kOp a b =
       L₃.cTo.kOp (r2₁ (mid_tr b)) (p2_tr b) ∘ c_CanRf₁.kOp (p1_tr a) (mid_tr b)) ∧
     (∀ a1 a2 b1 b2, c_tr_top.TOp a1 a2 b1 b2 =
       j6CompUnit (L₃.cTo.kOp (r2₁ (mid_tr b1)) (p2_tr b1))
         (c_CanRf₁.TOp (p1_tr a1) (p1_tr a2) (mid_tr b1) (mid_tr b2))
         (L₃.cTo.TOp (r2₁ (mid_tr b1)) (r2₁ (mid_tr b2)) (p2_tr b1) (p2_tr b2))) ∧
     (∀ a b, c_tr_top.FMod a b =
       FMod_tr (mid_tr b) (p2_tr b) ∘ c_CanRf₁.FMod (p1_tr a) (mid_tr b)) ∧
     j6eRefRootSliceAnchoredTo (r1₁ ∘ p1_tr) old₁ Cs_tr_top ∧
     (∃ htrt0 : c_tr_top.affHom.base 0 = x₃,
       j6eRefRootSliceAnchoredTo (L₃.tgtRef ∘ p2_tr) oldQ₃ (htrt0 ▸ Ct_tr_top)) ∧
     IsRootedOpPhysicalComparisonV1 O₁_top Q₃_top ρ E φ ψ c_tr_top Cs_tr_top Ct_tr_top) ∧
      h_from_top.base = id ∧ h_from_top.Vsrc = O₁_top.UY ∧
      h_from_top.f = (fun p => ((r1₁ ∘ p1_tr) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₁_top) (opToCalibratedAffine O₁) h_from_top ∧
      h_to_top.base = id ∧ h_to_top.Vtgt = Q₃_top.UY ∧
      h_to_top.fInv = (fun p => ((L₃.tgtRef ∘ p2_tr) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₃) (opToCalibratedAffine Q₃_top) h_to_top ∧
      (∀ a b z j, AtlasInChart Q₃.OY (Q₃.Q x₃ a b z) j →
        atlasCoord Q₃.phiY (Q₃.Q x₃ a b z) j ∈ h_to_top.Vsrc j) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_top) (opToCalibratedAffine Q₃_top)
        (c_tr_top.affHom, c_tr_top.spin)
        (h4CompAffHom (opToCalibratedAffine Q₃)
          (h4CompAffHom (opToCalibratedAffine O₁) h_from_top ht) h_to_top, K)) →
    (∃ (m₂ n₂ : ℕ)
      (Q₁' : IndependentOperatorTuple (Fin m₂))
      (Q₃' : IndependentOperatorTuple (Fin n₂))
      (r1₂ : Fin m₂ → Fin L₁.n) (r2₂ : Fin n₂ → Fin n₃)
      (c_CanRf₂ : OpPhysicalComparison (Fin m₂) (Fin n₂))
      (m_tr2 n_tr2 : ℕ)
      (O₁_bot : IndependentOperatorTuple (Fin m_tr2))
      (Q₃_bot : IndependentOperatorTuple (Fin n_tr2))
      (p1_tb : Fin m_tr2 → Fin L₁.m) (p2_tb : Fin n_tr2 → Fin n₂)
      (mid_tb : Fin n_tr2 → Fin m₂)
      (c_tr_bot : OpPhysicalComparison (Fin m_tr2) (Fin n_tr2))
      (k_tr_b1 k_tr_b2 : ℕ)
      (Cs_tr_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_b1) (fun _ : MPt => O₁_bot)
        (fun _ => (0 : MPt)) (fun _ a q => ((q 0, q 1), (1 : ℂ)) ∈ O₁_bot.modDom 0 a))
      (Ct_tr_bot : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k_tr_b2) (fun _ : MPt => Q₃_bot)
        (fun _ => c_tr_bot.affHom.base 0)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ Q₃_bot.modDom (c_tr_bot.affHom.base 0) b))
      (h_from_bot : CalibratedAffineHom (Fin m_tr2) ι₁)
      (h_to_bot : CalibratedAffineHom (Fin n₃) (Fin n_tr2)),
      (IsIndependentOperatorObjectV2 Λ Q₁' ∧ IsIndependentOperatorObjectV2 Λ Q₃' ∧
       IsOpFiniteRefinementV2 L₁.tgtObj Q₁' r1₂ ∧
       IsOpFiniteRefinementV2 Q₁ Q₁' (L₁.tgtRef ∘ r1₂) ∧
       IsOpFiniteRefinementV2 Q₃ Q₃' r2₂ ∧
       j6eIsAnchoredRefLift Q₁ Q₃ Q₁' Q₃' (L₁.tgtRef ∘ r1₂) r2₂
         ρ E φ ψ hCan K x₃ oldQ₁ oldQ₃ c_CanRf₂ ∧
       IsIndependentOperatorObjectV2 Λ O₁_bot ∧ IsIndependentOperatorObjectV2 Λ Q₃_bot ∧
       IsOpFiniteRefinementV2 L₁.srcObj O₁_bot p1_tb ∧
       IsOpFiniteRefinementV2 Q₃' Q₃_bot p2_tb ∧
       IsOpFiniteRefinementV2 O₁ O₁_bot (L₁.srcRef ∘ p1_tb) ∧
       IsOpFiniteRefinementV2 Q₃ Q₃_bot (r2₂ ∘ p2_tb) ∧
       h4HasLocalSkyModuleDataV1 Q₃_bot x₃ ∧
       h4IsOpRefinementNear Q₃ Q₃_bot (r2₂ ∘ p2_tb) x₃ ∧
       c_tr_bot.spin = K ∧
       c_tr_bot.affHom.base = (fun u => c_CanRf₂.affHom.base (L₁.cTo.affHom.base u)) ∧
       j6eCompDomainGuard L₁.srcObj L₁.tgtObj L₁.cTo.affHom
         Q₁' Q₃' c_CanRf₂.affHom O₁_bot Q₃_bot c_tr_bot.affHom
         p1_tb (r1₂ ∘ mid_tb) mid_tb p2_tb ∧
       (∀ a b, c_tr_bot.kOp a b =
         c_CanRf₂.kOp (mid_tb b) (p2_tb b) ∘ L₁.cTo.kOp (p1_tb a) (r1₂ (mid_tb b))) ∧
       (∀ a1 a2 b1 b2, c_tr_bot.TOp a1 a2 b1 b2 =
         j6CompUnit (c_CanRf₂.kOp (mid_tb b1) (p2_tb b1))
           (L₁.cTo.TOp (p1_tb a1) (p1_tb a2) (r1₂ (mid_tb b1)) (r1₂ (mid_tb b2)))
           (c_CanRf₂.TOp (mid_tb b1) (mid_tb b2) (p2_tb b1) (p2_tb b2))) ∧
       (∀ a b, c_tr_bot.FMod a b =
         c_CanRf₂.FMod (mid_tb b) (p2_tb b) ∘ L₁.cTo.FMod (p1_tb a) (r1₂ (mid_tb b))) ∧
       j6eRefRootSliceAnchoredTo (L₁.srcRef ∘ p1_tb) old₁ Cs_tr_bot ∧
       (∃ htrb0 : c_tr_bot.affHom.base 0 = x₃,
         j6eRefRootSliceAnchoredTo (r2₂ ∘ p2_tb) oldQ₃ (htrb0 ▸ Ct_tr_bot)) ∧
       IsRootedOpPhysicalComparisonV1 O₁_bot Q₃_bot ρ E φ ψ c_tr_bot Cs_tr_bot Ct_tr_bot) ∧
      h_from_bot.base = id ∧ h_from_bot.Vsrc = O₁_bot.UY ∧
      h_from_bot.f = (fun p => ((L₁.srcRef ∘ p1_tb) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine O₁_bot) (opToCalibratedAffine O₁) h_from_bot ∧
      h_to_bot.base = id ∧ h_to_bot.Vtgt = Q₃_bot.UY ∧
      h_to_bot.fInv = (fun p => ((r2₂ ∘ p2_tb) p.1, p.2)) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine Q₃) (opToCalibratedAffine Q₃_bot) h_to_bot ∧
      (∀ a b z j, AtlasInChart Q₃.OY (Q₃.Q x₃ a b z) j →
        atlasCoord Q₃.phiY (Q₃.Q x₃ a b z) j ∈ h_to_bot.Vsrc j) ∧
      CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁_bot) (opToCalibratedAffine Q₃_bot)
        (c_tr_bot.affHom, c_tr_bot.spin)
        (h4CompAffHom (opToCalibratedAffine Q₃)
          (h4CompAffHom (opToCalibratedAffine O₁) h_from_bot hb) h_to_bot, K)) →
    J6eNormalizedPaste Λ O₁ O₃ Q₁ Q₃ old₁ oldQ₁ x₃ old₃ oldQ₃ ρ E φ ψ K hgf hCan
      h₁ h₃ L₁ L₃ A B p q c := by
  intro ht hb hT hBtm hGerm hUp hDown
  have hRawAll : J6eAllAnchoredComparisons Λ O₁ O₃ A B p q ρ E φ ψ K hgf c x₃ old₁ old₃ :=
    compareAnchored hFinal O₁ O₃ A B p q ρ E φ ψ K hgf c x₃ old₁ old₃
    hgf0 hO₁ hO₃ hA hB hLoc hClk hrA hrB hG hRaw
  have hEq : CalibratedAffinePhysicalArrowGermEq (opToCalibratedAffine O₁)
      (opToCalibratedAffine O₃) (hgf, K) (hgf, K) :=
    ⟨hAff.2.1.1 (h := hgf) (h3c3_bot_cal hO₁) (h3c3_bot_cal hO₃)
      hG.2.2.2.2.1 hG.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl⟩
  rcases hUp with ⟨m1, n1, A11, A12, r11, r12, cCan1, hTauR, kPb, kTgt, CtrX, CtrPb, CtrT, Mtr,
    mT, nT, AT11, AT22, p1T, p2T, midT, cTop, kT1, kT2, CT1, CT2, hFromTop, hToTop, hU⟩
  have hFirst := hU.1
  have hTop := hU.2.1
  have hAdap := hFirst.2.2.2.2.2.2.2.2.2.2.1
  have hIso := hRawAll A11 A12 r11 (L₃.srcRef ∘ r12) hgf cCan1 hFirst.1 hFirst.2.1
    hFirst.2.2.1 hFirst.2.2.2.2.1 hG hEq hAdap
  let rt := r11 ∘ p1T
  let st := L₃.tgtRef ∘ p2T
  have hNormalizedUpper : J6eNormalizedUpper Λ O₁ O₃ Q₃ old₁ x₃ old₃ oldQ₃ ρ E φ ψ K
      hgf L₃ A B p q c AT11 AT22 rt st cTop :=
    ⟨m1, n1, A11, A12, r11, r12, cCan1, hTauR, kPb, kTgt, CtrX, CtrPb, CtrT, Mtr,
      p1T, p2T, midT, kT1, kT2, CT1, CT2, hFirst, hTop, rfl, rfl, hIso⟩
  have hTopBase : cTop.affHom.base = ht.base := by
    rw [hTop.2.2.2.2.2.2.2.2.2.1, hL₃, hAdap.1]
    rfl
  have hTopL : j6eIsAnchoredRefLift O₁ Q₃ AT11 AT22 rt st ρ E φ ψ ht K x₃ old₁ oldQ₃ cTop := by
    have hAnc := hTop.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases hAnc.2.1 with ⟨h0, hTgt⟩
    exact ⟨hTopBase, hTop.2.2.2.2.2.2.2.2.1, hTop.2.2.2.2.2.2.1, hTop.2.2.2.2.2.2.2.1,
      h0, ⟨hFromTop, hToTop, hU.2.2⟩, kT1, kT2, CT1, CT2, hAnc.1, hTgt, hAnc.2.2⟩
  have ht0 : ht.base 0 = x₃ := by
    change h₃.base (hgf.base 0) = x₃
    rw [h₃B, id_eq, hgf0]
  have hTopAll : J6eAllAnchoredComparisons Λ O₁ Q₃ AT11 AT22 rt st ρ E φ ψ K ht cTop x₃ old₁ oldQ₃ :=
    compareAnchored hFinal O₁ Q₃ AT11 AT22 rt st ρ E φ ψ K ht cTop x₃ old₁ oldQ₃
    ht0 hO₁ hQ₃ hTop.1 hTop.2.1 hLocQ hClkQ hTop.2.2.2.2.1 hTop.2.2.2.2.2.1 hT hTopL
  rcases hDown with ⟨m2, n2, A21, A22, r21, r22, cCan2, mB, nB, AB11, AB22,
    p1B, p2B, midB, cBot, kB1, kB2, CB1, CB2, hFromBot, hToBot, hD⟩
  have hLower := hD.1
  have hMid := hLower.2.2.2.2.2.1
  have hCanAll : J6eAllAnchoredComparisons Λ Q₁ Q₃ A21 A22 (L₁.tgtRef ∘ r21) r22 ρ E φ ψ K hCan cCan2 x₃ oldQ₁ oldQ₃ :=
    compareAnchored hFinal Q₁ Q₃ A21 A22 (L₁.tgtRef ∘ r21) r22
    ρ E φ ψ K hCan cCan2 x₃ oldQ₁ oldQ₃ hCan0 hQ₁ hQ₃ hLower.1 hLower.2.1 hLocQ hClkQ
    hLower.2.2.2.1 hLower.2.2.2.2.1 hC hMid
  let rb := L₁.srcRef ∘ p1B
  let sb := r22 ∘ p2B
  have hNormalizedLower : J6eNormalizedLower Λ O₁ Q₁ Q₃ old₁ oldQ₁ x₃ oldQ₃ ρ E φ ψ K
      hCan L₁ AB11 AB22 rb sb cBot :=
    ⟨m2, n2, A21, A22, r21, r22, cCan2, p1B, p2B, midB, kB1, kB2,
      CB1, CB2, hLower, rfl, rfl, hCanAll⟩
  have hBot := hLower.2.2.2.2.2.2
  have hBotBase : cBot.affHom.base = hb.base := by
    rw [hBot.2.2.2.2.2.2.2.2.2.1, hL₁, hMid.1]
    rfl
  have hBotL : j6eIsAnchoredRefLift O₁ Q₃ AB11 AB22 rb sb ρ E φ ψ hb K x₃ old₁ oldQ₃ cBot := by
    have hAnc := hBot.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rcases hAnc.2.1 with ⟨h0, hTgt⟩
    exact ⟨hBotBase, hBot.2.2.2.2.2.2.2.2.1, hBot.2.2.2.2.2.2.1, hBot.2.2.2.2.2.2.2.1,
      h0, ⟨hFromBot, hToBot, hD.2⟩, kB1, kB2, CB1, CB2, hAnc.1, hTgt, hAnc.2.2⟩
  exact ⟨mT, nT, mB, nB, AT11, AT22, AB11, AB22, rt, st, rb, sb, cTop, cBot,
    hNormalizedUpper, hNormalizedLower, hTopL, hBotL,
    hTopAll AB11 AB22 rb sb hb cBot hBot.1 hBot.2.1 hBot.2.2.2.2.1 hBot.2.2.2.2.2.1
      hBtm hGerm hBotL, hTopAll⟩

private theorem h3d_prefix_middle_window {φ₂ ψ₂ ψ₃ G : Point → Point} {r : ℝ}
    {W : Set MPt} (hWo : IsOpen W) (h0W : (0 : MPt) ∈ W)
    (hφ₂ : ContinuousAt φ₂ 0) (hφ20 : φ₂ 0 = 0)
    (hG : ContinuousAt G 0) (hψ₃ : ContinuousAt ψ₃ (G 0))
    (hy : ψ₃ (G 0) ∈ Metric.ball (0 : Point) r) :
    ∃ δ > 0, ∀ x : MPt, ψ₂ x ∈ Metric.ball (0 : Point) δ →
      φ₂ (ψ₂ x) = x → x ∈ W ∧ ψ₃ (G x) ∈ Metric.ball (0 : Point) r := by
  let W' : Set MPt := W ∩ (ψ₃ ∘ G) ⁻¹' Metric.ball (0 : Point) r
  have hW' : W' ∈ 𝓝 (0 : MPt) :=
    Filter.inter_mem (hWo.mem_nhds h0W)
      ((hψ₃.comp hG).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hy))
  have hpre : φ₂ ⁻¹' W' ∈ 𝓝 (0 : Point) :=
    hφ₂.preimage_mem_nhds (by rw [hφ20]; exact hW')
  obtain ⟨z, hz, hsub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨z, hz, fun x hx hInv => ?_⟩
  have hx' : φ₂ (ψ₂ x) ∈ W' := hsub hx
  rw [hInv] at hx'
  exact hx'

theorem S_j_6e_h3d_clause_3a_normalized_composite_v2_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (h3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (h3b4 : T_j_6e_h3b4_moving_bottom_path_v1)
    (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (h83pb : T_8_3_ray_affine_pullback_v1)
    (hj6a : T_j_6a_curved_lt_bundle_and_beta_v1)
    (hUpper : T_j_6e_h3d_normalized_upper_path_v2)
    (hFinal : T_j_6e_h3d_exact_final_common_refinement_v1)
    (hPrefix : T_j_6e_h3d_classical_prefix_exact_integrated_v1) :
    T_j_6e_h3d_clause_3a_normalized_composite_v2 := by
  intro Can β hCan hβ Λ ι₃ α₃ _ _ O₃ root₃ hO₃ B₃ M₃
  have hB₃ := hβ Λ O₃ root₃ hO₃
  have hM₃ := hCan Λ B₃.gE B₃.hgE
  have hQ₃ : IsIndependentOperatorObjectV2 Λ M₃.Q_can := hM₃.2.2.1.2.2.2.2.2.2.1
  have hRecQ₃ : CalibratedAffineRecovers (opToCalibratedAffine M₃.Q_can) B₃.gE := hM₃.2.2.2.2.1
  have hB₃base : B₃.data.h_beta.base = id := hB₃.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases hB₃.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨h03, _, hLeg₃, _⟩
  have hB₃tail := hB₃.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := hB₃tail.1
  have h0W := hB₃tail.2.1
  rcases hB₃tail.2.2.2.1 with ⟨fO, hFlatO, hAnO⟩
  have hρ := hB₃tail.2.2.2.2.2.1
  have hAdmO := hB₃tail.2.2.2.2.2.2.2.1
  have hAdmSrc := hB₃tail.2.2.2.2.2.2.2.2.1
  have hAdm₃ := hB₃tail.2.2.2.2.2.2.2.2.2.1
  have hAdmTgt := hB₃tail.2.2.2.2.2.2.2.2.2.2
  rcases hj6a.2.2.2.2.2 Λ (Fin M₃.n_can) M₃.Q_can B₃.gE hQ₃ hRecQ₃ B₃.hgE with
    ⟨κT, hfinT, _, ST, _, _, _, _, _, _, hRT⟩
  let := hfinT
  rcases h83pb.1 Λ κT hfinT ST hRT.1.1 B₃.gE hRT.1.2.1 M₃.hN_can B₃.data.ρ_O
      M₃.E_can M₃.φ_can M₃.ψ_can hAdm₃.1 with ⟨ρRay, _, _, hRayAdm⟩
  obtain ⟨WT, dT, hWT, h0WT, hpT, _, hUp⟩ :=
    hUpper O₃ M₃.Q_can root₃ (M₃.oldQ_can 0 h03) B₃.data.h_beta B₃.data.h_betaInv B₃.data.betaLeg
      ST B₃.gE M₃.hN_can B₃.data.ρ_O B₃.data.ρ_O ρRay M₃.E_can M₃.φ_can M₃.ψ_can B₃.data.W_beta
      hO₃ hQ₃ hB₃base hLeg₃ hρ hAdmO hAdmSrc hAdm₃ hAdmTgt hRT.1.1 hRT.1.2.1 hRayAdm hW h0W
      (fun x hx => ⟨B₃.data.W_beta, fO, hW.mem_nhds hx, hW, hFlatO, hAnO⟩)
  obtain ⟨dB, hpB, _, hDown⟩ := realizeBottom h57 h3a1 h3b2 h3b4 M₃.Q_can ST B₃.gE M₃.hN_can
    B₃.data.ρ_O ρRay M₃.E_can M₃.φ_can M₃.ψ_can B₃.data.W_beta M₃.f_can
    hQ₃ hρ hAdm₃ hRT.1.1 hRT.1.2.1 hRayAdm hW h0W
    (fun x hx => hM₃.2.2.2.2.2.2.2.2.1 x (hB₃tail.2.2.1 hx))
    (fun I z hz => (hM₃.2.2.2.2.2.2.2.2.2.1 I z hz).mono hB₃tail.2.2.1)
  have hWnd : M₃.φ_can ⁻¹' (WT ∩ B₃.data.W_beta) ∈ 𝓝 (0 : Point) :=
    hAdm₃.1.2.2.1.continuousAt.preimage_mem_nhds
      (by rw [hAdm₃.1.2.2.2.1]; exact (hWT.inter hW).mem_nhds ⟨h0WT, h0W⟩)
  obtain ⟨dW, hpW, hSub⟩ := Metric.mem_nhds_iff.mp hWnd
  obtain ⟨dP, hpP, hPle, hAtG⟩ := hPrefix Can β hCan hβ Λ O₃ root₃ hO₃
  let d := min dT (min dB dW)
  have hdT : d ≤ dT := min_le_left _ _
  have hdB : d ≤ dB := (min_le_right _ _).trans (min_le_left _ _)
  have hdW : d ≤ dW := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min dP d, lt_min hpP (lt_min hpT (lt_min hpB hpW)), (min_le_left _ _).trans hPle, ?_⟩
  intro ι₂ α₂ γ₂ γ₃ α₃' _ _ _ _ _ O₂ root₂ hO₂ g oldO₃_y3 _r2g _r3g C2_g C3_g
    B₂ M₂ y₃ hy hAn2g hAn3g hg
  obtain ⟨eP, heP, hePle, hAtF⟩ := hAtG O₂ root₂ hO₂ g oldO₃_y3 C2_g C3_g
    (Metric.ball_subset_ball (min_le_left _ _) hy) hAn2g hAn3g hg
  have hB₂ := hβ Λ O₂ root₂ hO₂
  have hAdm₂ := hB₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hψ₃ : ContinuousAt M₃.ψ_can y₃ := by
    have h := (hAdm₃.1.2.2.2.2.2.2.2.2.2.2 (M₃.ψ_can y₃) hg.1.2.1).2.1.continuousAt
    rw [hg.1.2.2.1] at h
    exact h
  obtain ⟨eX, heXpos, hXF⟩ := h3d_prefix_middle_window (ψ₂ := M₂.ψ_can)
    isOpen_univ (mem_univ _) hAdm₂.1.2.2.1.continuousAt hAdm₂.1.2.2.2.1
    hg.1.1.continuousAt hψ₃ (Metric.ball_subset_ball (min_le_right _ _) hy)
  refine ⟨min eP eX, lt_min heP heXpos, (min_le_left _ _).trans hePle, ?_⟩
  intro ι₁ α₁ σ₁ σ₂ α₂' α₃'' _ _ _ _ _ _ O₁ root₁ hO₁ f oldO₂_x2 oldO₃_x3 _r1f _r2f C1_f C2_f
    B₁ M₁ x₂ x₃ C_O₁ C_O₂ C_O₃ C_Q₁ C_Q₂ C_Q₃ hx hAn1f hAn2f hf
  have hxD : M₃.ψ_can x₃ ∈ Metric.ball (0 : Point) d :=
    (hXF x₂ (Metric.ball_subset_ball (min_le_right _ _) hx) hf.1.2.2.1).2
  obtain ⟨K, hF, hG, H, h01, h02, hx2, hy3, hx₂₀, hy₃₀, hx₃₀, hPre⟩ :=
    hAtF O₁ root₁ hO₁ f oldO₂_x2 oldO₃_x3 C1_f C2_f
      (Metric.ball_subset_ball (min_le_left _ _) hx) hAn1f hAn2f hf
  have hSpin := hPre.1
  have hPre := hPre.2
  have hFbase := hPre.1
  have hPre := hPre.2
  have hGbase := hPre.1
  have hPre := hPre.2
  have hHbase := hPre.1
  have hPre := hPre.2
  have hFSq := hPre.1
  have hPre := hPre.2
  have hGSq := hPre.1
  have hPre := hPre.2
  have hH := hPre.1
  have hPre := hPre.2
  have hPhys := hPre.1
  have hPre := hPre.2
  have hCanGerm := hPre.1
  have hPre := hPre.2
  have hMixed := hPre.1
  have hPre := hPre.2
  have hRawPhys := hPre.1
  have hPre := hPre.2
  have hTop := hPre.1
  have hPre := hPre.2
  have hBot := hPre.1
  have hPre := hPre.2
  have hKeep2 := hPre.1
  have hPre := hPre.2
  have hKeep3 := hPre.1
  have hPre := hPre.2
  have hKeepX := hPre.1
  have hPre := hPre.2
  have hRawRooted := hPre
  have hB₁ := hβ Λ O₁ root₁ hO₁
  have hM₁ := hCan Λ B₁.gE B₁.hgE
  have hQ₁ : IsIndependentOperatorObjectV2 Λ M₁.Q_can := hM₁.2.2.1.2.2.2.2.2.2.1
  rcases hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with ⟨_, _, hLeg₁, _⟩
  have hβ₁ := hB₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rcases hj6a.2.2.2.2.2 Λ ι₁ O₁ B₁.gE hO₁ hB₁.1 B₁.hgE with
    ⟨κS, hfinS, _, SS, _, _, _, _, _, _, hRS⟩
  let := hfinS
  let hgf := h4CompAffHom C_O₂ f.affHom g.affHom
  let hCG := h4CompAffHom C_Q₂ hF hG
  have hCG0 : hCG.base 0 = x₃ := by
    change hG.base (hF.base 0) = g.affHom.base (f.affHom.base 0)
    rw [hFbase, hGbase]
  have hxW : x₃ ∈ WT ∩ B₃.data.W_beta := by
    have hφψ : M₃.φ_can (M₃.ψ_can x₃) = x₃ := hRawPhys.2.2.1
    rw [← hφψ]
    exact hSub (Metric.ball_subset_ball hdW hxD)
  have hLoc := hB₃tail.2.2.2.2.1 x₃ hxW.2
  have hLocQ := hM₃.2.2.2.2.2.2.2.2.1 x₃ hx₃₀
  have hPb := (hAdmSrc.2 hgf.base K hRawPhys.1 hRawPhys.2.1
    hRawPhys.2.2.1 hRawPhys.2.2.2.1).1
  have hUpX := hUp O₁ root₁ hgf oldO₃_x3 (M₃.oldQ_can x₃ hx₃₀) SS B₁.gE K hO₁ hB₁.1
    hRS.1.1 hRS.1.2.1 hxW.1 (Metric.ball_subset_ball hdT hxD) hLoc.1 hLocQ.1 hPb hRawPhys hTop
  have hDownX := hDown (β₂ := Fin M₃.n_can) O₁ M₁.Q_can root₁ (M₁.oldQ_can 0 h01)
    B₁.data.h_beta B₁.data.h_betaInv B₁.data.betaLeg hO₁ hQ₁
    hβ₁.1 hβ₁.2.1 hβ₁.2.2.1 hβ₁.2.2.2.1 hLeg₁ hCG SS B₁.gE K
  dsimp only at hDownX
  rw [hCG0] at hDownX
  have hDownY := hDownX (M₃.oldQ_can x₃ hx₃₀) hB₁.1 hRS.1.1 hRS.1.2.1
    (Metric.ball_subset_ball hdB hxD) hPhys
  rcases hRawRooted with ⟨C2pb, k3, C3, M, m, n, A, B, p, q, mid, c, hRaw⟩
  have hPaste := finishMixed hFinal hAff Λ O₁ O₃ M₁.Q_can M₃.Q_can
    root₁ (M₁.oldQ_can 0 h01) x₃ oldO₃_x3 (M₃.oldQ_can x₃ hx₃₀)
    B₃.data.ρ_O M₃.E_can M₃.φ_can M₃.ψ_can K hgf hCG B₁.data.h_beta B₃.data.h_beta
    B₁.data.betaLeg B₃.data.betaLeg A B p q c hO₁ hQ₁ hO₃ hQ₃
    hLeg₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLeg₃.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hB₃base rfl hCG0 hLoc.1 hLoc.2.1 hLocQ.1 hLocQ.2.1
    hRaw.2.2.1 hRaw.2.2.2.1 hRaw.2.2.2.2.1 hRaw.2.2.2.2.2.1 hRaw.2.2.2.2.2.2.1
    hRawPhys hPhys hTop hBot hMixed hUpX hDownY.2.2
  exact ⟨K, hF, hG, H, h01, h02, hx2, hy3, hx₂₀, hy₃₀, hx₃₀, hSpin, hFbase, hGbase, hHbase,
    hFSq, hGSq, hH, hPhys, hCanGerm, hMixed, hRawPhys, hTop, hBot, hKeep2, hKeep3, hKeepX,
    C2pb, k3, C3, M, m, n, A, B, p, q, mid, c, hRaw, hPaste⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
