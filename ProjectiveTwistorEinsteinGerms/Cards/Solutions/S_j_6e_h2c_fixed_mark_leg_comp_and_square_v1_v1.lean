module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2b_guarded_common_ref_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c1b_bridged_leg_comp_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h2c_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h2c_anc_motive {ι α₀ : Type} [Fintype α₀] {n k : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin n)} {r : Fin n → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0} {y : MPt} (hy : y = 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => O') (fun _ => y)
      (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b))
    (hA : j6eRefRootSliceAnchoredTo r old (hy ▸ N)) :
    j6eRefRootSliceAnchoredTo r old
      (@Eq.rec MPt y (fun x _ => H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => O')
        (fun _ => x) (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b))
        N 0 hy) := by
  subst hy; exact hA

private lemma h2c_anc_cast {ι α₀ : Type} [Fintype α₀] {n k : ℕ}
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple (Fin n)} {r : Fin n → ι}
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O 0}
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := Fin k) (fun _ : MPt => O') (fun _ => (0 : MPt))
      (fun (_ : MPt) (b : Fin n) (q : H3ModQ) => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom 0 b))
    {y : MPt} (hy : y = 0) (hA : j6eRefRootSliceAnchoredTo r old N) :
    j6eRefRootSliceAnchoredTo r old (hy ▸ (hy.symm ▸ N)) := by
  subst hy; exact hA

theorem S_j_6e_h2c_fixed_mark_leg_comp_and_square_v1_v1
    (hAffComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hh2b : T_j_6e_h2b_guarded_common_ref_v1)
    (hh2c1b : T_j_6e_h2c1b_bridged_leg_comp_v1) :
    T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1 := by
  constructor
  · intro Λ ι₁ ι₂ ι₃ α₁ α₂ α₃ _ _ _ O₁ O₂ O₃ h₁ g₁ h₂ g₂ h₃ g₃ old₁ old₂ old₃ L₁ L₂ L₃
      hO₁ hO₂ hO₃ hh₁ hg₁ hh₂ hg₂ hh₃ hg₃ hBase hL₁ hL₂ hL₃
    rcases hh2c1b Λ O₁ O₂ O₃ h₁ g₁ h₂ g₂ old₁ old₂ old₃ L₁ L₂
        hO₁ hO₂ hO₃ hh₁ hg₁ hh₂ hg₂ hL₁ hL₂ with
      ⟨m_comp, n_comp, O₁_comp, O₃_comp, p_s, mid₁, mid₂, p_t, h_from_comp, h_to_comp, c_comp,
       kS_comp, kT_comp, Cs_comp, Ct_comp, hComp0, hC⟩
    have hL3b := hL₃.2.2.2.2.2.2.2.2.2.2
    have hL3c := hL3b.2.2.2.2.2.2.2.2.2
    have hL3d := hL3c.2.2.2.2.2.2.2.2.2
    have hL3e := hL3d.2.2.2.2.2.2.2.2.2.2
    rcases hL3e.2.2.2.2 with ⟨h3To0, _, hR3To, _⟩
    have hCompAff := hAffComp Λ _ _ _ _ (opToCalibratedAffine O₂) (opToCalibratedAffine O₃)
      h₁ h₂ (h2c_cal hO₁) (h2c_cal hO₂) (h2c_cal hO₃) hh₁ hh₂
    have hC1 := hC.2.2.2.2.2.2
    have hC2 := hC1.2.2.2.2.2.2.2.2
    rcases hh2b Λ O₁ O₃ O₁_comp O₃_comp L₃.srcObj L₃.tgtObj
        (L₁.srcRef ∘ p_s) (L₂.tgtRef ∘ p_t) L₃.srcRef L₃.tgtRef
        h_from_comp h_to_comp L₃.h_from_src L₃.h_to_tgt
        (h4CompAffHom (opToCalibratedAffine O₂) h₁ h₂) h₃
        c_comp L₃.cTo old₁ old₃ Cs_comp Ct_comp L₃.N1 (h3To0.symm ▸ L₃.N2) hComp0 h3To0
        hO₁ hO₃ hC.1 hC.2.1 hL₃.1 hL₃.2.1 hC.2.2.2.2.1 hC.2.2.2.2.2.1 hL₃.2.2.1 hL₃.2.2.2.1
        hC1.1 hC1.2.1 hC1.2.2.1 hC1.2.2.2.1 hC1.2.2.2.2.1 hC1.2.2.2.2.2.1 hC1.2.2.2.2.2.2.1 hC1.2.2.2.2.2.2.2.1
        hL3b.1 hL3b.2.1 hL3b.2.2.1 hL3b.2.2.2.1 hL3c.2.2.2.2.1 hL3c.2.2.2.2.2.1 hL3c.2.2.2.2.2.2.1 hL3c.2.2.2.2.2.2.2.1
        hCompAff hh₃ hBase hC2.1 hL3d.2.2.2.2.1 hC2.2.2.1 hL3e.1
        hC2.2.2.2.2.2.2.2.1 (h2c_anc_motive hComp0 Ct_comp hC2.2.2.2.2.2.2.2.2.1)
        hL3d.2.2.1 (h2c_anc_motive h3To0 (h3To0.symm ▸ L₃.N2) (h2c_anc_cast L₃.N2 h3To0 hL3d.2.2.2.1))
        hC2.2.2.2.2.2.2.2.2.2 hR3To with
      ⟨mC, nC, O₁_C, O₃_C, p1A, p2A, p1B, p2B, c_comp_C, c_L3_C, kSC, kTC, Cs_C, Ct_C, hCompC0, hL3C0, hB⟩
    exact ⟨m_comp, n_comp, mC, nC, O₁_comp, O₃_comp, p_s, mid₁, mid₂, p_t, c_comp,
      kS_comp, kT_comp, Cs_comp, Ct_comp, O₁_C, O₃_C, p1A, p2A, p1B, p2B, c_comp_C, c_L3_C,
      kSC, kTC, Cs_C, Ct_C, hCompC0, hL3C0,
      ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
       hC2.1, hC2.2.1, hC2.2.2.2.1, hC2.2.2.2.2.1, hC2.2.2.2.2.2.1, hC2.2.2.2.2.2.2.1,
       hC2.2.2.2.2.2.2.2.1, ⟨hComp0, hC2.2.2.2.2.2.2.2.2.1⟩, hC2.2.2.2.2.2.2.2.2.2⟩,
      hB⟩
  · intro Λ ι₁ ι₂ κ₁ κ₂ α₁ α₂ β₁ β₂ _ _ _ _ O₁ O₂ Q₁ Q₂
      h_top g_top h_bot g_bot h_left g_left h_right g_right old₁ old₂ oldQ₁ oldQ₂
      L_top L_bot L_left L_right hO₁ hO₂ hQ₁ hQ₂
      hht hgt hhb hgb hhl hgl hhr hgr hBase hLt hLb hLl hLr
    rcases hh2c1b Λ O₁ O₂ Q₂ h_top g_top h_right g_right old₁ old₂ oldQ₂ L_top L_right
        hO₁ hO₂ hQ₂ hht hgt hhr hgr hLt hLr with
      ⟨m_top, n_top, O₁_top, Q₂_top, p1_top, mid_t1, mid_t2, p2_top, h_from_top, h_to_top, c_top,
       kS_top, kT_top, Cs_top, Ct_top, hTop0, hT⟩
    rcases hh2c1b Λ O₁ Q₁ Q₂ h_left g_left h_bot g_bot old₁ oldQ₁ oldQ₂ L_left L_bot
        hO₁ hQ₁ hQ₂ hhl hgl hhb hgb hLl hLb with
      ⟨m_bot, n_bot, O₁_bot, Q₂_bot, p1_bot, mid_b1, mid_b2, p2_bot, h_from_bot, h_to_bot, c_bot,
       kS_bot, kT_bot, Cs_bot, Ct_bot, hBot0, hBo⟩
    have hTopAff := hAffComp Λ _ _ _ _ (opToCalibratedAffine O₂) (opToCalibratedAffine Q₂)
      h_top h_right (h2c_cal hO₁) (h2c_cal hO₂) (h2c_cal hQ₂) hht hhr
    have hBotAff := hAffComp Λ _ _ _ _ (opToCalibratedAffine Q₁) (opToCalibratedAffine Q₂)
      h_left h_bot (h2c_cal hO₁) (h2c_cal hQ₁) (h2c_cal hQ₂) hhl hhb
    have hT1 := hT.2.2.2.2.2.2; have hT2 := hT1.2.2.2.2.2.2.2.2
    have hBo1 := hBo.2.2.2.2.2.2; have hBo2 := hBo1.2.2.2.2.2.2.2.2
    rcases hh2b Λ O₁ Q₂ O₁_top Q₂_top O₁_bot Q₂_bot
        (L_top.srcRef ∘ p1_top) (L_right.tgtRef ∘ p2_top) (L_left.srcRef ∘ p1_bot) (L_bot.tgtRef ∘ p2_bot)
        h_from_top h_to_top h_from_bot h_to_bot
        (h4CompAffHom (opToCalibratedAffine O₂) h_top h_right)
        (h4CompAffHom (opToCalibratedAffine Q₁) h_left h_bot)
        c_top c_bot old₁ oldQ₂ Cs_top Ct_top Cs_bot Ct_bot hTop0 hBot0
        hO₁ hQ₂ hT.1 hT.2.1 hBo.1 hBo.2.1
        hT.2.2.2.2.1 hT.2.2.2.2.2.1 hBo.2.2.2.2.1 hBo.2.2.2.2.2.1
        hT1.1 hT1.2.1 hT1.2.2.1 hT1.2.2.2.1 hT1.2.2.2.2.1 hT1.2.2.2.2.2.1 hT1.2.2.2.2.2.2.1 hT1.2.2.2.2.2.2.2.1
        hBo1.1 hBo1.2.1 hBo1.2.2.1 hBo1.2.2.2.1 hBo1.2.2.2.2.1 hBo1.2.2.2.2.2.1 hBo1.2.2.2.2.2.2.1 hBo1.2.2.2.2.2.2.2.1
        hTopAff hBotAff hBase hT2.1 hBo2.1 hT2.2.2.1 hBo2.2.2.1
        hT2.2.2.2.2.2.2.2.1 (h2c_anc_motive hTop0 Ct_top hT2.2.2.2.2.2.2.2.2.1) hBo2.2.2.2.2.2.2.2.1 (h2c_anc_motive hBot0 Ct_bot hBo2.2.2.2.2.2.2.2.2.1)
        hT2.2.2.2.2.2.2.2.2.2 hBo2.2.2.2.2.2.2.2.2.2 with
      ⟨mC, nC, O₁_C, Q₂_C, q1_top, q2_top, q1_bot, q2_bot, c_top_C, c_bot_C, kSC, kTC, Cs_C, Ct_C, hTopC0, hBotC0, hB⟩
    exact ⟨m_top, n_top, m_bot, n_bot, mC, nC,
      O₁_top, Q₂_top, p1_top, mid_t1, mid_t2, p2_top, c_top, kS_top, kT_top, Cs_top, Ct_top,
      O₁_bot, Q₂_bot, p1_bot, mid_b1, mid_b2, p2_bot, c_bot, kS_bot, kT_bot, Cs_bot, Ct_bot,
      O₁_C, Q₂_C, q1_top, q2_top, q1_bot, q2_bot, c_top_C, c_bot_C, kSC, kTC, Cs_C, Ct_C, hTopC0, hBotC0,
      ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1,
       hT2.1, hT2.2.1, hT2.2.2.2.1, hT2.2.2.2.2.1, hT2.2.2.2.2.2.1, hT2.2.2.2.2.2.2.1,
       hT2.2.2.2.2.2.2.2.1, ⟨hTop0, hT2.2.2.2.2.2.2.2.2.1⟩, hT2.2.2.2.2.2.2.2.2.2⟩,
      ⟨hBo.1, hBo.2.1, hBo.2.2.1, hBo.2.2.2.1, hBo.2.2.2.2.1, hBo.2.2.2.2.2.1,
       hBo2.1, hBo2.2.1, hBo2.2.2.2.1, hBo2.2.2.2.2.1, hBo2.2.2.2.2.2.1, hBo2.2.2.2.2.2.2.1,
       hBo2.2.2.2.2.2.2.2.1, ⟨hBot0, hBo2.2.2.2.2.2.2.2.2.1⟩, hBo2.2.2.2.2.2.2.2.2.2⟩,
      hB⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
