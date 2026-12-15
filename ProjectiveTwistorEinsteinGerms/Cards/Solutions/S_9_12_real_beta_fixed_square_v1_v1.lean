module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_mark_canonical_affine_composition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2a2_fixed_mark_leg_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_conjugate_original_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_real_beta_fixed_square_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

private lemma mixed_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma mixed_conj_base {ι κ : Type} {f : CalibratedAffineHom ι κ}
    (hf : f.base = id) : (conjCalibratedAffineHom f).base = id := by
  have hσ (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
    funext i
    simp [LorentzWavePair.sigma]
  funext x
  simp [conjCalibratedAffineHom, conjBaseMap, hf, hσ]

private lemma mixed_germ (hRec : T_5_7_affine_recognition_v1)
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    {Λ : ℂ} {ι κ : Type} {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    (hC : IsCalibratedAffineObject Λ C) (hD : IsCalibratedAffineObject Λ D)
    {f g : CalibratedAffineHom ι κ}
    (hf : IsCalibratedAffineComparison C D f) (hg : IsCalibratedAffineComparison C D g)
    (he : f.base =ᶠ[𝓝 (0 : MPt)] g.base) : CalibratedAffineComparisonGermEq C D f g := by
  obtain ⟨u, _, _, _, _, _, _, _, _, hu, _⟩ := hCal.1.2.1 Λ ι C hC
  obtain ⟨v, _, _, _, _, _, _, _, _, hv, _⟩ := hCal.1.2.1 Λ κ D hD
  exact (hRec.2.2.1 Λ ι κ C D hC hD u v hu hv).2.2 f g hf hg he

-- Project the affine maps and the actual rooted leg together, so that
-- the right edge has the original endpoint atlas of this beta entry.
private lemma mixed_beta_data {Λ : ℂ} {ι α : Type} [Fintype α]
    {Can : J6eCanonicalModelAssignment} {O : IndependentOperatorTuple ι}
    {r : H4OriginalRootAtEndpointV1 (α := α) O 0}
    (B : J6eObjectBetaEntry Λ O r Can) (hB : IsValidJ6eObjectBetaEntry Λ O r Can B) :
    let M := Can Λ B.gE B.hgE
    let C := opToCalibratedAffine O
    let D := opToCalibratedAffine M.Q_can
    IsCalibratedAffineComparison C D B.data.h_beta ∧ B.data.h_beta.base = id ∧
    IsCalibratedAffineComparison D C B.data.h_betaInv ∧ B.data.h_betaInv.base = id ∧
    ∃ h0 : (0 : MPt) ∈ M.W_can, IsValidJ6eFixedMarkLegData Λ O M.Q_can
      B.data.h_beta B.data.h_betaInv r (M.oldQ_can 0 h0) B.data.betaLeg := by
  have e := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨h0, _, hLeg, _⟩ := e.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, h0, hLeg⟩

private lemma mixed_square_at
    (hRec : T_5_7_affine_recognition_v1)
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hConj : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hLeg : T_j_6e_h2a2_fixed_mark_leg_v1)
    (hSq : T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1)
    {Can : J6eCanonicalModelAssignment} {Λ Λbar : ℂ} (hΛ : Λbar = star Λ)
    {ι κ α γ : Type} [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {Obar : IndependentOperatorTuple κ}
    {root : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {rootbar : H4OriginalRootAtEndpointV1 (α := γ) Obar 0}
    (hO : IsIndependentOperatorObjectV2 Λ O) (hObar : IsIndependentOperatorObjectV2 Λbar Obar)
    (B : J6eObjectBetaEntry Λ O root Can)
    (Bbar : J6eObjectBetaEntry Λbar Obar rootbar Can)
    (hM : IsValidJ6eCanonicalModelData Λ B.gE (Can Λ B.gE B.hgE))
    (hMbar : IsValidJ6eCanonicalModelData Λbar Bbar.gE (Can Λbar Bbar.gE Bbar.hgE))
    (hB : IsValidJ6eObjectBetaEntry Λ O root Can B)
    (hBbar : IsValidJ6eObjectBetaEntry Λbar Obar rootbar Can Bbar)
    (rc : H4OriginalRootAtEndpointV1 (α := γ) (conjOpTuple Obar) 0)
    (rcQ : H4OriginalRootAtEndpointV1 (α := Fin (Can Λbar Bbar.gE Bbar.hgE).n_can)
      (conjOpTuple (Can Λbar Bbar.gE Bbar.hgE).Q_can) 0)
    (J_orig : CalibratedAffineHom ι κ) (J_orig_bar : CalibratedAffineHom κ ι)
    (hJ : IsCalibratedAffineComparison (opToCalibratedAffine O)
      (conjCalibratedAffineTuple (opToCalibratedAffine Obar)) J_orig)
    (hRev : IsCalibratedAffineComparison (conjCalibratedAffineTuple (opToCalibratedAffine Obar))
      (opToCalibratedAffine O) (conjCalibratedAffineHom J_orig_bar))
    (hRevJ : (fun x : MPt => (conjCalibratedAffineHom J_orig_bar).base (J_orig.base x))
      =ᶠ[𝓝 (0 : MPt)] id)
    (hJRev : (fun x : MPt => J_orig.base ((conjCalibratedAffineHom J_orig_bar).base x))
      =ᶠ[𝓝 (0 : MPt)] id) :
    Thm912RealBetaFixedSquareAtV1 B Bbar rc rcQ J_orig J_orig_bar := by
  let M := Can Λ B.gE B.hgE
  let Mbar := Can Λbar Bbar.gE Bbar.hgE
  let O₁ := conjOpTuple Obar
  let Q₁ := conjOpTuple Mbar.Q_can
  let Q₂ := M.Q_can
  let C₁ := opToCalibratedAffine O₁
  let C₂ := opToCalibratedAffine O
  let D₁ := opToCalibratedAffine Q₁
  let D₂ := opToCalibratedAffine Q₂
  let J_rev := conjCalibratedAffineHom J_orig_bar
  let left := conjCalibratedAffineHom Bbar.data.h_beta
  let leftInv := conjCalibratedAffineHom Bbar.data.h_betaInv
  let bot := h4CompAffHom C₂ (h4CompAffHom C₁ leftInv J_rev) B.data.h_beta
  let botInv := h4CompAffHom C₁ (h4CompAffHom C₂ B.data.h_betaInv J_orig) left
  have hΛ' : star Λbar = Λ := by rw [hΛ, star_star]
  have hO₁ : IsIndependentOperatorObjectV2 Λ O₁ := hΛ' ▸ hConj.1 hObar
  have hQbar : IsIndependentOperatorObjectV2 Λbar Mbar.Q_can := hMbar.2.2.1.2.2.2.2.2.2.1
  have hQ₁ : IsIndependentOperatorObjectV2 Λ Q₁ := hΛ' ▸ hConj.1 hQbar
  have hQ₂ : IsIndependentOperatorObjectV2 Λ Q₂ := hM.2.2.1.2.2.2.2.2.2.1
  have hC₁ : IsCalibratedAffineObject Λ C₁ := mixed_cal hO₁
  have hC₂ : IsCalibratedAffineObject Λ C₂ := mixed_cal hO
  have hD₁ : IsCalibratedAffineObject Λ D₁ := mixed_cal hQ₁
  have hD₂ : IsCalibratedAffineObject Λ D₂ := mixed_cal hQ₂
  obtain ⟨hR, hRb, hRi, hRib, h0, hRL⟩ := mixed_beta_data B hB
  obtain ⟨hBar, hBarb, hBari, hBarib, _⟩ := mixed_beta_data Bbar hBbar
  let oldQ := M.oldQ_can 0 h0
  have hL : IsCalibratedAffineComparison C₁ D₁ left :=
    hCal.2.2.2.2.2.2.1 κ (Fin Mbar.n_can) (opToCalibratedAffine Obar)
      (opToCalibratedAffine Mbar.Q_can) Bbar.data.h_beta hBar
  have hLi : IsCalibratedAffineComparison D₁ C₁ leftInv :=
    hCal.2.2.2.2.2.2.1 (Fin Mbar.n_can) κ (opToCalibratedAffine Mbar.Q_can)
      (opToCalibratedAffine Obar) Bbar.data.h_betaInv hBari
  have hLb : left.base = id := mixed_conj_base hBarb
  have hLib : leftInv.base = id := mixed_conj_base hBarib
  -- Compose on the actual chart domains. Only the base calculations
  -- below use cancellation by literal identities.
  have hBot : IsCalibratedAffineComparison D₁ D₂ bot :=
    hComp Λ _ _ _ D₁ C₂ D₂ _ _ hD₁ hC₂ hD₂
      (hComp Λ _ _ _ D₁ C₁ C₂ leftInv J_rev hD₁ hC₁ hC₂ hLi hRev) hR
  have hBoti : IsCalibratedAffineComparison D₂ D₁ botInv :=
    hComp Λ _ _ _ D₂ C₁ D₁ _ _ hD₂ hC₁ hD₁
      (hComp Λ _ _ _ D₂ C₂ C₁ B.data.h_betaInv J_orig hD₂ hC₂ hC₁ hRi hJ) hL
  have hBotb : bot.base = J_rev.base := by
    funext x
    change B.data.h_beta.base (J_rev.base (leftInv.base x)) = J_rev.base x
    simp only [hRb, hLib, id_eq]
  have hBotib : botInv.base = J_orig.base := by
    funext x
    change left.base (J_orig.base (B.data.h_betaInv.base x)) = J_orig.base x
    simp only [hLb, hRib, id_eq]
  have hRT₁ : (botInv.base ∘ bot.base) =ᶠ[𝓝 (0 : MPt)] id := by
    rw [hBotib, hBotb]
    exact hJRev
  have hRT₂ : (bot.base ∘ botInv.base) =ᶠ[𝓝 (0 : MPt)] id := by
    rw [hBotb, hBotib]
    exact hRevJ
  have hPath : (fun x => B.data.h_beta.base (J_rev.base x)) =ᶠ[𝓝 (0 : MPt)]
      (fun x => bot.base (left.base x)) :=
    Eventually.of_forall fun x => by simp only [hRb, hLb, hBotb, id_eq]
  have hPath' : (fun x => left.base (J_orig.base x)) =ᶠ[𝓝 (0 : MPt)]
      (fun x => botInv.base (B.data.h_beta.base x)) :=
    Eventually.of_forall fun x => by simp only [hRb, hLb, hBotib, id_eq]
  obtain ⟨Lt, ht, _⟩ :=
    hLeg.1 Λ O₁ O J_rev J_orig rc root hO₁ hO hRev hJ hJRev hRevJ
  obtain ⟨Lb, hb, _⟩ :=
    hLeg.1 Λ Q₁ Q₂ bot botInv rcQ oldQ hQ₁ hQ₂ hBot hBoti hRT₁ hRT₂
  obtain ⟨Ll, hl, _⟩ :=
    hLeg.1 Λ O₁ Q₁ left leftInv rc rcQ hO₁ hQ₁ hL hLi
      (Eventually.of_forall fun x => by simp [hLb, hLib])
      (Eventually.of_forall fun x => by simp [hLb, hLib])
  refine ⟨hL, hLb, hLi, hLib, hBot, hBotb, hBoti, hBotib, ?_, ?_, ?_, ?_,
    h0, Lt, Lb, Ll, ht, hb, hl, hRL, ?_, ?_⟩
  · exact mixed_germ hRec hCal hD₁ hD₁
      (hComp Λ _ _ _ D₁ D₂ D₁ bot botInv hD₁ hD₂ hD₁ hBot hBoti)
      (hRec.2.1.1 Λ _ D₁ hD₁) hRT₁
  · exact mixed_germ hRec hCal hD₂ hD₂
      (hComp Λ _ _ _ D₂ D₁ D₂ botInv bot hD₂ hD₁ hD₂ hBoti hBot)
      (hRec.2.1.1 Λ _ D₂ hD₂) hRT₂
  · exact mixed_germ hRec hCal hC₁ hD₂
      (hComp Λ _ _ _ C₁ C₂ D₂ J_rev B.data.h_beta hC₁ hC₂ hD₂ hRev hR)
      (hComp Λ _ _ _ C₁ D₁ D₂ left bot hC₁ hD₁ hD₂ hL hBot) hPath
  · exact mixed_germ hRec hCal hC₂ hD₁
      (hComp Λ _ _ _ C₂ C₁ D₁ J_orig left hC₂ hC₁ hD₁ hJ hL)
      (hComp Λ _ _ _ C₂ D₂ D₁ B.data.h_beta botInv hC₂ hD₂ hD₁ hR hBoti) hPath'
  · exact hSq.2 Λ O₁ O Q₁ Q₂ J_rev J_orig bot botInv left leftInv
      B.data.h_beta B.data.h_betaInv rc root rcQ oldQ Lt Lb Ll B.data.betaLeg
      hO₁ hO hQ₁ hQ₂ hRev hJ hBot hBoti hL hLi hR hRi hPath ht hb hl hRL
  · exact hSq.2 Λ O O₁ Q₂ Q₁ J_orig J_rev botInv bot B.data.h_beta B.data.h_betaInv
      left leftInv root rc oldQ rcQ Lt.symm Lb.symm B.data.betaLeg Ll
      hO hO₁ hQ₂ hQ₁ hJ hRev hBoti hBot hR hRi hL hLi hPath'
      (hLeg.2 Λ O₁ O J_rev J_orig rc root Lt ht)
      (hLeg.2 Λ Q₁ Q₂ bot botInv rcQ oldQ Lb hb) hRL hl

/-- Conjugate the partner's actual affine pair, transport the paired
comparison through the two betas, and use the fixed-mark square construction
on those legs. The conjugate roots are chosen independently of both arrows. -/
theorem S_9_12_real_beta_fixed_square_v1_v1
    (hRec : T_5_7_affine_recognition_v1)
    (hCal : T_5_7_calibrated_affine_equivalence_v1)
    (hComp : T_h_4c2c_fixed_mark_canonical_affine_composition_v1)
    (hConj : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hLeg : T_j_6e_h2a2_fixed_mark_leg_v1)
    (hSq : T_j_6e_h2c_fixed_mark_leg_comp_and_square_v1)
    (hRoots : T_9_12_conjugate_original_root_v1) :
    T_9_12_real_beta_fixed_square_v1 := by
  intro Can β hCan hβ Λ Λbar hΛ ι κ α γ _ _ O Obar root rootbar hO hObar
  let B := β Λ O root hO
  let Bbar := β Λbar Obar rootbar hObar
  let Mbar := Can Λbar Bbar.gE Bbar.hgE
  have hM := hCan Λ B.gE B.hgE
  have hMbar := hCan Λbar Bbar.gE Bbar.hgE
  have hB := hβ Λ O root hO
  have hBbar := hβ Λbar Obar rootbar hObar
  have allSquares := mixed_square_at hRec hCal hComp hConj hLeg hSq hΛ
    hO hObar B Bbar hM hMbar hB hBbar
  obtain ⟨_, _, _, _, h0bar, _⟩ := mixed_beta_data Bbar hBbar
  obtain ⟨rc, hrc⟩ := hRoots rootbar
  obtain ⟨rcQ, hrcQ⟩ := hRoots (Mbar.oldQ_can 0 h0bar)
  exact ⟨allSquares, h0bar, rc, rcQ, hrc, hrcQ, allSquares rc rcQ⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
