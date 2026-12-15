module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_raw_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_std_phase_tube_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_subchart_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b_universal_intertwiner_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticSquareRoot

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private def s33b2a1b_swapM : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

private def s33b2a1b_swapA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

private def s33b2a1b_swapPhase (q : F1PhasePt) : F1PhasePt :=
  (![q.1 0, q.1 2, q.1 1], ![q.2 0, q.2 2, q.2 1])

private def s33b2a1b_swapConjPhase (q : F1PhasePt) : F1PhasePt :=
  (![star (q.1 0), star (q.1 2), star (q.1 1)], ![star (q.2 0), star (q.2 2), star (q.2 1)])

private def s33b2a1b_conjAng (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]

private abbrev s33b2a1b_p2 (j : Fin 2) : H3ModQ →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 2) (φ := fun _ => ℂ) j

private abbrev s33b2a1b_p3 (j : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 3) (φ := fun _ => ℂ) j

private lemma s33b2a1b_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v :=
  funext fun j => by simp [conjVec]

private lemma s33b2a1b_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p := by
  ext i
  · simp [h4ConjParamV1, conjVec]
  · simp [h4ConjParamV1]

private lemma s33b2a1b_conjPhase_invol (q : F1PhasePt) :
    g5ConjPhasePt (g5ConjPhasePt q) = q :=
  Prod.ext (s33b2a1b_conjVec_invol q.1) (s33b2a1b_conjVec_invol q.2)

private lemma s33b2a1b_swapConjPhase_invol (q : F1PhasePt) :
    s33b2a1b_swapConjPhase (s33b2a1b_swapConjPhase q) = q :=
  Prod.ext (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase])
    (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase])

private lemma s33b2a1b_conjAng_invol (q : H3ModQ) :
    s33b2a1b_conjAng (s33b2a1b_conjAng q) = q :=
  funext fun j => by fin_cases j <;> simp [s33b2a1b_conjAng]

private lemma s33b2a1b_swapM_inv_tr : s33b2a1b_swapM⁻¹ᵀ = s33b2a1b_swapM := by
  have hmul : s33b2a1b_swapM * s33b2a1b_swapM = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [s33b2a1b_swapM, Matrix.mul_apply, Fin.sum_univ_three]
  rw [Matrix.inv_eq_right_inv hmul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [s33b2a1b_swapM]

private lemma s33b2a1b_swapPhase_cont : Continuous s33b2a1b_swapPhase :=
  (continuous_pi fun j => by
    fin_cases j
    · exact ((s33b2a1b_p3 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).continuous
    · exact ((s33b2a1b_p3 2).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).continuous
    · exact ((s33b2a1b_p3 1).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).continuous).prodMk
  (continuous_pi fun j => by
    fin_cases j
    · exact ((s33b2a1b_p3 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous
    · exact ((s33b2a1b_p3 2).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous
    · exact ((s33b2a1b_p3 1).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).continuous)

private lemma s33b2a1b_conjSet_conic {S : Set F1PhasePt} (hS : f1IsConic S) :
    f1IsConic (f1ConjPhaseSet S) := fun q hq c hc => by
  have hEq : conjVec (c • q.2) = star c • conjVec q.2 :=
    funext fun j => by simp [conjVec, Pi.smul_apply, smul_eq_mul]
  simpa [f1ConjPhaseSet, hEq] using hS (conjVec q.1, conjVec q.2) hq (star c) (star_ne_zero.mpr hc)

private lemma s33b2a1b_swapPhase_eq_lin (q : F1PhasePt) :
    h4LinearBasePhase s33b2a1b_swapM q = s33b2a1b_swapPhase q := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [h4LinearBasePhase, s33b2a1b_swapPhase, s33b2a1b_swapM, dotProduct, Fin.sum_univ_three]
  · simp only [h4LinearBasePhase, s33b2a1b_swapM_inv_tr]
    fin_cases i <;> simp [s33b2a1b_swapPhase, s33b2a1b_swapM, dotProduct, Fin.sum_univ_three]

private lemma s33b2a1b_swapOp_comm_conj (P : F1ZSym) :
    h4LinearBaseOp s33b2a1b_swapM (f1ZConj P) = f1ZConj (h4LinearBaseOp s33b2a1b_swapM P) := by
  funext d y p
  unfold h4LinearBaseOp f1ZConj
  rw [s33b2a1b_swapM_inv_tr]
  have h1 : ∀ v : F1Coord, conjVec (s33b2a1b_swapM.mulVec v) = s33b2a1b_swapM.mulVec (conjVec v) := fun v => by
    ext i; fin_cases i <;> simp [conjVec, s33b2a1b_swapM, dotProduct, Fin.sum_univ_three]
  rw [h1 y, h1 p]

private lemma s33b2a1b_swapOp_invol (P : F1ZSym) :
    h4LinearBaseOp s33b2a1b_swapM (h4LinearBaseOp s33b2a1b_swapM P) = P := by
  funext d y p
  unfold h4LinearBaseOp
  rw [s33b2a1b_swapM_inv_tr]
  have h1 : ∀ v : F1Coord, s33b2a1b_swapM.mulVec (s33b2a1b_swapM.mulVec v) = v := fun v => by
    ext i; fin_cases i <;> simp [s33b2a1b_swapM, dotProduct, Fin.sum_univ_three]
  rw [h1 y, h1 p]


private lemma s33b2a1b_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun pt : F1PhasePt => pt.2 0) := (continuous_apply (0 : Fin 3)).comp continuous_snd
  have hq : Continuous (fun pt : F1PhasePt => h3BaseQ pt) := continuous_pi fun j => by
    fin_cases j
    · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
    · exact (continuous_apply (2 : Fin 3)).comp continuous_fst
  have hy0 : Continuous (fun pt : F1PhasePt => ‖pt.1 0‖) :=
    continuous_norm.comp ((continuous_apply (0 : Fin 3)).comp continuous_fst)
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} := isOpen_ne.preimage hp0
  have h2 : IsOpen {pt : F1PhasePt | h3BaseQ pt ∈ V} := hVo.preimage hq
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} := isOpen_Iio.preimage hy0
  have hr1 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 1 / pt.2 0‖) {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousOn.div hp0.continuousOn fun _ h => h)
  have hr2 : ContinuousOn (fun pt : F1PhasePt => ‖pt.2 2 / pt.2 0‖) {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousOn.div hp0.continuousOn fun _ h => h)
  have h4 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Iio rTh) :=
    hr1.isOpen_inter_preimage h1 isOpen_Iio
  have h5 : IsOpen ({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Iio rTh) :=
    hr2.isOpen_inter_preimage h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ((({pt : F1PhasePt | pt.2 0 ≠ 0} ∩ {pt | h3BaseQ pt ∈ V}) ∩
      {pt | ‖pt.1 0‖ < rZ}) ∩ ({pt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 1 / pt.2 0‖) ⁻¹' Iio rTh)) ∩
      ({pt | pt.2 0 ≠ 0} ∩ (fun pt => ‖pt.2 2 / pt.2 0‖) ⁻¹' Iio rTh) := by
    ext pt; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]; tauto
  rw [hEq]; exact (((h1.inter h2).inter h3).inter h4).inter h5

private lemma s33b2a1b_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro pt hpt c hc
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma s33b2a1b_h3Tube_sub_sector (V : Set H3ModQ) (rZ rTh : ℝ) :
    h3Tube V rZ rTh ⊆ f1ConicSector := fun _ h => h.1

private lemma s33b2a1b_h3Tube_mono {V1 V2 : Set H3ModQ} {rZ1 rZ2 rTh1 rTh2 : ℝ}
    (hV : V1 ⊆ V2) (hZ : rZ1 ≤ rZ2) (hTh : rTh1 ≤ rTh2) :
    h3Tube V1 rZ1 rTh1 ⊆ h3Tube V2 rZ2 rTh2 :=
  fun _ h => ⟨h.1, hV h.2.1, h.2.2.1.trans_le hZ, h.2.2.2.1.trans_le hTh, h.2.2.2.2.trans_le hTh⟩

private lemma s33b2a1b_h3Tube_swapConj (V : Set H3ModQ) (rZ rTh : ℝ) :
    s33b2a1b_swapConjPhase ⁻¹' h3Tube V rZ rTh = h3Tube (s33b2a1b_conjAng ⁻¹' V) rZ rTh := by
  ext pt
  change (star (pt.2 0) ≠ 0 ∧ ![star (pt.1 2), star (pt.1 1)] ∈ V ∧ ‖star (pt.1 0)‖ < rZ ∧
    ‖star (pt.2 2) / star (pt.2 0)‖ < rTh ∧ ‖star (pt.2 1) / star (pt.2 0)‖ < rTh) ↔
    (pt.2 0 ≠ 0 ∧ ![star (pt.1 2), star (pt.1 1)] ∈ V ∧ ‖pt.1 0‖ < rZ ∧
    ‖pt.2 1 / pt.2 0‖ < rTh ∧ ‖pt.2 2 / pt.2 0‖ < rTh)
  simp only [star_ne_zero, norm_star, ← star_div₀]
  tauto

private lemma s33b2a1b_swapM_sheaf (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector (h4LinearBaseOp s33b2a1b_swapM) s33b2a1b_swapPhase := by
  have hdet : s33b2a1b_swapA.det ≠ 0 := by simp [s33b2a1b_swapA, Matrix.det_fin_two]
  have hS := (hB2a.1.1 s33b2a1b_swapA 1 1 hdet one_ne_zero one_ne_zero).1
  have hMeq : Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, s33b2a1b_swapA 0 0, s33b2a1b_swapA 0 1],
      ![0, s33b2a1b_swapA 1 0, s33b2a1b_swapA 1 1]] = s33b2a1b_swapM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [s33b2a1b_swapM, s33b2a1b_swapA]
  have hPeq : h4LinearBasePhase s33b2a1b_swapM = s33b2a1b_swapPhase := funext s33b2a1b_swapPhase_eq_lin
  rwa [hMeq, hPeq] at hS

private lemma s33b2a1b_sheaf_mono {D1 D2 D1' D2' : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    {Φ : F1PhasePt → F1PhasePt} (h1 : D1' ⊆ D1) (h2 : D2' ⊆ D2)
    (hS : f1IsSheafLocalOpMap D1 D2 ψ Φ) : f1IsSheafLocalOpMap D1' D2' ψ Φ :=
  fun V1 V2 h1o h1c h1s h2o h2c h2s hM => hS V1 V2 h1o h1c (h1s.trans h1) h2o h2c (h2s.trans h2) hM

private lemma s33b2a1b_conj_sheaf_map (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {D_src D_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ) :
    f1IsSheafLocalOpMap (f1ConjPhaseSet D_src) (f1ConjPhaseSet D_tgt)
      (fun P => f1ZConj (φ (f1ZConj P))) (fun q => g5ConjPhasePt (Φ (g5ConjPhasePt q))) :=
  hB2a.2.2.2.2.2.2.1 D_src D_tgt φ Φ hS

private lemma s33b2a1b_f4_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω₁ Ω₂ : Set E} {U₁ U₂ : Set F1PhasePt} {P : E → F1ZSym}
    (hΩ : IsOpen Ω₁) (hSubΩ : Ω₁ ⊆ Ω₂) (hU : IsOpen U₁) (hUc : f1IsConic U₁) (hSubU : U₁ ⊆ U₂)
    (hP : f4FamilyIsAnalytic m Ω₂ U₂ P) : f4FamilyIsAnalytic m Ω₁ U₁ P :=
  ⟨⟨hΩ, hU, hUc, fun μ hμ d hd q hq => hP.1.2.2.2.1 μ (hSubΩ hμ) d hd q (hSubU hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hSubΩ hSubU),
      fun μ hμ q hq c hc => (hP.1.2.2.2.2 r).2 μ (hSubΩ hμ) q (hSubU hq) c hc⟩⟩,
   fun S K hS hSΩ hK hKU => hP.2 S K hS (hSΩ.trans hSubΩ) hK (hKU.trans hSubU)⟩

private lemma s33b2a1b_f4_of_pt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) : f1ZIsAnalytic m U (P μ) := by
  refine ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1, fun r =>
    ⟨fun q hq => ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id),
     (hP.1.2.2.2.2 r).2 μ hμ⟩, fun K hK hKU => ?_⟩
  obtain ⟨M, A, _, _, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
  exact ⟨M, A, hG μ rfl⟩


/-! ### Main Proof of `T_h_4c2d_lorentz_family_raw_intertwiner_v1` -/

theorem S_h_4c2d_lorentz_family_raw_intertwiner_v1_v1
    (hTube : T_h_4c2d_lorentz_family_std_phase_tube_v1)
    (hS0 : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (hSub : T_h_4c2d_lorentz_family_subchart_quant_v1)
    (hB2b : T_h_4b2b_universal_intertwiner_uniform_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_raw_intertwiner_v1 := by
  dsimp only [T_h_4c2d_lorentz_family_raw_intertwiner_v1]
  intro k p₀ Ω_in V_tgt q₀_tgt rZ_t rTh_t U_t phi_st phiInv_st straight straightInv
    V_src_raw q₀_src_raw rZ_s rTh_s U_s phi_st_bar phiInv_st_bar straight_bar straightInv_bar
    U_J_src U_J_tgt Φ_J Φ_JInv JOp_i JOpInv_i
    hΩo hp0Ω
    hVto hq0t hrZt hrTht hUto hUtc hUtSec hPhiStAn hPhiInvStAn hStProps hStCoordY
    hVsro hq0sr hrZs hrThs hUso hUsc hUsSec hPhiBarAn hPhiInvBarAn hBarProps hBarCoordY
    hUJso hUJsc hUJsSec hUJto hUJtc hUJtSec hPhiJAn hPhiJInvAn hJProps hJCoordY
    hPt0UJt hPt0Us hLam0Ne hBase0 hSkyPres
  let Ω_in_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_in
  let V_src : Set H3ModQ := s33b2a1b_conjAng ⁻¹' V_src_raw
  let q₀_src : H3ModQ := s33b2a1b_conjAng q₀_src_raw
  let H_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p w => s33b2a1b_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w))
  let H_barInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p z => g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (s33b2a1b_swapConjPhase z))
  let Φ_std : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p pt => H_bar p (Φ_J p (phi_st p pt))
  let Φ_stdInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p z => phiInv_st p (Φ_JInv p (H_barInv p z))
  let ψ_std : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
    fun p S => straight p (JOp_i p (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj S)))))
  let ψ_stdInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
    fun p T => h4LinearBaseOp s33b2a1b_swapM (f1ZConj (straight_bar (h4ConjParamV1 p) (f1ZConj (JOpInv_i p (straightInv p T)))))
  have hPcont : Continuous (h4ConjParamV1 (k := k)) :=
    (continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (Complex.continuous_conj.comp continuous_snd)
  have hQcont : Continuous g5ConjPhasePt :=
    (continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_fst)).prodMk
      (continuous_pi fun j => Complex.continuous_conj.comp ((continuous_apply j).comp continuous_snd))
  have hScont : Continuous s33b2a1b_swapConjPhase :=
    (continuous_pi fun j => by fin_cases j <;> exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_fst)).prodMk
      (continuous_pi fun j => by fin_cases j <;> exact Complex.continuous_conj.comp ((continuous_apply _).comp continuous_snd))
  have hΩbaro : IsOpen Ω_in_bar := hΩo.preimage hPcont
  have hUsConjO : IsOpen (f1ConjPhaseSet U_s) := hUso.preimage hQcont
  have hUsConjC : f1IsConic (f1ConjPhaseSet U_s) := s33b2a1b_conjSet_conic hUsc
  obtain ⟨Ω_B, ρ_t, ρ_s, rZ_t2, rTh_t2, rZ_s2, rTh_s2,
    hΩBo, hp0B, hΩB_in, hρt, hVt2_sub, hρs, hVs2_sub,
    hrZt2, hrZt2_le, hrTht2, hrTht2_le, hrZs2, hrZs2_le, hrThs2, hrThs2_le,
    hHbarAn, hHbarInvAn, hPhiStdAn, hPhiStdInvAn, hHbarProps, hBAll⟩ :=
    hTube.2 p₀ Ω_in V_tgt q₀_tgt rZ_t rTh_t U_t phi_st phiInv_st
      V_src_raw q₀_src_raw rZ_s rTh_s U_s phi_st_bar phiInv_st_bar
      U_J_src U_J_tgt Φ_J Φ_JInv
      hΩo hp0Ω hVto hq0t hrZt hrTht hUto hUtc hUtSec hPhiStAn hPhiInvStAn
      (fun p hp => let h := hStProps p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
      hVsro hq0sr hrZs hrThs hUso hUsc hUsSec hPhiBarAn hPhiInvBarAn
      (fun p hp => let h := hBarProps p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
      hUJso hUJsc hUJsSec hUJto hUJtc hUJtSec hPhiJAn hPhiJInvAn
      (fun p hp => let h := hJProps p hp; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
      hPt0UJt hPt0Us hLam0Ne hBase0 (hSkyPres p₀ hp0Ω q₀_tgt hq0t hPt0UJt hPt0Us)
  let V_t2 : Set H3ModQ := Metric.ball q₀_tgt ρ_t
  let V_s2 : Set H3ModQ := Metric.ball q₀_src ρ_s
  have hVs2_sub' : V_s2 ⊆ s33b2a1b_conjAng ⁻¹' V_src_raw := hVs2_sub
  have hB_props : ∀ p ∈ Ω_B, ∀ pt ∈ h3Tube V_t2 rZ_t2 rTh_t2,
      phi_st p pt ∈ U_t ∩ U_J_tgt ∧ Φ_J p (phi_st p pt) ∈ U_J_src ∩ f1ConjPhaseSet U_s ∧
      Φ_std p pt ∈ h3Tube V_s2 rZ_s2 rTh_s2 := fun p hp pt hpt =>
    let h := (hBAll p hp).1 pt hpt; ⟨h.1, h.2.1, h.2.2.1⟩
  have hA_props : ∀ p ∈ Ω_B, ∀ z ∈ h3Tube V_s2 rZ_s2 rTh_s2,
      H_barInv p z ∈ U_J_src ∧ Φ_JInv p (H_barInv p z) ∈ U_t ∩ U_J_tgt ∧ Φ_stdInv p z ∈ h3Tube V_tgt rZ_t rTh_t :=
    fun p hp z hz => let h := (hBAll p hp).2 z hz; ⟨h.1, h.2.1, h.2.2.1⟩
  have hStdLeftInv : ∀ p ∈ Ω_B, ∀ pt ∈ h3Tube V_t2 rZ_t2 rTh_t2, Φ_stdInv p (Φ_std p pt) = pt :=
    fun p hp pt hpt => ((hBAll p hp).1 pt hpt).2.2.2.1
  have hStdRightInv : ∀ p ∈ Ω_B, ∀ z ∈ h3Tube V_s2 rZ_s2 rTh_s2, Φ_std p (Φ_stdInv p z) = z :=
    fun p hp z hz => ((hBAll p hp).2 z hz).2.2.2
  have hStdHom : ∀ p ∈ Ω_B, ∀ pt ∈ h3Tube V_t2 rZ_t2 rTh_t2, ∀ c : ℂ, c ≠ 0 →
      Φ_std p (pt.1, c • pt.2) = ((Φ_std p pt).1, c • (Φ_std p pt).2) :=
    fun p hp pt hpt => ((hBAll p hp).1 pt hpt).2.2.2.2.1
  have hStdSymp : ∀ p ∈ Ω_B, ∀ pt ∈ h3Tube V_t2 rZ_t2 rTh_t2, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (Φ_std p pt).2 a * (fderiv ℂ (Φ_std p) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a :=
    fun p hp pt hpt => ((hBAll p hp).1 pt hpt).2.2.2.2.2
  have hMapB : ∀ p ∈ Ω_B, Set.MapsTo (Φ_std p) (h3Tube V_t2 rZ_t2 rTh_t2) (h3Tube V_s2 rZ_s2 rTh_s2) :=
    fun p hp pt hpt => (hB_props p hp pt hpt).2.2
  have hSubSt := hSub Ω_in U_t (h3Tube V_tgt rZ_t rTh_t) phi_st phiInv_st straight straightInv
    hΩo hUto hUtc hUtSec (s33b2a1b_h3Tube_open hVto rZ_t rTh_t) (s33b2a1b_h3Tube_conic V_tgt rZ_t rTh_t)
    (s33b2a1b_h3Tube_sub_sector V_tgt rZ_t rTh_t) hPhiStAn hPhiInvStAn hStProps hStCoordY
  have hSubBar := hSub Ω_in_bar U_s (h3Tube V_src_raw rZ_s rTh_s) phi_st_bar phiInv_st_bar straight_bar straightInv_bar
    hΩbaro hUso hUsc hUsSec (s33b2a1b_h3Tube_open hVsro rZ_s rTh_s) (s33b2a1b_h3Tube_conic V_src_raw rZ_s rTh_s)
    (s33b2a1b_h3Tube_sub_sector V_src_raw rZ_s rTh_s) hPhiBarAn hPhiInvBarAn hBarProps hBarCoordY
  have hSubJ := hSub Ω_in U_J_src U_J_tgt Φ_J Φ_JInv JOp_i JOpInv_i
    hΩo hUJso hUJsc hUJsSec hUJto hUJtc hUJtSec hPhiJAn hPhiJInvAn hJProps hJCoordY
  -- Sheaf-local operator laws for `ψ_std` and `ψ_stdInv` on `Ω_B`.
  have hSwapSheaf := s33b2a1b_swapM_sheaf hB2a
  have hPsiStdSheaf : ∀ p ∈ Ω_B,
      f1IsSheafLocalOpMap (h3Tube V_s2 rZ_s2 rTh_s2) (h3Tube V_t2 rZ_t2 rTh_t2) (ψ_std p) (Φ_std p) := by
    intro p hp
    have hpΩ := hΩB_in hp
    have hpbar : h4ConjParamV1 p ∈ Ω_in_bar := by simpa [Ω_in_bar, s33b2a1b_conjParam_invol] using hpΩ
    let U_b_p : Set F1PhasePt := U_s ∩ phiInv_st_bar (h4ConjParamV1 p) ⁻¹' h3Tube V_src_raw rZ_s rTh_s
    have hUbpO : IsOpen U_b_p :=
      (hPhiInvBarAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun z hz => ⟨hpbar, hz⟩)).isOpen_inter_preimage hUso (s33b2a1b_h3Tube_open hVsro rZ_s rTh_s)
    have hUbpC : f1IsConic U_b_p := fun z hz c hc =>
      ⟨hUsc z hz.1 c hc, by
        simp only [Set.mem_preimage]
        rw [(hBarProps _ hpbar).2.2.2.2.1 z hz.1 c hc]
        exact s33b2a1b_h3Tube_conic V_src_raw rZ_s rTh_s _ hz.2 c hc⟩
    have hS1 := s33b2a1b_sheaf_mono
      ((s33b2a1b_h3Tube_mono hVs2_sub' hrZs2_le hrThs2_le).trans (s33b2a1b_h3Tube_sub_sector V_src rZ_s rTh_s))
      (fun q hq => by
        have h1 : g5ConjPhasePt q ∈ h3Tube V_src_raw rZ_s rTh_s := hq
        exact star_ne_zero.mp h1.1) hSwapSheaf
    have hS2 := s33b2a1b_conj_sheaf_map hB2a (hBarProps _ hpbar).2.2.2.2.2.2.2.1
    have hS12 : f1IsSheafLocalOpMap (h3Tube V_s2 rZ_s2 rTh_s2) (f1ConjPhaseSet U_b_p)
        (fun S => f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj S)))) (H_bar p) := by
      have hComp := hB2a.2.2.2.2.1 (h3Tube V_s2 rZ_s2 rTh_s2) (f1ConjPhaseSet (h3Tube V_src_raw rZ_s rTh_s))
        (f1ConjPhaseSet U_b_p) (h4LinearBaseOp s33b2a1b_swapM)
        (fun Q => f1ZConj (straightInv_bar (h4ConjParamV1 p) (f1ZConj Q))) s33b2a1b_swapPhase
        (fun w => g5ConjPhasePt (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w)))
        ((s33b2a1b_h3Tube_open hVsro rZ_s rTh_s).preimage hQcont)
        (s33b2a1b_conjSet_conic (s33b2a1b_h3Tube_conic V_src_raw rZ_s rTh_s))
        s33b2a1b_swapPhase_cont.continuousOn
        (fun q _ c _ => Prod.ext rfl (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapPhase, Pi.smul_apply, smul_eq_mul]))
        (fun w hw => by simpa [f1ConjPhaseSet, g5ConjPhasePt, s33b2a1b_conjVec_invol] using hw.2)
        hS1 hS2
      have hFun1 : (fun S => f1ZConj (straightInv_bar (h4ConjParamV1 p) (f1ZConj (h4LinearBaseOp s33b2a1b_swapM S)))) =
          fun S => f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj S))) :=
        funext fun S => by rw [s33b2a1b_swapOp_comm_conj]
      have hFun2 : (fun w => s33b2a1b_swapPhase (g5ConjPhasePt (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w)))) =
          H_bar p := funext fun w => Prod.ext (funext fun j => by fin_cases j <;> rfl)
        (funext fun j => by fin_cases j <;> rfl)
      rwa [hFun1, hFun2] at hComp
    have hD2o : IsOpen (U_J_src ∩ f1ConjPhaseSet U_b_p) := hUJso.inter (hUbpO.preimage hQcont)
    have hD2c : f1IsConic (U_J_src ∩ f1ConjPhaseSet U_b_p) := fun w hw c hc =>
      ⟨hUJsc w hw.1 c hc, s33b2a1b_conjSet_conic hUbpC w hw.2 c hc⟩
    have hS12' := s33b2a1b_sheaf_mono Subset.rfl (Set.inter_subset_right (s := U_J_src)) hS12
    have hJ' := s33b2a1b_sheaf_mono (Set.inter_subset_left (t := f1ConjPhaseSet U_b_p)) Subset.rfl (hJProps p hpΩ).2.2.2.2.2.2.1
    let D_mid : Set F1PhasePt := (U_t ∩ U_J_tgt) ∩ (Φ_J p) ⁻¹' (U_J_src ∩ f1ConjPhaseSet U_b_p)
    have hJContP : ContinuousOn (Φ_J p) U_J_tgt :=
      hPhiJAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun q hq => ⟨hpΩ, hq⟩)
    have hDmidO : IsOpen D_mid :=
      (hJContP.mono Set.inter_subset_right).isOpen_inter_preimage (hUto.inter hUJto) hD2o
    have hDmidC : f1IsConic D_mid := fun q hq c hc =>
      ⟨⟨hUtc q hq.1.1 c hc, hUJtc q hq.1.2 c hc⟩, by
        simpa [Set.mem_preimage, (hJProps p hpΩ).2.2.2.1 q hq.1.2 c hc] using hD2c _ hq.2 c hc⟩
    have hS123 := hB2a.2.2.2.2.1 (h3Tube V_s2 rZ_s2 rTh_s2) (U_J_src ∩ f1ConjPhaseSet U_b_p) D_mid
      _ (JOp_i p) (H_bar p) (Φ_J p) hD2o hD2c
      (hHbarAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun w hw => ⟨hpΩ, hw.2.1⟩))
      (fun w hw c hc => (hHbarProps p hpΩ).2.2.2.1 w hw.2.1 c hc)
      (fun q hq => hq.2) hS12' (s33b2a1b_sheaf_mono Subset.rfl (fun q hq => hq.1.2) hJ')
    refine hB2a.2.2.2.2.1 (h3Tube V_s2 rZ_s2 rTh_s2) D_mid (h3Tube V_t2 rZ_t2 rTh_t2)
      _ (straight p) (fun q => H_bar p (Φ_J p q)) (phi_st p) hDmidO hDmidC
      ((hHbarAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun w hw => ⟨hpΩ, hw.2.1⟩)).comp (hJContP.mono (fun q hq => hq.1.2)) (fun q hq => hq.2))
      (fun q hq c hc => by
        rw [(hJProps p hpΩ).2.2.2.1 q hq.1.2 c hc]
        exact (hHbarProps p hpΩ).2.2.2.1 _ hq.2.2.1 c hc)
      (fun pt hpt => ?_) hS123 (s33b2a1b_sheaf_mono (fun q hq => hq.1.1)
        (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le) (hStProps p hpΩ).2.2.2.2.2.2.1)
    have hP1 := hB_props p hp pt hpt
    refine ⟨hP1.1, hP1.2.1.1, hP1.2.1.2, ?_⟩
    have h1 : H_bar p (Φ_J p (phi_st p pt)) ∈ h3Tube V_src rZ_s rTh_s :=
      s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le hP1.2.2
    rw [← s33b2a1b_h3Tube_swapConj] at h1
    simpa [H_bar, g5ConjPhasePt, s33b2a1b_swapConjPhase_invol] using h1
  have hPsiStdInvSheaf : ∀ p ∈ Ω_B,
      f1IsSheafLocalOpMap (h3Tube V_t2 rZ_t2 rTh_t2) (h3Tube V_s2 rZ_s2 rTh_s2) (ψ_stdInv p) (Φ_stdInv p) := by
    intro p hp
    have hpΩ := hΩB_in hp
    have hpbar : h4ConjParamV1 p ∈ Ω_in_bar := by simpa [Ω_in_bar, s33b2a1b_conjParam_invol] using hpΩ
    let U_st_p : Set F1PhasePt := U_t ∩ phiInv_st p ⁻¹' h3Tube V_tgt rZ_t rTh_t
    let D_1 : Set F1PhasePt := U_st_p ∩ U_J_tgt
    have hPhiInvStP : ContinuousOn (phiInv_st p) U_t :=
      hPhiInvStAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hpΩ, hz⟩)
    have hD1o : IsOpen D_1 :=
      (hPhiInvStP.isOpen_inter_preimage hUto (s33b2a1b_h3Tube_open hVto rZ_t rTh_t)).inter hUJto
    have hD1c : f1IsConic D_1 := fun z hz c hc =>
      ⟨⟨hUtc z hz.1.1 c hc, by
        simp only [Set.mem_preimage]
        rw [(hStProps p hpΩ).2.2.2.2.1 z hz.1.1 c hc]
        exact s33b2a1b_h3Tube_conic V_tgt rZ_t rTh_t _ hz.1.2 c hc⟩, hUJtc z hz.2 c hc⟩
    let D_2 : Set F1PhasePt := (U_J_src ∩ Φ_JInv p ⁻¹' D_1) ∩ f1ConjPhaseSet U_s
    have hJInvP : ContinuousOn (Φ_JInv p) U_J_src :=
      hPhiJInvAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨hpΩ, hz⟩)
    have hD2o : IsOpen D_2 := (hJInvP.isOpen_inter_preimage hUJso hD1o).inter hUsConjO
    have hD2c : f1IsConic D_2 := fun z hz c hc =>
      ⟨⟨hUJsc z hz.1.1 c hc, by
        simpa [Set.mem_preimage, (hJProps p hpΩ).2.2.2.2.1 z hz.1.1 c hc] using hD1c _ hz.1.2 c hc⟩,
       hUsConjC z hz.2 c hc⟩
    have hS1 : f1IsSheafLocalOpMap (h3Tube V_t2 rZ_t2 rTh_t2) D_1 (straightInv p) (phiInv_st p) :=
      s33b2a1b_sheaf_mono (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le)
        (Set.inter_subset_left (t := U_J_tgt)) (hStProps p hpΩ).2.2.2.2.2.2.2.1
    have hS12 := hB2a.2.2.2.2.1 (h3Tube V_t2 rZ_t2 rTh_t2) D_1 D_2
      (straightInv p) (JOpInv_i p) (phiInv_st p) (Φ_JInv p) hD1o hD1c
      (hPhiInvStP.mono fun z hz => hz.1.1)
      (fun z hz c hc => (hStProps p hpΩ).2.2.2.2.1 z hz.1.1 c hc)
      (fun z hz => hz.1.2) hS1
      (s33b2a1b_sheaf_mono (Set.inter_subset_right (s := U_st_p))
        (show D_2 ⊆ U_J_src ∩ Φ_JInv p ⁻¹' U_J_tgt from fun z hz => ⟨hz.1.1, hz.1.2.2⟩)
        (hJProps p hpΩ).2.2.2.2.2.2.2.1)
    have hBarConj := s33b2a1b_conj_sheaf_map hB2a (hBarProps _ hpbar).2.2.2.2.2.2.1
    have hD3o : IsOpen (f1ConjPhaseSet (h3Tube V_src_raw rZ_s rTh_s) ∩
        (fun w => g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w))) ⁻¹' D_2) := by
      have hContB : ContinuousOn (fun w => g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w)))
          (f1ConjPhaseSet (h3Tube V_src_raw rZ_s rTh_s)) :=
        hQcont.comp_continuousOn ((hPhiBarAn.continuousOn.comp
          (continuousOn_const.prodMk hQcont.continuousOn) (fun w hw => ⟨hpbar, hw⟩)))
      exact hContB.isOpen_inter_preimage ((s33b2a1b_h3Tube_open hVsro rZ_s rTh_s).preimage hQcont) hD2o
    have hD3c : f1IsConic (f1ConjPhaseSet (h3Tube V_src_raw rZ_s rTh_s) ∩
        (fun w => g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w))) ⁻¹' D_2) := fun w hw c hc => by
      have hEq : g5ConjPhasePt (w.1, c • w.2) = ((g5ConjPhasePt w).1, star c • (g5ConjPhasePt w).2) :=
        Prod.ext rfl (funext fun j => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
      refine ⟨s33b2a1b_conjSet_conic (s33b2a1b_h3Tube_conic V_src_raw rZ_s rTh_s) w hw.1 c hc, ?_⟩
      have hHomB : g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (w.1, c • w.2))) =
          ((g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w))).1,
           c • (g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w))).2) := by
        rw [hEq, (hBarProps _ hpbar).2.2.2.1 (g5ConjPhasePt w) hw.1 (star c) (star_ne_zero.mpr hc)]
        exact Prod.ext rfl (funext fun j => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
      simpa [Set.mem_preimage, hHomB] using hD2c _ hw.2 c hc
    have hS123 := hB2a.2.2.2.2.1 (h3Tube V_t2 rZ_t2 rTh_t2) D_2 _
      _ (fun Q => f1ZConj (straight_bar (h4ConjParamV1 p) (f1ZConj Q)))
      (fun z => phiInv_st p (Φ_JInv p z)) (fun w => g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w)))
      hD2o hD2c
      ((hPhiInvStP.mono fun z hz => hz.1.1).comp (hJInvP.mono fun z hz => hz.1.1) (fun z hz => hz.1.2))
      (fun z hz c hc => by
        rw [(hJProps p hpΩ).2.2.2.2.1 z hz.1.1 c hc, (hStProps p hpΩ).2.2.2.2.1 _ hz.1.2.1.1 c hc])
      (fun w hw => hw.2) hS12 (s33b2a1b_sheaf_mono Set.inter_subset_right Set.inter_subset_left hBarConj)
    have hS1234 := hB2a.2.2.2.2.1 (h3Tube V_t2 rZ_t2 rTh_t2) _ (h3Tube V_s2 rZ_s2 rTh_s2)
      _ (h4LinearBaseOp s33b2a1b_swapM) _ s33b2a1b_swapPhase hD3o hD3c
      (((hPhiInvStP.mono fun z hz => hz.1.1).comp (hJInvP.mono fun z hz => hz.1.1) (fun z hz => hz.1.2)).comp
        (hQcont.comp_continuousOn (hPhiBarAn.continuousOn.comp
          (continuousOn_const.prodMk hQcont.continuousOn) (fun w hw => ⟨hpbar, hw.1⟩)))
        (fun w hw => hw.2))
      (fun w hw c hc => by
        have hEq : g5ConjPhasePt (w.1, c • w.2) = ((g5ConjPhasePt w).1, star c • (g5ConjPhasePt w).2) :=
          Prod.ext rfl (funext fun j => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
        have hHomB : g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (w.1, c • w.2))) =
            ((g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w))).1,
             c • (g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt w))).2) := by
          rw [hEq, (hBarProps _ hpbar).2.2.2.1 (g5ConjPhasePt w) hw.1 (star c) (star_ne_zero.mpr hc)]
          exact Prod.ext rfl (funext fun j => by simp [g5ConjPhasePt, conjVec, Pi.smul_apply, smul_eq_mul])
        change phiInv_st p (Φ_JInv p (g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (w.1, c • w.2))))) = _
        rw [hHomB, (hJProps p hpΩ).2.2.2.2.1 _ hw.2.1.1 c hc, (hStProps p hpΩ).2.2.2.2.1 _ hw.2.1.2.1.1 c hc]; rfl)
      (fun z hz => by
        have hP1 := hA_props p hp z hz
        have hSw : g5ConjPhasePt (s33b2a1b_swapPhase z) = s33b2a1b_swapConjPhase z :=
          Prod.ext (funext fun j => by fin_cases j <;> rfl) (funext fun j => by fin_cases j <;> rfl)
        have hz_big : z ∈ h3Tube (s33b2a1b_conjAng ⁻¹' V_src_raw) rZ_s rTh_s :=
          s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le hz
        rw [← s33b2a1b_h3Tube_swapConj] at hz_big
        refine ⟨show g5ConjPhasePt (s33b2a1b_swapPhase z) ∈ h3Tube V_src_raw rZ_s rTh_s by rwa [hSw], ?_⟩
        rw [Set.mem_preimage, hSw]
        exact ⟨⟨hP1.1, ⟨⟨hP1.2.1.1, hP1.2.2⟩, hP1.2.1.2⟩⟩,
          (hHbarProps p hpΩ).1 (s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le hz)⟩)
      hS123 (s33b2a1b_sheaf_mono (fun w hw => star_ne_zero.mp hw.1.1)
        ((s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le).trans (s33b2a1b_h3Tube_sub_sector V_src rZ_s rTh_s))
        hSwapSheaf)
    have hFunMap : (fun z => phiInv_st p (Φ_JInv p (g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p)
        (g5ConjPhasePt (s33b2a1b_swapPhase z)))))) = Φ_stdInv p :=
      funext fun z => by
        have hSw : g5ConjPhasePt (s33b2a1b_swapPhase z) = s33b2a1b_swapConjPhase z :=
          Prod.ext (funext fun j => by fin_cases j <;> rfl) (funext fun j => by fin_cases j <;> rfl)
        simp only [Φ_stdInv, H_barInv, hSw]
    change f1IsSheafLocalOpMap (h3Tube V_t2 rZ_t2 rTh_t2) (h3Tube V_s2 rZ_s2 rTh_s2) (ψ_stdInv p)
      (fun z => phiInv_st p (Φ_JInv p (g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p)
        (g5ConjPhasePt (s33b2a1b_swapPhase z)))))) at hS1234
    rwa [hFunMap] at hS1234
  -- Mutual inverse of `ψ_std` and `ψ_stdInv` on open conic pairs `(V1, V2)`.
  have hPsiInvLaws : ∀ p ∈ Ω_B, ∀ V1 V2 : Set F1PhasePt,
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s2 rZ_s2 rTh_s2 →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t2 rZ_t2 rTh_t2 →
      Set.MapsTo (Φ_std p) V2 V1 → Set.MapsTo (Φ_stdInv p) V1 V2 →
      (∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (ψ_stdInv p (ψ_std p P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (ψ_std p (ψ_stdInv p Q)) Q) := by
    intro p hp V1 V2 h1o h1c h1s h2o h2c h2s hM1 hM2
    have hpΩ := hΩB_in hp
    have hpbar : h4ConjParamV1 p ∈ Ω_in_bar := by simpa [Ω_in_bar, s33b2a1b_conjParam_invol] using hpΩ
    let W_t : Set F1PhasePt := (U_t ∩ U_J_tgt) ∩ phiInv_st p ⁻¹' V2
    let W_s : Set F1PhasePt := (U_J_src ∩ f1ConjPhaseSet U_s) ∩ Φ_JInv p ⁻¹' W_t
    have hWto : IsOpen W_t := ((hPhiInvStAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z hz => ⟨hpΩ, hz.1⟩)).isOpen_inter_preimage (hUto.inter hUJto) h2o)
    have hWtc : f1IsConic W_t := fun z hz c hc =>
      ⟨⟨hUtc z hz.1.1 c hc, hUJtc z hz.1.2 c hc⟩, by
        simpa [Set.mem_preimage, (hStProps p hpΩ).2.2.2.2.1 z hz.1.1 c hc] using h2c _ hz.2 c hc⟩
    have hWso : IsOpen W_s := ((hPhiJInvAn.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun z hz => ⟨hpΩ, hz.1⟩)).isOpen_inter_preimage (hUJso.inter hUsConjO) hWto)
    have hWsc : f1IsConic W_s := fun z hz c hc =>
      ⟨⟨hUJsc z hz.1.1 c hc, hUsConjC z hz.1.2 c hc⟩, by
        simpa [Set.mem_preimage, (hJProps p hpΩ).2.2.2.2.1 z hz.1.1 c hc] using hWtc _ hz.2 c hc⟩
    have hMap_phiSt : Set.MapsTo (phi_st p) V2 W_t := fun pt hpt =>
      ⟨(hB_props p hp pt (h2s hpt)).1, by
        simpa [Set.mem_preimage, (hStProps p hpΩ).2.1 pt (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le (h2s hpt))] using hpt⟩
    have hMap_PhiJ : Set.MapsTo (Φ_J p) W_t W_s := fun y hy => by
      have hpt : phiInv_st p y ∈ V2 := hy.2
      have hEq : phi_st p (phiInv_st p y) = y := (hStProps p hpΩ).2.2.1 y hy.1.1
      have hP1 := hB_props p hp _ (h2s hpt)
      rw [hEq] at hP1
      exact ⟨hP1.2.1, by simpa [Set.mem_preimage, (hJProps p hpΩ).2.1 y hy.1.2] using hy⟩
    have hMap_Hbar : Set.MapsTo (H_bar p) W_s V1 := fun w hw => by
      have hpt : phiInv_st p (Φ_JInv p w) ∈ V2 := hw.2.2
      have hEq1 : phi_st p (phiInv_st p (Φ_JInv p w)) = Φ_JInv p w := (hStProps p hpΩ).2.2.1 _ hw.2.1.1
      have hEq2 : Φ_J p (Φ_JInv p w) = w := (hJProps p hpΩ).2.2.1 w hw.1.1
      have h1 := hM1 hpt
      simpa [Φ_std, hEq1, hEq2] using h1
    have hMap_HbarInv : Set.MapsTo (H_barInv p) V1 W_s := fun z hz => by
      have hP1 := hA_props p hp z (h1s hz)
      exact ⟨⟨hP1.1, (hHbarProps p hpΩ).1 (s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le (h1s hz))⟩,
        ⟨hP1.2.1, hM2 hz⟩⟩
    have hMap_JInv : Set.MapsTo (Φ_JInv p) W_s W_t := fun w hw => hw.2
    have hMap_phiInvSt : Set.MapsTo (phiInv_st p) W_t V2 := fun y hy => hy.2
    have hV1raw_o : IsOpen (s33b2a1b_swapConjPhase ⁻¹' V1) := h1o.preimage hScont
    have hV1raw_c : f1IsConic (s33b2a1b_swapConjPhase ⁻¹' V1) := fun z hz c hc => by
      have hEq : s33b2a1b_swapConjPhase (z.1, c • z.2) =
          ((s33b2a1b_swapConjPhase z).1, star c • (s33b2a1b_swapConjPhase z).2) :=
        Prod.ext rfl (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase, Pi.smul_apply, smul_eq_mul])
      simpa [Set.mem_preimage, hEq] using h1c _ hz (star c) (star_ne_zero.mpr hc)
    have hV1raw_sub : s33b2a1b_swapConjPhase ⁻¹' V1 ⊆ h3Tube V_src_raw rZ_s rTh_s := fun z hz => by
      have h1 := s33b2a1b_h3Tube_mono hVs2_sub' hrZs2_le hrThs2_le (h1s hz)
      rw [← s33b2a1b_h3Tube_swapConj] at h1
      simpa [s33b2a1b_swapConjPhase_invol] using h1
    have hWsConj_o : IsOpen (f1ConjPhaseSet W_s) := hWso.preimage hQcont
    have hWsConj_c : f1IsConic (f1ConjPhaseSet W_s) := s33b2a1b_conjSet_conic hWsc
    have hWsConj_sub : f1ConjPhaseSet W_s ⊆ U_s ∩ phiInv_st_bar (h4ConjParamV1 p) ⁻¹' h3Tube V_src_raw rZ_s rTh_s := by
      intro w hw
      refine ⟨by simpa [f1ConjPhaseSet, s33b2a1b_conjVec_invol] using hw.1.2, ?_⟩
      have h1 : H_bar p (g5ConjPhasePt w) ∈ V1 := hMap_Hbar hw
      have h2 := s33b2a1b_h3Tube_mono hVs2_sub' hrZs2_le hrThs2_le (h1s h1)
      rw [← s33b2a1b_h3Tube_swapConj] at h2
      simpa [H_bar, s33b2a1b_conjPhase_invol, s33b2a1b_swapConjPhase_invol] using h2
    refine ⟨fun m P hP => ?_, fun m Q hQ => ?_⟩
    · have hP0 : f1ZIsAnalytic m (s33b2a1b_swapConjPhase ⁻¹' V1) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj P)) := by
        rw [s33b2a1b_swapOp_comm_conj]
        have hSw1 := (hSwapSheaf V1 (s33b2a1b_swapPhase ⁻¹' V1) h1o h1c
          ((h1s.trans (s33b2a1b_h3Tube_mono hVs2_sub' hrZs2_le hrThs2_le)).trans (s33b2a1b_h3Tube_sub_sector _ _ _))
          (h1o.preimage s33b2a1b_swapPhase_cont)
          (fun q hq c hc => by
            have hEq : s33b2a1b_swapPhase (q.1, c • q.2) = ((s33b2a1b_swapPhase q).1, c • (s33b2a1b_swapPhase q).2) :=
              Prod.ext rfl (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapPhase, Pi.smul_apply, smul_eq_mul])
            simpa [Set.mem_preimage, hEq] using h1c _ hq c hc)
          (fun q hq => ((s33b2a1b_h3Tube_mono hVs2_sub' hrZs2_le hrThs2_le) (h1s hq)).1)
          (fun q hq => hq)).2.2.2.2.1 m P hP
        have hC := hB2a.2.2.2.2.2.2.2.1 m _ _ hSw1.1
        have hEqSet : f1ConjPhaseSet (s33b2a1b_swapPhase ⁻¹' V1) = s33b2a1b_swapConjPhase ⁻¹' V1 := by
          ext q; simp [f1ConjPhaseSet, s33b2a1b_swapPhase, s33b2a1b_swapConjPhase, conjVec]
        rwa [hEqSet] at hC
      have hP1 : f1ZIsAnalytic m (f1ConjPhaseSet W_s) (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj P))) :=
        (((hBarProps _ hpbar).2.2.2.2.2.2.2.1 _ _ hV1raw_o hV1raw_c hV1raw_sub hWsConj_o hWsConj_c hWsConj_sub
          (fun w hw => by
            have h1 := hMap_Hbar hw
            simpa [Set.mem_preimage, H_bar, g5ConjPhasePt, s33b2a1b_conjVec_invol] using h1)).2.2.2.2.1 m _ hP0).1
      have hP2 : f1ZIsAnalytic m W_s (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj P)))) := by
        have h1 := hB2a.2.2.2.2.2.2.2.1 m _ _ hP1
        have hEqSet : f1ConjPhaseSet (f1ConjPhaseSet W_s) = W_s := by
          ext q; simp [f1ConjPhaseSet, s33b2a1b_conjVec_invol]
        rwa [hEqSet] at h1
      have hP3 : f1ZIsAnalytic m W_t (JOp_i p (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj P))))) :=
        (((hJProps p hpΩ).2.2.2.2.2.2.1 W_s W_t hWso hWsc (fun w hw => hw.1.1) hWto hWtc (fun y hy => hy.1.2)
          hMap_PhiJ).2.2.2.2.1 m _ hP2).1
      have hEq1 : f1ZEqOn W_t (straightInv p (ψ_std p P))
          (JOp_i p (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj P))))) :=
        (hStProps p hpΩ).2.2.2.2.2.2.2.2.1 W_t hWto hWtc (fun y hy => ⟨hy.1.1, s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le (h2s hy.2)⟩) m _ hP3
      have hEq2 : f1ZEqOn W_s (JOpInv_i p (straightInv p (ψ_std p P)))
          (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj P)))) := by
        have hA := ((hJProps p hpΩ).2.2.2.2.2.2.2.1 W_t W_s hWto hWtc (fun y hy => hy.1.2) hWso hWsc
          (fun w hw => ⟨hw.1.1, hw.2.1.2⟩) hMap_JInv).1 _ _ hEq1
        have hB := (hJProps p hpΩ).2.2.2.2.2.2.2.2.1 W_s hWso hWsc (fun w hw => ⟨hw.1.1, hw.2.1.2⟩) m _ hP2
        exact fun d q hq => (hA d q hq).trans (hB d q hq)
      have hEq3 : f1ZEqOn (f1ConjPhaseSet W_s) (f1ZConj (JOpInv_i p (straightInv p (ψ_std p P))))
          (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj P))) := fun d w hw => by
        have h1 := congrArg star (hEq2 d (g5ConjPhasePt w) hw)
        simpa [f1ZConj, g5ConjPhasePt, s33b2a1b_conjVec_invol] using h1
      have hEq4 : f1ZEqOn (s33b2a1b_swapConjPhase ⁻¹' V1)
          (straight_bar (h4ConjParamV1 p) (f1ZConj (JOpInv_i p (straightInv p (ψ_std p P)))))
          (h4LinearBaseOp s33b2a1b_swapM (f1ZConj P)) := by
        have hA := ((hBarProps _ hpbar).2.2.2.2.2.2.1 (f1ConjPhaseSet W_s) (s33b2a1b_swapConjPhase ⁻¹' V1)
          hWsConj_o hWsConj_c (fun w hw => by simpa [f1ConjPhaseSet, s33b2a1b_conjVec_invol] using hw.1.2) hV1raw_o hV1raw_c hV1raw_sub
          (fun z hz => by
            have h1 := hMap_HbarInv (by simpa [s33b2a1b_swapConjPhase_invol] using hz : s33b2a1b_swapConjPhase z ∈ V1)
            simpa [f1ConjPhaseSet, H_barInv, g5ConjPhasePt, s33b2a1b_swapConjPhase_invol, s33b2a1b_conjVec_invol] using h1)).1 _ _ hEq3
        have hB := (hBarProps _ hpbar).2.2.2.2.2.2.2.2.2 _ hV1raw_o hV1raw_c hV1raw_sub m _ hP0
        exact fun d z hz => (hA d z hz).trans (hB d z hz)
      intro d q hq
      have h1 := congrArg star (hEq4 d (s33b2a1b_swapConjPhase q) (by simpa [s33b2a1b_swapConjPhase_invol] using hq))
      have hL : ψ_stdInv p (ψ_std p P) d q.1 q.2 =
          star (straight_bar (h4ConjParamV1 p) (f1ZConj (JOpInv_i p (straightInv p (ψ_std p P)))) d
            (s33b2a1b_swapConjPhase q).1 (s33b2a1b_swapConjPhase q).2) := by
        change h4LinearBaseOp s33b2a1b_swapM (f1ZConj _) d q.1 q.2 = _
        unfold h4LinearBaseOp f1ZConj; rw [s33b2a1b_swapM_inv_tr]
        have hx1 : conjVec (s33b2a1b_swapM.mulVec q.1) = (s33b2a1b_swapConjPhase q).1 := by
          ext i; fin_cases i <;> simp [conjVec, s33b2a1b_swapM, s33b2a1b_swapConjPhase, dotProduct, Fin.sum_univ_three]
        have hx2 : conjVec (s33b2a1b_swapM.mulVec q.2) = (s33b2a1b_swapConjPhase q).2 := by
          ext i; fin_cases i <;> simp [conjVec, s33b2a1b_swapM, s33b2a1b_swapConjPhase, dotProduct, Fin.sum_univ_three]
        rw [hx1, hx2]
      have hR : star (h4LinearBaseOp s33b2a1b_swapM (f1ZConj P) d (s33b2a1b_swapConjPhase q).1 (s33b2a1b_swapConjPhase q).2) =
          P d q.1 q.2 := by
        unfold h4LinearBaseOp f1ZConj; rw [s33b2a1b_swapM_inv_tr, star_star]
        have hx1 : conjVec (s33b2a1b_swapM.mulVec (s33b2a1b_swapConjPhase q).1) = q.1 := by
          ext i; fin_cases i <;> simp [conjVec, s33b2a1b_swapM, s33b2a1b_swapConjPhase]
        have hx2 : conjVec (s33b2a1b_swapM.mulVec (s33b2a1b_swapConjPhase q).2) = q.2 := by
          ext i; fin_cases i <;> simp [conjVec, s33b2a1b_swapM, s33b2a1b_swapConjPhase]
        rw [hx1, hx2]
      rw [hL, h1, hR]
    · have hQ1 : f1ZIsAnalytic m W_t (straightInv p Q) :=
        (((hStProps p hpΩ).2.2.2.2.2.2.2.1 V2 W_t h2o h2c (h2s.trans (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le))
          hWto hWtc (fun y hy => ⟨hy.1.1, s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le (h2s hy.2)⟩)
          hMap_phiInvSt).2.2.2.2.1 m Q hQ).1
      have hQ2 : f1ZIsAnalytic m W_s (JOpInv_i p (straightInv p Q)) :=
        (((hJProps p hpΩ).2.2.2.2.2.2.2.1 W_t W_s hWto hWtc (fun y hy => hy.1.2)
          hWso hWsc (fun w hw => ⟨hw.1.1, hw.2.1.2⟩) hMap_JInv).2.2.2.2.1 m _ hQ1).1
      have hQ3 : f1ZIsAnalytic m (f1ConjPhaseSet W_s) (f1ZConj (JOpInv_i p (straightInv p Q))) :=
        hB2a.2.2.2.2.2.2.2.1 m W_s _ hQ2
      have hEq1 : f1ZEqOn (f1ConjPhaseSet W_s)
          (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj (ψ_stdInv p Q))))
          (f1ZConj (JOpInv_i p (straightInv p Q))) := by
        have hSw : h4LinearBaseOp s33b2a1b_swapM (f1ZConj (ψ_stdInv p Q)) =
            straight_bar (h4ConjParamV1 p) (f1ZConj (JOpInv_i p (straightInv p Q))) := by
          simp only [ψ_stdInv]
          rw [s33b2a1b_swapOp_comm_conj, s33b2a1b_swapOp_invol]
          funext d y q; simp [f1ZConj, s33b2a1b_conjVec_invol]
        rw [hSw]
        exact (hBarProps _ hpbar).2.2.2.2.2.2.2.2.1 (f1ConjPhaseSet W_s) hWsConj_o hWsConj_c hWsConj_sub m _ hQ3
      have hEq2 : f1ZEqOn W_s
          (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj (ψ_stdInv p Q)))))
          (JOpInv_i p (straightInv p Q)) := fun d w hw => by
        have h1 := congrArg star (hEq1 d (g5ConjPhasePt w) (by simpa [f1ConjPhaseSet, g5ConjPhasePt, s33b2a1b_conjVec_invol] using hw))
        simpa [f1ZConj, g5ConjPhasePt, s33b2a1b_conjVec_invol] using h1
      have hEq3 : f1ZEqOn W_t
          (JOp_i p (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj (ψ_stdInv p Q))))))
          (straightInv p Q) := by
        have hA := ((hJProps p hpΩ).2.2.2.2.2.2.1 W_s W_t hWso hWsc (fun w hw => hw.1.1)
          hWto hWtc (fun y hy => hy.1.2) hMap_PhiJ).1 _ _ hEq2
        have hB := (hJProps p hpΩ).2.2.2.2.2.2.2.2.2 W_t hWto hWtc (fun y hy => hy.1.2) m _ hQ1
        exact fun d y hy => (hA d y hy).trans (hB d y hy)
      have hA := ((hStProps p hpΩ).2.2.2.2.2.2.1 W_t V2 hWto hWtc (fun y hy => hy.1.1)
        h2o h2c (h2s.trans (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le)) hMap_phiSt).1 _ _ hEq3
      have hB := (hStProps p hpΩ).2.2.2.2.2.2.2.2.2 V2 h2o h2c (h2s.trans (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le)) m Q hQ
      exact fun d pt hpt => (hA d pt hpt).trans (hB d pt hpt)
  -- Universal subchart `f4FamilyIsAnalytic` preservation for `ψ_std` and `ψ_stdInv` on ANY open `Ω'' ⊆ Ω_B`.
  have hPsiStdFam : ∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ)
      (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_B →
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s2 rZ_s2 rTh_s2 →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t2 rZ_t2 rTh_t2 →
      (∀ p ∈ Ω'', Set.MapsTo (Φ_std p) V2 V1) →
      f4FamilyIsAnalytic m Ω'' V1 P →
      f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_std p (P p)) := by
    intro Ω'' V1 V2 m P hΩ''o hΩ''sub h1o h1c h1s h2o h2c h2s hMapP hP
    refine hS0.2.2.2.2 m Ω'' V2 (fun p => ψ_std p (P p)) hΩ''o h2o h2c
      (fun p hp => ((hPsiStdSheaf p (hΩ''sub hp) V1 V2 h1o h1c h1s h2o h2c h2s (hMapP p hp)).2.2.2.2.1 m (P p)
        (s33b2a1b_f4_of_pt hP hp)).1.1) (fun p₁ hp₁ pt₁ hpt₁ => ?_)
    have hP1 := hB_props p₁ (hΩ''sub hp₁) pt₁ (h2s hpt₁)
    let y₁ := phi_st p₁ pt₁
    let z₁ := Φ_J p₁ y₁
    obtain ⟨Ω_1, W_z, hΩ1o, hp1_1, hΩ1sub, hWzo, hWzc, hz1W, hWzSub, hMapHz⟩ :=
      hTube.1.1 (f := H_bar) hΩ''o (hUJso.inter hUsConjO)
        (fun w hw c hc => ⟨hUJsc w hw.1 c hc, hUsConjC w hw.2 c hc⟩)
        (fun w hw => hUJsSec hw.1) h1o h1c
        (hHbarAn.continuousOn.mono (Set.prod_mono (hΩ''sub.trans hΩB_in) Set.inter_subset_right))
        (fun p hp w hw c hc => (hHbarProps p (hΩB_in (hΩ''sub hp))).2.2.2.1 w hw.2 c hc)
        hp₁ hP1.2.1 (hMapP p₁ hp₁ hpt₁)
    obtain ⟨Ω_2, W_y, hΩ2o, hp1_2, hΩ2sub, hWyo, hWyc, hy1W, hWySub, hMapJy⟩ :=
      hTube.1.1 hΩ1o (hUto.inter hUJto)
        (fun y hy c hc => ⟨hUtc y hy.1 c hc, hUJtc y hy.2 c hc⟩)
        (fun y hy => hUtSec hy.1) hWzo hWzc
        (hPhiJAn.continuousOn.mono (Set.prod_mono (hΩ1sub.trans (hΩ''sub.trans hΩB_in)) Set.inter_subset_right))
        (fun p hp y hy c hc => (hJProps p (hΩB_in (hΩ''sub (hΩ1sub hp)))).2.2.2.1 y hy.2 c hc)
        hp1_1 hP1.1 hz1W
    obtain ⟨Ω_3, W_pt, hΩ3o, hp1_3, hΩ3sub, hWpto, hWptc, hpt1W, hWptSub, hMapSt⟩ :=
      hTube.1.1 hΩ2o h2o h2c (h2s.trans (s33b2a1b_h3Tube_sub_sector _ _ _)) hWyo hWyc
        (hPhiStAn.continuousOn.mono (Set.prod_mono (hΩ2sub.trans (hΩ1sub.trans (hΩ''sub.trans hΩB_in)))
          (h2s.trans (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le))))
        (fun p hp pt hpt c hc => (hStProps p (hΩB_in (hΩ''sub (hΩ1sub (hΩ2sub hp))))).2.2.2.1 pt
          (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le (h2s hpt)) c hc)
        hp1_2 hpt₁ hy1W
    have hΩ1_bar_o : IsOpen (h4ConjParamV1 ⁻¹' Ω_1) := hΩ1o.preimage hPcont
    have hP_1 : f4FamilyIsAnalytic m (h4ConjParamV1 ⁻¹' Ω_1) (s33b2a1b_swapConjPhase ⁻¹' V1)
        (fun pbar => h4LinearBaseOp s33b2a1b_swapM (f1ZConj (P (h4ConjParamV1 pbar)))) := by
      have hPreEq : h4ConjParamV1 ⁻¹' (h4ConjParamV1 ⁻¹' Ω_1) = Ω_1 := by
        ext p; simp [s33b2a1b_conjParam_invol]
      exact hS0.1.2 m (h4ConjParamV1 ⁻¹' Ω_1) V1 P hΩ1_bar_o
        (by rw [hPreEq]; exact s33b2a1b_f4_mono hΩ1o hΩ1sub h1o h1c Subset.rfl hP)
    have hP_2 : f4FamilyIsAnalytic m (h4ConjParamV1 ⁻¹' Ω_1) (f1ConjPhaseSet W_z)
        (fun pbar => straightInv_bar pbar (h4LinearBaseOp s33b2a1b_swapM (f1ZConj (P (h4ConjParamV1 pbar))))) :=
      hSubBar.2 (h4ConjParamV1 ⁻¹' Ω_1) (s33b2a1b_swapConjPhase ⁻¹' V1) (f1ConjPhaseSet W_z) m _
        hΩ1_bar_o (fun pbar hpbar => hΩB_in (hΩ''sub (hΩ1sub hpbar)))
        (h1o.preimage hScont)
        (fun z hz c hc => by
          have hEq : s33b2a1b_swapConjPhase (z.1, c • z.2) =
              ((s33b2a1b_swapConjPhase z).1, star c • (s33b2a1b_swapConjPhase z).2) :=
            Prod.ext rfl (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase, Pi.smul_apply, smul_eq_mul])
          simpa [Set.mem_preimage, hEq] using h1c _ hz (star c) (star_ne_zero.mpr hc))
        (fun z hz => by
          have h1 := s33b2a1b_h3Tube_mono hVs2_sub' hrZs2_le hrThs2_le (h1s hz)
          rw [← s33b2a1b_h3Tube_swapConj] at h1; simpa [s33b2a1b_swapConjPhase_invol] using h1)
        (hWzo.preimage hQcont)
        (s33b2a1b_conjSet_conic hWzc)
        (fun w hw => by simpa [f1ConjPhaseSet, s33b2a1b_conjVec_invol] using (hWzSub hw).2)
        (fun pbar hpbar w hw => by
          have h1 := hMapHz (h4ConjParamV1 pbar) hpbar (show g5ConjPhasePt w ∈ W_z from hw)
          simpa [Set.mem_preimage, H_bar, g5ConjPhasePt, s33b2a1b_conjParam_invol, s33b2a1b_conjVec_invol,
            s33b2a1b_swapConjPhase_invol] using h1)
        hP_1
    have hP_3 : f4FamilyIsAnalytic m Ω_1 W_z
        (fun p => f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj (P p))))) := by
      have h1 := hS0.1.1 m Ω_1 (f1ConjPhaseSet W_z) _ hΩ1o hP_2
      have hEqSet : f1ConjPhaseSet (f1ConjPhaseSet W_z) = W_z := by ext w; simp [f1ConjPhaseSet, s33b2a1b_conjVec_invol]
      rw [hEqSet] at h1
      simpa only [s33b2a1b_conjParam_invol] using h1
    have hP_4 : f4FamilyIsAnalytic m Ω_2 W_y
        (fun p => JOp_i p (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp s33b2a1b_swapM (f1ZConj (P p)))))) :=
      hSubJ.1 Ω_2 W_z W_y m _ hΩ2o (hΩ2sub.trans (hΩ1sub.trans (hΩ''sub.trans hΩB_in)))
        hWzo hWzc (fun w hw => (hWzSub hw).1) hWyo hWyc (fun y hy => (hWySub hy).2)
        hMapJy (s33b2a1b_f4_mono hΩ2o hΩ2sub hWzo hWzc Subset.rfl hP_3)
    have hP_5 : f4FamilyIsAnalytic m Ω_3 W_pt (fun p => ψ_std p (P p)) :=
      hSubSt.1 Ω_3 W_y W_pt m _ hΩ3o (hΩ3sub.trans (hΩ2sub.trans (hΩ1sub.trans (hΩ''sub.trans hΩB_in))))
        hWyo hWyc (fun y hy => (hWySub hy).1) hWpto hWptc
        (hWptSub.trans (h2s.trans (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le)))
        hMapSt (s33b2a1b_f4_mono hΩ3o hΩ3sub hWyo hWyc Subset.rfl hP_4)
    exact ⟨Ω_3, W_pt, hΩ3o, hp1_3, hΩ3sub.trans (hΩ2sub.trans hΩ1sub), hWpto, hWptc, hpt1W, hWptSub, hP_5⟩
  have hPsiStdInvFam : ∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ)
      (Q : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_B →
      IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s2 rZ_s2 rTh_s2 →
      IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t2 rZ_t2 rTh_t2 →
      (∀ p ∈ Ω'', Set.MapsTo (Φ_stdInv p) V1 V2) →
      f4FamilyIsAnalytic m Ω'' V2 Q →
      f4FamilyIsAnalytic m Ω'' V1 (fun p => ψ_stdInv p (Q p)) := by
    intro Ω'' V1 V2 m Q hΩ''o hΩ''sub h1o h1c h1s h2o h2c h2s hMapQ hQ
    refine hS0.2.2.2.2 m Ω'' V1 (fun p => ψ_stdInv p (Q p)) hΩ''o h1o h1c
      (fun p hp => ((hPsiStdInvSheaf p (hΩ''sub hp) V2 V1 h2o h2c h2s h1o h1c h1s (hMapQ p hp)).2.2.2.2.1 m (Q p)
        (s33b2a1b_f4_of_pt hQ hp)).1.1) (fun p₁ hp₁ z₁ hz₁ => ?_)
    have hP1 := hA_props p₁ (hΩ''sub hp₁) z₁ (h1s hz₁)
    let w₁ := H_barInv p₁ z₁
    let y₁ := Φ_JInv p₁ w₁
    obtain ⟨Ω_1, W_y, hΩ1o, hp1_1, hΩ1sub, hWyo, hWyc, hy1W, hWySub, hMapStInv⟩ :=
      hTube.1.1 hΩ''o (hUto.inter hUJto)
        (fun y hy c hc => ⟨hUtc y hy.1 c hc, hUJtc y hy.2 c hc⟩)
        (fun y hy => hUtSec hy.1) h2o h2c
        (hPhiInvStAn.continuousOn.mono (Set.prod_mono (hΩ''sub.trans hΩB_in) Set.inter_subset_left))
        (fun p hp y hy c hc => (hStProps p (hΩB_in (hΩ''sub hp))).2.2.2.2.1 y hy.1 c hc)
        hp₁ hP1.2.1 (hMapQ p₁ hp₁ hz₁)
    obtain ⟨Ω_2, W_w, hΩ2o, hp1_2, hΩ2sub, hWwo, hWwc, hw1W, hWwSub, hMapJInv⟩ :=
      hTube.1.1 hΩ1o (hUJso.inter hUsConjO)
        (fun w hw c hc => ⟨hUJsc w hw.1 c hc, hUsConjC w hw.2 c hc⟩)
        (fun w hw => hUJsSec hw.1) hWyo hWyc
        (hPhiJInvAn.continuousOn.mono (Set.prod_mono (hΩ1sub.trans (hΩ''sub.trans hΩB_in)) Set.inter_subset_left))
        (fun p hp w hw c hc => (hJProps p (hΩB_in (hΩ''sub (hΩ1sub hp)))).2.2.2.2.1 w hw.1 c hc)
        hp1_1 ⟨hP1.1, (hHbarProps p₁ (hΩB_in (hΩ''sub hp₁))).1 (s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le (h1s hz₁))⟩ hy1W
    obtain ⟨Ω_3, W_z, hΩ3o, hp1_3, hΩ3sub, hWzo, hWzc, hz1W, hWzSub, hMapHInv⟩ :=
      hTube.1.1 hΩ2o h1o h1c (h1s.trans (s33b2a1b_h3Tube_sub_sector _ _ _)) hWwo hWwc
        (hHbarInvAn.continuousOn.mono (Set.prod_mono (hΩ2sub.trans (hΩ1sub.trans (hΩ''sub.trans hΩB_in)))
          (h1s.trans (s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le))))
        (fun p hp z hz c hc => (hHbarProps p (hΩB_in (hΩ''sub (hΩ1sub (hΩ2sub hp))))).2.2.2.2 z
          (s33b2a1b_h3Tube_mono hVs2_sub hrZs2_le hrThs2_le (h1s hz)) c hc)
        hp1_2 hz₁ hw1W
    have hQ_1 : f4FamilyIsAnalytic m Ω_1 W_y (fun p => straightInv p (Q p)) :=
      hSubSt.2 Ω_1 V2 W_y m Q hΩ1o (hΩ1sub.trans (hΩ''sub.trans hΩB_in))
        h2o h2c (h2s.trans (s33b2a1b_h3Tube_mono hVt2_sub hrZt2_le hrTht2_le))
        hWyo hWyc (fun y hy => (hWySub hy).1) hMapStInv (s33b2a1b_f4_mono hΩ1o hΩ1sub h2o h2c Subset.rfl hQ)
    have hQ_2 : f4FamilyIsAnalytic m Ω_2 W_w (fun p => JOpInv_i p (straightInv p (Q p))) :=
      hSubJ.2 Ω_2 W_y W_w m _ hΩ2o (hΩ2sub.trans (hΩ1sub.trans (hΩ''sub.trans hΩB_in)))
        hWyo hWyc (fun y hy => (hWySub hy).2) hWwo hWwc (fun w hw => (hWwSub hw).1)
        hMapJInv (s33b2a1b_f4_mono hΩ2o hΩ2sub hWyo hWyc Subset.rfl hQ_1)
    have hΩ2_bar_o : IsOpen (h4ConjParamV1 ⁻¹' Ω_2) := hΩ2o.preimage hPcont
    have hQ_3 : f4FamilyIsAnalytic m (h4ConjParamV1 ⁻¹' Ω_2) (f1ConjPhaseSet W_w)
        (fun pbar => f1ZConj (JOpInv_i (h4ConjParamV1 pbar) (straightInv (h4ConjParamV1 pbar) (Q (h4ConjParamV1 pbar))))) := by
      have hPreEq : h4ConjParamV1 ⁻¹' (h4ConjParamV1 ⁻¹' Ω_2) = Ω_2 := by ext p; simp [s33b2a1b_conjParam_invol]
      exact hS0.1.1 m (h4ConjParamV1 ⁻¹' Ω_2) W_w _ hΩ2_bar_o (by rwa [hPreEq])
    have hΩ3_bar_o : IsOpen (h4ConjParamV1 ⁻¹' Ω_3) := hΩ3o.preimage hPcont
    have hQ_4 : f4FamilyIsAnalytic m (h4ConjParamV1 ⁻¹' Ω_3) (s33b2a1b_swapConjPhase ⁻¹' W_z)
        (fun pbar => straight_bar pbar (f1ZConj (JOpInv_i (h4ConjParamV1 pbar)
          (straightInv (h4ConjParamV1 pbar) (Q (h4ConjParamV1 pbar)))))) :=
      hSubBar.1 (h4ConjParamV1 ⁻¹' Ω_3) (f1ConjPhaseSet W_w) (s33b2a1b_swapConjPhase ⁻¹' W_z) m _
        hΩ3_bar_o (fun pbar hpbar => hΩB_in (hΩ''sub (hΩ1sub (hΩ2sub (hΩ3sub hpbar)))))
        (hWwo.preimage hQcont)
        (s33b2a1b_conjSet_conic hWwc)
        (fun w hw => by simpa [f1ConjPhaseSet, s33b2a1b_conjVec_invol] using (hWwSub hw).2)
        (hWzo.preimage hScont)
        (fun z hz c hc => by
          have hEq : s33b2a1b_swapConjPhase (z.1, c • z.2) =
              ((s33b2a1b_swapConjPhase z).1, star c • (s33b2a1b_swapConjPhase z).2) :=
            Prod.ext rfl (funext fun j => by fin_cases j <;> simp [s33b2a1b_swapConjPhase, Pi.smul_apply, smul_eq_mul])
          simpa [Set.mem_preimage, hEq] using hWzc _ hz (star c) (star_ne_zero.mpr hc))
        (fun z hz => by
          have h1 := s33b2a1b_h3Tube_mono hVs2_sub' hrZs2_le hrThs2_le (h1s (hWzSub hz))
          rw [← s33b2a1b_h3Tube_swapConj] at h1; simpa [s33b2a1b_swapConjPhase_invol] using h1)
        (fun pbar hpbar z hz => by
          have h1 := hMapHInv (h4ConjParamV1 pbar) hpbar hz
          simpa [f1ConjPhaseSet, H_barInv, g5ConjPhasePt, s33b2a1b_conjParam_invol, s33b2a1b_swapConjPhase_invol,
            s33b2a1b_conjVec_invol] using h1)
        (s33b2a1b_f4_mono hΩ3_bar_o (Set.preimage_mono hΩ3sub) (hWwo.preimage hQcont)
          (s33b2a1b_conjSet_conic hWwc) Subset.rfl hQ_3)
    have hQ_5 : f4FamilyIsAnalytic m Ω_3 W_z (fun p => ψ_stdInv p (Q p)) := by
      have h1 := hS0.1.2 m Ω_3 (s33b2a1b_swapConjPhase ⁻¹' W_z) _ hΩ3o hQ_4
      change f4FamilyIsAnalytic m Ω_3 (s33b2a1b_swapConjPhase ⁻¹' (s33b2a1b_swapConjPhase ⁻¹' W_z)) _ at h1
      have hEqSet : s33b2a1b_swapConjPhase ⁻¹' (s33b2a1b_swapConjPhase ⁻¹' W_z) = W_z := by
        ext z; simp [s33b2a1b_swapConjPhase_invol]
      rw [hEqSet] at h1
      simpa only [ψ_stdInv, s33b2a1b_swapM, s33b2a1b_conjParam_invol] using h1
    exact ⟨Ω_3, W_z, hΩ3o, hp1_3, hΩ3sub.trans (hΩ2sub.trans hΩ1sub), hWzo, hWzc, hz1W, hWzSub, hQ_5⟩
  -- Construct `(χ, χInv, lam, J)` on shrunk `(Ω_C, V_t3)` and invoke `T_h_4b2b_universal_intertwiner_uniform_v1`!
  let emb : H3ModQ → F1PhasePt := fun q => (![0, q 0, q 1], ![1, 0, 0])
  have hEmbAn : ∀ q : H3ModQ, AnalyticAt ℂ emb q := fun q =>
    (AnalyticAt.pi fun j => by fin_cases j; exact analyticAt_const; exact (s33b2a1b_p2 0).analyticAt q; exact (s33b2a1b_p2 1).analyticAt q).prod
      analyticAt_const
  have hEmbT : ∀ q ∈ V_t2, emb q ∈ h3Tube V_t2 rZ_t2 rTh_t2 := fun q hq =>
    ⟨one_ne_zero, by
      have hEq : h3BaseQ (emb q) = q := funext fun j => by fin_cases j <;> simp [h3BaseQ, emb]
      rwa [hEq], by simpa [emb] using hrZt2, by simpa [emb] using hrTht2, by simpa [emb] using hrTht2⟩
  have hEmbS : ∀ u ∈ V_s2, emb u ∈ h3Tube V_s2 rZ_s2 rTh_s2 := fun u hu =>
    ⟨one_ne_zero, by
      have hEq : h3BaseQ (emb u) = u := funext fun j => by fin_cases j <;> simp [h3BaseQ, emb]
      rwa [hEq], by simpa [emb] using hrZs2, by simpa [emb] using hrThs2, by simpa [emb] using hrThs2⟩
  let χ : H1PassiveParameterV1 k → H3ModQ → H3ModQ := fun p q => h3BaseQ (Φ_std p (emb q))
  let χInv : H1PassiveParameterV1 k → H3ModQ → H3ModQ := fun p u => h3BaseQ (Φ_stdInv p (emb u))
  let lam : H1PassiveParameterV1 k → H3ModQ → ℂ := fun p q => (Φ_std p (emb q)).2 0
  have hχAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ x.1 x.2) (Ω_B ×ˢ V_t2) := by
    intro ⟨p, q⟩ ⟨hp, hq⟩
    have hComp : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => Φ_std x.1 (emb x.2)) (p, q) :=
      AnalyticAt.comp (g := fun y : H1PassiveParameterV1 k × F1PhasePt => Φ_std y.1 y.2)
        (f := fun x : H1PassiveParameterV1 k × H3ModQ => (x.1, emb x.2))
        (hPhiStdAn (p, emb q) ⟨hp, hEmbT q hq⟩)
        (analyticAt_fst.prod (AnalyticAt.comp (g := emb) (f := Prod.snd) (hEmbAn q) analyticAt_snd))
    refine AnalyticAt.pi fun j => ?_
    fin_cases j
    · exact ((s33b2a1b_p3 1).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt _ |>.comp
        (f := fun x : H1PassiveParameterV1 k × H3ModQ => Φ_std x.1 (emb x.2)) hComp
    · exact ((s33b2a1b_p3 2).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt _ |>.comp
        (f := fun x : H1PassiveParameterV1 k × H3ModQ => Φ_std x.1 (emb x.2)) hComp
  have hχInvAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv x.1 x.2) (Ω_B ×ˢ V_s2) := by
    intro ⟨p, u⟩ ⟨hp, hu⟩
    have hComp : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => Φ_stdInv x.1 (emb x.2)) (p, u) :=
      AnalyticAt.comp (g := fun y : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv y.1 y.2)
        (f := fun x : H1PassiveParameterV1 k × H3ModQ => (x.1, emb x.2))
        (hPhiStdInvAn (p, emb u) ⟨hp, hEmbS u hu⟩)
        (analyticAt_fst.prod (AnalyticAt.comp (g := emb) (f := Prod.snd) (hEmbAn u) analyticAt_snd))
    refine AnalyticAt.pi fun j => ?_
    fin_cases j
    · exact ((s33b2a1b_p3 1).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt _ |>.comp
        (f := fun x : H1PassiveParameterV1 k × H3ModQ => Φ_stdInv x.1 (emb x.2)) hComp
    · exact ((s33b2a1b_p3 2).comp (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt _ |>.comp
        (f := fun x : H1PassiveParameterV1 k × H3ModQ => Φ_stdInv x.1 (emb x.2)) hComp
  have hLamAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => lam x.1 x.2) (Ω_B ×ˢ V_t2) := by
    intro ⟨p, q⟩ ⟨hp, hq⟩
    have hComp : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => Φ_std x.1 (emb x.2)) (p, q) :=
      AnalyticAt.comp (g := fun y : H1PassiveParameterV1 k × F1PhasePt => Φ_std y.1 y.2)
        (f := fun x : H1PassiveParameterV1 k × H3ModQ => (x.1, emb x.2))
        (hPhiStdAn (p, emb q) ⟨hp, hEmbT q hq⟩)
        (analyticAt_fst.prod (AnalyticAt.comp (g := emb) (f := Prod.snd) (hEmbAn q) analyticAt_snd))
    exact ((s33b2a1b_p3 0).comp (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).analyticAt _ |>.comp
      (f := fun x : H1PassiveParameterV1 k × H3ModQ => Φ_std x.1 (emb x.2)) hComp
  have hχ_props : ∀ p ∈ Ω_B, ∀ q ∈ V_t2,
      χ p q ∈ V_s2 ∧ lam p q ≠ 0 ∧
      (∀ t : ℂ, t ≠ 0 → Φ_std p (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ p q 0, χ p q 1], ![lam p q * t, 0, 0])) ∧
      χInv p (χ p q) = q := by
    intro p hp q hq
    have hP1 := hB_props p hp (emb q) (hEmbT q hq)
    have hSky := hSkyPres p (hΩB_in hp) q (hVt2_sub hq) hP1.1.2 hP1.2.1.2
    have hχMem : χ p q ∈ V_s2 := hP1.2.2.2.1
    have hLamNe : lam p q ≠ 0 := hP1.2.2.1
    have hEq1 : Φ_std p (emb q) = ((emb (χ p q)).1, lam p q • (emb (χ p q)).2) := by
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · fin_cases j
        · simpa [emb, Φ_std, H_bar, s33b2a1b_swapConjPhase] using hSky.1
        · simp [emb, χ, h3BaseQ]
        · simp [emb, χ, h3BaseQ]
      · fin_cases j
        · simp [emb, lam, Pi.smul_apply, smul_eq_mul]
        · simpa [emb, Φ_std, H_bar, s33b2a1b_swapConjPhase] using hSky.2.1
        · simpa [emb, Φ_std, H_bar, s33b2a1b_swapConjPhase] using hSky.2.2
    have hT : ∀ t : ℂ, t ≠ 0 → Φ_std p (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ p q 0, χ p q 1], ![lam p q * t, 0, 0]) := by
      intro t ht
      have hSc : (![0, q 0, q 1], ![t, 0, 0]) = ((emb q).1, t • (emb q).2) :=
        Prod.ext rfl (funext fun j => by fin_cases j <;> simp [emb, Pi.smul_apply, smul_eq_mul])
      rw [hSc, hStdHom p hp (emb q) (hEmbT q hq) t ht, hEq1]
      refine Prod.ext rfl (funext fun j => ?_)
      fin_cases j <;> simp [emb, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hInv : χInv p (χ p q) = q := by
      have h1 : Φ_stdInv p (Φ_std p (emb q)) = emb q := hStdLeftInv p hp (emb q) (hEmbT q hq)
      have hA := hA_props p hp (emb (χ p q)) (hEmbS (χ p q) hχMem)
      have hHomInv : Φ_stdInv p ((emb (χ p q)).1, lam p q • (emb (χ p q)).2) =
          ((Φ_stdInv p (emb (χ p q))).1, lam p q • (Φ_stdInv p (emb (χ p q))).2) := by
        have hHbarHom : H_barInv p ((emb (χ p q)).1, lam p q • (emb (χ p q)).2) =
            ((H_barInv p (emb (χ p q))).1, lam p q • (H_barInv p (emb (χ p q))).2) :=
          (hHbarProps p (hΩB_in hp)).2.2.2.2 (emb (χ p q))
            (s33b2a1b_h3Tube_mono hVs2_sub' hrZs2_le hrThs2_le (hEmbS _ hχMem)) _ hLamNe
        simp only [Φ_stdInv]
        rw [hHbarHom, (hJProps p (hΩB_in hp)).2.2.2.2.1 _ hA.1 _ hLamNe,
          (hStProps p (hΩB_in hp)).2.2.2.2.1 _ hA.2.1.1 _ hLamNe]
      rw [hEq1, hHomInv] at h1
      ext j; fin_cases j
      · simpa [χInv, h3BaseQ, emb] using congrFun (congrArg Prod.fst h1) 1
      · simpa [χInv, h3BaseQ, emb] using congrFun (congrArg Prod.fst h1) 2
    exact ⟨hχMem, hLamNe, hT, hInv⟩
  -- Analytic determinant `det(D_q χ p q)` and holomorphic square root `J p q`.
  let detFn : H1PassiveParameterV1 k × H3ModQ → ℂ := fun x =>
    fderiv ℂ (fun w => χ x.1 w 0) x.2 ![1, 0] * fderiv ℂ (fun w => χ x.1 w 1) x.2 ![0, 1] -
    fderiv ℂ (fun w => χ x.1 w 0) x.2 ![0, 1] * fderiv ℂ (fun w => χ x.1 w 1) x.2 ![1, 0]
  have hDetAn : AnalyticOnNhd ℂ detFn (Ω_B ×ˢ V_t2) := by
    have hPart : ∀ (j : Fin 2) (v : H3ModQ),
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => fderiv ℂ (fun w => χ x.1 w j) x.2 v) (Ω_B ×ˢ V_t2) := by
      intro j v x hx
      have hFj : AnalyticOnNhd ℂ (fun y : H1PassiveParameterV1 k × H3ModQ => χ y.1 y.2 j) (Ω_B ×ˢ V_t2) :=
        fun y hy => ((s33b2a1b_p2 j).analyticAt _).comp (f := fun z : H1PassiveParameterV1 k × H3ModQ => χ z.1 z.2) (hχAn y hy)
      have hAn := ((ContinuousLinearMap.apply ℂ ℂ ((0 : H1PassiveParameterV1 k), v)).analyticAt _).comp
        ((hFj x hx).fderiv (𝕜 := ℂ))
      refine hAn.congr ?_
      filter_upwards [(hΩBo.prod Metric.isOpen_ball).mem_nhds hx] with y hy
      have hC := (hFj y hy).differentiableAt.hasFDerivAt.comp y.2
        ((hasFDerivAt_const (𝕜 := ℂ) y.1 y.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) y.2))
      exact (congrArg (fun L : H3ModQ →L[ℂ] ℂ => L v) hC.fderiv).symm
    intro x hx
    exact ((hPart 0 ![1, 0] x hx).mul (hPart 1 ![0, 1] x hx)).sub
      ((hPart 0 ![0, 1] x hx).mul (hPart 1 ![1, 0] x hx))
  have hDet0Ne : detFn (p₀, q₀_tgt) ≠ 0 := by
    have hD1 : DifferentiableAt ℂ (χ p₀) q₀_tgt :=
      ((hχAn (p₀, q₀_tgt) ⟨hp0B, Metric.mem_ball_self hρt⟩).comp (f := fun w : H3ModQ => (p₀, w))
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hD2 : DifferentiableAt ℂ (χInv p₀) (χ p₀ q₀_tgt) :=
      ((hχInvAn (p₀, χ p₀ q₀_tgt) ⟨hp0B, (hχ_props p₀ hp0B q₀_tgt (Metric.mem_ball_self hρt)).1⟩).comp
        (f := fun u : H3ModQ => (p₀, u)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    have hComp : (χInv p₀ ∘ χ p₀) =ᶠ[𝓝 q₀_tgt] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρt))
        (fun q hq => (hχ_props p₀ hp0B q hq).2.2.2)
    have hCLM : (fderiv ℂ (χInv p₀) (χ p₀ q₀_tgt)).comp (fderiv ℂ (χ p₀) q₀_tgt) = ContinuousLinearMap.id ℂ H3ModQ :=
      (hD2.hasFDerivAt.comp q₀_tgt hD1.hasFDerivAt).fderiv.symm.trans (hComp.fderiv_eq.trans (hasFDerivAt_id q₀_tgt).fderiv)
    let M1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) i
    let M2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => fderiv ℂ (χInv p₀) (χ p₀ q₀_tgt) (Pi.single j 1) i
    have hMul : M2 * M1 = 1 := by
      ext i j
      have hBasis : fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) =
          (fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) 0) • Pi.single 0 1 +
          (fderiv ℂ (χ p₀) q₀_tgt (Pi.single j 1) 1) • Pi.single 1 1 := by
        ext l; fin_cases l <;> simp
      have hEv := congrFun (congrArg (fun L : H3ModQ →L[ℂ] H3ModQ => L (Pi.single j 1)) hCLM) i
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hEv
      rw [hBasis, map_add, map_smul, map_smul] at hEv
      simpa [M1, M2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Pi.single_apply, mul_comm, eq_comm] using hEv
    have hM1det : M1.det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hMul
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    have hCoord : ∀ (i : Fin 2) (v : H3ModQ), fderiv ℂ (fun w => χ p₀ w i) q₀_tgt v = fderiv ℂ (χ p₀) q₀_tgt v i :=
      fun i v => congrArg (fun L : H3ModQ →L[ℂ] ℂ => L v)
        (((s33b2a1b_p2 i).hasFDerivAt.comp q₀_tgt hD1.hasFDerivAt).fderiv)
    have he0 : (![1, 0] : H3ModQ) = Pi.single 0 1 := funext fun j => by fin_cases j <;> simp
    have he1 : (![0, 1] : H3ModQ) = Pi.single 1 1 := funext fun j => by fin_cases j <;> simp
    have hDetEq : detFn (p₀, q₀_tgt) = M1.det := by
      simp only [detFn, hCoord, he0, he1, M1, Matrix.det_fin_two, Matrix.of_apply]
    rwa [hDetEq]
  let d0 : ℂ := detFn (p₀, q₀_tgt)
  let c0 : ℂ := Complex.exp (Complex.log d0 / 2)
  have hc0Ne : c0 ≠ 0 := Complex.exp_ne_zero _
  have hc0Sq : c0 ^ 2 = d0 := by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hDet0Ne]
  have hBallNhds : (Ω_B ×ˢ V_t2) ∩ (fun x => detFn x / d0) ⁻¹' AnalyticSquareRoot.domain ∈ 𝓝 (p₀, q₀_tgt) :=
    ((hDetAn.continuousOn.div_const d0).isOpen_inter_preimage (hΩBo.prod Metric.isOpen_ball)
      AnalyticSquareRoot.isOpen_domain).mem_nhds
      ⟨⟨hp0B, Metric.mem_ball_self hρt⟩, by rw [Set.mem_preimage, div_self hDet0Ne]; exact AnalyticSquareRoot.one_mem_domain⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hBallNhds
  obtain ⟨S_c, hSc, T_c, hTc, hSTc⟩ := hBallNhds
  obtain ⟨Ω_C, hΩcS, hΩCo, hp0C⟩ := _root_.mem_nhds_iff.mp hSc
  obtain ⟨ρ_t3, hρt3, hBt3T⟩ := Metric.mem_nhds_iff.mp hTc
  let V_t3 : Set H3ModQ := Metric.ball q₀_tgt ρ_t3
  have hΩC_B : Ω_C ⊆ Ω_B := fun p hp => (hSTc (Set.mk_mem_prod (hΩcS hp) (mem_of_mem_nhds hTc))).1.1
  have hVt3_sub : V_t3 ⊆ V_t2 := fun q hq => (hSTc (Set.mk_mem_prod (hΩcS hp0C) (hBt3T hq))).1.2
  let J : H1PassiveParameterV1 k → H3ModQ → ℂ := fun p q => c0 * AnalyticSquareRoot.branch (detFn (p, q) / d0)
  have hInDom : ∀ x ∈ Ω_C ×ˢ V_t3, detFn x / d0 ∈ AnalyticSquareRoot.domain := fun x hx =>
    (hSTc (Set.mk_mem_prod (hΩcS hx.1) (hBt3T hx.2))).2
  have hJAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J x.1 x.2) (Ω_C ×ˢ V_t3) := fun x hx =>
    analyticAt_const.mul ((AnalyticSquareRoot.analyticAt_branch (hInDom x hx)).comp
      (f := fun y : H1PassiveParameterV1 k × H3ModQ => detFn y / d0)
      ((hDetAn x ⟨hΩC_B hx.1, hVt3_sub hx.2⟩).div analyticAt_const hDet0Ne))
  have hJProps_sq : ∀ p ∈ Ω_C, ∀ q ∈ V_t3, J p q ≠ 0 ∧ (J p q) ^ 2 = detFn (p, q) := by
    intro p hp q hq
    have hD := hInDom (p, q) ⟨hp, hq⟩
    refine ⟨mul_ne_zero hc0Ne (AnalyticSquareRoot.branch_ne_zero hD), ?_⟩
    dsimp only [J]
    rw [mul_pow, hc0Sq, sq, AnalyticSquareRoot.branch_mul_branch hD, mul_div_cancel₀ _ hDet0Ne]
  -- Invoke `T_h_4b2b_universal_intertwiner_uniform_v1` (`hB2b`)!
  obtain ⟨Ω_1, V_t1, V_s1, rZ_1, rTh_1, A, AInv,
    hΩ1o, hp0_1, hΩ1sub, hVt1o, hVt1pc, hq0t1, hVt1sub, hVs1o, hVs1pc, hχ0s1, hVs1sub,
    hrZ1, hrZ1le, hrTh1, hrTh1le, hχMap1, hΦMap1, hB2bPt, _, hGenTAn, _, hGenTGev, _⟩ :=
    hB2b (H1PassiveParameterV1 k) Ω_C p₀ V_s2 V_t3 q₀_tgt rZ_s2 rTh_s2 rZ_t2 rTh_t2
      Φ_std Φ_stdInv χ χInv lam J ψ_std ψ_stdInv
      hΩCo hp0C Metric.isOpen_ball (convex_ball q₀_src ρ_s).isPreconnected
      Metric.isOpen_ball (convex_ball q₀_tgt ρ_t3).isPreconnected (Metric.mem_ball_self hρt3)
      hrZs2 hrThs2 hrZt2 hrTht2
      (hPhiStdAn.mono (Set.prod_mono hΩC_B (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl)))
      (hPhiStdInvAn.mono (Set.prod_mono hΩC_B Subset.rfl))
      (hχAn.mono (Set.prod_mono hΩC_B hVt3_sub))
      (hχInvAn.mono (Set.prod_mono hΩC_B Subset.rfl))
      (hLamAn.mono (Set.prod_mono hΩC_B hVt3_sub)) hJAn
      (fun p hp q hq =>
        let hp' := hχ_props p (hΩC_B hp) q (hVt3_sub hq)
        let hj' := hJProps_sq p hp q hq
        ⟨hp'.1, hp'.2.2.2, hp'.2.1, hj'.1, hj'.2⟩)
      (fun p hp =>
        ⟨fun pt hpt => hMapB p (hΩC_B hp) (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl hpt),
         fun pt hpt => hStdLeftInv p (hΩC_B hp) pt (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl hpt),
         fun pt hpt c hc => hStdHom p (hΩC_B hp) pt (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl hpt) c hc,
         fun pt hpt v => hStdSymp p (hΩC_B hp) pt (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl hpt) v,
         fun q hq t ht => (hχ_props p (hΩC_B hp) q (hVt3_sub hq)).2.2.1 t ht⟩)
      (fun p hp => s33b2a1b_sheaf_mono Subset.rfl (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl) (hPsiStdSheaf p (hΩC_B hp)))
      (fun p hp => s33b2a1b_sheaf_mono (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl) Subset.rfl (hPsiStdInvSheaf p (hΩC_B hp)))
      (fun p hp V1 V2 h1o h1c h1s h2o h2c h2s hM1 hM2 =>
        hPsiInvLaws p (hΩC_B hp) V1 V2 h1o h1c h1s h2o h2c (h2s.trans (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl)) hM1 hM2)
      (fun V1 V2 m P h1o h1c h1s h2o h2c h2s hM hP =>
        hPsiStdFam Ω_C V1 V2 m P hΩCo hΩC_B h1o h1c h1s h2o h2c
          (h2s.trans (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl)) hM hP)
      (fun V1 V2 m Q h1o h1c h1s h2o h2c h2s hM hQ =>
        hPsiStdInvFam Ω_C V1 V2 m Q hΩCo hΩC_B h1o h1c h1s h2o h2c
          (h2s.trans (s33b2a1b_h3Tube_mono hVt3_sub le_rfl le_rfl)) hM hQ)
  -- Final tiny shrink `(Ω', V_t', rZ_t', rTh_t')` so `MapsTo (Φ_std p) (h3Tube V_t' rZ_t' rTh_t') (h3Tube V_s1 rZ_s2 rTh_s2)`,
  -- giving `opModIsAnalytic 0 (h1SymbolCone V_t') (A p opModGen0)` directly!
  let pt₀_t : F1PhasePt := (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])
  let pt₀_s : F1PhasePt := (![0, q₀_src 0, q₀_src 1], ![1, 0, 0])
  have hPhi0_eq : Φ_std p₀ pt₀_t = (pt₀_s.1, (Φ_std p₀ pt₀_t).2 0 • pt₀_s.2) := by
    have hSky0 := hSkyPres p₀ hp0Ω q₀_tgt hq0t hPt0UJt hPt0Us
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · fin_cases j
      · simpa [pt₀_s, pt₀_t, Φ_std, H_bar, s33b2a1b_swapConjPhase] using hSky0.1
      · simpa [pt₀_s, pt₀_t, q₀_src, h3BaseQ, Φ_std, H_bar, s33b2a1b_swapConjPhase, s33b2a1b_conjAng] using congrFun hBase0 0
      · simpa [pt₀_s, pt₀_t, q₀_src, h3BaseQ, Φ_std, H_bar, s33b2a1b_swapConjPhase, s33b2a1b_conjAng] using congrFun hBase0 1
    · fin_cases j
      · simp [pt₀_s, Pi.smul_apply, smul_eq_mul]
      · simpa [pt₀_s, pt₀_t, Φ_std, H_bar, s33b2a1b_swapConjPhase] using hSky0.2.1
      · simpa [pt₀_s, pt₀_t, Φ_std, H_bar, s33b2a1b_swapConjPhase] using hSky0.2.2
  have hχ0_eq : χ p₀ q₀_tgt = q₀_src := hBase0
  have hq0s1 : q₀_src ∈ V_s1 := by rwa [← hχ0_eq]
  have hPhi0_in_Vs1 : Φ_std p₀ pt₀_t ∈ h3Tube V_s1 rZ_s2 rTh_s2 := by
    rw [hPhi0_eq]
    exact s33b2a1b_h3Tube_conic V_s1 rZ_s2 rTh_s2 pt₀_s
      ⟨one_ne_zero, by
        have hEq : h3BaseQ pt₀_s = q₀_src := funext fun j => by fin_cases j <;> simp [h3BaseQ, pt₀_s]
        rwa [hEq], by simpa [pt₀_s] using hrZs2, by simpa [pt₀_s] using hrThs2, by simpa [pt₀_s] using hrThs2⟩ _ hLam0Ne
  obtain ⟨Ω', ρ', rZ_t', rTh_t', hΩ'o, hp0', hΩ'sub, hρ', hBt'sub, hrZt', hrZt'le, hrTht', hrTht'le, hMapFinal⟩ :=
    hTube.1.2 hΩ1o hVt1o hrZ1 hrTh1
      (s33b2a1b_h3Tube_open hVs1o rZ_s2 rTh_s2) (s33b2a1b_h3Tube_conic V_s1 rZ_s2 rTh_s2)
      (hPhiStdAn.continuousOn.mono (Set.prod_mono (hΩ1sub.trans hΩC_B)
        (s33b2a1b_h3Tube_mono (hVt1sub.trans hVt3_sub) hrZ1le hrTh1le)))
      (fun p hp pt hpt c hc => hStdHom p (hΩC_B (hΩ1sub hp)) pt
        (s33b2a1b_h3Tube_mono (hVt1sub.trans hVt3_sub) hrZ1le hrTh1le hpt) c hc)
      hp0_1 hq0t1 hPhi0_in_Vs1
  let V_t' : Set H3ModQ := Metric.ball q₀_tgt ρ'
  have hΩ'_B : Ω' ⊆ Ω_B := hΩ'sub.trans (hΩ1sub.trans hΩC_B)
  have hVt'_t2 : V_t' ⊆ V_t2 := hBt'sub.trans (hVt1sub.trans hVt3_sub)
  have hrZt'_t2 : rZ_t' ≤ rZ_t2 := hrZt'le.trans hrZ1le
  have hrTht'_t2 : rTh_t' ≤ rTh_t2 := hrTht'le.trans hrTh1le
  refine ⟨Ω', V_t', V_s1, rZ_t', rTh_t', rZ_s2, rTh_s2, χ, χInv, lam, J, A, AInv,
    hΩ'o, hp0', hΩ'_B.trans hΩB_in,
    Metric.isOpen_ball, (convex_ball q₀_tgt ρ').isPreconnected, Metric.mem_ball_self hρ', hVt'_t2.trans hVt2_sub,
    hVs1o, hVs1pc, hq0s1, hVs1sub.trans hVs2_sub,
    hrZt', hrZt'_t2.trans hrZt2_le, hrTht', hrTht'_t2.trans hrTht2_le,
    hrZs2, hrZs2_le, hrThs2, hrThs2_le,
    hPhiStdAn.mono (Set.prod_mono hΩ'_B (s33b2a1b_h3Tube_mono hVt'_t2 hrZt'_t2 hrTht'_t2)),
    hPhiStdInvAn.mono (Set.prod_mono hΩ'_B (s33b2a1b_h3Tube_mono hVs1sub le_rfl le_rfl)),
    hχAn.mono (Set.prod_mono hΩ'_B hVt'_t2),
    hχInvAn.mono (Set.prod_mono hΩ'_B hVs1sub),
    hLamAn.mono (Set.prod_mono hΩ'_B hVt'_t2),
    hJAn.mono (Set.prod_mono (hΩ'sub.trans hΩ1sub) (hBt'sub.trans hVt1sub)),
    fun p hp q hq =>
      let hp' := hχ_props p (hΩ'_B hp) q (hVt'_t2 hq)
      let hj' := hJProps_sq p (hΩ1sub (hΩ'sub hp)) q (hVt1sub (hBt'sub hq))
      ⟨hχMap1 p (hΩ'sub hp) (hBt'sub hq), hp'.2.2.2, hp'.2.1, hj'.1, hj'.2, hp'.2.2.1⟩,
    fun p hp =>
      ⟨fun pt hpt => (hB_props p (hΩ'_B hp) pt (s33b2a1b_h3Tube_mono hVt'_t2 hrZt'_t2 hrTht'_t2 hpt)).1,
       fun pt hpt => (hB_props p (hΩ'_B hp) pt (s33b2a1b_h3Tube_mono hVt'_t2 hrZt'_t2 hrTht'_t2 hpt)).2.1,
       hMapFinal p hp,
       fun pt hpt => hStdLeftInv p (hΩ'_B hp) pt (s33b2a1b_h3Tube_mono hVt'_t2 hrZt'_t2 hrTht'_t2 hpt),
       fun pt hpt c hc => hStdHom p (hΩ'_B hp) pt (s33b2a1b_h3Tube_mono hVt'_t2 hrZt'_t2 hrTht'_t2 hpt) c hc,
       fun z hz =>
         let hAz := hA_props p (hΩ'_B hp) z (s33b2a1b_h3Tube_mono hVs1sub le_rfl le_rfl hz)
         ⟨hAz.1, hAz.2.1.1, hAz.2.2, hStdRightInv p (hΩ'_B hp) z (s33b2a1b_h3Tube_mono hVs1sub le_rfl le_rfl hz)⟩⟩,
    fun Ω'' V1 V2 m P hΩ''o hΩ''sub h1o h1c h1s h2o h2c h2s hM hP =>
      hPsiStdFam Ω'' V1 V2 m P hΩ''o (hΩ''sub.trans hΩ'_B) h1o h1c
        (h1s.trans (s33b2a1b_h3Tube_mono hVs1sub le_rfl le_rfl))
        h2o h2c (h2s.trans (s33b2a1b_h3Tube_mono hVt'_t2 hrZt'_t2 hrTht'_t2)) hM hP,
    fun Ω'' V1 V2 m Q hΩ''o hΩ''sub h1o h1c h1s h2o h2c h2s hM hQ =>
      hPsiStdInvFam Ω'' V1 V2 m Q hΩ''o (hΩ''sub.trans hΩ'_B) h1o h1c
        (h1s.trans (s33b2a1b_h3Tube_mono hVs1sub le_rfl le_rfl))
        h2o h2c (h2s.trans (s33b2a1b_h3Tube_mono hVt'_t2 hrZt'_t2 hrTht'_t2)) hM hQ,
    fun p hp =>
      let hPt := hB2bPt p (hΩ'sub hp)
      ⟨fun pt hpt => hPt.1 pt ⟨hBt'sub hpt.1, hpt.2⟩,
       fun V1 V2 rZ1 rTh1 rZ2 rTh2 h1o h1s h2o h2s hr1 hr1le hr1t hr1tle hr2 hr2le hr2t hr2tle hMχ hMΦ =>
         hPt.2.1 V1 V2 rZ1 rTh1 rZ2 rTh2 h1o h1s h2o (h2s.trans hBt'sub)
           hr1 hr1le hr1t hr1tle hr2 (hr2le.trans hrZt'le) hr2t (hr2tle.trans hrTht'le) hMχ hMΦ,
       fun V1 V2 rZ1 rTh1 rZ2 rTh2 h1o h1s h2o h2s hr1 hr1le hr1t hr1tle hr2 hr2le hr2t hr2tle hMχ hMΦ =>
         hPt.2.2.1 V1 V2 rZ1 rTh1 rZ2 rTh2 h1o h1s h2o (h2s.trans hBt'sub)
           hr1 hr1le hr1t hr1tle hr2 (hr2le.trans hrZt'le) hr2t (hr2tle.trans hrTht'le) hMχ hMΦ,
       fun V1 V2 h1o h1s h2o h2s hM1 hM2 => hPt.2.2.2 V1 V2 h1o h1s h2o (h2s.trans hBt'sub) hM1 hM2⟩,
    ?_⟩
  -- `h4JointModuleFamilyV1 Ω' V_t' 0 (fun p => A p opModGen0)`!
  have hConeSub : h3ConeDom V_t' ⊆ g1ConeDom V_t1 := fun qt hqt => ⟨hBt'sub hqt.1, hqt.2⟩
  refine ⟨fun p hp => ?_,
    fun r => (hGenTAn r).mono (Set.prod_mono hΩ'sub hConeSub),
    fun K W hK hKsub hW hWsub => hGenTGev K W hK (hKsub.trans hΩ'sub) hW (hWsub.trans hConeSub)⟩
  have hSemi := (hB2bPt p (hΩ'sub hp)).2.1 V_s1 V_t' rZ_s2 rTh_s2 rZ_t' rTh_t'
    hVs1o Subset.rfl Metric.isOpen_ball hBt'sub hrZs2 le_rfl hrThs2 le_rfl hrZt' hrZt'le hrTht' hrTht'le
    (fun q hq => hχMap1 p (hΩ'sub hp) (hBt'sub hq)) (hMapFinal p hp)
  have hGenAn : opModIsAnalytic 0 (h1SymbolCone V_s1) opModGen0 :=
    hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (h1SymbolCone V_s1)
      ((hVs1o.preimage (continuous_pi fun j => by
        fin_cases j
        · exact continuous_fst.comp continuous_fst
        · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd))
      (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩)
  exact hSemi.2.2.2.1 0 opModGen0 hGenAn

end ProjectiveTwistorEinsteinGerms.Cards

end
