module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_b_semi_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_conj_act_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private def s33b2a2b1_swapM : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]

private def s33b2a2b1_swapA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

private def s33b2a2b1_conjAng (q : H3ModQ) : H3ModQ :=
  ![star (q 1), star (q 0)]

private lemma s33b2a2b1_contactToPhase_scale (y : P9Pt) (t' t : ℂ) (ht' : t' ≠ 0) :
    ((f1ContactToPhase y t').1, (t / t') • (f1ContactToPhase y t').2) =
      f1ContactToPhase y t :=
  Prod.ext rfl (funext fun l => by
    fin_cases l
    · change (t / t') * t' = t
      exact div_mul_cancel₀ t ht'
    · change (t / t') * (t' * y 2) = t * y 2
      rw [← mul_assoc, div_mul_cancel₀ t ht']
    · change (t / t') * (t' * y 3) = t * y 3
      rw [← mul_assoc, div_mul_cancel₀ t ht'])

private lemma s33b2a2b1_conjAng_invol (q : H3ModQ) :
    s33b2a2b1_conjAng (s33b2a2b1_conjAng q) = q :=
  funext fun i => by fin_cases i <;> simp [s33b2a2b1_conjAng]

private lemma s33b2a2b1_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v :=
  funext fun i => by simp [conjVec]

private lemma s33b2a2b1_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun i => by fin_cases i <;> rfl

private lemma s33b2a2b1_opModSecConj_invol (v : OpModSec) : opModSecConj (opModSecConj v) = v := by
  funext d q t; simp [opModSecConj, conjAngular]

private lemma s33b2a2b1_f1ZConj_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by
  funext d y p; simp [f1ZConj, s33b2a2b1_conjVec_invol]

private lemma s33b2a2b1_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 :=
  funext fun i => by simp [LorentzWavePair.sigma]

private lemma s33b2a2b1_h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma s33b2a2b1_h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma s33b2a2b1_conjAngular_vec (z : ℂ × ℂ) :
    (![(conjAngular z).1, (conjAngular z).2] : H3ModQ) = s33b2a2b1_conjAng ![z.1, z.2] := by
  ext l; fin_cases l <;> rfl

private lemma s33b2a2b1_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by
      fin_cases j <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst]
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  convert ((hVo.preimage hBase).inter (isOpen_Iio (a := rZ) |>.preimage (continuous_norm.comp hy0))).inter
    ((hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))).inter
      (hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh)))) using 1
  ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma s33b2a2b1_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma s33b2a2b1_h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q :=
    funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private lemma s33b2a2b1_opModAdd_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, h1.1 k hk pt hpt, h2.1 k hk pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((h1.2.2.2.2.1 r).1 qt hqt).add ((h2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change h3ModPiece (opModToH3Form d m1) r (qt.1, c * qt.2) +
          h3ModPiece (opModToH3Form d m2) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (h3ModPiece (opModToH3Form d m1) r qt + h3ModPiece (opModToH3Form d m2) r qt)
        rw [(h1.2.2.2.2.1 r).2 qt hqt c hc, (h2.2.2.2.2.1 r).2 qt hqt c hc, mul_add]⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2.2 K hKc hK
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2.2 K hKc hK
  refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
    fun r qt hqt => ?_⟩
  calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
      ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * r.factorial + M2 * A2 ^ r * r.factorial := add_le_add (hG1 r qt hqt) (hG2 r qt hqt)
    _ ≤ M1 * (max A1 A2) ^ r * r.factorial + M2 * (max A1 A2) ^ r * r.factorial :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))
    _ = (M1 + M2) * (max A1 A2) ^ r * r.factorial := by ring

private lemma s33b2a2b1_opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (a0 : ℂ) {u : OpModSec}
    (hu : opModIsAnalytic d W u) :
    opModIsAnalytic d W (opModSmul a0 u) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hu.1 k hk pt hpt], hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hu.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change a0 * h3ModPiece (opModToH3Form d u) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (a0 * h3ModPiece (opModToH3Form d u) r qt)
        rw [(hu.2.2.2.2.1 r).2 qt hqt c hc]; ring⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hKc hK
  refine ⟨‖a0‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
  change ‖a0 * opModToH3Form d u r qt.1 qt.2‖ ≤ ‖a0‖ * M * A ^ r * r.factorial
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hG r qt hqt) (norm_nonneg _)

private def s33b2a2b1_conjVecCLM (m : ℕ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun j => Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) j)

private def s33b2a2b1_conjPhaseCLM : F1PhasePt →L[ℝ] F1PhasePt :=
  ((s33b2a2b1_conjVecCLM 3).comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℂ) (Fin 3 → ℂ))).prod
    ((s33b2a2b1_conjVecCLM 3).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℂ) (Fin 3 → ℂ)))

private def s33b2a2b1_conjAngCLM : H3ModQ →L[ℝ] H3ModQ :=
  ContinuousLinearMap.pi fun j : Fin 2 =>
    Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) (match j with | 0 => 1 | 1 => 0))

private lemma s33b2a2b1_atlasSame_symm {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAt : IsHoloAtlas n U O φ)
    {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s33b2a2b1_atlasSame_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAt : IsHoloAtlas n U O φ)
    {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨hc.1, hc.2.symm.trans (by rw [h1.2]; exact h2.2)⟩

/-- Proof theorem for S3 Helper S3.3b2a2b1. -/
theorem S_h_4c2d_lorentz_family_local_b_semi_v1_v1
    (hConjAct : T_h_4c2d_lorentz_family_mod_conj_act_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_local_b_semi_v1 := by
  dsimp only [T_h_4c2d_lorentz_family_local_b_semi_v1]
  intro n i j Lam LamBar R R_bar J_rev JOp jMod V_t' V_s' q₀_tgt q₀_src_raw
    rZ_t' rTh_t' rZ_s' rTh_s' U_s U_J_tgt phi_st straight iso isoInv
    phi_st_bar phiInv_st_bar straight_bar straightInv_bar iso_bar isoInv_bar χ lam
    hVt'o hVs'o hrZt' hrTht' hrZs' hrThs' hUso hUsc hUJto hUJtc hPhiJCont
    hRObj hRbarObj hR_barObj hJComp hJBase0 hUJtSub hJOpSheaf hUsSub
    hPhiStMaps hPhiJMapped hConeTSub hConeSSub hStdSky
    hStT hStS hPhiInvCont hPhiBarMapsFull hPhiBarLeft hPhiBarRight hPhiBarHom
    hStInvSheaf hStInvRight hjModLin hjModSemi
  let Rbar : IndependentOperatorTuple (Fin n) := conjOpTuple R_bar
  let Φ_J : F1PhasePt → F1PhasePt := opCompPhaseMap Rbar J_rev i j
  let swapConjPhase : F1PhasePt → F1PhasePt :=
    fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
              ![star (q.2 0), star (q.2 2), star (q.2 1)])
  let Φ_std : F1PhasePt → F1PhasePt :=
    fun pt => swapConjPhase (phiInv_st_bar (g5ConjPhasePt (Φ_J (phi_st pt))))
  let ψ_std : F1ZSym → F1ZSym :=
    fun S => straight (JOp (f1ZConj (straightInv_bar (h4LinearBaseOp s33b2a2b1_swapM (f1ZConj S)))))
  let B : OpModSec → OpModSec :=
    fun v => iso (jMod (opModSecConj (isoInv_bar (opModSecConj v))))
  have hAtRbar : IsHoloAtlas 5 Rbar.UY Rbar.OY Rbar.phiY :=
    hRbarObj.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  obtain ⟨WR, hWR_nhds, _, hModR, _⟩ := hRObj.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨WRbar, hWRbar_nhds, _, hModRbar, _⟩ := hRbarObj.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨WR_bar, hWR_bar_nhds, _, hModR_bar, _⟩ := hR_barObj.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hModR0 := hModR 0 (mem_of_mem_nhds hWR_nhds)
  have hModRbar0 := hModRbar 0 (mem_of_mem_nhds hWRbar_nhds)
  have hModR_bar0 := hModR_bar 0 (mem_of_mem_nhds hWR_bar_nhds)
  have hSkyInc : ∀ q ∈ V_t',
      let σ := Rbar.modPatch i
      let τ := R.modPatch j
      let y_s := atlasCoord Rbar.phiY (Rbar.Q 0 σ.1 σ.2 (χ q 0, χ q 1)) i
      AtlasMapsTo Rbar.OY Rbar.phiY R.OY R.phiY J_rev.Vsrc J_rev.f
        (Rbar.Q 0 σ.1 σ.2 (χ q 0, χ q 1)) (R.Q 0 τ.1 τ.2 (q 0, q 1)) ∧
      (Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0]))).2 0 =
        J_rev.unit i j y_s * (phi_st (![0, q 0, q 1], ![1, 0, 0])).2 0 := by
    intro q hq
    have hqTube : ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V_t' rZ_t' rTh_t' ∩ h3Lambda0Set :=
      ⟨s33b2a2b1_h3Tube_lam0_mem hq hrZt' hrTht' one_ne_zero, rfl, rfl, rfl, one_ne_zero⟩
    obtain ⟨t_t, ht_t, hPhiStEq⟩ := hStT.2.2.2.2.2.2.2.2.2.2.1 _ hqTube
    have hBaseQ : h3BaseQ ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) = q :=
      funext fun l => by fin_cases l <;> rfl
    simp only [hBaseQ] at hPhiStEq
    have hInDtgt : phi_st (![0, q 0, q 1], ![1, 0, 0]) ∈ opCompDtgt Rbar R J_rev i j :=
      hUJtSub (hPhiStMaps hqTube.1)
    have hPC_t : f1PhaseToContact (phi_st (![0, q 0, q 1], ![1, 0, 0])) =
        atlasCoord R.phiY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j := by
      rw [hPhiStEq]; ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht_t]
    have hPhiJEq : Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0])) =
        f1ContactToPhase (atlasCoord Rbar.phiY (J_rev.fInv (j,
          atlasCoord R.phiY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j)) i)
          (J_rev.unit i j (atlasCoord Rbar.phiY (J_rev.fInv (j,
            atlasCoord R.phiY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j)) i) *
            (phi_st (![0, q 0, q 1], ![1, 0, 0])).2 0) := by
      simp only [Φ_J, opCompPhaseMap, hPC_t]
    set y_inv := atlasCoord Rbar.phiY (J_rev.fInv (j,
      atlasCoord R.phiY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j)) i
    have hPhiStBarMem : Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0])) ∈ f1ConjPhaseSet U_s :=
      hPhiJMapped hqTube.1
    have hStdEq := (hStdSky q hq).2.2 1 one_ne_zero
    have hSwInv : ∀ z : F1PhasePt, swapConjPhase (swapConjPhase z) = z := fun z =>
      Prod.ext (funext fun l => by fin_cases l <;> simp [swapConjPhase])
        (funext fun l => by fin_cases l <;> simp [swapConjPhase])
    have hPhiBarInv : phiInv_st_bar (g5ConjPhasePt (Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0])))) =
        (![0, s33b2a2b1_conjAng (χ q) 0, s33b2a2b1_conjAng (χ q) 1], ![star (lam q), 0, 0]) := by
      have h1 := congrArg swapConjPhase hStdEq
      rw [hSwInv] at h1
      simpa [Φ_std, swapConjPhase, s33b2a2b1_conjAng, mul_one] using h1
    have hPhiBarApply : g5ConjPhasePt (Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0]))) =
        phi_st_bar (![0, s33b2a2b1_conjAng (χ q) 0, s33b2a2b1_conjAng (χ q) 1], ![star (lam q), 0, 0]) := by
      rw [← hPhiBarInv]
      exact (hPhiBarRight _ hPhiStBarMem).symm
    have hBarTube : ((![0, s33b2a2b1_conjAng (χ q) 0, s33b2a2b1_conjAng (χ q) 1],
          ![star (lam q), 0, 0]) : F1PhasePt) ∈
        h3Tube (s33b2a2b1_conjAng ⁻¹' V_s') rZ_s' rTh_s' ∩ h3Lambda0Set :=
      ⟨s33b2a2b1_h3Tube_lam0_mem
          (by simpa [Set.mem_preimage, s33b2a2b1_conjAng_invol] using (hStdSky q hq).1)
          hrZs' hrThs' (star_ne_zero.mpr (hStdSky q hq).2.1),
        rfl, rfl, rfl, star_ne_zero.mpr (hStdSky q hq).2.1⟩
    obtain ⟨t_s, ht_s, hPhiBarSky⟩ := hStS.2.2.2.2.2.2.2.2.2.2.1 _ hBarTube
    have hBaseS : h3BaseQ ((![0, s33b2a2b1_conjAng (χ q) 0, s33b2a2b1_conjAng (χ q) 1],
        ![star (lam q), 0, 0]) : F1PhasePt) = s33b2a2b1_conjAng (χ q) :=
      funext fun l => by fin_cases l <;> rfl
    simp only [hBaseS] at hPhiBarSky
    have ht_s_eq : (g5ConjPhasePt (Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0])))).2 0 = t_s := by
      rw [hPhiBarApply, hPhiBarSky]; rfl
    have hNe2 : J_rev.unit i j y_inv * (phi_st (![0, q 0, q 1], ![1, 0, 0])).2 0 ≠ 0 := by
      have h1 : star (J_rev.unit i j y_inv * (phi_st (![0, q 0, q 1], ![1, 0, 0])).2 0) = t_s := by
        simpa [g5ConjPhasePt, conjVec, hPhiJEq, f1ContactToPhase] using ht_s_eq
      exact star_ne_zero.mp (h1 ▸ ht_s)
    have hYInvConj : conjVec y_inv = atlasCoord R_bar.phiY
        (R_bar.Q 0 (R_bar.modPatch i).1 (R_bar.modPatch i).2
          (s33b2a2b1_conjAng (χ q) 0, s33b2a2b1_conjAng (χ q) 1)) i := by
      have hLHS : f1PhaseToContact (g5ConjPhasePt (Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0])))) =
          conjVec y_inv := by
        rw [hPhiJEq]
        have hNeS : (starRingEnd ℂ) (J_rev.unit i j y_inv) *
            (starRingEnd ℂ) ((phi_st (![0, q 0, q 1], ![1, 0, 0])).2 0) ≠ 0 := by
          rw [← map_mul]; exact star_ne_zero.mpr hNe2
        ext l; fin_cases l <;> simp [g5ConjPhasePt, conjVec, f1PhaseToContact, f1ContactToPhase,
          mul_div_cancel_left₀ _ hNeS]
      have hRHS : f1PhaseToContact (phi_st_bar (![0, s33b2a2b1_conjAng (χ q) 0, s33b2a2b1_conjAng (χ q) 1],
            ![star (lam q), 0, 0])) =
          atlasCoord R_bar.phiY (R_bar.Q 0 (R_bar.modPatch i).1 (R_bar.modPatch i).2
            (s33b2a2b1_conjAng (χ q) 0, s33b2a2b1_conjAng (χ q) 1)) i := by
        rw [hPhiBarSky]; ext l; fin_cases l <;>
          simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht_s]
      rw [← hLHS, hPhiBarApply, hRHS]
    have hYInvEq : y_inv = atlasCoord Rbar.phiY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 (χ q 0, χ q 1)) i := by
      have h1 := congrArg conjVec hYInvConj
      rw [s33b2a2b1_conjVec_invol] at h1
      rw [h1]
      simp [Rbar, conjOpTuple, conjCalibratedAffineTuple, atlasCoord, conjAngular,
        s33b2a2b1_conjAng, s33b2a2b1_sigma_zero, conjAtlasPt, opToCalibratedAffine, s33b2a2b1_conjVec_invol]
    have hUnitEq : (Φ_J (phi_st (![0, q 0, q 1], ![1, 0, 0]))).2 0 =
        J_rev.unit i j (atlasCoord Rbar.phiY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 (χ q 0, χ q 1)) i) *
          (phi_st (![0, q 0, q 1], ![1, 0, 0])).2 0 := by
      rw [hPhiJEq, hYInvEq]; rfl
    have hInChartS : AtlasInChart Rbar.OY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 (χ q 0, χ q 1)) i := by
      have hMemS : ((χ q 0, χ q 1), (1 : ℂ)) ∈ Rbar.modDom 0 i :=
        (hConeSSub ⟨by simpa [s33b2a2b1_vec2_eta] using (hStdSky q hq).1, one_ne_zero⟩).1.1
      exact (hModRbar0.2.1 i (χ q 0, χ q 1) 1).mp hMemS |>.2
    have hInChartT : AtlasInChart R.OY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j := by
      have hPtT : ((q 0, q 1), (1 : ℂ)) ∈ h1SymbolCone V_t' :=
        ⟨by simpa [s33b2a2b1_vec2_eta] using hq, one_ne_zero⟩
      have hMemT : ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 j := by
        have h := (hConeTSub hPtT).1.1
        rwa [hJBase0] at h
      exact (hModR0.2.1 j (q 0, q 1) 1).mp hMemT |>.2
    have hTgtIn : atlasCoord R.phiY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j ∈ J_rev.Vtgt j := by
      rw [← hPC_t]; exact hInDtgt.2.1
    have hInvInI : AtlasInChart Rbar.OY (J_rev.fInv (j, atlasCoord R.phiY
        (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j)) i := by
      rw [← hPC_t]; exact hInDtgt.2.2.1
    have hMapsToInv : AtlasMapsTo R.OY R.phiY Rbar.OY Rbar.phiY J_rev.Vtgt J_rev.fInv
        (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1))
        (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 (χ q 0, χ q 1)) := by
      refine ⟨(j, atlasCoord R.phiY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j),
        ⟨hInChartT, rfl⟩, hTgtIn, ?_⟩
      have h1 : AtlasSame Rbar.OY Rbar.phiY
          (J_rev.fInv (j, atlasCoord R.phiY (R.Q 0 (R.modPatch j).1 (R.modPatch j).2 (q 0, q 1)) j))
          (i, y_inv) := ⟨hInvInI, rfl⟩
      have h2 : AtlasSame Rbar.OY Rbar.phiY
          (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 (χ q 0, χ q 1)) (i, y_inv) :=
        ⟨hInChartS, hYInvEq.symm⟩
      exact s33b2a2b1_atlasSame_trans hAtRbar h1 (s33b2a2b1_atlasSame_symm hAtRbar h2)
    exact ⟨hJComp.2.2.2.2.2.2.2.2.1 _ _ hMapsToInv, hUnitEq⟩
  refine ⟨hSkyInc, ?_⟩
  intro V1' V2' rZ1' rTh1' rZ2' rTh2' hV1'o hV1's hV2'o hV2's
    hrZ1' hrZ1'le hrTh1' hrTh1'le hrZ2' hrZ2'le hrTh2' hrTh2'le hMapχ hMapΦ
  let V1'_raw : Set H3ModQ := s33b2a2b1_conjAng ⁻¹' V1'
  have hV1'ro : IsOpen V1'_raw := by
    convert hV1'o.preimage s33b2a2b1_conjAngCLM.continuous using 1
    ext q; simp only [V1'_raw, Set.mem_preimage]
    have hEq : s33b2a2b1_conjAng q = s33b2a2b1_conjAngCLM q :=
      funext fun l => by fin_cases l <;> simp [s33b2a2b1_conjAng, s33b2a2b1_conjAngCLM]
    rw [hEq]
  have hV1'rs : V1'_raw ⊆ s33b2a2b1_conjAng ⁻¹' V_s' := fun q hq => hV1's hq
  have hW1Eq : {pt ∈ R_bar.modDom 0 i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1'_raw} = h1SymbolCone V1'_raw := by
    ext pt; constructor
    · rintro ⟨hM, hV⟩; exact ⟨hV, ((hModR_bar0.1 i).2 pt hM).1⟩
    · rintro ⟨hV, hNz⟩
      exact ⟨by simpa using hStS.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hV1'rs hV) pt.2 hNz, hV⟩
  have hW2Eq : {pt ∈ R.modDom 0 j | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2'} = h1SymbolCone V2' := by
    ext pt; constructor
    · rintro ⟨hM, hV⟩; exact ⟨hV, ((hModR0.1 j).2 pt hM).1⟩
    · rintro ⟨hV, hNz⟩
      exact ⟨by simpa using hStT.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hV2's hV) pt.2 hNz, hV⟩
  have hModS := hStS.2.2.2.2.2.2.2.2.2.2.2.2 V1'_raw hV1'ro hV1'rs
  have hModT := hStT.2.2.2.2.2.2.2.2.2.2.2.2 V2' hV2'o hV2's
  rw [hW1Eq] at hModS; rw [hW2Eq] at hModT
  have hPair : OpCompModPair Rbar R J_rev i j (h1SymbolCone V1') (h1SymbolCone V2') := by
    refine ⟨s33b2a2b1_h1SymbolCone_open hV1'o, s33b2a2b1_h1SymbolCone_conic,
      fun pt hpt => hConeSSub ⟨hV1's hpt.1, hpt.2⟩,
      s33b2a2b1_h1SymbolCone_open hV2'o, s33b2a2b1_h1SymbolCone_conic,
      fun pt hpt => hConeTSub ⟨hV2's hpt.1, hpt.2⟩,
      fun pt' hpt' => ?_⟩
    refine ⟨(χ ![pt'.1.1, pt'.1.2] 0, χ ![pt'.1.1, pt'.1.2] 1),
      ⟨by simpa [s33b2a2b1_vec2_eta] using hMapχ hpt'.1, hpt'.2⟩, ?_⟩
    have hInc := (hSkyInc ![pt'.1.1, pt'.1.2] (hV2's hpt'.1)).1
    rw [hJBase0]; simpa using hInc
  have hJLin := hjModLin _ _ hPair
  have hConj1 : ∀ d v, opModIsAnalytic d (h1SymbolCone V1') v →
      opModIsAnalytic d (h1SymbolCone V1'_raw) (opModSecConj v) := fun d v hv =>
    (hConjAct V1' rZ1' rTh1' 0 d f1ZZero v hV1'o hrZ1' hrTh1' hv).1
  have hConj2 : ∀ d w, opModIsAnalytic d (h1SymbolCone V1'_raw) w →
      opModIsAnalytic d (h1SymbolCone V1') (opModSecConj w) := fun d w hw => by
    have h1 := (hConjAct V1'_raw rZ1' rTh1' 0 d f1ZZero w hV1'ro hrZ1' hrTh1' hw).1
    have hEq : (fun q : H3ModQ => ![star (q 1), star (q 0)]) ⁻¹' V1'_raw = V1' := by
      ext q; simp [V1'_raw, s33b2a2b1_conjAng, s33b2a2b1_vec2_eta]
    rwa [hEq] at h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- congruence
    intro d m1 m2 h1 h2 hEq
    have hA1 := (hModS.2.2.2.1 d _ (hConj1 d m1 h1)).2
    have hA2 := (hModS.2.2.2.1 d _ (hConj1 d m2 h2)).2
    have hE1 : opModEqOn (h1SymbolCone V1'_raw) (opModSecConj m1) (opModSecConj m2) := fun k pt hpt => by
      have hMem : (conjAngular pt.1, star pt.2) ∈ h1SymbolCone V1' :=
        ⟨by rw [s33b2a2b1_conjAngular_vec]; exact hpt.1, star_ne_zero.mpr hpt.2⟩
      have h := hEq k (conjAngular pt.1, star pt.2) hMem
      dsimp only [opModSecConj] at h ⊢
      exact congrArg star h
    have hE2 := (hModS.1 d _ _ (hConj1 d m1 h1) (hConj1 d m2 h2) hE1).2
    have hE3 : opModEqOn (h1SymbolCone V1') (opModSecConj (isoInv_bar (opModSecConj m1)))
        (opModSecConj (isoInv_bar (opModSecConj m2))) := fun k pt hpt => by
      have hMem : (conjAngular pt.1, star pt.2) ∈ h1SymbolCone V1'_raw :=
        ⟨by simp only [V1'_raw, Set.mem_preimage, s33b2a2b1_conjAngular_vec, s33b2a2b1_conjAng_invol]; exact hpt.1,
          star_ne_zero.mpr hpt.2⟩
      have h := hE2 k (conjAngular pt.1, star pt.2) hMem
      dsimp only [opModSecConj] at h ⊢
      exact congrArg star h
    exact (hModT.1 d _ _ (hJLin.2.2.2 d _ (hConj2 d _ hA1)) (hJLin.2.2.2 d _ (hConj2 d _ hA2))
      (hJLin.1 d _ _ (hConj2 d _ hA1) (hConj2 d _ hA2) hE3)).1
  · -- additivity
    intro d m1 m2 h1 h2
    have hA1 := (hModS.2.2.2.1 d _ (hConj1 d m1 h1)).2
    have hA2 := (hModS.2.2.2.1 d _ (hConj1 d m2 h2)).2
    have hAdd1 : opModSecConj (opModAdd m1 m2) = opModAdd (opModSecConj m1) (opModSecConj m2) := by
      funext k q t; simp [opModSecConj, opModAdd]
    have hE2 := (hModS.2.1 d _ _ (hConj1 d m1 h1) (hConj1 d m2 h2)).2
    have hE3 : opModEqOn (h1SymbolCone V1') (opModSecConj (isoInv_bar (opModSecConj (opModAdd m1 m2))))
        (opModAdd (opModSecConj (isoInv_bar (opModSecConj m1)))
          (opModSecConj (isoInv_bar (opModSecConj m2)))) := fun k pt hpt => by
      rw [hAdd1]
      have hMem : (conjAngular pt.1, star pt.2) ∈ h1SymbolCone V1'_raw :=
        ⟨by simp only [V1'_raw, Set.mem_preimage, s33b2a2b1_conjAngular_vec, s33b2a2b1_conjAng_invol]; exact hpt.1,
          star_ne_zero.mpr hpt.2⟩
      have h := hE2 k (conjAngular pt.1, star pt.2) hMem
      dsimp only [opModSecConj, opModAdd] at h ⊢
      rw [h, star_add]
    have hAnAdd := hConj2 d _ (hModS.2.2.2.1 d _ (hConj1 d _ (s33b2a2b1_opModAdd_analytic h1 h2))).2
    have hJ1 := hJLin.1 d _ _ hAnAdd (s33b2a2b1_opModAdd_analytic (hConj2 d _ hA1) (hConj2 d _ hA2)) hE3
    have hJ2 := hJLin.2.1 d _ _ (hConj2 d _ hA1) (hConj2 d _ hA2)
    have hT1 := (hModT.1 d _ _ (hJLin.2.2.2 d _ hAnAdd)
      (s33b2a2b1_opModAdd_analytic (hJLin.2.2.2 d _ (hConj2 d _ hA1)) (hJLin.2.2.2 d _ (hConj2 d _ hA2)))
      (fun k pt hpt => (hJ1 k pt hpt).trans (hJ2 k pt hpt))).1
    have hT2 := (hModT.2.1 d _ _ (hJLin.2.2.2 d _ (hConj2 d _ hA1)) (hJLin.2.2.2 d _ (hConj2 d _ hA2))).1
    exact fun k pt hpt => (hT1 k pt hpt).trans (hT2 k pt hpt)
  · -- smul
    intro d c0 v hv
    have hA1 := (hModS.2.2.2.1 d _ (hConj1 d v hv)).2
    have hSm1 : opModSecConj (opModSmul c0 v) = opModSmul (star c0) (opModSecConj v) := by
      funext k q t; simp [opModSecConj, opModSmul]
    have hE2 := (hModS.2.2.1 d (star c0) _ (hConj1 d v hv)).2
    have hE3 : opModEqOn (h1SymbolCone V1') (opModSecConj (isoInv_bar (opModSecConj (opModSmul c0 v))))
        (opModSmul c0 (opModSecConj (isoInv_bar (opModSecConj v)))) := fun k pt hpt => by
      rw [hSm1]
      have hMem : (conjAngular pt.1, star pt.2) ∈ h1SymbolCone V1'_raw :=
        ⟨by simp only [V1'_raw, Set.mem_preimage, s33b2a2b1_conjAngular_vec, s33b2a2b1_conjAng_invol]; exact hpt.1,
          star_ne_zero.mpr hpt.2⟩
      have h := hE2 k (conjAngular pt.1, star pt.2) hMem
      dsimp only [opModSecConj, opModSmul] at h ⊢
      rw [h, star_mul', star_star]
    have hAnSm := hConj2 d _ (hModS.2.2.2.1 d _ (hConj1 d _ (s33b2a2b1_opModSmul_analytic c0 hv))).2
    have hJ1 := hJLin.1 d _ _ hAnSm (s33b2a2b1_opModSmul_analytic c0 (hConj2 d _ hA1)) hE3
    have hJ2 := hJLin.2.2.1 d c0 _ (hConj2 d _ hA1)
    have hT1 := (hModT.1 d _ _ (hJLin.2.2.2 d _ hAnSm)
      (s33b2a2b1_opModSmul_analytic c0 (hJLin.2.2.2 d _ (hConj2 d _ hA1)))
      (fun k pt hpt => (hJ1 k pt hpt).trans (hJ2 k pt hpt))).1
    have hT2 := (hModT.2.2.1 d c0 _ (hJLin.2.2.2 d _ (hConj2 d _ hA1))).1
    exact fun k pt hpt => (hT1 k pt hpt).trans (hT2 k pt hpt)
  · -- analyticity
    intro d v hv
    exact (hModT.2.2.2.1 d _ (hJLin.2.2.2 d _ (hConj2 d _ (hModS.2.2.2.1 d _ (hConj1 d v hv)).2))).1
  · -- semilinearity for `ψ_std`
    intro m d P v hP hv
    have hC1 := (hConjAct V1' rZ1' rTh1' m d P v hV1'o hrZ1' hrTh1' hv).2 hP
    let P1 : F1ZSym := h4LinearBaseOp s33b2a2b1_swapM (f1ZConj P)
    have hP1An : f1ZIsAnalytic m (h3Tube V1'_raw rZ1' rTh1') P1 := by
      have hSwapDet : s33b2a2b1_swapA.det ≠ 0 := by simp [s33b2a2b1_swapA, Matrix.det_fin_two]
      have hSwapMEq : Matrix.of ![![(1 : ℂ)⁻¹, 0, 0], ![0, s33b2a2b1_swapA 0 0, s33b2a2b1_swapA 0 1],
          ![0, s33b2a2b1_swapA 1 0, s33b2a2b1_swapA 1 1]] = s33b2a2b1_swapM := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [s33b2a2b1_swapA, s33b2a2b1_swapM]
      have hSwapMInv : s33b2a2b1_swapM⁻¹.transpose = s33b2a2b1_swapM := by
        have hMul : s33b2a2b1_swapM * s33b2a2b1_swapM = 1 := by
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [s33b2a2b1_swapM, Matrix.mul_apply, Fin.sum_univ_three]
        rw [Matrix.inv_eq_right_inv hMul]; ext a b; fin_cases a <;> fin_cases b <;> simp [s33b2a2b1_swapM]
      have hTubePre : f1ConjPhaseSet (h3Tube V1' rZ1' rTh1') = h3Tube (conjVec ⁻¹' V1') rZ1' rTh1' := by
        ext pt
        have hB : h3BaseQ (conjVec pt.1, conjVec pt.2) = conjVec (h3BaseQ pt) :=
          funext fun l => by fin_cases l <;> simp [h3BaseQ, conjVec]
        simp [f1ConjPhaseSet, h3Tube, hB, conjVec]
      have hPc : f1ZIsAnalytic m (h3Tube (conjVec ⁻¹' V1') rZ1' rTh1') (f1ZConj P) := by
        rw [← hTubePre]; exact hB2a.2.2.2.2.2.2.2.1 m _ P hP
      have hSh := (hB2a.1.1 s33b2a2b1_swapA 1 1 hSwapDet one_ne_zero one_ne_zero).1
      rw [hSwapMEq] at hSh
      have hMapPh : Set.MapsTo (h4LinearBasePhase s33b2a2b1_swapM)
          (h3Tube V1'_raw rZ1' rTh1') (h3Tube (conjVec ⁻¹' V1') rZ1' rTh1') := fun pt hpt => by
        have hBase : h3BaseQ (h4LinearBasePhase s33b2a2b1_swapM pt) =
            s33b2a2b1_swapA.mulVec (h3BaseQ pt) :=
          funext fun l => by
            fin_cases l <;> simp [h4LinearBasePhase, h3BaseQ, s33b2a2b1_swapM, s33b2a2b1_swapA,
              Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
        have h0 : (h4LinearBasePhase s33b2a2b1_swapM pt).1 0 = pt.1 0 := by
          simp [h4LinearBasePhase, s33b2a2b1_swapM, dotProduct, Fin.sum_univ_three]
        have hp0 : (h4LinearBasePhase s33b2a2b1_swapM pt).2 0 = pt.2 0 := by
          simp only [h4LinearBasePhase, hSwapMInv]
          simp [s33b2a2b1_swapM, dotProduct, Fin.sum_univ_three]
        have hp1 : (h4LinearBasePhase s33b2a2b1_swapM pt).2 1 = pt.2 2 := by
          simp only [h4LinearBasePhase, hSwapMInv]
          simp [s33b2a2b1_swapM, dotProduct, Fin.sum_univ_three]
        have hp2 : (h4LinearBasePhase s33b2a2b1_swapM pt).2 2 = pt.2 1 := by
          simp only [h4LinearBasePhase, hSwapMInv]
          simp [s33b2a2b1_swapM, dotProduct, Fin.sum_univ_three]
        have hEq : conjVec (s33b2a2b1_swapA.mulVec (h3BaseQ pt)) = s33b2a2b1_conjAng (h3BaseQ pt) :=
          funext fun l => by
            fin_cases l <;> simp [s33b2a2b1_swapA, s33b2a2b1_conjAng, conjVec,
              Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        exact ⟨by rw [hp0]; exact hpt.1,
          by rw [hBase, Set.mem_preimage, hEq]; exact hpt.2.1,
          by rw [h0]; exact hpt.2.2.1,
          by rw [hp1, hp0]; exact hpt.2.2.2.2,
          by rw [hp2, hp0]; exact hpt.2.2.2.1⟩
      have hV1cO : IsOpen (conjVec ⁻¹' V1') :=
        hV1'o.preimage (continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l))
      exact ((hSh _ _ (s33b2a2b1_h3Tube_open hV1cO rZ1' rTh1')
        (s33b2a2b1_h3Tube_conic _ rZ1' rTh1') (fun _ h => h.1)
        (s33b2a2b1_h3Tube_open hV1'ro rZ1' rTh1')
        (s33b2a2b1_h3Tube_conic _ rZ1' rTh1') (fun _ h => h.1) hMapPh).2.2.2.2.1 m (f1ZConj P) hPc).1
    let U_s_loc : Set F1PhasePt := U_s ∩ phiInv_st_bar ⁻¹' h3Tube V1'_raw rZ1' rTh1'
    have hUsLocO : IsOpen U_s_loc :=
      hPhiInvCont.isOpen_inter_preimage hUso (s33b2a2b1_h3Tube_open hV1'ro rZ1' rTh1')
    have hUsLocC : f1IsConic U_s_loc := fun z hz c hc =>
      ⟨hUsc z hz.1 c hc, by
        rw [Set.mem_preimage, hPhiBarHom z hz.1 c hc]
        exact s33b2a2b1_h3Tube_conic V1'_raw rZ1' rTh1' _ hz.2 c hc⟩
    have hTubeRawSub : h3Tube V1'_raw rZ1' rTh1' ⊆ h3Tube (s33b2a2b1_conjAng ⁻¹' V_s') rZ_s' rTh_s' :=
      fun pt hpt => ⟨hpt.1, hV1'rs hpt.2.1, lt_of_lt_of_le hpt.2.2.1 hrZ1'le,
        lt_of_lt_of_le hpt.2.2.2.1 hrTh1'le, lt_of_lt_of_le hpt.2.2.2.2 hrTh1'le⟩
    have hP2An : f1ZIsAnalytic m U_s_loc (straightInv_bar P1) :=
      ((hStInvSheaf (h3Tube V1'_raw rZ1' rTh1') U_s_loc
        (s33b2a2b1_h3Tube_open hV1'ro rZ1' rTh1') (s33b2a2b1_h3Tube_conic _ _ _) hTubeRawSub
        hUsLocO hUsLocC (fun z hz => ⟨hz.1, hTubeRawSub hz.2⟩) (fun z hz => hz.2)).2.2.2.2.1 m P1 hP1An).1
    have hPhiBarMaps : Set.MapsTo phi_st_bar (h3Tube V1'_raw rZ1' rTh1') U_s_loc := fun pt hpt =>
      ⟨hPhiBarMapsFull (hTubeRawSub hpt), by
        rw [Set.mem_preimage, hPhiBarLeft pt (hTubeRawSub hpt)]; exact hpt⟩
    have hLiftBar : OpModDomLiftsInto R_bar 0 i U_s_loc (h1SymbolCone V1'_raw) := by
      refine ⟨hUsLocO, hUsLocC, fun z hz => hUsSub hz.1,
        s33b2a2b1_h1SymbolCone_open hV1'ro, s33b2a2b1_h1SymbolCone_conic,
        fun pt hpt => by have := hStS.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hV1'rs hpt.1) pt.2 hpt.2; simpa using this,
        fun pt hpt => ?_⟩
      have hMemT : ((![0, pt.1.1, pt.1.2], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V1'_raw rZ1' rTh1' ∩ h3Lambda0Set :=
        ⟨s33b2a2b1_h3Tube_lam0_mem hpt.1 hrZ1' hrTh1' one_ne_zero, rfl, rfl, rfl, one_ne_zero⟩
      obtain ⟨t', ht', hEq⟩ := hStS.2.2.2.2.2.2.2.2.2.2.1 _ ⟨hTubeRawSub hMemT.1, hMemT.2⟩
      have hIn := hPhiBarMaps hMemT.1; rw [hEq] at hIn
      have hSc := hUsLocC _ hIn (pt.2 / t') (div_ne_zero hpt.2 ht')
      have hBase : (h3BaseQ ((![0, pt.1.1, pt.1.2], ![1, 0, 0]) : F1PhasePt) 0,
          h3BaseQ ((![0, pt.1.1, pt.1.2], ![1, 0, 0]) : F1PhasePt) 1) = pt.1 := rfl
      rw [hBase] at hSc
      have hScEq : ((f1ContactToPhase (atlasCoord R_bar.phiY (R_bar.Q 0
          (R_bar.modPatch i).1 (R_bar.modPatch i).2 pt.1) i) t').1,
          (pt.2 / t') • (f1ContactToPhase (atlasCoord R_bar.phiY (R_bar.Q 0
          (R_bar.modPatch i).1 (R_bar.modPatch i).2 pt.1) i) t').2) =
        f1ContactToPhase (atlasCoord R_bar.phiY (R_bar.Q 0
          (R_bar.modPatch i).1 (R_bar.modPatch i).2 pt.1) i) pt.2 :=
        s33b2a2b1_contactToPhase_scale _ t' pt.2 ht'
      rw [hScEq] at hSc
      exact ⟨((hModR_bar0.2.1 i pt.1 pt.2).mp (by
          have := hStS.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hV1'rs hpt.1) pt.2 hpt.2; simpa using this)).2, hSc⟩
    let w1 : OpModSec := opModSecConj v
    have hw1 : opModIsAnalytic d (h1SymbolCone V1'_raw) w1 := hConj1 d v hv
    have hw1Inv : opModIsAnalytic d (h1SymbolCone V1'_raw) (isoInv_bar w1) := (hModS.2.2.2.1 d w1 hw1).2
    have hModActAnBar : opModIsAnalytic (m + d) (h1SymbolCone V1'_raw)
        (R_bar.modAct 0 i (straightInv_bar P1) (isoInv_bar w1)) :=
      hModR_bar0.2.2.2.2.2.1 i U_s_loc (h1SymbolCone V1'_raw) m d _ _ hLiftBar hP2An hw1Inv
    have hStep2 : opModEqOn (h1SymbolCone V1'_raw)
        (isoInv_bar (h4GermStdModAct P1 w1))
        (R_bar.modAct 0 i (straightInv_bar P1) (isoInv_bar w1)) := by
      have hIsoAct := hModS.2.2.2.2.2 U_s_loc rZ1' rTh1' hrZ1' hrZ1'le hrTh1' hrTh1'le
        hUsLocO hUsLocC (fun z hz => hUsSub hz.1) hPhiBarMaps m d (straightInv_bar P1) (isoInv_bar w1) hP2An hw1Inv
      have hStInv := hStInvRight (h3Tube V1'_raw rZ1' rTh1')
        (s33b2a2b1_h3Tube_open hV1'ro rZ1' rTh1') (s33b2a2b1_h3Tube_conic _ _ _) hTubeRawSub m P1 hP1An
      have hStdBarAn : f1ZIsAnalytic m (h3Tube V1'_raw rZ1' rTh1') (straight_bar (straightInv_bar P1)) :=
        hB2a.2.2.2.2.2.2.2.2.2.2.2.1 m _ P1 _ hP1An (fun q hq d' => (hStInv q hq d').symm)
      have hGBar1 := hB2a.1.2.2 V1'_raw rZ1' rTh1' (h1SymbolCone V1'_raw) m d _ _ hV1'ro hrZ1' hrTh1'
        (s33b2a2b1_h1SymbolCone_open hV1'ro) (fun pt hpt => ⟨hpt.2, hpt.1⟩) hStdBarAn (hModS.2.2.2.1 d _ hw1Inv).1
      have hCong := (hB2a.2.2.1 (h3Tube V1'_raw rZ1' rTh1') (h1SymbolCone V1'_raw)
        (s33b2a2b1_h3Tube_open hV1'ro rZ1' rTh1') (s33b2a2b1_h3Tube_conic _ _ _)
        (s33b2a2b1_h1SymbolCone_open hV1'ro) s33b2a2b1_h1SymbolCone_conic
        (fun pt hpt => s33b2a2b1_h3Tube_lam0_mem hpt.1 hrZ1' hrTh1' hpt.2)).1
        m d (straight_bar (straightInv_bar P1)) P1 (iso_bar (isoInv_bar w1)) w1
        hStdBarAn hP1An (hModS.2.2.2.1 d _ hw1Inv).1 hw1 hStInv (hModS.2.2.2.2.1 d w1 hw1).2
      have hIsoEq : opModEqOn (h1SymbolCone V1'_raw)
          (iso_bar (R_bar.modAct 0 i (straightInv_bar P1) (isoInv_bar w1)))
          (h4GermStdModAct P1 w1) := fun k pt hpt =>
        ((hIsoAct k pt hpt).trans (hGBar1 k pt hpt).symm).trans (hCong k pt hpt)
      have hGermAn := (hB2a.2.2.1 (h3Tube V1'_raw rZ1' rTh1') (h1SymbolCone V1'_raw)
        (s33b2a2b1_h3Tube_open hV1'ro rZ1' rTh1') (s33b2a2b1_h3Tube_conic _ _ _)
        (s33b2a2b1_h1SymbolCone_open hV1'ro) s33b2a2b1_h1SymbolCone_conic
        (fun pt hpt => s33b2a2b1_h3Tube_lam0_mem hpt.1 hrZ1' hrTh1' hpt.2)).2.1 m d P1 w1 hP1An hw1
      have hApplyInv := (hModS.1 (m + d) _ _ hGermAn (hModS.2.2.2.1 (m + d) _ hModActAnBar).1
        (fun k pt hpt => (hIsoEq k pt hpt).symm)).2
      have hLeft := (hModS.2.2.2.2.1 (m + d) _ hModActAnBar).1
      exact fun k pt hpt => (hApplyInv k pt hpt).trans (hLeft k pt hpt)
    let U_t_loc : Set F1PhasePt := U_J_tgt ∩ Φ_J ⁻¹' f1ConjPhaseSet U_s_loc
    have hU_s_conj_o : IsOpen (f1ConjPhaseSet U_s_loc) :=
      hUsLocO.preimage
        (((continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)).comp continuous_fst).prodMk
         ((continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)).comp continuous_snd))
    have hU_s_conj_c : f1IsConic (f1ConjPhaseSet U_s_loc) := fun z hz c hc => by
      have hEq : (conjVec z.1, conjVec (c • z.2)) = (conjVec z.1, star c • conjVec z.2) :=
        Prod.ext rfl (funext fun l => by simp [conjVec, Pi.smul_apply, smul_eq_mul])
      simpa [f1ConjPhaseSet, hEq] using hUsLocC _ hz (star c) (star_ne_zero.mpr hc)
    have hUtLocO : IsOpen U_t_loc := hPhiJCont.isOpen_inter_preimage hUJto hU_s_conj_o
    have hUtLocC : f1IsConic U_t_loc := fun z hz c hc => by
      have hHomJ : Φ_J (z.1, c • z.2) = ((Φ_J z).1, c • (Φ_J z).2) := by
        have hPC : f1PhaseToContact (z.1, c • z.2) = f1PhaseToContact z := by
          ext l; fin_cases l <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
        simp only [Φ_J, opCompPhaseMap, hPC]
        exact Prod.ext rfl (funext fun l => by
          fin_cases l
          · change _ * (c * z.2 0) = c * (_ * z.2 0); ring
          · change _ * (c * z.2 0) * _ = c * (_ * z.2 0 * _); ring
          · change _ * (c * z.2 0) * _ = c * (_ * z.2 0 * _); ring)
      exact ⟨hUJtc z hz.1 c hc, by simpa [Set.mem_preimage, hHomJ] using hU_s_conj_c _ hz.2 c hc⟩
    have hTubeTSub : h3Tube V2' rZ2' rTh2' ⊆ h3Tube V_t' rZ_t' rTh_t' := fun pt hpt =>
      ⟨hpt.1, hV2's hpt.2.1, lt_of_lt_of_le hpt.2.2.1 hrZ2'le,
       lt_of_lt_of_le hpt.2.2.2.1 hrTh2'le, lt_of_lt_of_le hpt.2.2.2.2 hrTh2'le⟩
    have hPhiStMapsUt : Set.MapsTo phi_st (h3Tube V2' rZ2' rTh2') U_t_loc := fun pt hpt => by
      refine ⟨hPhiStMaps (hTubeTSub hpt), ?_⟩
      have hInUs := hPhiJMapped (hTubeTSub hpt)
      set z := Φ_std pt with hzDef
      have hInT1 : z ∈ h3Tube V1' rZ1' rTh1' := hMapΦ hpt
      have hSwInv : ∀ w : F1PhasePt, swapConjPhase (swapConjPhase w) = w := fun w =>
        Prod.ext (funext fun l => by fin_cases l <;> simp [swapConjPhase])
          (funext fun l => by fin_cases l <;> simp [swapConjPhase])
      have hRaw : swapConjPhase z ∈ h3Tube V1'_raw rZ1' rTh1' := by
        have hB : h3BaseQ (swapConjPhase z) = s33b2a2b1_conjAng (h3BaseQ z) :=
          funext fun l => by fin_cases l <;> simp [h3BaseQ, swapConjPhase, s33b2a2b1_conjAng]
        exact ⟨star_ne_zero.mpr hInT1.1, by rw [hB]; simpa [V1'_raw, s33b2a2b1_conjAng_invol] using hInT1.2.1,
          by simpa [swapConjPhase, norm_star] using hInT1.2.2.1,
          by simpa [swapConjPhase, ← star_div₀, norm_star] using hInT1.2.2.2.2,
          by simpa [swapConjPhase, ← star_div₀, norm_star] using hInT1.2.2.2.1⟩
      rw [Set.mem_preimage, f1ConjPhaseSet]
      refine ⟨hInUs, ?_⟩
      rw [Set.mem_preimage]
      have hRawEq : swapConjPhase z = phiInv_st_bar (g5ConjPhasePt (Φ_J (phi_st pt))) := by
        rw [hzDef]; exact hSwInv _
      dsimp only [g5ConjPhasePt] at hRawEq
      rwa [← hRawEq]
    have hLiftRbar : OpModDomLiftsInto Rbar 0 i (f1ConjPhaseSet U_s_loc) (h1SymbolCone V1') := by
      refine ⟨hU_s_conj_o, hU_s_conj_c, fun z hz => hUsSub hz.1,
        s33b2a2b1_h1SymbolCone_open hV1'o, s33b2a2b1_h1SymbolCone_conic,
        fun pt hpt => (hConeSSub ⟨hV1's hpt.1, hpt.2⟩).1.1,
        fun pt hpt => ?_⟩
      have hPtRaw : (conjAngular pt.1, star pt.2) ∈ h1SymbolCone V1'_raw :=
        ⟨by simpa [V1'_raw, s33b2a2b1_conjAng, conjAngular] using hpt.1, star_ne_zero.mpr hpt.2⟩
      have hL := hLiftBar.2.2.2.2.2.2 (conjAngular pt.1, star pt.2) hPtRaw
      have hYConj : atlasCoord Rbar.phiY (Rbar.Q 0 (Rbar.modPatch i).1 (Rbar.modPatch i).2 pt.1) i =
          conjVec (atlasCoord R_bar.phiY (R_bar.Q 0 (R_bar.modPatch i).1 (R_bar.modPatch i).2 (conjAngular pt.1)) i) := by
        simp [Rbar, conjOpTuple, conjCalibratedAffineTuple, opToCalibratedAffine, conjAtlasPt,
          atlasCoord, s33b2a2b1_sigma_zero, s33b2a2b1_conjVec_invol]
      have hEqLift : (conjVec (f1ContactToPhase (atlasCoord Rbar.phiY (Rbar.Q 0
          (Rbar.modPatch i).1 (Rbar.modPatch i).2 pt.1) i) pt.2).1,
          conjVec (f1ContactToPhase (atlasCoord Rbar.phiY (Rbar.Q 0
          (Rbar.modPatch i).1 (Rbar.modPatch i).2 pt.1) i) pt.2).2) =
        f1ContactToPhase (atlasCoord R_bar.phiY (R_bar.Q 0
          (R_bar.modPatch i).1 (R_bar.modPatch i).2 (conjAngular pt.1)) i) (star pt.2) := by
        rw [hYConj]
        exact Prod.ext
          (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec])
          (funext fun l => by fin_cases l <;> simp [f1ContactToPhase, conjVec, star_mul'])
      exact ⟨by
          simpa [AtlasInChart, Rbar, conjOpTuple, conjCalibratedAffineTuple,
            opToCalibratedAffine, conjAtlasPt, s33b2a2b1_sigma_zero, s33b2a2b1_conjVec_invol] using hL.1,
        by simpa [f1ConjPhaseSet, hEqLift] using hL.2⟩
    have hLiftTgt : OpModDomLiftsInto R 0 j U_t_loc (h1SymbolCone V2') := by
      refine ⟨hUtLocO, hUtLocC, fun z hz => (hUJtSub hz.1).1,
        s33b2a2b1_h1SymbolCone_open hV2'o, s33b2a2b1_h1SymbolCone_conic,
        fun pt hpt => by have := hStT.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hV2's hpt.1) pt.2 hpt.2; simpa using this,
        fun pt hpt => ?_⟩
      have hMemT : ((![0, pt.1.1, pt.1.2], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V2' rZ2' rTh2' ∩ h3Lambda0Set :=
        ⟨s33b2a2b1_h3Tube_lam0_mem hpt.1 hrZ2' hrTh2' one_ne_zero, rfl, rfl, rfl, one_ne_zero⟩
      obtain ⟨t', ht', hEq⟩ := hStT.2.2.2.2.2.2.2.2.2.2.1 _ ⟨hTubeTSub hMemT.1, hMemT.2⟩
      have hIn := hPhiStMapsUt hMemT.1; rw [hEq] at hIn
      have hSc := hUtLocC _ hIn (pt.2 / t') (div_ne_zero hpt.2 ht')
      have hBase : (h3BaseQ ((![0, pt.1.1, pt.1.2], ![1, 0, 0]) : F1PhasePt) 0,
          h3BaseQ ((![0, pt.1.1, pt.1.2], ![1, 0, 0]) : F1PhasePt) 1) = pt.1 := rfl
      rw [hBase] at hSc
      have hScEq : ((f1ContactToPhase (atlasCoord R.phiY (R.Q 0
          (R.modPatch j).1 (R.modPatch j).2 pt.1) j) t').1,
          (pt.2 / t') • (f1ContactToPhase (atlasCoord R.phiY (R.Q 0
          (R.modPatch j).1 (R.modPatch j).2 pt.1) j) t').2) =
        f1ContactToPhase (atlasCoord R.phiY (R.Q 0
          (R.modPatch j).1 (R.modPatch j).2 pt.1) j) pt.2 :=
        s33b2a2b1_contactToPhase_scale _ t' pt.2 ht'
      rw [hScEq] at hSc
      exact ⟨((hModR0.2.1 j pt.1 pt.2).mp (by
          have := hStT.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hV2's hpt.1) pt.2 hpt.2; simpa using this)).2, hSc⟩
    let P2_conj : F1ZSym := f1ZConj (straightInv_bar P1)
    have hP2ConjAn : f1ZIsAnalytic m (f1ConjPhaseSet U_s_loc) P2_conj :=
      hB2a.2.2.2.2.2.2.2.1 m U_s_loc _ hP2An
    have hJOpP2An : f1ZIsAnalytic m U_t_loc (JOp P2_conj) :=
      ((hJOpSheaf (f1ConjPhaseSet U_s_loc) U_t_loc hU_s_conj_o hU_s_conj_c
        (fun z hz => hUsSub hz.1) hUtLocO hUtLocC (fun z hz => hUJtSub hz.1)
        (fun z hz => hz.2)).2.2.2.2.1 m P2_conj hP2ConjAn).1
    have hGermAn1 : opModIsAnalytic (m + d) (h1SymbolCone V1') (h4GermStdModAct P v) :=
      (hB2a.2.2.1 (h3Tube V1' rZ1' rTh1') (h1SymbolCone V1')
        (s33b2a2b1_h3Tube_open hV1'o rZ1' rTh1') (s33b2a2b1_h3Tube_conic _ _ _)
        (s33b2a2b1_h1SymbolCone_open hV1'o) s33b2a2b1_h1SymbolCone_conic
        (fun pt hpt => s33b2a2b1_h3Tube_lam0_mem hpt.1 hrZ1' hrTh1' hpt.2)).2.1 m d P v hP hv
    have hGermAn2 : opModIsAnalytic (m + d) (h1SymbolCone V1'_raw) (h4GermStdModAct P1 w1) :=
      (hB2a.2.2.1 (h3Tube V1'_raw rZ1' rTh1') (h1SymbolCone V1'_raw)
        (s33b2a2b1_h3Tube_open hV1'ro rZ1' rTh1') (s33b2a2b1_h3Tube_conic _ _ _)
        (s33b2a2b1_h1SymbolCone_open hV1'ro) s33b2a2b1_h1SymbolCone_conic
        (fun pt hpt => s33b2a2b1_h3Tube_lam0_mem hpt.1 hrZ1' hrTh1' hpt.2)).2.1 m d P1 w1 hP1An hw1
    have hEq12 : opModEqOn (h1SymbolCone V1'_raw) (isoInv_bar (opModSecConj (h4GermStdModAct P v)))
        (R_bar.modAct 0 i (straightInv_bar P1) (isoInv_bar w1)) := fun k pt hpt =>
      ((hModS.1 (m + d) _ _ (hConj1 (m + d) _ hGermAn1) hGermAn2 hC1).2 k pt hpt).trans (hStep2 k pt hpt)
    have hStep3Eq : opModSecConj (R_bar.modAct 0 i (straightInv_bar P1) (isoInv_bar w1)) =
        Rbar.modAct 0 i P2_conj (opModSecConj (isoInv_bar w1)) := by
      simp only [Rbar, conjOpTuple, s33b2a2b1_sigma_zero, s33b2a2b1_f1ZConj_invol,
        s33b2a2b1_opModSecConj_invol, P2_conj]
    have hEq123 : opModEqOn (h1SymbolCone V1')
        (opModSecConj (isoInv_bar (opModSecConj (h4GermStdModAct P v))))
        (Rbar.modAct 0 i P2_conj (opModSecConj (isoInv_bar w1))) := fun k pt hpt => by
      rw [← hStep3Eq]
      have hMemRaw : (conjAngular pt.1, star pt.2) ∈ h1SymbolCone V1'_raw :=
        ⟨by simp only [V1'_raw, Set.mem_preimage, s33b2a2b1_conjAngular_vec, s33b2a2b1_conjAng_invol]; exact hpt.1,
          star_ne_zero.mpr hpt.2⟩
      exact congrArg star (hEq12 k (conjAngular pt.1, star pt.2) hMemRaw)
    have hRbarActAn : opModIsAnalytic (m + d) (h1SymbolCone V1')
        (Rbar.modAct 0 i P2_conj (opModSecConj (isoInv_bar w1))) := by
      rw [← hStep3Eq]; exact hConj2 (m + d) _ hModActAnBar
    have hStep4a := hJLin.1 (m + d) _ _
      (hConj2 (m + d) _ (hModS.2.2.2.1 (m + d) _ (hConj1 (m + d) _ hGermAn1)).2) hRbarActAn hEq123
    have hStep4b := hjModSemi (f1ConjPhaseSet U_s_loc) U_t_loc (h1SymbolCone V1') (h1SymbolCone V2')
      hPair hLiftRbar hLiftTgt (fun z hz => hUJtSub hz.1) (fun z hz => hz.2)
      m d P2_conj (opModSecConj (isoInv_bar w1)) hP2ConjAn (hConj2 d _ hw1Inv)
    have hRModActAn : opModIsAnalytic (m + d) (h1SymbolCone V2')
        (R.modAct 0 j (JOp P2_conj) (jMod (opModSecConj (isoInv_bar w1)))) :=
      hModR0.2.2.2.2.2.1 j U_t_loc (h1SymbolCone V2') m d _ _ hLiftTgt hJOpP2An
        (hJLin.2.2.2 d _ (hConj2 d _ hw1Inv))
    have hStep5a := (hModT.1 (m + d) _ _
      (hJLin.2.2.2 (m + d) _ (hConj2 (m + d) _ (hModS.2.2.2.1 (m + d) _ (hConj1 (m + d) _ hGermAn1)).2))
      hRModActAn (fun k pt hpt => (hStep4a k pt hpt).trans (hStep4b k pt hpt))).1
    have hStep5b := hModT.2.2.2.2.2 U_t_loc rZ2' rTh2' hrZ2' hrZ2'le hrTh2' hrTh2'le hUtLocO hUtLocC
      (fun z hz => (hUJtSub hz.1).1) hPhiStMapsUt m d (JOp P2_conj)
      (jMod (opModSecConj (isoInv_bar w1))) hJOpP2An (hJLin.2.2.2 d _ (hConj2 d _ hw1Inv))
    have hPsiStdAn : f1ZIsAnalytic m (h3Tube V2' rZ2' rTh2') (ψ_std P) :=
      ((hStT.2.2.2.2.2.2.2.2.2.2.2.1 U_t_loc (h3Tube V2' rZ2' rTh2') hUtLocO hUtLocC
        (fun z hz => (hUJtSub hz.1).1) (s33b2a2b1_h3Tube_open hV2'o rZ2' rTh2')
        (s33b2a2b1_h3Tube_conic _ _ _) hTubeTSub hPhiStMapsUt).2.2.2.2.1 m (JOp P2_conj) hJOpP2An).1
    have hGEnd := hB2a.1.2.2 V2' rZ2' rTh2' (h1SymbolCone V2') m d (ψ_std P) (B v) hV2'o hrZ2' hrTh2'
      (s33b2a2b1_h1SymbolCone_open hV2'o) (fun pt hpt => ⟨hpt.2, hpt.1⟩) hPsiStdAn
      (hModT.2.2.2.1 d _ (hJLin.2.2.2 d _ (hConj2 d _ hw1Inv))).1
    intro k pt hpt
    exact ((hStep5a k pt hpt).trans (hStep5b k pt hpt)).trans (hGEnd k pt hpt).symm

end ProjectiveTwistorEinsteinGerms.Cards

end
