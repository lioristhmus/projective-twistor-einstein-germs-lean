module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_mark_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_conj_act_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private def s33b2a2b2_conjAng (q : H3ModQ) : H3ModQ :=
  ![star (q 1), star (q 0)]

private lemma s33b2a2b2_conjAng_invol (q : H3ModQ) :
    s33b2a2b2_conjAng (s33b2a2b2_conjAng q) = q :=
  funext fun i => by fin_cases i <;> simp [s33b2a2b2_conjAng]

private lemma s33b2a2b2_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun i => by fin_cases i <;> rfl

private lemma s33b2a2b2_opModSecConj_gen0 : opModSecConj opModGen0 = opModGen0 := by
  funext d q t; by_cases h : d = 0 <;> simp [opModSecConj, opModGen0, h]

private lemma s33b2a2b2_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 :=
  funext fun i => by simp [LorentzWavePair.sigma]

private lemma s33b2a2b2_h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma s33b2a2b2_h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma s33b2a2b2_h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q :=
    funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private lemma s33b2a2b2_opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (a0 : ℂ) {u : OpModSec}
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

private def s33b2a2b2_conjVecCLM (m : ℕ) : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) :=
  ContinuousLinearMap.pi fun j => Complex.conjCLE.toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) j)

private def s33b2a2b2_conjParamCLM (k : ℕ) : H1PassiveParameterV1 k →L[ℝ] H1PassiveParameterV1 k :=
  ((s33b2a2b2_conjVecCLM k).comp (ContinuousLinearMap.fst ℝ (GenerationParam k) ℂ)).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ (GenerationParam k) ℂ))

private def s33b2a2b2_conjAngCLM : H3ModQ →L[ℝ] H3ModQ :=
  ContinuousLinearMap.pi fun j : Fin 2 =>
    Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) (match j with | 0 => 1 | 1 => 0))

private def s33b2a2b2_conjParamAngCLM (k : ℕ) :
    (H1PassiveParameterV1 k × H3ModQ) →L[ℝ] (H1PassiveParameterV1 k × H3ModQ) :=
  ((s33b2a2b2_conjParamCLM k).comp (ContinuousLinearMap.fst ℝ (H1PassiveParameterV1 k) H3ModQ)).prod
    (s33b2a2b2_conjAngCLM.comp (ContinuousLinearMap.snd ℝ (H1PassiveParameterV1 k) H3ModQ))

private lemma s33b2a2b2_schwarz_hasFDerivAt
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (σ : E →L[ℝ] F) (hσ : ∀ (c : ℂ) (v : E), σ (c • v) = star c • σ v)
    {g : F → ℂ} {x : E} (hg : DifferentiableAt ℂ g (σ x)) :
    let L' : E →L[ℂ] ℂ :=
      { toLinearMap :=
          { toFun := fun v => star (fderiv ℂ g (σ x) (σ v))
            map_add' := fun u v => by simp [map_add]
            map_smul' := fun c v => by simp [hσ, map_smul, mul_comm] }
        cont := Complex.continuous_conj.comp ((fderiv ℂ g (σ x)).continuous.comp σ.continuous) }
    HasFDerivAt (fun y : E => star (g (σ y))) L' x := by
  intro L'
  have hComp : HasFDerivAt (fun y : E => star (g (σ y)))
      (Complex.conjCLE.toContinuousLinearMap.comp (((fderiv ℂ g (σ x)).restrictScalars ℝ).comp σ)) x :=
    (Complex.conjCLE.hasFDerivAt (x := g (σ x))).comp x
      ((hg.hasFDerivAt.restrictScalars ℝ).comp x σ.hasFDerivAt)
  have hL : L'.restrictScalars ℝ =
      Complex.conjCLE.toContinuousLinearMap.comp (((fderiv ℂ g (σ x)).restrictScalars ℝ).comp σ) := by
    ext v; rfl
  rw [← hL] at hComp
  exact hasFDerivAt_iff_isLittleO_nhds_zero.mpr (hasFDerivAt_iff_isLittleO_nhds_zero.mp hComp)

private lemma s33b2a2b2_schwarz_analyticAt (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (σ : E →L[ℝ] F) (hσ : ∀ (c : ℂ) (v : E), σ (c • v) = star c • σ v)
    {g : F → ℂ} {x : E} (hg : AnalyticAt ℂ g (σ x)) :
    AnalyticAt ℂ (fun y : E => star (g (σ y))) x := by
  obtain ⟨U, hUsub, hUo, hσxU⟩ := _root_.mem_nhds_iff.mp hg.eventually_analyticAt
  have hPreO : IsOpen (σ ⁻¹' U) := hUo.preimage σ.continuous
  exact hC2a.1.1 E (σ ⁻¹' U) (fun y : E => star (g (σ y))) hPreO (fun y hy =>
    (s33b2a2b2_schwarz_hasFDerivAt σ hσ (hUsub hy).differentiableAt).differentiableAt.differentiableWithinAt)
    x hσxU

private lemma s33b2a2b2_atlasSame_symm {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAt : IsHoloAtlas n U O φ)
    {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s33b2a2b2_atlasSame_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hAt : IsHoloAtlas n U O φ)
    {p q r : ι × (Fin n → ℂ)} (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨hc.1, hc.2.symm.trans (by rw [h1.2]; exact h2.2)⟩

private lemma s33b2a2b2_single_read_eq {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop} {x : MPt}
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) retained)
    {a : α} (hx : x ∈ A.X a) {i : ι} (hi : A.index a = i)
    (pt : (ℂ × ℂ) × ℂ) (hp : pt ∈ h1SymbolCone (A.V a))
    (Us : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ)) (hL : OpModDomLiftsInto O x i Us W)
    (hpt : pt ∈ W) (rep : H1SymbolSection W) :
    h1GermAngularReadV1 (h4SingleRootSliceLineV1 A hx hi) x (Set.mem_singleton x) pt hp
      (Quot.mk _ ⟨Us, W, hL, hpt, rep⟩) =
    h1GermAngularReadV1 (A.line a) x hx pt hp
      (Quot.mk _ ⟨Us, W, hi.symm ▸ hL, hpt, rep⟩) := by
  subst hi; rfl

private lemma s33b2a2b2_same_index_angular
    {ι α : Type} [Fintype α] {Lam : ℂ} {O : IndependentOperatorTuple ι}
    {retained : MPt → ι → H3ModQ → Prop}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (A : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) retained)
    (a b : α) (hi : A.index a = A.index b)
    (ha : (0 : MPt) ∈ A.X a) (hb : (0 : MPt) ∈ A.X b)
    {q : H3ModQ} {V_loc : Set H3ModQ} (hVlo : IsOpen V_loc) (hqV : q ∈ V_loc)
    (hSubA : V_loc ⊆ A.V a) (hSubB : V_loc ⊆ A.V b)
    {w : OpModSec} (hw : opModIsAnalytic 0 (h1SymbolCone V_loc) w) :
    (A.line a).frame.line (0, q) 1 * opModPrincipal 0 (A.standard a 0 w) (q 0, q 1) 1 =
      (A.line b).frame.line (0, q) 1 * opModPrincipal 0 (A.standard b 0 w) (q 0, q 1) 1 := by
  obtain ⟨Ua, hLa0⟩ := A.lift a 0 ha
  obtain ⟨Ub, hLb0⟩ := A.lift b 0 hb
  let W_loc : Set ((ℂ × ℂ) × ℂ) := h1SymbolCone V_loc
  have hWlo : IsOpen W_loc := s33b2a2b2_h1SymbolCone_open hVlo
  have hWlc : ∀ pt ∈ W_loc, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_loc :=
    s33b2a2b2_h1SymbolCone_conic
  have hLa : OpModDomLiftsInto O 0 (A.index a) Ua W_loc :=
    ⟨hLa0.1, hLa0.2.1, hLa0.2.2.1, hWlo, hWlc, fun _ hpt => hLa0.2.2.2.2.2.1 ⟨hSubA hpt.1, hpt.2⟩,
     fun pt hpt => hLa0.2.2.2.2.2.2 pt ⟨hSubA hpt.1, hpt.2⟩⟩
  have hLb : OpModDomLiftsInto O 0 (A.index b) Ub W_loc :=
    ⟨hLb0.1, hLb0.2.1, hLb0.2.2.1, hWlo, hWlc, fun _ hpt => hLb0.2.2.2.2.2.1 ⟨hSubB hpt.1, hpt.2⟩,
     fun pt hpt => hLb0.2.2.2.2.2.2 pt ⟨hSubB hpt.1, hpt.2⟩⟩
  obtain ⟨W_base, hW_nhds, _, hModAt, _, _, hRootDiag, _⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0Wb : (0 : MPt) ∈ W_base := mem_of_mem_nhds hW_nhds
  obtain ⟨_, hDomIff, _, _, _, _, _, _, _, _, _, _, _, _, hTauLin, _, _, hTauDiag, _⟩ := hModAt 0 h0Wb
  have hModDomA : W_loc ⊆ O.modDom 0 (A.index a) := hLa.2.2.2.2.2.1
  have hP1Self : ∀ (σ : P1P1Chart) (z : ℂ × ℂ), p1p1Coord σ σ z = z := fun σ z => by
    simp [p1p1Coord, p1FactorCoord]
  obtain ⟨W_ph, hW_ph, _, hPhCov⟩ := hO.2.2.2.2.2.2.2.2.1
  have hOvSub : W_loc ⊆ opModDomOv O 0 (A.index a) (A.index a) := fun pt hpt => by
    have hM := hModDomA hpt
    obtain ⟨hNz, hIn⟩ := (hDomIff (A.index a) pt.1 pt.2).mp hM
    exact ⟨hM, fun h => (h rfl).elim, fun h => (h rfl).elim, hIn, hIn,
      (hPhCov 0 (mem_of_mem_nhds hW_ph) _ _ pt.1 pt.2 hNz).2.1 (A.index a) (A.index a) hIn hIn,
      by rw [hP1Self]; exact hM⟩
  have hOvAA : OpModOvPair O 0 (A.index a) (A.index a) W_loc W_loc :=
    ⟨hWlo, hWlc, hOvSub, hWlo, hWlc, hOvSub, fun pt hpt => by rw [hP1Self]; exact hpt⟩
  have hOvPair : OpModOvPair O 0 (A.index a) (A.index b) W_loc W_loc := by
    rw [← hi]; exact hOvAA
  have hTauEq : opModEqOn W_loc (O.tauMod 0 (A.index a) (A.index b) w) w := by
    rw [← hi]; exact hTauDiag (A.index a) W_loc 0 w hOvAA hw
  have hTauAn : opModIsAnalytic 0 W_loc (O.tauMod 0 (A.index a) (A.index b) w) := by
    rw [← hi]; exact (hTauLin (A.index a) (A.index a) W_loc W_loc hOvAA).2.2.2 0 w hw
  let pt0 : (ℂ × ℂ) × ℂ := ((q 0, q 1), 1)
  have hpt0 : pt0 ∈ W_loc := ⟨by dsimp [pt0]; rw [s33b2a2b2_vec2_eta]; exact hqV, one_ne_zero⟩
  have hptA : pt0 ∈ h1SymbolCone (A.V a) := ⟨hSubA hpt0.1, one_ne_zero⟩
  have hptB : pt0 ∈ h1SymbolCone (A.V b) := ⟨hSubB hpt0.1, one_ne_zero⟩
  have hP1 : p1p1Coord (O.modPatch (A.index a)) (O.modPatch (A.index b)) pt0.1 = pt0.1 := by
    rw [← hi]; exact hP1Self _ _
  have hAng := A.angular a b 0 ha hb Ua Ub W_loc W_loc hOvPair hLa hLb
    (fun pt hpt => ⟨hSubA hpt.1, hpt.2⟩) (fun pt hpt => ⟨hSubB hpt.1, hpt.2⟩)
    pt0 pt0 hP1 hpt0 hpt0 hptA hptB ⟨w, hw⟩ hTauAn
  have hRoot1 : O.rootTrans (A.index a) (A.index b) 0 (O.modPatch (A.index a)).1
      (O.modPatch (A.index a)).2 pt0.1 = 1 := by
    rw [← hi]
    exact (hRootDiag (A.index a) (O.modPatch (A.index a)).1 (O.modPatch (A.index a)).2 0 h0Wb pt0.1
      ((hDomIff (A.index a) pt0.1 pt0.2).mp (hModDomA hpt0) |>.2)).1
  rw [hRoot1, one_mul] at hAng
  have hQuotEq : (Quot.mk _ ⟨Ua, W_loc, hLa, hpt0, ⟨O.tauMod 0 (A.index a) (A.index b) w, hTauAn⟩⟩ :
      H1RootGermV1 O 0 (A.index a) pt0) = Quot.mk _ ⟨Ua, W_loc, hLa, hpt0, ⟨w, hw⟩⟩ :=
    Quot.sound ⟨Ua, W_loc, hLa, hpt0, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
      ⟨O.tauMod 0 (A.index a) (A.index b) w, hTauAn⟩, ⟨w, hw⟩,
      fun _ _ _ => rfl, fun _ _ _ => rfl, Quot.sound (H1SymbolFiberRel.agree hTauEq)⟩
  rw [hQuotEq] at hAng
  have hReadA := (A.line a).model_reads 0 ha pt0 hptA ⟨Ua, W_loc, hLa, hpt0, ⟨w, hw⟩⟩
    (fun pt hpt => ⟨hSubA hpt.1, hpt.2⟩)
  have hReadB := (A.line b).model_reads 0 hb pt0 hptB ⟨Ub, W_loc, hLb, hpt0, ⟨w, hw⟩⟩
    (fun pt hpt => ⟨hSubB hpt.1, hpt.2⟩)
  simp only [h1GermAngularReadV1] at hAng
  rw [hReadA, hReadB] at hAng
  have hAngPt : h1ProjectiveAngleV1 pt0 = q := funext fun j => by fin_cases j <;> rfl
  rw [hAngPt] at hAng
  have hLinA : (A.line a).frame.line (0, q) (opModPrincipal 0 (A.standard a 0 w) (q 0, q 1) 1) =
      (A.line a).frame.line (0, q) 1 * opModPrincipal 0 (A.standard a 0 w) (q 0, q 1) 1 := by
    have := ((A.line a).frame.line (0, q)).map_smul (opModPrincipal 0 (A.standard a 0 w) (q 0, q 1) 1) (1 : ℂ)
    simpa [smul_eq_mul, mul_comm] using this
  have hLinB : (A.line b).frame.line (0, q) (opModPrincipal 0 (A.standard b 0 w) (q 0, q 1) 1) =
      (A.line b).frame.line (0, q) 1 * opModPrincipal 0 (A.standard b 0 w) (q 0, q 1) 1 := by
    have := ((A.line b).frame.line (0, q)).map_smul (opModPrincipal 0 (A.standard b 0 w) (q 0, q 1) 1) (1 : ℂ)
    simpa [smul_eq_mul, mul_comm] using this
  rw [← hLinA, ← hLinB]; exact hAng

/-- Proof theorem for S3 Helper S3.3b2a2b2. -/
theorem S_h_4c2d_lorentz_family_local_mark_v1_projective_v1_v1
    (hConjAct : T_h_4c2d_lorentz_family_mod_conj_act_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4c2d_lorentz_family_local_mark_v1_projective_v1 := by
  dsimp only [T_h_4c2d_lorentz_family_local_mark_v1_projective_v1]
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F p₀ Ω' n i j ref refBar c_t c_s
    R R_bar J_aff_bar jMod V_t' V_s' q₀_tgt q₀_src_raw rZ_t' rTh_t' rZ_s' rTh_s' U_J_tgt
    phi_st straight iso isoInv phi_st_bar straight_bar iso_bar isoInv_bar χ
    hΩ'o hp0Ω' hΩ'Param hc_t_idx hp0Xt hq0Vt hc_s_idx hp0barXs hχ0Vs
    hVt'o hq0Vt' hVs'o hrZt' hrTht' hrZs' hrThs'
    hPhiStAn hPhiJAn hχAn hFib
  let Rbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
    fun p => conjOpTuple (R_bar (h4ConjParamV1 p))
  let J_rev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
    fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
  let Φ_J : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p => opCompPhaseMap (Rbar p) (J_rev p) i j
  let B : H1PassiveParameterV1 k → OpModSec → OpModSec :=
    fun p v => iso p (jMod p i (opModSecConj (isoInv_bar (h4ConjParamV1 p) (opModSecConj v))))
  let pt0_t : F1PhasePt := (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])
  have hpt0_tube : pt0_t ∈ h3Tube V_t' rZ_t' rTh_t' :=
    s33b2a2b2_h3Tube_lam0_mem hq0Vt' hrZt' hrTht' one_ne_zero
  let Ω'' : Set (H1PassiveParameterV1 k) :=
    Ω' ∩
    (fun p => (p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c_t ∩
    (fun p => (h4ConjParamV1 p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c_s ∩
    (fun p => s33b2a2b2_conjAng (χ p q₀_tgt)) ⁻¹' F.base.rootAtlas.V c_s
  have hConjPEq : (h4ConjParamV1 (k := k)) = (s33b2a2b2_conjParamCLM k) :=
    funext fun p => Prod.ext (funext fun l => rfl) rfl
  have hContConjP : Continuous (h4ConjParamV1 (k := k)) := by
    rw [hConjPEq]; exact (s33b2a2b2_conjParamCLM k).continuous
  have hConjAngEq : s33b2a2b2_conjAng = s33b2a2b2_conjAngCLM :=
    funext fun q => funext fun l => by fin_cases l <;> simp [s33b2a2b2_conjAng, s33b2a2b2_conjAngCLM]
  have hχq0Cont : ContinuousOn (fun p => s33b2a2b2_conjAng (χ p q₀_tgt)) Ω' := by
    rw [hConjAngEq]
    exact s33b2a2b2_conjAngCLM.continuous.comp_continuousOn
      (hχAn.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) (fun p hp => ⟨hp, hq0Vt'⟩))
  have hΩ''o : IsOpen Ω'' := by
    have h1 : IsOpen (Ω' ∩ (fun p => s33b2a2b2_conjAng (χ p q₀_tgt)) ⁻¹' F.base.rootAtlas.V c_s) :=
      hχq0Cont.isOpen_inter_preimage hΩ'o (F.base.rootAtlas.open_angle c_s)
    have h2 : IsOpen ((fun p => (p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c_t) :=
      (F.base.rootAtlas.open_base c_t).preimage (continuous_id.prodMk continuous_const)
    have h3 : IsOpen ((fun p => (h4ConjParamV1 p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c_s) :=
      (F.base.rootAtlas.open_base c_s).preimage (hContConjP.prodMk continuous_const)
    convert (h1.inter h2).inter h3 using 1
    ext p
    exact ⟨fun ⟨⟨⟨hΩ, hXt⟩, hXs⟩, hV⟩ => ⟨⟨⟨hΩ, hV⟩, hXt⟩, hXs⟩,
      fun ⟨⟨⟨hΩ, hV⟩, hXt⟩, hXs⟩ => ⟨⟨⟨hΩ, hXt⟩, hXs⟩, hV⟩⟩
  have hp0Ω'' : p₀ ∈ Ω'' := ⟨⟨⟨hp0Ω', hp0Xt⟩, hp0barXs⟩, hχ0Vs⟩
  have hΩ''sub : Ω'' ⊆ Ω' := fun _ h => h.1.1.1
  let mark : H1PassiveParameterV1 k → ℂ := fun p =>
    let pbar := h4ConjParamV1 p
    let q_s_raw := s33b2a2b2_conjAng (χ p q₀_tgt)
    ((Φ_J p (phi_st p pt0_t)).2 0 / (phi_st p pt0_t).2 0)⁻¹ *
    (((O p.1 p.2).skyFrame 0 (ref j) (q₀_tgt 0, q₀_tgt 1) * (O p.1 p.2).coneFrame 0) /
      (star ((O pbar.1 pbar.2).skyFrame 0 (refBar i) (q_s_raw 0, q_s_raw 1)) *
        star ((O pbar.1 pbar.2).coneFrame 0))) *
    (star ((F.base.rootAtlas.line c_s).frame.line ((pbar, (0 : MPt)), q_s_raw) 1) /
      (F.base.rootAtlas.line c_t).frame.line ((p, (0 : MPt)), q₀_tgt) 1)
  have hFactorsNe : ∀ p ∈ Ω'',
      (phi_st p pt0_t).2 0 ≠ 0 ∧
      (Φ_J p (phi_st p pt0_t)).2 0 ≠ 0 ∧
      (O p.1 p.2).skyFrame 0 (ref j) (q₀_tgt 0, q₀_tgt 1) ≠ 0 ∧
      (O p.1 p.2).coneFrame 0 ≠ 0 ∧
      (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).skyFrame 0 (refBar i)
        (s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1) ≠ 0 ∧
      (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).coneFrame 0 ≠ 0 ∧
      (F.base.rootAtlas.line c_s).frame.line ((h4ConjParamV1 p, (0 : MPt)), s33b2a2b2_conjAng (χ p q₀_tgt)) 1 ≠ 0 ∧
      (F.base.rootAtlas.line c_t).frame.line ((p, (0 : MPt)), q₀_tgt) 1 ≠ 0 := by
    intro p hp
    set pbar := h4ConjParamV1 p
    obtain ⟨hOp, hOpbar, _, hRbarp, _, hRef, hRefBar, _, _, _, hPhiJInU, _, _, hχMem, _, _,
      hStT, _, hStS, _⟩ := hFib p (hΩ''sub hp)
    have hp0t_ne : (phi_st p pt0_t).2 0 ≠ 0 := by
      obtain ⟨t_t, ht_t, hEq⟩ := hStT.2.2.2.2.2.2.2.2.2.2.1 pt0_t ⟨hpt0_tube, rfl, rfl, rfl, one_ne_zero⟩
      rw [hEq]; exact ht_t
    have hΦ0_ne : (Φ_J p (phi_st p pt0_t)).2 0 ≠ 0 :=
      (hRbarp.2.2.2.2.1 i).1 hPhiJInU
    obtain ⟨WOp, hWOp, _, hModOp, _, _, _, _, _, _, _, _, _, _, _, hConeT0, _⟩ :=
      hOp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨WOpb, hWOpb, _, hModOpb, _, _, _, _, _, _, _, _, _, _, _, hConeS0, _⟩ :=
      hOpbar.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hConeT : (O p.1 p.2).coneFrame 0 ≠ 0 := hConeT0 0 (mem_of_mem_nhds hWOp)
    have hConeS : (O pbar.1 pbar.2).coneFrame 0 ≠ 0 := hConeS0 0 (mem_of_mem_nhds hWOpb)
    have hSkyT : (O p.1 p.2).skyFrame 0 (ref j) (q₀_tgt 0, q₀_tgt 1) ≠ 0 := by
      have hInR : ((q₀_tgt 0, q₀_tgt 1), (1 : ℂ)) ∈ (R p).modDom 0 j :=
        hStT.2.2.2.2.2.1 q₀_tgt hq0Vt' 1 one_ne_zero
      have hInO : ((q₀_tgt 0, q₀_tgt 1), (1 : ℂ)) ∈ (O p.1 p.2).modDom 0 (ref j) :=
        (hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).1 j hInR
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSF, _⟩ :=
        hModOp 0 (mem_of_mem_nhds hWOp)
      exact (hSF (ref j) _ hInO).2
    have hSkyS : (O pbar.1 pbar.2).skyFrame 0 (refBar i)
        (s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1) ≠ 0 := by
      have hMemS : s33b2a2b2_conjAng (χ p q₀_tgt) ∈ s33b2a2b2_conjAng ⁻¹' V_s' := by
        simpa [Set.mem_preimage, s33b2a2b2_conjAng_invol] using hχMem
      have hInR : ((s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1), (1 : ℂ)) ∈
          (R_bar pbar).modDom 0 i := hStS.2.2.2.2.2.1 _ hMemS 1 one_ne_zero
      have hInO : ((s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1), (1 : ℂ)) ∈
          (O pbar.1 pbar.2).modDom 0 (refBar i) :=
        (hRefBar.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).1 i hInR
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSF, _⟩ :=
        hModOpb 0 (mem_of_mem_nhds hWOpb)
      exact (hSF (refBar i) _ hInO).2
    have hLs : (F.base.rootAtlas.line c_s).frame.line ((pbar, (0 : MPt)), s33b2a2b2_conjAng (χ p q₀_tgt)) 1 ≠ 0 :=
      fun h0 => one_ne_zero (((F.base.rootAtlas.line c_s).frame.line _).injective (h0.trans (map_zero _).symm))
    have hLt : (F.base.rootAtlas.line c_t).frame.line ((p, (0 : MPt)), q₀_tgt) 1 ≠ 0 :=
      fun h0 => one_ne_zero (((F.base.rootAtlas.line c_t).frame.line _).injective (h0.trans (map_zero _).symm))
    exact ⟨hp0t_ne, hΦ0_ne, hSkyT, hConeT, hSkyS, hConeS, hLs, hLt⟩
  have hMarkAn : AnalyticOnNhd ℂ mark Ω'' := by
    intro p hp
    have hFne := hFactorsNe p hp
    obtain ⟨_, _, _, _, _, _, _, _, _, hPhiStMaps, _⟩ := hFib p (hΩ''sub hp)
    have hσP : ∀ (c : ℂ) (u : H1PassiveParameterV1 k),
        s33b2a2b2_conjParamCLM k (c • u) = star c • s33b2a2b2_conjParamCLM k u := fun c u =>
      Prod.ext (funext fun l => by simp [s33b2a2b2_conjParamCLM, s33b2a2b2_conjVecCLM])
        (by simp [s33b2a2b2_conjParamCLM])
    have hσPQ : ∀ (c : ℂ) (u : H1PassiveParameterV1 k × H3ModQ),
        s33b2a2b2_conjParamAngCLM k (c • u) = star c • s33b2a2b2_conjParamAngCLM k u := fun c u =>
      Prod.ext (hσP c u.1) (funext fun l => by fin_cases l <;> simp [s33b2a2b2_conjParamAngCLM, s33b2a2b2_conjAngCLM])
    have hPhiStP : AnalyticAt ℂ (fun x => phi_st x pt0_t) p :=
      (hPhiStAn (p, pt0_t) ⟨hΩ''sub hp, hpt0_tube⟩).comp (f := fun x : H1PassiveParameterV1 k => (x, pt0_t))
        (analyticAt_id.prod analyticAt_const)
    have hPhiJP : AnalyticAt ℂ (fun x => Φ_J x (phi_st x pt0_t)) p :=
      (hPhiJAn (p, phi_st p pt0_t) ⟨hΩ''sub hp, hPhiStMaps hpt0_tube⟩).comp
        (f := fun x : H1PassiveParameterV1 k => (x, phi_st x pt0_t)) (analyticAt_id.prod hPhiStP)
    let hP0_clm : F1PhasePt →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).comp
        (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
    have hF1 : AnalyticAt ℂ (fun x => ((Φ_J x (phi_st x pt0_t)).2 0 / (phi_st x pt0_t).2 0)⁻¹) p := by
      have h1 : AnalyticAt ℂ (fun x => (Φ_J x (phi_st x pt0_t)).2 0) p := (hP0_clm.analyticAt _).comp hPhiJP
      have h2 : AnalyticAt ℂ (fun x => (phi_st x pt0_t).2 0) p := (hP0_clm.analyticAt _).comp hPhiStP
      exact (h1.div h2 hFne.1).inv (div_ne_zero hFne.2.1 hFne.1)
    have hχq0An : AnalyticAt ℂ (fun x => χ x q₀_tgt) p :=
      (hχAn (p, q₀_tgt) ⟨hΩ''sub hp, hq0Vt'⟩).comp (f := fun x : H1PassiveParameterV1 k => (x, q₀_tgt))
        (analyticAt_id.prod analyticAt_const)
    have hSkyTAn : AnalyticAt ℂ (fun x => (O x.1 x.2).skyFrame 0 (ref j) (q₀_tgt 0, q₀_tgt 1)) p := by
      have h1 := F.base.skyFrame_joint c_t ((p, (0 : MPt)), q₀_tgt) ⟨hp.1.1.2, hq0Vt⟩
      rw [hc_t_idx] at h1
      exact h1.comp (f := fun x : H1PassiveParameterV1 k => ((x, (0 : MPt)), q₀_tgt))
        ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
    have hConeTAn : AnalyticAt ℂ (fun x => (O x.1 x.2).coneFrame 0) p :=
      (F.base.coneVector_joint (p, (0 : MPt)) (hΩ'Param p (hΩ''sub hp)).2.2.1).comp
        (f := fun x : H1PassiveParameterV1 k => (x, (0 : MPt))) (analyticAt_id.prod analyticAt_const)
    have hConeSAn : AnalyticAt ℂ (fun x => star ((O (h4ConjParamV1 x).1 (h4ConjParamV1 x).2).coneFrame 0)) p := by
      have hRaw : AnalyticAt ℂ (fun x : H1PassiveParameterV1 k => (O x.1 x.2).coneFrame 0)
          (s33b2a2b2_conjParamCLM k p) :=
        (F.base.coneVector_joint (h4ConjParamV1 p, (0 : MPt)) (hΩ'Param p (hΩ''sub hp)).2.2.2).comp
          (f := fun x : H1PassiveParameterV1 k => (x, (0 : MPt))) (analyticAt_id.prod analyticAt_const)
      have hS := s33b2a2b2_schwarz_analyticAt hC2a (s33b2a2b2_conjParamCLM k) hσP hRaw
      simpa [hConjPEq] using hS
    have hPQEq : ∀ x : H1PassiveParameterV1 k, s33b2a2b2_conjParamAngCLM k (x, χ x q₀_tgt) =
        (h4ConjParamV1 x, s33b2a2b2_conjAng (χ x q₀_tgt)) := fun x =>
      Prod.ext (by rw [hConjPEq]; rfl) (by rw [hConjAngEq]; rfl)
    have hSkySAn : AnalyticAt ℂ (fun x => star ((O (h4ConjParamV1 x).1 (h4ConjParamV1 x).2).skyFrame 0 (refBar i)
        (s33b2a2b2_conjAng (χ x q₀_tgt) 0, s33b2a2b2_conjAng (χ x q₀_tgt) 1))) p := by
      have hRaw : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ =>
          (O y.1.1 y.1.2).skyFrame 0 (refBar i) (y.2 0, y.2 1))
          (s33b2a2b2_conjParamAngCLM k (p, χ p q₀_tgt)) := by
        rw [hPQEq p]
        have h1 := F.base.skyFrame_joint c_s ((h4ConjParamV1 p, (0 : MPt)), s33b2a2b2_conjAng (χ p q₀_tgt))
          ⟨hp.1.2, hp.2⟩
        rw [hc_s_idx] at h1
        exact AnalyticAt.comp
          (g := fun pt : H1PassivePointV1 k × H3ModQ => (O pt.1.1.1 pt.1.1.2).skyFrame pt.1.2 (refBar i) (pt.2 0, pt.2 1))
          (f := fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2))
          h1 ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
      have hComp := (s33b2a2b2_schwarz_analyticAt hC2a (s33b2a2b2_conjParamAngCLM k) hσPQ hRaw).comp
        (f := fun x : H1PassiveParameterV1 k => (x, χ x q₀_tgt)) (analyticAt_id.prod hχq0An)
      exact hComp.congr (Filter.Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [hPQEq x])
    have hLsAn : AnalyticAt ℂ (fun x => star ((F.base.rootAtlas.line c_s).frame.line
        ((h4ConjParamV1 x, (0 : MPt)), s33b2a2b2_conjAng (χ x q₀_tgt)) 1)) p := by
      have hRaw : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ =>
          (F.base.rootAtlas.line c_s).frame.line ((y.1, (0 : MPt)), y.2) 1)
          (s33b2a2b2_conjParamAngCLM k (p, χ p q₀_tgt)) := by
        rw [hPQEq p]
        exact AnalyticAt.comp
          (g := fun pt : H1PassivePointV1 k × H3ModQ => (F.base.rootAtlas.line c_s).frame.line pt 1)
          (f := fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2))
          ((F.base.rootAtlas.line c_s).frame.line_analytic
            ((h4ConjParamV1 p, (0 : MPt)), s33b2a2b2_conjAng (χ p q₀_tgt)) ⟨hp.1.2, hp.2⟩)
          ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
      have hComp := (s33b2a2b2_schwarz_analyticAt hC2a (s33b2a2b2_conjParamAngCLM k) hσPQ hRaw).comp
        (f := fun x : H1PassiveParameterV1 k => (x, χ x q₀_tgt)) (analyticAt_id.prod hχq0An)
      exact hComp.congr (Filter.Eventually.of_forall fun x => by dsimp only [Function.comp_apply]; rw [hPQEq x])
    have hLtAn : AnalyticAt ℂ (fun x => (F.base.rootAtlas.line c_t).frame.line ((x, (0 : MPt)), q₀_tgt) 1) p :=
      ((F.base.rootAtlas.line c_t).frame.line_analytic ((p, (0 : MPt)), q₀_tgt) ⟨hp.1.1.2, hq0Vt⟩).comp
        (f := fun x : H1PassiveParameterV1 k => ((x, (0 : MPt)), q₀_tgt))
        ((analyticAt_id.prod analyticAt_const).prod analyticAt_const)
    exact (hF1.mul ((hSkyTAn.mul hConeTAn).div (hSkySAn.mul hConeSAn)
      (mul_ne_zero (star_ne_zero.mpr hFne.2.2.2.2.1) (star_ne_zero.mpr hFne.2.2.2.2.2.1)))).mul
      (hLsAn.div hLtAn hFne.2.2.2.2.2.2.2)
  have hMarkNe : ∀ p ∈ Ω'', mark p ≠ 0 := fun p hp => by
    have hF := hFactorsNe p hp
    exact mul_ne_zero
      (mul_ne_zero (inv_ne_zero (div_ne_zero hF.2.1 hF.1))
        (div_ne_zero (mul_ne_zero hF.2.2.1 hF.2.2.2.1)
          (mul_ne_zero (star_ne_zero.mpr hF.2.2.2.2.1) (star_ne_zero.mpr hF.2.2.2.2.2.1))))
      (div_ne_zero (star_ne_zero.mpr hF.2.2.2.2.2.2.1) hF.2.2.2.2.2.2.2)
  refine ⟨Ω'', mark, hΩ''o, hp0Ω'', hΩ''sub, hMarkAn, hMarkNe, ?_⟩
  intro p hp
  have hFne := hFactorsNe p hp
  set pbar := h4ConjParamV1 p
  obtain ⟨hOp, hOpbar, hRp, hRbarp, hR_barp, hRef, hRefBar, hJComp, hJBase0, _, _,
    hConeTSub, hConeSSub, hχMem, hSkyMaps, hUnitEq, hStT, hMatchT0, hStS, hMatchS0, hjModLin,
    K_ep, K_epBar, γ, γBar, fγ, fγBar, C_p, Cbar_p, old_p, oldBar_p, comp,
    hCompAff, hCompFMod, hKep, hKepBar, hOldP, hSameOld, hOldBarP, hCbarAng, Rw, hRwi, hRwj, hRwCent, hSlitComp⟩ :=
    hFib p (hΩ''sub hp)
  let _ := fγ; let _ := fγBar
  have hq0Rw : q₀_tgt ∈ Rw.window := by
    rw [H4RootedPhysicalSliceWindowV1.window, hRwCent]; exact Metric.mem_ball_self Rw.positive_radius
  have hAngEq : Rw.P.angle q₀_tgt = χ p q₀_tgt := by
    have hA1 := (Rw.P.spec.2.2.2.2.2.2.2.1 q₀_tgt (Rw.in_parent hq0Rw)).2.2
    rw [hRwi, hRwj, hJBase0] at hA1
    have hB1 := hJComp.2.2.2.2.2.2.2.1 _ _ hA1
    have hB2 := hJComp.2.2.2.2.2.2.2.1 _ _ hSkyMaps
    obtain ⟨q1, hS1, hV1, hf1⟩ := hB1
    obtain ⟨q2, hS2, hV2, hf2⟩ := hB2
    have hAtR : IsHoloAtlas 5 (R p).UY (R p).OY (R p).phiY := hRp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hAtRb : IsHoloAtlas 5 (Rbar p).UY (Rbar p).OY (Rbar p).phiY := hRbarp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hS12 : AtlasSame (R p).OY (R p).phiY q1 q2 :=
      s33b2a2b2_atlasSame_trans hAtR (s33b2a2b2_atlasSame_symm hAtR hS1) hS2
    have hf12 : AtlasSame (Rbar p).OY (Rbar p).phiY ((J_rev p).fInv q1) ((J_rev p).fInv q2) :=
      hJComp.2.2.2.2.2.2.1.1 q1 q2 hV1 hV2 hS12
    have hSame : AtlasSame (Rbar p).OY (Rbar p).phiY
        ((Rbar p).Q 0 ((Rbar p).modPatch i).1 ((Rbar p).modPatch i).2 (Rw.P.angle q₀_tgt 0, Rw.P.angle q₀_tgt 1))
        ((Rbar p).Q 0 ((Rbar p).modPatch i).1 ((Rbar p).modPatch i).2 (χ p q₀_tgt 0, χ p q₀_tgt 1)) :=
      s33b2a2b2_atlasSame_trans hAtRb
        (s33b2a2b2_atlasSame_trans hAtRb (s33b2a2b2_atlasSame_symm hAtRb hf1) hf12) hf2
    have hSkyAt0 := (hRbarp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2).self_of_nhds
    have hP1 := hSkyAt0.2.1.1 _ _ _ _ _ _ hSame
    rcases hP1.1 with ⟨_, h0⟩ | ⟨hNe, _⟩
    · rcases hP1.2 with ⟨_, h1⟩ | ⟨hNe, _⟩
      · ext l; fin_cases l <;> assumption
      · exact (hNe rfl).elim
    · exact (hNe rfl).elim
  obtain ⟨Vs, Vt, Us, Ut, hVso, hVto, hqsVs, hq0Vt_w, hVsSub, hVtSub, _, _, hLs0, hLt0⟩ :=
    hSlitComp.1 q₀_tgt hq0Rw
  let Vt1 : Set H3ModQ := Vt ∩ V_t' ∩ F.base.rootAtlas.V c_t
  let Vs1 : Set H3ModQ := Vs ∩ V_s' ∩ (s33b2a2b2_conjAng ⁻¹' F.base.rootAtlas.V c_s)
  have hVt1o : IsOpen Vt1 := (hVto.inter hVt'o).inter (F.base.rootAtlas.open_angle c_t)
  have hVs1o : IsOpen Vs1 := by
    have hPre : IsOpen (s33b2a2b2_conjAng ⁻¹' F.base.rootAtlas.V c_s) := by
      rw [hConjAngEq]; exact (F.base.rootAtlas.open_angle c_s).preimage s33b2a2b2_conjAngCLM.continuous
    exact (hVso.inter hVs'o).inter hPre
  let Vt' : Set H3ModQ := Vt1 ∩ Rw.P.angle ⁻¹' Vs1
  let Vs' : Set H3ModQ := Vs1 ∩ Rw.P.angleInv ⁻¹' Vt'
  have hAngCont : ContinuousOn Rw.P.angle Vt1 :=
    Rw.P.spec.2.2.2.2.2.1.continuousOn.mono (fun q hq => Rw.in_parent (hVtSub hq.1.1))
  have hAngInvCont : ContinuousOn Rw.P.angleInv Vs1 :=
    Rw.P.spec.2.2.2.2.2.2.1.continuousOn.mono (fun u hu => (hVsSub hu.1.1).1)
  have hVt'o' : IsOpen Vt' := hAngCont.isOpen_inter_preimage hVt1o hVs1o
  have hVs'o' : IsOpen Vs' := hAngInvCont.isOpen_inter_preimage hVs1o hVt'o'
  have hq0Vt'1 : q₀_tgt ∈ Vt' := by
    refine ⟨⟨⟨hq0Vt_w, hq0Vt'⟩, hq0Vt⟩, ?_⟩
    rw [Set.mem_preimage, hAngEq]
    exact ⟨⟨by rwa [← hAngEq], hχMem⟩, hp.2⟩
  have hqsVs'1 : Rw.P.angle q₀_tgt ∈ Vs' := by
    refine ⟨hq0Vt'1.2, ?_⟩
    rw [Set.mem_preimage, (Rw.P.spec.2.2.2.2.2.2.2.1 q₀_tgt (Rw.in_parent hq0Rw)).2.1]
    exact hq0Vt'1
  have hVs'Sub : Vs' ⊆ Rw.P.source ∩ Cbar_p.V Rw.s := fun u hu => hVsSub hu.1.1.1
  have hVt'Sub : Vt' ⊆ Rw.window := fun q hq => hVtSub hq.1.1.1
  have hMapF' : Set.MapsTo Rw.P.angle Vt' Vs' := fun q hq =>
    ⟨hq.2, by rw [Set.mem_preimage, (Rw.P.spec.2.2.2.2.2.2.2.1 q (Rw.in_parent (hVt'Sub hq))).2.1]; exact hq⟩
  have hMapB' : Set.MapsTo Rw.P.angleInv Vs' Vt' := fun u hu => hu.2
  have hLs' : OpModDomLiftsInto (Rbar p) 0 Rw.P.i Us (h1SymbolCone Vs') :=
    ⟨hLs0.1, hLs0.2.1, hLs0.2.2.1, s33b2a2b2_h1SymbolCone_open hVs'o', s33b2a2b2_h1SymbolCone_conic,
     fun _ hpt => hLs0.2.2.2.2.2.1 ⟨hpt.1.1.1.1, hpt.2⟩,
     fun pt hpt => hLs0.2.2.2.2.2.2 pt ⟨hpt.1.1.1.1, hpt.2⟩⟩
  have hLt' : OpModDomLiftsInto (R p) ((J_rev p).base 0) Rw.P.j Ut (h1SymbolCone Vt') :=
    ⟨hLt0.1, hLt0.2.1, hLt0.2.2.1, s33b2a2b2_h1SymbolCone_open hVt'o', s33b2a2b2_h1SymbolCone_conic,
     fun _ hpt => hLt0.2.2.2.2.2.1 ⟨hpt.1.1.1.1, hpt.2⟩,
     fun pt hpt => hLt0.2.2.2.2.2.2 pt ⟨hpt.1.1.1.1, hpt.2⟩⟩
  let Vs'_raw : Set H3ModQ := s33b2a2b2_conjAng ⁻¹' Vs'
  have hVs'ro : IsOpen Vs'_raw := by
    rw [show Vs'_raw = s33b2a2b2_conjAngCLM ⁻¹' Vs' by rw [← hConjAngEq]]
    exact hVs'o'.preimage s33b2a2b2_conjAngCLM.continuous
  have hModS_loc := hStS.2.2.2.2.2.2.2.2.2.2.2.2 Vs'_raw hVs'ro (fun u hu => hu.1.1.2)
  have hWrawEq : {pt ∈ (R_bar pbar).modDom 0 i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vs'_raw} = h1SymbolCone Vs'_raw := by
    ext pt; constructor
    · rintro ⟨hM, hV⟩
      obtain ⟨WRb, hWRb, _, hMRb, _⟩ := hR_barp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      exact ⟨hV, (((hMRb 0 (mem_of_mem_nhds hWRb)).1 i).2 pt hM).1⟩
    · rintro ⟨hV, hNz⟩
      exact ⟨by simpa using hStS.2.2.2.2.2.1 ![pt.1.1, pt.1.2] hV.1.1.2 pt.2 hNz, hV⟩
  rw [hWrawEq] at hModS_loc
  have hGen0An : opModIsAnalytic 0 (h1SymbolCone Vs'_raw) opModGen0 :=
    hB2a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (h1SymbolCone Vs'_raw) (s33b2a2b2_h1SymbolCone_open hVs'ro)
      s33b2a2b2_h1SymbolCone_conic
  have hv0_raw_an : opModIsAnalytic 0 (h1SymbolCone Vs'_raw) (isoInv_bar pbar opModGen0) :=
    (hModS_loc.2.2.2.1 0 opModGen0 hGen0An).2
  let v0 : OpModSec := opModSecConj (isoInv_bar pbar opModGen0)
  have hv0_an : opModIsAnalytic 0 (h1SymbolCone Vs') v0 := by
    have h1 := (hConjAct Vs'_raw 1 1 0 0 f1ZZero _ hVs'ro one_pos one_pos hv0_raw_an).1
    have hEq : (fun q : H3ModQ => ![star (q 1), star (q 0)]) ⁻¹' Vs'_raw = Vs' := by
      ext u; simp [Vs'_raw, s33b2a2b2_conjAng, s33b2a2b2_vec2_eta]
    rwa [hEq] at h1
  let ks_val : ℂ := star ((O pbar.1 pbar.2).skyFrame 0 (refBar i)
    (s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1))
  let es_val : ℂ := star ((O pbar.1 pbar.2).coneFrame 0)
  let ls_val : ℂ := star ((F.base.rootAtlas.line c_s).frame.line ((pbar, (0 : MPt)), s33b2a2b2_conjAng (χ p q₀_tgt)) 1)
  let lt_val : ℂ := (F.base.rootAtlas.line c_t).frame.line ((p, (0 : MPt)), q₀_tgt) 1
  let c_mul : ℂ := (ks_val * es_val) / ls_val
  have hc_mul_ne : c_mul ≠ 0 :=
    div_ne_zero (mul_ne_zero (star_ne_zero.mpr hFne.2.2.2.2.1) (star_ne_zero.mpr hFne.2.2.2.2.2.1))
      (star_ne_zero.mpr hFne.2.2.2.2.2.2.1)
  let v_scaled : H1SymbolSection (h1SymbolCone Vs') := ⟨opModSmul c_mul v0, s33b2a2b2_opModSmul_analytic c_mul hv0_an⟩
  let I0 : F1ConeCoverIdx := ((false, false), false)
  let zs : F1QuadricPt := (1, Rw.P.angle q₀_tgt 1, Rw.P.angle q₀_tgt 0, Rw.P.angle q₀_tgt 0 * Rw.P.angle q₀_tgt 1)
  let zt : F1QuadricPt := (1, q₀_tgt 1, q₀_tgt 0, q₀_tgt 0 * q₀_tgt 1)
  have hzs_dom : zs ∈ f1SkyConeSlitDom I0 :=
    ⟨⟨fun h => one_ne_zero (congrArg Prod.fst h), by dsimp [zs]; ring⟩, by simp [I0, f1SkyConeSlot, f1SlitPlane, zs]⟩
  have hzt_dom : zt ∈ f1SkyConeSlitDom I0 :=
    ⟨⟨fun h => one_ne_zero (congrArg Prod.fst h), by dsimp [zt]; ring⟩, by simp [I0, f1SkyConeSlot, f1SlitPlane, zt]⟩
  have hps_eq : h1RootOpMarkV1 I0 zs = ((Rw.P.angle q₀_tgt 0, Rw.P.angle q₀_tgt 1), 1) := by
    simp [h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord, I0, zs]
  have hpt_eq : h1RootOpMarkV1 I0 zt = ((q₀_tgt 0, q₀_tgt 1), 1) := by
    simp [h1RootOpMarkV1, h1FrameConePointV1, f1SkyConeChartCoord, I0, zt]
  have hps_mem : h1RootOpMarkV1 I0 zs ∈ h1SymbolCone Vs' :=
    ⟨by rw [hps_eq]; simpa [s33b2a2b2_vec2_eta] using hqsVs'1, by rw [hps_eq]; exact one_ne_zero⟩
  have hpt_mem : h1RootOpMarkV1 I0 zt ∈ h1SymbolCone Vt' :=
    ⟨by rw [hpt_eq]; simpa [s33b2a2b2_vec2_eta] using hq0Vt'1, by rw [hpt_eq]; exact one_ne_zero⟩
  obtain ⟨hf_sc, _, hSlitEq⟩ := hSlitComp.2 q₀_tgt hq0Rw Vs' Vt' hVs'o' hVs'Sub hVt'o' hVt'Sub hMapF' hMapB'
    Us Ut hLs' hLt' I0 I0 zs zt hzs_dom hzt_dom (by rw [hps_eq]) (by rw [hpt_eq]) hps_mem hpt_mem v_scaled
  have hSourceVal : h1GermAngularReadV1 (h4SingleRootSliceLineV1 Cbar_p Rw.source_base Rw.source_index)
      0 (Set.mem_singleton _) (h1RootOpMarkV1 I0 zs) ⟨(hVs'Sub hps_mem.1).2, hps_mem.2⟩
      (Quot.mk _ ⟨Us, h1SymbolCone Vs', hLs', hps_mem, v_scaled⟩) = ks_val * es_val := by
    have hReadEq := s33b2a2b2_single_read_eq Cbar_p Rw.source_base Rw.source_index
      (h1RootOpMarkV1 I0 zs) ⟨(hVs'Sub hps_mem.1).2, hps_mem.2⟩ Us (h1SymbolCone Vs') hLs' hps_mem v_scaled
    rw [hReadEq, hCbarAng Rw.s 0 Rw.source_base (h1RootOpMarkV1 I0 zs) ⟨(hVs'Sub hps_mem.1).2, hps_mem.2⟩
      ⟨Us, h1SymbolCone Vs', Rw.source_index.symm ▸ hLs', hps_mem, v_scaled⟩
      (fun pt hpt => ⟨(hVs'Sub hpt.1).2, hpt.2⟩)]
    obtain ⟨hKbar_idx, hKbar_X, hKbar_V, hKbar_std, hKbar_line, _⟩ := hKepBar
    have hSameIdxS : K_epBar.atlas.index (oldBar_p Rw.s) = K_epBar.atlas.index c_s := by
      rw [hKbar_idx, hKbar_idx, (hOldBarP Rw.s).1, Rw.source_index, hRwi, hc_s_idx]
    have hVlocS_sub1 : Vs'_raw ⊆ K_epBar.atlas.V (oldBar_p Rw.s) := fun u hu => by
      have h1 : s33b2a2b2_conjAng u ∈ Cbar_p.V Rw.s := (hVs'Sub hu).2
      have h2 := (hOldBarP Rw.s).2.2 h1
      have hEq : ![star (s33b2a2b2_conjAng u 1), star (s33b2a2b2_conjAng u 0)] = u := s33b2a2b2_conjAng_invol u
      exact hEq ▸ h2
    have hVlocS_sub2 : Vs'_raw ⊆ K_epBar.atlas.V c_s := fun u hu => by
      rw [hKbar_V]; exact (by simpa [Vs'_raw, s33b2a2b2_conjAng_invol] using hu.1.2)
    have hOpConjSc : opModSecConj v_scaled.val = opModSmul (star c_mul) (isoInv_bar pbar opModGen0) := by
      funext d q t; simp [v_scaled, v0, opModSecConj, opModSmul, conjAngular]
    have hAngGlueS := s33b2a2b2_same_index_angular hOpbar K_epBar.atlas (oldBar_p Rw.s) c_s hSameIdxS
      ((hKbar_X _ 0).mpr (hOldBarP Rw.s).2.1) ((hKbar_X _ 0).mpr hp.1.2) hVs'ro
      (show s33b2a2b2_conjAng (χ p q₀_tgt) ∈ Vs'_raw by
        simpa [Vs'_raw, s33b2a2b2_conjAng_invol, ← hAngEq] using hqsVs'1)
      hVlocS_sub1 hVlocS_sub2 (s33b2a2b2_opModSmul_analytic (star c_mul) hv0_raw_an)
    have hAngPtS : ![star ((h1ProjectiveAngleV1 (h1RootOpMarkV1 I0 zs)) 1),
        star ((h1ProjectiveAngleV1 (h1RootOpMarkV1 I0 zs)) 0)] = s33b2a2b2_conjAng (χ p q₀_tgt) := by
      rw [hps_eq, hAngEq]; ext l; fin_cases l <;> rfl
    have hConjPtS : conjAngular (h1RootOpMarkV1 I0 zs).1 =
        (s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1) := by
      rw [hps_eq, hAngEq]; rfl
    have hStar1 : star (h1RootOpMarkV1 I0 zs).2 = 1 := by rw [hps_eq]; simp
    rw [hAngPtS, hConjPtS, hStar1, hOpConjSc, hAngGlueS, hKbar_line, hKbar_std]
    have hMatchS := hMatchS0 Vs'_raw hVs'ro (fun u hu => hu.1.1.2)
      (fun u hu => by rw [← hKbar_V]; exact hVlocS_sub2 hu)
      (opModSmul (star c_mul) opModGen0) (s33b2a2b2_opModSmul_analytic (star c_mul) hGen0An)
      ((s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1), 1)
      ⟨by simpa [s33b2a2b2_vec2_eta, Vs'_raw, s33b2a2b2_conjAng_invol, ← hAngEq] using hqsVs'1, one_ne_zero⟩
    have hSmInv := (hModS_loc.2.2.1 0 (star c_mul) opModGen0 hGen0An).2
    have hStdCong : opModPrincipal 0 (F.base.rootAtlas.standard c_s (pbar, (0 : MPt))
          (opModSmul (star c_mul) (isoInv_bar pbar opModGen0)))
          (s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1) 1 =
        opModPrincipal 0 (F.base.rootAtlas.standard c_s (pbar, (0 : MPt))
          (isoInv_bar pbar (opModSmul (star c_mul) opModGen0)))
          (s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1) 1 := by
      obtain ⟨Us_c, hLs_c0⟩ := F.base.rootAtlas.lift c_s (pbar, (0 : MPt)) hp.1.2
      have hLs_c : OpModDomLiftsInto (O pbar.1 pbar.2) 0 (F.base.rootAtlas.index c_s) Us_c (h1SymbolCone Vs'_raw) :=
        ⟨hLs_c0.1, hLs_c0.2.1, hLs_c0.2.2.1, s33b2a2b2_h1SymbolCone_open hVs'ro, s33b2a2b2_h1SymbolCone_conic,
         fun _ hpt => hLs_c0.2.2.2.2.2.1 ⟨by rw [← hKbar_V]; exact hVlocS_sub2 hpt.1, hpt.2⟩,
         fun pt hpt => hLs_c0.2.2.2.2.2.2 pt ⟨by rw [← hKbar_V]; exact hVlocS_sub2 hpt.1, hpt.2⟩⟩
      let pt_s_raw : (ℂ × ℂ) × ℂ := ((s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1), 1)
      have hpt_s_mem : pt_s_raw ∈ h1SymbolCone Vs'_raw :=
        ⟨by simpa [pt_s_raw, s33b2a2b2_vec2_eta, Vs'_raw, s33b2a2b2_conjAng_invol, ← hAngEq] using hqsVs'1, one_ne_zero⟩
      have hQeq : (Quot.mk _ ⟨Us_c, h1SymbolCone Vs'_raw, hLs_c, hpt_s_mem,
            ⟨opModSmul (star c_mul) (isoInv_bar pbar opModGen0), s33b2a2b2_opModSmul_analytic _ hv0_raw_an⟩⟩ :
          H1RootGermV1 (O pbar.1 pbar.2) 0 (F.base.rootAtlas.index c_s) pt_s_raw) =
          Quot.mk _ ⟨Us_c, h1SymbolCone Vs'_raw, hLs_c, hpt_s_mem,
            ⟨isoInv_bar pbar (opModSmul (star c_mul) opModGen0),
              (hModS_loc.2.2.2.1 0 _ (s33b2a2b2_opModSmul_analytic _ hGen0An)).2⟩⟩ :=
        Quot.sound ⟨Us_c, h1SymbolCone Vs'_raw, hLs_c, hpt_s_mem, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
          _, _, fun _ _ _ => rfl, fun _ _ _ => rfl,
          Quot.sound (H1SymbolFiberRel.agree fun k pt hpt => (hSmInv k pt hpt).symm)⟩
      have hpt_s_cs : pt_s_raw ∈ h1SymbolCone (F.base.rootAtlas.V c_s) :=
        ⟨by rw [← hKbar_V]; exact hVlocS_sub2 hpt_s_mem.1, one_ne_zero⟩
      have hR1 := (F.base.rootAtlas.line c_s).model_reads (pbar, (0 : MPt)) hp.1.2 pt_s_raw hpt_s_cs
        ⟨Us_c, h1SymbolCone Vs'_raw, hLs_c, hpt_s_mem,
          ⟨opModSmul (star c_mul) (isoInv_bar pbar opModGen0), s33b2a2b2_opModSmul_analytic _ hv0_raw_an⟩⟩
        (fun pt hpt => ⟨by rw [← hKbar_V]; exact hVlocS_sub2 hpt.1, hpt.2⟩)
      have hR2 := (F.base.rootAtlas.line c_s).model_reads (pbar, (0 : MPt)) hp.1.2 pt_s_raw hpt_s_cs
        ⟨Us_c, h1SymbolCone Vs'_raw, hLs_c, hpt_s_mem,
          ⟨isoInv_bar pbar (opModSmul (star c_mul) opModGen0),
            (hModS_loc.2.2.2.1 0 _ (s33b2a2b2_opModSmul_analytic _ hGen0An)).2⟩⟩
        (fun pt hpt => ⟨by rw [← hKbar_V]; exact hVlocS_sub2 hpt.1, hpt.2⟩)
      calc opModPrincipal 0 (F.base.rootAtlas.standard c_s (pbar, (0 : MPt))
              (opModSmul (star c_mul) (isoInv_bar pbar opModGen0))) pt_s_raw.1 pt_s_raw.2
          = (F.base.rootAtlas.line c_s).model (pbar, (0 : MPt)) hp.1.2 pt_s_raw hpt_s_cs
              (Quot.mk _ ⟨Us_c, h1SymbolCone Vs'_raw, hLs_c, hpt_s_mem,
                ⟨opModSmul (star c_mul) (isoInv_bar pbar opModGen0), s33b2a2b2_opModSmul_analytic _ hv0_raw_an⟩⟩) := hR1.symm
        _ = (F.base.rootAtlas.line c_s).model (pbar, (0 : MPt)) hp.1.2 pt_s_raw hpt_s_cs
              (Quot.mk _ ⟨Us_c, h1SymbolCone Vs'_raw, hLs_c, hpt_s_mem,
                ⟨isoInv_bar pbar (opModSmul (star c_mul) opModGen0),
                  (hModS_loc.2.2.2.1 0 _ (s33b2a2b2_opModSmul_analytic _ hGen0An)).2⟩⟩) := congrArg _ hQeq
        _ = _ := hR2
    rw [hStdCong, hMatchS]
    have hGenVal : opModPrincipal 0 (opModSmul (star c_mul) opModGen0)
        (s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1) 1 = star c_mul := by
      simp [opModPrincipal, opModSmul, opModGen0]
    rw [hGenVal, star_mul', star_star]
    dsimp only [c_mul, ls_val]
    rw [mul_comm, div_mul_cancel₀ _ (star_ne_zero.mpr hFne.2.2.2.2.2.2.1)]
  have hKsEq : (Rbar p).skyFrame 0 Rw.P.i (h1RootOpMarkV1 I0 zs).1 = ks_val := by
    rw [hRwi, hps_eq, hAngEq]
    have hRefS := (hRefBar.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).2.2.2 i
      (s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1)
    simp only [s33b2a2b2_conjAng, Matrix.cons_val_zero, Matrix.cons_val_one] at hRefS
    simp only [Rbar, conjOpTuple, s33b2a2b2_sigma_zero, conjAngular, s33b2a2b2_conjAng, ks_val, pbar,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact congrArg star hRefS
  have hEsEq : (Rbar p).coneFrame 0 = es_val := by
    have hRefC : (R_bar pbar).coneFrame 0 = (O pbar.1 pbar.2).coneFrame 0 :=
      congrFun hRefBar.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0
    simp only [Rbar, conjOpTuple, s33b2a2b2_sigma_zero, es_val, pbar]
    exact congrArg star hRefC
  have hKtEq : (R p).skyFrame ((J_rev p).base 0) Rw.P.j (h1RootOpMarkV1 I0 zt).1 =
      (O p.1 p.2).skyFrame 0 (ref j) (q₀_tgt 0, q₀_tgt 1) := by
    rw [hJBase0, hRwj, hpt_eq]
    exact (hRef.2.2.2.2.2.2.2.2.2.2.2.1.self_of_nhds).2.2.2 j (q₀_tgt 0, q₀_tgt 1)
  have hEtEq : (R p).coneFrame ((J_rev p).base 0) = (O p.1 p.2).coneFrame 0 := by
    rw [hJBase0]; exact congrFun hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0
  have hTgtSlit := hSlitEq (by
    dsimp only [Rbar] at hKsEq hEsEq
    simp only [h1GermSlitReadV1, hSourceVal, hKsEq, hEsEq])
  have hTgtAngVal : h1GermAngularReadV1 (h4SingleRootSliceLineV1 C_p Rw.target_base Rw.target_index)
      ((J_rev p).base 0) (Set.mem_singleton _) (h1RootOpMarkV1 I0 zt) ⟨Rw.in_target (hVt'Sub hpt_mem.1), hpt_mem.2⟩
      (Quot.mk _ ⟨Ut, h1SymbolCone Vt', hLt', hpt_mem, ⟨comp.FMod Rw.P.i Rw.P.j v_scaled.val, hf_sc⟩⟩) =
      lt_val * (c_mul * opModPrincipal 0 (B p opModGen0) (q₀_tgt 0, q₀_tgt 1) 1) := by
    have hReadEq := s33b2a2b2_single_read_eq C_p Rw.target_base Rw.target_index
      (h1RootOpMarkV1 I0 zt) ⟨Rw.in_target (hVt'Sub hpt_mem.1), hpt_mem.2⟩ Ut (h1SymbolCone Vt') hLt' hpt_mem
      ⟨comp.FMod Rw.P.i Rw.P.j v_scaled.val, hf_sc⟩
    rw [hReadEq]
    obtain ⟨hs0, hp0_c, e_same, he_read, he_fwd, _⟩ :=
      hSameOld.2.2.2.2 Rw.t ((J_rev p).base 0) Rw.target_base (h1RootOpMarkV1 I0 zt) ⟨Rw.in_target (hVt'Sub hpt_mem.1), hpt_mem.2⟩
    rw [he_read]
    obtain ⟨L_old, hL_old⟩ := he_fwd ⟨Ut, h1SymbolCone Vt', Rw.target_index.symm ▸ hLt', hpt_mem, ⟨comp.FMod Rw.P.i Rw.P.j v_scaled.val, hf_sc⟩⟩
    rw [hL_old]
    have hVlocT_sub1 : Vt' ⊆ K_ep.atlas.V (old_p Rw.t) :=
      fun q hq => (hSameOld.1 Rw.t).2 (Rw.in_target (hVt'Sub hq))
    obtain ⟨hKep_idx, hKep_X, hKep_V, hKep_std, hKep_line, _⟩ := hKep
    have hVlocT_sub2 : Vt' ⊆ K_ep.atlas.V c_t := fun q hq => by rw [hKep_V]; exact hq.1.2
    have hReadK := (K_ep.atlas.line (old_p Rw.t)).model_reads 0 hs0 (h1RootOpMarkV1 I0 zt) hp0_c
      ⟨Ut, h1SymbolCone Vt', L_old, hpt_mem, ⟨comp.FMod Rw.P.i Rw.P.j v_scaled.val, hf_sc⟩⟩
      (fun pt hpt => ⟨hVlocT_sub1 hpt.1, hpt.2⟩)
    simp only [h1GermAngularReadV1]
    rw [hReadK]
    change ((K_ep.atlas.line (old_p Rw.t)).frame.line (0, h1ProjectiveAngleV1 (h1RootOpMarkV1 I0 zt)))
      (opModPrincipal 0 (K_ep.atlas.standard (old_p Rw.t) 0 (comp.FMod Rw.P.i Rw.P.j v_scaled.val))
        (h1RootOpMarkV1 I0 zt).1 (h1RootOpMarkV1 I0 zt).2) = _
    have hAngPtT : h1ProjectiveAngleV1 (h1RootOpMarkV1 I0 zt) = q₀_tgt := by
      rw [hpt_eq]; ext l; fin_cases l <;> rfl
    rw [hAngPtT, hpt_eq]
    have hLinT : (K_ep.atlas.line (old_p Rw.t)).frame.line (0, q₀_tgt)
          (opModPrincipal 0 (K_ep.atlas.standard (old_p Rw.t) 0 (comp.FMod Rw.P.i Rw.P.j v_scaled.val)) (q₀_tgt 0, q₀_tgt 1) 1) =
        (K_ep.atlas.line (old_p Rw.t)).frame.line (0, q₀_tgt) 1 *
          opModPrincipal 0 (K_ep.atlas.standard (old_p Rw.t) 0 (comp.FMod Rw.P.i Rw.P.j v_scaled.val)) (q₀_tgt 0, q₀_tgt 1) 1 := by
      let c_p : ℂ := opModPrincipal 0 (K_ep.atlas.standard (old_p Rw.t) 0 (comp.FMod Rw.P.i Rw.P.j v_scaled.val)) (q₀_tgt 0, q₀_tgt 1) 1
      have h1 := ((K_ep.atlas.line (old_p Rw.t)).frame.line (0, q₀_tgt)).map_smul c_p (1 : ℂ)
      change (K_ep.atlas.line (old_p Rw.t)).frame.line (0, q₀_tgt) c_p =
        (K_ep.atlas.line (old_p Rw.t)).frame.line (0, q₀_tgt) 1 * c_p
      rw [mul_comm, ← smul_eq_mul, ← h1, smul_eq_mul, mul_one]
    rw [hLinT]
    have hSameIdxT : K_ep.atlas.index (old_p Rw.t) = K_ep.atlas.index c_t := by
      rw [hKep_idx, hKep_idx, (hOldP Rw.t).1, Rw.target_index, hRwj, hc_t_idx]
    have hSameAngT := s33b2a2b2_same_index_angular hOp K_ep.atlas (old_p Rw.t) c_t hSameIdxT hs0
      ((hKep_X _ 0).mpr hp.1.1.2) hVt'o' hq0Vt'1 hVlocT_sub1 hVlocT_sub2 hf_sc
    rw [hSameAngT, hKep_line, hKep_std]
    have hMatchT := hMatchT0 Vt' hVt'o' (fun q hq => hq.1.1.2)
      (fun q hq => hq.1.2) (comp.FMod Rw.P.i Rw.P.j v_scaled.val) hf_sc
      ((q₀_tgt 0, q₀_tgt 1), 1) ⟨by simpa [s33b2a2b2_vec2_eta] using hq0Vt'1, one_ne_zero⟩
    rw [← hMatchT, hRwi, hRwj, hCompFMod]
    have hPairLoc : OpCompModPair (Rbar p) (R p) (J_rev p) i j (h1SymbolCone Vs') (h1SymbolCone Vt') := by
      refine ⟨s33b2a2b2_h1SymbolCone_open hVs'o', s33b2a2b2_h1SymbolCone_conic,
        fun pt hpt => hConeSSub ⟨hpt.1.1.1.2, hpt.2⟩,
        s33b2a2b2_h1SymbolCone_open hVt'o', s33b2a2b2_h1SymbolCone_conic,
        fun pt hpt => hConeTSub ⟨hpt.1.1.1.2, hpt.2⟩,
        fun pt' hpt' => ?_⟩
      refine ⟨(Rw.P.angle ![pt'.1.1, pt'.1.2] 0, Rw.P.angle ![pt'.1.1, pt'.1.2] 1),
        ⟨by simpa [s33b2a2b2_vec2_eta] using hMapF' hpt'.1, hpt'.2⟩, ?_⟩
      have hA := (Rw.P.spec.2.2.2.2.2.2.2.1 ![pt'.1.1, pt'.1.2] (Rw.in_parent (hVt'Sub hpt'.1))).2.2
      rwa [hRwi, hRwj] at hA
    have hJLinLoc := hjModLin _ _ hPairLoc
    have hModT_loc := hStT.2.2.2.2.2.2.2.2.2.2.2.2 Vt' hVt'o' (fun q hq => hq.1.1.2)
    have hWtEq : {pt ∈ (R p).modDom 0 j | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vt'} = h1SymbolCone Vt' := by
      ext pt; constructor
      · rintro ⟨hM, hV⟩
        obtain ⟨WR, hWR, _, hMR, _⟩ := hRp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact ⟨hV, (((hMR 0 (mem_of_mem_nhds hWR)).1 j).2 pt hM).1⟩
      · rintro ⟨hV, hNz⟩
        exact ⟨by simpa using hStT.2.2.2.2.2.1 ![pt.1.1, pt.1.2] hV.1.1.2 pt.2 hNz, hV⟩
    rw [hWtEq] at hModT_loc
    have hJSm := hJLinLoc.1 0 c_mul v0 hv0_an
    have hIsoC := (hModT_loc.1 0 _ _ (hJLinLoc.2 0 _ (s33b2a2b2_opModSmul_analytic c_mul hv0_an))
      (s33b2a2b2_opModSmul_analytic c_mul (hJLinLoc.2 0 v0 hv0_an)) hJSm).1
    have hIsoSm := (hModT_loc.2.2.1 0 c_mul _ (hJLinLoc.2 0 v0 hv0_an)).1
    have hPtT0 : ((q₀_tgt 0, q₀_tgt 1), (1 : ℂ)) ∈ h1SymbolCone Vt' :=
      ⟨by simpa [s33b2a2b2_vec2_eta] using hq0Vt'1, one_ne_zero⟩
    have hBEq : iso p (jMod p i v0) 0 (q₀_tgt 0, q₀_tgt 1) 1 = B p opModGen0 0 (q₀_tgt 0, q₀_tgt 1) 1 := by
      simp [B, v0, pbar, s33b2a2b2_opModSecConj_gen0]
    change lt_val * (iso p (jMod p i (opModSmul c_mul v0)) 0 (q₀_tgt 0, q₀_tgt 1) 1) = _
    rw [hIsoC 0 _ hPtT0, hIsoSm 0 _ hPtT0]
    simp only [opModSmul, opModPrincipal, hBEq]
  have hCalDom : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false, false), false) :=
    ⟨⟨fun h => one_ne_zero (congrArg Prod.fst h), by simp [f1CalibratedConePt]⟩,
      by simp [f1SkyConeSlot, f1SlitPlane, f1CalibratedConePt]⟩
  have hνt_ne : h1ProjectiveFlatReadV1 (C_p.flat ((J_rev p).base 0)) I0 zt ≠ 0 :=
    div_ne_zero
      ((C_p.flat_iso ((J_rev p).base 0) ⟨Rw.t, Rw.target_base⟩).2.1 I0 zt hzt_dom)
      ((C_p.flat_iso ((J_rev p).base 0) ⟨Rw.t, Rw.target_base⟩).2.1 ((false, false), false) f1CalibratedConePt hCalDom)
  dsimp only [Rbar, J_rev] at hKtEq hEtEq hνt_ne
  simp only [h1GermSlitReadV1] at hTgtSlit
  rw [hTgtAngVal, hKtEq, hEtEq] at hTgtSlit
  have hCancel := mul_right_cancel₀ hνt_ne hTgtSlit
  have hUnitId : (J_rev p).unit Rw.P.i Rw.P.j
      (atlasCoord (Rbar p).phiY ((Rbar p).Q 0 ((Rbar p).modPatch Rw.P.i).1 ((Rbar p).modPatch Rw.P.i).2
        (h1RootOpMarkV1 I0 zs).1) Rw.P.i) =
      (Φ_J p (phi_st p pt0_t)).2 0 / (phi_st p pt0_t).2 0 := by
    rw [hRwi, hRwj, hps_eq, hAngEq]
    exact (eq_div_iff hFne.1).mpr hUnitEq.symm
  dsimp only [Rbar, J_rev] at hUnitId
  rw [hUnitId] at hCancel
  have hLtMulNe : lt_val * c_mul ≠ 0 := mul_ne_zero hFne.2.2.2.2.2.2.2 hc_mul_ne
  have hFinal : opModPrincipal 0 (B p opModGen0) (q₀_tgt 0, q₀_tgt 1) 1 =
      (((Φ_J p (phi_st p pt0_t)).2 0 / (phi_st p pt0_t).2 0)⁻¹ *
        ((O p.1 p.2).skyFrame 0 (ref j) (q₀_tgt 0, q₀_tgt 1) * (O p.1 p.2).coneFrame 0)) / (lt_val * c_mul) := by
    apply (eq_div_iff hLtMulNe).mpr
    calc opModPrincipal 0 (B p opModGen0) (q₀_tgt 0, q₀_tgt 1) 1 * (lt_val * c_mul)
        = lt_val * (c_mul * opModPrincipal 0 (B p opModGen0) (q₀_tgt 0, q₀_tgt 1) 1) := by ring
      _ = _ := hCancel
  rw [hFinal]
  dsimp only [mark, c_mul, ks_val, es_val, ls_val, lt_val, pbar]
  have h1 : (F.base.rootAtlas.line c_t).frame.line ((p, (0 : MPt)), q₀_tgt) 1 ≠ 0 := hFne.2.2.2.2.2.2.2
  have h2 : star ((F.base.rootAtlas.line c_s).frame.line ((h4ConjParamV1 p, (0 : MPt)), s33b2a2b2_conjAng (χ p q₀_tgt)) 1) ≠ 0 :=
    star_ne_zero.mpr hFne.2.2.2.2.2.2.1
  have h3 : star ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).skyFrame 0 (refBar i)
      (s33b2a2b2_conjAng (χ p q₀_tgt) 0, s33b2a2b2_conjAng (χ p q₀_tgt) 1)) *
      star ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).coneFrame 0) ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr hFne.2.2.2.2.1) (star_ne_zero.mpr hFne.2.2.2.2.2.1)
  field_simp [h1, h2, h3]

end ProjectiveTwistorEinsteinGerms.Cards

end
