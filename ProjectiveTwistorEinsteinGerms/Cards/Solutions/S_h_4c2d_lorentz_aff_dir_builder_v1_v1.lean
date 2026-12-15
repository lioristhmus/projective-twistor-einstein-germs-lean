module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_aff_dir_builder_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_aff_near_match_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_aff_pt_compare_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_compact_parameter_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

/-!
# Proof of S3.1b2b1a: One-Direction Holomorphic Calibrated-Affine Comparison Family Builder
(`S_h_4c2d_lorentz_aff_dir_builder_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Conjugation, Atlas, `p81ContactForm`, and Schwarz-Reflection Micro-Helpers -/

private lemma s31b2b1a_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext i; simp [conjVec]

private lemma s31b2b1a_conjVec_add {n : ℕ} (u v : Fin n → ℂ) :
    conjVec (u + v) = conjVec u + conjVec v := by
  funext i; simp [conjVec]

private lemma s31b2b1a_conjVec_smul {n : ℕ} (c : ℂ) (u : Fin n → ℂ) :
    conjVec (c • u) = star c • conjVec u := by
  funext i; simp [conjVec]

private lemma s31b2b1a_conjVec_norm {n : ℕ} (u : Fin n → ℂ) : ‖conjVec u‖ = ‖u‖ := by
  simp only [Pi.norm_def, conjVec, nnnorm_star]

private lemma s31b2b1a_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s31b2b1a_conjVec_invol p.1) (star_star p.2)

private lemma s31b2b1a_conjParam_add {k : ℕ} (p q : H1PassiveParameterV1 k) :
    h4ConjParamV1 (p + q) = h4ConjParamV1 p + h4ConjParamV1 q :=
  Prod.ext (s31b2b1a_conjVec_add p.1 q.1) (star_add p.2 q.2)

private lemma s31b2b1a_conjParam_smul {k : ℕ} (a : ℂ) (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (a • p) = star a • h4ConjParamV1 p :=
  Prod.ext (s31b2b1a_conjVec_smul a p.1) (by simp [h4ConjParamV1, smul_eq_mul])

private lemma s31b2b1a_conjParam_norm {k : ℕ} (p : H1PassiveParameterV1 k) :
    ‖h4ConjParamV1 p‖ = ‖p‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [h4ConjParamV1, s31b2b1a_conjVec_norm, norm_star]

private lemma s31b2b1a_conjParam_cont {k : ℕ} : Continuous (@h4ConjParamV1 k) :=
  (continuous_pi fun i => continuous_star.comp ((continuous_apply i).comp continuous_fst)).prodMk
    (continuous_star.comp continuous_snd)

private lemma s31b2b1a_sigma_norm (x : Point) : ‖LorentzWavePair.sigma x‖ = ‖x‖ := by
  simp only [Pi.norm_def]; congr 1
  refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.sup_le fun a _ => ?_)
  · simpa [LorentzWavePair.sigma, nnnorm_star] using
      Finset.le_sup (f := fun b : Index => ‖x b‖₊) (Finset.mem_univ a.swap)
  · simpa [LorentzWavePair.sigma, nnnorm_star] using
      Finset.le_sup (f := fun b : Index => ‖LorentzWavePair.sigma x b‖₊) (Finset.mem_univ a.swap)

private lemma s31b2b1a_rayInv_invol (w : Fin 5 → ℂ) :
    h4LorentzRayInvV1 (h4LorentzRayInvV1 w) = w := by
  funext i; fin_cases i <;> simp [h4LorentzRayInvV1]

private lemma s31b2b1a_rayInv_add (u v : Fin 5 → ℂ) :
    h4LorentzRayInvV1 (u + v) = h4LorentzRayInvV1 u + h4LorentzRayInvV1 v := by
  funext i; fin_cases i <;> simp [h4LorentzRayInvV1]

private lemma s31b2b1a_rayInv_smul (a : ℂ) (u : Fin 5 → ℂ) :
    h4LorentzRayInvV1 (a • u) = star a • h4LorentzRayInvV1 u := by
  funext i; fin_cases i <;> simp [h4LorentzRayInvV1]

private lemma s31b2b1a_rayInv_norm (u : Fin 5 → ℂ) : ‖h4LorentzRayInvV1 u‖ = ‖u‖ := by
  simp only [Pi.norm_def]; congr 1
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · fin_cases i
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖u j‖₊) (Finset.mem_univ (1 : Fin 5))
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖u j‖₊) (Finset.mem_univ (0 : Fin 5))
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖u j‖₊) (Finset.mem_univ (2 : Fin 5))
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖u j‖₊) (Finset.mem_univ (4 : Fin 5))
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖u j‖₊) (Finset.mem_univ (3 : Fin 5))
  · fin_cases i
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖h4LorentzRayInvV1 u j‖₊) (Finset.mem_univ (1 : Fin 5))
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖h4LorentzRayInvV1 u j‖₊) (Finset.mem_univ (0 : Fin 5))
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖h4LorentzRayInvV1 u j‖₊) (Finset.mem_univ (2 : Fin 5))
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖h4LorentzRayInvV1 u j‖₊) (Finset.mem_univ (4 : Fin 5))
    · simpa [h4LorentzRayInvV1, nnnorm_star] using Finset.le_sup (f := fun j : Fin 5 => ‖h4LorentzRayInvV1 u j‖₊) (Finset.mem_univ (3 : Fin 5))

private lemma s31b2b1a_rayInv_cont : Continuous h4LorentzRayInvV1 :=
  continuous_pi fun i => by fin_cases i <;> exact continuous_star.comp (continuous_apply _)

private lemma s31b2b1a_hitBase_rayInv (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c.swap (h4LorentzRayInvV1 w) = LorentzWavePair.sigma (hitBase c w) := by
  funext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    simp [hitBase, h4LorentzRayInvV1, LorentzWavePair.sigma, p1Hat, p1Other]

private lemma s31b2b1a_hitBase_cont (c : Bool × Bool) : Continuous (hitBase c) :=
  continuous_pi fun p => by
    simp only [hitBase]; split_ifs
    exacts [continuous_const, continuous_apply 0, continuous_apply 1, continuous_apply 2]

private lemma s31b2b1a_isOpen_VBox (r R : ℝ) (c : Bool × Bool) :
    IsOpen {w : Fin 5 → ℂ | ‖hitBase c w‖ < r ∧ ‖w 3‖ < R ∧ ‖w 4‖ < R} :=
  (isOpen_lt (continuous_norm.comp (s31b2b1a_hitBase_cont c)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))

private lemma s31b2b1a_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s31b2b1a_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨hm, hc.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s31b2b1a_atlasSame_inChart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) (j : ι) :
    (AtlasInChart O p j ↔ AtlasInChart O q j) ∧
      (AtlasInChart O p j → atlasCoord φ p j = atlasCoord φ q j) := by
  constructor
  · exact ⟨fun hp => (hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 (s31b2b1a_atlasSame_symm hA h).1
        ((s31b2b1a_atlasSame_symm hA h).2.symm ▸ hp)).1,
      fun hq => (hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hq)).1⟩
  · intro hp
    have hq := (hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 (s31b2b1a_atlasSame_symm hA h).1
      ((s31b2b1a_atlasSame_symm hA h).2.symm ▸ hp)).1
    have h3 := hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hq)
    unfold atlasCoord; rw [← h3.2, h.2]

private lemma s31b2b1a_atlasSame_conj {ι : Type} {C : CalibratedAffineTuple ι} {p q : ι × P9Pt} :
    AtlasSame (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi
      (conjAtlasPt p) (conjAtlasPt q) ↔ AtlasSame C.O C.phi p q := by
  simp only [AtlasSame, conjCalibratedAffineTuple, conjAtlasPt, Set.mem_preimage, s31b2b1a_conjVec_invol]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by simpa [s31b2b1a_conjVec_invol] using congrArg conjVec h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, by rw [h2]⟩⟩

private lemma s31b2b1a_atlasInChart_conj {ι : Type} {C : CalibratedAffineTuple ι} {p : ι × P9Pt} {j : ι} :
    AtlasInChart (conjCalibratedAffineTuple C).O (conjAtlasPt p) j ↔ AtlasInChart C.O p j := by
  simp [AtlasInChart, conjCalibratedAffineTuple, conjAtlasPt, s31b2b1a_conjVec_invol]

private lemma s31b2b1a_atlasCoord_conj {ι : Type} {C : CalibratedAffineTuple ι} (p : ι × P9Pt) (j : ι) :
    atlasCoord (conjCalibratedAffineTuple C).phi (conjAtlasPt p) j = conjVec (atlasCoord C.phi p j) := by
  simp [atlasCoord, conjCalibratedAffineTuple, conjAtlasPt, s31b2b1a_conjVec_invol]

private lemma s31b2b1a_p81_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : E → P9Pt} {x : E} (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G x) :
    AnalyticAt ℂ (fun y => p81ContactForm (F y) (G y)) x := by
  have hFp : ∀ i : Fin 5, AnalyticAt ℂ (fun y => F y i) x := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).analyticAt _).comp_of_eq hF rfl
  have hGp : ∀ i : Fin 5, AnalyticAt ℂ (fun y => G y i) x := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).analyticAt _).comp_of_eq hG rfl
  exact ((hGp 0).add ((hFp 2).mul (hGp 1))).add ((hFp 3).mul (hGp 4))

private lemma s31b2b1a_hasFDerivAt_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (cE : E → E) (hcE_add : ∀ x y, cE (x + y) = cE x + cE y)
    (hcE_smul : ∀ (a : ℂ) (x : E), cE (a • x) = star a • cE x)
    (hcE_norm : ∀ x, ‖cE x‖ = ‖x‖) (hcE_inv : ∀ x, cE (cE x) = x)
    (cF : F → F) (hcF_add : ∀ x y, cF (x + y) = cF x + cF y)
    (hcF_smul : ∀ (a : ℂ) (x : F), cF (a • x) = star a • cF x)
    (hcF_norm : ∀ x, ‖cF x‖ = ‖x‖)
    {g : E → F} {x : E} {L : E →L[ℂ] F} (hg : HasFDerivAt g L x) :
    let Lbar : E →L[ℂ] F :=
      { toFun := fun v => cF (L (cE v))
        map_add' := fun u v => by simp [hcE_add, map_add, hcF_add]
        map_smul' := fun a v => by simp [hcE_smul, map_smul, hcF_smul]
        cont := by
          have hcE_sub : ∀ u v, cE (u - v) = cE u - cE v := fun u v => by
            have := hcE_add (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
          have hcF_sub : ∀ u v, cF (u - v) = cF u - cF v := fun u v => by
            have := hcF_add (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
          have hcE_c : Continuous cE := continuous_iff_continuousAt.mpr fun u =>
            Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun v hv => by simpa [dist_eq_norm, ← hcE_sub, hcE_norm] using hv⟩
          have hcF_c : Continuous cF := continuous_iff_continuousAt.mpr fun u =>
            Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun v hv => by simpa [dist_eq_norm, ← hcF_sub, hcF_norm] using hv⟩
          exact hcF_c.comp (L.continuous.comp hcE_c) }
    HasFDerivAt (fun y => cF (g (cE y))) Lbar (cE x) := by
  intro Lbar
  have hcE_sub : ∀ u v, cE (u - v) = cE u - cE v := fun u v => by
    have := hcE_add (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  have hcF_sub : ∀ u v, cF (u - v) = cF u - cF v := fun u v => by
    have := hcF_add (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  have hcE_c : Continuous cE := continuous_iff_continuousAt.mpr fun u =>
    Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun v hv => by simpa [dist_eq_norm, ← hcE_sub, hcE_norm] using hv⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hcE0 : cE 0 = 0 := by simpa using hcE_smul 0 0
  have hComp := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg).comp_tendsto
    (by simpa [hcE0] using hcE_c.continuousAt (x := (0 : E)).tendsto)
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [Asymptotics.isLittleO_iff.mp hComp hε] with h hh
  have hnorm : ‖cF (g (cE (cE x + h))) - cF (g (cE (cE x))) - Lbar h‖ = ‖g (x + cE h) - g x - L (cE h)‖ := by
    change ‖cF (g (cE (cE x + h))) - cF (g (cE (cE x))) - cF (L (cE h))‖ = _
    rw [hcE_add, hcE_inv, ← hcF_sub, ← hcF_sub, hcF_norm]
  rw [hnorm, ← hcE_norm h]; exact hh

private lemma s31b2b1a_schwarz_analyticAt (hOsg : T_holo_osgood)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (c : E → E) (hc_add : ∀ x y, c (x + y) = c x + c y)
    (hc_smul : ∀ (a : ℂ) (x : E), c (a • x) = star a • c x)
    (hc_norm : ∀ x, ‖c x‖ = ‖x‖) (hc_inv : ∀ x, c (c x) = x)
    {g : E → ℂ} {x₀ : E} (hg : AnalyticAt ℂ g (c x₀)) :
    AnalyticAt ℂ (fun x => star (g (c x))) x₀ := by
  have hc_sub : ∀ u v, c (u - v) = c u - c v := fun u v => by
    have := hc_add (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  have han : AnalyticOnNhd ℂ (fun x => star (g (c x))) (Metric.ball x₀ r) :=
    hOsg E (Metric.ball x₀ r) (fun x => star (g (c x))) Metric.isOpen_ball fun x hx => by
      have hcx : dist (c x) (c x₀) < r := by
        rw [dist_eq_norm, ← hc_sub, hc_norm, ← dist_eq_norm]; exact Metric.mem_ball.mp hx
      have hfd := s31b2b1a_hasFDerivAt_conj c hc_add hc_smul hc_norm hc_inv
        star star_add (fun a z => by simp [smul_eq_mul]) norm_star
        (hr hcx).differentiableAt.hasFDerivAt
      rw [hc_inv] at hfd
      exact hfd.differentiableAt.differentiableWithinAt
  exact han x₀ (Metric.mem_ball_self hr_pos)

private lemma s31b2b1a_fderiv_snd_analyticAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E × P9Pt → P9Pt} {p₀ : E} {y₀ : P9Pt} (hF : AnalyticAt ℂ F (p₀, y₀)) (v : P9Pt) :
    AnalyticAt ℂ (fun q : E × P9Pt => fderiv ℂ (fun y' => F (q.1, y')) q.2 v) (p₀, y₀) := by
  have hEv : (fun q : E × P9Pt => fderiv ℂ (fun y' => F (q.1, y')) q.2 v) =ᶠ[𝓝 (p₀, y₀)]
      (fun q : E × P9Pt => fderiv ℂ F q ((0 : E), v)) := by
    filter_upwards [hF.eventually_analyticAt] with q hq
    have hc := hq.differentiableAt.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) q.1 q.2)
    rw [show (fun y' : P9Pt => F (q.1, y')) = F ∘ (fun y' => (q.1, y')) from rfl, hc.fderiv]; rfl
  have hAn : AnalyticAt ℂ (fun q : E × P9Pt => fderiv ℂ F q ((0 : E), v)) (p₀, y₀) :=
    ((ContinuousLinearMap.apply ℂ P9Pt ((0 : E), v)).analyticAt (fderiv ℂ F (p₀, y₀))).comp_of_eq hF.fderiv rfl
  exact hAn.congr hEv.symm

private lemma s31b2b1a_conj_an (hOsg : T_holo_osgood) {k : ℕ} {ι : Type}
    (Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι)
    (H_B : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (τH_B : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ)
    (p : H1PassiveParameterV1 k) (c : Bool × Bool) (w : Fin 5 → ℂ)
    (hB : (H_B (h4ConjParamV1 p) c.swap (h4LorentzRayInvV1 w)).2 ∈
        (Cf (h4ConjParamV1 p)).U (H_B (h4ConjParamV1 p) c.swap (h4LorentzRayInvV1 w)).1 ∧
      ∀ j : ι, AtlasInChart (Cf (h4ConjParamV1 p)).O (H_B (h4ConjParamV1 p) c.swap (h4LorentzRayInvV1 w)) j →
        (∀ᶠ q : H1PassiveParameterV1 k × (Fin 5 → ℂ) in 𝓝 (h4ConjParamV1 p, h4LorentzRayInvV1 w),
          AtlasInChart (Cf q.1).O (H_B q.1 c.swap q.2) j) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
          atlasCoord (Cf q.1).phi (H_B q.1 c.swap q.2) j) (h4ConjParamV1 p, h4LorentzRayInvV1 w) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
          τH_B q.1 c.swap q.2 j) (h4ConjParamV1 p, h4LorentzRayInvV1 w) ∧
        ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
          HasFDerivAt (fun w' => atlasCoord (Cf (h4ConjParamV1 p)).phi (H_B (h4ConjParamV1 p) c.swap w') j)
            (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) (h4LorentzRayInvV1 w)) :
    let CfBar := fun q => conjCalibratedAffineTuple (Cf (h4ConjParamV1 q))
    let H_B_c := fun q c' w' => conjAtlasPt (H_B (h4ConjParamV1 q) c'.swap (h4LorentzRayInvV1 w'))
    let τH_B_c := fun q c' w' j => star (τH_B (h4ConjParamV1 q) c'.swap (h4LorentzRayInvV1 w') j)
    (H_B_c p c w).2 ∈ (CfBar p).U (H_B_c p c w).1 ∧
    ∀ j : ι, AtlasInChart (CfBar p).O (H_B_c p c w) j →
      (∀ᶠ q in 𝓝 (p, w), AtlasInChart (CfBar q.1).O (H_B_c q.1 c q.2) j) ∧
      AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
        atlasCoord (CfBar q.1).phi (H_B_c q.1 c q.2) j) (p, w) ∧
      AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH_B_c q.1 c q.2 j) (p, w) ∧
      ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
        HasFDerivAt (fun w' => atlasCoord (CfBar p).phi (H_B_c p c w') j)
          (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w := by
  intro CfBar H_B_c τH_B_c
  refine ⟨by simpa [H_B_c, CfBar, conjCalibratedAffineTuple, conjAtlasSets, conjAtlasPt,
      Set.mem_preimage, s31b2b1a_conjVec_invol] using hB.1, fun j hj => ?_⟩
  obtain ⟨hevB, hcoordB_an, hτB_an, eB, heB⟩ := hB.2 j (s31b2b1a_atlasInChart_conj.mp hj)
  let conjPW : H1PassiveParameterV1 k × (Fin 5 → ℂ) → H1PassiveParameterV1 k × (Fin 5 → ℂ) :=
    fun q => (h4ConjParamV1 q.1, h4LorentzRayInvV1 q.2)
  have hconjPW_add : ∀ x y, conjPW (x + y) = conjPW x + conjPW y := fun x y =>
    Prod.ext (s31b2b1a_conjParam_add x.1 y.1) (s31b2b1a_rayInv_add x.2 y.2)
  have hconjPW_smul : ∀ (a : ℂ) x, conjPW (a • x) = star a • conjPW x := fun a x =>
    Prod.ext (s31b2b1a_conjParam_smul a x.1) (s31b2b1a_rayInv_smul a x.2)
  have hconjPW_norm : ∀ x, ‖conjPW x‖ = ‖x‖ := fun x => by
    have h1 : ‖conjPW x‖ = max ‖h4ConjParamV1 x.1‖ ‖h4LorentzRayInvV1 x.2‖ := Prod.norm_def _
    have h2 : ‖x‖ = max ‖x.1‖ ‖x.2‖ := Prod.norm_def x
    rw [h1, h2, s31b2b1a_conjParam_norm, s31b2b1a_rayInv_norm]
  have hconjPW_inv : ∀ x, conjPW (conjPW x) = x := fun x =>
    Prod.ext (s31b2b1a_conjParam_invol x.1) (s31b2b1a_rayInv_invol x.2)
  have hconjPW_cont : Continuous conjPW :=
    (s31b2b1a_conjParam_cont.comp continuous_fst).prodMk (s31b2b1a_rayInv_cont.comp continuous_snd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hconjPW_cont.continuousAt.tendsto.eventually hevB] with q hq
    exact s31b2b1a_atlasInChart_conj.mpr hq
  · refine AnalyticAt.pi fun r => ?_
    have hg : AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
        atlasCoord (Cf q.1).phi (H_B q.1 c.swap q.2) j r) (conjPW (p, w)) :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) r).analyticAt _).comp_of_eq hcoordB_an rfl
    refine (s31b2b1a_schwarz_analyticAt hOsg conjPW hconjPW_add hconjPW_smul hconjPW_norm hconjPW_inv hg).congr
      (Eventually.of_forall fun q => ?_)
    dsimp only [conjPW, H_B_c, CfBar]; rw [s31b2b1a_atlasCoord_conj]; rfl
  · exact s31b2b1a_schwarz_analyticAt hOsg conjPW hconjPW_add hconjPW_smul hconjPW_norm hconjPW_inv (x₀ := (p, w)) hτB_an
  · have hfd := s31b2b1a_hasFDerivAt_conj h4LorentzRayInvV1 s31b2b1a_rayInv_add s31b2b1a_rayInv_smul
      s31b2b1a_rayInv_norm s31b2b1a_rayInv_invol conjVec s31b2b1a_conjVec_add s31b2b1a_conjVec_smul
      s31b2b1a_conjVec_norm heB
    rw [s31b2b1a_rayInv_invol] at hfd
    have hconjVec_c : Continuous (conjVec (N := 5)) :=
      continuous_pi fun r => continuous_star.comp (continuous_apply r)
    let fwd : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) :=
      { toFun := fun v => conjVec (eB (h4LorentzRayInvV1 v))
        map_add' := fun u v => by simp [s31b2b1a_rayInv_add, map_add, s31b2b1a_conjVec_add]
        map_smul' := fun a v => by simp [s31b2b1a_rayInv_smul, map_smul, s31b2b1a_conjVec_smul]
        cont := hconjVec_c.comp (eB.continuous.comp s31b2b1a_rayInv_cont) }
    let bwd : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ) :=
      { toFun := fun v => h4LorentzRayInvV1 (eB.symm (conjVec v))
        map_add' := fun u v => by simp [s31b2b1a_conjVec_add, map_add, s31b2b1a_rayInv_add]
        map_smul' := fun a v => by simp [s31b2b1a_conjVec_smul, map_smul, s31b2b1a_rayInv_smul]
        cont := s31b2b1a_rayInv_cont.comp (eB.symm.continuous.comp hconjVec_c) }
    let eC : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ) :=
      ContinuousLinearEquiv.equivOfInverse fwd bwd
        (fun v => by change h4LorentzRayInvV1 (eB.symm (conjVec (conjVec (eB (h4LorentzRayInvV1 v))))) = v
                     rw [s31b2b1a_conjVec_invol, ContinuousLinearEquiv.symm_apply_apply, s31b2b1a_rayInv_invol])
        (fun v => by change conjVec (eB (h4LorentzRayInvV1 (h4LorentzRayInvV1 (eB.symm (conjVec v))))) = v
                     rw [s31b2b1a_rayInv_invol, ContinuousLinearEquiv.apply_symm_apply, s31b2b1a_conjVec_invol])
    refine ⟨eC, ?_⟩
    have heq : (fun w' => atlasCoord (CfBar p).phi (H_B_c p c w') j) =
        (fun w' => conjVec (atlasCoord (Cf (h4ConjParamV1 p)).phi (H_B (h4ConjParamV1 p) c.swap (h4LorentzRayInvV1 w')) j)) := by
      funext w'; exact s31b2b1a_atlasCoord_conj _ j
    rw [heq]; exact hfd

private lemma s31b2b1a_local_inv (hInv : T_6_2_compact_parameter_inverse) {k : ℕ}
    (A : H1PassiveParameterV1 k × P9Pt → P9Pt) (p₀ : H1PassiveParameterV1 k) (w₀ : P9Pt)
    (hA : AnalyticAt ℂ A (p₀, w₀))
    (hD : ∃ e : P9Pt ≃L[ℂ] P9Pt, HasFDerivAt (fun w' => A (p₀, w')) (e : P9Pt →L[ℂ] P9Pt) w₀) :
    ∃ (V : Set (H1PassiveParameterV1 k × P9Pt)) (wInv : H1PassiveParameterV1 k × P9Pt → P9Pt),
      IsOpen V ∧ (p₀, A (p₀, w₀)) ∈ V ∧ wInv (p₀, A (p₀, w₀)) = w₀ ∧
      AnalyticAt ℂ wInv (p₀, A (p₀, w₀)) ∧ ∀ q ∈ V, A (q.1, wInv q) = q.2 := by
  obtain ⟨U_i, V_i, wInv, _, hC_U, hV_open, hC_V, _, hU_eq, hV_eq, hwInv_an⟩ :=
    hInv A {(p₀, w₀)} isCompact_singleton (Set.injOn_singleton _ _)
      (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hA)
      (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact hD)
  have hy₀_mem : (p₀, A (p₀, w₀)) ∈ V_i := hC_V ⟨(p₀, w₀), Set.mem_singleton _, rfl⟩
  exact ⟨V_i, wInv, hV_open, hy₀_mem, hU_eq (p₀, w₀) (hC_U (Set.mem_singleton _)), hwInv_an _ hy₀_mem, hV_eq⟩

private lemma s31b2b1a_analyticAt_snd {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E × F → G} {p : E} {y : F} (hf : AnalyticAt ℂ f (p, y)) :
    AnalyticAt ℂ (fun y' => f (p, y')) y :=
  hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

private def s31b2b1a_Vsrc {k : ℕ} {ι : Type} (r_v : ℝ)
    (Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι)
    (H_A : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (p : H1PassiveParameterV1 k) (i : ι) : Set P9Pt :=
  {y | ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
    (‖hitBase c w‖ < r_v ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) ∧
    AtlasInChart (Cf p).O (H_A p c w) i ∧ atlasCoord (Cf p).phi (H_A p c w) i = y}

private def s31b2b1a_Vtgt {k : ℕ} {ι : Type} (r_v : ℝ)
    (CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι)
    (H_B_c : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (p : H1PassiveParameterV1 k) (j : ι) : Set P9Pt :=
  {y' | ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
    (‖hitBase c w‖ < r_v ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4) ∧
    AtlasInChart (CfBar p).O (H_B_c p c w) j ∧ atlasCoord (CfBar p).phi (H_B_c p c w) j = y'}

open Classical in
private def s31b2b1a_f {k : ℕ} {ι : Type} (r_v : ℝ)
    (Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι)
    (H_A H_B_c : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (p : H1PassiveParameterV1 k) (q : ι × P9Pt) : ι × P9Pt :=
  if h : q.2 ∈ s31b2b1a_Vsrc r_v Cf H_A p q.1 then H_B_c p h.choose h.choose_spec.choose else q

open Classical in
private def s31b2b1a_fInv {k : ℕ} {ι : Type} (r_v : ℝ)
    (CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι)
    (H_A H_B_c : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (p : H1PassiveParameterV1 k) (q : ι × P9Pt) : ι × P9Pt :=
  if h : q.2 ∈ s31b2b1a_Vtgt r_v CfBar H_B_c p q.1 then H_A p h.choose h.choose_spec.choose else q

private def s31b2b1a_unit {k : ℕ} {ι : Type} (r_v : ℝ)
    (Cf CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι)
    (H_A H_B_c : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (p : H1PassiveParameterV1 k) (i j : ι) (y : P9Pt) : ℂ :=
  p81ContactForm (atlasCoord (CfBar p).phi (s31b2b1a_f r_v Cf H_A H_B_c p (i, y)) j)
    (fderiv ℂ (fun y' => atlasCoord (CfBar p).phi (s31b2b1a_f r_v Cf H_A H_B_c p (i, y')) j) y (Pi.single 0 (1 : ℂ)))

open Classical in
private def s31b2b1a_shift {k : ℕ} {ι : Type} (r_v : ℝ)
    (Cf CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι)
    (H_A H_B_c : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt)
    (τH_A τH_B_c : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ)
    (p : H1PassiveParameterV1 k) (i j : ι) (y : P9Pt) : ℂ :=
  if h : y ∈ s31b2b1a_Vsrc r_v Cf H_A p i then
    τH_B_c p h.choose h.choose_spec.choose j -
      (s31b2b1a_unit r_v Cf CfBar H_A H_B_c p i j y)⁻¹ * τH_A p h.choose h.choose_spec.choose i
  else 0

/-! ### 2. Main Theorem `S_h_4c2d_lorentz_aff_dir_builder_v1_v1` -/

theorem S_h_4c2d_lorentz_aff_dir_builder_v1_v1
    (hNear : T_h_4c2d_lorentz_aff_near_match_v1)
    (hPtCmp : T_h_4c2d_lorentz_aff_pt_compare_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hInv : T_6_2_compact_parameter_inverse)
    (hOsg : T_holo_osgood) :
    T_h_4c2d_lorentz_aff_dir_builder_v1 := by
  intro k ι _ Ω_cov Ω_m L O r_G ρ_N r_N Tm_N r_e r_v G gN F_N φ_exp ψ_exp γ_N H_A H_B τH_A τH_B
    Cf CfBar Ωbar_m VBig VSmall
    hΩ_open hΩm_open hΩm_sub hΩbar_sub hIndOp hL_conj
    hrG_pos hρN_pos hrN_pos h3rN hrN_lt hre_pos hre_lt h20re hrv_pos hrv_le_re
    hgN_an hφ_an hψ_an _ hPt hHA_pkg hHB_pkg
  classical
  have hpm_bar : ∀ p ∈ Ω_m, h4ConjParamV1 p ∈ Ωbar_m := fun p hp => by
    show h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω_m
    rwa [s31b2b1a_conjParam_invol]
  -- Step 1: Conjugated embedding (H_B_c, τH_B_c) on Ω_m
  let H_B_c : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι × P9Pt :=
    fun p c w => conjAtlasPt (H_B (h4ConjParamV1 p) c.swap (h4LorentzRayInvV1 w))
  let τH_B_c : H1PassiveParameterV1 k → Bool × Bool → (Fin 5 → ℂ) → ι → ℂ :=
    fun p c w j => star (τH_B (h4ConjParamV1 p) c.swap (h4LorentzRayInvV1 w) j)
  have hObj_all : ∀ p ∈ Ω_cov, IsCalibratedAffineObject (L p.1 p.2) (Cf p) :=
    fun p hp => (hIndOp p hp).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hObjBar_all : ∀ p ∈ Ω_m, IsCalibratedAffineObject (L p.1 p.2) (CfBar p) := fun p hp => by
    have h := h57.2.2.2.2.1 (L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) ι (Cf (h4ConjParamV1 p))
      (hObj_all _ (hΩbar_sub (hpm_bar p hp)))
    rwa [hL_conj p hp, star_star] at h
  have hVBig_inv : ∀ (r : ℝ) (c : Bool × Bool) (w : Fin 5 → ℂ),
      w ∈ VBig r c → h4LorentzRayInvV1 w ∈ VBig r c.swap := fun r c w hw =>
    ⟨by rw [s31b2b1a_hitBase_rayInv, s31b2b1a_sigma_norm]; exact hw.1,
     by simpa [h4LorentzRayInvV1] using hw.2.2, by simpa [h4LorentzRayInvV1] using hw.2.1⟩
  have hVSmall_sub_VBig : ∀ c : Bool × Bool, VSmall r_v c ⊆ VBig r_e c := fun c w hw =>
    ⟨lt_of_lt_of_le hw.1 hrv_le_re, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have hHBc_an : ∀ p ∈ Ω_m, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
      (H_B_c p c w).2 ∈ (CfBar p).U (H_B_c p c w).1 ∧
      ∀ j : ι, AtlasInChart (CfBar p).O (H_B_c p c w) j →
        (∀ᶠ q in 𝓝 (p, w), AtlasInChart (CfBar q.1).O (H_B_c q.1 c q.2) j) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
          atlasCoord (CfBar q.1).phi (H_B_c q.1 c q.2) j) (p, w) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH_B_c q.1 c q.2 j) (p, w) ∧
        ∃ e : (Fin 5 → ℂ) ≃L[ℂ] (Fin 5 → ℂ),
          HasFDerivAt (fun w' => atlasCoord (CfBar p).phi (H_B_c p c w') j)
            (e : (Fin 5 → ℂ) →L[ℂ] (Fin 5 → ℂ)) w := fun p hp c w hw =>
    s31b2b1a_conj_an hOsg Cf H_B τH_B p c w
      (hHB_pkg.1 (h4ConjParamV1 p) (hpm_bar p hp) c.swap (h4LorentzRayInvV1 w) (hVBig_inv r_e c w hw))
  have hHBc_tor : ∀ p ∈ Ω_m, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VBig r_e c →
      ∀ j₁ j₂ : ι, AtlasInChart (CfBar p).O (H_B_c p c w) j₁ → AtlasInChart (CfBar p).O (H_B_c p c w) j₂ →
        let y' := atlasCoord (CfBar p).phi (H_B_c p c w) j₁
        τH_B_c p c w j₂ = ((CfBar p).c j₁ j₂ y')⁻¹ * τH_B_c p c w j₁ + (CfBar p).a j₁ j₂ y' := by
    intro p hp c w hw j₁ j₂ hj₁ hj₂
    have h1 := hHB_pkg.2.1 (h4ConjParamV1 p) (hpm_bar p hp) c.swap (h4LorentzRayInvV1 w) (hVBig_inv r_e c w hw)
      j₁ j₂ (s31b2b1a_atlasInChart_conj.mp hj₁) (s31b2b1a_atlasInChart_conj.mp hj₂)
    have h2 := congrArg star h1
    simp only [star_add, star_mul, star_inv₀] at h2
    change star (τH_B (h4ConjParamV1 p) c.swap (h4LorentzRayInvV1 w) j₂) = _
    rw [h2]; dsimp only [CfBar, τH_B_c, H_B_c]
    rw [s31b2b1a_atlasCoord_conj]; dsimp only [conjCalibratedAffineTuple]
    rw [s31b2b1a_conjVec_invol]; ring
  have hSame_iff : ∀ p ∈ Ω_m, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
      w ∈ VBig r_e c → w' ∈ VBig r_e d →
      (AtlasSame (Cf p).O (Cf p).phi (H_A p c w) (H_A p d w') ↔
        AtlasSame (CfBar p).O (CfBar p).phi (H_B_c p c w) (H_B_c p d w')) := by
    intro p hp c d w w' hw hw'
    have hpΩ : p ∈ Ω_cov := hΩm_sub hp; have hpbarΩ : h4ConjParamV1 p ∈ Ω_cov := hΩbar_sub (hpm_bar p hp)
    have hHitA := (hPt p hpΩ).2.2.2.2.2.2.2.2.2.2.1
    have hHitB := (hPt (h4ConjParamV1 p) hpbarΩ).2.2.2.2.2.2.2.2.2.2.1
    rw [hHA_pkg.2.2.1 p hp c d w w' hw hw',
      s31b2b1a_atlasSame_conj (C := Cf (h4ConjParamV1 p)),
      hHB_pkg.2.2.1 (h4ConjParamV1 p) (hpm_bar p hp) c.swap d.swap (h4LorentzRayInvV1 w) (h4LorentzRayInvV1 w')
        (hVBig_inv r_e c w hw) (hVBig_inv r_e d w' hw')]
    exact hNear.1 hρN_pos hrN_pos h3rN hrN_lt
      (fun x hx a b => (hgN_an a b (p, x) ⟨hpΩ, hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
      (fun x hx => (hHitA.2.2.2.2.1 x (mem_ball_zero_iff.mp hx)).2.2)
      (hPt p hpΩ).2.2.2.2.2.2.2.2.2.2.2 hHitA hHitB c d w w'
      (lt_trans hw.1 (by linarith)) (lt_trans hw'.1 (by linarith)) hw.2.1 hw.2.2 hw'.2.1 hw'.2.2
  -- Step 2: Define J_aff on Ω_m and establish well-definedness & joint IFT analyticity
  let Vsrc_p := s31b2b1a_Vsrc r_v Cf H_A
  let Vtgt_p := s31b2b1a_Vtgt r_v CfBar H_B_c
  let f_p := s31b2b1a_f r_v Cf H_A H_B_c
  let fInv_p := s31b2b1a_fInv r_v CfBar H_A H_B_c
  let unit_p := s31b2b1a_unit r_v Cf CfBar H_A H_B_c
  let shift_p := s31b2b1a_shift r_v Cf CfBar H_A H_B_c τH_A τH_B_c
  let J_aff : H1PassiveParameterV1 k → CalibratedAffineHom ι ι := fun p =>
    { base := fun x => conjBaseMap (fun y => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x))
      Vsrc := Vsrc_p p
      Vtgt := Vtgt_p p
      f := f_p p
      fInv := fInv_p p
      unit := unit_p p
      shift := shift_p p }
  have hf_same_HBc : ∀ p ∈ Ω_m, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c →
      ∀ (i : ι) (y : P9Pt), AtlasInChart (Cf p).O (H_A p c w) i → atlasCoord (Cf p).phi (H_A p c w) i = y →
        AtlasSame (CfBar p).O (CfBar p).phi (f_p p (i, y)) (H_B_c p c w) := by
    intro p hp c w hw i y hi hy
    have hmem : y ∈ Vsrc_p p i := ⟨c, w, hw, hi, hy⟩
    have hfeq : f_p p (i, y) = H_B_c p hmem.choose hmem.choose_spec.choose := by
      dsimp only [f_p, s31b2b1a_f]; rw [dite_eq_left_of_eq_true (eq_true hmem)]
    rw [hfeq]; obtain ⟨hw0, hi0, hy0⟩ := hmem.choose_spec.choose_spec
    have hA := (hObj_all p (hΩm_sub hp)).1.1
    exact (hSame_iff p hp _ c _ w (hVSmall_sub_VBig _ hw0) (hVSmall_sub_VBig c hw)).mp
      (s31b2b1a_atlasSame_trans hA (⟨hi0, hy0⟩ : AtlasSame (Cf p).O (Cf p).phi (H_A p _ _) (i, y))
        (s31b2b1a_atlasSame_symm hA (⟨hi, hy⟩ : AtlasSame (Cf p).O (Cf p).phi (H_A p c w) (i, y))))
  have hfInv_same_HA : ∀ p ∈ Ω_m, ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c →
      ∀ (j : ι) (y' : P9Pt), AtlasInChart (CfBar p).O (H_B_c p c w) j → atlasCoord (CfBar p).phi (H_B_c p c w) j = y' →
        AtlasSame (Cf p).O (Cf p).phi (fInv_p p (j, y')) (H_A p c w) := by
    intro p hp c w hw j y' hj hy'
    have hmem : y' ∈ Vtgt_p p j := ⟨c, w, hw, hj, hy'⟩
    have hfeq : fInv_p p (j, y') = H_A p hmem.choose hmem.choose_spec.choose := by
      dsimp only [fInv_p, s31b2b1a_fInv]; rw [dite_eq_left_of_eq_true (eq_true hmem)]
    rw [hfeq]; obtain ⟨hw0, hj0, hy'0⟩ := hmem.choose_spec.choose_spec
    have hAB := (hObjBar_all p hp).1.1
    exact (hSame_iff p hp _ c _ w (hVSmall_sub_VBig _ hw0) (hVSmall_sub_VBig c hw)).mpr
      (s31b2b1a_atlasSame_trans hAB (⟨hj0, hy'0⟩ : AtlasSame (CfBar p).O (CfBar p).phi (H_B_c p _ _) (j, y'))
        (s31b2b1a_atlasSame_symm hAB (⟨hj, hy'⟩ : AtlasSame (CfBar p).O (CfBar p).phi (H_B_c p c w) (j, y'))))
  have hf_respects : ∀ p ∈ Ω_m, ∀ q1 q2 : ι × P9Pt,
      q1.2 ∈ Vsrc_p p q1.1 → q2.2 ∈ Vsrc_p p q2.1 →
      AtlasSame (Cf p).O (Cf p).phi q1 q2 → AtlasSame (CfBar p).O (CfBar p).phi (f_p p q1) (f_p p q2) := by
    intro p hp q1 q2 ⟨c1, w1, hw1, hi1, hy1⟩ ⟨c2, w2, hw2, hi2, hy2⟩ hsame
    have hA := (hObj_all p (hΩm_sub hp)).1.1; have hAB := (hObjBar_all p hp).1.1
    have hA12 := s31b2b1a_atlasSame_trans hA (⟨hi1, hy1⟩ : AtlasSame (Cf p).O (Cf p).phi (H_A p c1 w1) q1)
      (s31b2b1a_atlasSame_trans hA hsame (s31b2b1a_atlasSame_symm hA (⟨hi2, hy2⟩ : AtlasSame (Cf p).O (Cf p).phi (H_A p c2 w2) q2)))
    exact s31b2b1a_atlasSame_trans hAB (hf_same_HBc p hp c1 w1 hw1 q1.1 q1.2 hi1 hy1)
      (s31b2b1a_atlasSame_trans hAB ((hSame_iff p hp c1 c2 w1 w2 (hVSmall_sub_VBig c1 hw1) (hVSmall_sub_VBig c2 hw2)).mp hA12)
        (s31b2b1a_atlasSame_symm hAB (hf_same_HBc p hp c2 w2 hw2 q2.1 q2.2 hi2 hy2)))
  have hfInv_respects : ∀ p ∈ Ω_m, ∀ q1 q2 : ι × P9Pt,
      q1.2 ∈ Vtgt_p p q1.1 → q2.2 ∈ Vtgt_p p q2.1 →
      AtlasSame (CfBar p).O (CfBar p).phi q1 q2 → AtlasSame (Cf p).O (Cf p).phi (fInv_p p q1) (fInv_p p q2) := by
    intro p hp q1 q2 ⟨c1, w1, hw1, hj1, hy1⟩ ⟨c2, w2, hw2, hj2, hy2⟩ hsame
    have hA := (hObj_all p (hΩm_sub hp)).1.1; have hAB := (hObjBar_all p hp).1.1
    have hB12 := s31b2b1a_atlasSame_trans hAB (⟨hj1, hy1⟩ : AtlasSame (CfBar p).O (CfBar p).phi (H_B_c p c1 w1) q1)
      (s31b2b1a_atlasSame_trans hAB hsame (s31b2b1a_atlasSame_symm hAB (⟨hj2, hy2⟩ : AtlasSame (CfBar p).O (CfBar p).phi (H_B_c p c2 w2) q2)))
    exact s31b2b1a_atlasSame_trans hA (hfInv_same_HA p hp c1 w1 hw1 q1.1 q1.2 hj1 hy1)
      (s31b2b1a_atlasSame_trans hA ((hSame_iff p hp c1 c2 w1 w2 (hVSmall_sub_VBig c1 hw1) (hVSmall_sub_VBig c2 hw2)).mpr hB12)
        (s31b2b1a_atlasSame_symm hA (hfInv_same_HA p hp c2 w2 hw2 q2.1 q2.2 hj2 hy2)))
  have hIFT_A : ∀ p₀ ∈ Ω_m, ∀ (c : Bool × Bool) (w₀ : Fin 5 → ℂ), w₀ ∈ VSmall r_v c →
      ∀ i : ι, AtlasInChart (Cf p₀).O (H_A p₀ c w₀) i →
        let y₀ := atlasCoord (Cf p₀).phi (H_A p₀ c w₀) i
        ∃ wInv : H1PassiveParameterV1 k × P9Pt → (Fin 5 → ℂ),
          AnalyticAt ℂ wInv (p₀, y₀) ∧ wInv (p₀, y₀) = w₀ ∧
          (∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, y₀),
            q.1 ∈ Ω_m ∧ wInv q ∈ VSmall r_v c ∧ AtlasInChart (Cf q.1).O (H_A q.1 c (wInv q)) i ∧
            atlasCoord (Cf q.1).phi (H_A q.1 c (wInv q)) i = q.2 ∧ q.2 ∈ Vsrc_p q.1 i) := by
    intro p₀ hp₀ c w₀ hw₀ i hi₀
    obtain ⟨hevA, hcoordA_an, _, eA, heA⟩ := (hHA_pkg.1 p₀ hp₀ c w₀ (hVSmall_sub_VBig c hw₀)).2 i hi₀
    let A : H1PassiveParameterV1 k × P9Pt → P9Pt := fun q => atlasCoord (Cf q.1).phi (H_A q.1 c q.2) i
    obtain ⟨V_i, wInv, hV_open, hy₀_mem, hwInv0, hwInv_at, hV_eq⟩ :=
      s31b2b1a_local_inv hInv A p₀ w₀ hcoordA_an ⟨eA, heA⟩
    have hpair_c : ContinuousAt (fun q : H1PassiveParameterV1 k × P9Pt => (q.1, wInv q)) (p₀, A (p₀, w₀)) :=
      continuous_fst.continuousAt.prodMk hwInv_at.continuousAt
    refine ⟨wInv, hwInv_at, hwInv0, ?_⟩
    filter_upwards [(continuous_fst.continuousAt (x := (p₀, A (p₀, w₀)))).preimage_mem_nhds (hΩm_open.mem_nhds hp₀),
      hV_open.mem_nhds hy₀_mem,
      hwInv_at.continuousAt.preimage_mem_nhds ((s31b2b1a_isOpen_VBox r_v (5 / 4) c).mem_nhds (by rw [hwInv0]; exact hw₀)),
      hpair_c.tendsto.eventually (by rw [hwInv0]; exact hevA)] with q hqΩ hqV hqw hqi
    have hqA : atlasCoord (Cf q.1).phi (H_A q.1 c (wInv q)) i = q.2 := hV_eq q hqV
    exact ⟨hqΩ, hqw, hqi, hqA, ⟨c, wInv q, hqw, hqi, hqA⟩⟩
  have hJoint_f_unit : ∀ p₀ ∈ Ω_m, ∀ (c : Bool × Bool) (w₀ : Fin 5 → ℂ), w₀ ∈ VSmall r_v c →
      ∀ i j : ι, AtlasInChart (Cf p₀).O (H_A p₀ c w₀) i → AtlasInChart (CfBar p₀).O (H_B_c p₀ c w₀) j →
        let y₀ := atlasCoord (Cf p₀).phi (H_A p₀ c w₀) i
        (∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, y₀),
          q.2 ∈ Vsrc_p q.1 i ∧ AtlasInChart (CfBar q.1).O (f_p q.1 (i, q.2)) j) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt =>
          atlasCoord (CfBar q.1).phi (f_p q.1 (i, q.2)) j) (p₀, y₀) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => unit_p q.1 i j q.2) (p₀, y₀) := by
    intro p₀ hp₀ c w₀ hw₀ i j hi₀ hj₀
    set y₀ := atlasCoord (Cf p₀).phi (H_A p₀ c w₀) i
    obtain ⟨wInv, hwInv_an, hwInv0, hev_inv⟩ := hIFT_A p₀ hp₀ c w₀ hw₀ i hi₀
    obtain ⟨hevB, hcoordB_an, _, _, _⟩ := (hHBc_an p₀ hp₀ c w₀ (hVSmall_sub_VBig c hw₀)).2 j hj₀
    have hpair_an : AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (q.1, wInv q)) (p₀, y₀) :=
      analyticAt_fst.prod hwInv_an
    have hev_all : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 (p₀, y₀),
        q.2 ∈ Vsrc_p q.1 i ∧ AtlasInChart (CfBar q.1).O (f_p q.1 (i, q.2)) j ∧
        atlasCoord (CfBar q.1).phi (f_p q.1 (i, q.2)) j = atlasCoord (CfBar q.1).phi (H_B_c q.1 c (wInv q)) j := by
      filter_upwards [hev_inv, hpair_an.continuousAt.tendsto.eventually (by rw [hwInv0]; exact hevB)]
        with q ⟨hqΩ, hqw, hqi, hqA, hqV⟩ hqj
      have hAB := (hObjBar_all q.1 hqΩ).1.1
      have hsame := hf_same_HBc q.1 hqΩ c (wInv q) hqw i q.2 hqi hqA
      have hconv := s31b2b1a_atlasSame_inChart hAB hsame j
      exact ⟨hqV, hconv.1.mpr hqj, hconv.2 (hconv.1.mpr hqj)⟩
    have hf_an : AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt =>
        atlasCoord (CfBar q.1).phi (f_p q.1 (i, q.2)) j) (p₀, y₀) :=
      (hcoordB_an.comp_of_eq hpair_an (Prod.ext rfl hwInv0)).congr (hev_all.mono fun _ h => h.2.2.symm)
    have hu_an : AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => unit_p q.1 i j q.2) (p₀, y₀) :=
      s31b2b1a_p81_analyticAt hf_an (s31b2b1a_fderiv_snd_analyticAt hf_an (Pi.single 0 (1 : ℂ)))
    exact ⟨hev_all.mono fun _ h => ⟨h.1, h.2.1⟩, hf_an, hu_an⟩
  have hIFT_B : ∀ p₀ ∈ Ω_m, ∀ (c : Bool × Bool) (w₀ : Fin 5 → ℂ), w₀ ∈ VSmall r_v c →
      ∀ j : ι, AtlasInChart (CfBar p₀).O (H_B_c p₀ c w₀) j →
        let y'₀ := atlasCoord (CfBar p₀).phi (H_B_c p₀ c w₀) j
        (∀ᶠ y' in 𝓝 y'₀, y' ∈ Vtgt_p p₀ j) ∧
        ∀ i : ι, AtlasInChart (Cf p₀).O (H_A p₀ c w₀) i →
          IsAtlasHolAt (Cf p₀).O (Cf p₀).phi (fun y' => fInv_p p₀ (j, y')) y'₀ i := by
    intro p₀ hp₀ c w₀ hw₀ j hj₀
    obtain ⟨hevB, hcoordB_an, _, eB, heB⟩ := (hHBc_an p₀ hp₀ c w₀ (hVSmall_sub_VBig c hw₀)).2 j hj₀
    let B : H1PassiveParameterV1 k × P9Pt → P9Pt := fun q => atlasCoord (CfBar q.1).phi (H_B_c q.1 c q.2) j
    obtain ⟨V_j, wInv, hV_open, hy'₀_mem, hwInv0, hwInv_at, hV_eq⟩ :=
      s31b2b1a_local_inv hInv B p₀ w₀ hcoordB_an ⟨eB, heB⟩
    have hw_y : AnalyticAt ℂ (fun y' => wInv (p₀, y')) (B (p₀, w₀)) :=
      hwInv_at.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hev_y : ∀ᶠ y' in 𝓝 (B (p₀, w₀)),
        wInv (p₀, y') ∈ VSmall r_v c ∧ AtlasInChart (CfBar p₀).O (H_B_c p₀ c (wInv (p₀, y'))) j ∧
        atlasCoord (CfBar p₀).phi (H_B_c p₀ c (wInv (p₀, y'))) j = y' ∧ y' ∈ Vtgt_p p₀ j := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (hV_open.mem_nhds hy'₀_mem),
        hw_y.continuousAt.preimage_mem_nhds ((s31b2b1a_isOpen_VBox r_v (5 / 4) c).mem_nhds (by rw [hwInv0]; exact hw₀)),
        (continuousAt_const.prodMk hw_y.continuousAt).tendsto.eventually (by rw [hwInv0]; exact hevB)]
        with y' hyV hyw hyj
      have hB_eq : atlasCoord (CfBar p₀).phi (H_B_c p₀ c (wInv (p₀, y'))) j = y' := hV_eq (p₀, y') hyV
      exact ⟨hyw, hyj, hB_eq, ⟨c, wInv (p₀, y'), hyw, hyj, hB_eq⟩⟩
    refine ⟨hev_y.mono fun _ h => h.2.2.2, fun i hi₀ => ?_⟩
    obtain ⟨hevA, hcoordA_an, _, _, _⟩ := (hHA_pkg.1 p₀ hp₀ c w₀ (hVSmall_sub_VBig c hw₀)).2 i hi₀
    have hev_i : ∀ᶠ y' in 𝓝 (B (p₀, w₀)),
        AtlasInChart (Cf p₀).O (fInv_p p₀ (j, y')) i ∧
        atlasCoord (Cf p₀).phi (fInv_p p₀ (j, y')) i = atlasCoord (Cf p₀).phi (H_A p₀ c (wInv (p₀, y'))) i := by
      filter_upwards [hev_y, (continuousAt_const.prodMk hw_y.continuousAt).tendsto.eventually (by rw [hwInv0]; exact hevA)]
        with y' ⟨hyw, hyj, hB_eq, _⟩ hyi
      have hA := (hObj_all p₀ (hΩm_sub hp₀)).1.1
      have hsame := hfInv_same_HA p₀ hp₀ c (wInv (p₀, y')) hyw j y' hyj hB_eq
      have hconv := s31b2b1a_atlasSame_inChart hA hsame i
      exact ⟨hconv.1.mpr hyi, hconv.2 (hconv.1.mpr hyi)⟩
    have hAn : AnalyticAt ℂ (fun y' => atlasCoord (Cf p₀).phi (H_A p₀ c (wInv (p₀, y'))) i) (B (p₀, w₀)) :=
      hcoordA_an.comp_of_eq (analyticAt_const.prod hw_y) (Prod.ext rfl hwInv0)
    exact ⟨hev_i.mono fun _ h => h.1, hAn.differentiableAt.congr_of_eventuallyEq (hev_i.mono fun _ h => h.2)⟩
  -- Step 3: Invoke hNear.2 and hPtCmp pointwise for every p ∈ Ω_m
  have hPt_comp_and_shift : ∀ p ∈ Ω_m,
      IsCalibratedAffineComparison (Cf p) (CfBar p) (J_aff p) ∧
      ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c →
        ∀ i j : ι, AtlasInChart (Cf p).O (H_A p c w) i → AtlasInChart (CfBar p).O (H_B_c p c w) j →
          let y := atlasCoord (Cf p).phi (H_A p c w) i
          shift_p p i j y = τH_B_c p c w j - (unit_p p i j y)⁻¹ * τH_A p c w i := by
    intro p hp
    have hpΩ : p ∈ Ω_cov := hΩm_sub hp; have hpbarΩ : h4ConjParamV1 p ∈ Ω_cov := hΩbar_sub (hpm_bar p hp)
    obtain ⟨r_locA, hrA_pos, hrA_le, hLocA⟩ := hHA_pkg.2.2.2.2.1 p hp
    obtain ⟨r_locB, hrB_pos, hrB_le, hLocB⟩ := hHB_pkg.2.2.2.1 (h4ConjParamV1 p) (hpm_bar p hp)
    let r_loc := min r_locA r_locB
    have hrloc_pos : 0 < r_loc := lt_min hrA_pos hrB_pos
    have hrloc_lt : r_loc < r_N / 200 := lt_of_le_of_lt (le_trans (min_le_left _ _) hrA_le) hre_lt
    have hPA := hPt p hpΩ; have hPB := hPt (h4ConjParamV1 p) hpbarΩ
    obtain ⟨h_pt, r_near, hhpt_comp, hhpt_base, hrnear_pos, _, hhpt_match⟩ :=
      hNear.2 (L p.1 p.2) (O p.1 p.2) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)
        r_G ρ_N r_N Tm_N r_loc
        (fun x => G (p, x)) (fun x => G (h4ConjParamV1 p, x))
        (fun x => gN (p, x)) (fun x => gN (h4ConjParamV1 p, x))
        (fun x => F_N (p, x)) (fun x => F_N (h4ConjParamV1 p, x))
        (fun x => φ_exp (p, x)) (fun y => ψ_exp (p, y))
        (fun x => φ_exp (h4ConjParamV1 p, x)) (fun y => ψ_exp (h4ConjParamV1 p, y))
        (fun x k t => γ_N (p, x, k, t)) (fun x k t => γ_N (h4ConjParamV1 p, x, k, t))
        (H_A p) (H_B (h4ConjParamV1 p)) (τH_A p) (τH_B (h4ConjParamV1 p))
        (hIndOp p hpΩ) (by rw [← hL_conj p hp]; exact hIndOp _ hpbarΩ)
        hrG_pos hρN_pos hrN_pos h3rN hrN_lt hrloc_pos hrloc_lt
        (fun x hx a b => (hgN_an a b (p, x) ⟨hpΩ, hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
        (fun x hx => (hPA.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 x (mem_ball_zero_iff.mp hx)).2.2)
        (fun x hx => (hφ_an (p, x) ⟨hpΩ, hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
        (fun y hy => (hψ_an (p, y) ⟨hpΩ, hy⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
        (fun x hx => (hφ_an (h4ConjParamV1 p, x) ⟨hpbarΩ, hx⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
        (fun y hy => (hψ_an (h4ConjParamV1 p, y) ⟨hpbarΩ, hy⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)
        hPA.1 hPB.1 hPA.2.1 (by rw [← hL_conj p hp]; exact hPB.2.1)
        hPA.2.2.1 hPA.2.2.2.1 hPA.2.2.2.2.1 hPA.2.2.2.2.2.1
        hPB.2.2.1 hPB.2.2.2.1 hPB.2.2.2.2.1 hPB.2.2.2.2.2.1
        hPA.2.2.2.2.2.2.1 hPA.2.2.2.2.2.2.2.1 hPB.2.2.2.2.2.2.1 hPB.2.2.2.2.2.2.2.1
        hPA.2.2.2.2.2.2.2.2.1 hPA.2.2.2.2.2.2.2.2.2.1 hPB.2.2.2.2.2.2.2.2.1 hPB.2.2.2.2.2.2.2.2.2.1
        hPA.2.2.2.2.2.2.2.2.2.2.1 hPB.2.2.2.2.2.2.2.2.2.2.1 hPA.2.2.2.2.2.2.2.2.2.2.2
        (fun c w h1 h2 h3 => hLocA c w ⟨lt_of_lt_of_le h1 (min_le_left _ _), h2, h3⟩)
        (fun c w h1 h2 h3 => hLocB c w ⟨lt_of_lt_of_le h1 (min_le_right _ _), h2, h3⟩)
    have hHBc_cov_pt : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
        w ∈ VSmall r_v c ∧ AtlasSame (CfBar p).O (CfBar p).phi (H_B_c p c w) ((CfBar p).Q 0 ab1 ab2 z) := by
      intro ab1 ab2 z
      obtain ⟨c, w, _, hhb, h3, h4, hsame⟩ := hHB_pkg.2.2.2.2 (h4ConjParamV1 p) (hpm_bar p hp) ab2 ab1 (conjAngular z)
      have hσ0 : LorentzWavePair.sigma (0 : Point) = 0 := by funext a; simp [LorentzWavePair.sigma]
      have hsame_c : AtlasSame (CfBar p).O (CfBar p).phi (H_B_c p c.swap (h4LorentzRayInvV1 w)) ((CfBar p).Q 0 ab1 ab2 z) := by
        have h1 := s31b2b1a_atlasSame_conj (C := Cf (h4ConjParamV1 p)).mpr hsame
        simpa [H_B_c, CfBar, conjCalibratedAffineTuple, Prod.swap_swap, s31b2b1a_rayInv_invol, hσ0] using h1
      exact ⟨c.swap, h4LorentzRayInvV1 w,
        ⟨by rw [s31b2b1a_hitBase_rayInv, hhb, hσ0, norm_zero]; exact hrv_pos,
         by simpa [h4LorentzRayInvV1] using lt_of_le_of_lt h4 (by norm_num),
         by simpa [h4LorentzRayInvV1] using lt_of_le_of_lt h3 (by norm_num)⟩, hsame_c⟩
    have hShift_def_pt : ∀ (i j : ι) (y : P9Pt), y ∈ (J_aff p).Vsrc i →
        ∃ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c ∧
          AtlasInChart (Cf p).O (H_A p c w) i ∧ atlasCoord (Cf p).phi (H_A p c w) i = y ∧
          (J_aff p).shift i j y = τH_B_c p c w j - ((J_aff p).unit i j y)⁻¹ * τH_A p c w i := by
      intro i j y hy
      have hy' : y ∈ s31b2b1a_Vsrc r_v Cf H_A p i := hy
      exact ⟨hy'.choose, hy'.choose_spec.choose, hy'.choose_spec.choose_spec.1,
        hy'.choose_spec.choose_spec.2.1, hy'.choose_spec.choose_spec.2.2,
        by dsimp only [J_aff, shift_p, s31b2b1a_shift]; rw [dite_eq_left_of_eq_true (eq_true hy')]⟩
    have hIFT_A_pt : ∀ (c : Bool × Bool) (w₀ : Fin 5 → ℂ), w₀ ∈ VSmall r_v c →
        ∀ i : ι, AtlasInChart (Cf p).O (H_A p c w₀) i →
          let y₀ := atlasCoord (Cf p).phi (H_A p c w₀) i
          ∃ wInv : P9Pt → (Fin 5 → ℂ), AnalyticAt ℂ wInv y₀ ∧ wInv y₀ = w₀ ∧
            ∀ᶠ y' in 𝓝 y₀, wInv y' ∈ VSmall r_v c ∧ AtlasInChart (Cf p).O (H_A p c (wInv y')) i ∧
              atlasCoord (Cf p).phi (H_A p c (wInv y')) i = y' ∧ y' ∈ (J_aff p).Vsrc i := by
      intro c w₀ hw₀ i hi
      obtain ⟨wInv, hwInv_an, hwInv0, hev⟩ := hIFT_A p hp c w₀ hw₀ i hi
      exact ⟨fun y' => wInv (p, y'), s31b2b1a_analyticAt_snd hwInv_an, hwInv0,
        ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hev).mono fun _ h => h.2⟩
    have hJ_fu_pt : ∀ (c : Bool × Bool) (w₀ : Fin 5 → ℂ), w₀ ∈ VSmall r_v c →
        ∀ i j : ι, AtlasInChart (Cf p).O (H_A p c w₀) i → AtlasInChart (CfBar p).O (H_B_c p c w₀) j →
          let y₀ := atlasCoord (Cf p).phi (H_A p c w₀) i
          (∀ᶠ y' in 𝓝 y₀, y' ∈ (J_aff p).Vsrc i ∧ AtlasInChart (CfBar p).O ((J_aff p).f (i, y')) j) ∧
          AnalyticAt ℂ (fun y' => atlasCoord (CfBar p).phi ((J_aff p).f (i, y')) j) y₀ ∧
          AnalyticAt ℂ ((J_aff p).unit i j) y₀ := by
      intro c w₀ hw₀ i j hi hj
      obtain ⟨hev, hf_an, hu_an⟩ := hJoint_f_unit p hp c w₀ hw₀ i j hi hj
      exact ⟨(continuousAt_const.prodMk continuousAt_id).tendsto.eventually hev,
        s31b2b1a_analyticAt_snd hf_an, s31b2b1a_analyticAt_snd hu_an⟩
    refine hPtCmp (L p.1 p.2) (O p.1 p.2) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)
      ρ_N r_N Tm_N r_e r_v r_near (fun x => gN (p, x)) (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t))
      (H_A p) (H_B_c p) (τH_A p) (τH_B_c p) (J_aff p) h_pt
      (hIndOp p hpΩ) (by rw [← hL_conj p hp]; exact hIndOp _ hpbarΩ)
      hre_pos hre_lt hrv_pos hrv_le_re hrnear_pos hPA.2.2.2.2.2.2.2.2.2.2.1
      (fun c w hw => let h := hHA_pkg.1 p hp c w hw; ⟨h.1, fun i hi =>
        let h2 := h.2 i hi
        ⟨(continuousAt_const.prodMk continuousAt_id).tendsto.eventually h2.1,
         h2.2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
         h2.2.2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl, h2.2.2.2⟩⟩)
      (hHA_pkg.2.1 p hp) (hHA_pkg.2.2.1 p hp) (hHA_pkg.2.2.2.1 p hp) (hHA_pkg.2.2.2.2.2 p hp)
      (fun c w hw => let h := hHBc_an p hp c w hw; ⟨h.1, fun j hj =>
        let h2 := h.2 j hj
        ⟨(continuousAt_const.prodMk continuousAt_id).tendsto.eventually h2.1,
         h2.2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
         h2.2.2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl, h2.2.2.2⟩⟩)
      (hHBc_tor p hp) hHBc_cov_pt (hSame_iff p hp)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      (hf_same_HBc p hp) (hfInv_same_HA p hp) (hf_respects p hp) (hfInv_respects p hp)
      (fun _ _ _ => rfl) hShift_def_pt hIFT_A_pt hJ_fu_pt
      (hIFT_B p hp) hhpt_comp hhpt_base hhpt_match
  -- Step 4: Final assembly (pointwise comparison + joint analyticity of f, unit, shift)
  refine ⟨J_aff, fun p hp => ⟨rfl, (hPt_comp_and_shift p hp).1⟩, fun p hp c w hw i j hi hj => ?_⟩
  set y₀ := atlasCoord (Cf p).phi (H_A p c w) i
  obtain ⟨hev_fu, hf_an, hu_an⟩ := hJoint_f_unit p hp c w hw i j hi hj
  obtain ⟨wInv, hwInv_an, hwInv0, hev_inv⟩ := hIFT_A p hp c w hw i hi
  obtain ⟨hevB, _, hτB_an, _, _⟩ := (hHBc_an p hp c w (hVSmall_sub_VBig c hw)).2 j hj
  obtain ⟨_, _, hτA_an, _, _⟩ := (hHA_pkg.1 p hp c w (hVSmall_sub_VBig c hw)).2 i hi
  have hpair_an : AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × P9Pt => (q.1, wInv q)) (p, y₀) :=
    analyticAt_fst.prod hwInv_an
  have hτA_q := hτA_an.comp_of_eq hpair_an (Prod.ext rfl hwInv0)
  have hτB_q := hτB_an.comp_of_eq hpair_an (Prod.ext rfl hwInv0)
  have hu_ne : unit_p p i j y₀ ≠ 0 :=
    ((hPt_comp_and_shift p hp).1.2.2.2.2.2.2.2.2.2.2.1 i y₀ j ⟨c, w, hw, hi, rfl⟩
      ((s31b2b1a_atlasSame_inChart (hObjBar_all p hp).1.1 (hf_same_HBc p hp c w hw i y₀ hi rfl) j).1.mpr hj)).1
  have hev_s : (fun q : H1PassiveParameterV1 k × P9Pt => shift_p q.1 i j q.2) =ᶠ[𝓝 (p, y₀)]
      (fun q : H1PassiveParameterV1 k × P9Pt => τH_B_c q.1 c (wInv q) j - (unit_p q.1 i j q.2)⁻¹ * τH_A q.1 c (wInv q) i) := by
    filter_upwards [hev_inv, hpair_an.continuousAt.tendsto.eventually (by rw [hwInv0]; exact hevB)]
      with q ⟨hqΩ, hqw, hqi, hqA, _⟩ hqj
    have h := (hPt_comp_and_shift q.1 hqΩ).2 c (wInv q) hqw i j hqi hqj
    rwa [hqA] at h
  exact ⟨hev_fu, hf_an, hu_an, (hτB_q.sub ((hu_an.inv hu_ne).mul hτA_q)).congr hev_s.symm⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
