module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_aff_pt_compare_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1

/-!
# Proof of S3.1b2b1a2: Pointwise Calibrated-Affine Comparison Verification from Hit Embeddings
(`S_h_4c2d_lorentz_aff_pt_compare_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Atlas, `p81ContactForm`, `hitBase`, and `VBox` Micro-Helpers -/

private lemma s31b2b1a2_hitBase_cont (c : Bool × Bool) : Continuous (hitBase c) :=
  continuous_pi fun p => by
    simp only [hitBase]; split_ifs
    exacts [continuous_const, continuous_apply 0, continuous_apply 1, continuous_apply 2]

private lemma s31b2b1a2_hitBase_add (c : Bool × Bool) (u v : Fin 5 → ℂ) :
    hitBase c (u + v) = hitBase c u + hitBase c v := by
  funext p; simp only [hitBase, Pi.add_apply]; split_ifs <;> simp

private lemma s31b2b1a2_hitBase_rsmul (c : Bool × Bool) (a : ℝ) (u : Fin 5 → ℂ) :
    hitBase c (a • u) = a • hitBase c u := by
  funext p; simp only [hitBase, Pi.smul_apply]; split_ifs <;> simp

private def s31b2b1a2_radScale (t : ℂ) (w : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![t * w 0, t * w 1, t * w 2, w 3, w 4]

private lemma s31b2b1a2_radScale_one (w : Fin 5 → ℂ) : s31b2b1a2_radScale 1 w = w := by
  funext i; fin_cases i <;> simp [s31b2b1a2_radScale]

private lemma s31b2b1a2_hitBase_radScale (c : Bool × Bool) (t : ℂ) (w : Fin 5 → ℂ) :
    hitBase c (s31b2b1a2_radScale t w) = t • hitBase c w := by
  funext p; simp only [hitBase, s31b2b1a2_radScale, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma s31b2b1a2_radScale_an (w : Fin 5 → ℂ) (t : ℂ) :
    AnalyticAt ℂ (fun s => s31b2b1a2_radScale s w) t :=
  AnalyticAt.pi fun i => by
    fin_cases i
    · exact analyticAt_id.mul analyticAt_const
    · exact analyticAt_id.mul analyticAt_const
    · exact analyticAt_id.mul analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const

private lemma s31b2b1a2_isOpen_VBox (r R : ℝ) (c : Bool × Bool) :
    IsOpen {w : Fin 5 → ℂ | ‖hitBase c w‖ < r ∧ ‖w 3‖ < R ∧ ‖w 4‖ < R} :=
  (isOpen_lt (continuous_norm.comp (s31b2b1a2_hitBase_cont c)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))

private lemma s31b2b1a2_convex_VBox (r R : ℝ) (c : Bool × Bool) :
    Convex ℝ {w : Fin 5 → ℂ | ‖hitBase c w‖ < r ∧ ‖w 3‖ < R ∧ ‖w 4‖ < R} := by
  intro u hu v hv a b ha hb hab
  have htri : ∀ (x y M : ℝ), 0 ≤ x → 0 ≤ y → x < M → y < M → a * x + b * y < M := by
    intro x y M _ _ hx hy
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy
    · calc a * x + b * y < a * M + b * M :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos) (mul_le_mul_of_nonneg_left hy.le hb)
        _ = M := by rw [← add_mul, hab, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [s31b2b1a2_hitBase_add, s31b2b1a2_hitBase_rsmul, s31b2b1a2_hitBase_rsmul]
    calc ‖a • hitBase c u + b • hitBase c v‖ ≤ ‖a • hitBase c u‖ + ‖b • hitBase c v‖ := norm_add_le _ _
      _ = a * ‖hitBase c u‖ + b * ‖hitBase c v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < r := htri _ _ r (norm_nonneg _) (norm_nonneg _) hu.1 hv.1
  · calc ‖(a • u + b • v) 3‖ = ‖a • u 3 + b • v 3‖ := rfl
      _ ≤ ‖a • u 3‖ + ‖b • v 3‖ := norm_add_le _ _
      _ = a * ‖u 3‖ + b * ‖v 3‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < R := htri _ _ R (norm_nonneg _) (norm_nonneg _) hu.2.1 hv.2.1
  · calc ‖(a • u + b • v) 4‖ = ‖a • u 4 + b • v 4‖ := rfl
      _ ≤ ‖a • u 4‖ + ‖b • v 4‖ := norm_add_le _ _
      _ = a * ‖u 4‖ + b * ‖v 4‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < R := htri _ _ R (norm_nonneg _) (norm_nonneg _) hu.2.2 hv.2.2

private lemma s31b2b1a2_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p : ι × P9Pt}
    (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨(hA.2.2.1 p.1).1.symm ▸ hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private lemma s31b2b1a2_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s31b2b1a2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨hm, hc.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s31b2b1a2_atlasSame_inChart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) (j : ι) :
    (AtlasInChart O p j ↔ AtlasInChart O q j) ∧
      (AtlasInChart O p j → atlasCoord φ p j = atlasCoord φ q j) := by
  constructor
  · exact ⟨fun hp => (hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 (s31b2b1a2_atlasSame_symm hA h).1
        ((s31b2b1a2_atlasSame_symm hA h).2.symm ▸ hp)).1,
      fun hq => (hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hq)).1⟩
  · intro hp
    have hq := (hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 (s31b2b1a2_atlasSame_symm hA h).1
      ((s31b2b1a2_atlasSame_symm hA h).2.symm ▸ hp)).1
    have h3 := hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hq)
    unfold atlasCoord; rw [← h3.2, h.2]

private lemma s31b2b1a2_p81_e0 (x : P9Pt) : p81ContactForm x (Pi.single 0 (1 : ℂ)) = 1 := by
  simp [p81ContactForm]

private lemma s31b2b1a2_p81_conj (x v : P9Pt) :
    star (p81ContactForm (conjVec x) (conjVec v)) = p81ContactForm x v := by
  simp [p81ContactForm, conjVec]

private lemma s31b2b1a2_p81_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F G : E → P9Pt} {x : E} (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G x) :
    AnalyticAt ℂ (fun y => p81ContactForm (F y) (G y)) x := by
  have hFp : ∀ i : Fin 5, AnalyticAt ℂ (fun y => F y i) x := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).analyticAt _).comp_of_eq hF rfl
  have hGp : ∀ i : Fin 5, AnalyticAt ℂ (fun y => G y i) x := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).analyticAt _).comp_of_eq hG rfl
  exact ((hGp 0).add ((hFp 2).mul (hGp 1))).add ((hFp 3).mul (hGp 4))

private lemma s31b2b1a2_omega_chg {ι : Type} {C : CalibratedAffineTuple ι}
    (hA : IsHoloAtlas 5 C.U C.O C.phi) (hCon : IsHoloContact C.U C.O C.phi C.alpha C.c)
    (hAlpha : ∀ i y, y ∈ C.U i → ∀ v, C.alpha i y v = p81ContactForm y v)
    {H : (Fin 5 → ℂ) → ι × P9Pt} {w : Fin 5 → ℂ} {i1 i2 : ι}
    (hi1 : AtlasInChart C.O (H w) i1) (hi2 : AtlasInChart C.O (H w) i2)
    (hev1 : ∀ᶠ w' in 𝓝 w, AtlasInChart C.O (H w') i1)
    (hev2 : ∀ᶠ w' in 𝓝 w, AtlasInChart C.O (H w') i2)
    (han1 : AnalyticAt ℂ (fun w' => atlasCoord C.phi (H w') i1) w) (u : P9Pt) :
    p81ContactForm (atlasCoord C.phi (H w) i2)
      (fderiv ℂ (fun w' => atlasCoord C.phi (H w') i2) w u) =
    C.c i1 i2 (atlasCoord C.phi (H w) i1) *
      p81ContactForm (atlasCoord C.phi (H w) i1)
        (fderiv ℂ (fun w' => atlasCoord C.phi (H w') i1) w u) := by
  have h12 : atlasCoord C.phi (H w) i1 ∈ C.O i1 i2 :=
    (hA.2.2.2.2.2.2.1 i1 _ i2 _ (hA.2.2.2.2.1 _ i1 hi1) (by rwa [hA.2.2.2.2.2.1 _ i1 _ hi1])).1
  have hev_eq : (fun w' => atlasCoord C.phi (H w') i2) =ᶠ[𝓝 w]
      (fun w' => C.phi i1 i2 (atlasCoord C.phi (H w') i1)) := by
    filter_upwards [hev1, hev2] with w' h1 h2
    have h12' : atlasCoord C.phi (H w') i1 ∈ C.O i1 i2 :=
      (hA.2.2.2.2.2.2.1 i1 _ i2 _ (hA.2.2.2.2.1 _ i1 h1) (by rwa [hA.2.2.2.2.2.1 _ i1 _ h1])).1
    exact (hA.2.2.2.2.2.2.1 _ i1 i2 _ h1 h12').2.symm
  have hcomp : fderiv ℂ (fun w' => atlasCoord C.phi (H w') i2) w u =
      fderiv ℂ (C.phi i1 i2) (atlasCoord C.phi (H w) i1)
        (fderiv ℂ (fun w' => atlasCoord C.phi (H w') i1) w u) := by
    rw [hev_eq.fderiv_eq]
    have hd1 := han1.differentiableAt.hasFDerivAt
    have hd2 := ((hA.2.2.2.1 i1 i2).differentiableAt ((hA.2.1 i1 i2).1.mem_nhds h12)).hasFDerivAt
    rw [show (fun w' => C.phi i1 i2 (atlasCoord C.phi (H w') i1)) =
        C.phi i1 i2 ∘ (fun w' => atlasCoord C.phi (H w') i1) from rfl, (hd2.comp w hd1).fderiv]; rfl
  have hval : C.phi i1 i2 (atlasCoord C.phi (H w) i1) = atlasCoord C.phi (H w) i2 := hev_eq.self_of_nhds.symm
  have hcp := hCon.2.2.2.2 i1 i2 _ h12 (fderiv ℂ (fun w' => atlasCoord C.phi (H w') i1) w u)
  rw [hval, hAlpha i2 (atlasCoord C.phi (H w) i2) ((hA.2.1 i2 _).2 (hA.2.2.2.2.1 _ i2 hi2)),
    hAlpha i1 (atlasCoord C.phi (H w) i1) ((hA.2.1 i1 _).2 (hA.2.2.2.2.1 _ i1 hi1))] at hcp
  rw [hcomp, hcp]

/-! ### 2. Zero-Hit Time Vanishing, Clopen Identity Propagation, and Compact Sky Covering -/

private lemma s31b2b1a2_zero_hit_time_eq_zero
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ_N r_N Tm_N r_e : ℝ}
    (hHit : IsHitFlowData g F γ ρ_N r_N 5 Tm_N)
    (hr_e_lt : r_e < r_N / 200)
    {c d : Bool × Bool} {w₀ w'₀ : Fin 5 → ℂ} {s τ : ℂ}
    (hhb0 : hitBase c w₀ = 0) (hw03 : ‖w₀ 3‖ < 5 / 4) (hw04 : ‖w₀ 4‖ < 5 / 4)
    (hw'0 : ‖hitBase d w'₀‖ < r_e ∧ ‖w'₀ 3‖ < 3 / 2 ∧ ‖w'₀ 4‖ < 3 / 2)
    (hhit : canonHitAt F γ Tm_N (hitBase c w₀) (canonDir F c w₀) d w'₀ s τ) :
    τ = 0 ∧ hitBase d w'₀ = 0 := by
  have hrN_pos : 0 < r_N := hHit.1
  have hTm_pos : 0 < Tm_N := by linarith [hHit.2.1]
  have hF0 : F 0 = 1 := hHit.2.2.2.2.2.1.1
  have hk0_eq : canonDir F c w₀ = nullDir c (hitDir w₀) := by simp [canonDir, hhb0, hF0]
  have hk0_lt5 : ‖canonDir F c w₀‖ < 5 :=
    hHit.2.2.2.2.2.2.2.1 c (hitBase c w₀) (hitDir w₀) (by rw [hhb0, norm_zero]; exact hrN_pos)
      (by dsimp [hitDir]; linarith) (by dsimp [hitDir]; linarith)
  have hhb'_lt : ‖hitBase d w'₀‖ < r_N := lt_trans hw'0.1 (by linarith)
  have hk'_lt5 : ‖canonDir F d w'₀‖ < 5 :=
    hHit.2.2.2.2.2.2.2.1 d (hitBase d w'₀) (hitDir w'₀) hhb'_lt
      (by dsimp [hitDir]; linarith) (by dsimp [hitDir]; linarith)
  have hk0_ge1 : (1 : ℝ) ≤ ‖canonDir F c w₀‖ := by
    rw [hk0_eq]
    simpa [nullDir, p1Spinor] using norm_le_pi_norm (nullDir c (hitDir w₀)) (p1Hat c.1, p1Hat c.2)
  have hvel_bd : ‖deriv (γ 0 (canonDir F c w₀)) τ - canonDir F c w₀‖ ≤ 1 / 100 :=
    (hHit.2.2.2.2.2.2.2.2.2.2.2.1 0 (canonDir F c w₀) τ (by simpa using hrN_pos) hk0_lt5 hhit.1).1
  have hvel_eq : deriv (γ 0 (canonDir F c w₀)) τ = s • canonDir F d w'₀ := by
    simpa [hhb0] using hhit.2.2
  have hs_ge : (99 : ℝ) / 500 ≤ ‖s‖ := by
    have h1 : 99 / 100 ≤ ‖deriv (γ 0 (canonDir F c w₀)) τ‖ := by
      have hsub := norm_sub_norm_le (canonDir F c w₀) (deriv (γ 0 (canonDir F c w₀)) τ)
      rw [norm_sub_rev] at hsub; linarith
    rw [hvel_eq, norm_smul] at h1
    have h2 : ‖s‖ * ‖canonDir F d w'₀‖ ≤ ‖s‖ * 5 := mul_le_mul_of_nonneg_left hk'_lt5.le (norm_nonneg _)
    linarith
  set qd : Index := (p1Hat d.1, p1Hat d.2)
  have hnd'_le : ∀ a : Index, ‖nullDir d (hitDir w'₀) a‖ ≤ 9 / 4 := by
    intro ⟨a1, a2⟩; rcases d with ⟨d1, d2⟩
    have h3 : ‖w'₀ 3‖ ≤ 3 / 2 := hw'0.2.1.le
    have h4 : ‖w'₀ 4‖ ≤ 3 / 2 := hw'0.2.2.le
    cases d1 <;> cases d2 <;> fin_cases a1 <;> fin_cases a2 <;>
      simp [nullDir, hitDir, p1Spinor, p1Hat] <;>
      nlinarith [norm_nonneg (w'₀ 3), norm_nonneg (w'₀ 4)]
  have hcd'_qd : (91 : ℝ) / 100 ≤ ‖canonDir F d w'₀ qd‖ := by
    have hdiff : canonDir F d w'₀ qd - 1 =
        ∑ a : Index, (F (hitBase d w'₀) qd a - (1 : Matrix Index Index ℂ) qd a) * nullDir d (hitDir w'₀) a := by
      have h1 : (1 : ℂ) = ∑ a : Index, (1 : Matrix Index Index ℂ) qd a * nullDir d (hitDir w'₀) a := by
        rw [show (1 : ℂ) = nullDir d (hitDir w'₀) qd by simp [qd, nullDir, p1Spinor]]
        simpa [Matrix.one_mulVec, Matrix.mulVec, dotProduct] using
          (congrFun (Matrix.one_mulVec (nullDir d (hitDir w'₀))) qd).symm
      calc canonDir F d w'₀ qd - 1
          = ∑ a : Index, F (hitBase d w'₀) qd a * nullDir d (hitDir w'₀) a -
              ∑ a : Index, (1 : Matrix Index Index ℂ) qd a * nullDir d (hitDir w'₀) a := by rw [← h1]; rfl
        _ = _ := by rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
    have hbd : ‖canonDir F d w'₀ qd - 1‖ ≤ 9 / 100 := by
      rw [hdiff]
      calc ‖∑ a : Index, (F (hitBase d w'₀) qd a - (1 : Matrix Index Index ℂ) qd a) * nullDir d (hitDir w'₀) a‖
          ≤ ∑ a : Index, ‖(F (hitBase d w'₀) qd a - (1 : Matrix Index Index ℂ) qd a) * nullDir d (hitDir w'₀) a‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _a : Index, ((1 / 100 : ℝ) * (9 / 4)) := by
            refine Finset.sum_le_sum fun a _ => ?_
            rw [norm_mul]
            exact mul_le_mul ((hHit.2.2.2.2.2.2.2.2.2.2.1 _ hhb'_lt qd a).1) (hnd'_le a) (norm_nonneg _) (by norm_num)
        _ = 9 / 100 := by simp [Fintype.card_prod]; norm_num
    have hsub := norm_sub_norm_le (1 : ℂ) (canonDir F d w'₀ qd)
    rw [norm_one, norm_sub_rev] at hsub; linarith
  have hk0_qd_gt : (1 : ℝ) / 50 < ‖canonDir F c w₀ qd‖ := by
    have hvd_qd : ‖deriv (γ 0 (canonDir F c w₀)) τ qd - canonDir F c w₀ qd‖ ≤ 1 / 100 :=
      le_trans (norm_le_pi_norm (deriv (γ 0 (canonDir F c w₀)) τ - canonDir F c w₀) qd) hvel_bd
    have h1 : (99 / 500 : ℝ) * (91 / 100) ≤ ‖deriv (γ 0 (canonDir F c w₀)) τ qd‖ := by
      rw [hvel_eq, Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul hs_ge hcd'_qd (by norm_num) (norm_nonneg _)
    have hsub := norm_sub_norm_le (deriv (γ 0 (canonDir F c w₀)) τ qd) (canonDir F c w₀ qd)
    linarith
  have hγ0 : γ 0 (canonDir F c w₀) 0 = 0 :=
    (hHit.2.2.2.2.2.2.1.2 0 (canonDir F c w₀) (by simpa using hrN_pos) hk0_lt5).1
  have hγ_qd : γ 0 (canonDir F c w₀) τ qd = γ 0 (canonDir F c w₀) 0 qd := by
    have hpos : γ 0 (canonDir F c w₀) τ = hitBase d w'₀ := by simpa [hhb0] using hhit.2.1
    rw [hpos, hγ0]; simp [hitBase, qd]
  have hτ0 : τ = 0 :=
    hHit.2.2.2.2.2.2.2.2.2.2.2.2 qd 0 (canonDir F c w₀) (by simpa using hrN_pos) hk0_lt5 hk0_qd_gt
      τ 0 hhit.1 (by simpa using hTm_pos) hγ_qd
  have hhb'0 : hitBase d w'₀ = 0 := by
    have hpos : γ 0 (canonDir F c w₀) τ = hitBase d w'₀ := by simpa [hhb0] using hhit.2.1
    rw [← hpos, hτ0, hγ0]
  exact ⟨hτ0, hhb'0⟩

private lemma s31b2b1a2_clopen_identity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {x₀ : E} (hx₀ : x₀ ∈ U) {P : E → Prop}
    (hP_0 : ∀ᶠ x in 𝓝 x₀, P x)
    (hP_loc : ∀ x ∈ U, ∃ (V : Set E) (α : Type) (f : α → E → ℂ),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (∀ a, AnalyticOnNhd ℂ (f a) V) ∧
      (∀ y ∈ V, P y ↔ ∀ a, f a y = 0)) :
    ∀ x ∈ U, P x := by
  let S : Set E := {x ∈ U | ∀ᶠ y in 𝓝 x, P y}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxP⟩
    filter_upwards [hU_open.mem_nhds hxU, eventually_eventually_nhds.mpr hxP] with y hyU hyP
    exact ⟨hyU, hyP⟩
  have hS_cl : closure S ∩ U ⊆ S := by
    intro x ⟨hx_cl, hxU⟩
    obtain ⟨V, α, f, hV_open, hxV, hVU, hf_an, hf_iff⟩ := hP_loc x hxU
    obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_open x hxV
    obtain ⟨z, hzS, hdz⟩ := Metric.mem_closure_iff.mp hx_cl r hr_pos
    have hz_ball : z ∈ Metric.ball x r := by rw [Metric.mem_ball, dist_comm]; exact hdz
    have hzero : ∀ a : α, ∀ y ∈ Metric.ball x r, f a y = 0 := fun a y hy => by
      have hz_ev : f a =ᶠ[𝓝 z] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball, hzS.2] with w hw hwP
        exact ((hf_iff w (hball_sub hw)).mp hwP) a
      exact ((hf_an a).mono hball_sub).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x r).isPreconnected hz_ball hz_ev hy
    exact ⟨hxU, Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos)) fun y hy =>
      (hf_iff y (hball_sub hy)).mpr fun a => hzero a y hy⟩
  have hUS_open : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxU, hxNS⟩
    have hxNcl : x ∉ closure S := fun hcl => hxNS (hS_cl ⟨hcl, hxU⟩)
    filter_upwards [hU_open.mem_nhds hxU, isClosed_closure.isOpen_compl.mem_nhds hxNcl] with y hyU hyNcl
    exact ⟨hyU, fun hyS => hyNcl (subset_closure hyS)⟩
  have hsub : U ⊆ S := hU_conn.subset_left_of_subset_union hS_open hUS_open
    (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ => h2.2 h1)
    (fun x hx => by by_cases hs : x ∈ S; exact Or.inl hs; exact Or.inr ⟨hx, hs⟩)
    ⟨x₀, hx₀, hx₀, hP_0⟩
  intro x hx; exact (hsub hx).2.self_of_nhds

private lemma s31b2b1a2_sky_in_nbhd
    {ι : Type} {Λ : ℂ} {C : CalibratedAffineTuple ι}
    (hObj : IsCalibratedAffineObject Λ C)
    {W : ι → Set P9Pt}
    (hW : IsAtlasNbhd C.U C.O C.phi W {q | ∃ ab1 ab2 z, q = C.Q 0 ab1 ab2 z}) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), AtlasIn C.O C.phi W (C.Q x ab1 ab2 z) := by
  have hA : IsHoloAtlas 5 C.U C.O C.phi := hObj.1.1
  obtain ⟨W_hol, hWhol_nhds, hQ_hol⟩ := hObj.1.2.2.1
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  have hloc : ∀ (ab : Bool × Bool) (z₀ : ℂ × ℂ), ∃ (ε δ : ℝ), 0 < ε ∧ 0 < δ ∧
      ∀ x ∈ Metric.ball (0 : MPt) ε, ∀ z ∈ Metric.ball z₀ δ,
        AtlasIn C.O C.phi W (C.Q x ab.1 ab.2 z) := by
    intro ⟨ab1, ab2⟩ z₀
    obtain ⟨p1, hp1_same, hp1_W⟩ := hW.2 (C.Q 0 ab1 ab2 z₀) ⟨ab1, ab2, z₀, rfl⟩
    let i := p1.1
    have hi0 : AtlasInChart C.O (C.Q 0 ab1 ab2 z₀) i := hp1_same.1
    have hy0_W : atlasCoord C.phi (C.Q 0 ab1 ab2 z₀) i ∈ W i := by
      change C.phi (C.Q 0 ab1 ab2 z₀).1 p1.1 (C.Q 0 ab1 ab2 z₀).2 ∈ W p1.1; rw [hp1_same.2]; exact hp1_W
    obtain ⟨k0, hk0⟩ := hQ_hol ab1 ab2 (0, z₀) ⟨mem_of_mem_nhds hWhol_nhds, mem_univ _⟩
    have hsym1 := hA.2.2.2.2.1 _ k0 hk0.1.self_of_nhds
    have hsym2 := hA.2.2.2.2.2.1 _ k0 _ hk0.1.self_of_nhds
    have hk0i : atlasCoord C.phi (C.Q 0 ab1 ab2 z₀) k0 ∈ C.O k0 i :=
      (hA.2.2.2.2.2.2.1 k0 _ i _ hsym1 (by rwa [hsym2])).1
    have hφ_c : ContinuousAt (fun u : MPt × (ℂ × ℂ) => C.phi k0 i (atlasCoord C.phi (C.Q u.1 ab1 ab2 u.2) k0)) (0, z₀) :=
      ContinuousAt.comp (f := fun u : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q u.1 ab1 ab2 u.2) k0)
        (g := C.phi k0 i) ((hA.2.2.2.1 k0 i).differentiableAt ((hA.2.1 k0 i).1.mem_nhds hk0i)).continuousAt hk0.2.continuousAt
    have hφ_val : C.phi k0 i (atlasCoord C.phi (C.Q 0 ab1 ab2 z₀) k0) = atlasCoord C.phi (C.Q 0 ab1 ab2 z₀) i :=
      (hA.2.2.2.2.2.2.1 _ k0 i _ hk0.1.self_of_nhds hk0i).2
    have hev : ∀ᶠ u : MPt × (ℂ × ℂ) in 𝓝 ((0 : MPt), z₀), AtlasIn C.O C.phi W (C.Q u.1 ab1 ab2 u.2) := by
      filter_upwards [hk0.1, hk0.2.continuousAt.preimage_mem_nhds ((hA.2.1 k0 i).1.mem_nhds hk0i),
        hφ_c.preimage_mem_nhds ((hW.1 i).1.mem_nhds (by rw [hφ_val]; exact hy0_W))] with u h1 h2 h3
      have htr := hA.2.2.2.2.2.2.1 _ k0 i _ h1 h2
      exact ⟨(i, atlasCoord C.phi (C.Q u.1 ab1 ab2 u.2) i), ⟨htr.1, rfl⟩, by
        change C.phi (C.Q u.1 ab1 ab2 u.2).1 i (C.Q u.1 ab1 ab2 u.2).2 ∈ W i; rw [← htr.2]; exact h3⟩
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨r, r, hr_pos, hr_pos, fun x hx z hz => hr (y := (x, z)) (by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hx, Metric.mem_ball.mp hz⟩)⟩
  choose radE radD hradE hradD hcov using hloc
  have hsub : ∀ ab : Bool × Bool, ∃ ε_ab : ℝ, 0 < ε_ab ∧
      ∀ x ∈ Metric.ball (0 : MPt) ε_ab, ∀ z ∈ K, AtlasIn C.O C.phi W (C.Q x ab.1 ab.2 z) := by
    intro ab
    obtain ⟨S, hS⟩ := hK_comp.elim_finite_subcover (fun z : ℂ × ℂ => Metric.ball z (radD ab z))
      (fun z => Metric.isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z, Metric.mem_ball_self (hradD ab z)⟩)
    have hSne : S.Nonempty := by
      have h0K : ((0 : ℂ), (0 : ℂ)) ∈ K :=
        ⟨Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_one⟩
      obtain ⟨z, hzS, _⟩ := mem_iUnion₂.mp (hS h0K)
      exact ⟨z, hzS⟩
    refine ⟨S.inf' hSne (radE ab), (Finset.lt_inf'_iff hSne).mpr fun z _ => hradE ab z, fun x hx z hzK => ?_⟩
    obtain ⟨z₀, hz₀S, hz_ball⟩ := mem_iUnion₂.mp (hS hzK)
    exact hcov ab z₀ x (Metric.ball_subset_ball (Finset.inf'_le _ hz₀S) hx) z hz_ball
  choose εab hεab_pos hεab using hsub
  let ε : ℝ := min (min (εab (false, false)) (εab (false, true))) (min (εab (true, false)) (εab (true, true)))
  have hε_pos : 0 < ε := lt_min (lt_min (hεab_pos _) (hεab_pos _)) (lt_min (hεab_pos _) (hεab_pos _))
  filter_upwards [Metric.ball_mem_nhds (0 : MPt) hε_pos, hObj.1.2.2.2] with x hx hSky
  intro ab1 ab2 z
  let ab1' : Bool := if ‖z.1‖ ≤ 1 then ab1 else !ab1
  let z1' : ℂ := if ‖z.1‖ ≤ 1 then z.1 else z.1⁻¹
  let ab2' : Bool := if ‖z.2‖ ≤ 1 then ab2 else !ab2
  let z2' : ℂ := if ‖z.2‖ ≤ 1 then z.2 else z.2⁻¹
  have hzK : (z1', z2') ∈ K := by
    refine ⟨by simp only [Metric.mem_closedBall, dist_zero_right, z1']; split_ifs with h; exact h; push Not at h; rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le,
      by simp only [Metric.mem_closedBall, dist_zero_right, z2']; split_ifs with h; exact h; push Not at h; rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le⟩
  have hsame : AtlasSame C.O C.phi (C.Q x ab1 ab2 z) (C.Q x ab1' ab2' (z1', z2')) := by
    refine hSky.1 ab1 ab2 z ab1' ab2' (z1', z2') ⟨?_, ?_⟩
    · dsimp only [ab1', z1']; split_ifs with h
      · exact Or.inl ⟨rfl, rfl⟩
      · push Not at h; exact Or.inr ⟨by cases ab1 <;> decide, fun h0 => by rw [h0, norm_zero] at h; linarith, rfl⟩
    · dsimp only [ab2', z2']; split_ifs with h
      · exact Or.inl ⟨rfl, rfl⟩
      · push Not at h; exact Or.inr ⟨by cases ab2 <;> decide, fun h0 => by rw [h0, norm_zero] at h; linarith, rfl⟩
  have hx_ab : x ∈ Metric.ball (0 : MPt) (εab (ab1', ab2')) := by
    refine Metric.ball_subset_ball ?_ hx
    cases ab1' <;> cases ab2'
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨q, hq_same, hq_W⟩ := hεab (ab1', ab2') x hx_ab (z1', z2') hzK
  exact ⟨q, s31b2b1a2_atlasSame_trans hA hsame hq_same, hq_W⟩

/-! ### 3. Main Theorem `S_h_4c2d_lorentz_aff_pt_compare_v1_v1` -/

theorem S_h_4c2d_lorentz_aff_pt_compare_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1) :
    T_h_4c2d_lorentz_aff_pt_compare_v1 := by
  intro ι Λ O_A O_B ρ_N r_N Tm_N r_e r_v r_near gN_A F_A γ_A H_A H_B_c τH_A τH_B_c J h_pt
    C_A C_B C_Bbar VBig VSmall
    hIndA hIndB hre_pos hre_lt hrv_pos hrv_le_re hrnear_pos hHitA
    hHA_an hHA_tor hHA_hit hHA_rad hHA_cov hHBc_an hHBc_tor hHBc_cov hSame_iff
    hJ_Vsrc hJ_Vtgt hJ_f_same hJ_fInv_same hJ_f_resp hJ_fInv_resp hJ_unit_def hJ_shift_def
    hIFT_A hJ_fu_an hIFT_B hhpt_comp hhpt_base hhpt_match
  have hObjA : IsCalibratedAffineObject Λ C_A := hIndA.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hObjB : IsCalibratedAffineObject (star Λ) C_B := hIndB.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hObjBbar : IsCalibratedAffineObject Λ C_Bbar := by
    have h := h57.2.2.2.2.1 (star Λ) ι C_B hObjB; rwa [star_star] at h
  have hA := hObjA.1.1; have hConA := hObjA.1.2.1
  have hAB := hObjBbar.1.1; have hConB := hObjBbar.1.2.1; have hTorB := hObjBbar.2.2.2.1
  have hAlphaA : ∀ i y, y ∈ C_A.U i → ∀ v, C_A.alpha i y v = p81ContactForm y v := hIndA.2.2.2.1
  have hAlphaB : ∀ j y', y' ∈ C_Bbar.U j → ∀ v, C_Bbar.alpha j y' v = p81ContactForm y' v := by
    intro j y' hy' v
    simp [C_Bbar, C_B, opToCalibratedAffine, conjCalibratedAffineTuple, conjCLM, p81ContactForm,
      conjVec, Fin.sum_univ_five, hIndB.2.2.2.1 j (conjVec y') hy']
  have hVSmall_sub_VBig : ∀ c : Bool × Bool, VSmall r_v c ⊆ VBig r_e c := fun c w hw =>
    ⟨lt_of_lt_of_le hw.1 hrv_le_re, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  -- Step 1: Agreement of J.f and J.unit with h_pt on VSmall (min r_near r_v)
  have hf_eq_hpt_near : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ),
      w ∈ VSmall (min r_near r_v) c → ∀ i : ι, AtlasInChart C_A.O (H_A c w) i →
        let y := atlasCoord C_A.phi (H_A c w) i
        y ∈ h_pt.Vsrc i →
          AtlasSame C_Bbar.O C_Bbar.phi (J.f (i, y)) (h_pt.f (i, y)) ∧
          ∀ j : ι, AtlasInChart C_Bbar.O (H_B_c c w) j →
            (∀ᶠ y' in 𝓝 y, atlasCoord C_Bbar.phi (J.f (i, y')) j =
              atlasCoord C_Bbar.phi (h_pt.f (i, y')) j) ∧
            J.unit i j y = h_pt.unit i j y := by
    intro c w hw i hi y hy_hpt
    have hw_v : w ∈ VSmall r_v c := ⟨lt_of_lt_of_le hw.1 (min_le_right _ _), hw.2.1, hw.2.2⟩
    have hw_nr : ‖hitBase c w‖ < r_near := lt_of_lt_of_le hw.1 (min_le_left _ _)
    have hm := (hhpt_match c w hw_nr (by linarith [hw.2.1]) (by linarith [hw.2.2])).2 i hi hy_hpt
    have hsame_fh : AtlasSame C_Bbar.O C_Bbar.phi (J.f (i, y)) (h_pt.f (i, y)) :=
      s31b2b1a2_atlasSame_trans hAB (hJ_f_same c w hw_v i y hi rfl) (s31b2b1a2_atlasSame_symm hAB hm.1)
    refine ⟨hsame_fh, fun j hj => ?_⟩
    obtain ⟨wInv, hwInv_an, hwInv0, hev_inv⟩ := hIFT_A c w hw_v i hi
    obtain ⟨hevB, _, _, _, _⟩ := (hHBc_an c w (hVSmall_sub_VBig c hw_v)).2 j hj
    have hev_eq : (fun y' => atlasCoord C_Bbar.phi (J.f (i, y')) j) =ᶠ[𝓝 y]
        (fun y' => atlasCoord C_Bbar.phi (h_pt.f (i, y')) j) := by
      filter_upwards [hev_inv, (hhpt_comp.2.2.2.1.1 i).1.mem_nhds hy_hpt,
        hwInv_an.continuousAt.preimage_mem_nhds ((s31b2b1a2_isOpen_VBox (min r_near r_v) (5 / 4) c).mem_nhds (by rw [hwInv0]; exact hw)),
        hwInv_an.continuousAt.tendsto.eventually (by rw [hwInv0]; exact hevB)]
        with y' ⟨hyw_v, hyi, hyA, _⟩ hy'_hpt hyw_sm hyj
      have hm' := (hhpt_match c (wInv y') (lt_of_lt_of_le hyw_sm.1 (min_le_left _ _))
        (by linarith [hyw_sm.2.1]) (by linarith [hyw_sm.2.2])).2 i hyi (by rwa [hyA])
      rw [hyA] at hm'
      have hsf := hJ_f_same c (wInv y') hyw_v i y' hyi hyA
      have hsame' := s31b2b1a2_atlasSame_trans hAB hsf (s31b2b1a2_atlasSame_symm hAB hm'.1)
      exact (s31b2b1a2_atlasSame_inChart hAB hsame' j).2 ((s31b2b1a2_atlasSame_inChart hAB hsf j).1.mpr hyj)
    have hu_eq : J.unit i j y = h_pt.unit i j y := by
      have hhj : AtlasInChart C_Bbar.O (h_pt.f (i, y)) j :=
        (s31b2b1a2_atlasSame_inChart hAB hm.1 j).1.mpr hj
      have hcp := (hhpt_comp.2.2.2.2.2.2.2.2.2.2.1 i y j hy_hpt hhj).2 (Pi.single 0 (1 : ℂ))
      have hyU : y ∈ C_A.U i := (hhpt_comp.2.2.2.1.1 i).2 hy_hpt
      have hy'U : atlasCoord C_Bbar.phi (h_pt.f (i, y)) j ∈ C_Bbar.U j := (hAB.2.1 j _).2 (hAB.2.2.2.2.1 _ j hhj)
      rw [hAlphaA i y hyU, hAlphaB j _ hy'U, s31b2b1a2_p81_e0, mul_one] at hcp
      have hval_eq : atlasCoord C_Bbar.phi (J.f (i, y)) j = atlasCoord C_Bbar.phi (h_pt.f (i, y)) j :=
        hev_eq.self_of_nhds
      rw [hJ_unit_def, hval_eq, hev_eq.fderiv_eq, hcp]
    exact ⟨hev_eq, hu_eq⟩
  -- Step 2: Global contact pullback & unit ≠ 0 on all of VSmall r_v c via 2-minor clopen identity
  have hContact_all : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c →
      ∀ i j : ι, AtlasInChart C_A.O (H_A c w) i → AtlasInChart C_Bbar.O (H_B_c c w) j →
        let y := atlasCoord C_A.phi (H_A c w) i
        J.unit i j y ≠ 0 ∧
        ∀ v : P9Pt, C_Bbar.alpha j (atlasCoord C_Bbar.phi (J.f (i, y)) j)
          (fderiv ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i, y')) j) y v) =
          J.unit i j y * C_A.alpha i y v := by
    intro c
    let P_con : (Fin 5 → ℂ) → Prop := fun w =>
      ∀ (i j : ι), AtlasInChart C_A.O (H_A c w) i → AtlasInChart C_Bbar.O (H_B_c c w) j →
        ∀ u1 u2 : P9Pt,
          p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w) j)
            (fderiv ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j) w u1) *
          p81ContactForm (atlasCoord C_A.phi (H_A c w) i)
            (fderiv ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i) w u2) =
          p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w) j)
            (fderiv ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j) w u2) *
          p81ContactForm (atlasCoord C_A.phi (H_A c w) i)
            (fderiv ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i) w u1)
    have hP_of_one : ∀ w ∈ VSmall r_v c, ∀ i0 j0 : ι,
        AtlasInChart C_A.O (H_A c w) i0 → AtlasInChart C_Bbar.O (H_B_c c w) j0 →
        (∀ a b : Fin 5,
          p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w) j0)
            (fderiv ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j0) w (Pi.single a 1)) *
          p81ContactForm (atlasCoord C_A.phi (H_A c w) i0)
            (fderiv ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i0) w (Pi.single b 1)) =
          p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w) j0)
            (fderiv ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j0) w (Pi.single b 1)) *
          p81ContactForm (atlasCoord C_A.phi (H_A c w) i0)
            (fderiv ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i0) w (Pi.single a 1))) →
        P_con w := by
      intro w hw i0 j0 hi0 hj0 hbas i j hi hj u1 u2
      obtain ⟨hevA0, hA0_an, _, _, _⟩ := (hHA_an c w (hVSmall_sub_VBig c hw)).2 i0 hi0
      obtain ⟨hevA1, _, _, _, _⟩ := (hHA_an c w (hVSmall_sub_VBig c hw)).2 i hi
      obtain ⟨hevB0, hB0_an, _, _, _⟩ := (hHBc_an c w (hVSmall_sub_VBig c hw)).2 j0 hj0
      obtain ⟨hevB1, _, _, _, _⟩ := (hHBc_an c w (hVSmall_sub_VBig c hw)).2 j hj
      rw [s31b2b1a2_omega_chg hA hConA hAlphaA hi0 hi hevA0 hevA1 hA0_an u1,
        s31b2b1a2_omega_chg hA hConA hAlphaA hi0 hi hevA0 hevA1 hA0_an u2,
        s31b2b1a2_omega_chg hAB hConB hAlphaB hj0 hj hevB0 hevB1 hB0_an u1,
        s31b2b1a2_omega_chg hAB hConB hAlphaB hj0 hj hevB0 hevB1 hB0_an u2]
      suffices hs : p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w) j0)
            (fderiv ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j0) w u1) *
          p81ContactForm (atlasCoord C_A.phi (H_A c w) i0)
            (fderiv ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i0) w u2) =
          p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w) j0)
            (fderiv ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j0) w u2) *
          p81ContactForm (atlasCoord C_A.phi (H_A c w) i0)
            (fderiv ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i0) w u1) by
        linear_combination (C_Bbar.c j0 j (atlasCoord C_Bbar.phi (H_B_c c w) j0) *
          C_A.c i0 i (atlasCoord C_A.phi (H_A c w) i0)) * hs
      let L_A : P9Pt →ₗ[ℂ] ℂ :=
        { toFun := fun u => p81ContactForm (atlasCoord C_A.phi (H_A c w) i0)
            (fderiv ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i0) w u)
          map_add' := fun a b => by simp [p81ContactForm, map_add]; ring
          map_smul' := fun s a => by simp [p81ContactForm, map_smul]; ring }
      let L_B : P9Pt →ₗ[ℂ] ℂ :=
        { toFun := fun u => p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w) j0)
            (fderiv ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j0) w u)
          map_add' := fun a b => by simp [p81ContactForm, map_add]; ring
          map_smul' := fun s a => by simp [p81ContactForm, map_smul]; ring }
      change L_B u1 * L_A u2 = L_B u2 * L_A u1
      have hdecomp : ∀ u : P9Pt, u = ∑ a : Fin 5, u a • Pi.single a (1 : ℂ) := fun u => by
        funext m; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp u1, hdecomp u2, map_sum, map_sum]
      conv_rhs => rw [hdecomp u1, hdecomp u2, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hba : L_B (Pi.single a 1) * L_A (Pi.single b 1) = L_B (Pi.single b 1) * L_A (Pi.single a 1) := hbas a b
      calc u1 a * L_B (Pi.single a 1) * (u2 b * L_A (Pi.single b 1))
          = (u1 a * u2 b) * (L_B (Pi.single a 1) * L_A (Pi.single b 1)) := by ring
        _ = (u1 a * u2 b) * (L_B (Pi.single b 1) * L_A (Pi.single a 1)) := by rw [hba]
        _ = u2 b * L_B (Pi.single b 1) * (u1 a * L_A (Pi.single a 1)) := by ring
    have h0_in : (0 : Fin 5 → ℂ) ∈ VSmall r_v c :=
      ⟨by rw [show hitBase c 0 = 0 by funext q; simp [hitBase], norm_zero]; exact hrv_pos,
       by norm_num, by norm_num⟩
    have hP_at0 : ∀ᶠ w in 𝓝 (0 : Fin 5 → ℂ), P_con w := by
      have hhb0 : hitBase c 0 = 0 := by funext q; simp [hitBase]
      obtain ⟨⟨i0, y0⟩, hsame0, hy0V, _⟩ :=
        (hhpt_match c 0 (by rw [hhb0, norm_zero]; exact hrnear_pos) (by norm_num) (by norm_num)).1
      let j0 := (H_B_c c 0).1
      have hj0 : AtlasInChart C_Bbar.O (H_B_c c 0) j0 :=
        (s31b2b1a2_atlasSame_refl hAB (hHBc_an c 0 (hVSmall_sub_VBig c h0_in)).1).1
      obtain ⟨hevA, hA_an, _, _, _⟩ := (hHA_an c 0 (hVSmall_sub_VBig c h0_in)).2 i0 hsame0.1
      obtain ⟨hevB, _, _, _, _⟩ := (hHBc_an c 0 (hVSmall_sub_VBig c h0_in)).2 j0 hj0
      filter_upwards [(s31b2b1a2_isOpen_VBox (min r_near r_v) (5 / 4) c).mem_nhds
          ⟨by rw [hhb0, norm_zero]; exact lt_min hrnear_pos hrv_pos, by norm_num, by norm_num⟩,
        hevA, hevB,
        hA_an.continuousAt.preimage_mem_nhds ((hhpt_comp.2.2.2.1.1 i0).1.mem_nhds
          (by rw [show atlasCoord C_A.phi (H_A c 0) i0 = y0 from hsame0.2]; exact hy0V))]
        with w hw_sm hiw hjw hyw_V
      have hw_v : w ∈ VSmall r_v c := ⟨lt_of_lt_of_le hw_sm.1 (min_le_right _ _), hw_sm.2.1, hw_sm.2.2⟩
      have hmatch_w := (hhpt_match c w (lt_of_lt_of_le hw_sm.1 (min_le_left _ _))
        (by linarith [hw_sm.2.1]) (by linarith [hw_sm.2.2])).2 i0 hiw hyw_V
      have hjw_f : AtlasInChart C_Bbar.O (h_pt.f (i0, atlasCoord C_A.phi (H_A c w) i0)) j0 :=
        (s31b2b1a2_atlasSame_inChart hAB hmatch_w.1 j0).1.mpr hjw
      have hpull := (hhpt_comp.2.2.2.2.2.2.2.2.2.2.1 i0 (atlasCoord C_A.phi (H_A c w) i0) j0 hyw_V hjw_f).2
      have hA_d : DifferentiableAt ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i0) w :=
        ((hHA_an c w (hVSmall_sub_VBig c hw_v)).2 i0 hiw).2.1.differentiableAt
      obtain ⟨k0, hk0⟩ := hhpt_comp.2.2.2.2.2.1.2 (i0, atlasCoord C_A.phi (H_A c w) i0) hyw_V
      have hF_d : DifferentiableAt ℂ (fun y' => atlasCoord C_Bbar.phi (h_pt.f (i0, y')) j0)
          (atlasCoord C_A.phi (H_A c w) i0) := by
        have hsym1 := hAB.2.2.2.2.1 _ k0 hk0.1.self_of_nhds
        have hsym2 := hAB.2.2.2.2.2.1 _ k0 _ hk0.1.self_of_nhds
        have hk0j : atlasCoord C_Bbar.phi (h_pt.f (i0, atlasCoord C_A.phi (H_A c w) i0)) k0 ∈ C_Bbar.O k0 j0 :=
          (hAB.2.2.2.2.2.2.1 k0 _ j0 _ hsym1 (by rwa [hsym2])).1
        have hev_t : ∀ᶠ y' in 𝓝 (atlasCoord C_A.phi (H_A c w) i0),
            atlasCoord C_Bbar.phi (h_pt.f (i0, y')) j0 =
              C_Bbar.phi k0 j0 (atlasCoord C_Bbar.phi (h_pt.f (i0, y')) k0) := by
          filter_upwards [hk0.1, hk0.2.continuousAt.preimage_mem_nhds ((hAB.2.1 k0 j0).1.mem_nhds hk0j)]
            with y' h1 h2
          exact (hAB.2.2.2.2.2.2.1 _ k0 j0 _ h1 h2).2.symm
        exact (((hAB.2.2.2.1 k0 j0).differentiableAt ((hAB.2.1 k0 j0).1.mem_nhds hk0j)).comp
          (atlasCoord C_A.phi (H_A c w) i0) hk0.2).congr_of_eventuallyEq hev_t
      have hev_Bw : (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j0) =ᶠ[𝓝 w]
          (fun w' => atlasCoord C_Bbar.phi (h_pt.f (i0, atlasCoord C_A.phi (H_A c w') i0)) j0) := by
        filter_upwards [(s31b2b1a2_isOpen_VBox (min r_near r_v) (5 / 4) c).mem_nhds hw_sm,
          ((hHA_an c w (hVSmall_sub_VBig c hw_v)).2 i0 hiw).1,
          ((hHBc_an c w (hVSmall_sub_VBig c hw_v)).2 j0 hjw).1,
          hA_d.continuousAt.preimage_mem_nhds ((hhpt_comp.2.2.2.1.1 i0).1.mem_nhds hyw_V)]
          with w' h1 h2 h3 h4
        have hm' := (hhpt_match c w' (lt_of_lt_of_le h1.1 (min_le_left _ _))
          (by linarith [h1.2.1]) (by linarith [h1.2.2])).2 i0 h2 h4
        exact ((s31b2b1a2_atlasSame_inChart hAB hm'.1 j0).2 ((s31b2b1a2_atlasSame_inChart hAB hm'.1 j0).1.mpr h3)).symm
      have hchain : ∀ u : P9Pt, p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w) j0)
          (fderiv ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j0) w u) =
          h_pt.unit i0 j0 (atlasCoord C_A.phi (H_A c w) i0) *
            p81ContactForm (atlasCoord C_A.phi (H_A c w) i0)
              (fderiv ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i0) w u) := by
        intro u
        rw [hev_Bw.fderiv_eq,
          show atlasCoord C_Bbar.phi (H_B_c c w) j0 =
            atlasCoord C_Bbar.phi (h_pt.f (i0, atlasCoord C_A.phi (H_A c w) i0)) j0 from hev_Bw.self_of_nhds,
          show (fun w' => atlasCoord C_Bbar.phi (h_pt.f (i0, atlasCoord C_A.phi (H_A c w') i0)) j0) =
            (fun y' => atlasCoord C_Bbar.phi (h_pt.f (i0, y')) j0) ∘
              (fun w' => atlasCoord C_A.phi (H_A c w') i0) from rfl,
          (hF_d.hasFDerivAt.comp w hA_d.hasFDerivAt).fderiv]
        have hcp := hpull (fderiv ℂ (fun w' => atlasCoord C_A.phi (H_A c w') i0) w u)
        rw [hAlphaA i0 _ ((hhpt_comp.2.2.2.1.1 i0).2 hyw_V),
          hAlphaB j0 (atlasCoord C_Bbar.phi (h_pt.f (i0, atlasCoord C_A.phi (H_A c w) i0)) j0)
            ((hAB.2.1 j0 _).2 (hAB.2.2.2.2.1 _ j0 hjw_f))] at hcp
        exact hcp
      exact hP_of_one w hw_v i0 j0 hiw hjw fun a b => by rw [hchain, hchain]; ring
    have hP_all : ∀ w ∈ VSmall r_v c, P_con w := by
      refine s31b2b1a2_clopen_identity (s31b2b1a2_isOpen_VBox r_v (5 / 4) c)
        (s31b2b1a2_convex_VBox r_v (5 / 4) c).isPreconnected h0_in hP_at0 fun w hw => ?_
      let i0 := (H_A c w).1; let j0 := (H_B_c c w).1
      have hi0 : AtlasInChart C_A.O (H_A c w) i0 :=
        (s31b2b1a2_atlasSame_refl hA (hHA_an c w (hVSmall_sub_VBig c hw)).1).1
      have hj0 : AtlasInChart C_Bbar.O (H_B_c c w) j0 :=
        (s31b2b1a2_atlasSame_refl hAB (hHBc_an c w (hVSmall_sub_VBig c hw)).1).1
      obtain ⟨hevA, hA_an', _, _, _⟩ := (hHA_an c w (hVSmall_sub_VBig c hw)).2 i0 hi0
      obtain ⟨hevB, hB_an', _, _, _⟩ := (hHBc_an c w (hVSmall_sub_VBig c hw)).2 j0 hj0
      let fn : Fin 5 × Fin 5 → (Fin 5 → ℂ) → ℂ := fun ⟨a, b⟩ w' =>
        p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w') j0)
          (fderiv ℂ (fun z => atlasCoord C_Bbar.phi (H_B_c c z) j0) w' (Pi.single a 1)) *
        p81ContactForm (atlasCoord C_A.phi (H_A c w') i0)
          (fderiv ℂ (fun z => atlasCoord C_A.phi (H_A c z) i0) w' (Pi.single b 1)) -
        p81ContactForm (atlasCoord C_Bbar.phi (H_B_c c w') j0)
          (fderiv ℂ (fun z => atlasCoord C_Bbar.phi (H_B_c c z) j0) w' (Pi.single b 1)) *
        p81ContactForm (atlasCoord C_A.phi (H_A c w') i0)
          (fderiv ℂ (fun z => atlasCoord C_A.phi (H_A c z) i0) w' (Pi.single a 1))
      have hfn_an : ∀ ab : Fin 5 × Fin 5, AnalyticAt ℂ (fn ab) w := fun ⟨a, b⟩ => by
        have hda : ∀ m : Fin 5, AnalyticAt ℂ (fun w' => fderiv ℂ (fun z => atlasCoord C_A.phi (H_A c z) i0) w' (Pi.single m 1)) w := fun m => by
          let ev : ((Fin 5 → ℂ) →L[ℂ] P9Pt) →L[ℂ] P9Pt := ContinuousLinearMap.apply ℂ P9Pt (Pi.single m (1 : ℂ))
          exact (ev.analyticAt _).comp_of_eq hA_an'.fderiv rfl
        have hdb : ∀ m : Fin 5, AnalyticAt ℂ (fun w' => fderiv ℂ (fun z => atlasCoord C_Bbar.phi (H_B_c c z) j0) w' (Pi.single m 1)) w := fun m => by
          let ev : ((Fin 5 → ℂ) →L[ℂ] P9Pt) →L[ℂ] P9Pt := ContinuousLinearMap.apply ℂ P9Pt (Pi.single m (1 : ℂ))
          exact (ev.analyticAt _).comp_of_eq hB_an'.fderiv rfl
        exact ((s31b2b1a2_p81_analyticAt hB_an' (hdb a)).mul (s31b2b1a2_p81_analyticAt hA_an' (hda b))).sub
          ((s31b2b1a2_p81_analyticAt hB_an' (hdb b)).mul (s31b2b1a2_p81_analyticAt hA_an' (hda a)))
      have hev_V : ∀ᶠ w' in 𝓝 w, w' ∈ VSmall r_v c ∧
          AtlasInChart C_A.O (H_A c w') i0 ∧ AtlasInChart C_Bbar.O (H_B_c c w') j0 ∧
          ∀ ab : Fin 5 × Fin 5, AnalyticAt ℂ (fn ab) w' := by
        filter_upwards [(s31b2b1a2_isOpen_VBox r_v (5 / 4) c).mem_nhds hw, hevA, hevB,
          Filter.eventually_all.mpr fun ab => (hfn_an ab).eventually_analyticAt] with w' h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨r_w, hrw_pos, hrw⟩ := Metric.eventually_nhds_iff.mp hev_V
      refine ⟨Metric.ball w r_w, Fin 5 × Fin 5, fn, Metric.isOpen_ball, Metric.mem_ball_self hrw_pos,
        fun w' hw' => (hrw hw').1, fun ab w' hw' => (hrw hw').2.2.2 ab, fun w' hw' => ?_⟩
      obtain ⟨hw'V, hiw', hjw', _⟩ := hrw hw'
      exact ⟨fun hP ⟨a, b⟩ => sub_eq_zero.mpr (hP i0 j0 hiw' hjw' (Pi.single a 1) (Pi.single b 1)),
        fun h0 => hP_of_one w' hw'V i0 j0 hiw' hjw' fun a b => sub_eq_zero.mp (h0 (a, b))⟩
    intro w hw i j hi hj
    set y := atlasCoord C_A.phi (H_A c w) i
    obtain ⟨hevA, _, _, eA, heA⟩ := (hHA_an c w (hVSmall_sub_VBig c hw)).2 i hi
    obtain ⟨hevB, _, _, eB, heB⟩ := (hHBc_an c w (hVSmall_sub_VBig c hw)).2 j hj
    obtain ⟨_, hf_an, _⟩ := hJ_fu_an c w hw i j hi hj
    have hF_d : DifferentiableAt ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i, y')) j) y := hf_an.differentiableAt
    have hcomp_ev : (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j) =ᶠ[𝓝 w]
        (fun w' => atlasCoord C_Bbar.phi (J.f (i, atlasCoord C_A.phi (H_A c w') i)) j) := by
      filter_upwards [(s31b2b1a2_isOpen_VBox r_v (5 / 4) c).mem_nhds hw, hevA, hevB] with w' h1 h2 h3
      have hsame := hJ_f_same c w' h1 i _ h2 rfl
      exact ((s31b2b1a2_atlasSame_inChart hAB hsame j).2 ((s31b2b1a2_atlasSame_inChart hAB hsame j).1.mpr h3)).symm
    have hDF_eq : ∀ v : P9Pt,
        fderiv ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i, y')) j) y v = eB (eA.symm v) := by
      intro v
      have hchain : fderiv ℂ (fun w' => atlasCoord C_Bbar.phi (H_B_c c w') j) w (eA.symm v) =
          fderiv ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i, y')) j) y (eA (eA.symm v)) := by
        rw [hcomp_ev.fderiv_eq,
          show (fun w' => atlasCoord C_Bbar.phi (J.f (i, atlasCoord C_A.phi (H_A c w') i)) j) =
            (fun y' => atlasCoord C_Bbar.phi (J.f (i, y')) j) ∘
              (fun w' => atlasCoord C_A.phi (H_A c w') i) from rfl,
          (hF_d.hasFDerivAt.comp w heA).fderiv]; rfl
      rw [heB.fderiv, ContinuousLinearEquiv.apply_symm_apply] at hchain; exact hchain.symm
    have hy'_eq : atlasCoord C_Bbar.phi (J.f (i, y)) j = atlasCoord C_Bbar.phi (H_B_c c w) j :=
      hcomp_ev.self_of_nhds.symm
    have hpull_v : ∀ v : P9Pt,
        p81ContactForm (atlasCoord C_Bbar.phi (J.f (i, y)) j)
          (fderiv ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i, y')) j) y v) =
        J.unit i j y * p81ContactForm y v := by
      intro v
      have hP := hP_all w hw i j hi hj (eA.symm v) (eA.symm (Pi.single 0 (1 : ℂ)))
      simp only [heA.fderiv, heB.fderiv, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        s31b2b1a2_p81_e0, mul_one, ← hy'_eq] at hP
      rw [hDF_eq v, hP, hJ_unit_def, hDF_eq (Pi.single 0 (1 : ℂ))]
    have hu_ne : J.unit i j y ≠ 0 := by
      intro h0
      have h1 := hpull_v (eA (eB.symm (Pi.single 0 (1 : ℂ))))
      rw [hDF_eq, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply,
        s31b2b1a2_p81_e0, h0, zero_mul] at h1
      exact one_ne_zero h1
    have hyU : y ∈ C_A.U i := (hA.2.1 i _).2 (hA.2.2.2.2.1 _ i hi)
    have hy'U : atlasCoord C_Bbar.phi (J.f (i, y)) j ∈ C_Bbar.U j := by
      rw [hy'_eq]; exact (hAB.2.1 j _).2 (hAB.2.2.2.2.1 _ j hj)
    refine ⟨hu_ne, fun v => ?_⟩
    rw [hAlphaA i y hyU, hAlphaB j _ hy'U]; exact hpull_v v
  -- Step 3: Unit cocycle
  have hUnit_cocycle : ∀ (i1 i2 j1 j2 : ι) (y1 y2 : P9Pt),
      y1 ∈ J.Vsrc i1 → y2 ∈ J.Vsrc i2 → AtlasSame C_A.O C_A.phi (i1, y1) (i2, y2) →
      AtlasInChart C_Bbar.O (J.f (i1, y1)) j1 → AtlasInChart C_Bbar.O (J.f (i2, y2)) j2 →
      let y'1 := atlasCoord C_Bbar.phi (J.f (i1, y1)) j1
      J.unit i2 j2 y2 * C_A.c i1 i2 y1 = C_Bbar.c j1 j2 y'1 * J.unit i1 j1 y1 := by
    intro i1 i2 j1 j2 y1 y2 hy1V hy2V hsame hj1 hj2
    obtain ⟨c1, w1, hw1, hi1, hy1⟩ := (hJ_Vsrc i1 y1).mp hy1V
    obtain ⟨c2, w2, hw2, hi2, hy2⟩ := (hJ_Vsrc i2 y2).mp hy2V
    set y'1 := atlasCoord C_Bbar.phi (J.f (i1, y1)) j1
    have hj1_B := (s31b2b1a2_atlasSame_inChart hAB (hJ_f_same c1 w1 hw1 i1 y1 hi1 hy1) j1).1.mp hj1
    have hj2_B := (s31b2b1a2_atlasSame_inChart hAB (hJ_f_same c2 w2 hw2 i2 y2 hi2 hy2) j2).1.mp hj2
    have hcp1 := (hContact_all c1 w1 hw1 i1 j1 hi1 hj1_B).2; rw [hy1] at hcp1
    have hcp2 := (hContact_all c2 w2 hw2 i2 j2 hi2 hj2_B).2; rw [hy2] at hcp2
    have hsame_f := hJ_f_resp (i1, y1) (i2, y2) hy1V hy2V hsame
    have hO_B : y'1 ∈ C_Bbar.O j1 j2 := by
      have hj2_f1 := (s31b2b1a2_atlasSame_inChart hAB hsame_f j2).1.mpr hj2
      exact (hAB.2.2.2.2.2.2.1 j1 _ j2 _ (hAB.2.2.2.2.1 _ j1 hj1) (by rwa [hAB.2.2.2.2.2.1 _ j1 _ hj1])).1
    have hφA_d : DifferentiableAt ℂ (C_A.phi i1 i2) y1 :=
      (hA.2.2.2.1 i1 i2).differentiableAt ((hA.2.1 i1 i2).1.mem_nhds hsame.1)
    have hφB_d : DifferentiableAt ℂ (C_Bbar.phi j1 j2) y'1 :=
      (hAB.2.2.2.1 j1 j2).differentiableAt ((hAB.2.1 j1 j2).1.mem_nhds hO_B)
    obtain ⟨hev1, hf1_an, _⟩ := hJ_fu_an c1 w1 hw1 i1 j1 hi1 hj1_B; rw [hy1] at hev1 hf1_an
    obtain ⟨hev2, hf2_an, _⟩ := hJ_fu_an c2 w2 hw2 i2 j2 hi2 hj2_B; rw [hy2] at hev2 hf2_an
    have hf1_d := hf1_an.differentiableAt; have hf2_d := hf2_an.differentiableAt
    have hev_comm : (fun y' => atlasCoord C_Bbar.phi (J.f (i2, C_A.phi i1 i2 y')) j2) =ᶠ[𝓝 y1]
        (fun y' => C_Bbar.phi j1 j2 (atlasCoord C_Bbar.phi (J.f (i1, y')) j1)) := by
      filter_upwards [(hA.2.1 i1 i2).1.mem_nhds hsame.1, hev1,
        hφA_d.continuousAt.preimage_mem_nhds (by rw [hsame.2]; exact hev2),
        hf1_d.continuousAt.preimage_mem_nhds ((hAB.2.1 j1 j2).1.mem_nhds hO_B)]
        with y' hO1 ⟨hy'V1, hj1'⟩ ⟨hy'V2, _⟩ hOB'
      have hsf' := hJ_f_resp (i1, y') (i2, C_A.phi i1 i2 y') hy'V1 hy'V2 ⟨hO1, rfl⟩
      have htr := hAB.2.2.2.2.2.2.1 _ j1 j2 _ hj1' hOB'
      rw [(s31b2b1a2_atlasSame_inChart hAB hsf' j2).2 htr.1 |>.symm]; exact htr.2.symm
    have hfd_eq := congrArg (fun L : P9Pt →L[ℂ] P9Pt => L (Pi.single 0 (1 : ℂ))) (hev_comm.fderiv_eq (𝕜 := ℂ))
    have hL1 : fderiv ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i2, C_A.phi i1 i2 y')) j2) y1 =
        (fderiv ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i2, y')) j2) y2).comp (fderiv ℂ (C_A.phi i1 i2) y1) := by
      have h2' : HasFDerivAt (fun y' => atlasCoord C_Bbar.phi (J.f (i2, y')) j2)
          (fderiv ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i2, y')) j2) y2) (C_A.phi i1 i2 y1) := by
        rw [hsame.2]; exact hf2_d.hasFDerivAt
      exact (h2'.comp y1 hφA_d.hasFDerivAt).fderiv
    have hL2 : fderiv ℂ (fun y' => C_Bbar.phi j1 j2 (atlasCoord C_Bbar.phi (J.f (i1, y')) j1)) y1 =
        (fderiv ℂ (C_Bbar.phi j1 j2) y'1).comp (fderiv ℂ (fun y' => atlasCoord C_Bbar.phi (J.f (i1, y')) j1) y1) :=
      (hφB_d.hasFDerivAt.comp y1 hf1_d.hasFDerivAt).fderiv
    rw [hL1, hL2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hfd_eq
    have hval2 : atlasCoord C_Bbar.phi (J.f (i2, y2)) j2 = C_Bbar.phi j1 j2 y'1 := by
      have h0 : atlasCoord C_Bbar.phi (J.f (i2, C_A.phi i1 i2 y1)) j2 = C_Bbar.phi j1 j2 y'1 := hev_comm.self_of_nhds
      rwa [hsame.2] at h0
    have h1 := congrArg (C_Bbar.alpha j2 (atlasCoord C_Bbar.phi (J.f (i2, y2)) j2)) hfd_eq
    have hconA' := hConA.2.2.2.2 i1 i2 y1 hsame.1 (Pi.single 0 (1 : ℂ))
    rw [hsame.2] at hconA'
    rw [hcp2, hconA', hval2, hConB.2.2.2.2 j1 j2 y'1 hO_B, hcp1] at h1
    rw [hAlphaA i1 y1 ((hA.2.1 i1 i2).2 hsame.1), s31b2b1a2_p81_e0, mul_one, mul_one] at h1
    exact h1
  -- Step 4: Path-independence of shiftVia via radial hit-path continuation & clopen disc identity
  have hShiftVia_indep : ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
      w ∈ VSmall r_v c → w' ∈ VSmall r_v d →
      AtlasSame C_A.O C_A.phi (H_A c w) (H_A d w') →
      ∀ i j : ι, AtlasInChart C_A.O (H_A c w) i → AtlasInChart C_Bbar.O (H_B_c c w) j →
        let y := atlasCoord C_A.phi (H_A c w) i
        τH_B_c c w j - (J.unit i j y)⁻¹ * τH_A c w i =
          τH_B_c d w' j - (J.unit i j y)⁻¹ * τH_A d w' i := by
    intro c d w w' hw hw' hsame_ww'
    have hhit_ww' := (hHA_hit c d w w' (hVSmall_sub_VBig c hw) (hVSmall_sub_VBig d hw')).mp hsame_ww'
    obtain ⟨w_path, hwp_an, hwp_1, hwp_spec⟩ := hHA_rad c d w w' hw hw' hhit_ww'
    have hrad_in : ∀ t ∈ Metric.closedBall (0 : ℂ) 1, s31b2b1a2_radScale t w ∈ VSmall r_v c := fun t ht => by
      have ht1 : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
      refine ⟨?_, hw.2.1, hw.2.2⟩
      rw [s31b2b1a2_hitBase_radScale, norm_smul]
      calc ‖t‖ * ‖hitBase c w‖ ≤ 1 * ‖hitBase c w‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
        _ = ‖hitBase c w‖ := one_mul _
        _ < r_v := hw.1
    have hsame_t : ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
        AtlasSame C_A.O C_A.phi (H_A c (s31b2b1a2_radScale t w)) (H_A d (w_path t)) ∧
        AtlasSame C_Bbar.O C_Bbar.phi (H_B_c c (s31b2b1a2_radScale t w)) (H_B_c d (w_path t)) := fun t ht => by
      have hA_t := (hHA_hit c d (s31b2b1a2_radScale t w) (w_path t)
        (hVSmall_sub_VBig c (hrad_in t ht)) (hwp_spec t ht).1).mpr (hwp_spec t ht).2
      exact ⟨hA_t, (hSame_iff c d _ _ (hVSmall_sub_VBig c (hrad_in t ht)) (hwp_spec t ht).1).mp hA_t⟩
    let Δ : ℂ → ι → ι → ℂ := fun t i j =>
      let y := atlasCoord C_A.phi (H_A c (s31b2b1a2_radScale t w)) i
      (τH_B_c c (s31b2b1a2_radScale t w) j - τH_B_c d (w_path t) j) -
        (J.unit i j y)⁻¹ * (τH_A c (s31b2b1a2_radScale t w) i - τH_A d (w_path t) i)
    have hΔ_chg : ∀ t ∈ Metric.closedBall (0 : ℂ) 1, ∀ i1 i2 j1 j2 : ι,
        AtlasInChart C_A.O (H_A c (s31b2b1a2_radScale t w)) i1 →
        AtlasInChart C_A.O (H_A c (s31b2b1a2_radScale t w)) i2 →
        AtlasInChart C_Bbar.O (H_B_c c (s31b2b1a2_radScale t w)) j1 →
        AtlasInChart C_Bbar.O (H_B_c c (s31b2b1a2_radScale t w)) j2 →
        Δ t i2 j2 = (C_Bbar.c j1 j2 (atlasCoord C_Bbar.phi (H_B_c c (s31b2b1a2_radScale t w)) j1))⁻¹ * Δ t i1 j1 := by
      intro t ht i1 i2 j1 j2 hi1 hi2 hj1 hj2
      set wt := s31b2b1a2_radScale t w
      have hwt_v := hrad_in t ht; have hwp_b := (hwp_spec t ht).1
      have ⟨hsAt, hsBt⟩ := hsame_t t ht
      have hi1' := (s31b2b1a2_atlasSame_inChart hA hsAt i1).1.mp hi1
      have hi2' := (s31b2b1a2_atlasSame_inChart hA hsAt i2).1.mp hi2
      have hj1' := (s31b2b1a2_atlasSame_inChart hAB hsBt j1).1.mp hj1
      have hj2' := (s31b2b1a2_atlasSame_inChart hAB hsBt j2).1.mp hj2
      have hcoordA : atlasCoord C_A.phi (H_A d (w_path t)) i1 = atlasCoord C_A.phi (H_A c wt) i1 :=
        ((s31b2b1a2_atlasSame_inChart hA hsAt i1).2 hi1).symm
      have hcoordB : atlasCoord C_Bbar.phi (H_B_c d (w_path t)) j1 = atlasCoord C_Bbar.phi (H_B_c c wt) j1 :=
        ((s31b2b1a2_atlasSame_inChart hAB hsBt j1).2 hj1).symm
      have hτA1 := hHA_tor c wt (hVSmall_sub_VBig c hwt_v) i1 i2 hi1 hi2
      have hτA2 := hHA_tor d (w_path t) hwp_b i1 i2 hi1' hi2'
      have hτB1 := hHBc_tor c wt (hVSmall_sub_VBig c hwt_v) j1 j2 hj1 hj2
      have hτB2 := hHBc_tor d (w_path t) hwp_b j1 j2 hj1' hj2'
      rw [hcoordA] at hτA2; rw [hcoordB] at hτB2
      set y1 := atlasCoord C_A.phi (H_A c wt) i1
      set y2 := atlasCoord C_A.phi (H_A c wt) i2
      have hsame12 : AtlasSame C_A.O C_A.phi (i1, y1) (i2, y2) :=
        s31b2b1a2_atlasSame_trans hA
          (s31b2b1a2_atlasSame_symm hA (⟨hi1, rfl⟩ : AtlasSame C_A.O C_A.phi (H_A c wt) (i1, y1)))
          (⟨hi2, rfl⟩ : AtlasSame C_A.O C_A.phi (H_A c wt) (i2, y2))
      have hj1_f := (s31b2b1a2_atlasSame_inChart hAB (hJ_f_same c wt hwt_v i1 y1 hi1 rfl) j1).1.mpr hj1
      have hj2_f := (s31b2b1a2_atlasSame_inChart hAB (hJ_f_same c wt hwt_v i2 y2 hi2 rfl) j2).1.mpr hj2
      have huc := hUnit_cocycle i1 i2 j1 j2 y1 y2 ((hJ_Vsrc i1 y1).mpr ⟨c, wt, hwt_v, hi1, rfl⟩)
        ((hJ_Vsrc i2 y2).mpr ⟨c, wt, hwt_v, hi2, rfl⟩) hsame12 hj1_f hj2_f
      have hy'1_eq : atlasCoord C_Bbar.phi (J.f (i1, y1)) j1 = atlasCoord C_Bbar.phi (H_B_c c wt) j1 :=
        (s31b2b1a2_atlasSame_inChart hAB (hJ_f_same c wt hwt_v i1 y1 hi1 rfl) j1).2 hj1_f
      rw [hy'1_eq] at huc
      have huc_inv : (J.unit i2 j2 y2)⁻¹ * (C_A.c i1 i2 y1)⁻¹ =
          (C_Bbar.c j1 j2 (atlasCoord C_Bbar.phi (H_B_c c wt) j1))⁻¹ * (J.unit i1 j1 y1)⁻¹ := by
        rw [← mul_inv, huc, mul_inv]
      dsimp only [Δ]; rw [hτA1, hτA2, hτB1, hτB2]
      calc _ = (C_Bbar.c j1 j2 (atlasCoord C_Bbar.phi (H_B_c c wt) j1))⁻¹ *
              (τH_B_c c wt j1 - τH_B_c d (w_path t) j1) -
            ((J.unit i2 j2 y2)⁻¹ * (C_A.c i1 i2 y1)⁻¹) * (τH_A c wt i1 - τH_A d (w_path t) i1) := by ring
        _ = _ := by rw [huc_inv]; ring
    have hΔ_an : ∀ t ∈ Metric.closedBall (0 : ℂ) 1, ∀ i j : ι,
        AtlasInChart C_A.O (H_A c (s31b2b1a2_radScale t w)) i →
        AtlasInChart C_Bbar.O (H_B_c c (s31b2b1a2_radScale t w)) j →
        AnalyticAt ℂ (fun s => Δ s i j) t := by
      intro t ht i j hi hj
      set wt := s31b2b1a2_radScale t w
      have hwt_v := hrad_in t ht; have hwp_b := (hwp_spec t ht).1
      have ⟨hsAt, hsBt⟩ := hsame_t t ht
      have hi' := (s31b2b1a2_atlasSame_inChart hA hsAt i).1.mp hi
      have hj' := (s31b2b1a2_atlasSame_inChart hAB hsBt j).1.mp hj
      have hr_an := s31b2b1a2_radScale_an w t; have hwp_t := hwp_an t ht
      have hτA1_an := ((hHA_an c wt (hVSmall_sub_VBig c hwt_v)).2 i hi).2.2.1.comp_of_eq hr_an rfl
      have hτA2_an := ((hHA_an d (w_path t) hwp_b).2 i hi').2.2.1.comp_of_eq hwp_t rfl
      have hτB1_an := ((hHBc_an c wt (hVSmall_sub_VBig c hwt_v)).2 j hj).2.2.1.comp_of_eq hr_an rfl
      have hτB2_an := ((hHBc_an d (w_path t) hwp_b).2 j hj').2.2.1.comp_of_eq hwp_t rfl
      have hy_an := ((hHA_an c wt (hVSmall_sub_VBig c hwt_v)).2 i hi).2.1.comp_of_eq hr_an rfl
      have hu_an := (hJ_fu_an c wt hwt_v i j hi hj).2.2.comp_of_eq hy_an rfl
      have hu_ne := (hContact_all c wt hwt_v i j hi hj).1
      exact (hτB1_an.sub hτB2_an).sub ((hu_an.inv hu_ne).mul (hτA1_an.sub hτA2_an))
    have hhb_wp0 : hitBase d (w_path 0) = 0 := by
      obtain ⟨s0, τ0, hhit0⟩ := (hwp_spec 0 (Metric.mem_closedBall_self zero_le_one)).2
      exact (s31b2b1a2_zero_hit_time_eq_zero (c := c) (w₀ := s31b2b1a2_radScale 0 w) hHitA hre_lt
        (by rw [s31b2b1a2_hitBase_radScale, zero_smul])
        (by simpa [s31b2b1a2_radScale] using hw.2.1) (by simpa [s31b2b1a2_radScale] using hw.2.2)
        (hwp_spec 0 (Metric.mem_closedBall_self zero_le_one)).1 hhit0).2
    let P_Δ : ℂ → Prop := fun t =>
      ∀ i j : ι, AtlasInChart C_A.O (H_A c (s31b2b1a2_radScale t w)) i →
        AtlasInChart C_Bbar.O (H_B_c c (s31b2b1a2_radScale t w)) j → Δ t i j = 0
    have hPΔ_0 : ∀ᶠ t in 𝓝 (0 : ℂ), P_Δ t := by
      set w0 := s31b2b1a2_radScale 0 w
      have hhb0 : hitBase c w0 = 0 := by rw [s31b2b1a2_hitBase_radScale, zero_smul]
      have hw03 : ‖w0 3‖ < 5 / 4 := by simpa [w0, s31b2b1a2_radScale] using hw.2.1
      have hw04 : ‖w0 4‖ < 5 / 4 := by simpa [w0, s31b2b1a2_radScale] using hw.2.2
      obtain ⟨⟨i0, y0⟩, hsame0, hy0V, _⟩ :=
        (hhpt_match c w0 (by rw [hhb0, norm_zero]; exact hrnear_pos) (by linarith) (by linarith)).1
      let j0 := (H_B_c c w0).1
      have hw0_v := hrad_in 0 (Metric.mem_closedBall_self zero_le_one)
      have hj0 : AtlasInChart C_Bbar.O (H_B_c c w0) j0 :=
        (s31b2b1a2_atlasSame_refl hAB (hHBc_an c w0 (hVSmall_sub_VBig c hw0_v)).1).1
      obtain ⟨hevA0, hA0_an, _, _, _⟩ := (hHA_an c w0 (hVSmall_sub_VBig c hw0_v)).2 i0 hsame0.1
      obtain ⟨hevB0, _, _, _, _⟩ := (hHBc_an c w0 (hVSmall_sub_VBig c hw0_v)).2 j0 hj0
      have hr_c := (s31b2b1a2_radScale_an w 0).continuousAt
      have hwp_c := (hwp_an 0 (Metric.mem_closedBall_self zero_le_one)).continuousAt
      have hy_c := (hA0_an.comp_of_eq (s31b2b1a2_radScale_an w 0) rfl).continuousAt
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one,
        hr_c.preimage_mem_nhds ((s31b2b1a2_isOpen_VBox (min r_near r_v) (5 / 4) c).mem_nhds
          ⟨by rw [hhb0, norm_zero]; exact lt_min hrnear_pos hrv_pos, hw03, hw04⟩),
        hwp_c.preimage_mem_nhds ((s31b2b1a2_isOpen_VBox r_near (3 / 2) d).mem_nhds
          ⟨by rw [hhb_wp0, norm_zero]; exact hrnear_pos, (hwp_spec 0 (Metric.mem_closedBall_self zero_le_one)).1.2.1,
           (hwp_spec 0 (Metric.mem_closedBall_self zero_le_one)).1.2.2⟩),
        hr_c.tendsto.eventually hevA0, hr_c.tendsto.eventually hevB0,
        hy_c.preimage_mem_nhds ((hhpt_comp.2.2.2.1.1 i0).1.mem_nhds
          (by change atlasCoord C_A.phi (H_A c w0) i0 ∈ h_pt.Vsrc i0
              rw [show atlasCoord C_A.phi (H_A c w0) i0 = y0 from hsame0.2]; exact hy0V))]
        with t ht_ball hrt_sm hwp_nr hi0t hj0t hy0t_V
      have ht_cl : t ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall ht_ball
      have ⟨hsAt, hsBt⟩ := hsame_t t ht_cl
      have hΔ0 : Δ t i0 j0 = 0 := by
        have hu_eq := ((hf_eq_hpt_near c (s31b2b1a2_radScale t w) hrt_sm i0 hi0t hy0t_V).2 j0 hj0t).2
        have hm1 := ((hhpt_match c (s31b2b1a2_radScale t w) (lt_of_lt_of_le hrt_sm.1 (min_le_left _ _))
          (by linarith [hrt_sm.2.1]) (by linarith [hrt_sm.2.2])).2 i0 hi0t hy0t_V).2 j0 hj0t
        have hi0t' := (s31b2b1a2_atlasSame_inChart hA hsAt i0).1.mp hi0t
        have hj0t' := (s31b2b1a2_atlasSame_inChart hAB hsBt j0).1.mp hj0t
        have hcoordA : atlasCoord C_A.phi (H_A d (w_path t)) i0 =
            atlasCoord C_A.phi (H_A c (s31b2b1a2_radScale t w)) i0 :=
          ((s31b2b1a2_atlasSame_inChart hA hsAt i0).2 hi0t).symm
        have hm2 := ((hhpt_match d (w_path t) hwp_nr.1 hwp_nr.2.1 hwp_nr.2.2).2 i0 hi0t' (by rwa [hcoordA])).2 j0 hj0t'
        rw [hcoordA] at hm2; dsimp only [Δ]; rw [hu_eq, hm1, hm2]; ring
      intro i j hi hj; rw [hΔ_chg t ht_cl i0 i j0 j hi0t hi hj0t hj, hΔ0, mul_zero]
    have hPΔ_ball : ∀ t ∈ Metric.ball (0 : ℂ) 1, P_Δ t := by
      refine s31b2b1a2_clopen_identity Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
        (Metric.mem_ball_self zero_lt_one) hPΔ_0 fun t ht => ?_
      have ht_cl : t ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall ht
      set wt := s31b2b1a2_radScale t w
      have hwt_v := hrad_in t ht_cl
      let i0 := (H_A c wt).1; let j0 := (H_B_c c wt).1
      have hi0 : AtlasInChart C_A.O (H_A c wt) i0 :=
        (s31b2b1a2_atlasSame_refl hA (hHA_an c wt (hVSmall_sub_VBig c hwt_v)).1).1
      have hj0 : AtlasInChart C_Bbar.O (H_B_c c wt) j0 :=
        (s31b2b1a2_atlasSame_refl hAB (hHBc_an c wt (hVSmall_sub_VBig c hwt_v)).1).1
      have hr_c := (s31b2b1a2_radScale_an w t).continuousAt
      have hev_t : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball (0 : ℂ) 1 ∧
          AtlasInChart C_A.O (H_A c (s31b2b1a2_radScale s w)) i0 ∧
          AtlasInChart C_Bbar.O (H_B_c c (s31b2b1a2_radScale s w)) j0 ∧
          AnalyticAt ℂ (fun u => Δ u i0 j0) s := by
        filter_upwards [Metric.isOpen_ball.mem_nhds ht,
          hr_c.tendsto.eventually ((hHA_an c wt (hVSmall_sub_VBig c hwt_v)).2 i0 hi0).1,
          hr_c.tendsto.eventually ((hHBc_an c wt (hVSmall_sub_VBig c hwt_v)).2 j0 hj0).1,
          (hΔ_an t ht_cl i0 j0 hi0 hj0).eventually_analyticAt] with s h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      obtain ⟨r_t, hrt_pos, hrt⟩ := Metric.eventually_nhds_iff.mp hev_t
      refine ⟨Metric.ball t r_t, Unit, fun _ s => Δ s i0 j0, Metric.isOpen_ball, Metric.mem_ball_self hrt_pos,
        fun s hs => (hrt hs).1, fun _ s hs => (hrt hs).2.2.2, fun s hs => ?_⟩
      obtain ⟨hs_b, hi0s, hj0s, _⟩ := hrt hs
      exact ⟨fun hP _ => hP i0 j0 hi0s hj0s, fun h0 i j hi hj => by
        have h0s : Δ s i0 j0 = 0 := h0 ()
        rw [hΔ_chg s (Metric.ball_subset_closedBall hs_b) i0 i j0 j hi0s hi hj0s hj, h0s, mul_zero]⟩
    intro i j hi hj
    have hi1 : AtlasInChart C_A.O (H_A c (s31b2b1a2_radScale 1 w)) i := by rwa [s31b2b1a2_radScale_one]
    have hj1 : AtlasInChart C_Bbar.O (H_B_c c (s31b2b1a2_radScale 1 w)) j := by rwa [s31b2b1a2_radScale_one]
    have hΔ_cont : ContinuousAt (fun t => Δ t i j) 1 := (hΔ_an 1 (by simp) i j hi1 hj1).continuousAt
    let seq : ℕ → ℂ := fun n => (((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ)
    have hseq_tend : Tendsto seq atTop (𝓝 (1 : ℂ)) := by
      have hr_tend : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
        have h1 : ∀ n : ℕ, ((n : ℝ) + 1) / ((n : ℝ) + 2) = 1 - 1 / ((n : ℝ) + 2) := fun n => by
          have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          field_simp [hpos.ne']; ring
        have hr1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 ((1 : ℝ) - 0)) :=
          tendsto_const_nhds.sub (by
            have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            exact (h0.comp (tendsto_add_atTop_nat 1)).congr fun n => by
              dsimp only [Function.comp_apply]
              rw [show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring])
        rw [sub_zero] at hr1
        simpa [h1] using hr1
      simpa [seq, Function.comp_def] using (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp hr_tend
    have hseq_ball : ∀ n : ℕ, seq n ∈ Metric.ball (0 : ℂ) 1 := fun n => by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_lt_one (by positivity)]; linarith
    have hr_c1 := (s31b2b1a2_radScale_an w 1).continuousAt
    have hev_0 : ∀ᶠ n in atTop, Δ (seq n) i j = 0 := by
      filter_upwards [(hr_c1.tendsto.comp hseq_tend).eventually
          ((hHA_an c (s31b2b1a2_radScale 1 w) (hVSmall_sub_VBig c (by rwa [s31b2b1a2_radScale_one]))).2 i hi1).1,
        (hr_c1.tendsto.comp hseq_tend).eventually
          ((hHBc_an c (s31b2b1a2_radScale 1 w) (hVSmall_sub_VBig c (by rwa [s31b2b1a2_radScale_one]))).2 j hj1).1]
        with n hni hnj
      exact hPΔ_ball (seq n) (hseq_ball n) i j hni hnj
    have hΔ1 : Δ 1 i j = 0 :=
      tendsto_nhds_unique (hΔ_cont.tendsto.comp hseq_tend) (tendsto_const_nhds.congr' (hev_0.mono fun _ h => h.symm))
    dsimp only [Δ] at hΔ1; rw [s31b2b1a2_radScale_one, hwp_1] at hΔ1; linear_combination hΔ1
  -- Step 5: Deduce shift formula, shift cocycle, sky+tau near 0, and full IsCalibratedAffineComparison
  have hShift_eq_via : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall r_v c →
      ∀ i j : ι, AtlasInChart C_A.O (H_A c w) i → AtlasInChart C_Bbar.O (H_B_c c w) j →
        let y := atlasCoord C_A.phi (H_A c w) i
        J.shift i j y = τH_B_c c w j - (J.unit i j y)⁻¹ * τH_A c w i := by
    intro c w hw i j hi hj y
    obtain ⟨c0, w0, hw0, hi0, hy0, hshift_eq⟩ := hJ_shift_def i j y ((hJ_Vsrc i y).mpr ⟨c, w, hw, hi, rfl⟩)
    rw [hshift_eq]
    have hsame0 : AtlasSame C_A.O C_A.phi (H_A c w) (H_A c0 w0) :=
      s31b2b1a2_atlasSame_trans hA
        (⟨hi, rfl⟩ : AtlasSame C_A.O C_A.phi (H_A c w) (i, y))
        (s31b2b1a2_atlasSame_symm hA (⟨hi0, hy0⟩ : AtlasSame C_A.O C_A.phi (H_A c0 w0) (i, y)))
    exact (hShiftVia_indep c c0 w w0 hw hw0 hsame0 i j hi hj).symm
  have hShift_cocycle : ∀ (i1 i2 j1 j2 : ι) (y1 y2 : P9Pt),
      y1 ∈ J.Vsrc i1 → y2 ∈ J.Vsrc i2 → AtlasSame C_A.O C_A.phi (i1, y1) (i2, y2) →
      AtlasInChart C_Bbar.O (J.f (i1, y1)) j1 → AtlasInChart C_Bbar.O (J.f (i2, y2)) j2 →
      let y'1 := atlasCoord C_Bbar.phi (J.f (i1, y1)) j1
      (J.unit i2 j2 y2)⁻¹ * C_A.a i1 i2 y1 + J.shift i2 j2 y2 =
        (C_Bbar.c j1 j2 y'1)⁻¹ * J.shift i1 j1 y1 + C_Bbar.a j1 j2 y'1 := by
    intro i1 i2 j1 j2 y1 y2 hy1V hy2V hsame hj1 hj2
    obtain ⟨c, w, hw, hi1, hy1⟩ := (hJ_Vsrc i1 y1).mp hy1V
    have h12 := s31b2b1a2_atlasSame_trans hA
      (⟨hi1, hy1⟩ : AtlasSame C_A.O C_A.phi (H_A c w) (i1, y1)) hsame
    have hi2 : AtlasInChart C_A.O (H_A c w) i2 := h12.1
    have hy2_eq : atlasCoord C_A.phi (H_A c w) i2 = y2 := h12.2
    have hsf1 := hJ_f_same c w hw i1 y1 hi1 hy1
    have hsf2 := hJ_f_same c w hw i2 y2 hi2 hy2_eq
    have hj1_B := (s31b2b1a2_atlasSame_inChart hAB hsf1 j1).1.mp hj1
    have hj2_B := (s31b2b1a2_atlasSame_inChart hAB hsf2 j2).1.mp hj2
    have hs1 := hShift_eq_via c w hw i1 j1 hi1 hj1_B; rw [hy1] at hs1
    have hs2 := hShift_eq_via c w hw i2 j2 hi2 hj2_B; rw [hy2_eq] at hs2
    have hτA := hHA_tor c w (hVSmall_sub_VBig c hw) i1 i2 hi1 hi2; rw [hy1] at hτA
    have hτB := hHBc_tor c w (hVSmall_sub_VBig c hw) j1 j2 hj1_B hj2_B
    have hy'1_eq : atlasCoord C_Bbar.phi (H_B_c c w) j1 = atlasCoord C_Bbar.phi (J.f (i1, y1)) j1 :=
      ((s31b2b1a2_atlasSame_inChart hAB hsf1 j1).2 hj1).symm
    rw [hy'1_eq] at hτB
    have huc := hUnit_cocycle i1 i2 j1 j2 y1 y2 hy1V hy2V hsame hj1 hj2
    have huc_inv : (J.unit i2 j2 y2)⁻¹ * (C_A.c i1 i2 y1)⁻¹ =
        (C_Bbar.c j1 j2 (atlasCoord C_Bbar.phi (J.f (i1, y1)) j1))⁻¹ * (J.unit i1 j1 y1)⁻¹ := by
      rw [← mul_inv, huc, mul_inv]
    rw [hs1, hs2, hτA, hτB]
    calc _ = (C_Bbar.c j1 j2 (atlasCoord C_Bbar.phi (J.f (i1, y1)) j1))⁻¹ * τH_B_c c w j1 +
            C_Bbar.a j1 j2 (atlasCoord C_Bbar.phi (J.f (i1, y1)) j1) -
            ((J.unit i2 j2 y2)⁻¹ * (C_A.c i1 i2 y1)⁻¹) * τH_A c w i1 := by ring
      _ = _ := by rw [huc_inv]; ring
  let W_both : ι → Set P9Pt := fun i =>
    {y ∈ h_pt.Vsrc i | ∃ (c : Bool × Bool) (w : Fin 5 → ℂ), w ∈ VSmall (min r_near r_v) c ∧
      AtlasInChart C_A.O (H_A c w) i ∧ atlasCoord C_A.phi (H_A c w) i = y}
  have hWboth_nbhd : IsAtlasNbhd C_A.U C_A.O C_A.phi W_both {q | ∃ ab1 ab2 z, q = C_A.Q 0 ab1 ab2 z} := by
    refine ⟨fun i => ⟨?_, fun y hy => (hhpt_comp.2.2.2.1.1 i).2 hy.1⟩, ?_⟩
    · rw [isOpen_iff_mem_nhds]
      intro y ⟨hy_hpt, c, w, hw_sm, hi, hy⟩
      have hw_v : w ∈ VSmall r_v c := ⟨lt_of_lt_of_le hw_sm.1 (min_le_right _ _), hw_sm.2.1, hw_sm.2.2⟩
      obtain ⟨wInv, hwInv_an, hwInv0, hev_inv⟩ := hIFT_A c w hw_v i hi; rw [hy] at hwInv_an hwInv0 hev_inv
      filter_upwards [(hhpt_comp.2.2.2.1.1 i).1.mem_nhds hy_hpt, hev_inv,
        hwInv_an.continuousAt.preimage_mem_nhds ((s31b2b1a2_isOpen_VBox (min r_near r_v) (5 / 4) c).mem_nhds (by rw [hwInv0]; exact hw_sm))]
        with y' h1 ⟨_, hi', hA', _⟩ hw'
      exact ⟨h1, c, wInv y', hw', hi', hA'⟩
    · rintro q ⟨ab1, ab2, z, rfl⟩
      obtain ⟨q1, hq1_same, hq1_V⟩ := hhpt_comp.2.2.2.1.2 _ ⟨ab1, ab2, z, rfl⟩
      obtain ⟨c, w, _, hhb, h3, h4, hsame_H⟩ := hHA_cov ab1 ab2 z
      have hw_sm : w ∈ VSmall (min r_near r_v) c :=
        ⟨by rw [hhb, norm_zero]; exact lt_min hrnear_pos hrv_pos, by linarith, by linarith⟩
      have hsame_Hq1 := s31b2b1a2_atlasSame_trans hA hsame_H hq1_same
      exact ⟨q1, hq1_same, hq1_V, c, w, hw_sm, hsame_Hq1.1, hsame_Hq1.2⟩
  have hSky_tau : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      let a' := (r1 ab1 z.1).1; let b' := (r2 ab2 z.2).1; let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
      AtlasMapsTo C_A.O C_A.phi C_Bbar.O C_Bbar.phi J.Vsrc J.f
        (C_A.Q x ab1 ab2 z) (C_Bbar.Q (J.base x) a' b' z') ∧
      ∀ (i j : ι), AtlasInChart C_A.O (C_A.Q x ab1 ab2 z) i →
        let y := atlasCoord C_A.phi (C_A.Q x ab1 ab2 z) i
        y ∈ J.Vsrc i → AtlasInChart C_Bbar.O (J.f (i, y)) j →
        AtlasInChart C_Bbar.O (C_Bbar.Q (J.base x) a' b' z') j →
        C_Bbar.tau (J.base x) a' b' z' j = (J.unit i j y)⁻¹ * C_A.tau x ab1 ab2 z i + J.shift i j y := by
    filter_upwards [hhpt_base, hhpt_comp.2.2.2.2.2.2.2.2.2.2.2.2,
      s31b2b1a2_sky_in_nbhd hObjA hWboth_nbhd, hObjA.2.2.2.2.1]
      with x hx_base ⟨r1, r2, hr12⟩ hx_W hx_tauA
    refine ⟨r1, r2, fun ab1 ab2 z => ?_⟩
    set a' := (r1 ab1 z.1).1; set b' := (r2 ab2 z.2).1; set z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
    obtain ⟨⟨i0, y0⟩, hsame0, hy0_hpt, c0, w0, hw0_sm, hi0, hy0⟩ := hx_W ab1 ab2 z
    have hw0_v : w0 ∈ VSmall r_v c0 := ⟨lt_of_lt_of_le hw0_sm.1 (min_le_right _ _), hw0_sm.2.1, hw0_sm.2.2⟩
    have hy0_Vsrc : y0 ∈ J.Vsrc i0 := (hJ_Vsrc i0 y0).mpr ⟨c0, w0, hw0_v, hi0, hy0⟩
    obtain ⟨p1, hp1_same, hp1_V, hp1_f⟩ := (hr12 ab1 ab2 z).1
    have hsame_f0_Qbar : AtlasSame C_Bbar.O C_Bbar.phi (J.f (i0, y0)) (C_Bbar.Q (J.base x) a' b' z') := by
      have h1 := (hf_eq_hpt_near c0 w0 hw0_sm i0 hi0 (by rwa [hy0])).1; rw [hy0] at h1
      have h2 := hhpt_comp.2.2.2.2.2.1.1 (i0, y0) p1 hy0_hpt hp1_V
        (s31b2b1a2_atlasSame_trans hA (s31b2b1a2_atlasSame_symm hA hsame0) hp1_same)
      rw [hx_base] at hp1_f
      exact s31b2b1a2_atlasSame_trans hAB h1 (s31b2b1a2_atlasSame_trans hAB h2 hp1_f)
    refine ⟨⟨(i0, y0), hsame0, hy0_Vsrc, hsame_f0_Qbar⟩, fun i j hi hyV hj_f hj_Qbar => ?_⟩
    set y := atlasCoord C_A.phi (C_A.Q x ab1 ab2 z) i
    have hj_f0 := (s31b2b1a2_atlasSame_inChart hAB hsame_f0_Qbar j).1.mpr hj_Qbar
    have hj_B0 := (s31b2b1a2_atlasSame_inChart hAB (hJ_f_same c0 w0 hw0_v i0 y0 hi0 hy0) j).1.mp hj_f0
    have hu0_eq : J.unit i0 j y0 = h_pt.unit i0 j y0 := by
      have := ((hf_eq_hpt_near c0 w0 hw0_sm i0 hi0 (by rwa [hy0])).2 j hj_B0).2; rwa [hy0] at this
    have hs0_eq : J.shift i0 j y0 = h_pt.shift i0 j y0 := by
      have hs_via := hShift_eq_via c0 w0 hw0_v i0 j hi0 hj_B0; rw [hy0] at hs_via
      have hm := ((hhpt_match c0 w0 (lt_of_lt_of_le hw0_sm.1 (min_le_left _ _))
        (by linarith [hw0_sm.2.1]) (by linarith [hw0_sm.2.2])).2 i0 hi0 (by rwa [hy0])).2 j hj_B0
      rw [hy0] at hm; rw [hs_via, hu0_eq, hm]; ring
    have hj_hpt0 : AtlasInChart C_Bbar.O (h_pt.f (i0, y0)) j := by
      have h1 := (hf_eq_hpt_near c0 w0 hw0_sm i0 hi0 (by rwa [hy0])).1; rw [hy0] at h1
      exact (s31b2b1a2_atlasSame_inChart hAB h1 j).1.mp hj_f0
    have hcoord0 : atlasCoord C_A.phi (C_A.Q x ab1 ab2 z) i0 = y0 := hsame0.2
    have htau_i0 := (hr12 ab1 ab2 z).2 i0 j hsame0.1 (by rwa [hcoord0]) (by rwa [hcoord0]) (by rwa [hx_base])
    rw [hcoord0, hx_base, ← hu0_eq, ← hs0_eq] at htau_i0
    have hsame_iy0 : AtlasSame C_A.O C_A.phi (i, y) (i0, y0) :=
      s31b2b1a2_atlasSame_trans hA
        (s31b2b1a2_atlasSame_symm hA (⟨hi, rfl⟩ : AtlasSame C_A.O C_A.phi (C_A.Q x ab1 ab2 z) (i, y))) hsame0
    have htauA_chg := hx_tauA.2.2.2.1 ab1 ab2 z i i0 hi hsame0.1
    have huc := hUnit_cocycle i i0 j j y y0 hyV hy0_Vsrc hsame_iy0 hj_f hj_f0
    have hsc := hShift_cocycle i i0 j j y y0 hyV hy0_Vsrc hsame_iy0 hj_f hj_f0
    have hcB_jj : C_Bbar.c j j (atlasCoord C_Bbar.phi (J.f (i, y)) j) = 1 :=
      hConB.1.2.1 j _ ((hAB.2.1 j _).2 (hAB.2.2.2.2.1 _ j hj_f))
    have haB_jj : C_Bbar.a j j (atlasCoord C_Bbar.phi (J.f (i, y)) j) = 0 :=
      hTorB.2.1 j _ ((hAB.2.1 j _).2 (hAB.2.2.2.2.1 _ j hj_f))
    dsimp only at huc hsc
    rw [hcB_jj, one_mul] at huc; rw [hcB_jj, inv_one, one_mul, haB_jj, add_zero] at hsc
    rw [htau_i0, htauA_chg]
    calc (J.unit i0 j y0)⁻¹ * ((C_A.c i i0 y)⁻¹ * C_A.tau x ab1 ab2 z i + C_A.a i i0 y) + J.shift i0 j y0
        = ((J.unit i0 j y0)⁻¹ * (C_A.c i i0 y)⁻¹) * C_A.tau x ab1 ab2 z i +
            ((J.unit i0 j y0)⁻¹ * C_A.a i i0 y + J.shift i0 j y0) := by ring
      _ = (J.unit i j y)⁻¹ * C_A.tau x ab1 ab2 z i + J.shift i j y := by rw [← mul_inv, huc, hsc]
  refine ⟨⟨hhpt_comp.1.congr hhpt_base, hhpt_base.self_of_nhds.symm.trans hhpt_comp.2.1,
    hhpt_comp.2.2.1.congr_of_eventuallyEq hhpt_base.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSky_tau⟩, hShift_eq_via⟩
  · refine ⟨fun i => ⟨?_, fun y hy => by
      obtain ⟨c, w, _, hi, hy'⟩ := (hJ_Vsrc i y).mp hy; rw [← hy']; exact (hA.2.1 i _).2 (hA.2.2.2.2.1 _ i hi)⟩, ?_⟩
    · rw [isOpen_iff_mem_nhds]; intro y hy
      obtain ⟨c, w, hw, hi, hy'⟩ := (hJ_Vsrc i y).mp hy
      obtain ⟨_, _, _, hev⟩ := hIFT_A c w hw i hi; rw [hy'] at hev
      exact hev.mono fun _ h => h.2.2.2
    · rintro q ⟨ab1, ab2, z, rfl⟩
      obtain ⟨c, w, _, hhb, h3, h4, hsame⟩ := hHA_cov ab1 ab2 z
      have hw_v : w ∈ VSmall r_v c := ⟨by rw [hhb, norm_zero]; exact hrv_pos, by linarith, by linarith⟩
      have hU := (hHA_an c w (hVSmall_sub_VBig c hw_v)).1
      exact ⟨H_A c w, s31b2b1a2_atlasSame_symm hA hsame, (hJ_Vsrc _ _).mpr ⟨c, w, hw_v,
        (s31b2b1a2_atlasSame_refl hA hU).1, (hA.2.2.1 _).2 _ hU⟩⟩
  · refine ⟨fun j => ⟨?_, fun y' hy' => by
      obtain ⟨c, w, _, hj, hy''⟩ := (hJ_Vtgt j y').mp hy'; rw [← hy'']; exact (hAB.2.1 j _).2 (hAB.2.2.2.2.1 _ j hj)⟩, ?_⟩
    · rw [isOpen_iff_mem_nhds]; intro y' hy'
      obtain ⟨c, w, hw, hj, hy''⟩ := (hJ_Vtgt j y').mp hy'
      have h := (hIFT_B c w hw j hj).1; rwa [hy''] at h
    · rintro q ⟨ab1, ab2, z, rfl⟩
      obtain ⟨c, w, hw_v, hsame_c⟩ := hHBc_cov ab1 ab2 z
      have hU := (hHBc_an c w (hVSmall_sub_VBig c hw_v)).1
      exact ⟨H_B_c c w, s31b2b1a2_atlasSame_symm hAB hsame_c, (hJ_Vtgt _ _).mpr ⟨c, w, hw_v,
        (s31b2b1a2_atlasSame_refl hAB hU).1, (hAB.2.2.1 _).2 _ hU⟩⟩
  · refine ⟨hJ_f_resp, fun ⟨i, y⟩ hy => ?_⟩
    obtain ⟨c, w, hw, hi, hy'⟩ := (hJ_Vsrc i y).mp hy
    let j := (H_B_c c w).1
    have hj : AtlasInChart C_Bbar.O (H_B_c c w) j :=
      (s31b2b1a2_atlasSame_refl hAB (hHBc_an c w (hVSmall_sub_VBig c hw)).1).1
    obtain ⟨hev, han, _⟩ := hJ_fu_an c w hw i j hi hj; rw [hy'] at hev han
    exact ⟨j, hev.mono fun _ h => h.2, han.differentiableAt⟩
  · refine ⟨hJ_fInv_resp, fun ⟨j, y'⟩ hy' => ?_⟩
    obtain ⟨c, w, hw, hj, hy''⟩ := (hJ_Vtgt j y').mp hy'
    let i := (H_A c w).1
    have hi : AtlasInChart C_A.O (H_A c w) i :=
      (s31b2b1a2_atlasSame_refl hA (hHA_an c w (hVSmall_sub_VBig c hw)).1).1
    have h := (hIFT_B c w hw j hj).2 i hi; rw [hy''] at h; exact ⟨i, h⟩
  · rintro q1 q2 ⟨p1, hp1_same, hp1_V, hp1_f⟩
    obtain ⟨c, w, hw, hi, hy⟩ := (hJ_Vsrc p1.1 p1.2).mp hp1_V
    have hsame_q2B := s31b2b1a2_atlasSame_trans hAB (s31b2b1a2_atlasSame_symm hAB hp1_f)
      (hJ_f_same c w hw p1.1 p1.2 hi hy)
    have hU := (hHBc_an c w (hVSmall_sub_VBig c hw)).1
    have hj : AtlasInChart C_Bbar.O (H_B_c c w) (H_B_c c w).1 := (s31b2b1a2_atlasSame_refl hAB hU).1
    have hcoord : atlasCoord C_Bbar.phi (H_B_c c w) (H_B_c c w).1 = (H_B_c c w).2 := (hAB.2.2.1 _).2 _ hU
    exact ⟨H_B_c c w, hsame_q2B, (hJ_Vtgt _ _).mpr ⟨c, w, hw, hj, hcoord⟩,
      s31b2b1a2_atlasSame_trans hA (hJ_fInv_same c w hw _ _ hj hcoord)
        (s31b2b1a2_atlasSame_trans hA (⟨hi, hy⟩ : AtlasSame C_A.O C_A.phi (H_A c w) p1)
          (s31b2b1a2_atlasSame_symm hA hp1_same))⟩
  · rintro q1 q2 ⟨p2, hp2_same, hp2_V, hp2_fInv⟩
    obtain ⟨c, w, hw, hj, hy'⟩ := (hJ_Vtgt p2.1 p2.2).mp hp2_V
    have hsame_q1A := s31b2b1a2_atlasSame_trans hA (s31b2b1a2_atlasSame_symm hA hp2_fInv)
      (hJ_fInv_same c w hw p2.1 p2.2 hj hy')
    have hU := (hHA_an c w (hVSmall_sub_VBig c hw)).1
    have hi : AtlasInChart C_A.O (H_A c w) (H_A c w).1 := (s31b2b1a2_atlasSame_refl hA hU).1
    have hcoord : atlasCoord C_A.phi (H_A c w) (H_A c w).1 = (H_A c w).2 := (hA.2.2.1 _).2 _ hU
    exact ⟨H_A c w, hsame_q1A, (hJ_Vsrc _ _).mpr ⟨c, w, hw, hi, hcoord⟩,
      s31b2b1a2_atlasSame_trans hAB (hJ_f_same c w hw _ _ hi hcoord)
        (s31b2b1a2_atlasSame_trans hAB (⟨hj, hy'⟩ : AtlasSame C_Bbar.O C_Bbar.phi (H_B_c c w) p2)
          (s31b2b1a2_atlasSame_symm hAB hp2_same))⟩
  · intro i j
    refine ⟨fun y ⟨hyV, hj⟩ => ?_, fun y ⟨hyV, hj⟩ => ?_⟩
    · obtain ⟨c, w, hw, hi, hy⟩ := (hJ_Vsrc i y).mp hyV
      have hjB := (s31b2b1a2_atlasSame_inChart hAB (hJ_f_same c w hw i y hi hy) j).1.mp hj
      obtain ⟨_, _, hu_an⟩ := hJ_fu_an c w hw i j hi hjB; rw [hy] at hu_an
      exact hu_an.differentiableAt.differentiableWithinAt
    · obtain ⟨c, w, hw, hi, hy⟩ := (hJ_Vsrc i y).mp hyV
      have hjB := (s31b2b1a2_atlasSame_inChart hAB (hJ_f_same c w hw i y hi hy) j).1.mp hj
      obtain ⟨wInv, hwInv_an, hwInv0, hev_inv⟩ := hIFT_A c w hw i hi; rw [hy] at hwInv_an hwInv0 hev_inv
      obtain ⟨hevB, _, hτB_an, _, _⟩ := (hHBc_an c w (hVSmall_sub_VBig c hw)).2 j hjB
      obtain ⟨_, _, hτA_an, _, _⟩ := (hHA_an c w (hVSmall_sub_VBig c hw)).2 i hi
      obtain ⟨_, _, hu_an⟩ := hJ_fu_an c w hw i j hi hjB; rw [hy] at hu_an
      have hu_ne : J.unit i j y ≠ 0 := by have := (hContact_all c w hw i j hi hjB).1; rwa [hy] at this
      have hτA_y := hτA_an.comp_of_eq hwInv_an hwInv0
      have hτB_y := hτB_an.comp_of_eq hwInv_an hwInv0
      have hev_s : J.shift i j =ᶠ[𝓝 y] fun y' => τH_B_c c (wInv y') j - (J.unit i j y')⁻¹ * τH_A c (wInv y') i := by
        filter_upwards [hev_inv, hwInv_an.continuousAt.tendsto.eventually (by rw [hwInv0]; exact hevB)]
          with y' ⟨hyw, hyi, hyA, _⟩ hyj
        have h := hShift_eq_via c (wInv y') hyw i j hyi hyj; rwa [hyA] at h
      exact ((hτB_y.sub ((hu_an.inv hu_ne).mul hτA_y)).congr hev_s.symm).differentiableAt.differentiableWithinAt
  · intro i y j hyV hj
    obtain ⟨c, w, hw, hi, hy⟩ := (hJ_Vsrc i y).mp hyV
    have hjB := (s31b2b1a2_atlasSame_inChart hAB (hJ_f_same c w hw i y hi hy) j).1.mp hj
    have h := hContact_all c w hw i j hi hjB; rwa [hy] at h
  · intro i1 i2 j1 j2 y1 y2 hy1 hy2 hsame hj1 hj2
    exact ⟨hUnit_cocycle i1 i2 j1 j2 y1 y2 hy1 hy2 hsame hj1 hj2,
      hShift_cocycle i1 i2 j1 j2 y1 y2 hy1 hy2 hsame hj1 hj2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
