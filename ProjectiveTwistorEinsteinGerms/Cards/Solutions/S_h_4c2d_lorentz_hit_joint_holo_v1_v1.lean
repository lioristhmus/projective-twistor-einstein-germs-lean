module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_joint_holo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_angular_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compared_kodaira_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Proof of S3.1b2a0b: Joint Analyticity of Hit Transitions, Disc Clopen Atlas Equality, Rank-1 Sky Independence, and Compared Contact-Kodaira Law
(`S_h_4c2d_lorentz_hit_joint_holo_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Atlas & Rank-1 Null-Spinor Helpers -/

private lemma s31b2a0b_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s31b2a0b_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (h₁.2.symm ▸ h₂.1)
  exact ⟨hm, hc.symm.trans (h₁.2.symm ▸ h₂.2)⟩

private lemma s31b2a0b_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {j : ι}
    (hs : AtlasSame O φ p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ q j = atlasCoord φ p j := by
  have hqp := s31b2a0b_atlasSame_symm hA hs
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 hqp.1 (hqp.2.symm ▸ hj)
  exact ⟨hm, hc.symm.trans (by simp only [atlasCoord, hqp.2])⟩

private lemma s31b2a0b_atlasMap_inChart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ι × P9Pt} {x : E} {j : ι}
    (hHol : ∃ i, IsAtlasHolAt O φ f x i) (hj : AtlasInChart O (f x) j) :
    IsAtlasHolAt O φ f x j := by
  obtain ⟨i, hi_ev, hi_diff⟩ := hHol
  have hxi : AtlasSame O φ (f x) (i, atlasCoord φ (f x) i) := ⟨hi_ev.self_of_nhds, rfl⟩
  have hij : atlasCoord φ (f x) i ∈ O i j := (s31b2a0b_atlasInChart_of_same hA hxi hj).1
  have hopen : IsOpen (O i j) := (hA.2.1 i j).1
  have hmem_ev : ∀ᶠ y in 𝓝 x, atlasCoord φ (f y) i ∈ O i j :=
    hi_diff.continuousAt.tendsto.eventually (hopen.mem_nhds hij)
  refine ⟨?_, ?_⟩
  · filter_upwards [hi_ev, hmem_ev] with y hyi hyij
    exact (hA.2.2.2.2.2.2.1 (f y).1 i j (f y).2 hyi hyij).1
  · have hEq : (fun y => atlasCoord φ (f y) j) =ᶠ[𝓝 x] (fun y => φ i j (atlasCoord φ (f y) i)) := by
      filter_upwards [hi_ev, hmem_ev] with y hyi hyij
      exact (hA.2.2.2.2.2.2.1 (f y).1 i j (f y).2 hyi hyij).2.symm
    have hφd : DifferentiableAt ℂ (φ i j) (atlasCoord φ (f x) i) :=
      (hA.2.2.2.1 i j).differentiableAt (hopen.mem_nhds hij)
    exact (hφd.comp x hi_diff).congr_of_eventuallyEq hEq

private lemma s31b2a0b_rank1_nullDir (v : Point)
    (hnull : metricPair FixedTangent.metric v v = 0)
    (d1 d2 : Bool) (hst : v (p1Hat d1, p1Hat d2) ≠ 0) (q : Index) :
    v q = v (p1Hat d1, p1Hat d2) *
      nullDir (d1, d2)
        (v (p1Other d1, p1Hat d2) / v (p1Hat d1, p1Hat d2),
         v (p1Hat d1, p1Other d2) / v (p1Hat d1, p1Hat d2)) q := by
  have hdet : v (0, 0) * v (1, 1) = v (0, 1) * v (1, 0) := by
    have hmp : metricPair FixedTangent.metric v v =
        2 * (v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0)) := by
      simp [metricPair, FixedTangent.metric, FixedTangent.epsilonLower, dotProduct,
        Matrix.mulVec, Fin.sum_univ_two, Fintype.sum_prod_type]
      ring
    rw [hmp] at hnull
    exact sub_eq_zero.mp ((mul_eq_zero.mp hnull).resolve_left (by norm_num))
  rcases q with ⟨a, b⟩
  by_cases ha : a = p1Hat d1 <;> by_cases hb : b = p1Hat d2
  · subst ha; subst hb; simp [nullDir, p1Spinor]
  · subst ha
    have hbo : b = p1Other d2 := by cases d2 <;> fin_cases b <;> simp_all [p1Hat, p1Other]
    subst hbo
    have hne : p1Other d2 ≠ p1Hat d2 := by cases d2 <;> decide
    simp only [nullDir, p1Spinor, ↓reduceIte, hne, one_mul]; field_simp [hst]
  · subst hb
    have hao : a = p1Other d1 := by cases d1 <;> fin_cases a <;> simp_all [p1Hat, p1Other]
    subst hao
    have hne : p1Other d1 ≠ p1Hat d1 := by cases d1 <;> decide
    simp only [nullDir, p1Spinor, ↓reduceIte, hne, mul_one]; field_simp [hst]
  · have hao : a = p1Other d1 := by cases d1 <;> fin_cases a <;> simp_all [p1Hat, p1Other]
    have hbo : b = p1Other d2 := by cases d2 <;> fin_cases b <;> simp_all [p1Hat, p1Other]
    subst hao; subst hbo
    have hne1 : p1Other d1 ≠ p1Hat d1 := by cases d1 <;> decide
    have hne2 : p1Other d2 ≠ p1Hat d2 := by cases d2 <;> decide
    simp only [nullDir, p1Spinor, hne1, hne2, ↓reduceIte]
    have hprod : v (p1Hat d1, p1Hat d2) * v (p1Other d1, p1Other d2) =
        v (p1Other d1, p1Hat d2) * v (p1Hat d1, p1Other d2) := by
      cases d1 <;> cases d2 <;> simp only [p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte] <;>
        first | linear_combination hdet | linear_combination -hdet
    field_simp [hst]; linear_combination hprod

/-! ### 2. Part 1: Joint Openness of `hitOverlap` & Joint Analyticity of `hitTransition` -/

private lemma s31b2a0b_eta_det_ne : FixedTangent.metric.det ≠ 0 := by
  have hsq : FixedTangent.metric * FixedTangent.metric = 1 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩
    fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [FixedTangent.metric, FixedTangent.epsilonLower, Matrix.mul_apply,
        Fin.sum_univ_two, Fintype.sum_prod_type]
  exact (Matrix.isUnit_det_of_right_inverse hsq).ne_zero

private lemma s31b2a0b_nullDir_eta_null (c : Bool × Bool) (z : ℂ × ℂ) :
    metricPair FixedTangent.metric (nullDir c z) (nullDir c z) = 0 := by
  simp [metricPair, FixedTangent.metric, FixedTangent.epsilonLower, nullDir, p1Spinor,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fintype.sum_prod_type]
  rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simp [p1Hat] <;> ring

private lemma s31b2a0b_hitBase_mk (d : Bool × Bool) (x : Point) (a b : ℂ)
    (hx : x (p1Hat d.1, p1Hat d.2) = 0) :
    hitBase d ![x (p1Other d.1, p1Hat d.2), x (p1Hat d.1, p1Other d.2),
      x (p1Other d.1, p1Other d.2), a, b] = x := by
  ext ⟨r1, r2⟩; rcases d with ⟨d1, d2⟩
  cases d1 <;> cases d2 <;> fin_cases r1 <;> fin_cases r2 <;>
    simp [hitBase, p1Hat, p1Other]
  all_goals simpa [p1Hat] using hx.symm

private lemma s31b2a0b_inv_mulVec_an {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q₀ : E} {M : E → Matrix Index Index ℂ} {v : E → Point}
    (hM : ∀ a b, AnalyticAt ℂ (fun q => M q a b) q₀) (hdet : (M q₀).det ≠ 0)
    (hv : AnalyticAt ℂ v q₀) :
    AnalyticAt ℂ (fun q => (M q)⁻¹.mulVec (v q)) q₀ := by
  refine AnalyticAt.pi fun a => ?_
  exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
    (AnalyticMatrixInverse.analyticAt_inverse_component M hM hdet a b).fun_mul
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) b).analyticAt _).comp hv)

private lemma s31b2a0b_hit_joint_holo
    (hHitUniq : T_4_2_hit_unique)
    {k : ℕ} {Ω_cov : Set (H1PassiveParameterV1 k)} {ρ_N r_N r_t Tm_N : ℝ}
    {gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    (hΩ_open : IsOpen Ω_cov) (_hr_t_pos : 0 < r_t) (hr_t_le : r_t ≤ r_N)
    (hF_an : ∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_cov ×ˢ Metric.ball 0 r_N))
    (hγ_an : AnalyticOnNhd ℂ γ_N (Ω_cov ×ˢ flowDom r_N 5 Tm_N))
    (hHit : ∀ p ∈ Ω_cov, IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
      (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N)
    {p₀ : H1PassiveParameterV1 k} (hp₀ : p₀ ∈ Ω_cov)
    {c d : Bool × Bool} {w₀ : Fin 5 → ℂ}
    (hov0 : w₀ ∈ hitOverlap (fun x => F_N (p₀, x)) (fun x k t => γ_N (p₀, x, k, t)) Tm_N r_t c d) :
    (∀ᶠ q : H1PassiveParameterV1 k × (Fin 5 → ℂ) in 𝓝 (p₀, w₀),
      q.2 ∈ hitOverlap (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t c d) ∧
    AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
      hitTransition (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t
        (Equiv.refl _) c d q.2) (p₀, w₀) := by
  have hHit0 := hHit p₀ hp₀
  obtain ⟨hw0_can, w'₀, hw'0_can, s₀, τ₀, hhit0⟩ := hov0
  have hhat_lb : ∀ (e : Bool × Bool) (w : Fin 5 → ℂ), w ∈ canonChart r_t e →
      (1 / 2 : ℝ) ≤ ‖canonDir (fun x => F_N (p₀, x)) e w (p1Hat e.1, p1Hat e.2)‖ := by
    intro e w hw
    have hFbd := hHit0.2.2.2.2.2.2.2.2.2.2.1 (hitBase e w) (lt_of_lt_of_le hw.1 hr_t_le)
    have hnd_hat : nullDir e (hitDir w) (p1Hat e.1, p1Hat e.2) = 1 := by simp [nullDir, p1Spinor]
    have hnd_bd : ∀ q : Index, ‖nullDir e (hitDir w) q‖ ≤ 4 := fun ⟨a, b⟩ => by
      have hsp : ∀ (f : Bool) (ζ : ℂ) (s : SpinIndex), ‖ζ‖ ≤ 2 → ‖p1Spinor f ζ s‖ ≤ 2 := by
        intro f ζ s hζ; unfold p1Spinor; split_ifs
        · norm_num
        · exact hζ
      simp only [nullDir, hitDir, norm_mul]
      calc ‖p1Spinor e.1 (w 3) a‖ * ‖p1Spinor e.2 (w 4) b‖
          ≤ 2 * 2 := mul_le_mul (hsp _ _ _ hw.2.1.le) (hsp _ _ _ hw.2.2.le) (norm_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    have hdiff : ‖canonDir (fun x => F_N (p₀, x)) e w (p1Hat e.1, p1Hat e.2) - 1‖ ≤ 16 / 100 := by
      have hsum : canonDir (fun x => F_N (p₀, x)) e w (p1Hat e.1, p1Hat e.2) - 1 =
          ∑ q : Index, (F_N (p₀, hitBase e w) (p1Hat e.1, p1Hat e.2) q -
            (1 : Matrix Index Index ℂ) (p1Hat e.1, p1Hat e.2) q) * nullDir e (hitDir w) q := by
        simp only [canonDir, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
          Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, hnd_hat]
      rw [hsum]
      calc ‖∑ q : Index, (F_N (p₀, hitBase e w) (p1Hat e.1, p1Hat e.2) q -
              (1 : Matrix Index Index ℂ) (p1Hat e.1, p1Hat e.2) q) * nullDir e (hitDir w) q‖
          ≤ ∑ q : Index, ‖(F_N (p₀, hitBase e w) (p1Hat e.1, p1Hat e.2) q -
              (1 : Matrix Index Index ℂ) (p1Hat e.1, p1Hat e.2) q) * nullDir e (hitDir w) q‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _q : Index, (1 / 100 : ℝ) * 4 := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [norm_mul]
            exact mul_le_mul (hFbd _ q).1 (hnd_bd q) (norm_nonneg _) (by norm_num)
        _ = 16 / 100 := by simp [Fintype.card_prod]; norm_num
    have h1 := norm_sub_norm_le (1 : ℂ) (canonDir (fun x => F_N (p₀, x)) e w (p1Hat e.1, p1Hat e.2))
    rw [norm_one, norm_sub_rev] at h1
    linarith
  have hk0_lt5 : ‖canonDir (fun x => F_N (p₀, x)) c w₀‖ < 5 :=
    hHit0.2.2.2.2.2.2.2.1 c (hitBase c w₀) (hitDir w₀)
      (lt_of_lt_of_le hw0_can.1 hr_t_le) hw0_can.2.1 hw0_can.2.2
  have hs0_ne : s₀ ≠ 0 := by
    intro hs0
    have hder0 : deriv (fun t => γ_N (p₀, hitBase c w₀, canonDir (fun x => F_N (p₀, x)) c w₀, t)) τ₀ = 0 := by
      rw [hhit0.2.2, hs0, zero_smul]
    have hdiff := (hHit0.2.2.2.2.2.2.2.2.2.2.2.1 (hitBase c w₀)
      (canonDir (fun x => F_N (p₀, x)) c w₀) τ₀ (lt_of_lt_of_le hw0_can.1 hr_t_le) hk0_lt5 hhit0.1).1
    rw [hder0, zero_sub, norm_neg] at hdiff
    have hlb := le_trans (hhat_lb c w₀ hw0_can)
      (norm_le_pi_norm (canonDir (fun x => F_N (p₀, x)) c w₀) (p1Hat c.1, p1Hat c.2))
    linarith
  set c₀ : ℂ := s₀ * canonDir (fun x => F_N (p₀, x)) d w'₀ (p1Hat d.1, p1Hat d.2)
  have hc₀_ne : c₀ ≠ 0 := by
    refine mul_ne_zero hs0_ne fun h0 => ?_
    have := hhat_lb d w'₀ hw'0_can
    rw [h0, norm_zero] at this
    linarith
  let E := H1PassiveParameterV1 k × (Fin 5 → ℂ)
  let q₀ : E := (p₀, w₀)
  have hhb_an : ∀ (e : Bool × Bool) (w : Fin 5 → ℂ), AnalyticAt ℂ (hitBase e) w := by
    intro e w
    refine AnalyticAt.pi fun q => ?_
    unfold hitBase
    split_ifs
    · exact analyticAt_const
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt w
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt w
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt w
  have hnd_an : ∀ (e : Bool × Bool) (w : Fin 5 → ℂ) (q : Index),
      AnalyticAt ℂ (fun u : Fin 5 → ℂ => nullDir e (hitDir u) q) w := by
    intro e w q
    have hsp : ∀ (a : Bool) (idx : Fin 5) (s : SpinIndex),
        AnalyticAt ℂ (fun u : Fin 5 → ℂ => p1Spinor a (u idx) s) w := by
      intro a idx s; unfold p1Spinor; split_ifs
      · exact analyticAt_const
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) idx).analyticAt w
    exact (hsp e.1 3 q.1).mul (hsp e.2 4 q.2)
  have hhb_q : AnalyticAt ℂ (fun q : E => hitBase c q.2) q₀ :=
    (hhb_an c w₀).comp (analyticAt_snd (p := q₀))
  have hnd_q : ∀ b : Index, AnalyticAt ℂ (fun q : E => nullDir c (hitDir q.2) b) q₀ := fun b =>
    (hnd_an c w₀ b).comp (analyticAt_snd (p := q₀))
  let cd : E → Point := fun q => canonDir (fun x => F_N (q.1, x)) c q.2
  have hcd_an : AnalyticAt ℂ cd q₀ := by
    refine AnalyticAt.pi fun a => ?_
    simp only [canonDir, Matrix.mulVec, dotProduct]
    refine Finset.analyticAt_fun_sum Finset.univ fun b _ => AnalyticAt.fun_mul ?_ (hnd_q b)
    exact (hF_an a b (p₀, hitBase c w₀)
      ⟨hp₀, mem_ball_zero_iff.mpr (lt_of_lt_of_le hw0_can.1 hr_t_le)⟩).comp_of_eq
      ((analyticAt_fst (p := q₀)).prod hhb_q) rfl
  let toFlow : E × ℂ → H1PassiveParameterV1 k × (Point × Point × ℂ) :=
    fun qt => (qt.1.1, hitBase c qt.1.2, cd qt.1, qt.2)
  have htoFlow_an : AnalyticAt ℂ toFlow (q₀, τ₀) := by
    have h1 : AnalyticAt ℂ (fun qt : E × ℂ => qt.1.1) (q₀, τ₀) :=
      (analyticAt_fst (p := q₀)).comp_of_eq (analyticAt_fst (p := (q₀, τ₀))) rfl
    have h2 : AnalyticAt ℂ (fun qt : E × ℂ => hitBase c qt.1.2) (q₀, τ₀) :=
      hhb_q.comp_of_eq (analyticAt_fst (p := (q₀, τ₀))) rfl
    have h3 : AnalyticAt ℂ (fun qt : E × ℂ => cd qt.1) (q₀, τ₀) :=
      hcd_an.comp_of_eq (analyticAt_fst (p := (q₀, τ₀))) rfl
    exact h1.prod (h2.prod (h3.prod (analyticAt_snd (p := (q₀, τ₀)))))
  have htoFlow_mem : toFlow (q₀, τ₀) ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N :=
    ⟨hp₀, lt_of_lt_of_le hw0_can.1 hr_t_le, hk0_lt5, hhit0.1⟩
  let g_sc : E × ℂ → ℂ := fun qt => γ_N (toFlow qt) (p1Hat d.1, p1Hat d.2)
  let Φ : E × ℂ → E × ℂ := fun qt => (qt.1, g_sc qt)
  have hg_sc_an : AnalyticAt ℂ g_sc (q₀, τ₀) :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) (p1Hat d.1, p1Hat d.2)).analyticAt _).comp
      ((hγ_an _ htoFlow_mem).comp htoFlow_an)
  have hΦ_an : AnalyticAt ℂ Φ (q₀, τ₀) := analyticAt_fst.prod hg_sc_an
  set Lg : (E × ℂ) →L[ℂ] ℂ := fderiv ℂ g_sc (q₀, τ₀)
  have hLg_01 : Lg (0, 1) = c₀ := by
    have hpath : HasDerivAt (Prod.mk q₀) ((0 : E), (1 : ℂ)) τ₀ :=
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) q₀ τ₀).hasDerivAt
    have hcomp := hg_sc_an.differentiableAt.hasFDerivAt.comp_hasDerivAt τ₀ hpath
    have hderiv_g : deriv (fun t : ℂ => g_sc (q₀, t)) τ₀ = Lg (0, 1) := hcomp.deriv
    have hγ_t : HasDerivAt (fun t : ℂ => γ_N (p₀, hitBase c w₀, cd q₀, t))
        (s₀ • canonDir (fun x => F_N (p₀, x)) d w'₀) τ₀ := by
      have hdiff : DifferentiableAt ℂ (fun t : ℂ => γ_N (p₀, hitBase c w₀, cd q₀, t)) τ₀ :=
        (hγ_an _ htoFlow_mem).differentiableAt.comp τ₀
          ((differentiableAt_const p₀).prodMk
            ((differentiableAt_const (hitBase c w₀)).prodMk
              ((differentiableAt_const (cd q₀)).prodMk differentiableAt_id)))
      rw [← hhit0.2.2]
      exact hdiff.hasDerivAt
    have hproj : HasDerivAt (fun t : ℂ => γ_N (p₀, hitBase c w₀, cd q₀, t) (p1Hat d.1, p1Hat d.2))
        (s₀ * canonDir (fun x => F_N (p₀, x)) d w'₀ (p1Hat d.1, p1Hat d.2)) τ₀ := by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] using
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
          (p1Hat d.1, p1Hat d.2)).hasFDerivAt.comp_hasDerivAt τ₀ hγ_t)
    rw [← hderiv_g]
    exact hproj.deriv
  let Lq : E →L[ℂ] ℂ := Lg.comp (ContinuousLinearMap.inl ℂ E ℂ)
  have hLg_eq : ∀ x : E × ℂ, Lg x = Lq x.1 + x.2 * c₀ := fun ⟨dq, dτ⟩ => by
    have hsplit : (dq, dτ) = ContinuousLinearMap.inl ℂ E ℂ dq + dτ • ((0 : E), (1 : ℂ)) := by
      ext <;> simp
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, smul_eq_mul, hLg_01]; rfl
  let eΦ : (E × ℂ) ≃L[ℂ] (E × ℂ) :=
    { toFun := fun x => (x.1, Lq x.1 + x.2 * c₀)
      invFun := fun y => (y.1, c₀⁻¹ * (y.2 - Lq y.1))
      map_add' := fun x y => Prod.ext rfl (by simp [map_add]; ring)
      map_smul' := fun r x => Prod.ext rfl (by simp [map_smul, smul_eq_mul]; ring)
      left_inv := fun ⟨dq, dτ⟩ => Prod.ext rfl (by dsimp only; field_simp [hc₀_ne]; ring)
      right_inv := fun ⟨dq, dy⟩ => Prod.ext rfl (by dsimp only; field_simp [hc₀_ne]; ring)
      continuous_toFun := continuous_fst.prodMk ((Lq.continuous.comp continuous_fst).add
        (continuous_snd.mul continuous_const))
      continuous_invFun := continuous_fst.prodMk (continuous_const.mul
        (continuous_snd.sub (Lq.continuous.comp continuous_fst))) }
  have hΦ_der : HasFDerivAt Φ (eΦ : (E × ℂ) →L[ℂ] (E × ℂ)) (q₀, τ₀) := by
    have h1 : HasFDerivAt Φ ((ContinuousLinearMap.fst ℂ E ℂ).prod Lg) (q₀, τ₀) :=
      hasFDerivAt_fst.prodMk hg_sc_an.differentiableAt.hasFDerivAt
    have hEqL : (eΦ : (E × ℂ) →L[ℂ] (E × ℂ)) = (ContinuousLinearMap.fst ℂ E ℂ).prod Lg :=
      ContinuousLinearMap.ext fun x => Prod.ext rfl (hLg_eq x).symm
    rwa [hEqL]
  have hStrict : HasStrictFDerivAt Φ (eΦ : (E × ℂ) →L[ℂ] (E × ℂ)) (q₀, τ₀) := by
    simpa only [hΦ_der.fderiv] using hΦ_an.hasStrictFDerivAt
  let e := hStrict.toOpenPartialHomeomorph Φ
  have hsrc : (q₀, τ₀) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have he0 : e (q₀, τ₀) = (q₀, 0) := by
    refine Prod.ext rfl ?_
    change γ_N (p₀, hitBase c w₀, canonDir (fun x => F_N (p₀, x)) c w₀, τ₀) (p1Hat d.1, p1Hat d.2) = 0
    have hhit_eq : γ_N (p₀, hitBase c w₀, canonDir (fun x => F_N (p₀, x)) c w₀, τ₀) = hitBase d w'₀ :=
      hhit0.2.1
    rw [hhit_eq]; simp [hitBase]
  have hinv_an : AnalyticAt ℂ e.symm (q₀, 0) := by
    rw [← he0]; exact e.analyticAt_symm' hsrc hΦ_an hStrict.hasFDerivAt.fderiv
  let τ_loc : E → ℂ := fun q => (e.symm (q, 0)).2
  have hτ_an : AnalyticAt ℂ τ_loc q₀ :=
    (analyticAt_snd (p := e.symm (q₀, 0))).comp_of_eq
      (hinv_an.comp_of_eq (analyticAt_id.prod analyticAt_const :
        AnalyticAt ℂ (fun q : E => (q, (0 : ℂ))) q₀) rfl) rfl
  have hτ_0 : τ_loc q₀ = τ₀ := by
    have := e.left_inv hsrc; rw [he0] at this; exact congrArg Prod.snd this
  have hτ_zero_ev : ∀ᶠ q in 𝓝 q₀, g_sc (q, τ_loc q) = 0 := by
    have htgt : ∀ᶠ q : E in 𝓝 q₀, (q, (0 : ℂ)) ∈ e.target :=
      (show ContinuousAt (fun q : E => (q, (0 : ℂ))) q₀ from
        continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
        (by rw [← he0]; exact e.open_target.mem_nhds (e.map_source hsrc))
    filter_upwards [htgt] with q hq
    have hrt : Φ (e.symm (q, 0)) = (q, 0) := e.right_inv hq
    have h1 : (e.symm (q, 0)).1 = q := congrArg Prod.fst hrt
    have h2 : g_sc (e.symm (q, 0)) = 0 := congrArg Prod.snd hrt
    have heq : (q, τ_loc q) = e.symm (q, 0) := Prod.ext h1.symm rfl
    rwa [heq]
  let x_loc : E → Point := fun q => γ_N (toFlow (q, τ_loc q))
  let v_loc : E → Point := fun q =>
    fderiv ℂ γ_N (toFlow (q, τ_loc q)) (0, 0, 0, (1 : ℂ))
  have htoFlow_τ_an : AnalyticAt ℂ (fun q => toFlow (q, τ_loc q)) q₀ :=
    htoFlow_an.comp_of_eq (analyticAt_id.prod hτ_an) (Prod.ext rfl hτ_0)
  have hx_an : AnalyticAt ℂ x_loc q₀ :=
    (hγ_an _ htoFlow_mem).comp_of_eq htoFlow_τ_an (by simp [hτ_0])
  have hv_an : AnalyticAt ℂ v_loc q₀ := by
    have hfd_an : AnalyticAt ℂ (fun q => fderiv ℂ γ_N (toFlow (q, τ_loc q))) q₀ :=
      ((hγ_an _ htoFlow_mem).fderiv).comp_of_eq htoFlow_τ_an (by simp [hτ_0])
    have hev : AnalyticAt ℂ (fun L : (H1PassiveParameterV1 k × Point × Point × ℂ) →L[ℂ] Point =>
        L (0, 0, 0, (1 : ℂ))) (fderiv ℂ γ_N (toFlow (q₀, τ₀))) :=
      (ContinuousLinearMap.apply ℂ Point ((0 : H1PassiveParameterV1 k), (0 : Point), (0 : Point), (1 : ℂ))).analyticAt _
    exact hev.comp_of_eq hfd_an (by simp [hτ_0])
  have hx_0 : x_loc q₀ = hitBase d w'₀ := by
    simp only [x_loc, toFlow, hτ_0]; exact hhit0.2.1
  have hv_eq_deriv : ∀ᶠ q in 𝓝 q₀,
      v_loc q = deriv (fun t : ℂ => γ_N (q.1, hitBase c q.2, cd q, t)) (τ_loc q) := by
    have hfd_open : IsOpen (Ω_cov ×ˢ flowDom r_N 5 Tm_N) :=
      hΩ_open.prod ((isOpen_lt continuous_norm continuous_const).prod
        ((isOpen_lt continuous_norm continuous_const).prod (isOpen_lt continuous_norm continuous_const)))
    filter_upwards [htoFlow_τ_an.continuousAt.preimage_mem_nhds
      (hfd_open.mem_nhds (by simpa [hτ_0] using htoFlow_mem))] with q hq
    have hγd := (hγ_an _ hq).differentiableAt.hasFDerivAt
    have hpath : HasDerivAt (fun t : ℂ => (q.1, hitBase c q.2, cd q, t)) (0, 0, 0, (1 : ℂ)) (τ_loc q) :=
      (hasDerivAt_const (τ_loc q) q.1).prodMk
        ((hasDerivAt_const (τ_loc q) (hitBase c q.2)).prodMk
          ((hasDerivAt_const (τ_loc q) (cd q)).prodMk (hasDerivAt_id (τ_loc q))))
    exact (hγd.comp_hasDerivAt (τ_loc q) hpath).deriv.symm
  have hv_0 : v_loc q₀ = s₀ • canonDir (fun x => F_N (p₀, x)) d w'₀ := by
    rw [hv_eq_deriv.self_of_nhds, hτ_0]; exact hhit0.2.2
  have hFdet_x0 : (F_N (p₀, x_loc q₀)).det ≠ 0 := by
    have hF_orth := (hHit0.2.2.2.2.2.1.2 (x_loc q₀)
      (mem_ball_zero_iff.mpr (by rw [hx_0]; exact lt_of_lt_of_le hw'0_can.1 hr_t_le))).2.1
    intro h0
    have hdet := congrArg Matrix.det hF_orth
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
    exact s31b2a0b_eta_det_ne hdet.symm
  let u_loc : E → Point := fun q => (F_N (q.1, x_loc q))⁻¹.mulVec (v_loc q)
  have hu_an : AnalyticAt ℂ u_loc q₀ := by
    have hFx_an : ∀ a b : Index, AnalyticAt ℂ (fun q => F_N (q.1, x_loc q) a b) q₀ := fun a b =>
      (hF_an a b (p₀, x_loc q₀) ⟨hp₀, mem_ball_zero_iff.mpr
        (by rw [hx_0]; exact lt_of_lt_of_le hw'0_can.1 hr_t_le)⟩).comp_of_eq
        (analyticAt_fst.prod hx_an) rfl
    exact s31b2a0b_inv_mulVec_an hFx_an hFdet_x0 hv_an
  have hu_0 : u_loc q₀ = s₀ • nullDir d (hitDir w'₀) := by
    simp only [u_loc, hv_0, hx_0, canonDir, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by rwa [← hx_0])), Matrix.one_mulVec]
  have hu0_hat : u_loc q₀ (p1Hat d.1, p1Hat d.2) = s₀ := by
    rw [hu_0]; simp [nullDir, p1Spinor]
  let w_loc : E → Fin 5 → ℂ := fun q =>
    ![x_loc q (p1Other d.1, p1Hat d.2), x_loc q (p1Hat d.1, p1Other d.2),
      x_loc q (p1Other d.1, p1Other d.2),
      u_loc q (p1Other d.1, p1Hat d.2) / u_loc q (p1Hat d.1, p1Hat d.2),
      u_loc q (p1Hat d.1, p1Other d.2) / u_loc q (p1Hat d.1, p1Hat d.2)]
  have hw_loc_an : AnalyticAt ℂ w_loc q₀ := by
    refine AnalyticAt.pi fun j => ?_
    have hxp : ∀ r : Index, AnalyticAt ℂ (fun q => x_loc q r) q₀ := fun r =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) r).analyticAt _).comp hx_an
    have hup : ∀ r : Index, AnalyticAt ℂ (fun q => u_loc q r) q₀ := fun r =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) r).analyticAt _).comp hu_an
    have hne : u_loc q₀ (p1Hat d.1, p1Hat d.2) ≠ 0 := by rw [hu0_hat]; exact hs0_ne
    fin_cases j
    · exact hxp _
    · exact hxp _
    · exact hxp _
    · exact (hup _).div (hup _) hne
    · exact (hup _).div (hup _) hne
  have hw_loc_0 : w_loc q₀ = w'₀ := by
    have hnd_1 : nullDir d (hitDir w'₀) (p1Other d.1, p1Hat d.2) = w'₀ 3 := by
      have hne : p1Other d.1 ≠ p1Hat d.1 := by cases d.1 <;> decide
      simp [nullDir, hitDir, p1Spinor, hne]
    have hnd_2 : nullDir d (hitDir w'₀) (p1Hat d.1, p1Other d.2) = w'₀ 4 := by
      have hne : p1Other d.2 ≠ p1Hat d.2 := by cases d.2 <;> decide
      simp [nullDir, hitDir, p1Spinor, hne]
    ext j; fin_cases j
    · dsimp only [w_loc]; rw [hx_0]
      rcases d with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> simp [hitBase, p1Hat, p1Other]
    · dsimp only [w_loc]; rw [hx_0]
      rcases d with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> simp [hitBase, p1Hat, p1Other]
    · dsimp only [w_loc]; rw [hx_0]
      rcases d with ⟨d1, d2⟩; cases d1 <;> cases d2 <;> simp [hitBase, p1Hat, p1Other]
    · change u_loc q₀ (p1Other d.1, p1Hat d.2) / u_loc q₀ (p1Hat d.1, p1Hat d.2) = w'₀ 3
      rw [hu0_hat, hu_0, Pi.smul_apply, smul_eq_mul, hnd_1]; field_simp [hs0_ne]
    · change u_loc q₀ (p1Hat d.1, p1Other d.2) / u_loc q₀ (p1Hat d.1, p1Hat d.2) = w'₀ 4
      rw [hu0_hat, hu_0, Pi.smul_apply, smul_eq_mul, hnd_2]; field_simp [hs0_ne]
  have hcan_open : ∀ e : Bool × Bool, IsOpen (canonChart r_t e) := fun e => by
    have hhb_cont : Continuous (hitBase e) := by
      refine continuous_pi fun q => ?_; unfold hitBase; split_ifs <;> fun_prop
    exact (isOpen_lt (continuous_norm.comp hhb_cont) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))
  have hGood_ev : ∀ᶠ q : E in 𝓝 q₀,
      q.1 ∈ Ω_cov ∧ q.2 ∈ canonChart r_t c ∧ w_loc q ∈ canonChart r_t d ∧
      ‖τ_loc q‖ < Tm_N ∧ u_loc q (p1Hat d.1, p1Hat d.2) ≠ 0 ∧
      g_sc (q, τ_loc q) = 0 ∧
      v_loc q = deriv (fun t : ℂ => γ_N (q.1, hitBase c q.2, cd q, t)) (τ_loc q) ∧
      ‖x_loc q‖ < r_t := by
    have h1 : ∀ᶠ q : E in 𝓝 q₀, q.1 ∈ Ω_cov :=
      continuous_fst.continuousAt.preimage_mem_nhds (hΩ_open.mem_nhds hp₀)
    have h2 : ∀ᶠ q : E in 𝓝 q₀, q.2 ∈ canonChart r_t c :=
      continuous_snd.continuousAt.preimage_mem_nhds ((hcan_open c).mem_nhds hw0_can)
    have h3 : ∀ᶠ q : E in 𝓝 q₀, w_loc q ∈ canonChart r_t d :=
      hw_loc_an.continuousAt.preimage_mem_nhds (by rw [hw_loc_0]; exact (hcan_open d).mem_nhds hw'0_can)
    have h4 : ∀ᶠ q : E in 𝓝 q₀, ‖τ_loc q‖ < Tm_N :=
      (continuous_norm.continuousAt.comp hτ_an.continuousAt).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by dsimp only [Function.comp_def]; rw [hτ_0]; exact hhit0.1))
    have h5 : ∀ᶠ q : E in 𝓝 q₀, u_loc q (p1Hat d.1, p1Hat d.2) ≠ 0 :=
      (((continuous_apply (p1Hat d.1, p1Hat d.2)).continuousAt.comp hu_an.continuousAt).eventually_ne
        (by dsimp only [Function.comp_def]; rw [hu0_hat]; exact hs0_ne))
    have h6 : ∀ᶠ q : E in 𝓝 q₀, ‖x_loc q‖ < r_t :=
      (continuous_norm.continuousAt.comp hx_an.continuousAt).preimage_mem_nhds
        (isOpen_Iio.mem_nhds (by dsimp only [Function.comp_def]; rw [hx_0]; exact hw'0_can.1))
    filter_upwards [h1, h2, h3, h4, h5, hτ_zero_ev, hv_eq_deriv, h6] with q h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hHit_ev : ∀ᶠ q : E in 𝓝 q₀,
      q.2 ∈ hitOverlap (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t c d ∧
      hitTransition (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t
        (Equiv.refl _) c d q.2 = w_loc q := by
    filter_upwards [hGood_ev] with q ⟨hqΩ, hqcan, hwl_can, hτ_lt, hu_ne, hgz, hveq, hxl_lt⟩
    have hHitq := hHit q.1 hqΩ
    have hhb_wl : hitBase d (w_loc q) = x_loc q :=
      s31b2a0b_hitBase_mk d (x_loc q) _ _ hgz
    have hFdet_x : (F_N (q.1, x_loc q)).det ≠ 0 := by
      have hF_orth := (hHitq.2.2.2.2.2.1.2 (x_loc q)
        (mem_ball_zero_iff.mpr (lt_of_lt_of_le hxl_lt hr_t_le))).2.1
      intro h0
      have hdet := congrArg Matrix.det hF_orth
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
      exact s31b2a0b_eta_det_ne hdet.symm
    have hFu : (F_N (q.1, x_loc q)).mulVec (u_loc q) = v_loc q := by
      simp only [u_loc, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hFdet_x), Matrix.one_mulVec]
    have hu_null : metricPair FixedTangent.metric (u_loc q) (u_loc q) = 0 := by
      have hF_x := (hHitq.2.2.2.2.2.1.2 (x_loc q)
        (mem_ball_zero_iff.mpr (lt_of_lt_of_le hxl_lt hr_t_le))).2.1
      have hF_hb := (hHitq.2.2.2.2.2.1.2 (hitBase c q.2)
        (mem_ball_zero_iff.mpr (lt_of_lt_of_le hqcan.1 hr_t_le))).2.1
      have hcd_lt5 : ‖cd q‖ < 5 := hHitq.2.2.2.2.2.2.2.1 c (hitBase c q.2) (hitDir q.2)
        (lt_of_lt_of_le hqcan.1 hr_t_le) hqcan.2.1 hqcan.2.2
      have hcons := (hHitq.2.2.2.2.2.2.2.2.2.2.2.1 (hitBase c q.2) (cd q) (τ_loc q)
        (lt_of_lt_of_le hqcan.1 hr_t_le) hcd_lt5 hτ_lt).2
      have hηnull := s31b2a0b_nullDir_eta_null c (hitDir q.2)
      have hstep1 : metricPair FixedTangent.metric (u_loc q) (u_loc q) =
          metricPair (gN (q.1, x_loc q)) (v_loc q) (v_loc q) := by
        rw [← hF_x, ← hFu]; unfold metricPair
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      have hstep2 : metricPair (gN (q.1, hitBase c q.2)) (cd q) (cd q) = 0 := by
        rw [← hηnull, ← hF_hb]; unfold cd canonDir metricPair
        conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      rw [hstep1, hveq]
      exact hcons.trans hstep2
    have hhit_q : canonHitAt (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N
        (hitBase c q.2) (canonDir (fun x => F_N (q.1, x)) c q.2) d (w_loc q)
        (u_loc q (p1Hat d.1, p1Hat d.2)) (τ_loc q) := by
      refine ⟨hτ_lt, hhb_wl.symm, ?_⟩
      rw [← hveq, ← hFu, canonDir, hhb_wl, ← Matrix.mulVec_smul]
      congr 1; ext r
      exact s31b2a0b_rank1_nullDir (u_loc q) hu_null d.1 d.2 hu_ne r
    have hov_q : q.2 ∈ hitOverlap (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_t c d :=
      ⟨hqcan, w_loc q, hwl_can, u_loc q (p1Hat d.1, p1Hat d.2), τ_loc q, hhit_q⟩
    refine ⟨hov_q, ?_⟩
    have hEx : ∃ w' : Fin 5 → ℂ, w' ∈ canonChart r_t d ∧
        ∃ s τ : ℂ, canonHitAt (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N
          (hitBase c q.2) (canonDir (fun x => F_N (q.1, x)) c q.2) d w' s τ :=
      ⟨w_loc q, hwl_can, u_loc q (p1Hat d.1, p1Hat d.2), τ_loc q, hhit_q⟩
    obtain ⟨heps_can, s_e, τ_e, heps_hit⟩ := Classical.epsilon_spec hEx
    exact (hHitUniq (fun x => gN (q.1, x)) (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t))
      ρ_N r_N 5 Tm_N r_t Tm_N hHitq hr_t_le le_rfl c d q.2 _ (w_loc q) s_e _ τ_e (τ_loc q)
      hqcan heps_can hwl_can heps_hit hhit_q).1
  refine ⟨hHit_ev.mono fun q hq => hq.1, hw_loc_an.congr ?_⟩
  exact hHit_ev.mono fun q hq => hq.2.symm

/-! ### 3. Part 2: Complex-Disc Clopen Propagation of `AtlasSame` -/

private lemma s31b2a0b_clopen_disc_atlasSame {ι : Type} {C : CalibratedAffineTuple ι}
    (hA : IsHoloAtlas 5 C.U C.O C.phi) {R : ℝ} (hR : 0 < R)
    {f₁ f₂ : ℂ → ι × P9Pt}
    (hHol₁ : ∀ t ∈ Metric.ball (0 : ℂ) R, ∃ i, (∀ᶠ s in 𝓝 t, AtlasInChart C.O (f₁ s) i) ∧
      AnalyticAt ℂ (fun s => atlasCoord C.phi (f₁ s) i) t)
    (hHol₂ : ∀ t ∈ Metric.ball (0 : ℂ) R, ∃ j, (∀ᶠ s in 𝓝 t, AtlasInChart C.O (f₂ s) j) ∧
      AnalyticAt ℂ (fun s => atlasCoord C.phi (f₂ s) j) t)
    (hNear0 : ∀ᶠ t in 𝓝 (0 : ℂ), AtlasSame C.O C.phi (f₁ t) (f₂ t)) :
    ∀ t ∈ Metric.ball (0 : ℂ) R, AtlasSame C.O C.phi (f₁ t) (f₂ t) := by
  let D : Set ℂ := Metric.ball (0 : ℂ) R
  let S : Set ℂ := {t ∈ D | ∀ᶠ s in 𝓝 t, AtlasSame C.O C.phi (f₁ s) (f₂ s)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨htD, htEv⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds htD, htEv.eventually_nhds] with s hsD hsEv
    exact ⟨hsD, hsEv⟩
  have hS_closed_in : ∀ t ∈ D, t ∈ closure S → t ∈ S := by
    intro t htD htCl
    obtain ⟨i, hi_ev, hi_an⟩ := hHol₁ t htD
    obtain ⟨j, hj_ev, hj_an⟩ := hHol₂ t htD
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp htCl
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hseq_lim.eventually hi_ev).and (hseq_lim.eventually hj_ev))
    have hsame_seq : ∀ m, AtlasSame C.O C.phi
        (i, atlasCoord C.phi (f₁ (seq (m + N))) i) (j, atlasCoord C.phi (f₂ (seq (m + N))) j) := by
      intro m
      have h1 := (hN (m + N) (Nat.le_add_left N m)).1
      have h2 := (hN (m + N) (Nat.le_add_left N m)).2
      have hs := (hseq_mem (m + N)).2.self_of_nhds
      exact s31b2a0b_atlasSame_trans hA (s31b2a0b_atlasSame_symm hA ⟨h1, rfl⟩)
        (s31b2a0b_atlasSame_trans hA hs ⟨h2, rfl⟩)
    have hti_same : AtlasSame C.O C.phi (f₁ t) (i, atlasCoord C.phi (f₁ t) i) :=
      ⟨hi_ev.self_of_nhds, rfl⟩
    have htiU : atlasCoord C.phi (f₁ t) i ∈ C.U i :=
      (hA.2.1 i _).2 (s31b2a0b_atlasSame_symm hA hti_same).1
    have htj_same : AtlasSame C.O C.phi (f₂ t) (j, atlasCoord C.phi (f₂ t) j) :=
      ⟨hj_ev.self_of_nhds, rfl⟩
    have htjU : atlasCoord C.phi (f₂ t) j ∈ C.U j :=
      (hA.2.1 j _).2 (s31b2a0b_atlasSame_symm hA htj_same).1
    have hlim_shift : Tendsto (fun m => seq (m + N)) atTop (𝓝 t) :=
      hseq_lim.comp (tendsto_add_atTop_nat N)
    have hHaus := hA.2.2.2.2.2.2.2 i j _ htiU _ htjU
      ⟨fun m => atlasCoord C.phi (f₁ (seq (m + N))) i,
       fun m => (hsame_seq m).1,
       hi_an.continuousAt.tendsto.comp hlim_shift,
       by
         have hEq : (fun m => C.phi i j (atlasCoord C.phi (f₁ (seq (m + N))) i)) =
             (fun m => atlasCoord C.phi (f₂ (seq (m + N))) j) := funext fun m => (hsame_seq m).2
         rw [hEq]
         exact hj_an.continuousAt.tendsto.comp hlim_shift⟩
    have hHaus_same : AtlasSame C.O C.phi
        (i, atlasCoord C.phi (f₁ t) i) (j, atlasCoord C.phi (f₂ t) j) := hHaus
    have ht_same : AtlasSame C.O C.phi (f₁ t) (f₂ t) :=
      s31b2a0b_atlasSame_trans hA hti_same
        (s31b2a0b_atlasSame_trans hA hHaus_same (s31b2a0b_atlasSame_symm hA htj_same))
    have h2_in_i : AtlasInChart C.O (f₂ t) i :=
      (s31b2a0b_atlasInChart_of_same hA ht_same hi_ev.self_of_nhds).1
    have h2_hol_i : (∀ᶠ s in 𝓝 t, AtlasInChart C.O (f₂ s) i) ∧
        AnalyticAt ℂ (fun s => atlasCoord C.phi (f₂ s) i) t := by
      have hji : atlasCoord C.phi (f₂ t) j ∈ C.O j i :=
        (s31b2a0b_atlasInChart_of_same hA htj_same h2_in_i).1
      have hopen : IsOpen (C.O j i) := (hA.2.1 j i).1
      have hmem_ev : ∀ᶠ s in 𝓝 t, atlasCoord C.phi (f₂ s) j ∈ C.O j i :=
        hj_an.continuousAt.tendsto.eventually (hopen.mem_nhds hji)
      refine ⟨?_, ?_⟩
      · filter_upwards [hj_ev, hmem_ev] with s hsj hsji
        exact (hA.2.2.2.2.2.2.1 (f₂ s).1 j i (f₂ s).2 hsj hsji).1
      · have hEq : (fun s => atlasCoord C.phi (f₂ s) i) =ᶠ[𝓝 t]
            (fun s => C.phi j i (atlasCoord C.phi (f₂ s) j)) := by
          filter_upwards [hj_ev, hmem_ev] with s hsj hsji
          exact (hA.2.2.2.2.2.2.1 (f₂ s).1 j i (f₂ s).2 hsj hsji).2.symm
        obtain ⟨r_a, hr_a_pos, hr_a⟩ := Metric.eventually_nhds_iff.mp
          (hmem_ev.and hj_an.eventually_analyticAt)
        have hcomp_diff : DifferentiableOn ℂ (fun s : ℂ => C.phi j i (atlasCoord C.phi (f₂ s) j))
            (Metric.ball t r_a) := fun s hs => by
          have hmem := (hr_a (Metric.mem_ball.mp hs)).1
          have han := (hr_a (Metric.mem_ball.mp hs)).2
          have hφd : DifferentiableAt ℂ (C.phi j i) (atlasCoord C.phi (f₂ s) j) :=
            (hA.2.2.2.1 j i).differentiableAt (hopen.mem_nhds hmem)
          exact (hφd.comp s han.differentiableAt).differentiableWithinAt
        have hcomp_an : AnalyticAt ℂ (fun s : ℂ => C.phi j i (atlasCoord C.phi (f₂ s) j)) t :=
          hcomp_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_a_pos))
        exact hcomp_an.congr hEq.symm
    obtain ⟨δ, hδp, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hi_ev.and (h2_hol_i.1.and (hi_an.eventually_analyticAt.and h2_hol_i.2.eventually_analyticAt)))
    obtain ⟨M', hM'⟩ := eventually_atTop.mp
      (hseq_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδp)))
    have hsm_mem : seq M' ∈ Metric.ball t δ := hM' M' le_rfl
    have hsm_S : seq M' ∈ S := hseq_mem M'
    have hEq_at_sm : (fun s => atlasCoord C.phi (f₁ s) i) =ᶠ[𝓝 (seq M')]
        (fun s => atlasCoord C.phi (f₂ s) i) := by
      filter_upwards [hsm_S.2, Metric.isOpen_ball.mem_nhds hsm_mem] with s hs_same hs_ball
      exact (s31b2a0b_atlasInChart_of_same hA hs_same (hδ (Metric.mem_ball.mp hs_ball)).1).2.symm
    have hAn1_ball : AnalyticOnNhd ℂ (fun s => atlasCoord C.phi (f₁ s) i) (Metric.ball t δ) :=
      fun s hs => (hδ (Metric.mem_ball.mp hs)).2.2.1
    have hAn2_ball : AnalyticOnNhd ℂ (fun s => atlasCoord C.phi (f₂ s) i) (Metric.ball t δ) :=
      fun s hs => (hδ (Metric.mem_ball.mp hs)).2.2.2
    have hEq_ball : EqOn (fun s => atlasCoord C.phi (f₁ s) i)
        (fun s => atlasCoord C.phi (f₂ s) i) (Metric.ball t δ) :=
      hAn1_ball.eqOn_of_preconnected_of_eventuallyEq hAn2_ball
        (convex_ball t δ).isPreconnected hsm_mem hEq_at_sm
    refine ⟨htD, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδp)] with s hs
    have h1i : AtlasInChart C.O (f₁ s) i := (hδ (Metric.mem_ball.mp hs)).1
    have h2i : AtlasInChart C.O (f₂ s) i := (hδ (Metric.mem_ball.mp hs)).2.1
    have heq : atlasCoord C.phi (f₁ s) i = atlasCoord C.phi (f₂ s) i := hEq_ball hs
    have h1s : AtlasSame C.O C.phi (f₁ s) (i, atlasCoord C.phi (f₁ s) i) := ⟨h1i, rfl⟩
    have h2s : AtlasSame C.O C.phi (f₂ s) (i, atlasCoord C.phi (f₂ s) i) := ⟨h2i, rfl⟩
    rw [← heq] at h2s
    exact s31b2a0b_atlasSame_trans hA h1s (s31b2a0b_atlasSame_symm hA h2s)
  have hS_ne : (0 : ℂ) ∈ S := ⟨Metric.mem_ball_self hR, hNear0⟩
  have hD_conn : IsPreconnected D := (convex_ball (0 : ℂ) R).isPreconnected
  have hsub : D ⊆ S := by
    intro t ht
    by_contra htS
    have hcompl_open : IsOpen (D \ S) := by
      rw [isOpen_iff_mem_nhds]
      intro u ⟨huD, huS⟩
      have hu_ncl : u ∉ closure S := fun hcl => huS (hS_closed_in u huD hcl)
      filter_upwards [Metric.isOpen_ball.mem_nhds huD,
        isClosed_closure.isOpen_compl.mem_nhds hu_ncl] with v hvD hvnc
      exact ⟨hvD, fun hvS => hvnc (subset_closure hvS)⟩
    have hcov : D ⊆ S ∪ (D \ S) := fun x hx => by
      by_cases h : x ∈ S; exact Or.inl h; exact Or.inr ⟨hx, h⟩
    obtain ⟨z, _, hz1, hz2⟩ := hD_conn S (D \ S) hS_open hcompl_open hcov
      ⟨0, Metric.mem_ball_self hR, hS_ne⟩ ⟨t, ht, ht, htS⟩
    exact hz2.2 hz1
  intro t ht
  exact (hsub ht).2.self_of_nhds

/-! ### 4. Part 3: Rank-1 Projective Sky-Chart Independence -/

private lemma s31b2a0b_zOf_same_sky {ι : Type} {C : CalibratedAffineTuple ι} {x : MPt}
    (hA : IsHoloAtlas 5 C.U C.O C.phi)
    (hSky : IsSkyAt C.O C.phi C.alpha C.c C.Q x)
    {ξ : Index → ℂ} (hrank : ξ (0, 0) * ξ (1, 1) = ξ (1, 0) * ξ (0, 1))
    {a₁ b₁ a₂ b₂ : Bool} (h₁ : ξ (p1Hat a₁, p1Hat b₁) ≠ 0) (h₂ : ξ (p1Hat a₂, p1Hat b₂) ≠ 0) :
    let z₁ : ℂ × ℂ := (ξ (p1Other a₁, p1Hat b₁) / ξ (p1Hat a₁, p1Hat b₁),
      ξ (p1Hat a₁, p1Other b₁) / ξ (p1Hat a₁, p1Hat b₁))
    let z₂ : ℂ × ℂ := (ξ (p1Other a₂, p1Hat b₂) / ξ (p1Hat a₂, p1Hat b₂),
      ξ (p1Hat a₂, p1Other b₂) / ξ (p1Hat a₂, p1Hat b₂))
    AtlasSame C.O C.phi (C.Q x a₁ b₁ z₁) (C.Q x a₂ b₂ z₂) ∧
    (∀ τ : Bool → Bool → (ℂ × ℂ) → ι → ℂ, H1ActualAffineSkyLiftAtV1 C x τ →
      ∀ i : ι, AtlasInChart C.O (C.Q x a₁ b₁ z₁) i → τ a₁ b₁ z₁ i = τ a₂ b₂ z₂ i) := by
  intro z₁ z₂
  have h1step : ∀ (b : Bool), ξ (0, p1Hat b) ≠ 0 → ξ (1, p1Hat b) ≠ 0 →
      let uF : ℂ × ℂ := (ξ (1, p1Hat b) / ξ (0, p1Hat b), ξ (0, p1Other b) / ξ (0, p1Hat b))
      let uT : ℂ × ℂ := (ξ (0, p1Hat b) / ξ (1, p1Hat b), ξ (1, p1Other b) / ξ (1, p1Hat b))
      AtlasSame C.O C.phi (C.Q x false b uF) (C.Q x true b uT) ∧
      (∀ τ, H1ActualAffineSkyLiftAtV1 C x τ → ∀ i, AtlasInChart C.O (C.Q x false b uF) i →
        τ false b uF i = τ true b uT i) := by
    intro b h0 h1 uF uT
    have hu1 : uF.1 ≠ 0 := div_ne_zero h1 h0
    have heq : (uF.1⁻¹, uF.2) = uT := by
      refine Prod.ext (by simp [uF, uT]) ?_
      dsimp only [uF, uT]
      have hdet : ξ (0, p1Other b) * ξ (1, p1Hat b) = ξ (1, p1Other b) * ξ (0, p1Hat b) := by
        cases b <;> simp only [p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte] <;>
          first | linear_combination hrank | linear_combination -hrank
      field_simp [h0, h1]; linear_combination hdet
    rw [← heq]
    exact ⟨hSky.1 false b uF true b (uF.1⁻¹, uF.2) ⟨Or.inr ⟨by decide, hu1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩,
      fun τ hτ i hi => hτ.first b uF i hu1 hi⟩
  have h2step : ∀ (a : Bool), ξ (p1Hat a, 0) ≠ 0 → ξ (p1Hat a, 1) ≠ 0 →
      let uF : ℂ × ℂ := (ξ (p1Other a, 0) / ξ (p1Hat a, 0), ξ (p1Hat a, 1) / ξ (p1Hat a, 0))
      let uT : ℂ × ℂ := (ξ (p1Other a, 1) / ξ (p1Hat a, 1), ξ (p1Hat a, 0) / ξ (p1Hat a, 1))
      AtlasSame C.O C.phi (C.Q x a false uF) (C.Q x a true uT) ∧
      (∀ τ, H1ActualAffineSkyLiftAtV1 C x τ → ∀ i, AtlasInChart C.O (C.Q x a false uF) i →
        τ a false uF i = τ a true uT i) := by
    intro a h0 h1 uF uT
    have hu2 : uF.2 ≠ 0 := div_ne_zero h1 h0
    have heq : (uF.1, uF.2⁻¹) = uT := by
      refine Prod.ext ?_ (by simp [uF, uT])
      dsimp only [uF, uT]
      have hdet : ξ (p1Other a, 0) * ξ (p1Hat a, 1) = ξ (p1Other a, 1) * ξ (p1Hat a, 0) := by
        cases a <;> simp only [p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte] <;>
          first | linear_combination hrank | linear_combination -hrank
      field_simp [h0, h1]; linear_combination hdet
    rw [← heq]
    exact ⟨hSky.1 a false uF a true (uF.1, uF.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hu2, rfl⟩⟩,
      fun τ hτ i hi => hτ.second a uF i hu2 hi⟩
  have hmid : ξ (p1Hat a₂, p1Hat b₁) ≠ 0 := by
    by_cases ha : a₁ = a₂
    · subst ha; exact h₁
    · by_cases hb : b₁ = b₂
      · subst hb; exact h₂
      · intro h0
        have hprod : ξ (p1Hat a₁, p1Hat b₁) * ξ (p1Hat a₂, p1Hat b₂) =
            ξ (p1Hat a₂, p1Hat b₁) * ξ (p1Hat a₁, p1Hat b₂) := by
          cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
            simp [p1Hat] at ha hb ⊢ <;>
            first | linear_combination hrank | linear_combination -hrank
        rw [h0, zero_mul] at hprod
        exact mul_ne_zero h₁ h₂ hprod
  let zm : ℂ × ℂ := (ξ (p1Other a₂, p1Hat b₁) / ξ (p1Hat a₂, p1Hat b₁),
    ξ (p1Hat a₂, p1Other b₁) / ξ (p1Hat a₂, p1Hat b₁))
  have hrefl : ∀ (a b : Bool) (z : ℂ × ℂ), AtlasSame C.O C.phi (C.Q x a b z) (C.Q x a b z) :=
    fun a b z => hSky.1 a b z a b z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  have hA1 : AtlasSame C.O C.phi (C.Q x a₁ b₁ z₁) (C.Q x a₂ b₁ zm) ∧
      (∀ τ, H1ActualAffineSkyLiftAtV1 C x τ → ∀ i, AtlasInChart C.O (C.Q x a₁ b₁ z₁) i →
        τ a₁ b₁ z₁ i = τ a₂ b₁ zm i) := by
    cases a₁ <;> cases a₂
    · exact ⟨hrefl false b₁ z₁, fun _ _ _ _ => rfl⟩
    · simpa only [z₁, zm, p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte] using h1step b₁ h₁ hmid
    · have hs := h1step b₁ hmid h₁
      simp only [z₁, zm, p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte]
      refine ⟨s31b2a0b_atlasSame_symm hA hs.1, fun τ hτ i hi => ?_⟩
      exact (hs.2 τ hτ i (s31b2a0b_atlasInChart_of_same hA (s31b2a0b_atlasSame_symm hA hs.1) hi).1).symm
    · exact ⟨hrefl true b₁ z₁, fun _ _ _ _ => rfl⟩
  have hA2 : AtlasSame C.O C.phi (C.Q x a₂ b₁ zm) (C.Q x a₂ b₂ z₂) ∧
      (∀ τ, H1ActualAffineSkyLiftAtV1 C x τ → ∀ i, AtlasInChart C.O (C.Q x a₂ b₁ zm) i →
        τ a₂ b₁ zm i = τ a₂ b₂ z₂ i) := by
    cases b₁ <;> cases b₂
    · exact ⟨hrefl a₂ false zm, fun _ _ _ _ => rfl⟩
    · simpa only [zm, z₂, p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte] using h2step a₂ hmid h₂
    · have hs := h2step a₂ h₂ hmid
      simp only [zm, z₂, p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte]
      refine ⟨s31b2a0b_atlasSame_symm hA hs.1, fun τ hτ i hi => ?_⟩
      exact (hs.2 τ hτ i (s31b2a0b_atlasInChart_of_same hA (s31b2a0b_atlasSame_symm hA hs.1) hi).1).symm
    · exact ⟨hrefl a₂ true zm, fun _ _ _ _ => rfl⟩
  refine ⟨s31b2a0b_atlasSame_trans hA hA1.1 hA2.1, fun τ hτ i hi => ?_⟩
  exact (hA1.2 τ hτ i hi).trans (hA2.2 τ hτ i (s31b2a0b_atlasInChart_of_same hA hA1.1 hi).1)

/-! ### 5. Part 4: Compared Contact-Kodaira Chain Law -/

private lemma s31b2a0b_contact_kodaira_law
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart)
    {ι κ : Type} {C₁ : CalibratedAffineTuple ι} {C₂ : CalibratedAffineTuple κ}
    (hSky₁ : IsSkyIncidence C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q)
    (hSky₂ : IsSkyIncidence C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q)
    (h : CalibratedAffineHom ι κ) (hCmp : IsCalibratedAffineComparison C₁ C₂ h) :
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι) (j : κ),
      AtlasInChart C₁.O (C₁.Q x a b z) i →
      let y := atlasCoord C₁.phi (C₁.Q x a b z) i
      y ∈ h.Vsrc i → AtlasInChart C₂.O (h.f (i, y)) j →
      ∀ (a' b' : Bool) (w : ℂ × ℂ),
        AtlasSame C₂.O C₂.phi (h.f (i, y)) (C₂.Q (h.base x) a' b' w) →
        AtlasInChart C₂.O (C₂.Q (h.base x) a' b' w) j →
        ∀ v : MPt,
          skyKod C₂.phi C₂.alpha C₂.Q (h.base x) (fderiv ℂ h.base x v) a' b' w j =
            h.unit i j y * skyKod C₁.phi C₁.alpha C₁.Q x v a b z i := by
  have hΨ : Tendsto h.base (𝓝 (0 : MPt)) (𝓝 (0 : MPt)) := by
    simpa only [hCmp.2.1] using hCmp.1.continuousAt.tendsto
  have hT := hΨ.eventually ((hLift κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hSky₂).and
    ((hChart κ C₂.U C₂.O C₂.phi C₂.alpha C₂.c C₂.Q hSky₂).and hSky₂.2.2.2))
  have hMap : ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ, ∀ a b z,
      AtlasMapsTo C₁.O C₁.phi C₂.O C₂.phi h.Vsrc h.f (C₁.Q x a b z)
        (C₂.Q (h.base x) (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2, (r₂ b z.2).2)) := by
    filter_upwards [hCmp.2.2.2.2.2.2.2.2.2.2.2.2] with x ⟨r₁, r₂, hr⟩
    exact ⟨r₁, r₂, fun a b z => (hr a b z).1⟩
  filter_upwards [hT, hCmp.1.eventually_analyticAt,
    hChart ι C₁.U C₁.O C₁.phi C₁.alpha C₁.c C₁.Q hSky₁, hMap.eventually_nhds]
    with x hx hψx hChartx hMapx a b z i j hi y hy hj a' b' w hIm hWj
  let q := fun u : MPt => atlasCoord C₁.phi (C₁.Q u a b z) i
  have hfJ := s31b2a0b_atlasMap_inChart hSky₂.1 (hCmp.2.2.2.2.2.1.2 (i, y) hy) hj
  let F := fun u : P9Pt => atlasCoord C₂.phi (h.f (i, u)) j
  let g := fun u : MPt => F (q u)
  have hfixZ : DifferentiableAt ℂ (fun u : MPt => (u, z)) x :=
    (hasFDerivAt_prodMk_left (𝕜 := ℂ) x z).differentiableAt
  obtain ⟨hqChart, hqd⟩ := hChartx a b z i hi
  have hq : DifferentiableAt ℂ q x := by
    have hd : DifferentiableAt ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord C₁.phi (C₁.Q p.1 a b p.2) i) (x, z) :=
      hqd.differentiableAt (by decide)
    exact hd.comp x hfixZ
  have hqLocal := hfixZ.continuousAt.tendsto.eventually hqChart
  have hVLocal : ∀ᶠ u in 𝓝 x, q u ∈ h.Vsrc i :=
    hq.continuousAt.tendsto.eventually ((hCmp.2.2.2.1.1 i).1.mem_nhds hy)
  have hFLocal := hq.continuousAt.tendsto.eventually hfJ.1
  have hExist : ∀ᶠ u in 𝓝 x, ∃ a₁ b₁ w₁, AtlasSame C₂.O C₂.phi (C₂.Q (h.base u) a₁ b₁ w₁) (j, g u) := by
    filter_upwards [hMapx, hqLocal, hVLocal, hFLocal] with u hu hqi hvi hfj
    obtain ⟨r₁, r₂, hr⟩ := hu
    obtain ⟨p₀, h₀, hVp, hTarget⟩ := hr a b z
    have hp : AtlasSame C₁.O C₁.phi (C₁.Q u a b z) (i, q u) := ⟨hqi, rfl⟩
    have hsp := s31b2a0b_atlasSame_trans hSky₁.1 (s31b2a0b_atlasSame_symm hSky₁.1 h₀) hp
    have hff := hCmp.2.2.2.2.2.1.1 p₀ (i, q u) hVp hvi hsp
    have ht : AtlasSame C₂.O C₂.phi (h.f (i, q u)) (j, g u) := ⟨hfj, rfl⟩
    exact ⟨_, _, _, s31b2a0b_atlasSame_trans hSky₂.1 (s31b2a0b_atlasSame_symm hSky₂.1 hTarget)
      (s31b2a0b_atlasSame_trans hSky₂.1 hff ht)⟩
  have hW : AtlasSame C₂.O C₂.phi (C₂.Q (h.base x) a' b' w) (j, g x) :=
    s31b2a0b_atlasSame_trans hSky₂.1 (s31b2a0b_atlasSame_symm hSky₂.1 hIm) ⟨hj, rfl⟩
  obtain ⟨L, hL0, hLd, hLocalL⟩ := hx.1 a' b' w j hWj
  have hwCoord : atlasCoord C₂.phi (C₂.Q (h.base x) a' b' w) j = g x := hW.2
  rw [hwCoord] at hL0 hLd hLocalL
  let Z := fun u : MPt => L (h.base u, g u)
  have hZ0 : Z x = w := hL0
  have hg : DifferentiableAt ℂ g x := by
    have hF : DifferentiableAt ℂ F (q x) := hfJ.2
    exact hF.comp x hq
  have hPair := hψx.differentiableAt.prodMk hg
  have hZ : DifferentiableAt ℂ Z x := hLd.comp x hPair
  have hPairLocal := hPair.continuousAt.tendsto.eventually hLocalL
  let R := fun s : MPt × (ℂ × ℂ) => atlasCoord C₂.phi (C₂.Q s.1 a' b' s.2) j
  have hEq : (fun u => R (h.base u, Z u)) =ᶠ[𝓝 x] g := by
    filter_upwards [hExist, hPairLocal] with u hu hl
    exact (hl hu).2
  have hR : DifferentiableAt ℂ R (h.base x, Z x) := by
    rw [hZ0]; exact ((hx.2.1 a' b' w j hWj).2).differentiableAt (by decide)
  have hLegendrian : ∀ v, C₂.alpha j (g x) (fderiv ℂ (fun z' => R (h.base x, z')) (Z x) v) = 0 := by
    rw [hZ0, ← hwCoord]; exact hx.2.2.2.2.1 a' b' w j hWj
  have hμ := (hCmp.2.2.2.2.2.2.2.2.2.2.1 i y j hy hj).2
  have hK := hChain q F R h.base Z x (C₁.alpha i (q x)) (C₂.alpha j (g x)) (h.unit i j y)
    hq hfJ.2 hR hψx.differentiableAt hZ hEq hμ hLegendrian
  rw [hZ0] at hK
  intro v
  simpa only [skyKod, hwCoord, R, q] using hK v

/-! ### 6. Main Theorem Assembly (`S3.1b2a0b`) -/

theorem S_h_4c2d_lorentz_hit_joint_holo_v1_v1
    (hHitUniq : T_4_2_hit_unique)
    (hLift : T_4_3_incidence_angular_lift)
    (hChain : T_4_3_compared_kodaira_chain)
    (hChart : T_4_3_sky_coord_chart) :
    T_h_4c2d_lorentz_hit_joint_holo_v1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k Ω_cov ρ_N r_N r_t Tm_N gN F_N γ_N hΩ hr_t hr_le hF hγ hHit p₀ hp₀ c d w₀ hov0
    exact s31b2a0b_hit_joint_holo hHitUniq hΩ hr_t hr_le hF hγ hHit hp₀ hov0
  · intro ι C R hA hR f₁ f₂ h1 h2 h0
    exact s31b2a0b_clopen_disc_atlasSame hA hR h1 h2 h0
  · intro ι C x hA hSky ξ hrank a₁ b₁ a₂ b₂ h₁ h₂
    exact s31b2a0b_zOf_same_sky hA hSky hrank h₁ h₂
  · intro ι κ C₁ C₂ hSky₁ hSky₂ h hCmp
    exact s31b2a0b_contact_kodaira_law hLift hChain hChart hSky₁ hSky₂ h hCmp

end ProjectiveTwistorEinsteinGerms.Cards

end
