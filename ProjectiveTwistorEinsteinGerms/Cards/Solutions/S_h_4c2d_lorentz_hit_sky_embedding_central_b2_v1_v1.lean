module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_sky_local_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_symmetry_and_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_joint_holo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # Proof of S3.1b2a: Local Hit-Chart-to-Sky Embedding `(H, τH)` -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Basic Atlas, `hitBase`, and Radial-Scaling Helpers -/

private lemma s31b2a_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s31b2a_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (h₁.2.symm ▸ h₂.1)
  exact ⟨hm, hc.symm.trans (h₁.2.symm ▸ h₂.2)⟩

private lemma s31b2a_atlasCoord_eq_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {j : ι}
    (hs : AtlasSame O φ p q) (hpj : AtlasInChart O p j) (hqj : AtlasInChart O q j) :
    atlasCoord φ p j = atlasCoord φ q j := by
  have h1 : AtlasSame O φ (j, atlasCoord φ p j) (j, atlasCoord φ q j) :=
    s31b2a_atlasSame_trans hA (s31b2a_atlasSame_symm hA ⟨hpj, rfl⟩)
      (s31b2a_atlasSame_trans hA hs ⟨hqj, rfl⟩)
  have hmemU : atlasCoord φ p j ∈ U j := (hA.2.1 j j).2 h1.1
  simpa only [(hA.2.2.1 j).2 _ hmemU] using h1.2

private def s31b2a_radScale (t : ℂ) (w : Fin 5 → ℂ) : Fin 5 → ℂ :=
  ![t * w 0, t * w 1, t * w 2, w 3, w 4]

private lemma s31b2a_radScale_one (w : Fin 5 → ℂ) : s31b2a_radScale 1 w = w := by
  ext i; fin_cases i <;> simp [s31b2a_radScale]

private lemma s31b2a_hitBase_radScale (c : Bool × Bool) (t : ℂ) (w : Fin 5 → ℂ) :
    hitBase c (s31b2a_radScale t w) = t • hitBase c w := by
  ext p
  simp only [hitBase, s31b2a_radScale, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma s31b2a_hitBase_cont (c : Bool × Bool) : Continuous (hitBase c) :=
  continuous_pi fun p => by
    simp only [hitBase]; split_ifs
    exacts [continuous_const, continuous_apply 0, continuous_apply 1, continuous_apply 2]

private lemma s31b2a_radScale_analyticAt (w : Fin 5 → ℂ) (t : ℂ) :
    AnalyticAt ℂ (fun s => s31b2a_radScale s w) t :=
  AnalyticAt.pi fun i => by
    fin_cases i
    · exact analyticAt_id.mul analyticAt_const
    · exact analyticAt_id.mul analyticAt_const
    · exact analyticAt_id.mul analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const

private lemma s31b2a_hitBase_coord_le (c : Bool × Bool) (w : Fin 5 → ℂ) :
    ‖w 0‖ ≤ ‖hitBase c w‖ ∧ ‖w 1‖ ≤ ‖hitBase c w‖ ∧ ‖w 2‖ ≤ ‖hitBase c w‖ := by
  rcases c with ⟨c1, c2⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := norm_le_pi_norm (hitBase (c1, c2) w) (p1Other c1, p1Hat c2)
    cases c1 <;> cases c2 <;> simpa [hitBase, p1Hat, p1Other] using h
  · have h := norm_le_pi_norm (hitBase (c1, c2) w) (p1Hat c1, p1Other c2)
    cases c1 <;> cases c2 <;> simpa [hitBase, p1Hat, p1Other] using h
  · have h := norm_le_pi_norm (hitBase (c1, c2) w) (p1Other c1, p1Other c2)
    cases c1 <;> cases c2 <;> simpa [hitBase, p1Hat, p1Other] using h

private lemma s31b2a_mem_closedBall_of_bounds {c : Bool × Bool} {w : Fin 5 → ℂ} {r M : ℝ}
    (hr : ‖hitBase c w‖ ≤ r) (h3 : ‖w 3‖ ≤ 2) (h4 : ‖w 4‖ ≤ 2)
    (hrM : r ≤ M) (h2M : 2 ≤ M) : w ∈ Metric.closedBall (0 : Fin 5 → ℂ) M := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
  have ⟨h0, h1, h2⟩ := s31b2a_hitBase_coord_le c w
  intro i; fin_cases i
  · exact le_trans h0 (le_trans hr hrM)
  · exact le_trans h1 (le_trans hr hrM)
  · exact le_trans h2 (le_trans hr hrM)
  · exact le_trans h3 h2M
  · exact le_trans h4 h2M

private lemma s31b2a_hitBase_zero_of_lim {c : Bool × Bool} {ws : ℕ → (Fin 5 → ℂ)}
    {w_inf : Fin 5 → ℂ} {b : ℕ → ℝ}
    (hlim : Tendsto ws atTop (𝓝 w_inf)) (hb : Tendsto b atTop (𝓝 (0 : ℝ)))
    (hle : ∀ m, ‖hitBase c (ws m)‖ ≤ b m) : hitBase c w_inf = 0 := by
  have h1 : Tendsto (fun m => ‖hitBase c (ws m)‖) atTop (𝓝 ‖hitBase c w_inf‖) :=
    tendsto_norm.comp ((s31b2a_hitBase_cont c).continuousAt.tendsto.comp hlim)
  exact norm_eq_zero.mp (tendsto_nhds_unique h1 (squeeze_zero (fun _ => norm_nonneg _) hle hb))

private lemma s31b2a_coord_le_of_lim {ws : ℕ → (Fin 5 → ℂ)} {w_inf : Fin 5 → ℂ} {R : ℝ}
    (hlim : Tendsto ws atTop (𝓝 w_inf)) (i : Fin 5) (hle : ∀ m, ‖ws m i‖ ≤ R) : ‖w_inf i‖ ≤ R :=
  le_of_tendsto (tendsto_norm.comp ((continuous_apply i).continuousAt.tendsto.comp hlim))
    (Eventually.of_forall hle)

private lemma s31b2a_isOpen_V74 (r : ℝ) (c : Bool × Bool) :
    IsOpen {w : Fin 5 → ℂ | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 7 / 4 ∧ ‖w 4‖ < 7 / 4} :=
  (isOpen_lt (continuous_norm.comp (s31b2a_hitBase_cont c)) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))

private lemma s31b2a_hitBase_eq_zero_coords {c : Bool × Bool} {w : Fin 5 → ℂ}
    (h : hitBase c w = 0) : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
  have ⟨h0, h1, h2⟩ := s31b2a_hitBase_coord_le c w
  rw [h, norm_zero] at h0 h1 h2
  exact ⟨norm_le_zero_iff.mp h0, norm_le_zero_iff.mp h1, norm_le_zero_iff.mp h2⟩

private lemma s31b2a_hitBase_hat_zero (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 := by
  simp [hitBase]

private lemma s31b2a_nullDir_hat_one (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  simp [nullDir, p1Spinor]

private lemma s31b2a_nullDir_norm_le {c : Bool × Bool} {z : ℂ × ℂ} {R : ℝ}
    (h1 : ‖z.1‖ ≤ R) (h2 : ‖z.2‖ ≤ R) (hR : 1 ≤ R) : ‖nullDir c z‖ ≤ R * R := by
  have hR2 : 1 ≤ R * R := by nlinarith
  have hR_le : R ≤ R * R := by nlinarith
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro ⟨a, b⟩; rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    simp [nullDir, p1Spinor, p1Hat]
  all_goals first | linarith | exact mul_le_mul h1 h2 (norm_nonneg _) (by linarith)

private lemma s31b2a_nullDir_cont (c : Bool × Bool) : Continuous (nullDir c) := by
  refine continuous_pi fun ⟨a, b⟩ => ?_
  simp only [nullDir, p1Spinor]
  split_ifs <;> fun_prop

/-! ### 2. Hit-Transition Specification, Zero-Base Hit Time Vanishing, and Hit Limit Lemma -/

private lemma s31b2a_hitTransition_spec
    (hHitUniq : T_4_2_hit_unique)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ r_N Tm_N : ℝ} (hHit : IsHitFlowData g F γ ρ₀ r_N 5 Tm_N)
    {c d : Bool × Bool} {w : Fin 5 → ℂ}
    (hov : w ∈ hitOverlap F γ Tm_N r_N c d) :
    let w' := hitTransition F γ Tm_N r_N (Equiv.refl _) c d w
    w' ∈ canonChart r_N d ∧
    (∃ s τ : ℂ, canonHitAt F γ Tm_N (hitBase c w) (canonDir F c w) d w' s τ) ∧
    (∀ w₁ s₁ τ₁, w₁ ∈ canonChart r_N d →
      canonHitAt F γ Tm_N (hitBase c w) (canonDir F c w) d w₁ s₁ τ₁ → w' = w₁) := by
  have hex : ∃ w₁ : Fin 5 → ℂ, w₁ ∈ canonChart r_N d ∧
      ∃ s τ : ℂ, canonHitAt F γ Tm_N (hitBase c w) (canonDir F c w) d w₁ s τ := hov.2
  have hspec : hitTransition F γ Tm_N r_N (Equiv.refl _) c d w ∈ canonChart r_N d ∧
      ∃ s τ : ℂ, canonHitAt F γ Tm_N (hitBase c w) (canonDir F c w) d
        (hitTransition F γ Tm_N r_N (Equiv.refl _) c d w) s τ :=
    Classical.epsilon_spec hex
  refine ⟨hspec.1, hspec.2, fun w₁ s₁ τ₁ hw₁ hhit₁ => ?_⟩
  obtain ⟨s₀, τ₀, hhit₀⟩ := hspec.2
  exact (hHitUniq g F γ ρ₀ r_N 5 Tm_N r_N Tm_N hHit le_rfl le_rfl c d w
    _ w₁ s₀ s₁ τ₀ τ₁ hov.1 hspec.1 hw₁ hhit₀ hhit₁).1

/-- If `hitBase c w = 0` and `(w, w')` are connected by `canonHitAt` with `w ∈ canonChart r_N c`,
`w' ∈ canonChart r_N d`, and `‖w 3‖, ‖w 4‖, ‖w' 3‖, ‖w' 4‖ < 7/4`, then `τ = 0` and
`hitBase d w' = 0`. -/
private lemma s31b2a_hitBase_zero_of_hit
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ₀ r_N Tm_N : ℝ} (hHit : IsHitFlowData g F γ ρ₀ r_N 5 Tm_N)
    {c d : Bool × Bool} {w w' : Fin 5 → ℂ} {s τ : ℂ}
    (hhb : hitBase c w = 0)
    (hw3 : ‖w 3‖ < 7 / 4) (hw4 : ‖w 4‖ < 7 / 4)
    (hw' : w' ∈ canonChart r_N d)
    (hhit : canonHitAt F γ Tm_N (hitBase c w) (canonDir F c w) d w' s τ) :
    τ = 0 ∧ hitBase d w' = 0 := by
  have hF0 : F 0 = 1 := hHit.2.2.2.2.2.1.1
  set v := nullDir c (hitDir w)
  have hk_eq : canonDir F c w = v := by simp [canonDir, hhb, hF0, v]
  have h0_lt : ‖(0 : Point)‖ < r_N := by simpa using hHit.1
  have hv_lt5 : ‖v‖ < 5 := by
    have := hHit.2.2.2.2.2.2.2.1 c 0 (hitDir w) h0_lt (by simp [hitDir]; linarith) (by simp [hitDir]; linarith)
    simpa [hF0, v] using this
  have hγ0 : γ 0 v 0 = 0 := (hHit.2.2.2.2.2.2.1.2 0 v h0_lt hv_lt5).1
  have hstr : ‖deriv (γ 0 v) τ - v‖ ≤ 1 / 100 :=
    (hHit.2.2.2.2.2.2.2.2.2.2.2.1 0 v τ h0_lt hv_lt5 hhit.1).1
  have hv_ge1 : (1 : ℝ) ≤ ‖v‖ := by
    simpa [v, s31b2a_nullDir_hat_one] using norm_le_pi_norm v (p1Hat c.1, p1Hat c.2)
  have hdv_ge : (99 / 100 : ℝ) ≤ ‖deriv (γ 0 v) τ‖ := by
    have htri := norm_sub_norm_le v (deriv (γ 0 v) τ); rw [norm_sub_rev] at htri; linarith
  have hk'_lt5 : ‖canonDir F d w'‖ < 5 :=
    hHit.2.2.2.2.2.2.2.1 d (hitBase d w') (hitDir w') hw'.1 hw'.2.1 hw'.2.2
  have hdv_eq : deriv (γ 0 v) τ = s • canonDir F d w' := by simpa [hhb, hk_eq] using hhit.2.2
  have hs_ge : (99 / 500 : ℝ) ≤ ‖s‖ := by
    have h1 : ‖deriv (γ 0 v) τ‖ = ‖s‖ * ‖canonDir F d w'‖ := by rw [hdv_eq, norm_smul]
    have h2 : ‖s‖ * ‖canonDir F d w'‖ ≤ ‖s‖ * 5 := mul_le_mul_of_nonneg_left hk'_lt5.le (norm_nonneg _)
    linarith
  have hnd'_bd : ∀ q : Index, ‖nullDir d (hitDir w') q‖ ≤ 4 := fun q => by
    have hle := s31b2a_nullDir_norm_le (c := d) (z := hitDir w') hw'.2.1.le hw'.2.2.le (by norm_num)
    exact le_trans (norm_le_pi_norm _ q) (by linarith)
  have hk'_hat_diff : ‖canonDir F d w' (p1Hat d.1, p1Hat d.2) - 1‖ ≤ 16 / 100 := by
    have hsum : canonDir F d w' (p1Hat d.1, p1Hat d.2) - 1 =
        ∑ q : Index, (F (hitBase d w') (p1Hat d.1, p1Hat d.2) q -
          (1 : Matrix Index Index ℂ) (p1Hat d.1, p1Hat d.2) q) * nullDir d (hitDir w') q := by
      simp only [canonDir, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, s31b2a_nullDir_hat_one]
    rw [hsum]
    calc _ ≤ ∑ q : Index, ‖(F (hitBase d w') (p1Hat d.1, p1Hat d.2) q -
              (1 : Matrix Index Index ℂ) (p1Hat d.1, p1Hat d.2) q) * nullDir d (hitDir w') q‖ := norm_sum_le _ _
      _ ≤ ∑ _q : Index, (1 / 100 : ℝ) * 4 := Finset.sum_le_sum fun q _ => by
            rw [norm_mul]; exact mul_le_mul (hHit.2.2.2.2.2.2.2.2.2.2.1 _ hw'.1 _ q).1 (hnd'_bd q) (norm_nonneg _) (by norm_num)
      _ = 16 / 100 := by simp [Fintype.card_prod]; norm_num
  have hk'_hat_ge : (84 / 100 : ℝ) ≤ ‖canonDir F d w' (p1Hat d.1, p1Hat d.2)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (canonDir F d w' (p1Hat d.1, p1Hat d.2))
    rw [norm_one, norm_sub_rev] at h1; linarith
  have hv_hat_gt : (1 / 50 : ℝ) < ‖v (p1Hat d.1, p1Hat d.2)‖ := by
    have h1 : ‖deriv (γ 0 v) τ (p1Hat d.1, p1Hat d.2)‖ = ‖s‖ * ‖canonDir F d w' (p1Hat d.1, p1Hat d.2)‖ := by
      rw [hdv_eq, Pi.smul_apply, smul_eq_mul, norm_mul]
    have h2 : (99 / 500 : ℝ) * (84 / 100) ≤ ‖s‖ * ‖canonDir F d w' (p1Hat d.1, p1Hat d.2)‖ :=
      mul_le_mul hs_ge hk'_hat_ge (by norm_num) (norm_nonneg _)
    have h3 : ‖deriv (γ 0 v) τ (p1Hat d.1, p1Hat d.2) - v (p1Hat d.1, p1Hat d.2)‖ ≤ 1 / 100 :=
      le_trans (norm_le_pi_norm (deriv (γ 0 v) τ - v) (p1Hat d.1, p1Hat d.2)) hstr
    have h4 := norm_sub_norm_le (deriv (γ 0 v) τ (p1Hat d.1, p1Hat d.2)) (v (p1Hat d.1, p1Hat d.2))
    linarith
  have hγτ : γ 0 v τ = hitBase d w' := by simpa [hhb, hk_eq] using hhit.2.1
  have hτ0 : τ = 0 :=
    hHit.2.2.2.2.2.2.2.2.2.2.2.2 (p1Hat d.1, p1Hat d.2) 0 v h0_lt hv_lt5 hv_hat_gt
      τ 0 hhit.1 (by simp; linarith [hHit.1, hHit.2.1])
      (by rw [hγτ, hγ0, s31b2a_hitBase_hat_zero]; rfl)
  exact ⟨hτ0, by rw [← hγτ, hτ0, hγ0]⟩

/-- Sequential-limit lemma for zero-base hits: if `p_n → p_inf ∈ Ω_cov`, `w_n → w_inf`, `w'_n → w'_inf`
with `hitBase c w_inf = 0`, `hitBase d w'_inf = 0`, `‖w_inf 3‖, ‖w_inf 4‖, ‖w'_inf 3‖, ‖w'_inf 4‖ ≤ 3/2`,
and `canonHitAt` holds along the sequence, then `w_inf ∈ hitOverlap` and
`hitTransition ... w_inf = w'_inf`. -/
private lemma s31b2a_hit_limit_at_zero
    (hHitUniq : T_4_2_hit_unique)
    {k : ℕ} {Ω_cov : Set (H1PassiveParameterV1 k)} {ρ_N r_N Tm_N : ℝ}
    {gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    (hΩ_open : IsOpen Ω_cov) (hr_N_pos : 0 < r_N) (h3rN : 3 * r_N ≤ Tm_N)
    (hF_an : ∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_cov ×ˢ Metric.ball 0 r_N))
    (hγ_an : AnalyticOnNhd ℂ γ_N (Ω_cov ×ˢ flowDom r_N 5 Tm_N))
    (hHit : ∀ p ∈ Ω_cov, IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
      (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N)
    {c d : Bool × Bool}
    {ps : ℕ → H1PassiveParameterV1 k} {ws ws' : ℕ → (Fin 5 → ℂ)}
    {p_inf : H1PassiveParameterV1 k} {w_inf w'_inf : Fin 5 → ℂ}
    (hp_inf : p_inf ∈ Ω_cov)
    (hps_mem : ∀ n, ps n ∈ Ω_cov)
    (hps_lim : Tendsto ps atTop (𝓝 p_inf))
    (hws_lim : Tendsto ws atTop (𝓝 w_inf))
    (hws'_lim : Tendsto ws' atTop (𝓝 w'_inf))
    (hhb_inf : hitBase c w_inf = 0) (hhb'_inf : hitBase d w'_inf = 0)
    (hw3 : ‖w_inf 3‖ ≤ 3 / 2) (hw4 : ‖w_inf 4‖ ≤ 3 / 2)
    (hw'3 : ‖w'_inf 3‖ ≤ 3 / 2) (hw'4 : ‖w'_inf 4‖ ≤ 3 / 2)
    (hws_can : ∀ n, ws n ∈ canonChart r_N c)
    (hhits : ∀ n, ∃ s τ : ℂ, canonHitAt (fun x => F_N (ps n, x))
      (fun x k t => γ_N (ps n, x, k, t)) Tm_N (hitBase c (ws n))
      (canonDir (fun x => F_N (ps n, x)) c (ws n)) d (ws' n) s τ) :
    w_inf ∈ hitOverlap (fun x => F_N (p_inf, x)) (fun x k t => γ_N (p_inf, x, k, t)) Tm_N r_N c d ∧
    hitTransition (fun x => F_N (p_inf, x)) (fun x k t => γ_N (p_inf, x, k, t)) Tm_N r_N
      (Equiv.refl _) c d w_inf = w'_inf := by
  choose ss τs hhit_n using hhits
  have hHit_inf := hHit p_inf hp_inf
  have hF0_inf : F_N (p_inf, 0) = 1 := hHit_inf.2.2.2.2.2.1.1
  have hxb_lim : Tendsto (fun n => hitBase c (ws n)) atTop (𝓝 (0 : Point)) := by
    rw [← hhb_inf]; exact (s31b2a_hitBase_cont c).continuousAt.tendsto.comp hws_lim
  have hxb'_lim : Tendsto (fun n => hitBase d (ws' n)) atTop (𝓝 (0 : Point)) := by
    rw [← hhb'_inf]; exact (s31b2a_hitBase_cont d).continuousAt.tendsto.comp hws'_lim
  have hcan_lim : ∀ (e : Bool × Bool) (us : ℕ → (Fin 5 → ℂ)) (u_inf : Fin 5 → ℂ),
      Tendsto us atTop (𝓝 u_inf) → hitBase e u_inf = 0 →
      Tendsto (fun n => canonDir (fun x => F_N (ps n, x)) e (us n)) atTop (𝓝 (nullDir e (hitDir u_inf))) := by
    intro e us u_inf hus hhb
    have hxb : Tendsto (fun n => hitBase e (us n)) atTop (𝓝 (0 : Point)) := by
      rw [← hhb]; exact (s31b2a_hitBase_cont e).continuousAt.tendsto.comp hus
    have h2 : Tendsto (fun n => nullDir e (hitDir (us n))) atTop (𝓝 (nullDir e (hitDir u_inf))) :=
      (s31b2a_nullDir_cont e).continuousAt.tendsto.comp
        (((continuous_apply (3 : Fin 5)).continuousAt.tendsto.comp hus).prodMk_nhds
          ((continuous_apply (4 : Fin 5)).continuousAt.tendsto.comp hus))
    rw [tendsto_pi_nhds]; intro a
    have hsum : Tendsto (fun n => ∑ b : Index, F_N (ps n, hitBase e (us n)) a b * nullDir e (hitDir (us n)) b)
        atTop (𝓝 (∑ b : Index, (1 : Matrix Index Index ℂ) a b * nullDir e (hitDir u_inf) b)) :=
      tendsto_finsetSum Finset.univ fun b _ => by
        have hFab : Tendsto (fun n => F_N (ps n, hitBase e (us n)) a b) atTop (𝓝 ((1 : Matrix Index Index ℂ) a b)) := by
          have := (hF_an a b (p_inf, 0) ⟨hp_inf, Metric.mem_ball_self hr_N_pos⟩).continuousAt.tendsto.comp
            (hps_lim.prodMk_nhds hxb)
          simpa [Function.comp_def, hF0_inf] using this
        exact hFab.mul ((continuous_apply b).continuousAt.tendsto.comp h2)
    simpa [canonDir, Matrix.mulVec, dotProduct, Matrix.one_apply] using hsum
  set k_inf := nullDir c (hitDir w_inf)
  set k'_inf := nullDir d (hitDir w'_inf)
  have hk_lim : Tendsto (fun n => canonDir (fun x => F_N (ps n, x)) c (ws n)) atTop (𝓝 k_inf) :=
    hcan_lim c ws w_inf hws_lim hhb_inf
  have hk'_lim : Tendsto (fun n => canonDir (fun x => F_N (ps n, x)) d (ws' n)) atTop (𝓝 k'_inf) :=
    hcan_lim d ws' w'_inf hws'_lim hhb'_inf
  -- Step 1: Prove τs n → 0 via straightness MVT and ‖k_n‖ ≥ 1/2 eventually
  have hk_inf_ge1 : (1 : ℝ) ≤ ‖k_inf‖ := by
    have := norm_le_pi_norm k_inf (p1Hat c.1, p1Hat c.2)
    simpa [k_inf, s31b2a_nullDir_hat_one] using this
  have hk_ev_ge : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ ‖canonDir (fun x => F_N (ps n, x)) c (ws n)‖ :=
    (tendsto_norm.comp hk_lim).eventually
      (le_mem_nhds (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 1) hk_inf_ge1))
  have hτ_lim : Tendsto τs atTop (𝓝 (0 : ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdiff_lim : Tendsto (fun n => ‖hitBase d (ws' n) - hitBase c (ws n)‖) atTop (𝓝 (0 : ℝ)) := by
      simpa [Function.comp_def] using tendsto_norm.comp (hxb'_lim.sub hxb_lim)
    have hdiff_ev := hdiff_lim.eventually (gt_mem_nhds (show (0 : ℝ) < (49 / 100) * ε by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hk_ev_ge.and hdiff_ev)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have hHit_n := hHit (ps n) (hps_mem n)
    set xn := hitBase c (ws n)
    set kn := canonDir (fun x => F_N (ps n, x)) c (ws n)
    have hxn_lt : ‖xn‖ < r_N := (hws_can n).1
    have hkn_lt : ‖kn‖ < 5 :=
      hHit_n.2.2.2.2.2.2.2.1 c xn (hitDir (ws n)) hxn_lt (hws_can n).2.1 (hws_can n).2.2
    let f : ℝ → Point := fun u => γ_N (ps n, xn, kn, (u : ℂ) * τs n) - xn - ((u : ℂ) * τs n) • kn
    have hbd_f : ‖f 1 - f 0‖ ≤ ((1 / 100 : ℝ) * ‖τs n‖) * ‖(1 : ℝ) - 0‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
      let fa : ℝ → ℂ := fun u => f u a
      have hfa_diff : ∀ u ∈ Icc (0 : ℝ) 1,
          HasDerivAt fa (τs n * (deriv (fun t => γ_N (ps n, xn, kn, t)) ((u : ℂ) * τs n) a - kn a)) u := by
        intro u hu
        have hu_norm : ‖(u : ℂ) * τs n‖ < Tm_N := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu.2) (hhit_n n).1
        have hγd : HasDerivAt (fun t => γ_N (ps n, xn, kn, t))
            (deriv (fun t => γ_N (ps n, xn, kn, t)) ((u : ℂ) * τs n)) ((u : ℂ) * τs n) :=
          ((hγ_an (ps n, xn, kn, (u : ℂ) * τs n)
            ⟨hps_mem n, hxn_lt, hkn_lt, hu_norm⟩).differentiableAt.comp ((u : ℂ) * τs n)
              ((differentiableAt_const (ps n)).prodMk
                ((differentiableAt_const xn).prodMk
                  ((differentiableAt_const kn).prodMk differentiableAt_id)))).hasDerivAt
        have hγd_a : HasDerivAt (fun t => γ_N (ps n, xn, kn, t) a)
            (deriv (fun t => γ_N (ps n, xn, kn, t)) ((u : ℂ) * τs n) a) ((u : ℂ) * τs n) :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp_hasDerivAt _ hγd
        have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * τs n) (τs n) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (τs n)
        have h1 : HasDerivAt (fun r : ℝ => γ_N (ps n, xn, kn, (r : ℂ) * τs n) a)
            (τs n * deriv (fun t => γ_N (ps n, xn, kn, t)) ((u : ℂ) * τs n) a) u := by
          have hc := (hγd_a.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
          simpa [Function.comp_def, smul_eq_mul] using hc
        have h2 := (h1.fun_sub (hasDerivAt_const u (xn a))).fun_sub (hlin.mul_const (kn a))
        rw [sub_zero, ← mul_sub] at h2
        exact h2
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hfa_diff u hu).hasDerivWithinAt) (fun u hu => ?_) (convex_Icc 0 1)
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hu_norm : ‖(u : ℂ) * τs n‖ < Tm_N := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hu.2) (hhit_n n).1
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (le_trans (norm_le_pi_norm (deriv (fun t => γ_N (ps n, xn, kn, t)) ((u : ℂ) * τs n) - kn) a)
          (hHit_n.2.2.2.2.2.2.2.2.2.2.2.1 xn kn ((u : ℂ) * τs n) hxn_lt hkn_lt hu_norm).1)
        (norm_nonneg _)
    have hf0 : f 0 = 0 := by simp [f, (hHit_n.2.2.2.2.2.2.1.2 xn kn hxn_lt hkn_lt).1]
    have hγτ : γ_N (ps n, xn, kn, τs n) = hitBase d (ws' n) := (hhit_n n).2.1
    have hf1 : f 1 = hitBase d (ws' n) - xn - τs n • kn := by
      dsimp only [f]; rw [Complex.ofReal_one, one_mul, hγτ]
    rw [hf1, hf0, sub_zero, sub_zero, norm_one, mul_one] at hbd_f
    have htri := norm_sub_norm_le (τs n • kn) (hitBase d (ws' n) - xn)
    rw [norm_smul, norm_sub_rev (τs n • kn)] at htri
    have hkn_ge : (1 / 2 : ℝ) ≤ ‖kn‖ := (hN n hn).1
    have hmul_lb : (1 / 2 : ℝ) * ‖τs n‖ ≤ ‖τs n‖ * ‖kn‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hkn_ge (norm_nonneg _)
    have hdif_lt : ‖hitBase d (ws' n) - xn‖ < (49 / 100) * ε := (hN n hn).2
    linarith
  -- Step 2: Take limit of deriv γ_N ... (τs n) = ss n • canonDir ... (ws' n)
  have hk_inf_lt5 : ‖k_inf‖ < 5 :=
    lt_of_le_of_lt (s31b2a_nullDir_norm_le hw3 hw4 (by norm_num)) (by norm_num)
  have hq0_mem : (p_inf, (0 : Point), k_inf, (0 : ℂ)) ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N :=
    ⟨hp_inf, by simp [flowDom, hr_N_pos, hk_inf_lt5]; linarith⟩
  have hγ_an0 : AnalyticAt ℂ γ_N (p_inf, (0 : Point), k_inf, (0 : ℂ)) := hγ_an _ hq0_mem
  have hdγ_cont : ContinuousAt (fun q : H1PassiveParameterV1 k × (Point × Point × ℂ) =>
      fderiv ℂ γ_N q (0, (0, 0, (1 : ℂ)))) (p_inf, (0 : Point), k_inf, (0 : ℂ)) :=
    (hγ_an0.fderiv.continuousAt.clm_apply continuousAt_const)
  have hderiv_eq : ∀ (p : H1PassiveParameterV1 k) (x kv : Point) (t : ℂ),
      (p, x, kv, t) ∈ Ω_cov ×ˢ flowDom r_N 5 Tm_N →
      deriv (fun s => γ_N (p, x, kv, s)) t = fderiv ℂ γ_N (p, x, kv, t) (0, (0, 0, (1 : ℂ))) := by
    intro p x kv t hmem
    have hfd : HasFDerivAt γ_N (fderiv ℂ γ_N (p, x, kv, t)) (p, x, kv, t) :=
      (hγ_an _ hmem).differentiableAt.hasFDerivAt
    have hlin : HasDerivAt (fun s : ℂ => (p, x, kv, s))
        ((0 : H1PassiveParameterV1 k), ((0 : Point), (0 : Point), (1 : ℂ))) t := by
      have h1 : HasFDerivAt (fun s : ℂ => (p, x, kv, s))
          ((0 : ℂ →L[ℂ] H1PassiveParameterV1 k).prod
            ((0 : ℂ →L[ℂ] Point).prod ((0 : ℂ →L[ℂ] Point).prod (ContinuousLinearMap.id ℂ ℂ)))) t :=
        (hasFDerivAt_const p t).prodMk ((hasFDerivAt_const x t).prodMk
          ((hasFDerivAt_const kv t).prodMk (hasFDerivAt_id t)))
      simpa using h1.hasDerivAt
    exact (hfd.comp_hasDerivAt t hlin).deriv
  have hfd_eq : ∀ᶠ n in atTop,
      deriv (fun t => γ_N (ps n, hitBase c (ws n), canonDir (fun x => F_N (ps n, x)) c (ws n), t))
        (τs n) =
      fderiv ℂ γ_N (ps n, hitBase c (ws n), canonDir (fun x => F_N (ps n, x)) c (ws n), τs n)
        (0, (0, 0, (1 : ℂ))) := by
    have hfd_open : IsOpen (Ω_cov ×ˢ flowDom r_N 5 Tm_N) :=
      hΩ_open.prod ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const)))
    filter_upwards [(hps_lim.prodMk_nhds (hxb_lim.prodMk_nhds (hk_lim.prodMk_nhds hτ_lim))).eventually
      (hfd_open.mem_nhds hq0_mem)] with n hn
    exact hderiv_eq _ _ _ _ hn
  have hdγ_val0 : fderiv ℂ γ_N (p_inf, (0 : Point), k_inf, (0 : ℂ)) (0, (0, 0, (1 : ℂ))) = k_inf := by
    rw [← hderiv_eq p_inf 0 k_inf 0 hq0_mem]
    exact (hHit_inf.2.2.2.2.2.2.1.2 0 k_inf (by simpa using hr_N_pos) hk_inf_lt5).2.1
  have hdγ_lim : Tendsto (fun n =>
      deriv (fun t => γ_N (ps n, hitBase c (ws n), canonDir (fun x => F_N (ps n, x)) c (ws n), t))
        (τs n)) atTop (𝓝 k_inf) := by
    rw [← hdγ_val0]
    exact (hdγ_cont.tendsto.comp
      (hps_lim.prodMk_nhds (hxb_lim.prodMk_nhds (hk_lim.prodMk_nhds hτ_lim)))).congr'
        (hfd_eq.mono fun _ h => h.symm)
  -- Recover s_inf = k_inf (p1Hat d.1, p1Hat d.2)
  set s_inf : ℂ := k_inf (p1Hat d.1, p1Hat d.2)
  have hs_lim : Tendsto ss atTop (𝓝 s_inf) := by
    have hnum : Tendsto (fun n =>
        deriv (fun t => γ_N (ps n, hitBase c (ws n), canonDir (fun x => F_N (ps n, x)) c (ws n), t))
          (τs n) (p1Hat d.1, p1Hat d.2)) atTop (𝓝 s_inf) :=
      (continuous_apply (p1Hat d.1, p1Hat d.2)).continuousAt.tendsto.comp hdγ_lim
    have hden : Tendsto (fun n =>
        canonDir (fun x => F_N (ps n, x)) d (ws' n) (p1Hat d.1, p1Hat d.2)) atTop (𝓝 (1 : ℂ)) := by
      have := (continuous_apply (p1Hat d.1, p1Hat d.2)).continuousAt.tendsto.comp hk'_lim
      simpa [Function.comp_def, k'_inf, s31b2a_nullDir_hat_one] using this
    have hdiv : Tendsto (fun n =>
        deriv (fun t => γ_N (ps n, hitBase c (ws n), canonDir (fun x => F_N (ps n, x)) c (ws n), t))
          (τs n) (p1Hat d.1, p1Hat d.2) /
        canonDir (fun x => F_N (ps n, x)) d (ws' n) (p1Hat d.1, p1Hat d.2))
        atTop (𝓝 (s_inf / 1)) := hnum.div hden one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hden.eventually (isOpen_ne.mem_nhds one_ne_zero)] with n hne
    have hmul : deriv (fun t => γ_N (ps n, hitBase c (ws n),
        canonDir (fun x => F_N (ps n, x)) c (ws n), t)) (τs n) (p1Hat d.1, p1Hat d.2) =
        ss n * canonDir (fun x => F_N (ps n, x)) d (ws' n) (p1Hat d.1, p1Hat d.2) := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hhit_n n).2.2 (p1Hat d.1, p1Hat d.2)
    rw [hmul, mul_div_cancel_right₀ _ hne]
  have hk_eq_smul : k_inf = s_inf • k'_inf := by
    have h1 : Tendsto (fun n => ss n • canonDir (fun x => F_N (ps n, x)) d (ws' n))
        atTop (𝓝 (s_inf • k'_inf)) := hs_lim.smul hk'_lim
    have h2 : Tendsto (fun n => ss n • canonDir (fun x => F_N (ps n, x)) d (ws' n))
        atTop (𝓝 k_inf) := hdγ_lim.congr fun n => (hhit_n n).2.2
    exact tendsto_nhds_unique h2 h1
  -- Assemble canonHitAt at (p_inf, w_inf, w'_inf, s_inf, 0)
  have hw_inf_can : w_inf ∈ canonChart r_N c :=
    ⟨by rw [hhb_inf, norm_zero]; exact hr_N_pos, by linarith, by linarith⟩
  have hw'_inf_can : w'_inf ∈ canonChart r_N d :=
    ⟨by rw [hhb'_inf, norm_zero]; exact hr_N_pos, by linarith, by linarith⟩
  have hhit_inf : canonHitAt (fun x => F_N (p_inf, x)) (fun x k t => γ_N (p_inf, x, k, t)) Tm_N
      (hitBase c w_inf) (canonDir (fun x => F_N (p_inf, x)) c w_inf) d w'_inf s_inf 0 := by
    have hcd : canonDir (fun x => F_N (p_inf, x)) c w_inf = k_inf := by
      simp [canonDir, hhb_inf, hF0_inf, k_inf]
    have hcd' : canonDir (fun x => F_N (p_inf, x)) d w'_inf = k'_inf := by
      simp [canonDir, hhb'_inf, hF0_inf, k'_inf]
    refine ⟨by simp; linarith, ?_, ?_⟩
    · rw [hhb_inf, hhb'_inf, hcd]
      exact (hHit_inf.2.2.2.2.2.2.1.2 0 k_inf (by simpa using hr_N_pos) hk_inf_lt5).1
    · rw [hhb_inf, hcd, hcd']
      rw [(hHit_inf.2.2.2.2.2.2.1.2 0 k_inf (by simpa using hr_N_pos) hk_inf_lt5).2.1]
      exact hk_eq_smul
  have hov_inf : w_inf ∈ hitOverlap (fun x => F_N (p_inf, x)) (fun x k t => γ_N (p_inf, x, k, t))
      Tm_N r_N c d := ⟨hw_inf_can, w'_inf, hw'_inf_can, s_inf, 0, hhit_inf⟩
  exact ⟨hov_inf, (s31b2a_hitTransition_spec hHitUniq hHit_inf hov_inf).2.2 w'_inf s_inf 0 hw'_inf_can hhit_inf⟩

/-! ### 3. Compactness Lemma 1: Uniform Radial Hit-Path Continuation -/

private lemma s31b2a_radial_hit_path_cont
    (hB1 : T_h_4c2d_lorentz_hit_symmetry_and_readout_v1)
    (hA0b : T_h_4c2d_lorentz_hit_joint_holo_v1)
    (hHitUniq : T_4_2_hit_unique)
    {k : ℕ} {Ω_cov : Set (H1PassiveParameterV1 k)} {ρ_N r_N Tm_N δ_1 : ℝ}
    {gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {p₀ : H1PassiveParameterV1 k}
    (hΩ_open : IsOpen Ω_cov) (hr_N_pos : 0 < r_N) (h3rN : 3 * r_N ≤ Tm_N)
    (hδ1_pos : 0 < δ_1) (hball2 : Metric.ball p₀ (2 * δ_1) ⊆ Ω_cov)
    (hF_an : ∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_cov ×ˢ Metric.ball 0 r_N))
    (hγ_an : AnalyticOnNhd ℂ γ_N (Ω_cov ×ˢ flowDom r_N 5 Tm_N))
    (hHit : ∀ p ∈ Ω_cov, IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
      (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N)
    {R_in R_out r_tgt : ℝ} (_hRin_pos : 0 < R_in) (hRin_le : R_in ≤ 3 / 2)
    (hRin_lt : R_in < R_out) (hr_tgt_pos : 0 < r_tgt) (hr_tgt_le : r_tgt < r_N / 200) :
    ∃ r_rad : ℝ, 0 < r_rad ∧ r_rad ≤ r_tgt ∧
      ∀ p ∈ Metric.ball p₀ δ_1, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
        (‖hitBase c w‖ < r_rad ∧ ‖w 3‖ < R_in ∧ ‖w 4‖ < R_in) →
        (‖hitBase d w'‖ < r_rad ∧ ‖w' 3‖ < R_in ∧ ‖w' 4‖ < R_in) →
        (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
          (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ) →
        let w_path : ℂ → (Fin 5 → ℂ) := fun t =>
          hitTransition (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N
            (Equiv.refl _) c d (s31b2a_radScale t w)
        AnalyticOnNhd ℂ w_path (Metric.closedBall (0 : ℂ) 1) ∧
        w_path 1 = w' ∧
        ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
          (‖hitBase d (w_path t)‖ < r_tgt ∧ ‖w_path t 3‖ < R_out ∧ ‖w_path t 4‖ < R_out) ∧
          ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
            (hitBase c (s31b2a_radScale t w))
            (canonDir (fun x => F_N (p, x)) c (s31b2a_radScale t w)) d (w_path t) s τ := by
  have hK_sub : Metric.closedBall p₀ δ_1 ⊆ Ω_cov := fun p hp =>
    hball2 (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hp) (by linarith)))
  obtain ⟨r_cut, hr_cut_pos, hr_cut_lt, _, hrad_cut⟩ :=
    hB1.2.2 hΩ_open hr_N_pos h3rN (isCompact_closedBall p₀ δ_1) hK_sub hF_an hγ_an hHit
  set r0 := min r_tgt r_cut
  have hr0_pos : 0 < r0 := lt_min hr_tgt_pos hr_cut_pos
  have hr0_lt_rN : r0 < r_N := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- Per pair (c, d), get r_cd ∈ (0, r0] by sequential compactness contradiction
  have hpair : ∀ cd : (Bool × Bool) × (Bool × Bool),
      ∃ r_cd : ℝ, 0 < r_cd ∧ r_cd ≤ r0 ∧
        ∀ p ∈ Metric.ball p₀ δ_1, ∀ w w' : Fin 5 → ℂ,
          (‖hitBase cd.1 w‖ < r_cd ∧ ‖w 3‖ < R_in ∧ ‖w 4‖ < R_in) →
          (‖hitBase cd.2 w'‖ < r_cd ∧ ‖w' 3‖ < R_in ∧ ‖w' 4‖ < R_in) →
          (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
            (hitBase cd.1 w) (canonDir (fun x => F_N (p, x)) cd.1 w) cd.2 w' s τ) →
          ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
            let wt := hitTransition (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N
              (Equiv.refl _) cd.1 cd.2 (s31b2a_radScale t w)
            ‖hitBase cd.2 wt‖ < r_tgt ∧ ‖wt 3‖ < R_out ∧ ‖wt 4‖ < R_out := by
    rintro ⟨c, d⟩
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ,
        ∃ p ∈ Metric.ball p₀ δ_1, ∃ w w' : Fin 5 → ℂ,
          (‖hitBase c w‖ < min r0 (1 / (n + 1 : ℝ)) ∧ ‖w 3‖ < R_in ∧ ‖w 4‖ < R_in) ∧
          (‖hitBase d w'‖ < min r0 (1 / (n + 1 : ℝ)) ∧ ‖w' 3‖ < R_in ∧ ‖w' 4‖ < R_in) ∧
          (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
            (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ) ∧
          ∃ t ∈ Metric.closedBall (0 : ℂ) 1,
            let wt := hitTransition (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N
              (Equiv.refl _) c d (s31b2a_radScale t w)
            ¬ (‖hitBase d wt‖ < r_tgt ∧ ‖wt 3‖ < R_out ∧ ‖wt 4‖ < R_out) := by
      intro n
      have hrn : 0 < min r0 (1 / (n + 1 : ℝ)) := lt_min hr0_pos (by positivity)
      obtain ⟨p, hp, w, w', hw, hw', hhit, t, ht, hbad⟩ :=
        hno (min r0 (1 / (n + 1 : ℝ))) hrn (min_le_left _ _)
      exact ⟨p, hp, w, w', hw, hw', hhit, t, ht, hbad⟩
    choose ps hps ws ws' hws hws' hhits ts hts hbad using hex
    set M : ℝ := max r0 2
    let K_prod : Set (H1PassiveParameterV1 k × (Fin 5 → ℂ) × (Fin 5 → ℂ) × ℂ) :=
      Metric.closedBall p₀ δ_1 ×ˢ
        (Metric.closedBall (0 : Fin 5 → ℂ) M ×ˢ
          (Metric.closedBall (0 : Fin 5 → ℂ) M ×ˢ Metric.closedBall (0 : ℂ) 1))
    have hK_comp : IsCompact K_prod :=
      (isCompact_closedBall _ _).prod
        ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    have hmem_K : ∀ n, (ps n, ws n, ws' n, ts n) ∈ K_prod := fun n =>
      ⟨Metric.ball_subset_closedBall (hps n),
       s31b2a_mem_closedBall_of_bounds (le_trans (hws n).1.le (min_le_left _ _))
         (by linarith [(hws n).2.1]) (by linarith [(hws n).2.2]) (le_max_left _ _) (le_max_right _ _),
       s31b2a_mem_closedBall_of_bounds (le_trans (hws' n).1.le (min_le_left _ _))
         (by linarith [(hws' n).2.1]) (by linarith [(hws' n).2.2]) (le_max_left _ _) (le_max_right _ _),
       hts n⟩
    obtain ⟨⟨p_inf, w_inf, w'_inf, t_inf⟩, hmem_inf, φ, hφ_mono, hφ_lim⟩ :=
      hK_comp.tendsto_subseq hmem_K
    have hp_lim : Tendsto (fun m => ps (φ m)) atTop (𝓝 p_inf) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hw_lim : Tendsto (fun m => ws (φ m)) atTop (𝓝 w_inf) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
    have hw'_lim : Tendsto (fun m => ws' (φ m)) atTop (𝓝 w'_inf) :=
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hφ_lim
    have ht_lim : Tendsto (fun m => ts (φ m)) atTop (𝓝 t_inf) :=
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hφ_lim
    have hinv_lim : Tendsto (fun m => (1 / ((φ m : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have hhb_inf : hitBase c w_inf = 0 := s31b2a_hitBase_zero_of_lim hw_lim hinv_lim
      fun m => le_trans (hws (φ m)).1.le (min_le_right _ _)
    have hhb'_inf : hitBase d w'_inf = 0 := s31b2a_hitBase_zero_of_lim hw'_lim hinv_lim
      fun m => le_trans (hws' (φ m)).1.le (min_le_right _ _)
    have hw3_inf : ‖w_inf 3‖ ≤ R_in := s31b2a_coord_le_of_lim hw_lim 3 fun m => (hws (φ m)).2.1.le
    have hw4_inf : ‖w_inf 4‖ ≤ R_in := s31b2a_coord_le_of_lim hw_lim 4 fun m => (hws (φ m)).2.2.le
    have hw'3_inf : ‖w'_inf 3‖ ≤ R_in := s31b2a_coord_le_of_lim hw'_lim 3 fun m => (hws' (φ m)).2.1.le
    have hw'4_inf : ‖w'_inf 4‖ ≤ R_in := s31b2a_coord_le_of_lim hw'_lim 4 fun m => (hws' (φ m)).2.2.le
    obtain ⟨hov_inf, htr_inf⟩ := s31b2a_hit_limit_at_zero hHitUniq hΩ_open hr_N_pos h3rN hF_an hγ_an
      hHit (hK_sub hmem_inf.1) (fun m => hK_sub (Metric.ball_subset_closedBall (hps (φ m))))
      hp_lim hw_lim hw'_lim hhb_inf hhb'_inf
      (le_trans hw3_inf hRin_le) (le_trans hw4_inf hRin_le)
      (le_trans hw'3_inf hRin_le) (le_trans hw'4_inf hRin_le)
      (fun m => ⟨lt_trans (lt_of_lt_of_le (hws (φ m)).1 (min_le_left _ _)) hr0_lt_rN,
        by linarith [(hws (φ m)).2.1], by linarith [(hws (φ m)).2.2]⟩)
      (fun m => hhits (φ m))
    have hrad_lim : Tendsto (fun m => s31b2a_radScale (ts (φ m)) (ws (φ m))) atTop (𝓝 w_inf) := by
      have ⟨hz0, hz1, hz2⟩ := s31b2a_hitBase_eq_zero_coords hhb_inf
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simpa [s31b2a_radScale, hz0] using ht_lim.mul ((continuous_apply (0 : Fin 5)).continuousAt.tendsto.comp hw_lim)
      · simpa [s31b2a_radScale, hz1] using ht_lim.mul ((continuous_apply (1 : Fin 5)).continuousAt.tendsto.comp hw_lim)
      · simpa [s31b2a_radScale, hz2] using ht_lim.mul ((continuous_apply (2 : Fin 5)).continuousAt.tendsto.comp hw_lim)
      · simpa [s31b2a_radScale, Function.comp_def] using (continuous_apply (3 : Fin 5)).continuousAt.tendsto.comp hw_lim
      · simpa [s31b2a_radScale, Function.comp_def] using (continuous_apply (4 : Fin 5)).continuousAt.tendsto.comp hw_lim
    have htr_an := (hA0b.1 hΩ_open hr_N_pos le_rfl hF_an hγ_an hHit (hK_sub hmem_inf.1) hov_inf).2
    have hwt_lim : Tendsto (fun m =>
        hitTransition (fun x => F_N (ps (φ m), x)) (fun x k t => γ_N (ps (φ m), x, k, t)) Tm_N r_N
          (Equiv.refl _) c d (s31b2a_radScale (ts (φ m)) (ws (φ m)))) atTop (𝓝 w'_inf) := by
      rw [← htr_inf]; exact htr_an.continuousAt.tendsto.comp (hp_lim.prodMk_nhds hrad_lim)
    obtain ⟨m, hm⟩ :=
      (((tendsto_norm.comp ((s31b2a_hitBase_cont d).continuousAt.tendsto.comp hwt_lim)).eventually
          (gt_mem_nhds (by rw [hhb'_inf, norm_zero]; exact hr_tgt_pos))).and
        (((tendsto_norm.comp ((continuous_apply (3 : Fin 5)).continuousAt.tendsto.comp hwt_lim)).eventually
            (gt_mem_nhds (lt_of_le_of_lt hw'3_inf hRin_lt))).and
          ((tendsto_norm.comp ((continuous_apply (4 : Fin 5)).continuousAt.tendsto.comp hwt_lim)).eventually
            (gt_mem_nhds (lt_of_le_of_lt hw'4_inf hRin_lt))))).exists
    exact hbad (φ m) hm
  choose r_cd hr_cd_pos hr_cd_le hr_cd_spec using hpair
  set r_rad : ℝ := (Finset.univ : Finset ((Bool × Bool) × (Bool × Bool))).inf'
    Finset.univ_nonempty r_cd
  have hr_rad_pos : 0 < r_rad := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun cd _ => hr_cd_pos cd
  have hr_rad_le_cd : ∀ cd, r_rad ≤ r_cd cd := fun cd => Finset.inf'_le r_cd (Finset.mem_univ cd)
  have hr_rad_le_r0 : r_rad ≤ r0 := le_trans (hr_rad_le_cd ((false, false), (false, false)))
    (hr_cd_le _)
  refine ⟨r_rad, hr_rad_pos, le_trans hr_rad_le_r0 (min_le_left _ _), ?_⟩
  intro p hp c d w w' hw hw' hhit
  have hpΩ : p ∈ Ω_cov := hK_sub (Metric.ball_subset_closedBall hp)
  have hHit_p := hHit p hpΩ
  have hr_rad_lt_rN : r_rad < r_N := lt_of_le_of_lt hr_rad_le_r0 hr0_lt_rN
  have hw_can : w ∈ canonChart r_N c :=
    ⟨lt_trans hw.1 hr_rad_lt_rN, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  have hw'_can : w' ∈ canonChart r_N d :=
    ⟨lt_trans hw'.1 hr_rad_lt_rN, by linarith [hw'.2.1], by linarith [hw'.2.2]⟩
  have hov_w : w ∈ hitOverlap (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N c d :=
    ⟨hw_can, w', hw'_can, hhit⟩
  have htr_w : hitTransition (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N
      (Equiv.refl _) c d w = w' := by
    obtain ⟨s, τ, hh⟩ := hhit
    exact (s31b2a_hitTransition_spec hHitUniq hHit_p hov_w).2.2 w' s τ hw'_can hh
  have hov_t : ∀ t ∈ Metric.closedBall (0 : ℂ) 1,
      s31b2a_radScale t w ∈ hitOverlap (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t))
        Tm_N r_N c d := by
    have hrad_le_cut : r_rad ≤ r_cut := le_trans hr_rad_le_r0 (min_le_right _ _)
    exact hrad_cut p (Metric.ball_subset_closedBall hp) c d w
      ⟨lt_of_lt_of_le hw.1 hrad_le_cut, lt_of_lt_of_le hw.2.1 hRin_le, lt_of_lt_of_le hw.2.2 hRin_le⟩
      hov_w
      (by
        rw [htr_w]
        exact ⟨lt_of_lt_of_le hw'.1 hrad_le_cut, lt_of_lt_of_le hw'.2.1 hRin_le,
          lt_of_lt_of_le hw'.2.2 hRin_le⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have htr_an := (hA0b.1 hΩ_open hr_N_pos le_rfl hF_an hγ_an hHit hpΩ (hov_t t ht)).2
    have hcomp : AnalyticAt ℂ (fun s => (p, s31b2a_radScale s w)) t :=
      analyticAt_const.prod (s31b2a_radScale_analyticAt w t)
    exact htr_an.comp_of_eq hcomp rfl
  · simpa [s31b2a_radScale_one] using htr_w
  · intro t ht
    have hbd := hr_cd_spec (c, d) p hp w w'
      ⟨lt_of_lt_of_le hw.1 (hr_rad_le_cd (c, d)), hw.2.1, hw.2.2⟩
      ⟨lt_of_lt_of_le hw'.1 (hr_rad_le_cd (c, d)), hw'.2.1, hw'.2.2⟩
      hhit t ht
    exact ⟨hbd, (s31b2a_hitTransition_spec hHitUniq hHit_p (hov_t t ht)).2.1⟩

/-! ### 4. Block-Triangular Joint Holomorphic IFT Injectivity Helper -/

private lemma s31b2a_joint_ift_injOn {k : ℕ}
    {f : H1PassiveParameterV1 k × (Fin 5 → ℂ) → P9Pt}
    {p₀ : H1PassiveParameterV1 k} {w₀ : Fin 5 → ℂ}
    {e : (Fin 5 → ℂ) ≃L[ℂ] P9Pt}
    (hf_an : AnalyticAt ℂ f (p₀, w₀))
    (hfw : HasFDerivAt (fun w => f (p₀, w)) (e : (Fin 5 → ℂ) →L[ℂ] P9Pt) w₀) :
    ∃ U : Set (H1PassiveParameterV1 k × (Fin 5 → ℂ)),
      IsOpen U ∧ (p₀, w₀) ∈ U ∧
      ∀ p w₁ w₂, (p, w₁) ∈ U → (p, w₂) ∈ U → f (p, w₁) = f (p, w₂) → w₁ = w₂ := by
  set L₂ : (H1PassiveParameterV1 k × (Fin 5 → ℂ)) →L[ℂ] P9Pt := fderiv ℂ f (p₀, w₀)
  have hf_strict : HasStrictFDerivAt f L₂ (p₀, w₀) := hf_an.hasStrictFDerivAt
  have hL₂_inr : L₂.comp (ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) (Fin 5 → ℂ)) =
      (e : (Fin 5 → ℂ) →L[ℂ] P9Pt) := by
    have hcomp : HasFDerivAt (fun w => f (p₀, w))
        (L₂.comp (ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) (Fin 5 → ℂ))) w₀ :=
      hf_strict.hasFDerivAt.comp w₀ ((hasFDerivAt_const p₀ w₀).prodMk (hasFDerivAt_id w₀))
    exact hcomp.unique hfw
  have hL₂_zero : ∀ dw : Fin 5 → ℂ, L₂ (0, dw) = e dw := fun dw => by
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
      congrArg (fun T : (Fin 5 → ℂ) →L[ℂ] P9Pt => T dw) hL₂_inr
  let fwd : (H1PassiveParameterV1 k × (Fin 5 → ℂ)) →L[ℂ] (H1PassiveParameterV1 k × P9Pt) :=
    (ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) (Fin 5 → ℂ)).prod L₂
  let bwd : (H1PassiveParameterV1 k × P9Pt) →L[ℂ] (H1PassiveParameterV1 k × (Fin 5 → ℂ)) :=
    (ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) P9Pt).prod
      ((e.symm : P9Pt →L[ℂ] (Fin 5 → ℂ)).comp
        ((ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) P9Pt) -
          L₂.comp ((ContinuousLinearMap.inl ℂ (H1PassiveParameterV1 k) (Fin 5 → ℂ)).comp
            (ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) P9Pt))))
  let E : (H1PassiveParameterV1 k × (Fin 5 → ℂ)) ≃L[ℂ] (H1PassiveParameterV1 k × P9Pt) :=
    ContinuousLinearEquiv.equivOfInverse fwd bwd
      (fun ⟨dp, dw⟩ => by
        refine Prod.ext rfl ?_
        have hsub : L₂ (dp, dw) - L₂ (dp, 0) = e dw := by
          rw [← map_sub, show (dp, dw) - (dp, 0) = ((0 : H1PassiveParameterV1 k), dw) by
            ext <;> simp, hL₂_zero]
        change e.symm (L₂ (dp, dw) - L₂ (dp, 0)) = dw
        rw [hsub, ContinuousLinearEquiv.symm_apply_apply])
      (fun ⟨dp, dy⟩ => by
        refine Prod.ext rfl ?_
        have hadd : L₂ (dp, e.symm (dy - L₂ (dp, 0))) = dy := by
          have hsp : (dp, e.symm (dy - L₂ (dp, 0))) =
              (dp, 0) + ((0 : H1PassiveParameterV1 k), e.symm (dy - L₂ (dp, 0))) := by
            ext <;> simp
          rw [hsp, map_add, hL₂_zero, ContinuousLinearEquiv.apply_symm_apply]
          abel
        simpa [fwd, bwd] using hadd)
  let Φ : H1PassiveParameterV1 k × (Fin 5 → ℂ) → H1PassiveParameterV1 k × P9Pt :=
    fun q => (q.1, f q)
  have hΦ_strict : HasStrictFDerivAt Φ (E : _ →L[ℂ] _) (p₀, w₀) :=
    (hasStrictFDerivAt_fst (𝕜 := ℂ) (p := (p₀, w₀))).prodMk hf_strict
  let h := hΦ_strict.toOpenPartialHomeomorph Φ
  refine ⟨h.source, h.open_source, hΦ_strict.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro p w₁ w₂ h1 h2 heq
  have hΦeq : Φ (p, w₁) = Φ (p, w₂) := Prod.ext rfl heq
  have hpeq : (p, w₁) = (p, w₂) := h.injOn h1 h2 hΦeq
  exact congrArg Prod.snd hpeq

/-! ### 5. Main Theorem `S_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1_v1` -/

theorem S_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1_v1
    (hLoc : T_h_4c2d_lorentz_hit_sky_local_v1)
    (hB1 : T_h_4c2d_lorentz_hit_symmetry_and_readout_v1)
    (hA0b : T_h_4c2d_lorentz_hit_joint_holo_v1)
    (hHitUniq : T_4_2_hit_unique) :
    T_h_4c2d_lorentz_hit_sky_embedding_central_b2_v1 := by
  intro k ι _ B Ω_cov P_open L O r_G ρ_N r_N Tm_N G gN F_N φ_exp γ_N
  dsimp only
  set Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
    fun p => opToCalibratedAffine (O p.1 p.2)
  set V74 : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
    fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 7 / 4 ∧ ‖w 4‖ < 7 / 4}
  set VBig : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
    fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 3 / 2 ∧ ‖w 4‖ < 3 / 2}
  set VSmall : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
    fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 5 / 4 ∧ ‖w 4‖ < 5 / 4}
  intro hB_open hΩ_open hΩ_sub hRelSky hIndep
    hrG_pos hρN_pos hrN_pos h3rN hrN_lt hProd_sub
    hG_an hG_det hgN_an hF_an hφ_an hφ_in hγ_an hPt p₀ hp₀ hRelHaus
  -- Step 1: Invoke s3-1b2a1 (local immersion on ball p₀ (2 * δ_1) ×ˢ V74 r_1)
  obtain ⟨δ_1, r_1, H, τH, hδ1_pos, hball2, hr1_pos, hr1_lt_rN, h20r1_lt, hC2, hC3, hC4, hC5⟩ :=
    hLoc B Ω_cov P_open L O r_G ρ_N r_N Tm_N G gN F_N φ_exp γ_N
      hB_open hΩ_open hΩ_sub hRelSky hIndep
      hrG_pos hρN_pos hrN_pos h3rN hrN_lt hProd_sub
      hG_an hG_det hgN_an hF_an hφ_an hφ_in hγ_an hPt p₀ hp₀
  have hHit_all : ∀ p ∈ Ω_cov, IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
      (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N := fun p hp => (hPt p hp).2.2.2.2.2
  have hAtlas_all : ∀ p ∈ Ω_cov, IsHoloAtlas 5 (Cf p).U (Cf p).O (Cf p).phi := fun p hp =>
    (hIndep p hp).2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  -- Step 2: Radial hit-path continuation for Clause 4 ← (R_in = 3/2, R_out = 7/4, r_tgt = r_1)
  obtain ⟨r_rad4, hr_rad4_pos, hr_rad4_le, hrad4_spec⟩ :=
    s31b2a_radial_hit_path_cont hB1 hA0b hHitUniq hΩ_open hrN_pos h3rN hδ1_pos hball2
      hF_an hγ_an hHit_all (R_in := 3 / 2) (R_out := 7 / 4) (r_tgt := r_1)
      (by norm_num) le_rfl (by norm_num) hr1_pos hr1_lt_rN
  -- Shared radial-disc clopen propagation from near t = 0 to t = 1
  have hrad_disc : ∀ (p : H1PassiveParameterV1 k), p ∈ Metric.ball p₀ (2 * δ_1) →
      ∀ (c d : Bool × Bool) (w : Fin 5 → ℂ) (w_path : ℂ → (Fin 5 → ℂ)) (R_d : ℝ), (1 : ℝ) < R_d →
      (∀ t ∈ Metric.ball (0 : ℂ) R_d,
        s31b2a_radScale t w ∈ V74 r_1 c ∧ w_path t ∈ V74 r_1 d ∧ AnalyticAt ℂ w_path t) →
      (∀ᶠ t in 𝓝 (0 : ℂ),
        ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
          (hitBase c (s31b2a_radScale t w))
          (canonDir (fun x => F_N (p, x)) c (s31b2a_radScale t w)) d (w_path t) s τ) →
      AtlasSame (Cf p).O (Cf p).phi (H p c w) (H p d (w_path 1)) := by
    intro p hp2 c d w w_path R_d hRd hU_d hhit_nhd
    have hpΩ : p ∈ Ω_cov := hball2 hp2
    obtain ⟨r_loc, hr_loc_pos, _, _, hloc_hit⟩ := hC4 p hp2
    have h0_mem := hU_d 0 (Metric.mem_ball_self (by linarith))
    have hhb0 : hitBase c (s31b2a_radScale 0 w) = 0 := by rw [s31b2a_hitBase_radScale, zero_smul]
    have hhb0' : hitBase d (w_path 0) = 0 := by
      obtain ⟨s0, τ0, hh0⟩ := hhit_nhd.self_of_nhds
      exact (s31b2a_hitBase_zero_of_hit (hHit_all p hpΩ) hhb0 h0_mem.1.2.1 h0_mem.1.2.2
        ⟨lt_trans h0_mem.2.1.1 (by linarith), by linarith [h0_mem.2.1.2.1],
          by linarith [h0_mem.2.1.2.2]⟩ hh0).2
    have hnear0 : ∀ᶠ t in 𝓝 (0 : ℂ),
        AtlasSame (Cf p).O (Cf p).phi (H p c (s31b2a_radScale t w)) (H p d (w_path t)) := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖hitBase c (s31b2a_radScale t w)‖ < r_loc :=
        ((continuous_norm.comp (s31b2a_hitBase_cont c)).continuousAt.tendsto.comp
          (s31b2a_radScale_analyticAt w 0).continuousAt.tendsto).eventually
          (gt_mem_nhds (by dsimp only [Function.comp_def]; rw [hhb0, norm_zero]; exact hr_loc_pos))
      have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖hitBase d (w_path t)‖ < r_loc :=
        ((continuous_norm.comp (s31b2a_hitBase_cont d)).continuousAt.tendsto.comp
          h0_mem.2.2.continuousAt.tendsto).eventually
          (gt_mem_nhds (by dsimp only [Function.comp_def]; rw [hhb0', norm_zero]; exact hr_loc_pos))
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by linarith : (0 : ℝ) < R_d),
        h1, h2, hhit_nhd] with t ht ht1 ht2 hht
      have hUt := hU_d t ht
      exact hloc_hit c d (s31b2a_radScale t w) (w_path t)
        ⟨ht1, hUt.1.2.1, hUt.1.2.2⟩ ⟨ht2, hUt.2.1.2.1, hUt.2.1.2.2⟩ hht
    have hdisc := hA0b.2.1 (hAtlas_all p hpΩ) (by linarith : (0 : ℝ) < R_d)
      (f₁ := fun t => H p c (s31b2a_radScale t w)) (f₂ := fun t => H p d (w_path t))
      (fun t ht => by
        have hloc_t := hC2 p hp2 c (s31b2a_radScale t w) (hU_d t ht).1
        set i := (H p c (s31b2a_radScale t w)).1
        have hi : AtlasInChart (Cf p).O (H p c (s31b2a_radScale t w)) i := by
          change (H p c (s31b2a_radScale t w)).2 ∈ (Cf p).O i i
          rw [((hAtlas_all p hpΩ).2.2.1 i).1]; exact hloc_t.1
        obtain ⟨hev, han, _, _⟩ := hloc_t.2 i hi
        have hcomp : AnalyticAt ℂ (fun s => (p, s31b2a_radScale s w)) t :=
          analyticAt_const.prod (s31b2a_radScale_analyticAt w t)
        exact ⟨i, hcomp.continuousAt.tendsto.eventually hev, han.comp_of_eq hcomp rfl⟩)
      (fun t ht => by
        have hUt := hU_d t ht
        have hloc_t := hC2 p hp2 d (w_path t) hUt.2.1
        set j := (H p d (w_path t)).1
        have hj : AtlasInChart (Cf p).O (H p d (w_path t)) j := by
          change (H p d (w_path t)).2 ∈ (Cf p).O j j
          rw [((hAtlas_all p hpΩ).2.2.1 j).1]; exact hloc_t.1
        obtain ⟨hev, han, _, _⟩ := hloc_t.2 j hj
        have hcomp : AnalyticAt ℂ (fun s => (p, w_path s)) t := analyticAt_const.prod hUt.2.2
        exact ⟨j, hcomp.continuousAt.tendsto.eventually hev, han.comp_of_eq hcomp rfl⟩)
      hnear0
    simpa [s31b2a_radScale_one] using hdisc 1 (by simp [Metric.mem_ball, hRd])
  -- Step 3: Prove Clause 4 ← on ball p₀ δ_1 ×ˢ VBig r_rad4
  have h4_bwd : ∀ p ∈ Metric.ball p₀ δ_1, ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
      w ∈ VBig r_rad4 c → w' ∈ VBig r_rad4 d →
      (∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
        (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ) →
      AtlasSame (Cf p).O (Cf p).phi (H p c w) (H p d w') := by
    intro p hp c d w w' hw hw' hhit
    have hp2 : p ∈ Metric.ball p₀ (2 * δ_1) :=
      Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hp) (by linarith))
    obtain ⟨hw_an, hw_one, hw_path_spec⟩ := hrad4_spec p hp c d w w' hw hw' hhit
    set w_path : ℂ → (Fin 5 → ℂ) := fun t =>
      hitTransition (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N r_N
        (Equiv.refl _) c d (s31b2a_radScale t w)
    let U : Set ℂ := {t : ℂ | s31b2a_radScale t w ∈ V74 r_1 c ∧ w_path t ∈ V74 r_1 d ∧
      AnalyticAt ℂ w_path t}
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro t ⟨ht1, ht2, ht3⟩
      have h1 : ∀ᶠ s in 𝓝 t, s31b2a_radScale s w ∈ V74 r_1 c :=
        (s31b2a_radScale_analyticAt w t).continuousAt.tendsto.eventually
          ((s31b2a_isOpen_V74 r_1 c).mem_nhds ht1)
      have h2 : ∀ᶠ s in 𝓝 t, w_path s ∈ V74 r_1 d :=
        ht3.continuousAt.tendsto.eventually ((s31b2a_isOpen_V74 r_1 d).mem_nhds ht2)
      filter_upwards [h1, h2, ht3.eventually_analyticAt] with s hs1 hs2 hs3
      exact ⟨hs1, hs2, hs3⟩
    have hcb_sub : Metric.closedBall (0 : ℂ) 1 ⊆ U := by
      intro t ht
      have ht_le : ‖t‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using ht
      have h1 : s31b2a_radScale t w ∈ V74 r_1 c := by
        refine ⟨?_, by simp [s31b2a_radScale]; linarith [hw.2.1],
          by simp [s31b2a_radScale]; linarith [hw.2.2]⟩
        rw [s31b2a_hitBase_radScale, norm_smul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht_le)
          (lt_of_lt_of_le hw.1 hr_rad4_le)
      exact ⟨h1, (hw_path_spec t ht).1, hw_an t ht⟩
    obtain ⟨ε, hε_pos, hthick⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU_open hcb_sub
    have hball_sub : Metric.ball (0 : ℂ) (1 + ε) ⊆ U := fun t ht => by
      apply hthick; rw [Metric.mem_thickening_iff]
      by_cases ht1 : ‖t‖ ≤ 1
      · exact ⟨t, by simpa [Metric.mem_closedBall, dist_zero_right] using ht1, by simpa using hε_pos⟩
      · push Not at ht1
        have ht_ne : t ≠ 0 := by intro h; subst h; simp at ht1; linarith
        refine ⟨(‖t‖ : ℂ)⁻¹ * t, by simp [Metric.mem_closedBall, dist_zero_right,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht_ne)], ?_⟩
        have hsub : t - (‖t‖ : ℂ)⁻¹ * t = ((1 - ‖t‖⁻¹ : ℝ) : ℂ) * t := by push_cast; ring
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht1.le))]
        have : (1 - ‖t‖⁻¹) * ‖t‖ = ‖t‖ - 1 := by field_simp [norm_ne_zero_iff.mpr ht_ne]
        have ht_lt : ‖t‖ < 1 + ε := by simpa [Metric.mem_ball, dist_zero_right] using ht
        linarith
    simpa [hw_one] using hrad_disc p hp2 c d w w_path (1 + ε) (by linarith) hball_sub
      (Filter.Eventually.mono (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)
        fun t ht => (hw_path_spec t ht).2)
  -- Step 4: Prove Clause 4 → on a shrunk ball p₀ δ_e ×ˢ VBig r_e via Compactness Lemma 2
  have h4_fwd_pair : ∀ cd : (Bool × Bool) × (Bool × Bool),
      ∃ δ_cd r_cd : ℝ, 0 < δ_cd ∧ δ_cd ≤ δ_1 ∧ 0 < r_cd ∧ r_cd ≤ r_rad4 ∧
        ∀ p ∈ Metric.ball p₀ δ_cd, ∀ w w' : Fin 5 → ℂ,
          w ∈ VBig r_cd cd.1 → w' ∈ VBig r_cd cd.2 →
          AtlasSame (Cf p).O (Cf p).phi (H p cd.1 w) (H p cd.2 w') →
          ∃ s τ : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
            (hitBase cd.1 w) (canonDir (fun x => F_N (p, x)) cd.1 w) cd.2 w' s τ := by
    rintro ⟨c, d⟩
    by_contra hno
    push Not at hno
    have hex : ∀ n : ℕ,
        ∃ p ∈ Metric.ball p₀ (min δ_1 (1 / (n + 1 : ℝ))),
        ∃ w w' : Fin 5 → ℂ,
          w ∈ VBig (min r_rad4 (1 / (n + 1 : ℝ))) c ∧
          w' ∈ VBig (min r_rad4 (1 / (n + 1 : ℝ))) d ∧
          AtlasSame (Cf p).O (Cf p).phi (H p c w) (H p d w') ∧
          ∀ s τ : ℂ, ¬ canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
            (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d w' s τ := by
      intro n
      have hδn : 0 < min δ_1 (1 / (n + 1 : ℝ)) := lt_min hδ1_pos (by positivity)
      have hrn : 0 < min r_rad4 (1 / (n + 1 : ℝ)) := lt_min hr_rad4_pos (by positivity)
      exact hno (min δ_1 (1 / (n + 1 : ℝ))) (min r_rad4 (1 / (n + 1 : ℝ)))
        hδn (min_le_left _ _) hrn (min_le_left _ _)
    choose ps hps ws ws' hws hws' hsame hnohit using hex
    set M : ℝ := max r_rad4 2
    have hK_comp : IsCompact (Metric.closedBall (0 : Fin 5 → ℂ) M ×ˢ Metric.closedBall (0 : Fin 5 → ℂ) M) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hmem_K : ∀ n, (ws n, ws' n) ∈
        Metric.closedBall (0 : Fin 5 → ℂ) M ×ˢ Metric.closedBall (0 : Fin 5 → ℂ) M := fun n =>
      ⟨s31b2a_mem_closedBall_of_bounds (le_trans (hws n).1.le (min_le_left _ _))
         (by linarith [(hws n).2.1]) (by linarith [(hws n).2.2]) (le_max_left _ _) (le_max_right _ _),
       s31b2a_mem_closedBall_of_bounds (le_trans (hws' n).1.le (min_le_left _ _))
         (by linarith [(hws' n).2.1]) (by linarith [(hws' n).2.2]) (le_max_left _ _) (le_max_right _ _)⟩
    obtain ⟨⟨w_inf, w'_inf⟩, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hmem_K
    have hw_lim : Tendsto (fun m => ws (φ m)) atTop (𝓝 w_inf) :=
      continuous_fst.continuousAt.tendsto.comp hφ_lim
    have hw'_lim : Tendsto (fun m => ws' (φ m)) atTop (𝓝 w'_inf) :=
      continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hinv_lim : Tendsto (fun m => (1 / ((φ m : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    have hp_lim : Tendsto (fun m => ps (φ m)) atTop (𝓝 p₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun m => dist_nonneg)
        (fun m => le_trans (Metric.mem_ball.mp (hps (φ m))).le (min_le_right _ _)) hinv_lim
    have hhb_inf : hitBase c w_inf = 0 := s31b2a_hitBase_zero_of_lim hw_lim hinv_lim
      fun m => le_trans (hws (φ m)).1.le (min_le_right _ _)
    have hhb'_inf : hitBase d w'_inf = 0 := s31b2a_hitBase_zero_of_lim hw'_lim hinv_lim
      fun m => le_trans (hws' (φ m)).1.le (min_le_right _ _)
    have hw3_inf : ‖w_inf 3‖ ≤ 3 / 2 := s31b2a_coord_le_of_lim hw_lim 3 fun m => (hws (φ m)).2.1.le
    have hw4_inf : ‖w_inf 4‖ ≤ 3 / 2 := s31b2a_coord_le_of_lim hw_lim 4 fun m => (hws (φ m)).2.2.le
    have hw'3_inf : ‖w'_inf 3‖ ≤ 3 / 2 := s31b2a_coord_le_of_lim hw'_lim 3 fun m => (hws' (φ m)).2.1.le
    have hw'4_inf : ‖w'_inf 4‖ ≤ 3 / 2 := s31b2a_coord_le_of_lim hw'_lim 4 fun m => (hws' (φ m)).2.2.le
    have hw_inf_V74 : w_inf ∈ V74 r_1 c :=
      ⟨by rw [hhb_inf, norm_zero]; exact hr1_pos, by linarith, by linarith⟩
    have hw'_inf_V74 : w'_inf ∈ V74 r_1 d :=
      ⟨by rw [hhb'_inf, norm_zero]; exact hr1_pos, by linarith, by linarith⟩
    have hp₀2 : p₀ ∈ Metric.ball p₀ (2 * δ_1) := Metric.mem_ball_self (by linarith)
    -- Apply relative Hausdorffness in limit charts i_lim, j_lim
    have hloc_w := hC2 p₀ hp₀2 c w_inf hw_inf_V74
    have hloc_w' := hC2 p₀ hp₀2 d w'_inf hw'_inf_V74
    set i_lim : ι := (H p₀ c w_inf).1
    set j_lim : ι := (H p₀ d w'_inf).1
    have hi_lim : AtlasInChart (Cf p₀).O (H p₀ c w_inf) i_lim := by
      change (H p₀ c w_inf).2 ∈ (Cf p₀).O i_lim i_lim
      rw [((hAtlas_all p₀ hp₀).2.2.1 i_lim).1]; exact hloc_w.1
    have hj_lim : AtlasInChart (Cf p₀).O (H p₀ d w'_inf) j_lim := by
      change (H p₀ d w'_inf).2 ∈ (Cf p₀).O j_lim j_lim
      rw [((hAtlas_all p₀ hp₀).2.2.1 j_lim).1]; exact hloc_w'.1
    obtain ⟨hi_ev, hi_an, _, _⟩ := hloc_w.2 i_lim hi_lim
    obtain ⟨hj_ev, hj_an, _, hj_inv⟩ := hloc_w'.2 j_lim hj_lim
    have hi_seq := (hp_lim.prodMk_nhds hw_lim).eventually hi_ev
    have hj_seq := (hp_lim.prodMk_nhds hw'_lim).eventually hj_ev
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hi_seq.and hj_seq)
    have hps_Ω : ∀ m, ps (φ m) ∈ Ω_cov := fun m =>
      hball2 (Metric.mem_ball.mpr (lt_trans (lt_of_lt_of_le (Metric.mem_ball.mp (hps (φ m)))
        (min_le_left _ _)) (by linarith)))
    -- The same H from hLoc represents the original Q at the original mark.
    -- Both hit limits have hitBase = 0, so both lie in the very same hC4 window.
    obtain ⟨r_loc, hr_loc_pos, -, hNear, -⟩ := hC4 p₀ hp₀2
    have hCenter (e : Bool × Bool) (w : Fin 5 → ℂ) (hw : w ∈ V74 r_1 e)
        (hzero : hitBase e w = 0) :
        ∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasSame (Cf p₀).O (Cf p₀).phi (H p₀ e w) ((Cf p₀).Q 0 a b z) := by
      have hsmall : w ∈ V74 r_loc e :=
        ⟨by rw [hzero, norm_zero]; exact hr_loc_pos, hw.2.1, hw.2.2⟩
      obtain ⟨a, b, z, hsame, -, -⟩ := hNear e w hsmall
      exact ⟨a, b, z, by simpa only [hzero, (hPt p₀ hp₀).2.2.1] using hsame⟩
    have hsame_lim : AtlasSame (Cf p₀).O (Cf p₀).phi (H p₀ c w_inf) (H p₀ d w'_inf) := by
      have hshift : Tendsto (fun m => m + N) atTop atTop := tendsto_add_atTop_nat N
      have hlim_y1 : Tendsto (fun m => atlasCoord (Cf (ps (φ (m + N)))).phi
          (H (ps (φ (m + N))) c (ws (φ (m + N)))) i_lim) atTop (𝓝 (H p₀ c w_inf).2) := by
        have h1 := hi_an.continuousAt.tendsto.comp ((hp_lim.prodMk_nhds hw_lim).comp hshift)
        have hval : atlasCoord (Cf p₀).phi (H p₀ c w_inf) i_lim = (H p₀ c w_inf).2 :=
          ((hAtlas_all p₀ hp₀).2.2.1 i_lim).2 _ hloc_w.1
        simpa [Function.comp_def, Cf, hval] using h1
      have hlim_y2 : Tendsto (fun m => atlasCoord (Cf (ps (φ (m + N)))).phi
          (H (ps (φ (m + N))) d (ws' (φ (m + N)))) j_lim) atTop (𝓝 (H p₀ d w'_inf).2) := by
        have h1 := hj_an.continuousAt.tendsto.comp ((hp_lim.prodMk_nhds hw'_lim).comp hshift)
        have hval : atlasCoord (Cf p₀).phi (H p₀ d w'_inf) j_lim = (H p₀ d w'_inf).2 :=
          ((hAtlas_all p₀ hp₀).2.2.1 j_lim).2 _ hloc_w'.1
        simpa [Function.comp_def, Cf, hval] using h1
      have hsame_ij : ∀ m, AtlasSame (Cf (ps (φ (m + N)))).O (Cf (ps (φ (m + N)))).phi
          (i_lim, atlasCoord (Cf (ps (φ (m + N)))).phi (H (ps (φ (m + N))) c (ws (φ (m + N)))) i_lim)
          (j_lim, atlasCoord (Cf (ps (φ (m + N)))).phi (H (ps (φ (m + N))) d (ws' (φ (m + N)))) j_lim) := by
        intro m
        have hA_m := hAtlas_all (ps (φ (m + N))) (hps_Ω (m + N))
        have h1 := (hN (m + N) (Nat.le_add_left N m)).1
        have h2 := (hN (m + N) (Nat.le_add_left N m)).2
        exact s31b2a_atlasSame_trans hA_m (s31b2a_atlasSame_symm hA_m ⟨h1, rfl⟩)
          (s31b2a_atlasSame_trans hA_m (hsame (φ (m + N))) ⟨h2, rfl⟩)
      exact hRelHaus i_lim j_lim (H p₀ c w_inf).2 (H p₀ d w'_inf).2
        (hCenter c w_inf hw_inf_V74 hhb_inf) (hCenter d w'_inf hw'_inf_V74 hhb'_inf)
        ⟨fun m => ps (φ (m + N)),
         fun m => atlasCoord (Cf (ps (φ (m + N)))).phi (H (ps (φ (m + N))) c (ws (φ (m + N)))) i_lim,
         fun m => ⟨hps_Ω (m + N), (hsame_ij m).1⟩,
         hp_lim.comp hshift, hlim_y1,
         hlim_y2.congr fun m => ((hsame_ij m).2).symm⟩
    -- Use hLoc Clause 5b at p₀ to get zero-time canonHitAt at (p₀, w_inf, w'_inf)
    obtain ⟨s_inf, hhit_inf⟩ := (hC5 p₀ hp₀2).2 c d w_inf w'_inf hw_inf_V74 hw'_inf_V74 hhb_inf hhb'_inf hsame_lim
    have hw_inf_can : w_inf ∈ canonChart r_N c :=
      ⟨by rw [hhb_inf, norm_zero]; exact hrN_pos, by linarith, by linarith⟩
    have hw'_inf_can : w'_inf ∈ canonChart r_N d :=
      ⟨by rw [hhb'_inf, norm_zero]; exact hrN_pos, by linarith, by linarith⟩
    have hov_inf : w_inf ∈ hitOverlap (fun x => F_N (p₀, x)) (fun x k t => γ_N (p₀, x, k, t))
        Tm_N r_N c d := ⟨hw_inf_can, w'_inf, hw'_inf_can, s_inf, 0, hhit_inf⟩
    have htr_inf : hitTransition (fun x => F_N (p₀, x)) (fun x k t => γ_N (p₀, x, k, t)) Tm_N r_N
        (Equiv.refl _) c d w_inf = w'_inf :=
      (s31b2a_hitTransition_spec hHitUniq (hHit_all p₀ hp₀) hov_inf).2.2 w'_inf s_inf 0 hw'_inf_can hhit_inf
    -- Joint openness/analyticity of hitTransition at (p₀, w_inf) on ball (p₀, w_inf) ε_h
    obtain ⟨hov_ev, htr_an⟩ := hA0b.1 hΩ_open hrN_pos le_rfl hF_an hγ_an hHit_all hp₀ hov_inf
    have htr_in_V74 : ∀ᶠ q : H1PassiveParameterV1 k × (Fin 5 → ℂ) in 𝓝 (p₀, w_inf),
        hitTransition (fun x => F_N (q.1, x)) (fun x k t => γ_N (q.1, x, k, t)) Tm_N r_N
          (Equiv.refl _) c d q.2 ∈ V74 r_1 d :=
      htr_an.continuousAt.tendsto.eventually
        ((s31b2a_isOpen_V74 r_1 d).mem_nhds (by rw [htr_inf]; exact hw'_inf_V74))
    obtain ⟨ε_h, hεh_pos, hεh⟩ := Metric.eventually_nhds_iff.mp
      (hov_ev.and (htr_an.eventually_analyticAt.and htr_in_V74))
    -- Joint holomorphic IFT at (p₀, w'_inf) in chart j_lim
    obtain ⟨e_inv, he_inv⟩ := hj_inv hw'3_inf hw'4_inf
    obtain ⟨U_ift, hU_open, hU_mem, hU_inj⟩ := s31b2a_joint_ift_injOn hj_an he_inv
    -- Define w''_m := hitTransition ... (ws (φ m)) → w'_inf
    let w'' : ℕ → (Fin 5 → ℂ) := fun m =>
      hitTransition (fun x => F_N (ps (φ m), x)) (fun x k t => γ_N (ps (φ m), x, k, t)) Tm_N r_N
        (Equiv.refl _) c d (ws (φ m))
    have hw''_lim : Tendsto w'' atTop (𝓝 w'_inf) := by
      rw [← htr_inf]; exact htr_an.continuousAt.tendsto.comp (hp_lim.prodMk_nhds hw_lim)
    have ⟨hz0, hz1, hz2⟩ := s31b2a_hitBase_eq_zero_coords hhb_inf
    have hsmall_ev : ∀ᶠ m in atTop,
        dist (ps (φ m)) p₀ < min δ_1 (ε_h / 2) ∧
        ‖ws (φ m) - w_inf‖ < min (ε_h / 4) (r_1 / 4) ∧
        (ps (φ m), ws' (φ m)) ∈ U_ift ∧ (ps (φ m), w'' m) ∈ U_ift ∧
        AtlasInChart (Cf (ps (φ m))).O (H (ps (φ m)) d (ws' (φ m))) j_lim ∧
        AtlasInChart (Cf (ps (φ m))).O (H (ps (φ m)) d (w'' m)) j_lim :=
      ((tendsto_iff_dist_tendsto_zero.mp hp_lim).eventually
          (gt_mem_nhds (lt_min hδ1_pos (by positivity)))).and
        (((tendsto_iff_norm_sub_tendsto_zero.mp hw_lim).eventually
            (gt_mem_nhds (lt_min (by positivity) (by positivity)))).and
          (((hp_lim.prodMk_nhds hw'_lim).eventually (hU_open.mem_nhds hU_mem)).and
            (((hp_lim.prodMk_nhds hw''_lim).eventually (hU_open.mem_nhds hU_mem)).and
              (((hp_lim.prodMk_nhds hw'_lim).eventually hj_ev).and
                ((hp_lim.prodMk_nhds hw''_lim).eventually hj_ev)))))
    obtain ⟨m, hm_p, hm_w, hm_u1, hm_u2, hm_j1, hm_j2⟩ := hsmall_ev.exists
    set pm := ps (φ m)
    set wm := ws (φ m)
    set w'm := ws' (φ m)
    set w''m := w'' m
    have hpm2 : pm ∈ Metric.ball p₀ (2 * δ_1) :=
      Metric.mem_ball.mpr (lt_trans (lt_of_lt_of_le hm_p (min_le_left _ _)) (by linarith))
    have hpmΩ : pm ∈ Ω_cov := hball2 hpm2
    have hm_coord : ∀ i : Fin 5, ‖wm i - w_inf i‖ < min (ε_h / 4) (r_1 / 4) := fun i =>
      lt_of_le_of_lt (norm_le_pi_norm (wm - w_inf) i) hm_w
    -- For every t ∈ ball 0 (3/2), (pm, radScale t wm) ∈ ball (p₀, w_inf) ε_h!
    have hdisc_mem : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2),
        dist (pm, s31b2a_radScale t wm) (p₀, w_inf) < ε_h ∧
        s31b2a_radScale t wm ∈ V74 r_1 c := by
      intro t ht
      have ht_lt : ‖t‖ < 3 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have hdist_w : dist (s31b2a_radScale t wm) w_inf < ε_h := by
        rw [dist_eq_norm, pi_norm_lt_iff hεh_pos]
        intro i; fin_cases i
        · have h0 : ‖wm 0‖ < ε_h / 4 := by simpa [hz0] using lt_of_lt_of_le (hm_coord 0) (min_le_left _ _)
          have := mul_le_mul ht_lt.le h0.le (norm_nonneg _) (by norm_num)
          change ‖t * wm 0 - w_inf 0‖ < ε_h; rw [hz0, sub_zero, norm_mul]; linarith
        · have h1 : ‖wm 1‖ < ε_h / 4 := by simpa [hz1] using lt_of_lt_of_le (hm_coord 1) (min_le_left _ _)
          have := mul_le_mul ht_lt.le h1.le (norm_nonneg _) (by norm_num)
          change ‖t * wm 1 - w_inf 1‖ < ε_h; rw [hz1, sub_zero, norm_mul]; linarith
        · have h2 : ‖wm 2‖ < ε_h / 4 := by simpa [hz2] using lt_of_lt_of_le (hm_coord 2) (min_le_left _ _)
          have := mul_le_mul ht_lt.le h2.le (norm_nonneg _) (by norm_num)
          change ‖t * wm 2 - w_inf 2‖ < ε_h; rw [hz2, sub_zero, norm_mul]; linarith
        · have h3 := lt_of_lt_of_le (hm_coord 3) (min_le_left _ _)
          change ‖wm 3 - w_inf 3‖ < ε_h; linarith
        · have h4 := lt_of_lt_of_le (hm_coord 4) (min_le_left _ _)
          change ‖wm 4 - w_inf 4‖ < ε_h; linarith
      have hdist_prod : dist (pm, s31b2a_radScale t wm) (p₀, w_inf) < ε_h := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le hm_p (by linarith [min_le_right δ_1 (ε_h / 2)])) hdist_w
      have hV74_t : s31b2a_radScale t wm ∈ V74 r_1 c := by
        refine ⟨?_, by simp [s31b2a_radScale]; linarith [(hws (φ m)).2.1],
          by simp [s31b2a_radScale]; linarith [(hws (φ m)).2.2]⟩
        rw [s31b2a_hitBase_radScale, norm_smul]
        have hhb_lt : ‖hitBase c wm‖ < r_1 / 4 := by
          rw [pi_norm_lt_iff (by positivity)]
          intro q; simp only [hitBase]; split_ifs
          · simp; positivity
          · simpa [hz0] using lt_of_lt_of_le (hm_coord 0) (min_le_right _ _)
          · simpa [hz1] using lt_of_lt_of_le (hm_coord 1) (min_le_right _ _)
          · simpa [hz2] using lt_of_lt_of_le (hm_coord 2) (min_le_right _ _)
        have := mul_le_mul ht_lt.le hhb_lt.le (norm_nonneg _) (by norm_num)
        linarith
      exact ⟨hdist_prod, hV74_t⟩
    -- Clopen disc propagation on ball 0 (3/2) gives AtlasSame (H pm c wm) (H pm d w''m)
    let w_path_m : ℂ → (Fin 5 → ℂ) := fun t =>
      hitTransition (fun x => F_N (pm, x)) (fun x k t => γ_N (pm, x, k, t)) Tm_N r_N
        (Equiv.refl _) c d (s31b2a_radScale t wm)
    have hw_path_m_spec : ∀ t ∈ Metric.ball (0 : ℂ) (3 / 2),
        s31b2a_radScale t wm ∈ hitOverlap (fun x => F_N (pm, x)) (fun x k t => γ_N (pm, x, k, t))
          Tm_N r_N c d ∧
        AnalyticAt ℂ w_path_m t ∧ w_path_m t ∈ V74 r_1 d := by
      intro t ht
      obtain ⟨hov_t, han_t, hv_t⟩ := hεh (hdisc_mem t ht).1
      exact ⟨hov_t, han_t.comp_of_eq (analyticAt_const.prod (s31b2a_radScale_analyticAt wm t)) rfl, hv_t⟩
    have hsame_c_w'' : AtlasSame (Cf pm).O (Cf pm).phi (H pm c wm) (H pm d w''m) := by
      have hres := hrad_disc pm hpm2 c d wm w_path_m (3 / 2) (by norm_num)
        (fun t ht => ⟨(hdisc_mem t ht).2, (hw_path_m_spec t ht).2.2, (hw_path_m_spec t ht).2.1⟩)
        (Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℂ) (by norm_num)) fun t ht =>
          (s31b2a_hitTransition_spec hHitUniq (hHit_all pm hpmΩ) (hw_path_m_spec t ht).1).2.1)
      simpa [w_path_m, w''m, w'', s31b2a_radScale_one] using hres
    -- Combine with hsame (φ m) to get w'm = w''m via IFT injectivity
    have hsame_w'_w'' : AtlasSame (Cf pm).O (Cf pm).phi (H pm d w'm) (H pm d w''m) :=
      s31b2a_atlasSame_trans (hAtlas_all pm hpmΩ)
        (s31b2a_atlasSame_symm (hAtlas_all pm hpmΩ) (hsame (φ m))) hsame_c_w''
    have hcoord_eq : atlasCoord (Cf pm).phi (H pm d w'm) j_lim =
        atlasCoord (Cf pm).phi (H pm d w''m) j_lim :=
      s31b2a_atlasCoord_eq_of_same (hAtlas_all pm hpmΩ) hsame_w'_w'' hm_j1 hm_j2
    have hw'_eq_w'' : w'm = w''m := hU_inj pm w'm w''m hm_u1 hm_u2 hcoord_eq
    have hov_1 : wm ∈ hitOverlap (fun x => F_N (pm, x)) (fun x k t => γ_N (pm, x, k, t))
        Tm_N r_N c d := by
      simpa [s31b2a_radScale_one] using (hw_path_m_spec 1 (by simp [Metric.mem_ball]; norm_num)).1
    obtain ⟨s1, τ1, hh1⟩ := (s31b2a_hitTransition_spec hHitUniq (hHit_all pm hpmΩ) hov_1).2.1
    exact hnohit (φ m) s1 τ1 (by change canonHitAt _ _ _ _ _ _ w'm _ _; rwa [hw'_eq_w''])
  choose δ_cd r_cd hδcd_pos hδcd_le hrcd_pos hrcd_le h4_cd using h4_fwd_pair
  set δ_e : ℝ := (Finset.univ : Finset ((Bool × Bool) × (Bool × Bool))).inf' Finset.univ_nonempty δ_cd
  set r_e : ℝ := (Finset.univ : Finset ((Bool × Bool) × (Bool × Bool))).inf' Finset.univ_nonempty r_cd
  have hδe_pos : 0 < δ_e := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun cd _ => hδcd_pos cd
  have hre_pos : 0 < r_e := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun cd _ => hrcd_pos cd
  have hδe_le_cd : ∀ cd, δ_e ≤ δ_cd cd := fun cd => Finset.inf'_le δ_cd (Finset.mem_univ cd)
  have hre_le_cd : ∀ cd, r_e ≤ r_cd cd := fun cd => Finset.inf'_le r_cd (Finset.mem_univ cd)
  have hδe_le1 : δ_e ≤ δ_1 := le_trans (hδe_le_cd ((false, false), (false, false))) (hδcd_le _)
  have hre_le4 : r_e ≤ r_rad4 := le_trans (hre_le_cd ((false, false), (false, false))) (hrcd_le _)
  have hre_le1 : r_e ≤ r_1 := le_trans hre_le4 hr_rad4_le
  have hball_e_sub1 : Metric.ball p₀ δ_e ⊆ Metric.ball p₀ δ_1 := Metric.ball_subset_ball hδe_le1
  have hball_e_sub2 : Metric.ball p₀ δ_e ⊆ Metric.ball p₀ (2 * δ_1) := Metric.ball_subset_ball (by linarith)
  have hVBig_sub_V74 : ∀ {r : ℝ} {c : Bool × Bool}, r ≤ r_1 → VBig r c ⊆ V74 r_1 c :=
    fun hr w hw => ⟨lt_of_lt_of_le hw.1 hr, by linarith [hw.2.1], by linarith [hw.2.2]⟩
  refine ⟨δ_e, r_e, H, τH, hδe_pos, hball_e_sub2.trans hball2, hre_pos,
    lt_of_le_of_lt hre_le1 hr1_lt_rN, by linarith [h20r1_lt], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp c w hw
    have hloc := hC2 p (hball_e_sub2 hp) c w (hVBig_sub_V74 hre_le1 hw)
    exact ⟨hloc.1, fun i hi => let ⟨h1, h2, h3, h4⟩ := hloc.2 i hi; ⟨h1, h2, h3, h4 hw.2.1.le hw.2.2.le⟩⟩
  · intro p hp c w hw i j hi hj
    exact hC3 p (hball_e_sub2 hp) c w (hVBig_sub_V74 hre_le1 hw) i j hi hj
  · intro p hp c d w w' hw hw'
    exact ⟨fun hsame => h4_cd (c, d) p (Metric.ball_subset_ball (hδe_le_cd (c, d)) hp) w w'
        ⟨lt_of_lt_of_le hw.1 (hre_le_cd (c, d)), hw.2.1, hw.2.2⟩
        ⟨lt_of_lt_of_le hw'.1 (hre_le_cd (c, d)), hw'.2.1, hw'.2.2⟩ hsame,
      fun hhit => h4_bwd p (hball_e_sub1 hp) c d w w'
        ⟨lt_of_lt_of_le hw.1 hre_le4, hw.2.1, hw.2.2⟩ ⟨lt_of_lt_of_le hw'.1 hre_le4, hw'.2.1, hw'.2.2⟩ hhit⟩
  · intro ρ hρ_pos
    obtain ⟨r_rad, hr_rad_pos, hr_rad_le, hrad_spec⟩ :=
      s31b2a_radial_hit_path_cont hB1 hA0b hHitUniq hΩ_open hrN_pos h3rN hδ1_pos hball2
        hF_an hγ_an hHit_all (R_in := 5 / 4) (R_out := 3 / 2) (r_tgt := min r_e ρ)
        (by norm_num) (by norm_num) (by norm_num) (lt_min hre_pos hρ_pos)
        (lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt hre_le1 hr1_lt_rN))
    exact ⟨r_rad, hr_rad_pos, hr_rad_le, fun p hp c d w w' hw hw' hhit =>
      let ⟨han, hone, hspec⟩ := hrad_spec p (hball_e_sub1 hp) c d w w' hw hw' hhit; ⟨_, han, hone, hspec⟩⟩
  · intro p hp
    obtain ⟨r_loc, hr_loc_pos, _, hloc_sky, _⟩ := hC4 p (hball_e_sub2 hp)
    exact ⟨min r_loc r_e, lt_min hr_loc_pos hre_pos, min_le_right _ _, fun c w hw =>
      hloc_sky c w ⟨lt_of_lt_of_le hw.1 (min_le_left _ _), by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  · intro p hp ab1 ab2 z
    obtain ⟨c, w, _, hhb, hw3, hw4, hsame⟩ := (hC5 p (hball_e_sub2 hp)).1 ab1 ab2 z
    exact ⟨c, w, ⟨by rw [hhb, norm_zero]; exact hre_pos, by linarith, by linarith⟩, hhb, hw3, hw4, hsame⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
