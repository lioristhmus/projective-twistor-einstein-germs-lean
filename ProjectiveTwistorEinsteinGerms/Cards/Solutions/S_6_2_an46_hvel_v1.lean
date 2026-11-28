module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an46_hvel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import Mathlib.Tactic.FinCases

/-!
# Proof card: physical velocity match `hvel` along concrete rays (Section 6.2)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Metric FixedTangent PlaneWaves CoordinateFields

private theorem an46hv_geodesicVelocity (reparam : T_4_2_flow_reparam) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T)
    {y k₁ x₁ k₁' x₀ k₀ : Point} {s₁ s₂ τ₁ τ₂ t : ℂ}
    (hy : ‖y‖ < R) (hk₁ : ‖k₁‖ < K) (hx₁ : ‖x₁‖ < R) (hk₁' : ‖k₁'‖ < K)
    (hx₀ : ‖x₀‖ < R) (hk₀ : ‖k₀‖ < K) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hτ₁ : ‖τ₁‖ < T) (hτ₂ : ‖τ₂‖ < T) (hτ : ‖τ₁ + s₁⁻¹ * τ₂‖ < T)
    (hu₀ : ‖-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)‖ < T) (ht : ‖t‖ < T)
    (h1 : γ y k₁ τ₁ = x₁) (h1' : deriv (γ y k₁) τ₁ = s₁ • k₁')
    (h2 : γ x₁ k₁' τ₂ = x₀) (h2' : deriv (γ x₁ k₁') τ₂ = s₂ • k₀)
    (hΓt : γ x₀ k₀ t = y)
    (hinj : ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T → γ x₀ k₀ t = γ x₀ k₀ t' → t = t') :
    deriv (γ x₀ k₀) t = (s₁ * s₂)⁻¹ • k₁ := by
  have hmet : ∀ y : Point, ‖y‖ < ρ₀ →
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧ (g y).det ≠ 0 :=
    fun y hy => ⟨(hflow.2.2.2.2.1 y hy).1, (hflow.2.2.2.2.1 y hy).2.2⟩
  have hgeo := hflow.2.2.2.2.2.2.1
  have hbd := hflow.2.2.2.2.2.2.2.2.1
  have hT0 : 0 < T := by linarith [hflow.1, hflow.2.1]
  have hs : s₁ * s₂ ≠ 0 := mul_ne_zero hs₁ hs₂
  have hk : s₁⁻¹ • deriv (γ y k₁) τ₁ = k₁' := by
    rw [h1', smul_smul, inv_mul_cancel₀ hs₁, one_smul]
  have A := reparam g γ ρ₀ R K T hmet hgeo hbd y k₁ τ₁ s₁⁻¹ hy hk₁ hτ₁
    (by rw [h1]; exact hx₁) (by rw [hk]; exact hk₁') τ₂ hτ₂ hτ
  rw [hk, h1, h2, h2'] at A
  obtain ⟨hA1, hA2⟩ := A
  have hD : deriv (γ y k₁) (τ₁ + s₁⁻¹ * τ₂) = (s₁ * s₂) • k₀ := by
    have h := congrArg (fun v : Point => s₁ • v) hA2
    simp only [smul_smul, mul_inv_cancel₀ hs₁, one_smul] at h
    exact h.symm
  have hk0 : (s₁ * s₂)⁻¹ • deriv (γ y k₁) (τ₁ + s₁⁻¹ * τ₂) = k₀ := by
    rw [hD, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h0 : τ₁ + s₁⁻¹ * τ₂ + (s₁ * s₂)⁻¹ * (-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)) = 0 := by
    rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hs, neg_one_mul, add_neg_cancel]
  have B := reparam g γ ρ₀ R K T hmet hgeo hbd y k₁ (τ₁ + s₁⁻¹ * τ₂) (s₁ * s₂)⁻¹ hy hk₁ hτ
    (by rw [← hA1]; exact hx₀) (by rw [hk0]; exact hk₀) (-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)) hu₀
    (by rw [h0, norm_zero]; exact hT0)
  rw [hk0, ← hA1, h0] at B
  obtain ⟨hy0, hyd, -⟩ := hgeo.2 y k₁ hy hk₁
  rw [hy0, hyd] at B
  have htu := hinj t _ ht hu₀ (hΓt.trans B.1.symm)
  rw [htu]
  exact B.2

private theorem an46hv_coef {m s₁ s₂ : ℂ} (hm : m ≠ 0) :
    (m * s₁ * s₂)⁻¹ * m = (s₁ * s₂)⁻¹ := by
  rw [mul_assoc, mul_inv, mul_comm m⁻¹ (s₁ * s₂)⁻¹, mul_assoc, inv_mul_cancel₀ hm, mul_one]

private theorem an46hv_spin_normal (a : Bool) (ζ : ℂ) (s : SpinIndex) :
    p1Spinor a ζ s = (if ‖ζ‖ ≤ 1 then 1 else ζ) *
      p1Spinor (p1Normal a ζ).1 (p1Normal a ζ).2 s := by
  unfold p1Normal
  by_cases h : ‖ζ‖ ≤ 1
  · simp [h]
  · have hζ : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one
    simp only [h, ↓reduceIte]
    cases a <;> fin_cases s <;> simp [p1Spinor, p1Hat, hζ]

private theorem an46hv_nullDir_normal (a b : Bool) (z : ℂ × ℂ) :
    nullDir (a, b) z = skyMult z • nullDir (skyChart a b z) (skyCoord a b z) := by
  funext p
  simp only [nullDir, Pi.smul_apply, smul_eq_mul, skyMult, skyChart, skyCoord]
  rw [an46hv_spin_normal a z.1 p.1, an46hv_spin_normal b z.2 p.2]
  ring

private theorem an46hv_skyMult_ne (z : ℂ × ℂ) : skyMult z ≠ 0 := by
  unfold skyMult
  apply mul_ne_zero
  · split_ifs with h
    · exact one_ne_zero
    · intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one
  · split_ifs with h
    · exact one_ne_zero
    · intro h0
      rw [h0, norm_zero] at h
      exact h zero_le_one

private theorem an46hv_skyTwistVelocity (reparam : T_4_2_flow_reparam) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    {ι : Type} (e : ι ≃ Bool × Bool) (φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (y : MPt) (a b : Bool) (ζ : ℂ × ℂ) (i : ι) {w₀ : Fin 5 → ℂ} {t : ℂ}
    (hy : ‖y‖ < R)
    (hk₁ : ‖(F y).mulVec (nullDir (skyChart a b ζ) (skyCoord a b ζ))‖ < K)
    (hbr : ∃ p : (Fin 5 → ℂ) × ℂ × ℂ,
      skyHits F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ) p.1 p.2.1 p.2.2)
    (hsp : ∃ s τ : ℂ, canonHitAt F γ Tm
      (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ Tm r e y a b ζ).2)
      (canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ Tm r e y a b ζ).2) (e i)
      (φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2) s τ)
    (hs₂ : hitSpeed F γ Tm e φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2 ≠ 0)
    (hw₀ : atlasCoord φ₀ (skyFamily F γ Tm r e y a b ζ) i = w₀)
    (hw₀c : w₀ ∈ canonChart r (e i))
    (htime : ∀ τ₂ : ℂ, canonHitAt F γ Tm
      (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ Tm r e y a b ζ).2)
      (canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ Tm r e y a b ζ).2) (e i)
      (φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2)
      (hitSpeed F γ Tm e φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2) τ₂ →
      ‖(skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.2 +
          (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.1⁻¹ * τ₂‖ < T ∧
      ‖-((skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.1 *
          hitSpeed F γ Tm e φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2) *
        ((skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.2 +
          (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.1⁻¹ * τ₂)‖ < T)
    (ht : ‖t‖ < T) (hΓt : γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t = y)
    {p : Index} (hp : 1 / 50 < ‖canonDir F (e i) w₀ p‖) :
    skyTwist F γ Tm r e φ₀ y a b ζ i • (F y).mulVec (nullDir (a, b) ζ) =
      deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) t := by
  have hB : skyHits F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)
      (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).1
      (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.1
      (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.2 := Classical.epsilon_spec hbr
  obtain ⟨hw₁, hs₁, hτ₁, h1, h1'⟩ := hB
  obtain ⟨τ₂, hhit₂⟩ := Classical.epsilon_spec hsp
  obtain ⟨hT1, hT2⟩ := htime τ₂ hhit₂
  obtain ⟨hτ₂, h2, h2'⟩ := hhit₂
  have h2'' : deriv (γ (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ Tm r e y a b ζ).2)
        (canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ Tm r e y a b ζ).2)) τ₂ =
      hitSpeed F γ Tm e φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2 •
        canonDir F (e i) (φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2) := h2'
  have hφ : φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2 = w₀ := hw₀
  rw [Equiv.apply_symm_apply, hφ] at h2 h2''
  have hframe := hflow.2.2.2.2.2.2.2.1
  have hx₁ : ‖hitBase (skyChart a b ζ)
      (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).1‖ < R := hw₁.1.trans_le hr
  have hx₀ : ‖hitBase (e i) w₀‖ < R := hw₀c.1.trans_le hr
  have hk₁' := hframe (skyChart a b ζ) _ (hitDir
    (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).1) hx₁ hw₁.2.1 hw₁.2.2
  have hk₀ : ‖canonDir F (e i) w₀‖ < K := hframe (e i) _ (hitDir w₀) hx₀ hw₀c.2.1 hw₀c.2.2
  have hinj : ∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T →
      γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t =
        γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t' → t = t' :=
    fun t t' ht ht' h => hflow.2.2.2.2.2.2.2.2.2.2.2.2 p _ _ hx₀ hk₀ hp t t' ht ht'
      (congrFun h p)
  have hv := an46hv_geodesicVelocity reparam hflow hy hk₁ hx₁ hk₁' hx₀ hk₀ hs₁ hs₂
    (lt_of_lt_of_le hτ₁ hTm) (lt_of_lt_of_le hτ₂ hTm) hT1 hT2 ht h1 h1' h2 h2'' hΓt hinj
  rw [hv]
  simp only [skyTwist]
  rw [an46hv_nullDir_normal, Matrix.mulVec_smul, smul_smul, an46hv_coef (an46hv_skyMult_ne ζ)]

private theorem an46hv_hit_time (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr : r ≤ R) (hTm : Tm ≤ T)
    (c d : Bool × Bool) {w w' : Fin 5 → ℂ} {s τ : ℂ}
    (hwc : w ∈ canonChart r c) (hw'c : w' ∈ canonChart r d)
    (hhit : canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w' s τ) :
    ‖τ‖ ≤ 200 / 23 * ‖hitBase c w‖ ∧ 1 / 6 ≤ ‖s‖ ∧ ‖s‖ ≤ 5 := by
  have hest := est g F γ ρ₀ R K T hflow
  have hbR : ‖hitBase c w‖ < R := lt_of_lt_of_le hwc.1 hr
  have hk3 := hest.1 c w hbR hwc.2.1 hwc.2.2
  have h3 := hest.2.2 r Tm hr hTm c d w w' s τ hwc hw'c hhit
  have hτT : ‖τ‖ < T := lt_of_lt_of_le hhit.1 hTm
  have hpos := hest.2.1 (hitBase c w) (canonDir F c w) τ hbR hk3.2.2 hτT
  have hz : hitBase d w' (p1Hat d.1, p1Hat d.2) = 0 := by simp [hitBase]
  have hcomp := norm_le_pi_norm
    (γ (hitBase c w) (canonDir F c w) τ - hitBase c w - τ • canonDir F c w) (p1Hat d.1, p1Hat d.2)
  have hval : (γ (hitBase c w) (canonDir F c w) τ - hitBase c w - τ • canonDir F c w)
      (p1Hat d.1, p1Hat d.2) =
      -(hitBase c w (p1Hat d.1, p1Hat d.2) +
        τ * canonDir F c w (p1Hat d.1, p1Hat d.2)) := by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hhit.2.1, hz]
    ring
  rw [hval, norm_neg] at hcomp
  have hsub := norm_sub_le (hitBase c w (p1Hat d.1, p1Hat d.2) +
    τ * canonDir F c w (p1Hat d.1, p1Hat d.2)) (hitBase c w (p1Hat d.1, p1Hat d.2))
  rw [add_sub_cancel_left, norm_mul] at hsub
  have hxq := norm_le_pi_norm (hitBase c w) (p1Hat d.1, p1Hat d.2)
  have hkq : ‖τ‖ * (1 / 8) ≤ ‖τ‖ * ‖canonDir F c w (p1Hat d.1, p1Hat d.2)‖ :=
    mul_le_mul_of_nonneg_left h3.2.2.2.le (norm_nonneg _)
  have hτ : ‖τ‖ ≤ 200 / 23 * ‖hitBase c w‖ := by linarith
  exact ⟨hτ, h3.2.1, h3.2.2.1⟩

private theorem an46hv_p1Normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split
  · rename_i h
    exact h
  · rename_i h
    show ‖ζ⁻¹‖ ≤ 1
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem an46hv_arith {τ₁ τ₂ s₁ s₂ : ℂ} {Y X T : ℝ} (hY0 : 0 ≤ Y)
    (hτ₁ : ‖τ₁‖ ≤ 32 / 15 * Y) (hX : X ≤ 9 / 2 * Y) (hτ₂ : ‖τ₂‖ ≤ 200 / 23 * X)
    (hs₁l : 17 / 20 ≤ ‖s₁‖) (hs₁u : ‖s₁‖ ≤ 23 / 20) (hs₂u : ‖s₂‖ ≤ 5) (hYT : 282 * Y < T) :
    ‖τ₁ + s₁⁻¹ * τ₂‖ < T ∧ ‖-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)‖ < T := by
  have hs₁0 : 0 < ‖s₁‖ := by linarith
  have hτ₂' : ‖τ₂‖ ≤ 900 / 23 * Y := by linarith
  have hinv : ‖s₁⁻¹ * τ₂‖ ≤ 20 / 17 * (900 / 23 * Y) := by
    rw [norm_mul, norm_inv, inv_mul_eq_div, div_le_iff₀ hs₁0]
    nlinarith [mul_le_mul_of_nonneg_left hs₁l hY0]
  have hA : ‖τ₁ + s₁⁻¹ * τ₂‖ ≤ 49 * Y := by
    calc ‖τ₁ + s₁⁻¹ * τ₂‖ ≤ ‖τ₁‖ + ‖s₁⁻¹ * τ₂‖ := norm_add_le _ _
      _ ≤ 49 * Y := by linarith
  have hss : ‖s₁‖ * ‖s₂‖ ≤ 23 / 20 * 5 := mul_le_mul hs₁u hs₂u (norm_nonneg _) (by norm_num)
  have hB : ‖-(s₁ * s₂) * (τ₁ + s₁⁻¹ * τ₂)‖ ≤ 23 / 20 * 5 * (49 * Y) := by
    rw [norm_mul, norm_neg, norm_mul]
    exact mul_le_mul hss hA (norm_nonneg _) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private theorem an46hv_skyTime (est : T_4_2_hit_estimates) (sbr : T_4_2_sky_branch)
    (sbe : T_4_2_sky_branch_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) {r Tm : ℝ} (hr0 : 0 < r) (hr : r ≤ R)
    (h3 : 3 * r ≤ Tm) (hTm : Tm ≤ T)
    {ι : Type} (e : ι ≃ Bool × Bool) (φ₀ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (y : MPt) (a b : Bool) (ζ : ℂ × ℂ) (i : ι) (hy : ‖y‖ < r / 5) (hyT : 282 * ‖y‖ < T)
    (htgt : φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2 ∈
      canonChart r (e i)) :
    ∀ τ₂ : ℂ, canonHitAt F γ Tm
      (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ Tm r e y a b ζ).2)
      (canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ Tm r e y a b ζ).2) (e i)
      (φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2)
      (hitSpeed F γ Tm e φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2) τ₂ →
      ‖(skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.2 +
          (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.1⁻¹ * τ₂‖ < T ∧
      ‖-((skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.1 *
          hitSpeed F γ Tm e φ₀ (e.symm (skyChart a b ζ)) i (skyFamily F γ Tm r e y a b ζ).2) *
        ((skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.2 +
          (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).2.1⁻¹ * τ₂)‖ < T := by
  intro τ₂ hhit
  have hz1 : ‖(skyCoord a b ζ).1‖ < 5 / 4 :=
    lt_of_le_of_lt (an46hv_p1Normal_le a ζ.1) (by norm_num)
  have hz2 : ‖(skyCoord a b ζ).2‖ < 5 / 4 :=
    lt_of_le_of_lt (an46hv_p1Normal_le b ζ.2) (by norm_num)
  have hB := ((sbr g F γ ρ₀ R K T r Tm hflow hr0 hr h3 hTm).1 y (skyChart a b ζ)
    (skyCoord a b ζ) hy hz1 hz2).1
  obtain ⟨hτ₁, hx₁, hs₁l, hs₁u, -⟩ :=
    (sbe g F γ ρ₀ R K T r Tm hflow hr0 hr h3 hTm y (skyChart a b ζ) (skyCoord a b ζ) hy hz1
      hz2).2.2.2 _ _ _ hB
  rw [Equiv.apply_symm_apply] at hhit
  have hwc : (skyFamily F γ Tm r e y a b ζ).2 ∈ canonChart r (skyChart a b ζ) := hB.1
  obtain ⟨hτ₂, -, hs₂u⟩ := an46hv_hit_time est hflow hr hTm (skyChart a b ζ) (e i) hwc htgt hhit
  have hτ₂' : ‖τ₂‖ ≤ 200 / 23 *
      ‖hitBase (skyChart a b ζ) (skyBranch F γ Tm r y (skyChart a b ζ) (skyCoord a b ζ)).1‖ :=
    hτ₂
  exact an46hv_arith (norm_nonneg y) hτ₁ hx₁ hτ₂' hs₁l hs₁u hs₂u hyT

private theorem an46hv_skyVel_point (reparam : T_4_2_flow_reparam) (est : T_4_2_hit_estimates)
    (sbr : T_4_2_sky_branch) (sbe : T_4_2_sky_branch_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T)
    {ι : Type} (e : ι ≃ Bool × Bool) (y : MPt) (a b : Bool) (ζ : ℂ × ℂ) (i : ι)
    {w₀ : Fin 5 → ℂ} {t : ℂ} (hy : ‖y‖ < R / 5) (hyT : 282 * ‖y‖ < T)
    (hov : (skyFamily F γ T R e y a b ζ).2 ∈
      hitOverlap F γ T R (e (skyFamily F γ T R e y a b ζ).1) (e i))
    (hw₀ : atlasCoord (hitTransition F γ T R e) (skyFamily F γ T R e y a b ζ) i = w₀)
    (hw₀c : w₀ ∈ canonChart R (e i)) (ht : ‖t‖ < T)
    (hΓt : γ (hitBase (e i) w₀) (canonDir F (e i) w₀) t = y) :
    skyTwist F γ T R e (hitTransition F γ T R e) y a b ζ i •
        (F y).mulVec (nullDir (a, b) ζ) =
      deriv (γ (hitBase (e i) w₀) (canonDir F (e i) w₀)) t := by
  have hR0 : 0 < R := hflow.1
  have h3 : 3 * R ≤ T := hflow.2.1
  have hz1 : ‖(skyCoord a b ζ).1‖ < 5 / 4 :=
    lt_of_le_of_lt (an46hv_p1Normal_le a ζ.1) (by norm_num)
  have hz2 : ‖(skyCoord a b ζ).2‖ < 5 / 4 :=
    lt_of_le_of_lt (an46hv_p1Normal_le b ζ.2) (by norm_num)
  have hk₁ : ‖(F y).mulVec (nullDir (skyChart a b ζ) (skyCoord a b ζ))‖ < K :=
    (sbe g F γ ρ₀ R K T R T hflow hR0 le_rfl h3 le_rfl y (skyChart a b ζ) (skyCoord a b ζ) hy
      hz1 hz2).2.1
  have hbr : ∃ q : (Fin 5 → ℂ) × ℂ × ℂ,
      skyHits F γ T R y (skyChart a b ζ) (skyCoord a b ζ) q.1 q.2.1 q.2.2 :=
    ⟨skyBranch F γ T R y (skyChart a b ζ) (skyCoord a b ζ),
      ((sbr g F γ ρ₀ R K T R T hflow hR0 le_rfl h3 le_rfl).1 y (skyChart a b ζ)
        (skyCoord a b ζ) hy hz1 hz2).1⟩
  have hsrc : (skyFamily F γ T R e y a b ζ).2 ∈ canonChart R (e (e.symm (skyChart a b ζ))) :=
    hov.1
  have hex : ∃ w' : Fin 5 → ℂ, w' ∈ canonChart R (e i) ∧ ∃ s τ : ℂ,
      canonHitAt F γ T (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2)
        (canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2) (e i)
        w' s τ := by
    obtain ⟨-, w', hw', s, τ, h⟩ := hov
    exact ⟨w', hw', s, τ, h⟩
  have hT := Classical.epsilon_spec hex
  have htgt : hitTransition F γ T R e (e.symm (skyChart a b ζ)) i
      (skyFamily F γ T R e y a b ζ).2 ∈ canonChart R (e i) := hT.1
  have hsp : ∃ s τ : ℂ, canonHitAt F γ T
      (hitBase (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2)
      (canonDir F (e (e.symm (skyChart a b ζ))) (skyFamily F γ T R e y a b ζ).2) (e i)
      (hitTransition F γ T R e (e.symm (skyChart a b ζ)) i (skyFamily F γ T R e y a b ζ).2)
      s τ := hT.2
  obtain ⟨τ₂, hh⟩ := Classical.epsilon_spec hsp
  have h6 : 1 / 6 ≤ ‖hitSpeed F γ T e (hitTransition F γ T R e) (e.symm (skyChart a b ζ)) i
      (skyFamily F γ T R e y a b ζ).2‖ :=
    (an46hv_hit_time est hflow le_rfl le_rfl _ _ hsrc htgt hh).2.1
  have hs₂ : hitSpeed F γ T e (hitTransition F γ T R e) (e.symm (skyChart a b ζ)) i
      (skyFamily F γ T R e y a b ζ).2 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h6)
  have htime := an46hv_skyTime est sbr sbe hflow hR0 le_rfl h3 le_rfl e
    (hitTransition F γ T R e) y a b ζ i hy hyT htgt
  have hq := ((est g F γ ρ₀ R K T hflow).1 (e i) w₀ hw₀c.1 hw₀c.2.1 hw₀c.2.2).2.1
  have h1 := norm_sub_le (canonDir F (e i) w₀ (p1Hat (e i).1, p1Hat (e i).2))
    (canonDir F (e i) w₀ (p1Hat (e i).1, p1Hat (e i).2) - 1)
  rw [sub_sub_cancel, norm_one] at h1
  have hp : 1 / 50 < ‖canonDir F (e i) w₀ (p1Hat (e i).1, p1Hat (e i).2)‖ := by linarith
  exact an46hv_skyTwistVelocity (r := R) (Tm := T) reparam hflow le_rfl le_rfl e
    (hitTransition F γ T R e) y a b ζ i (by linarith) hk₁ hbr hsp hs₂ hw₀ hw₀c htime ht hΓt hp

private theorem an46hv_ray_norm (est : T_4_2_hit_estimates) {g : MetricField}
    {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point} {ρ₀ R K T : ℝ}
    (hflow : IsHitFlowData g F γ ρ₀ R K T) (c : Bool × Bool) {w : Fin 5 → ℂ}
    (hw : w ∈ canonChart R c) {δ₁ : ℝ} (hb : ‖hitBase c w‖ < δ₁) (h18 : 18 * δ₁ < R / 5) :
    ∀ t ∈ Metric.ball (0 : ℂ) (4 * δ₁),
      ‖γ (hitBase c w) (canonDir F c w) t‖ < 18 * δ₁ := by
  intro t ht
  have ht4 : ‖t‖ < 4 * δ₁ := mem_ball_zero_iff.mp ht
  have hest := est g F γ ρ₀ R K T hflow
  have hR : 0 < R := hflow.1
  have hT3 : 3 * R ≤ T := hflow.2.1
  have hbR : ‖hitBase c w‖ < R := hw.1
  have hk : ‖canonDir F c w‖ < K :=
    hflow.2.2.2.2.2.2.2.1 c (hitBase c w) (hitDir w) hbR hw.2.1 hw.2.2
  have hk' : ‖canonDir F c w‖ ≤ 104 / 25 := (hest.1 c w hbR hw.2.1 hw.2.2).1
  have hδ0 : 0 ≤ δ₁ := le_trans (norm_nonneg _) hb.le
  have htT : ‖t‖ < T := by linarith
  have hpos := hest.2.1 (hitBase c w) (canonDir F c w) t hbR hk htT
  have e : γ (hitBase c w) (canonDir F c w) t = hitBase c w + t • canonDir F c w +
      (γ (hitBase c w) (canonDir F c w) t - hitBase c w - t • canonDir F c w) := by abel
  have h1 : ‖γ (hitBase c w) (canonDir F c w) t‖ ≤
      ‖hitBase c w‖ + ‖t‖ * ‖canonDir F c w‖ + ‖t‖ / 100 := by
    rw [e]
    calc _ ≤ ‖hitBase c w + t • canonDir F c w‖ +
          ‖γ (hitBase c w) (canonDir F c w) t - hitBase c w - t • canonDir F c w‖ :=
          norm_add_le _ _
      _ ≤ ‖hitBase c w‖ + ‖t • canonDir F c w‖ + ‖t‖ / 100 :=
          add_le_add (norm_add_le _ _) hpos
      _ = ‖hitBase c w‖ + ‖t‖ * ‖canonDir F c w‖ + ‖t‖ / 100 := by rw [norm_smul]
  have h2 : ‖t‖ * ‖canonDir F c w‖ ≤ 4 * δ₁ * (104 / 25) :=
    mul_le_mul ht4.le hk' (norm_nonneg _) (by linarith)
  linarith

private theorem an46hv_tube_conditions {δ₁ R₁ R : ℝ} {c : Bool × Bool} {w : P9Pt}
    (htube : w ∈ launchPhysicalTube δ₁ R₁) (hR₁ : R₁ ≤ 65 / 64)
    (hsub : launchPhysicalTube δ₁ R₁ ⊆ canonChart R c) :
    w ∈ canonChart R c ∧ ‖hitBase c w‖ < δ₁ ∧ ‖w 3‖ ≤ 65 / 64 ∧ ‖w 4‖ ≤ 65 / 64 := by
  have ht : ‖w 0‖ < δ₁ ∧ ‖w 1‖ < δ₁ ∧ ‖w 2‖ < δ₁ ∧ ‖w 3‖ < R₁ ∧ ‖w 4‖ < R₁ := htube
  obtain ⟨h0, h1, h2, h3, h4⟩ := ht
  have hδ : 0 < δ₁ := lt_of_le_of_lt (norm_nonneg _) h0
  refine ⟨hsub htube, ?_, h3.le.trans hR₁, h4.le.trans hR₁⟩
  rw [pi_norm_lt_iff hδ]
  intro q
  simp only [hitBase]
  split_ifs
  · rw [norm_zero]
    exact hδ
  · exact h0
  · exact h1
  · exact h2

private theorem an46hv_hsub {δ₁ R₁ R : ℝ}
    (hcanon : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (hδR : δ₁ ≤ R) : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R c := by
  intro c w hw
  have h := hcanon c hw
  exact ⟨lt_of_lt_of_le h.1 hδR, h.2.1, h.2.2⟩

theorem S_6_2_an46_hvel_v1 :
    T_4_2_flow_reparam → T_4_2_hit_estimates → T_4_2_sky_branch →
    T_4_2_sky_branch_estimates → T_6_2_an46_hvel := by
  intro reparam est sbr sbe g F γ ρ₀ R K T hflow e Y V O₀ φ₀ Q₀ hO hφ hQ α δ₁ R₁
    hV hcanon hδR hR₁ h18 h5076 i j z hz A Bb w₀ _ _ _ _ hphys _ τ hτ
  have hz' : z ∈ V i ∧ storedMoser Y i false z ∈ O₀ i j ∧
      φ₀ i j (storedMoser Y i false z) ∈ storedMoser Y j false '' V j := hz
  subst hO hφ hQ
  obtain ⟨hwc, hb, -, -⟩ :=
    an46hv_tube_conditions (hV i z hz'.1) hR₁ (an46hv_hsub hcanon hδR (e i))
  have hn : ‖an20PhysRay e F γ Y i z τ‖ < 18 * δ₁ :=
    an46hv_ray_norm est hflow (e i) hwc hb h18 τ hτ
  have hδ0 : 0 ≤ δ₁ := le_trans (norm_nonneg _) hb.le
  have hτ4 : ‖τ‖ < 4 * δ₁ := mem_ball_zero_iff.mp hτ
  have hpt := hphys.2.2.2.2.2.2 τ hτ
  exact an46hv_skyVel_point reparam est sbr sbe hflow e (an20PhysRay e F γ Y i z τ) (!A) (!Bb)
    (w₀ τ) i (w₀ := storedMoser Y i false z) (t := τ) (by linarith) (by linarith) hpt.1
    hpt.2.1 hwc (by linarith) rfl

end ProjectiveTwistorEinsteinGerms.Cards
