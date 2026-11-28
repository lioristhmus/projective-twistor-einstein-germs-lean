module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_point_inj
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped Matrix

theorem S_4_2_sky_point_inj_v1.spin_hat (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Hat a) = 1 := by
  simp [p1Spinor]

theorem S_4_2_sky_point_inj_v1.spin_other (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Other a) = ζ := by
  cases a <;> simp [p1Spinor, p1Hat, p1Other]

theorem S_4_2_sky_point_inj_v1.hat_not (a : Bool) : p1Hat (!a) = p1Other a := by
  cases a <;> rfl

theorem S_4_2_sky_point_inj_v1.other_not (a : Bool) : p1Other (!a) = p1Hat a := by
  cases a <;> rfl

/-- Proportional spinors represent the same point of `ℙ¹`. -/
theorem S_4_2_sky_point_inj_v1.spin_same (a a' : Bool) (ζ ζ' ν : ℂ)
    (h : ∀ s, p1Spinor a ζ s = ν * p1Spinor a' ζ' s) : P1Same a ζ a' ζ' := by
  have ha : a' = a ∨ a' = !a := by cases a <;> cases a' <;> simp
  rcases ha with rfl | rfl
  · have h1 := h (p1Hat a')
    have h2 := h (p1Other a')
    rw [S_4_2_sky_point_inj_v1.spin_hat, S_4_2_sky_point_inj_v1.spin_hat] at h1
    rw [S_4_2_sky_point_inj_v1.spin_other, S_4_2_sky_point_inj_v1.spin_other] at h2
    exact Or.inl ⟨rfl, by linear_combination h2 - ζ' * h1⟩
  · have h1 := h (p1Hat a)
    have h2 := h (p1Other a)
    rw [S_4_2_sky_point_inj_v1.spin_hat, ← S_4_2_sky_point_inj_v1.other_not,
      S_4_2_sky_point_inj_v1.spin_other] at h1
    rw [S_4_2_sky_point_inj_v1.spin_other, ← S_4_2_sky_point_inj_v1.hat_not,
      S_4_2_sky_point_inj_v1.spin_hat] at h2
    have hzz : ζ * ζ' = 1 := by linear_combination ζ' * h2 - h1
    refine Or.inr ⟨by cases a <;> simp, left_ne_zero_of_mul_eq_one hzz,
      (inv_eq_of_mul_eq_one_right hzz).symm⟩

/-- Proportional null directions represent the same point of `ℙ¹ × ℙ¹`. -/
theorem S_4_2_sky_point_inj_v1.null_same (c c' : Bool × Bool) (z z' : ℂ × ℂ) (μ : ℂ)
    (h : nullDir c z = μ • nullDir c' z') : P1P1Same c.1 c.2 z c'.1 c'.2 z' := by
  refine ⟨S_4_2_sky_point_inj_v1.spin_same _ _ _ _ (μ * p1Spinor c'.2 z'.2 (p1Hat c.2))
    fun s => ?_, S_4_2_sky_point_inj_v1.spin_same _ _ _ _
    (μ * p1Spinor c'.1 z'.1 (p1Hat c.1)) fun s => ?_⟩
  · have := congrFun h (s, p1Hat c.2)
    simp only [nullDir, Pi.smul_apply, smul_eq_mul, S_4_2_sky_point_inj_v1.spin_hat,
      mul_one] at this
    rw [this]
    ring
  · have := congrFun h (p1Hat c.1, s)
    simp only [nullDir, Pi.smul_apply, smul_eq_mul, S_4_2_sky_point_inj_v1.spin_hat,
      one_mul] at this
    rw [this]
    ring

theorem S_4_2_sky_point_inj_v1.det_ne (A M : Matrix Index Index ℂ)
    (h : Aᵀ * M * A = metric) : A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm

theorem S_4_2_sky_point_inj_v1 (hBr : T_4_2_sky_branch) (hEs : T_4_2_sky_branch_estimates)
    (hFR : T_4_2_flow_reparam) (hHI : T_4_2_hit_inverse) (hE : T_4_2_hit_estimates) :
    T_4_2_sky_point_inj := by
  unfold T_4_2_sky_point_inj
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x c c' z z' hx hz1 hz2 hz1' hz2' hsame
  obtain ⟨i, rfl⟩ : ∃ i, c = e i := ⟨e.symm c, (e.apply_symm_apply c).symm⟩
  obtain ⟨j, rfl⟩ : ∃ j, c' = e j := ⟨e.symm c', (e.apply_symm_apply c').symm⟩
  simp only [Equiv.symm_apply_apply] at hsame
  obtain ⟨hspec, -⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  have hD' := hD
  obtain ⟨-, -, -, -, hg, hF, hflow, hdirK, hρ, -, -, hvel, hinjT⟩ := hD'
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
  have hTr : 3 * r ≤ T := le_trans h3r hTm
  set k := (F x).mulVec (nullDir (e i) z) with hkdef
  set k' := (F x).mulVec (nullDir (e j) z') with hk'def
  set w := (skyBranch F γ Tm r x (e i) z).1 with hwdef
  set s := (skyBranch F γ Tm r x (e i) z).2.1 with hsdef
  set τ := (skyBranch F γ Tm r x (e i) z).2.2 with hτdef
  set w' := (skyBranch F γ Tm r x (e j) z').1 with hw'def
  set s' := (skyBranch F γ Tm r x (e j) z').2.1 with hs'def
  set τ' := (skyBranch F γ Tm r x (e j) z').2.2 with hτ'def
  have hH := (hspec x (e i) z hx hz1 hz2).1
  have hH' := (hspec x (e j) z' hx hz1' hz2').1
  obtain ⟨-, hKk, -, hEst⟩ := hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (e i) z hx hz1 hz2
  obtain ⟨-, hKk', hkp', hEst'⟩ :=
    hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (e j) z' hx hz1' hz2'
  obtain ⟨hτb, -, hsl, hsu, hκ⟩ := hEst w s τ hH
  obtain ⟨hτb', -, hsl', -, -⟩ := hEst' w' s' τ' hH'
  obtain ⟨hwC, hs0, hτT, hγτ, hdτ⟩ := hH
  obtain ⟨hwC', hs0', hτT', hγτ', hdτ'⟩ := hH'
  have hs0's : s' ≠ 0 := hs0'
  -- the reverse hit from the chart-`c'` point back to the chart-`c` point
  obtain ⟨hO, hφw⟩ := hsame
  have hO : w ∈ hitOverlap F γ Tm r (e i) (e j) := hO
  have hφw : φ i j w = w' := hφw
  obtain ⟨-, hmaps, hinv⟩ := hHI g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hO' : w' ∈ hitOverlap F γ Tm r (e j) (e i) := by rw [← hφw]; exact hmaps i j hO
  have hback : φ j i w' = w := by rw [← hφw]; exact hinv i j w hO
  obtain ⟨-, s3, τ3, hit3, -⟩ := hφ j i w' hO'
  rw [hback] at hit3
  obtain ⟨hτ3, hs3l, -, -⟩ := (hE g F γ ρ₀ R K T hD).2.2 r Tm hrR hTm (e j) (e i) w' w s3 τ3
    hwC' hwC hit3
  have hs3 : s3 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hs3l
    norm_num at hs3l
  obtain ⟨-, hγ3, hd3⟩ := hit3
  have hFR' := hFR g γ ρ₀ R K T (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩) hflow hρ
  have hyR : ‖hitBase (e i) w‖ < R := lt_of_lt_of_le hwC.1 hrR
  have hy'R : ‖hitBase (e j) w'‖ < R := lt_of_lt_of_le hwC'.1 hrR
  have hκK : ‖canonDir F (e i) w‖ < K := hdirK (e i) _ (w 3, w 4) hyR hwC.2.1 hwC.2.2
  have hκ'K : ‖canonDir F (e j) w'‖ < K := hdirK (e j) _ (w' 3, w' 4) hy'R hwC'.2.1 hwC'.2.2
  have hτT2 : ‖τ‖ < T := lt_of_lt_of_le hτT hTm
  have hτT2' : ‖τ'‖ < T := lt_of_lt_of_le hτT' hTm
  have hτ3T : ‖τ3‖ < T := by linarith
  -- step 1: the ray of `w'` is the ray of `k'`
  set u3 := τ' + s'⁻¹ * τ3 with hu3def
  have hX : ‖s'⁻¹ * τ3‖ < 25 / 17 * r := by
    have h1 : ‖s'⁻¹ * τ3‖ * ‖s'‖ = ‖τ3‖ := by
      rw [← norm_mul]
      congr 1
      rw [mul_comm s'⁻¹ τ3, mul_assoc, inv_mul_cancel₀ hs0's, mul_one]
    nlinarith [mul_le_mul_of_nonneg_left hsl' (norm_nonneg (s'⁻¹ * τ3))]
  have hu3 : ‖u3‖ < 32 / 75 * r + 25 / 17 * r := by
    have := norm_add_le τ' (s'⁻¹ * τ3)
    linarith
  have h1 := hFR' x k' τ' s'⁻¹ hxR hKk' hτT2' (by rw [hγτ']; exact hy'R)
    (by rw [hdτ', smul_smul, inv_mul_cancel₀ hs0', one_smul]; exact hκ'K) τ3 hτ3T
    (by linarith)
  rw [hγτ', hdτ', smul_smul, inv_mul_cancel₀ hs0', one_smul] at h1
  have hpu : γ x k' u3 = hitBase (e i) w := by rw [← h1.1, hγ3]
  have hdu : deriv (γ x k') u3 = (s' * s3) • canonDir F (e i) w := by
    have h2 := h1.2
    rw [hd3] at h2
    rw [mul_smul, h2, smul_smul, mul_inv_cancel₀ hs0', one_smul]
  -- the factor `s' s3` is not small
  have hu3T : ‖u3‖ < T := by linarith
  have hDk := (hvel x k' u3 hxR hKk' hu3T).1
  have hk'n : 15 / 16 ≤ ‖k'‖ := hkp'.trans (norm_le_pi_norm k' _)
  have hDn : 15 / 16 - 1 / 100 ≤ ‖deriv (γ x k') u3‖ := by
    have := norm_sub_le (deriv (γ x k') u3) (deriv (γ x k') u3 - k')
    rw [sub_sub_cancel] at this
    linarith
  have hss : 371 / 800 ≤ ‖s' * s3‖ := by
    rw [hdu, norm_smul] at hDn
    nlinarith [mul_le_mul_of_nonneg_left hκ (norm_nonneg (s' * s3))]
  have hss0 : s' * s3 ≠ 0 := mul_ne_zero hs0' hs3
  set a := (s' * s3)⁻¹ with hadef
  have ha : ‖a‖ ≤ 800 / 371 := by
    have h1 : ‖a‖ * ‖s' * s3‖ = 1 := by
      rw [← norm_mul, hadef, inv_mul_cancel₀ hss0, norm_one]
    nlinarith [mul_le_mul_of_nonneg_left hss (norm_nonneg a)]
  set t0 := -(s * τ) with ht0def
  have ht0 : ‖t0‖ ≤ 23 / 20 * (32 / 15 * ‖x‖) := by
    rw [ht0def, norm_neg, norm_mul]
    exact mul_le_mul hsu hτb (norm_nonneg _) (by norm_num)
  have hat0 : ‖a * t0‖ ≤ 800 / 371 * (23 / 20 * (32 / 15 * ‖x‖)) := by
    rw [norm_mul]
    exact mul_le_mul ha ht0 (norm_nonneg _) (by norm_num)
  have hsum : ‖u3 + a * t0‖ < T := by
    have := norm_add_le u3 (a * t0)
    linarith [norm_nonneg x]
  have ht0T : ‖t0‖ < T := by linarith [norm_nonneg x]
  -- step 2: the ray of `w` from `k'`
  have h2 := hFR' x k' u3 a hxR hKk' hu3T (by rw [hpu]; exact hyR)
    (by rw [hdu, smul_smul, hadef, inv_mul_cancel₀ hss0, one_smul]; exact hκK) t0 ht0T hsum
  rw [hpu, hdu, smul_smul, hadef, inv_mul_cancel₀ hss0, one_smul] at h2
  -- step 3: the ray of `w` from `k`
  have hs0s : s ≠ 0 := hs0
  have hzero : τ + s⁻¹ * t0 = 0 := by
    rw [ht0def, mul_neg, ← mul_assoc, inv_mul_cancel₀ hs0s, one_mul, add_neg_cancel]
  have h3 := hFR' x k τ s⁻¹ hxR hKk hτT2 (by rw [hγτ]; exact hyR)
    (by rw [hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul]; exact hκK) t0 ht0T
    (by rw [hzero, norm_zero]; linarith)
  rw [hγτ, hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul, hzero] at h3
  obtain ⟨h00, hd00, -⟩ := hflow.2 x k hxR hKk
  obtain ⟨h00', hd00', -⟩ := hflow.2 x k' hxR hKk'
  rw [h00, hd00] at h3
  -- step 4: the times agree
  have hT0 : ‖(0 : ℂ)‖ < T := by rw [norm_zero]; linarith
  have hk50 : 1 / 50 < ‖k' (p1Hat (e j).1, p1Hat (e j).2)‖ := by linarith
  have htime : u3 + (s' * s3)⁻¹ * t0 = 0 := by
    apply hinjT (p1Hat (e j).1, p1Hat (e j).2) x k' hxR hKk' hk50 _ _ hsum hT0
    rw [← h2.1, h3.1, h00']
  rw [htime, hd00'] at h2
  -- step 5: the initial velocities are proportional
  have hkk : k = (s * (s' * s3)⁻¹) • k' := by
    have := h3.2.symm.trans h2.2
    calc k = s • (s⁻¹ • k) := by rw [smul_smul, mul_inv_cancel₀ hs0s, one_smul]
      _ = s • ((s' * s3)⁻¹ • k') := by rw [this]
      _ = (s * (s' * s3)⁻¹) • k' := smul_smul _ _ _
  have hFx := hF.2 x (mem_ball_zero_iff.mpr hxR)
  have hdet := S_4_2_sky_point_inj_v1.det_ne _ _ hFx.2.1
  have hnn : nullDir (e i) z = (s * (s' * s3)⁻¹) • nullDir (e j) z' := by
    apply sub_eq_zero.mp
    apply Matrix.eq_zero_of_mulVec_eq_zero hdet
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ← hkdef, ← hk'def, hkk, sub_self]
  exact S_4_2_sky_point_inj_v1.null_same _ _ _ _ _ hnn

end ProjectiveTwistorEinsteinGerms.Cards
