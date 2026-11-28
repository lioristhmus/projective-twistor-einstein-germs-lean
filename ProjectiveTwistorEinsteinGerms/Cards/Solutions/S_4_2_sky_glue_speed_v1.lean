module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_speed
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Two representatives of the same point of `ℙ¹` give proportional spinors. -/
theorem S_4_2_sky_glue_speed_v1.spin_prop (a a' : Bool) (ζ ζ' : ℂ) (h : P1Same a ζ a' ζ')
    (hζ' : ‖ζ'‖ < 5 / 4) :
    ∃ μ : ℂ, (∀ s, p1Spinor a ζ s = μ * p1Spinor a' ζ' s) ∧ 4 / 5 ≤ ‖μ‖ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, h0, rfl⟩
  · exact ⟨1, fun s => (one_mul _).symm, by norm_num⟩
  · refine ⟨ζ, fun s => ?_, ?_⟩
    · cases a <;> cases a'
      · exact absurd rfl hne
      · fin_cases s <;> simp [p1Spinor, p1Hat, h0]
      · fin_cases s <;> simp [p1Spinor, p1Hat, h0]
      · exact absurd rfl hne
    · have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr h0
      rw [norm_inv] at hζ'
      have h1 := mul_inv_cancel₀ hpos.ne'
      nlinarith [mul_lt_mul_of_pos_left hζ' hpos]

/-- Two representatives of the same point of `ℙ¹ × ℙ¹` give proportional null directions. -/
theorem S_4_2_sky_glue_speed_v1.null_prop (c c' : Bool × Bool) (z z' : ℂ × ℂ)
    (h : P1P1Same c.1 c.2 z c'.1 c'.2 z') (h1 : ‖z'.1‖ < 5 / 4) (h2 : ‖z'.2‖ < 5 / 4) :
    ∃ m : ℂ, nullDir c z = m • nullDir c' z' ∧ 16 / 25 ≤ ‖m‖ := by
  obtain ⟨μ1, hμ1, hn1⟩ := S_4_2_sky_glue_speed_v1.spin_prop _ _ _ _ h.1 h1
  obtain ⟨μ2, hμ2, hn2⟩ := S_4_2_sky_glue_speed_v1.spin_prop _ _ _ _ h.2 h2
  refine ⟨μ1 * μ2, ?_, ?_⟩
  · funext p
    simp only [nullDir, Pi.smul_apply, smul_eq_mul]
    rw [hμ1, hμ2]
    ring
  · rw [norm_mul]
    nlinarith [norm_nonneg μ1, norm_nonneg μ2]

theorem S_4_2_sky_glue_speed_v1 (hBr : T_4_2_sky_branch) (hEs : T_4_2_sky_branch_estimates)
    (hFR : T_4_2_flow_reparam) (hSp : T_4_2_hit_speed) (hU : T_4_2_hit_unique) :
    T_4_2_sky_glue_speed := by
  unfold T_4_2_sky_glue_speed
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x c c' z z' hx hz1 hz2 hz1' hz2' hsame
  obtain ⟨i, rfl⟩ : ∃ i, c = e i := ⟨e.symm c, (e.apply_symm_apply c).symm⟩
  obtain ⟨j, rfl⟩ : ∃ j, c' = e j := ⟨e.symm c', (e.apply_symm_apply c').symm⟩
  simp only [Equiv.symm_apply_apply]
  obtain ⟨hspec, -⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  have hD' := hD
  obtain ⟨-, -, -, -, hg, -, hflow, hdirK, hρ, -, -, -, -⟩ := hD'
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
  have hTpos : 3 * r ≤ T := le_trans h3r hTm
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
  obtain ⟨-, hKk', -, hEst'⟩ :=
    hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (e j) z' hx hz1' hz2'
  obtain ⟨hτb, hyb, hsl, hsu, -⟩ := hEst w s τ hH
  obtain ⟨hτb', -, hsl', -, -⟩ := hEst' w' s' τ' hH'
  obtain ⟨hwC, hs0, hτT, hγτ, hdτ⟩ := hH
  obtain ⟨hwC', hs0', hτT', hγτ', hdτ'⟩ := hH'
  have hs0s : s ≠ 0 := hs0
  obtain ⟨m, hm, hm16⟩ := S_4_2_sky_glue_speed_v1.null_prop (e i) (e j) z z' hsame hz1' hz2'
  have hmpos : 0 < ‖m‖ := by linarith
  have hm0 : m ≠ 0 := norm_pos_iff.mp hmpos
  have hkm : k = m • k' := by rw [hkdef, hk'def, hm, Matrix.mulVec_smul]
  have hFR' := hFR g γ ρ₀ R K T (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩) hflow hρ
  obtain ⟨h0', hd0', -⟩ := hflow.2 x k' hxR hKk'
  -- step A: the two initial velocities are proportional
  have hq : ‖τ' / m‖ ≤ 10 / 3 * ‖x‖ := by
    rw [norm_div, div_le_iff₀ hmpos]
    nlinarith [norm_nonneg x]
  have hT0 : ‖(0 : ℂ)‖ < T := by rw [norm_zero]; linarith
  have hmτ : m * (τ' / m) = τ' := by field_simp
  have hA := hFR' x k' 0 m hxR hKk' hT0 (by rw [h0']; exact hxR)
    (by rw [hd0', ← hkm]; exact hKk) (τ' / m) (by linarith [norm_nonneg x])
    (by rw [zero_add, hmτ]; linarith [norm_nonneg x])
  rw [h0', hd0', ← hkm, zero_add, hmτ] at hA
  -- step B: from the chart-`c` hit point along its ray
  have hyR : ‖hitBase (e i) w‖ < R := lt_of_lt_of_le hwC.1 hrR
  have hκK : ‖canonDir F (e i) w‖ < K := hdirK (e i) _ (w 3, w 4) hyR hwC.2.1 hwC.2.2
  set tt := s * (τ' / m - τ) with htt
  have hτtt : τ + s⁻¹ * tt = τ' / m := by
    rw [htt, ← mul_assoc, inv_mul_cancel₀ hs0s, one_mul]
    ring
  have httb : ‖tt‖ ≤ 23 / 20 * (10 / 3 * ‖x‖ + 32 / 15 * ‖x‖) := by
    rw [htt, norm_mul]
    have h1 : ‖τ' / m - τ‖ ≤ 10 / 3 * ‖x‖ + 32 / 15 * ‖x‖ :=
      (norm_sub_le _ _).trans (add_le_add hq hτb)
    exact mul_le_mul hsu h1 (norm_nonneg _) (by norm_num)
  have hτT2 : ‖τ‖ < T := lt_of_lt_of_le hτT hTm
  have hB := hFR' x k τ s⁻¹ hxR hKk hτT2 (by rw [hγτ]; exact hyR)
    (by rw [hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul]; exact hκK) tt
    (by linarith [norm_nonneg x]) (by rw [hτtt]; linarith [norm_nonneg x])
  rw [hτtt, hγτ, hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul] at hB
  have hhit : canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) w'
      (s⁻¹ * m * s') tt := by
    refine ⟨by linarith [norm_nonneg x], ?_, ?_⟩
    · rw [hB.1, hA.1, hγτ']
    · rw [hB.2, hA.2, hdτ', smul_smul, smul_smul]
  have hO : w ∈ hitOverlap F γ Tm r (e i) (e j) := ⟨hwC, w', hwC', _, _, hhit⟩
  obtain ⟨hφC, _sφ0, _τφ0, -, huniq⟩ := hφ i j w hO
  have hφw : w' = φ i j w := (huniq w' _ _ hwC' hhit).1
  obtain ⟨-, τφ, hsphit⟩ := (hSp g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ).1 i j w hO
  have hspeq : hitSpeed F γ Tm e φ i j w = s⁻¹ * m * s' := by
    rw [hφw] at hhit
    exact (hU g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e j) w _ _ _ _ _ _ hwC hφC hφC
      hsphit hhit).2.1
  refine ⟨⟨hO, hφw.symm⟩, ?_⟩
  rw [hspeq, hm, smul_smul]
  congr 1
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs0s, one_mul, mul_comm]

end ProjectiveTwistorEinsteinGerms.Cards
