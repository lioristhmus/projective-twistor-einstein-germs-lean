module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Two representatives of the same point of `ℙ¹` give proportional spinors. -/
theorem S_4_2_ray_frame_glue_v1.spin_prop (a a' : Bool) (ζ ζ' : ℂ) (h : P1Same a ζ a' ζ')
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
theorem S_4_2_ray_frame_glue_v1.null_prop (c c' : Bool × Bool) (z z' : ℂ × ℂ)
    (h : P1P1Same c.1 c.2 z c'.1 c'.2 z') (h1 : ‖z'.1‖ < 5 / 4) (h2 : ‖z'.2‖ < 5 / 4) :
    ∃ m : ℂ, nullDir c z = m • nullDir c' z' ∧ 16 / 25 ≤ ‖m‖ := by
  obtain ⟨μ1, hμ1, hn1⟩ := S_4_2_ray_frame_glue_v1.spin_prop _ _ _ _ h.1 h1
  obtain ⟨μ2, hμ2, hn2⟩ := S_4_2_ray_frame_glue_v1.spin_prop _ _ _ _ h.2 h2
  refine ⟨μ1 * μ2, ?_, ?_⟩
  · funext p
    simp only [nullDir, Pi.smul_apply, smul_eq_mul]
    rw [hμ1, hμ2]
    ring
  · rw [norm_mul]
    nlinarith [norm_nonneg μ1, norm_nonneg μ2]

/-- A matrix with nonzero determinant is injective on vectors. -/
theorem S_4_2_ray_frame_glue_v1.mulVec_inj (M : Matrix (Fin 6) (Fin 6) ℂ) (h : M.det ≠ 0)
    (u v : Fin 6 → ℂ) (huv : M.mulVec u = M.mulVec v) : u = v := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  calc u = (M⁻¹ * M).mulVec u := by rw [Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]
    _ = (M⁻¹ * M).mulVec v := by rw [← Matrix.mulVec_mulVec, huv, Matrix.mulVec_mulVec]
    _ = v := by rw [Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]

theorem S_4_2_ray_frame_glue_v1.mul_inv_mulVec (M : Matrix (Fin 6) (Fin 6) ℂ) (h : M.det ≠ 0)
    (u : Fin 6 → ℂ) : M.mulVec (M⁻¹.mulVec u) = u := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mulVec]

/-- The hit of the chart-`c` branch point along its ray in the chart `c'` (as in the sky glue)
has time `t` with `τ + s⁻¹ t = τ'/m`; the bundle transition is the transport for that time, and
by the cocycle and scaling of the transport both frames are `M⁻¹ P(x, k', τ') e_k` in the chart
`c'`; the bundle cocycle carries this to the chart `i`. -/
theorem S_4_2_ray_frame_glue_v1 (hBr : T_4_2_sky_branch) (hEs : T_4_2_sky_branch_estimates)
    (hFR : T_4_2_flow_reparam) (hU : T_4_2_hit_unique) (hHA : T_4_2_hit_atlas_core)
    (hTB : T_4_2_tractor_bundle_core) (hCo : T_4_2_tractor_transport_cocycle)
    (hFM : T_4_2_tractor_frame_matrix) (hTL : T_4_2_tractor_linear) :
    T_4_2_ray_frame_glue := by
  unfold T_4_2_ray_frame_glue
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x c c' z z' i hx hz1 hz2 hz1'
    hz2' hsame hi'
  obtain ⟨i0, rfl⟩ : ∃ i0, c = e i0 := ⟨e.symm c, (e.apply_symm_apply c).symm⟩
  obtain ⟨j0, rfl⟩ : ∃ j0, c' = e j0 := ⟨e.symm c', (e.apply_symm_apply c').symm⟩
  simp only [skyFrameRep, tractorFrameVec, Equiv.symm_apply_apply] at hi' ⊢
  obtain ⟨hspec, -⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  have hD' := hD
  obtain ⟨-, -, -, -, hg, hframe, hflow, hdirK, hρ, -, -, -, -⟩ := hD'
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
  have hTpos : 3 * r ≤ T := le_trans h3r hTm
  set k := (F x).mulVec (nullDir (e i0) z) with hkdef
  set k' := (F x).mulVec (nullDir (e j0) z') with hk'def
  set w := (skyBranch F γ Tm r x (e i0) z).1 with hwdef
  set s := (skyBranch F γ Tm r x (e i0) z).2.1 with hsdef
  set τ := (skyBranch F γ Tm r x (e i0) z).2.2 with hτdef
  set w' := (skyBranch F γ Tm r x (e j0) z').1 with hw'def
  set s' := (skyBranch F γ Tm r x (e j0) z').2.1 with hs'def
  set τ' := (skyBranch F γ Tm r x (e j0) z').2.2 with hτ'def
  have hH := (hspec x (e i0) z hx hz1 hz2).1
  have hH' := (hspec x (e j0) z' hx hz1' hz2').1
  obtain ⟨-, hKk, -, hEst⟩ := hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (e i0) z hx hz1 hz2
  obtain ⟨-, hKk', -, hEst'⟩ :=
    hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (e j0) z' hx hz1' hz2'
  obtain ⟨hτb, -, -, hsu, -⟩ := hEst w s τ hH
  obtain ⟨hτb', -, -, -, -⟩ := hEst' w' s' τ' hH'
  obtain ⟨hwC, hs0, hτT, hγτ, hdτ⟩ := hH
  obtain ⟨hwC', -, hτT', hγτ', hdτ'⟩ := hH'
  have hs0s : s ≠ 0 := hs0
  obtain ⟨m, hm, hm16⟩ := S_4_2_ray_frame_glue_v1.null_prop (e i0) (e j0) z z' hsame hz1' hz2'
  have hmpos : 0 < ‖m‖ := by linarith
  have hm0 : m ≠ 0 := norm_pos_iff.mp hmpos
  have hkm : k = m • k' := by rw [hkdef, hk'def, hm, Matrix.mulVec_smul]
  have hFR' := hFR g γ ρ₀ R K T (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩) hflow hρ
  have hCo' := hCo Λ g γ P ρ₀ R K T hg hflow hP hρ
  obtain ⟨h0', hd0', -⟩ := hflow.2 x k' hxR hKk'
  have hP0' : P x k' 0 = 1 := (hP.2 x k' hxR hKk').1
  have hq : ‖τ' / m‖ ≤ 10 / 3 * ‖x‖ := by
    rw [norm_div, div_le_iff₀ hmpos]
    nlinarith [norm_nonneg x]
  have hT0 : ‖(0 : ℂ)‖ < T := by rw [norm_zero]; linarith
  have hmτ : m * (τ' / m) = τ' := by field_simp
  have hA := hFR' x k' 0 m hxR hKk' hT0 (by rw [h0']; exact hxR)
    (by rw [hd0', ← hkm]; exact hKk) (τ' / m) (by linarith [norm_nonneg x])
    (by rw [zero_add, hmτ]; linarith [norm_nonneg x])
  have hA2 := hCo' x k' 0 m hxR hKk' hT0 (by rw [h0']; exact hxR)
    (by rw [hd0', ← hkm]; exact hKk) (τ' / m) (by linarith [norm_nonneg x])
    (by rw [zero_add, hmτ]; linarith [norm_nonneg x])
  rw [h0', hd0', ← hkm, zero_add, hmτ] at hA
  rw [h0', hd0', ← hkm, zero_add, hmτ, hP0', Matrix.mul_one] at hA2
  have hyR : ‖hitBase (e i0) w‖ < R := lt_of_lt_of_le hwC.1 hrR
  have hyR' : ‖hitBase (e j0) w'‖ < R := lt_of_lt_of_le hwC'.1 hrR
  have hκK : ‖canonDir F (e i0) w‖ < K := hdirK (e i0) _ (w 3, w 4) hyR hwC.2.1 hwC.2.2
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
  have hB2 := hCo' x k τ s⁻¹ hxR hKk hτT2 (by rw [hγτ]; exact hyR)
    (by rw [hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul]; exact hκK) tt
    (by linarith [norm_nonneg x]) (by rw [hτtt]; linarith [norm_nonneg x])
  rw [hτtt, hγτ, hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul] at hB
  rw [hτtt, hγτ, hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul, hA2] at hB2
  have hhit : canonHitAt F γ Tm (hitBase (e i0) w) (canonDir F (e i0) w) (e j0) w'
      (s⁻¹ * m * s') tt := by
    refine ⟨by linarith [norm_nonneg x], ?_, ?_⟩
    · rw [hB.1, hA.1, hγτ']
    · rw [hB.2, hA.2, hdτ', smul_smul, smul_smul]
  have hO : w ∈ hitOverlap F γ Tm r (e i0) (e j0) := ⟨hwC, w', hwC', _, _, hhit⟩
  obtain ⟨-, _sφ, _τφ, -, huniq⟩ := hφ i0 j0 w hO
  have hφw : w' = φ i0 j0 w := (huniq w' _ _ hwC' hhit).1
  obtain ⟨-, -, -, -, -, -, hcoc, -⟩ := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  have hO' : φ i0 j0 w ∈ hitOverlap F γ Tm r (e j0) (e i) := by rw [← hφw]; exact hi'
  refine ⟨(hcoc i0 j0 i w hO hO').1, fun kk => ?_⟩
  obtain ⟨hBun, -, -, -, -, -, hGrel⟩ :=
    hTB Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ
  have hcocG := hBun.2.2 i0 j0 i w hO hO'
  obtain ⟨h, hhitG, hGu⟩ := hGrel i0 j0 w hO
  rw [← hφw] at hhitG hGu hcocG
  have hht : h = tt := (hU g F γ ρ₀ R K T r Tm hD hrR hTm (e i0) (e j0) w w' w' _ _ _ _
    hwC hwC' hwC' hhitG hhit).2.2
  rw [hht] at hGu
  obtain ⟨-, -, hlin3, -⟩ := hTL
  have hMc : (trFrameMat (F (hitBase (e i0) w))).det ≠ 0 :=
    (hFM _ _ (hframe.2 _ (mem_ball_zero_iff.mpr hyR)).2.1).2
  have hMc' : (trFrameMat (F (hitBase (e j0) w'))).det ≠ 0 :=
    (hFM _ _ (hframe.2 _ (mem_ball_zero_iff.mpr hyR')).2.1).2
  rw [← hcocG, ← Matrix.mulVec_mulVec]
  congr 1
  apply S_4_2_ray_frame_glue_v1.mulVec_inj _ hMc'
  rw [hlin3, hGu, ← hlin3, S_4_2_ray_frame_glue_v1.mul_inv_mulVec _ hMc,
    S_4_2_ray_frame_glue_v1.mul_inv_mulVec _ hMc', Matrix.mulVec_mulVec, hB2]

end ProjectiveTwistorEinsteinGerms.Cards
