module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_coboundary_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_cousin_p1_coboundary_contour_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_iteratedFDeriv_comp_affine
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_incidence_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_domain_geometry
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_contour_coboundary_zero_v1.north_pow (z : ℂ) (b : Fin 2) :
    residueNorthSpinor z b = z ^ (b : ℕ) := by
  fin_cases b <;> simp [residueNorthSpinor]

theorem S_3_1_residue_contour_coboundary_zero_v1.sum_lt (B : Fin 4 → Fin 2) :
    ∑ i : Fin 4, ((B i : Fin 2) : ℕ) < 5 := by
  have h : ∑ i : Fin 4, ((B i : Fin 2) : ℕ) ≤ ∑ _i : Fin 4, 1 :=
    Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (B i).isLt
  have h4 : ∑ _i : Fin 4, (1 : ℕ) = 4 := by simp
  rw [h4] at h
  omega

theorem S_3_1_residue_contour_coboundary_zero_v1.pow_plus (z : ℂ) (hz : z ≠ 0) :
    z ^ (2 : ℤ) * z⁻¹ ^ 4 = z ^ (-(((1 : ℕ) : ℤ) + 1)) := by
  have e : (-(((1 : ℕ) : ℤ) + 1)) = -2 := by norm_num
  rw [e, zpow_neg, zpow_two, mul_inv]
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  calc z * z * z⁻¹ ^ 4 = (z * z⁻¹) * (z * z⁻¹) * (z⁻¹ * z⁻¹) := by ring
    _ = z⁻¹ * z⁻¹ := by rw [hzz]; ring

/-- For `‖x‖ < δ/2` there is a radius `R > 1` such that both `s ↦ (x(s,1), s)` and
`s ↦ (x(1,s), s)` map the disc `|s| < R` into the chart piece. -/
theorem S_3_1_residue_contour_coboundary_zero_v1.radius (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 1 < ρ)
    (x : ResidueFlatPoint) (hx : x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2)) :
    ∃ R : ℝ, 1 < R ∧ ∀ s ∈ Metric.ball (0 : ℂ) R,
      ((fun A => x A 0 * s + x A 1, s) : CechPt) ∈ cechChartDomain δ ρ ∧
      ((fun A => x A 0 + x A 1 * s, s) : CechPt) ∈ cechChartDomain δ ρ := by
  rw [mem_ball_zero_iff] at hx
  have ht0 : 0 ≤ ‖x‖ := norm_nonneg x
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = (δ - 2 * ‖x‖) / δ := ⟨_, rfl⟩
  have hepos : 0 < e := by
    rw [he]
    exact div_pos (by linarith) hδ
  have h1 : ‖x‖ * e < δ - 2 * ‖x‖ := by
    rw [he, mul_div_assoc', div_lt_iff₀ hδ]
    nlinarith [mul_pos (show 0 < δ - 2 * ‖x‖ by linarith) (show 0 < δ - ‖x‖ by linarith)]
  refine ⟨min ρ (1 + e), lt_min hρ (by linarith), fun s hs => ?_⟩
  rw [mem_ball_zero_iff, lt_min_iff] at hs
  have hxs : ‖x‖ * ‖s‖ + ‖x‖ < δ := by
    have h2 := mul_le_mul_of_nonneg_left hs.2.le ht0
    rw [mul_add, mul_one] at h2
    linarith
  have hc : ∀ A A' : Fin 2, ‖x A A'‖ ≤ ‖x‖ := fun A A' =>
    (norm_le_pi_norm (x A) A').trans (norm_le_pi_norm x A)
  refine ⟨show ‖(fun A => x A 0 * s + x A 1 : CechFiber)‖ < δ ∧ ‖s‖ < ρ from
      ⟨(pi_norm_lt_iff hδ).2 fun A => ?_, hs.1⟩,
    show ‖(fun A => x A 0 + x A 1 * s : CechFiber)‖ < δ ∧ ‖s‖ < ρ from
      ⟨(pi_norm_lt_iff hδ).2 fun A => ?_, hs.1⟩⟩
  · calc ‖x A 0 * s + x A 1‖ ≤ ‖x A 0‖ * ‖s‖ + ‖x A 1‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ ‖x‖ * ‖s‖ + ‖x‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (hc A 0) (norm_nonneg s)) (hc A 1)
      _ < δ := hxs
  · calc ‖x A 0 + x A 1 * s‖ ≤ ‖x A 0‖ + ‖x A 1‖ * ‖s‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ ‖x‖ + ‖x‖ * ‖s‖ :=
          add_le_add (hc A 0) (mul_le_mul_of_nonneg_right (hc A 1) (norm_nonneg s))
      _ < δ := by linarith

theorem S_3_1_residue_contour_coboundary_zero_v1.diff_south (x : ResidueFlatPoint) :
    Differentiable ℂ (fun s : ℂ => ((fun A => x A 0 * s + x A 1, s) : CechPt)) := by
  refine Differentiable.prodMk (differentiable_pi.2 fun A => ?_) differentiable_id
  exact (differentiable_id.const_mul (x A 0)).add_const (x A 1)

theorem S_3_1_residue_contour_coboundary_zero_v1.diff_north (x : ResidueFlatPoint) :
    Differentiable ℂ (fun s : ℂ => ((residueFlatIncidence x s, s) : CechPt)) := by
  refine Differentiable.prodMk (differentiable_pi.2 fun A => ?_) differentiable_id
  exact (differentiable_id.const_mul (x A 1)).const_add (x A 0)

theorem S_3_1_residue_contour_coboundary_zero_v1.south_coord (x : ResidueFlatPoint) (z : ℂ)
    (hz : z ≠ 0) :
    cechSouthCoord (residueFlatIncidence x z, z) =
      ((fun A => x A 0 * z⁻¹ + x A 1, z⁻¹) : CechPt) := by
  refine Prod.ext (funext fun A => ?_) rfl
  show (x A 0 + x A 1 * z) / z = x A 0 * z⁻¹ + x A 1
  rw [add_div, mul_div_assoc, div_self hz, mul_one, div_eq_mul_inv]

/-- A partial iterated derivative in the fiber variable is a full iterated derivative
along the fiber directions. -/
theorem S_3_1_residue_contour_coboundary_zero_v1.partial
    (hca : T_holo_iteratedFDeriv_comp_affine)
    (F : CechPt → ℂ) (Ω : Set CechPt) (hΩ : IsOpen Ω) (hF : ∀ m : ℕ, ContDiffOn ℂ m F Ω)
    (w : CechFiber) (z : ℂ) (hw : (w, z) ∈ Ω) (n : ℕ) (v : Fin n → CechFiber) :
    iteratedFDeriv ℂ n (fun w' => F (w', z)) w v =
      iteratedFDeriv ℂ n F (w, z) (fun i => (v i, 0)) := by
  unfold T_holo_iteratedFDeriv_comp_affine at hca
  have h := hca CechFiber CechPt F Ω (ContinuousLinearMap.inl ℂ CechFiber ℂ)
    ((0 : CechFiber), z) w n hΩ (hF n) (by simpa using hw) v
  simp only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] at h
  exact h

/-- Pointwise form of the positive integrand of a weight-`2` coboundary on the unit circle. -/
theorem S_3_1_residue_contour_coboundary_zero_v1.plus_point
    (hca : T_holo_iteratedFDeriv_comp_affine) (hinc : T_3_1_residue_flat_incidence_overlap)
    (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 1 < ρ) (aN aS G : CechPt → ℂ)
    (hN : AnalyticOnNhd ℂ aN (cechChartDomain δ ρ)) (hS : AnalyticOnNhd ℂ aS (cechChartDomain δ ρ))
    (hch : IsOpen (cechChartDomain δ ρ)) (hΩ : IsOpen (cechOverlapDomain δ ρ))
    (hG : ∀ p ∈ cechOverlapDomain δ ρ, G p = cechDiff 2 aN aS p)
    (x : ResidueFlatPoint) (hx : x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2))
    (e : Fin 4 → CechFiber) (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    iteratedFDeriv ℂ 4 (fun w : CechFiber => G (w, z)) (residueFlatIncidence x z) e =
      z ^ 0 * (z ^ (-(((1 : ℕ) : ℤ) + 1)) *
          iteratedFDeriv ℂ 4 aS ((fun A => x A 0 * z⁻¹ + x A 1, z⁻¹) : CechPt)
            (fun i => ((e i, (0 : ℂ)) : CechPt)) -
        iteratedFDeriv ℂ 4 aN (residueFlatIncidence x z, z)
            (fun i => ((e i, (0 : ℂ)) : CechPt))) := by
  have hca' := hca
  unfold T_holo_iteratedFDeriv_comp_affine at hca'
  unfold T_3_1_residue_flat_incidence_overlap at hinc
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz1
  have hp : (residueFlatIncidence x z, z) ∈ cechOverlapDomain δ ρ := hinc.1 δ ρ hδ hρ x hx z hz1
  obtain ⟨L, hL⟩ : ∃ L : CechFiber →L[ℂ] CechPt,
      L = z⁻¹ • ContinuousLinearMap.inl ℂ CechFiber ℂ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : CechPt, c = ((0 : CechFiber), z⁻¹) := ⟨_, rfl⟩
  have hSL : ∀ w : CechFiber, cechSouthCoord (w, z) = L w + c := by
    intro w
    rw [hL, hc]
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [cechSouthCoord, div_eq_inv_mul]
    · simp [cechSouthCoord]
  have hLe : (fun i => L (e i)) = fun i => z⁻¹ • ((e i, (0 : ℂ)) : CechPt) := by
    funext i
    rw [hL]
    simp
  have hLw : L (residueFlatIncidence x z) + c =
      ((fun A => x A 0 * z⁻¹ + x A 1, z⁻¹) : CechPt) := by
    rw [← hSL]
    exact S_3_1_residue_contour_coboundary_zero_v1.south_coord x z hz0
  have hpS : L (residueFlatIncidence x z) + c ∈ cechChartDomain δ ρ := by
    rw [← hSL]
    exact hp.2.2
  have hev : (fun w : CechFiber => G (w, z)) =ᶠ[nhds (residueFlatIncidence x z)]
      (fun w => z ^ (2 : ℤ) • aS (L w + c) - aN (w, z)) := by
    have hopen : IsOpen {w : CechFiber | (w, z) ∈ cechOverlapDomain δ ρ} :=
      hΩ.preimage (continuous_id.prodMk continuous_const)
    filter_upwards [hopen.mem_nhds hp] with w hw
    simp only [hG (w, z) hw, cechDiff, ← hSL w, smul_eq_mul]
  have hf1 : ContDiffAt ℂ (4 : ℕ) (fun w => aS (L w + c)) (residueFlatIncidence x z) :=
    (hS _ hpS).contDiffAt.comp (f := fun w => L w + c) (residueFlatIncidence x z)
      ((L.contDiff.add contDiff_const).contDiffAt)
  have hf2 : ContDiffAt ℂ (4 : ℕ) (fun w : CechFiber => aN (w, z)) (residueFlatIncidence x z) :=
    (hN _ hp.1).contDiffAt.comp (f := fun w : CechFiber => ((w, z) : CechPt))
      (residueFlatIncidence x z) ((contDiff_id.prodMk contDiff_const).contDiffAt)
  have hstep1 : iteratedFDeriv ℂ 4 (fun w : CechFiber => G (w, z)) (residueFlatIncidence x z) e =
      iteratedFDeriv ℂ 4 (fun w => z ^ (2 : ℤ) • aS (L w + c)) (residueFlatIncidence x z) e -
        iteratedFDeriv ℂ 4 (fun w : CechFiber => aN (w, z)) (residueFlatIncidence x z) e := by
    rw [(hev.iteratedFDeriv ℂ 4).eq_of_nhds]
    exact congrArg (fun M => M e) (iteratedFDeriv_sub_apply (hf1.const_smul (z ^ (2 : ℤ))) hf2)
  have hstep2 : iteratedFDeriv ℂ 4 (fun w => z ^ (2 : ℤ) • aS (L w + c))
      (residueFlatIncidence x z) e =
      z ^ (2 : ℤ) * (z⁻¹ ^ 4 * iteratedFDeriv ℂ 4 aS
        ((fun A => x A 0 * z⁻¹ + x A 1, z⁻¹) : CechPt) (fun i => ((e i, (0 : ℂ)) : CechPt))) := by
    rw [iteratedFDeriv_const_smul_apply' hf1, _root_.smul_apply,
      hca' CechFiber CechPt aS _ L c _ 4 hch hS.contDiffOn_of_completeSpace hpS e, hLe, hLw,
      ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have hpN := S_3_1_residue_contour_coboundary_zero_v1.partial hca aN _ hch
    (fun _ => hN.contDiffOn_of_completeSpace) (residueFlatIncidence x z) z hp.1 4 e
  rw [hstep1, hstep2, hpN, ← mul_assoc, S_3_1_residue_contour_coboundary_zero_v1.pow_plus z hz0,
    pow_zero, one_mul]

theorem S_3_1_residue_contour_coboundary_zero_v1.plus (hcz : T_cousin_p1_coboundary_contour_zero)
    (hos : T_holo_osgood) (hca : T_holo_iteratedFDeriv_comp_affine)
    (hinc : T_3_1_residue_flat_incidence_overlap) (hgeo : T_3_1_cech_domain_geometry)
    (δ ρ : ℝ) (G : CechPt → ℂ) (hδ : 0 < δ) (hρ : 1 < ρ) (hG : CechCoboundaryOn 2 δ ρ G)
    (x : ResidueFlatPoint) (hx : x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2))
    (A : Fin 4 → Fin 2) : residueFlatContourPlus G x A = 0 := by
  obtain ⟨aN, aS, hNd, hSd, hGeq⟩ := hG
  unfold T_3_1_cech_domain_geometry at hgeo
  unfold T_holo_osgood at hos
  unfold T_cousin_p1_coboundary_contour_zero at hcz
  obtain ⟨hch, hΩ, -⟩ := hgeo δ ρ
  have hN := hos CechPt _ aN hch hNd
  have hS := hos CechPt _ aS hch hSd
  obtain ⟨R, hR, hRmem⟩ := S_3_1_residue_contour_coboundary_zero_v1.radius δ ρ hδ hρ x hx
  have hDS : DifferentiableOn ℂ (fun p => iteratedFDeriv ℂ 4 aS p
      (fun i => (((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)) : CechPt)))
      (cechChartDomain δ ρ) :=
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 4 => CechPt) ℂ
      (fun i => (((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)) : CechPt))).comp_analyticOnNhd
      (hS.iteratedFDeriv 4)).differentiableOn
  have hDN : DifferentiableOn ℂ (fun p => iteratedFDeriv ℂ 4 aN p
      (fun i => (((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)) : CechPt)))
      (cechChartDomain δ ρ) :=
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 4 => CechPt) ℂ
      (fun i => (((Pi.single (A i) (1 : ℂ) : CechFiber), (0 : ℂ)) : CechPt))).comp_analyticOnNhd
      (hN.iteratedFDeriv 4)).differentiableOn
  have hAS := hDS.comp (S_3_1_residue_contour_coboundary_zero_v1.diff_south x).differentiableOn
    (fun s hs => (hRmem s hs).1)
  have hAN := hDN.comp (S_3_1_residue_contour_coboundary_zero_v1.diff_north x).differentiableOn
    (fun s hs => (hRmem s hs).2)
  have hint : circleIntegral (fun z => iteratedFDeriv ℂ 4 (fun w : CechFiber => G (w, z))
      (residueFlatIncidence x z) (fun i => Pi.single (A i) (1 : ℂ))) 0 1 = 0 :=
    (circleIntegral.integral_congr zero_le_one (fun z hz =>
      S_3_1_residue_contour_coboundary_zero_v1.plus_point hca hinc δ ρ hδ hρ aN aS G hN hS hch hΩ
        hGeq x hx (fun i => Pi.single (A i) (1 : ℂ)) z hz)).trans
      (hcz _ _ 1 R hR hAN hAS 0 Nat.one_pos)
  unfold residueFlatContourPlus
  rw [hint, mul_zero]

/-- Pointwise form of the negative integrand of a weight-`-6` coboundary on the unit circle. -/
theorem S_3_1_residue_contour_coboundary_zero_v1.minus_point
    (hinc : T_3_1_residue_flat_incidence_overlap) (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 1 < ρ)
    (aN aS G : CechPt → ℂ) (hG : ∀ p ∈ cechOverlapDomain δ ρ, G p = cechDiff (-6) aN aS p)
    (x : ResidueFlatPoint) (hx : x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2))
    (B : Fin 4 → Fin 2) (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    (∏ i : Fin 4, residueNorthSpinor z (B i)) * G (residueFlatIncidence x z, z) =
      z ^ (∑ i : Fin 4, ((B i : Fin 2) : ℕ)) * (z ^ (-(((5 : ℕ) : ℤ) + 1)) *
        aS ((fun A => x A 0 * z⁻¹ + x A 1, z⁻¹) : CechPt) - aN (residueFlatIncidence x z, z)) := by
  unfold T_3_1_residue_flat_incidence_overlap at hinc
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz1
  have hp := hinc.1 δ ρ hδ hρ x hx z hz1
  have h6 : (-(((5 : ℕ) : ℤ) + 1)) = -6 := by norm_num
  have hprod : (∏ i : Fin 4, residueNorthSpinor z (B i)) =
      z ^ (∑ i : Fin 4, ((B i : Fin 2) : ℕ)) := by
    simp only [S_3_1_residue_contour_coboundary_zero_v1.north_pow]
    exact Finset.prod_pow_eq_pow_sum _ _ _
  rw [hprod, hG _ hp, h6]
  simp only [cechDiff, S_3_1_residue_contour_coboundary_zero_v1.south_coord x z hz0]

theorem S_3_1_residue_contour_coboundary_zero_v1.minus
    (hcz : T_cousin_p1_coboundary_contour_zero) (hinc : T_3_1_residue_flat_incidence_overlap)
    (δ ρ : ℝ) (G : CechPt → ℂ) (hδ : 0 < δ) (hρ : 1 < ρ) (hG : CechCoboundaryOn (-6) δ ρ G)
    (x : ResidueFlatPoint) (hx : x ∈ Metric.ball (0 : ResidueFlatPoint) (δ / 2))
    (B : Fin 4 → Fin 2) : residueFlatContourMinus G x B = 0 := by
  obtain ⟨aN, aS, hNd, hSd, hGeq⟩ := hG
  unfold T_cousin_p1_coboundary_contour_zero at hcz
  obtain ⟨R, hR, hRmem⟩ := S_3_1_residue_contour_coboundary_zero_v1.radius δ ρ hδ hρ x hx
  have hAS := hSd.comp (S_3_1_residue_contour_coboundary_zero_v1.diff_south x).differentiableOn
    (fun s hs => (hRmem s hs).1)
  have hAN := hNd.comp (S_3_1_residue_contour_coboundary_zero_v1.diff_north x).differentiableOn
    (fun s hs => (hRmem s hs).2)
  have hint : circleIntegral (fun z => (∏ i : Fin 4, residueNorthSpinor z (B i)) *
      G (residueFlatIncidence x z, z)) 0 1 = 0 :=
    (circleIntegral.integral_congr zero_le_one (fun z hz =>
      S_3_1_residue_contour_coboundary_zero_v1.minus_point hinc δ ρ hδ hρ aN aS G hGeq x hx B
        z hz)).trans
      (hcz _ _ 5 R hR hAN hAS _ (S_3_1_residue_contour_coboundary_zero_v1.sum_lt B))
  unfold residueFlatContourMinus
  rw [hint, mul_zero]

theorem S_3_1_residue_contour_coboundary_zero_v1 (h₁ : T_cousin_p1_coboundary_contour_zero)
    (h₂ : T_holo_osgood) (h₃ : T_holo_iteratedFDeriv_comp_affine)
    (h₄ : T_3_1_residue_flat_incidence_overlap) (h₅ : T_3_1_cech_domain_geometry) :
    T_3_1_residue_contour_coboundary_zero := by
  unfold T_3_1_residue_contour_coboundary_zero
  exact ⟨fun δ ρ G hδ hρ hG x hx A =>
      S_3_1_residue_contour_coboundary_zero_v1.plus h₁ h₂ h₃ h₄ h₅ δ ρ G hδ hρ hG x hx A,
    fun δ ρ G hδ hρ hG x hx B =>
      S_3_1_residue_contour_coboundary_zero_v1.minus h₁ h₄ δ ρ G hδ hρ hG x hx B⟩

end ProjectiveTwistorEinsteinGerms.Cards
