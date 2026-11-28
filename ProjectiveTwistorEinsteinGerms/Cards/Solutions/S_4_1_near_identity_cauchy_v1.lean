module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_near_identity_cauchy
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves
open scoped BigOperators

theorem S_4_1_near_identity_cauchy_v1.single_le_one (i : Index) :
    ‖(Pi.single i (1 : ℂ) : Point)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun b => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem S_4_1_near_identity_cauchy_v1.ball_sub (z : Point) (s t : ℝ) (hz : ‖z‖ < s) :
    Metric.ball z t ⊆ Metric.ball (0 : Point) (s + t) := by
  intro w hw
  rw [mem_ball_zero_iff]
  have hw' : ‖w - z‖ < t := by
    rw [← dist_eq_norm]
    exact hw
  calc ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
    _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    _ < t + s := add_lt_add hw' hz
    _ = s + t := add_comm t s

theorem S_4_1_near_identity_cauchy_v1 (h₁ : T_holo_fderiv_cauchy_bound) :
    T_4_1_near_identity_cauchy := by
  have hC := h₁
  unfold T_holo_fderiv_cauchy_bound at hC
  unfold T_4_1_near_identity_cauchy
  intro r B φ hr hφ hB h0 x hx
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (Metric.mem_ball_self hr))
  have hxn : ‖x‖ < min (r / 4) (r ^ 2 / (64 * (B + 1))) := mem_ball_zero_iff.mp hx
  have hxr : ‖x‖ < r / 4 := lt_of_lt_of_le hxn (min_le_left _ _)
  have hxs : ‖x‖ < r ^ 2 / (64 * (B + 1)) := lt_of_lt_of_le hxn (min_le_right _ _)
  have hr2 : 0 < r / 2 := half_pos hr
  have hr4 : 0 < r / 4 := by linarith
  have hball2 : Metric.ball (0 : Point) (r / 2) ⊆ Metric.ball (0 : Point) r :=
    Metric.ball_subset_ball (by linarith)
  -- first Cauchy estimate for the entries of the derivative
  have hcomp : ∀ y ∈ Metric.ball (0 : Point) (r / 2), ∀ a i : Index,
      ‖fderiv ℂ φ y (Pi.single i (1 : ℂ)) a‖ ≤ B / (r / 2) := by
    intro y hy a i
    have hsub : Metric.ball y (r / 2) ⊆ Metric.ball (0 : Point) r := by
      have h := S_4_1_near_identity_cauchy_v1.ball_sub y (r / 2) (r / 2)
        (mem_ball_zero_iff.mp hy)
      rwa [add_halves] at h
    have hdiff : DifferentiableOn ℂ (fun z => φ z a) (Metric.ball y (r / 2)) := by
      intro z hz
      exact (((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).differentiableAt).comp z
        (hφ z (hsub hz)).differentiableAt).differentiableWithinAt
    have hbd : ∀ z ∈ Metric.ball y (r / 2), ‖φ z a‖ ≤ B := fun z hz =>
      (norm_le_pi_norm (φ z) a).trans (hB z (hsub hz))
    have hc := hC Point (fun z => φ z a) y (r / 2) B hr2 hdiff hbd
    have hD : fderiv ℂ (fun z => φ z a) y =
        (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp (fderiv ℂ φ y) :=
      ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).hasFDerivAt.comp y
        (hφ y (hsub (Metric.mem_ball_self hr2))).differentiableAt.hasFDerivAt).fderiv
    calc ‖fderiv ℂ φ y (Pi.single i (1 : ℂ)) a‖
        = ‖fderiv ℂ (fun z => φ z a) y (Pi.single i (1 : ℂ))‖ := by
          rw [hD, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      _ ≤ ‖fderiv ℂ (fun z => φ z a) y‖ * ‖(Pi.single i (1 : ℂ) : Point)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B / (r / 2) * 1 := mul_le_mul hc (S_4_1_near_identity_cauchy_v1.single_le_one i)
          (norm_nonneg _) (div_nonneg hB0 hr2.le)
      _ = B / (r / 2) := mul_one _
  -- the entries of the derivative are differentiable
  have hanal : AnalyticOnNhd ℂ (fderiv ℂ φ) (Metric.ball (0 : Point) r) := hφ.fderiv
  have hgdiff : ∀ a i : Index, ∀ z ∈ Metric.ball (0 : Point) r,
      DifferentiableAt ℂ (fun y => fderiv ℂ φ y (Pi.single i (1 : ℂ)) a) z := by
    intro a i z hz
    exact (((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
      (ContinuousLinearMap.apply ℂ Point (Pi.single i (1 : ℂ)))).differentiableAt).comp z
        (hanal z hz).differentiableAt
  -- second Cauchy estimate
  have hsecond : ∀ a i : Index, ∀ z ∈ Metric.ball (0 : Point) (r / 4),
      ‖fderiv ℂ (fun y => fderiv ℂ φ y (Pi.single i (1 : ℂ)) a) z‖ ≤
        B / (r / 2) / (r / 4) := by
    intro a i z hz
    have hsub : Metric.ball z (r / 4) ⊆ Metric.ball (0 : Point) (r / 2) := by
      have h := S_4_1_near_identity_cauchy_v1.ball_sub z (r / 4) (r / 4)
        (mem_ball_zero_iff.mp hz)
      have he : r / 4 + r / 4 = r / 2 := by ring
      rwa [he] at h
    exact hC Point (fun y => fderiv ℂ φ y (Pi.single i (1 : ℂ)) a) z (r / 4) (B / (r / 2)) hr4
      (fun w hw => (hgdiff a i w (hball2 (hsub hw))).differentiableWithinAt)
      (fun w hw => hcomp w (hsub hw) a i)
  -- mean value inequality from the origin
  have hball4 : Metric.ball (0 : Point) (r / 4) ⊆ Metric.ball (0 : Point) r :=
    Metric.ball_subset_ball (by linarith)
  have hentry : ∀ a i : Index,
      ‖fderiv ℂ φ x (Pi.single i (1 : ℂ)) a‖ ≤ B / (r / 2) / (r / 4) * ‖x‖ := by
    intro a i
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ)
      (f := fun y => fderiv ℂ φ y (Pi.single i (1 : ℂ)) a)
      (fun z hz => hgdiff a i z (hball4 hz)) (hsecond a i) (convex_ball (0 : Point) (r / 4))
      (Metric.mem_ball_self hr4) (mem_ball_zero_iff.mpr hxr)
    have h00 : fderiv ℂ φ 0 (Pi.single i (1 : ℂ)) a = 0 := by
      simp [h0]
    simpa only [h00, sub_zero] using hmv
  -- the arithmetic of the constants
  have hcst : B / (r / 2) / (r / 4) = 8 * B / r ^ 2 := by
    rw [div_div, div_eq_div_iff (mul_pos hr2 hr4).ne' (pow_pos hr 2).ne']
    ring
  have hK : B / (r / 2) / (r / 4) * ‖x‖ * 4 ≤ 1 / 2 := by
    rw [hcst, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hr 2)]
    have hpos : 0 < 64 * (B + 1) := by linarith
    have hx2 : ‖x‖ * (64 * (B + 1)) < r ^ 2 := (lt_div_iff₀ hpos).mp hxs
    have hxb : 0 ≤ B * ‖x‖ := mul_nonneg hB0 (norm_nonneg x)
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hcard : Fintype.card Index = 4 := by simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h => ?_
  have hsum : fderiv ℂ φ x h = ∑ i, h i • fderiv ℂ φ x (Pi.single i (1 : ℂ)) := by
    conv_lhs => rw [pi_eq_sum_univ' h]
    simp only [map_sum, map_smul]
  rw [hsum]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg h))).mpr
    fun a => ?_
  rw [Finset.sum_apply]
  calc ‖∑ i, (h i • fderiv ℂ φ x (Pi.single i (1 : ℂ))) a‖
      ≤ ∑ i, ‖(h i • fderiv ℂ φ x (Pi.single i (1 : ℂ))) a‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Index, ‖h‖ * (B / (r / 2) / (r / 4) * ‖x‖) :=
        Finset.sum_le_sum fun i _ => by
          rw [Pi.smul_apply, smul_eq_mul, norm_mul]
          exact mul_le_mul (norm_le_pi_norm h i) (hentry a i) (norm_nonneg _) (norm_nonneg _)
    _ = B / (r / 2) / (r / 4) * ‖x‖ * 4 * ‖h‖ := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 1 / 2 * ‖h‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)

end ProjectiveTwistorEinsteinGerms.Cards
