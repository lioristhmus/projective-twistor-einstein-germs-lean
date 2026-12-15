module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_2_sublevel_convex_2d
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped InnerProductSpace

/-- Differentiate the squared Hermitian norm twice along each real segment in `ℂ²`. -/
theorem S_e_2_sublevel_convex_2d_v1 : T_e_2_sublevel_convex_2d := by
  intro G U a C R _hOpen hU ha hR hmargin hG hj r hr
  suffices hc : Convex ℝ {u ∈ U | ‖G u‖ < r} from ⟨hc, hc.isPreconnected⟩
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  let d : Fin 2 → ℂ := y - x
  let L : ℝ → (Fin 2 → ℂ) := fun t => t • d + x
  have hL (t : ℝ) : HasDerivAt L d t := by
    simpa [L] using ((hasDerivAt_id t).smul_const d).add_const x
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : L t ∈ U := hU.lineMap_mem hx.1 hy.1 ht
  let H : ℝ → ℝ := fun t => ‖G (L t)‖ ^ 2
  let W : ℝ → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun t => fderiv ℂ G (L t) d
  let B : ℝ → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun t => fderiv ℂ (fderiv ℂ G) (L t) d d
  let H₁ : ℝ → ℝ := fun t => 2 * ⟪G (L t), W t⟫_ℝ
  let H₂ : ℝ → ℝ := fun t => 2 * (⟪G (L t), B t⟫_ℝ + ⟪W t, W t⟫_ℝ)
  have hGline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun u => G (L u)) (W t) t := by
    have hfd := ((hG (L t) (hmem t ht)).differentiableAt.hasFDerivAt).restrictScalars ℝ
    exact hfd.comp_hasDerivAt t (hL t)
  have hWline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt W (B t) t := by
    have hD2 := ((hG.fderiv (L t) (hmem t ht)).differentiableAt.hasFDerivAt)
    have hApp : HasFDerivAt (fun u => fderiv ℂ G u d)
        ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2 × Fin 2)) d).comp
          (fderiv ℂ (fderiv ℂ G) (L t))) (L t) :=
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Fin 2 × Fin 2)) d).hasFDerivAt.comp
        (L t) hD2
    exact (hApp.restrictScalars ℝ).comp_hasDerivAt t (hL t)
  have hH (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt H (H₁ t) t := by
    have hi := (innerSL ℝ (E := EuclideanSpace ℂ (Fin 2 × Fin 2))).hasDerivAt_of_bilinear
      (fun _ => hGline t ht) (fun _ => hGline t ht)
    change HasDerivAt (fun v => ⟪G (L v), G (L v)⟫_ℝ)
      (⟪G (L t), W t⟫_ℝ + ⟪W t, G (L t)⟫_ℝ) t at hi
    simpa only [real_inner_self_eq_norm_sq, H, H₁,
      real_inner_comm (G (L t)) (W t), two_mul] using hi
  have hH₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt H₁ (H₂ t) t :=
    ((innerSL ℝ (E := EuclideanSpace ℂ (Fin 2 × Fin 2))).hasDerivAt_of_bilinear
      (fun _ => hGline t ht) (fun _ => hWline t ht)).const_mul 2
  let nd : ℝ := ‖(WithLp.toLp 2 d : EuclideanSpace ℂ (Fin 2))‖
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      2 * (a ^ 2 - R * C) * nd ^ 2 ≤ H₂ t := by
    obtain ⟨hg, hv, hA⟩ := hj (L t) (hmem t ht)
    have hv' := hv d
    have hA' := hA d
    have hacc : ‖G (L t)‖ * ‖B t‖ ≤ R * (C * nd ^ 2) := by
      have hB : ‖B t‖ ≤ C * nd ^ 2 := hA'
      exact mul_le_mul hg hB (norm_nonneg _) hR
    have hip := neg_le_of_abs_le (abs_real_inner_le_norm (G (L t)) (B t))
    have hvel : (a * nd) ^ 2 ≤ ‖W t‖ ^ 2 :=
      (sq_le_sq₀ (mul_nonneg ha.le (norm_nonneg _)) (norm_nonneg _)).2 hv'
    dsimp only [H₂]
    rw [real_inner_self_eq_norm_sq]
    nlinarith only [hvel, hacc, hip]
  have hmono : MonotoneOn H₁ (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hH₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hH₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hH₁ t (interior_subset ht)).deriv]
    exact le_trans (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hmargin))
      (sq_nonneg _)) (hbound t (interior_subset ht))
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) H := by
    apply convexOn_of_slope_mono_adjacent (convex_Icc _ _)
    intro l m n hl hn hlm hmn
    have hleft : Icc l m ⊆ Icc 0 1 := Icc_subset_Icc hl.1 (hmn.le.trans hn.2)
    have hright : Icc m n ⊆ Icc 0 1 := Icc_subset_Icc (hl.1.trans hlm.le) hn.2
    obtain ⟨v, hv, hv'⟩ := exists_hasDerivAt_eq_slope H H₁ hlm
      (fun t ht => (hH t (hleft ht)).continuousAt.continuousWithinAt)
      (fun t ht => hH t (hleft (Ioo_subset_Icc_self ht)))
    obtain ⟨w, hw, hw'⟩ := exists_hasDerivAt_eq_slope H H₁ hmn
      (fun t ht => (hH t (hright ht)).continuousAt.continuousWithinAt)
      (fun t ht => hH t (hright (Ioo_subset_Icc_self ht)))
    rw [← hv', ← hw']
    exact hmono (hleft (Ioo_subset_Icc_self hv)) (hright (Ioo_subset_Icc_self hw))
      (hv.2.trans hw.1).le
  have hzero : H 0 = ‖G x‖ ^ 2 := by simp [H, L]
  have hone : H 1 = ‖G y‖ ^ 2 := by simp [H, L, d]
  have hle : H s ≤ max (H 0) (H 1) := hconv.le_on_segment (by simp) (by simp)
    (by simpa [segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)] using hs)
  rw [hzero, hone] at hle
  have hlt := lt_of_le_of_lt hle (max_lt ((sq_lt_sq₀ (norm_nonneg _) hr.le).2 hx.2)
    ((sq_lt_sq₀ (norm_nonneg _) hr.le).2 hy.2))
  exact ⟨hmem s hs, (sq_lt_sq₀ (norm_nonneg _) hr.le).1 hlt⟩

end ProjectiveTwistorEinsteinGerms.Cards
