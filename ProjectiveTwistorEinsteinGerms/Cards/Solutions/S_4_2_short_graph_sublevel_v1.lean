module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_graph_sublevel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set
open scoped InnerProductSpace

/-- Differentiate the squared Hermitian norm twice on each real segment. -/
theorem S_4_2_short_graph_sublevel_v1 : T_4_2_short_graph_sublevel := by
  intro G V A U a C R hU ha hR hmargin hj r hr
  suffices hc : Convex ℝ {u ∈ U | ‖G u‖ < r} from ⟨hc, hc.isPreconnected⟩
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨s, hs, rfl⟩ := hz
  let d := y - x
  let L : ℝ → ℂ := fun t => t • d + x
  have hL (t : ℝ) : HasDerivAt L d t := by
    simpa [L] using ((hasDerivAt_id t).smul_const d).add_const x
  have hmem (t : ℝ) (ht : t ∈ Icc 0 1) : L t ∈ U := hU.lineMap_mem hx.1 hy.1 ht
  let H := fun t : ℝ => ‖G (L t)‖ ^ 2
  let W := fun t : ℝ => d • V (L t)
  let B := fun t : ℝ => d • (d • A (L t))
  let H₁ := fun t : ℝ => 2 * ⟪G (L t), W t⟫_ℝ
  let H₂ := fun t : ℝ => 2 * (⟪G (L t), B t⟫_ℝ + ⟪W t, W t⟫_ℝ)
  have hG (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (fun u => G (L u)) (W t) t :=
    (hj _ (hmem _ ht)).1.scomp t (hL t)
  have hW (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt W (B t) t :=
    (((hj _ (hmem _ ht)).2.1.scomp t (hL t)).const_smul d)
  have hH (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt H (H₁ t) t := by
    have hi := (innerSL ℝ (E := EuclideanSpace ℂ (Fin 2 × Fin 2))).hasDerivAt_of_bilinear
      (fun _ => hG t ht) (fun _ => hG t ht)
    change HasDerivAt (fun v => ⟪G (L v), G (L v)⟫_ℝ)
      (⟪G (L t), W t⟫_ℝ + ⟪W t, G (L t)⟫_ℝ) t at hi
    simpa only [real_inner_self_eq_norm_sq, H, H₁,
      real_inner_comm (G (L t)) (W t), two_mul] using hi
  have hH₁ (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt H₁ (H₂ t) t :=
    ((innerSL ℝ (E := EuclideanSpace ℂ (Fin 2 × Fin 2))).hasDerivAt_of_bilinear
      (fun _ => hG t ht) (fun _ => hW t ht)).const_mul 2
  have hbound (t : ℝ) (ht : t ∈ Icc 0 1) :
      2 * (a ^ 2 - R * C) * ‖d‖ ^ 2 ≤ H₂ t := by
    obtain ⟨_, _, hv, hA, hg⟩ := hj _ (hmem _ ht)
    have hacc : ‖G (L t)‖ * ‖B t‖ ≤ R * (‖d‖ * (‖d‖ * C)) := by
      simp only [B, norm_smul]
      gcongr
    have hip := neg_le_of_abs_le (abs_real_inner_le_norm (G (L t)) (B t))
    have hvel := mul_le_mul_of_nonneg_left ((sq_le_sq₀ ha.le (norm_nonneg _)).2 hv)
      (sq_nonneg ‖d‖)
    dsimp only [H₂]
    rw [real_inner_self_eq_norm_sq]
    simp only [W, norm_smul]
    nlinarith only [hvel, hacc, hip]
  have hmono : MonotoneOn H₁ (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hH₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hH₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hH₁ t (interior_subset ht)).deriv]
    exact le_trans (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hmargin))
      (sq_nonneg _)) (hbound t (interior_subset ht))
  have hconv : ConvexOn ℝ (Icc 0 1) H := by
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
