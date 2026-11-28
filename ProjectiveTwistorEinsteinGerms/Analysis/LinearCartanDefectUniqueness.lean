module

public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.LinearCartanDefectUniqueness

open Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F]

/-- Actual homogeneous linear ODE uniqueness on the entire original complex
disk. Compact bounds are taken separately along each real radial segment.
No uniform coefficient bound or smaller disk is required. -/
theorem zero_on_ball (A : ℂ → F →L[ℂ] F) (f : ℂ → F) (r : ℝ)
    (hA : ContinuousOn A (Metric.ball 0 r))
    (hD : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt f (-(A z (f z))) z)
    (h0 : f 0 = 0) : ∀ z ∈ Metric.ball (0 : ℂ) r, f z = 0 := by
  have hf : ContinuousOn f (Metric.ball (0 : ℂ) r) :=
    fun z hz => (hD z hz).continuousAt.continuousWithinAt
  intro z hz
  have hzN : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ)*z ∈ Metric.ball (0 : ℂ) r := by
    have hnorm : ‖(t : ℂ)*z‖ ≤ ‖z‖ := by
      calc
        _ = t*‖z‖ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
        _ = ‖z‖ := one_mul _
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm.trans_lt hzN
  have hline : Continuous (fun t : ℝ => (t : ℂ)*z) := by fun_prop
  have hAc : ContinuousOn (fun t : ℝ => A ((t : ℂ)*z)) (Icc (0 : ℝ) 1) :=
    hA.comp hline.continuousOn hdom
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  let g : ℝ → F := fun t => f ((t : ℂ)*z)
  let g' : ℝ → F := fun t => z • (-(A ((t : ℂ)*z) (g t)))
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) := hf.comp hline.continuousOn hdom
  have hgD : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Ici t) t := by
    intro t ht
    have hc := (hD _ (hdom t ⟨ht.1, ht.2.le⟩)).scomp (t : ℂ)
      (hasDerivAt_mul_const z)
    change HasDerivAt (fun s : ℂ => f (s*z))
      (z • (-(A ((t : ℂ)*z) (f ((t : ℂ)*z))))) (t : ℂ) at hc
    have hr := hc.scomp t Complex.ofRealCLM.hasDerivAt
    change HasDerivAt g ((1 : ℂ) • g' t) t at hr
    have hh : HasDerivAt g (g' t) t := by simpa only [one_smul] using hr
    exact hh.hasDerivWithinAt
  have hg0 : g 0 = 0 := by simpa only [g, Complex.ofReal_zero, zero_mul] using h0
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖g' t‖ ≤ (‖z‖*C)*‖g t‖ := by
    intro t ht
    calc
      ‖g' t‖ = ‖z‖*‖A ((t : ℂ)*z) (g t)‖ := by simp only [g', norm_smul, norm_neg]
      _ ≤ ‖z‖*(‖A ((t : ℂ)*z)‖*‖g t‖) :=
        mul_le_mul_of_nonneg_left ((A ((t : ℂ)*z)).le_opNorm (g t)) (norm_nonneg z)
      _ ≤ ‖z‖*(C*‖g t‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hC t ⟨ht.1, ht.2.le⟩) (norm_nonneg _)) (norm_nonneg z)
      _ = (‖z‖*C)*‖g t‖ := (mul_assoc _ _ _).symm
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hg hgD hg0 hbound
  have hlast := hzero 1 ⟨zero_le_one, le_rfl⟩
  simpa only [g, Complex.ofReal_one, one_mul] using hlast

/-- One SAME product ball works for every fixed parameter. The per-segment
Gronwall bound need not be uniform in the parameter or endpoint. -/
theorem zero_on_product_ball {E : Type*} [NormedAddCommGroup E]
    (A : E × ℂ → F →L[ℂ] F) (f : E × ℂ → F) (q₀ : E) (r : ℝ)
    (hA : ContinuousOn A (Metric.ball (q₀, 0) r))
    (hD : ∀ y ∈ Metric.ball (q₀, 0) r,
      HasDerivAt (fun z => f (y.1, z)) (-(A y (f y))) y.2)
    (h0 : ∀ q ∈ Metric.ball q₀ r, f (q, 0) = 0) :
    ∀ y ∈ Metric.ball (q₀, 0) r, f y = 0 := by
  have hprod (q : E) (hq : q ∈ Metric.ball q₀ r) (z : ℂ)
      (hz : z ∈ Metric.ball (0 : ℂ) r) : (q, z) ∈ Metric.ball (q₀, 0) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖q-q₀‖ ‖z-0‖ < r
    exact max_lt_iff.mpr ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hq,
      by simpa only [Metric.mem_ball, dist_eq_norm] using hz⟩
  have hzero (q : E) (hq : q ∈ Metric.ball q₀ r) :
      ∀ z ∈ Metric.ball (0 : ℂ) r, f (q, z) = 0 := by
    have hline : Continuous (fun z : ℂ => (q, z)) := continuous_const.prodMk continuous_id
    apply zero_on_ball (fun z => A (q, z)) (fun z => f (q, z)) r
      (hA.comp hline.continuousOn (hprod q hq))
    · intro z hz
      exact hD (q, z) (hprod q hq z hz)
    · exact h0 q hq
  intro y hy
  have hn : ‖y-(q₀, 0)‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hq : y.1 ∈ Metric.ball q₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_fst_le (y-(q₀, 0))).trans_lt hn
  have hz : y.2 ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_snd_le (y-(q₀, 0))).trans_lt hn
  exact hzero y.1 hq y.2 hz

/-- For a genuinely analytic finite-component defect, the actual Frechet
time-direction equation supplies the slice ODE. This is a finite-state
corollary; it imposes no finite closure on any polynomial index chain. -/
theorem zero_on_product_ball_of_directional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m : ℕ}
    (A : E × ℂ → (Fin m → ℂ) →L[ℂ] (Fin m → ℂ))
    (f : E × ℂ → Fin m → ℂ) (q₀ : E) (r : ℝ)
    (hA : ContinuousOn A (Metric.ball (q₀, 0) r))
    (hf : AnalyticOnNhd ℂ f (Metric.ball (q₀, 0) r))
    (hD : ∀ y ∈ Metric.ball (q₀, 0) r, ∀ k : Fin m,
      DirectionalDerivatives.directional ((0 : E), (1 : ℂ)) (fun w => f w k) y =
        -(A y (f y)) k)
    (h0 : ∀ q ∈ Metric.ball q₀ r, f (q, 0) = 0) :
    ∀ y ∈ Metric.ball (q₀, 0) r, f y = 0 := by
  apply zero_on_product_ball A f q₀ r hA _ h0
  intro y hy
  have hl : HasDerivAt (fun z : ℂ => (y.1, z)) ((0 : E), (1 : ℂ)) y.2 := by
    simpa using ((hasDerivAt_const y.2 y.1).hasFDerivAt.prodMk
      (hasDerivAt_id y.2).hasFDerivAt).hasDerivAt
  have hd := (hf y hy).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq y.2 hl (Prod.eta y)
  apply hd.congr_deriv
  funext k
  have hk := hD y hy k
  unfold DirectionalDerivatives.directional at hk
  rw [fderiv_apply (hf y hy).differentiableAt k] at hk
  exact hk

end ProjectiveTwistorEinsteinGerms.LinearCartanDefectUniqueness
