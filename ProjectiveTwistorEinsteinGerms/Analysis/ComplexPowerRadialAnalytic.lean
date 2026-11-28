module

public import ProjectiveTwistorEinsteinGerms.Analysis.ComplexRadialIntegral
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ComplexPowerRadialAnalytic

open Set Filter MeasureTheory Metric
open ComplexRadialIntegral
open scoped Topology Interval ENNReal

def powerRadialIntegral (m : ℕ) (E : ℂ → ℂ) (y : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, E ((t : ℂ)^m*y)

def integratedSeries (m : ℕ) (p : FormalMultilinearSeries ℂ ℂ ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => (((m*n+1 : ℕ) : ℂ)⁻¹) • p n

theorem power_parameter_norm (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(t : ℂ)^m‖ ≤ 1 := by
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact pow_le_one₀ ht.1 ht.2

theorem power_scale_mem_eball (m : ℕ) (r : ℝ≥0∞) (y : ℂ) (hy : y ∈ eball (0 : ℂ) r)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ)^m*y ∈ eball (0 : ℂ) r := by
  have hn : ‖(t : ℂ)^m*y‖ ≤ ‖y‖ := by
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (power_parameter_norm m t ht) (norm_nonneg y)
  have hd : edist ((t : ℂ)^m*y) 0 ≤ edist y 0 := by
    rw [edist_dist,edist_dist,dist_zero_right,dist_zero_right]
    exact ENNReal.ofReal_le_ofReal hn
  exact hd.trans_lt hy

theorem monomial_scale (m n : ℕ) (p : FormalMultilinearSeries ℂ ℂ ℂ) (t : ℝ) (y : ℂ) :
    p n (fun _ => (t : ℂ)^m*y) = (t : ℂ)^(m*n)*p n (fun _ => y) := by
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_pow,← pow_mul]
  ring

theorem integral_complex_pow (k : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ)^k) = (((k+1 : ℕ) : ℂ)⁻¹) := by
  have hk : ((k+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ)^(k+1)/((k+1 : ℕ) : ℂ)) ((t : ℂ)^k) t := by
    intro t _
    have h := ((hasDerivAt_id' (t : ℂ)).pow (k+1)).div_const ((k+1 : ℕ) : ℂ)
    have hh : HasDerivAt (fun u : ℂ => u^(k+1)/((k+1 : ℕ) : ℂ)) ((t : ℂ)^k) (t : ℂ) :=
      h.congr_deriv (by simp only [Nat.add_sub_cancel,mul_one]; field_simp [hk])
    exact hh.comp_ofReal
  have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ)^k) volume (0 : ℝ) 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (t : ℂ)^k)).intervalIntegrable 0 1
  simpa [div_eq_mul_inv] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

theorem integratedSeries_norm (m n : ℕ) (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    ‖integratedSeries m p n‖ ≤ ‖p n‖ := by
  rw [integratedSeries,norm_smul,norm_inv,Complex.norm_natCast]
  have h1 : (1 : ℝ) ≤ ((m*n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (m*n))
  have hi : (((m*n+1 : ℕ) : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ h1
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (norm_nonneg (p n))

theorem integratedSeries_radius (m : ℕ) (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    p.radius ≤ (integratedSeries m p).radius :=
  FormalMultilinearSeries.radius_le_of_le (fun n => integratedSeries_norm m n p)

/-- Actual integral of the actual series;the supplied input radius is preserved. -/
theorem hasFPowerSeries_powerRadialIntegral (m : ℕ) (E : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ℝ≥0∞) (hp : HasFPowerSeriesOnBall E p 0 r) :
    HasFPowerSeriesOnBall (powerRadialIntegral m E) (integratedSeries m p) 0 r := by
  refine ⟨hp.r_le.trans (integratedSeries_radius m p),hp.r_pos,?_⟩
  intro y hy
  let F (n : ℕ) (t : ℝ) : ℂ := p n (fun _ => (t : ℂ)^m*y)
  let bound (n : ℕ) (_t : ℝ) : ℝ := ‖p n (fun _ => y)‖
  have hpy : y ∈ eball (0 : ℂ) p.radius := by
    rw [mem_eball_zero_iff] at hy ⊢
    exact hy.trans_le hp.r_le
  have hs := p.summable_norm_apply hpy
  have hFcont (n : ℕ) : Continuous (F n) := by
    simp only [F,monomial_scale]
    fun_prop
  have hbound : ∀ n, ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → ‖F n t‖ ≤ bound n t := by
    intro n
    filter_upwards [] with t
    intro ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le,ht.2⟩
    simp only [F,monomial_scale,norm_mul,bound]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (power_parameter_norm (m*n) t ht') (norm_nonneg (p n (fun _ => y)))
  have hlim : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 →
      HasSum (fun n => F n t) (E ((t : ℂ)^m*y)) := by
    filter_upwards [] with t
    intro ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le,ht.2⟩
    simpa only [zero_add,F] using hp.hasSum (power_scale_mem_eball m r y hy t ht')
  have hbound_integrable : IntervalIntegrable (fun t => ∑' n, bound n t) volume (0 : ℝ) 1 := by
    change IntervalIntegrable (fun _ : ℝ => ∑' n, ‖p n (fun _ => y)‖) volume (0 : ℝ) 1
    exact intervalIntegrable_const
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1) (F := F) (f := fun t => E ((t : ℂ)^m*y)) bound
    (fun n => (hFcont n).intervalIntegrable (0 : ℝ) 1 |>.aestronglyMeasurable_restrict_uIoc)
    hbound (Filter.Eventually.of_forall (fun _t _ht => hs)) hbound_integrable hlim
  have hterm (n : ℕ) : (∫ t in (0 : ℝ)..1, F n t) = integratedSeries m p n (fun _ => y) := by
    simp only [F,monomial_scale,integratedSeries,smul_apply,smul_eq_mul]
    rw [intervalIntegral.integral_mul_const,integral_complex_pow]
  simp_rw [hterm] at hsum
  simpa only [zero_add,powerRadialIntegral] using hsum

theorem powerRadialIntegral_analyticOnNhd (m : ℕ) (E : ℂ → ℂ)
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ℝ≥0∞) (hp : HasFPowerSeriesOnBall E p 0 r) :
    AnalyticOnNhd ℂ (powerRadialIntegral m E) (eball (0 : ℂ) r) :=
  (hasFPowerSeries_powerRadialIntegral m E p r hp).analyticOnNhd

theorem powerRadialIntegral_analyticAt_zero (m : ℕ) (E : ℂ → ℂ) (hE : AnalyticAt ℂ E 0) :
    AnalyticAt ℂ (powerRadialIntegral m E) 0 := by
  rcases hE with ⟨p,r,hp⟩
  exact (hasFPowerSeries_powerRadialIntegral m E p r hp).analyticAt

theorem actual_radialIntegral_analyticAt_zero (E : ℂ → ℂ) (hE : AnalyticAt ℂ E 0) :
    AnalyticAt ℂ (radialIntegral E) 0 := powerRadialIntegral_analyticAt_zero 2 E hE

end ProjectiveTwistorEinsteinGerms.ComplexPowerRadialAnalytic
