module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteWaveReadouts
public import ProjectiveTwistorEinsteinGerms.Curvature.PlaneWaveTrace

/-!
# Actual mixed positive and negative finite wave metric

The same metric, ordinary inverse, open domain and genuine Weyl curvature are
used throughout. Per-wave trace zero is proved for each summand of the actual
mixed family. This does not construct an Einstein family or impose reality.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.MixedWaveWeyl

open FixedTangent PlaneWaves CoordinateCurvature CoordinateFields FiniteWaveGeometry
open FiniteWaveFamily (Parameters Joint)
open WaveMetricGeometry (ricci scalarCurvature schouten weyl)
open OrderZeroCurvature (readPlus readMinus)
open scoped BigOperators Topology

section General

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

theorem hasDerivAt_ricci_of_waveTrace (direction : Parameters ι) (x : Point)
    (htrace : ∀ j b d, OrderZeroCurvature.ricci
      (linear (hessian (amplitude j) (τ j) (k j) (p j) x)) b d = 0) (b d : Index) :
    HasDerivAt (fun s : ℂ => ricci
      (metricField amplitude τ k p (parameterLine direction s))
      (inverseField amplitude τ k p (parameterLine direction s)) x b d) 0 0 := by
  apply (FiniteWaveWeyl.hasDerivAt_ricci_direction amplitude τ k p direction x b d).congr_deriv
  rw [FiniteWaveWeyl.ricci_linear_second_sum]
  simp only [htrace, mul_zero, Finset.sum_const_zero]

theorem hasDerivAt_scalar_of_waveTrace (direction : Parameters ι) (x : Point)
    (htrace : ∀ j b d, OrderZeroCurvature.ricci
      (linear (hessian (amplitude j) (τ j) (k j) (p j) x)) b d = 0) :
    HasDerivAt (fun s : ℂ => scalarCurvature
      (metricField amplitude τ k p (parameterLine direction s))
      (inverseField amplitude τ k p (parameterLine direction s)) x) 0 0 := by
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun (b : Index) _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun d _ =>
      (hasDerivAt_inverse_parameter amplitude τ k p direction x b d).fun_mul
        (hasDerivAt_ricci_of_waveTrace amplitude τ k p direction x htrace b d)))
  simpa [scalarCurvature, parameterLine_zero, FiniteWaveWeyl.ricci_zero] using he

theorem hasDerivAt_schouten_of_waveTrace (direction : Parameters ι) (x : Point)
    (htrace : ∀ j b d, OrderZeroCurvature.ricci
      (linear (hessian (amplitude j) (τ j) (k j) (p j) x)) b d = 0) (b d : Index) :
    HasDerivAt (fun s : ℂ => schouten
      (metricField amplitude τ k p (parameterLine direction s))
      (inverseField amplitude τ k p (parameterLine direction s)) x b d) 0 0 := by
  have he := ((hasDerivAt_ricci_of_waveTrace amplitude τ k p direction x htrace b d).fun_sub
    (((hasDerivAt_scalar_of_waveTrace amplitude τ k p direction x htrace).div_const 6).fun_mul
      (FiniteWaveWeyl.hasDerivAt_metric_direction amplitude τ k p direction x b d))).div_const 2
  simpa [schouten, parameterLine_zero, FiniteWaveWeyl.scalarCurvature_zero] using he

theorem hasDerivAt_weyl_of_waveTrace (direction : Parameters ι) (x : Point)
    (htrace : ∀ j b d, OrderZeroCurvature.ricci
      (linear (hessian (amplitude j) (τ j) (k j) (p j) x)) b d = 0) (a b d e : Index) :
    HasDerivAt (fun s : ℂ => weyl
      (metricField amplitude τ k p (parameterLine direction s))
      (inverseField amplitude τ k p (parameterLine direction s)) x a b d e)
      (linear (second amplitude τ k p direction x) a b d e) 0 := by
  have hm := FiniteWaveWeyl.hasDerivAt_metric_direction amplitude τ k p direction x
  have hp := hasDerivAt_schouten_of_waveTrace amplitude τ k p direction x htrace
  have he := ((((hasDerivAt_curvature_direction amplitude τ k p direction x a b d e).fun_sub
    ((hm a e).fun_mul (hp b d))).fun_add ((hm b e).fun_mul (hp a d))).fun_add
    ((hm a d).fun_mul (hp b e))).fun_sub ((hm b d).fun_mul (hp a e))
  simpa [weyl, parameterLine_zero, FiniteWaveWeyl.schouten_zero] using he

end General

def mixedK {ιp ιm : Type*} (κp lp : ιp → SpinIndex → ℂ) (κm lm : ιm → SpinIndex → ℂ) :
    ιp ⊕ ιm → Covector :=
  Sum.elim (fun j => spinCovector (κp j) (lp j)) (fun j => spinCovector (lm j) (κm j))

def mixedP {ιp ιm : Type*} (κp μp : ιp → SpinIndex → ℂ) (κm μm : ιm → SpinIndex → ℂ) :
    ιp ⊕ ιm → Covector :=
  Sum.elim (fun j => spinCovector (κp j) (μp j)) (fun j => spinCovector (μm j) (κm j))

section Mixed

variable {ιp ιm : Type*} [Fintype ιp] [Fintype ιm]
variable (amplitude : ιp ⊕ ιm → ℂ) (τ : ιp ⊕ ιm → ℝ)
variable (κp lp μp : ιp → SpinIndex → ℂ) (κm lm μm : ιm → SpinIndex → ℂ)

local notation "K" => mixedK κp lp κm lm
local notation "P" => mixedP κp μp κm μm

omit [Fintype ιp] [Fintype ιm] in
theorem mixed_wave_trace_zero (j : ιp ⊕ ιm) (x : Point) (b d : Index) :
    OrderZeroCurvature.ricci (linear (hessian (amplitude j) (τ j) (K j) (P j) x)) b d = 0 := by
  cases j with
  | inl j =>
      exact WaveMetricGeometry.ricci_linear_spin_wave
        (amplitude (.inl j)) (τ (.inl j)) (κp j) (lp j) (μp j) x b d
  | inr j =>
      exact PlaneWaveTrace.ricci_linear_primed_spin_wave
        (amplitude (.inr j)) (τ (.inr j)) (κm j) (lm j) (μm j) x b d

theorem mixed_hasDerivAt_weyl (direction : Parameters (ιp ⊕ ιm)) (x : Point) (a b d e : Index) :
    HasDerivAt (fun s : ℂ => weyl
      (metricField amplitude τ K P (parameterLine direction s))
      (inverseField amplitude τ K P (parameterLine direction s)) x a b d e)
      (linear (second amplitude τ K P direction x) a b d e) 0 :=
  hasDerivAt_weyl_of_waveTrace amplitude τ K P direction x
    (fun j b d => mixed_wave_trace_zero amplitude τ κp lp μp κm lm μm j x b d) a b d e

theorem mixed_fderiv_weyl (direction : Parameters (ιp ⊕ ιm)) (x : Point) (a b d e : Index) :
    fderiv ℂ (fun c : Parameters (ιp ⊕ ιm) => weyl
      (metricField amplitude τ K P c) (inverseField amplitude τ K P c) x a b d e) 0 direction =
      linear (second amplitude τ K P direction x) a b d e := by
  have hf := (FiniteWaveWeyl.analyticAt_weyl_parameter amplitude τ K P x a b d e).differentiableAt.hasFDerivAt
  have hc := hf.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_parameterLine direction)
    (parameterLine_zero direction).symm
  exact hc.unique (mixed_hasDerivAt_weyl amplitude τ κp lp μp κm lm μm direction x a b d e)

theorem mixed_readPlus_linear (direction : Parameters (ιp ⊕ ιm)) (x : Point) (a b d e : SpinIndex) :
    readPlus (linear (second amplitude τ K P direction x)) a b d e =
      ∑ j : ιp, direction (.inl j) * ((1 / 2 : ℂ) * amplitude (.inl j) * (τ (.inl j) : ℂ) ^ 2 *
        (determinant (lp j) (μp j)) ^ 2 * (κp j a * κp j b * κp j d * κp j e) *
          Complex.exp (Complex.I * (τ (.inl j) : ℂ) * phase (spinCovector (κp j) (lp j)) x)) := by
  rw [FiniteWaveReadouts.readPlus_linear_second_sum, Fintype.sum_sum_type]
  simp only [mixedK, mixedP, Sum.elim_inl, Sum.elim_inr, readPlus_linear_wave,
    PlaneWaveTrace.readPlus_linear_primed_wave, mul_zero, Finset.sum_const_zero, add_zero]

theorem mixed_readMinus_linear (direction : Parameters (ιp ⊕ ιm)) (x : Point) (a b d e : SpinIndex) :
    readMinus (linear (second amplitude τ K P direction x)) a b d e =
      ∑ j : ιm, direction (.inr j) * ((1 / 2 : ℂ) * amplitude (.inr j) * (τ (.inr j) : ℂ) ^ 2 *
        (determinant (lm j) (μm j)) ^ 2 * (κm j a * κm j b * κm j d * κm j e) *
          Complex.exp (Complex.I * (τ (.inr j) : ℂ) * phase (spinCovector (lm j) (κm j)) x)) := by
  rw [FiniteWaveReadouts.readMinus_linear_second_sum, Fintype.sum_sum_type]
  simp only [mixedK, mixedP, Sum.elim_inl, Sum.elim_inr, readMinus_linear_wave,
    PlaneWaveTrace.readMinus_linear_primed_wave, mul_zero, Finset.sum_const_zero, zero_add]

theorem mixed_hasDerivAt_readPlus (direction : Parameters (ιp ⊕ ιm)) (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℂ => readPlus (weyl
      (metricField amplitude τ K P (parameterLine direction s))
      (inverseField amplitude τ K P (parameterLine direction s)) x) a b d e)
      (∑ j : ιp, direction (.inl j) * ((1 / 2 : ℂ) * amplitude (.inl j) * (τ (.inl j) : ℂ) ^ 2 *
        (determinant (lp j) (μp j)) ^ 2 * (κp j a * κp j b * κp j d * κp j e) *
          Complex.exp (Complex.I * (τ (.inl j) : ℂ) * phase (spinCovector (κp j) (lp j)) x))) 0 := by
  have h := WaveMetricGeometry.hasDerivAt_readPlus _ _
    (fun i j l m => mixed_hasDerivAt_weyl amplitude τ κp lp μp κm lm μm direction x i j l m) a b d e
  exact h.congr_deriv (mixed_readPlus_linear amplitude τ κp lp μp κm lm μm direction x a b d e)

theorem mixed_hasDerivAt_readMinus (direction : Parameters (ιp ⊕ ιm)) (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℂ => readMinus (weyl
      (metricField amplitude τ K P (parameterLine direction s))
      (inverseField amplitude τ K P (parameterLine direction s)) x) a b d e)
      (∑ j : ιm, direction (.inr j) * ((1 / 2 : ℂ) * amplitude (.inr j) * (τ (.inr j) : ℂ) ^ 2 *
        (determinant (lm j) (μm j)) ^ 2 * (κm j a * κm j b * κm j d * κm j e) *
          Complex.exp (Complex.I * (τ (.inr j) : ℂ) * phase (spinCovector (lm j) (κm j)) x))) 0 := by
  have h := WaveMetricGeometry.hasDerivAt_readMinus _ _
    (fun i j l m => mixed_hasDerivAt_weyl amplitude τ κp lp μp κm lm μm direction x i j l m) a b d e
  exact h.congr_deriv (mixed_readMinus_linear amplitude τ κp lp μp κm lm μm direction x a b d e)

theorem mixed_fderiv_readPlus (direction : Parameters (ιp ⊕ ιm)) (x : Point) (a b d e : SpinIndex) :
    fderiv ℂ (fun c : Parameters (ιp ⊕ ιm) => readPlus
      (weyl (metricField amplitude τ K P c) (inverseField amplitude τ K P c) x) a b d e) 0 direction =
      ∑ j : ιp, direction (.inl j) * ((1 / 2 : ℂ) * amplitude (.inl j) * (τ (.inl j) : ℂ) ^ 2 *
        (determinant (lp j) (μp j)) ^ 2 * (κp j a * κp j b * κp j d * κp j e) *
          Complex.exp (Complex.I * (τ (.inl j) : ℂ) * phase (spinCovector (κp j) (lp j)) x)) := by
  have hj := (FiniteWaveReadouts.analyticAt_readPlus_joint amplitude τ K P (0, x)
    (FiniteWaveFamily.zero_mem_domain amplitude τ K P x) a b d e).comp
      (f := fun c : Parameters (ιp ⊕ ιm) => (c, x)) (analyticAt_id.prod analyticAt_const)
  have hc := hj.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
    (hasDerivAt_parameterLine direction) (parameterLine_zero direction).symm
  exact hc.unique (mixed_hasDerivAt_readPlus amplitude τ κp lp μp κm lm μm direction x a b d e)

theorem mixed_fderiv_readMinus (direction : Parameters (ιp ⊕ ιm)) (x : Point) (a b d e : SpinIndex) :
    fderiv ℂ (fun c : Parameters (ιp ⊕ ιm) => readMinus
      (weyl (metricField amplitude τ K P c) (inverseField amplitude τ K P c) x) a b d e) 0 direction =
      ∑ j : ιm, direction (.inr j) * ((1 / 2 : ℂ) * amplitude (.inr j) * (τ (.inr j) : ℂ) ^ 2 *
        (determinant (lm j) (μm j)) ^ 2 * (κm j a * κm j b * κm j d * κm j e) *
          Complex.exp (Complex.I * (τ (.inr j) : ℂ) * phase (spinCovector (lm j) (κm j)) x)) := by
  have hj := (FiniteWaveReadouts.analyticAt_readMinus_joint amplitude τ K P (0, x)
    (FiniteWaveFamily.zero_mem_domain amplitude τ K P x) a b d e).comp
      (f := fun c : Parameters (ιp ⊕ ιm) => (c, x)) (analyticAt_id.prod analyticAt_const)
  have hc := hj.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
    (hasDerivAt_parameterLine direction) (parameterLine_zero direction).symm
  exact hc.unique (mixed_hasDerivAt_readMinus amplitude τ κp lp μp κm lm μm direction x a b d e)

end Mixed

end ProjectiveTwistorEinsteinGerms.MixedWaveWeyl
