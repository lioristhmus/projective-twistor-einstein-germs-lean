module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTensorUniformBanachMajorant

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalTensorTimeDerivative

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow OriginalTensorNormalMajorants OriginalTensorRecordSum
open scoped BigOperators NNReal ENNReal Topology

def recordDerivativeSeries (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) : FormalMultilinearSeries ℂ ℂ (Record t) :=
  (ContinuousLinearMap.apply ℂ (Record t) (1 : ℂ)).compFormalMultilinearSeries
    (recordTimeSeries t ht T hT).derivSeries

theorem recordDerivativeSeries_coeff (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (k : ℕ) :
    (recordDerivativeSeries t ht T hT).coeff k = ((k+1 : ℕ) : ℂ) • recordCoefficient t ht T hT (k+1) := by
  change (recordTimeSeries t ht T hT).derivSeries.coeff k 1 = _
  rw [FormalMultilinearSeries.derivSeries_coeff_one,recordTimeSeries_coeff]
  simp only [Nat.cast_smul_eq_nsmul]

theorem time_mem_eball (s : ℝ) (hs : 0 < s) (tau : ℂ) (htau : ‖tau‖ < s) :
    tau ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal s) := by
  rw [mem_eball_zero_iff]
  apply ENNReal.coe_lt_coe.mpr
  have h : (‖tau‖₊ : ℝ) < (Real.toNNReal s : ℝ) := by
    simpa only [Real.coe_toNNReal s hs.le] using! htau
  exact_mod_cast h

theorem recordDerivative_hasFPowerSeriesOnBall (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) :
    HasFPowerSeriesOnBall (deriv (recordSolution t ht T hT)) (recordDerivativeSeries t ht T hT)
      (0 : ℂ) (ENNReal.ofReal s) := by
  have hp := (recordSolution_hasFPowerSeriesOnBall T s t hs ht h hT).fderiv
  simpa only [recordDerivativeSeries,deriv,Function.comp_def] using!
    (ContinuousLinearMap.apply ℂ (Record t) (1 : ℂ)).comp_hasFPowerSeriesOnBall hp

theorem recordSolution_hasDerivAt (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) (tau : ℂ) (htau : ‖tau‖ < s) :
    HasDerivAt (recordSolution t ht T hT) (deriv (recordSolution t ht T hT) tau) tau := by
  have hn : (‖tau‖₊ : ℝ≥0∞) < ENNReal.ofReal s := by
    simpa only [mem_eball_zero_iff] using! time_mem_eball s hs tau htau
  have hd : DifferentiableAt ℂ (recordSolution t ht T hT) tau := by
    simpa only [zero_add] using!
      ((recordSolution_hasFPowerSeriesOnBall T s t hs ht h hT).hasFDerivAt hn).differentiableAt
  exact hd.hasDerivAt

theorem recordSolution_derivative_hasSum (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) (tau : ℂ) (htau : ‖tau‖ < s) :
    HasSum (fun k => tau^k • (recordDerivativeSeries t ht T hT).coeff k)
      (deriv (recordSolution t ht T hT) tau) := by
  have hp := recordDerivative_hasFPowerSeriesOnBall T s t hs ht h hT
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,zero_add] using
    hp.hasSum (time_mem_eball s hs tau htau)

theorem derivative_coefficient_native (a : EuclideanSpace ℂ Index) (X0 : Family) (t : ℝ) (ht : 0 < t)
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (k r : ℕ) :
    decodeFiber t r ((recordDerivativeSeries t ht (tensorCoefficients a X0) hT).coeff k) =
      fiberEquiv r (horizontalTimeCoefficient a (tensorCoefficients a X0) k r) := by
  rw [recordDerivativeSeries_coeff,map_smul,decode_recordCoefficient]
  have h := congrArg (fiberEquiv r) (tensorCoefficients_equation a X0 k r)
  simpa only [map_smul] using h

theorem actual_derivative_native_hasSum (a : EuclideanSpace ℂ Index) (X0 : Family) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (tensorCoefficients a X0 u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (tau : ℂ) (htau : ‖tau‖ < s) (r : ℕ) :
    HasSum (fun k => tau^k • fiberEquiv r (horizontalTimeCoefficient a (tensorCoefficients a X0) k r))
      (decodeFiber t r (deriv (recordSolution t ht (tensorCoefficients a X0) hT) tau)) := by
  have hm := (decodeFiber t r).hasSum
    (recordSolution_derivative_hasSum (tensorCoefficients a X0) s t hs ht h hT tau htau)
  apply hm.congr_fun
  intro k
  rw [map_smul,derivative_coefficient_native]

theorem original_tensor_termwise_time_derivative (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t), t < R ∧
      ∀ (a : EuclideanSpace ℂ Index) (X0 : Family), ‖a‖ ≤ A → SummableFamily R X0 →
        familyNorm R X0 ≤ M → ∃ hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k),
          ∀ tau : ℂ, ‖tau‖ < s →
            HasDerivAt (recordSolution t ht (tensorCoefficients a X0) hT)
              (deriv (recordSolution t ht (tensorCoefficients a X0) hT) tau) tau ∧
            HasSum (fun k => tau^k • (recordDerivativeSeries t ht (tensorCoefficients a X0) hT).coeff k)
              (deriv (recordSolution t ht (tensorCoefficients a X0) hT) tau) ∧
            ∀ r, HasSum (fun k => tau^k • fiberEquiv r (horizontalTimeCoefficient a (tensorCoefficients a X0) k r))
              (decodeFiber t r (deriv (recordSolution t ht (tensorCoefficients a X0) hT) tau)) := by
  obtain ⟨rho,hrho,hRrho,hall⟩ := uniform_original_tensor_normal_majorants A M R hA hM hR
  let s : ℝ≥0 := rho/4
  let t : ℝ≥0 := rho/4
  have hrhoReal : 0 < (rho : ℝ) := by exact_mod_cast hrho
  have hs : 0 < (s : ℝ) := by dsimp [s]; positivity
  have ht : 0 < (t : ℝ) := by dsimp [t]; positivity
  have htR : (t : ℝ) < R := by
    have htr : (t : ℝ) < (rho : ℝ) := by change (rho : ℝ)/4 < (rho : ℝ); linarith
    exact htr.trans_le hRrho
  have hst : s+t < rho := by
    have h : (s : ℝ)+(t : ℝ) < (rho : ℝ) := by
      change (rho : ℝ)/4+(rho : ℝ)/4 < (rho : ℝ)
      linarith
    exact_mod_cast h
  refine ⟨s,t,hs,ht,htR,?_⟩
  intro a X0 ha hX hMX
  obtain ⟨_b,_hb,hinput⟩ := hall s t hst
  have hdouble := (hinput a X0 ha hX hMX).1
  have hT : ∀ k, SummableFamily (t : ℝ) (tensorCoefficients a X0 k) :=
    spatial_summability_from_double (tensorCoefficients a X0) s t hs ht hdouble
  refine ⟨hT,?_⟩
  intro tau htau
  exact ⟨recordSolution_hasDerivAt _ s t hs ht hdouble hT tau htau,
    recordSolution_derivative_hasSum _ s t hs ht hdouble hT tau htau,
    actual_derivative_native_hasSum a X0 s t hs ht hdouble hT tau htau⟩

end ProjectiveTwistorEinsteinGerms.OriginalTensorTimeDerivative
