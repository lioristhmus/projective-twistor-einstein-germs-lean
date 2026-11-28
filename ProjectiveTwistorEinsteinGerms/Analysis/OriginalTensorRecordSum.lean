module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTensorNormalMajorants

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalTensorRecordSum

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow OriginalTensorNormalMajorants
open scoped BigOperators NNReal ENNReal Topology

theorem spatial_summability_from_double (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2)) (k : ℕ) :
    SummableFamily t (T k) := by
  have hn : ∀ u : ℕ × ℕ, 0 ≤ normalized u.2 (T u.1 u.2)*s^u.1*t^u.2 := fun u =>
    mul_nonneg (mul_nonneg (normalized_nonneg _ _) (pow_nonneg hs.le _)) (pow_nonneg ht.le _)
  have hr := ((summable_prod_of_nonneg hn).mp h).1 k
  have hc := hr.mul_left ((s^k)⁻¹)
  unfold SummableFamily
  convert hc using 1
  funext r
  rw [weight_groupedNorm]
  field_simp [pow_ne_zero k hs.ne']

def recordCoefficient (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (k : ℕ) : Record t :=
  ofFamily t ht.le (T k) (hT k)

theorem recordCoefficient_toFamily (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (k : ℕ) :
    toFamily t (recordCoefficient t ht T hT k) = T k := toFamily_ofFamily t ht _ _

theorem record_norm_series_summable (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) :
    Summable (fun k => ‖recordCoefficient t ht T hT k‖*s^k) := by
  have hn : ∀ u : ℕ × ℕ, 0 ≤ normalized u.2 (T u.1 u.2)*s^u.1*t^u.2 := fun u =>
    mul_nonneg (mul_nonneg (normalized_nonneg _ _) (pow_nonneg hs.le _)) (pow_nonneg ht.le _)
  have hout := ((summable_prod_of_nonneg hn).mp h).2
  have he : ∀ k, ‖recordCoefficient t ht T hT k‖*s^k = ∑' r, normalized r (T k r)*s^k*t^r := by
    intro k
    rw [recordCoefficient,ofFamily_norm t ht (T k) (hT k),familyNorm,← tsum_mul_right]
    apply tsum_congr
    intro r
    rw [weight_groupedNorm]
    ring
  simpa only [← he] using hout

def recordSolution (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (tau : ℂ) : Record t :=
  ∑' k, tau^k • recordCoefficient t ht T hT k

theorem recordSolution_hasSum (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) (tau : ℂ) (htau : ‖tau‖ ≤ s) :
    HasSum (fun k => tau^k • recordCoefficient t ht T hT k) (recordSolution t ht T hT tau) := by
  have hb := record_norm_series_summable T s t hs ht h hT
  have hbound : ∀ k, ‖tau^k • recordCoefficient t ht T hT k‖ ≤ ‖recordCoefficient t ht T hT k‖*s^k := by
    intro k
    calc
      _ = ‖recordCoefficient t ht T hT k‖*‖tau‖^k := by rw [norm_smul,norm_pow,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg tau) htau k) (norm_nonneg _)
  have hn := Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbound hb
  exact hn.of_norm.hasSum

def recordTimeSeries (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) : FormalMultilinearSeries ℂ ℂ (Record t) :=
  fun k => ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (recordCoefficient t ht T hT k)

theorem recordTimeSeries_coeff (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (k : ℕ) :
    (recordTimeSeries t ht T hT).coeff k = recordCoefficient t ht T hT k := by
  unfold FormalMultilinearSeries.coeff
  simp only [recordTimeSeries,ContinuousMultilinearMap.mkPiRing_apply,Pi.one_apply,
    Finset.prod_const_one,one_smul]

theorem recordSolution_hasFPowerSeriesOnBall (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) :
    HasFPowerSeriesOnBall (recordSolution t ht T hT) (recordTimeSeries t ht T hT)
      (0 : ℂ) (ENNReal.ofReal s) := by
  refine ⟨?_,?_,?_⟩
  · apply (recordTimeSeries t ht T hT).le_radius_of_summable_norm (r := Real.toNNReal s)
    simpa only [recordTimeSeries,ContinuousMultilinearMap.norm_mkPiRing,Real.coe_toNNReal s hs.le] using
      record_norm_series_summable T s t hs ht h hT
  · exact ENNReal.ofReal_pos.mpr hs
  · intro tau htau
    rw [mem_eball_zero_iff] at htau
    have hnn : ‖tau‖₊ < Real.toNNReal s := ENNReal.coe_lt_coe.mp htau
    have hreal : (‖tau‖₊ : ℝ) < (Real.toNNReal s : ℝ) := by exact_mod_cast hnn
    have hnorm : ‖tau‖ ≤ s := le_of_lt (by simpa only [Real.coe_toNNReal s hs.le] using! hreal)
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,recordTimeSeries_coeff,zero_add] using
      recordSolution_hasSum T s t hs ht h hT tau hnorm

theorem recordSolution_analyticAt_zero (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) : AnalyticAt ℂ (recordSolution t ht T hT) 0 :=
  (show HasFPowerSeriesAt (recordSolution t ht T hT) (recordTimeSeries t ht T hT) 0 from
    ⟨_,recordSolution_hasFPowerSeriesOnBall T s t hs ht h hT⟩).analyticAt

def decodeFiber (t : ℝ) (r : ℕ) : Record t →L[ℂ] Fiber r := by
  letI : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  exact ((weight t r : ℂ)⁻¹) • lp.evalCLM ℂ Fiber 1 r

theorem decodeFiber_apply (t : ℝ) (r : ℕ) (X : Record t) :
    decodeFiber t r X = (weight t r : ℂ)⁻¹ • encoded t X r := rfl

theorem decodeFiber_toFamily (t : ℝ) (r : ℕ) (X : Record t) :
    decodeFiber t r X = fiberEquiv r (toFamily t X r) := by
  rw [decodeFiber_apply]
  simp only [toFamily,LinearEquiv.apply_symm_apply]

theorem decode_recordCoefficient (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (k r : ℕ) :
    decodeFiber t r (recordCoefficient t ht T hT k) = fiberEquiv r (T k r) := by
  rw [decodeFiber_toFamily,recordCoefficient_toFamily]

theorem recordSolution_decoder (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) (tau : ℂ) (htau : ‖tau‖ ≤ s) (r : ℕ) :
    fiberEquiv r (toFamily t (recordSolution t ht T hT tau) r) =
      ∑' k, tau^k • fiberEquiv r (T k r) := by
  rw [← decodeFiber_toFamily,recordSolution]
  rw [(decodeFiber t r).map_tsum (recordSolution_hasSum T s t hs ht h hT tau htau).summable]
  apply tsum_congr
  intro k
  rw [map_smul,decode_recordCoefficient]

theorem recordSolution_zero (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) :
    recordSolution t ht T hT 0 = recordCoefficient t ht T hT 0 := by
  have h : (∑' k, (0 : ℂ)^k • recordCoefficient t ht T hT k) =
      (0 : ℂ)^0 • recordCoefficient t ht T hT 0 :=
    tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])
  simpa only [recordSolution,pow_zero,one_smul] using h

/-- Positive time and spatial radii are common to every original bounded input. -/
theorem original_tensor_record_sum (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t), t < R ∧
      ∀ (a : EuclideanSpace ℂ Index) (X0 : Family), ‖a‖ ≤ A → SummableFamily R X0 →
        familyNorm R X0 ≤ M → ∃ hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k),
          Summable (fun k => ‖recordCoefficient t ht (tensorCoefficients a X0) hT k‖*s^k) ∧
          toFamily t (recordSolution t ht (tensorCoefficients a X0) hT 0) = X0 ∧
          AnalyticAt ℂ (recordSolution t ht (tensorCoefficients a X0) hT) 0 ∧
          ∀ tau : ℂ, ‖tau‖ ≤ s →
            HasSum (fun k => tau^k • recordCoefficient t ht (tensorCoefficients a X0) hT k)
              (recordSolution t ht (tensorCoefficients a X0) hT tau) ∧
            ∀ r, fiberEquiv r (toFamily t (recordSolution t ht (tensorCoefficients a X0) hT tau) r) =
              ∑' k, tau^k • fiberEquiv r (tensorCoefficients a X0 k r) := by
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
  refine ⟨hT,record_norm_series_summable _ s t hs ht hdouble hT,?_,
    recordSolution_analyticAt_zero _ s t hs ht hdouble hT,?_⟩
  · rw [recordSolution_zero,recordCoefficient_toFamily,tensorCoefficients_zero]
  · intro tau htau
    exact ⟨recordSolution_hasSum _ s t hs ht hdouble hT tau htau,
      recordSolution_decoder _ s t hs ht hdouble hT tau htau⟩

end ProjectiveTwistorEinsteinGerms.OriginalTensorRecordSum
