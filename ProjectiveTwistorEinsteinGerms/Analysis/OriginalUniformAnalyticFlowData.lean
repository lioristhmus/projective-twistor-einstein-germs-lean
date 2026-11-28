module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointAnalyticFlow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalUniformAnalyticFlowData

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualOriginalFormalFlow ActualOriginalTimeCoefficients
open ActualOriginalHorizontalField ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open OriginalTensorNormalMajorants OriginalTensorRecordSum OriginalJointRecordSeries
open OriginalRadiusLossBanachFlow OriginalFiniteSeriesInputs OriginalJointInputAnalytic OriginalJointAnalyticFlow
open scoped BigOperators NNReal

/-- Actual uniform output bounds and equations are selected BEFORE all inputs.
The same scalar majorant is retained;C is only an upper bound on the original Record norm. -/
theorem uniform_original_flow_data (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t C : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t), t < R ∧ 0 ≤ C ∧
      ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
        toFamily t (jointSum R t ((X,a),0)) = toFamily R X ∧
        (∀ z : ℂ, ‖z‖ ≤ s → ‖jointSum R t ((X,a),z)‖ ≤ C) ∧
        (∀ z : ℂ, ‖z‖ < s → AnalyticAt ℂ (jointSum R t) ((X,a),z)) ∧
        ∀ (u : ℝ) (hu : 0 < u) (hut : u < t) (z : ℂ), ‖z‖ < s →
          theta groupedB u ‖jointSum R t ((X,a),z)‖ < 1 →
          HasDerivAt (fun w => restriction u t hu ht hut.le (jointSum R t ((X,a),w)))
            (horizontalRecord u t hu ht hut (jointSum R t ((X,a),z)) a) z := by
  obtain ⟨delta,hdelta,hdeltaR,hjoint⟩ := bounded_original_jointSum_analytic A M R hA hM hR
  obtain ⟨rho,hrho,_hrhoR,hnormal⟩ := uniform_original_tensor_normal_majorants A M R hA hM hR
  let reserve : ℝ≥0 := min delta rho
  let s : ℝ≥0 := reserve/4
  let t : ℝ≥0 := reserve/4
  have hreserve : 0 < reserve := lt_min hdelta hrho
  have hs : 0 < s := div_pos hreserve (by norm_num)
  have ht : 0 < t := div_pos hreserve (by norm_num)
  have hsdelta : s < delta := (div_lt_self hreserve (by norm_num)).trans_le (min_le_left delta rho)
  have htdelta : t < delta := (div_lt_self hreserve (by norm_num)).trans_le (min_le_left delta rho)
  have hst : s+t < rho := by
    calc
      s+t = reserve/2 := by dsimp only [s,t]; ring
      _ < reserve := half_lt_self hreserve
      _ ≤ rho := min_le_right delta rho
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have htOriginal : (t : ℝ) < R := (show (t : ℝ) < (delta : ℝ) by exact_mod_cast htdelta).trans_le hdeltaR
  obtain ⟨b,hb,hinput⟩ := hnormal s t hst
  let C : ℝ := max 0 (∑' v, b v)
  refine ⟨s,t,C,hsR,htR,htOriginal,le_max_left _ _,?_⟩
  intro X a hX ha
  have hmass : familyNorm R (toFamily R X) ≤ M := by
    rw [← norm_eq_original R hR X]
    exact hX
  obtain ⟨hd,hpoint⟩ := hinput a (toFamily R X) ha (toFamily_summable R hR X) hmass
  have hT := spatial_summability_from_double (tensorCoefficients a (toFamily R X)) s t hsR htR hd
  have he (w : ℂ) (hw : ‖w‖ ≤ (s : ℝ)) : jointSum R t ((X,a),w) =
      recordSolution t htR (tensorCoefficients a (toFamily R X)) hT w :=
    jointSum_eq_recordSolution R t htR ((X,a),w) hT
      (joint_terms_summable R s t hsR.le htR.le ((X,a),w) hw hd)
  have hbound (w : ℂ) (hw : ‖w‖ ≤ (s : ℝ)) (v : ℕ × ℕ) :
      ‖jointTerm R t v ((X,a),w)‖ ≤ b v := by
    rw [jointTerm_norm R t htR.le]
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos htR] using!
      hpoint w (t : ℂ) hw (by simp) v.1 v.2
  refine ⟨?_,?_,?_,?_⟩
  · rw [he 0 (by simp),recordSolution_zero,recordCoefficient_toFamily,tensorCoefficients_zero]
  · intro z hz
    exact (jointSum_norm_bound R t ((X,a),z) b hb (hbound z hz)).trans (le_max_right _ _)
  · intro z hz
    exact hjoint t ht htdelta ((X,a),z) hX ha (hz.trans (by exact_mod_cast hsdelta))
  · intro u hu hut z hz hTheta
    exact jointSum_radius_loss_hasDerivAt R s t u hsR htR hu hut X a hd hT z hz hTheta

end ProjectiveTwistorEinsteinGerms.OriginalUniformAnalyticFlowData
