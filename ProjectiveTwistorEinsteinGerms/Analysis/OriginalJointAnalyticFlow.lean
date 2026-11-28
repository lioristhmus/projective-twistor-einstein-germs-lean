module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointInputAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalRadiusLossBanachFlow

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalJointAnalyticFlow

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualOriginalFormalFlow ActualOriginalTimeCoefficients
open ActualOriginalHorizontalField ActualOriginalFieldUniformTail ActualRecordNonlinearMajorantSum
open OriginalTensorNormalMajorants OriginalTensorRecordSum OriginalJointRecordSeries
open OriginalRadiusLossBanachFlow OriginalFiniteSeriesInputs OriginalJointInputAnalytic
open scoped BigOperators NNReal Topology

theorem jointSum_norm_bound (R t : ℝ) (p : Parameter R) (b : ℕ × ℕ → ℝ) (hb : Summable b)
    (hbound : ∀ v, ‖jointTerm R t v p‖ ≤ b v) : ‖jointSum R t p‖ ≤ ∑' v, b v := by
  have hs : Summable (fun v => ‖jointTerm R t v p‖) :=
    Summable.of_nonneg_of_le (fun v => norm_nonneg _) hbound hb
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hbound hb)

/-- Transport the established initialized equation using local function equality. -/
theorem jointSum_radius_loss_hasDerivAt (R s t u : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hut : u < t) (X : Record R) (a : EuclideanSpace ℂ Index)
    (hd : Summable (fun v : ℕ × ℕ =>
      normalized v.2 (tensorCoefficients a (toFamily R X) v.1 v.2)*s^v.1*t^v.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a (toFamily R X) k))
    (z : ℂ) (hz : ‖z‖ < s) (htheta : theta groupedB u ‖jointSum R t ((X,a),z)‖ < 1) :
    HasDerivAt (fun w => restriction u t hu ht hut.le (jointSum R t ((X,a),w)))
      (horizontalRecord u t hu ht hut (jointSum R t ((X,a),z)) a) z := by
  have he (w : ℂ) (hw : ‖w‖ ≤ s) : jointSum R t ((X,a),w) =
      recordSolution t ht (tensorCoefficients a (toFamily R X)) hT w :=
    jointSum_eq_recordSolution R t ht ((X,a),w) hT
      (joint_terms_summable R s t hs.le ht.le ((X,a),w) hw hd)
  have hthetaRecord : theta groupedB u
      ‖recordSolution t ht (tensorCoefficients a (toFamily R X)) hT z‖ < 1 := by
    rw [← he z hz.le]
    exact htheta
  have hderiv := actual_radius_loss_hasDerivAt a (toFamily R X) s t u hs ht hu hut hd hT z hz hthetaRecord
  have hfield : horizontalRecord u t hu ht hut
      (recordSolution t ht (tensorCoefficients a (toFamily R X)) hT z) a =
      horizontalRecord u t hu ht hut (jointSum R t ((X,a),z)) a :=
    congrArg (fun Y : Record t => horizontalRecord u t hu ht hut Y a) (he z hz.le).symm
  have hnear : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ < s :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  have hlocal : (fun w => restriction u t hu ht hut.le (jointSum R t ((X,a),w))) =ᶠ[𝓝 z]
      (fun w => restriction u t hu ht hut.le
        (recordSolution t ht (tensorCoefficients a (toFamily R X)) hT w)) := by
    filter_upwards [hnear] with w hw
    exact congrArg (restriction u t hu ht hut.le) (he w hw.le)
  exact (hderiv.congr_of_eventuallyEq hlocal).congr_deriv hfield

/-- ONE common positive domain for actual initial data,joint analyticity,and the ORIGINAL
radius-loss field equation. The derivative radius u is strictly smaller than t. -/
theorem original_common_joint_analytic_radius_loss_flow (A M R : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t u : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hut : u < t), t < R ∧
      ∀ (X : Record R) (a : EuclideanSpace ℂ Index), ‖X‖ ≤ M → ‖a‖ ≤ A →
        toFamily u (restriction u t hu ht hut.le (jointSum R t ((X,a),0))) = toFamily R X ∧
        ∀ z : ℂ, ‖z‖ < s →
          AnalyticAt ℂ (jointSum R t) ((X,a),z) ∧
          theta groupedB u ‖jointSum R t ((X,a),z)‖ < 1 ∧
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
  have hsreserve : s < reserve := div_lt_self hreserve (by norm_num)
  have htreserve : t < reserve := div_lt_self hreserve (by norm_num)
  have hsdelta : s < delta := hsreserve.trans_le (min_le_left delta rho)
  have htdelta : t < delta := htreserve.trans_le (min_le_left delta rho)
  have hst : s+t < rho := by
    calc
      s+t = reserve/2 := by dsimp only [s,t]; ring
      _ < reserve := half_lt_self hreserve
      _ ≤ rho := min_le_right delta rho
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have htOriginal : (t : ℝ) < R := (show (t : ℝ) < (delta : ℝ) by exact_mod_cast htdelta).trans_le hdeltaR
  obtain ⟨b,hb,hinput⟩ := hnormal s t hst
  obtain ⟨u,hu,hut,hTheta⟩ := common_output_radius (t : ℝ) (∑' v, b v) htR
  refine ⟨s,t,u,hsR,htR,hu,hut,htOriginal,?_⟩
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
  refine ⟨?_,?_⟩
  · rw [he 0 (by simp),restriction_toFamily,recordSolution_zero,
      recordCoefficient_toFamily,tensorCoefficients_zero]
  · intro z hz
    have hzdelta : ‖z‖ < (delta : ℝ) := hz.trans (by exact_mod_cast hsdelta)
    have htheta : theta groupedB u ‖jointSum R t ((X,a),z)‖ < 1 :=
      (theta_mono_mass u _ _ (jointSum_norm_bound R t ((X,a),z) b hb (hbound z hz.le))).trans_lt hTheta
    refine ⟨hjoint t ht htdelta ((X,a),z) hX ha hzdelta,htheta,?_⟩
    exact jointSum_radius_loss_hasDerivAt R s t u hsR htR hu hut X a hd hT z hz htheta

end ProjectiveTwistorEinsteinGerms.OriginalJointAnalyticFlow
