module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalScaledJointAnalytic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalJointInputAnalytic

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open OriginalCoefficientOperatorNorms OriginalFiniteSeriesInputs OriginalJointRecordSeries
open OriginalScaledJointAnalytic
open scoped BigOperators NNReal

/-- The SAME joint record,direction,time scaling as an actual continuous linear map. -/
def parameterScaling (R A M S : ℝ) : NormedOperator (Parameter R) (Parameter R) :=
  (((M : ℂ) • (ContinuousLinearMap.fst ℂ (Record R) (EuclideanSpace ℂ Index)).comp
      (ContinuousLinearMap.fst ℂ (Record R × EuclideanSpace ℂ Index) ℂ)).prod
    (directionProjection R A)).prod (timeProjection R S)

theorem parameterScaling_apply (R A M S : ℝ) (p : Parameter R) :
    parameterScaling R A M S p = (((M : ℂ) • p.1.1,(A : ℂ) • p.1.2),(S : ℂ) • p.2) := rfl

theorem parameterScaling_inverse_apply (R A M S : ℝ) (hA : A ≠ 0) (hM : M ≠ 0) (hS : S ≠ 0)
    (p : Parameter R) :
    parameterScaling R A M S (parameterScaling R A⁻¹ M⁻¹ S⁻¹ p) = p := by
  simp only [parameterScaling_apply,Complex.ofReal_inv,smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hA),mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hM),
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hS),one_smul,Prod.mk.eta]

theorem positive_inverse_scale_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : ℝ) (hc : 0 < c) (v : F) : ‖((c⁻¹ : ℝ) : ℂ) • v‖ = ‖v‖/c := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),div_eq_mul_inv,mul_comm]

/-- Closed original input bounds become STRICT unit-ball bounds,including zero budgets. -/
theorem inverse_scaling_unit_ball (R A M S : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hS : 0 < S)
    (p : Parameter R) (hX : ‖p.1.1‖ ≤ M) (ha : ‖p.1.2‖ ≤ A) (hz : ‖p.2‖ < S) :
    ‖parameterScaling R (A+1)⁻¹ (M+1)⁻¹ S⁻¹ p‖ < 1 := by
  have hAp : 0 < A+1 := by linarith
  have hMp : 0 < M+1 := by linarith
  have hX' : ‖(((M+1)⁻¹ : ℝ) : ℂ) • p.1.1‖ < 1 := by
    rw [positive_inverse_scale_norm (M+1) hMp]
    exact (div_lt_one hMp).mpr (hX.trans_lt (lt_add_one M))
  have ha' : ‖(((A+1)⁻¹ : ℝ) : ℂ) • p.1.2‖ < 1 := by
    rw [positive_inverse_scale_norm (A+1) hAp]
    exact (div_lt_one hAp).mpr (ha.trans_lt (lt_add_one A))
  have hz' : ‖((S⁻¹ : ℝ) : ℂ) • p.2‖ < 1 := by
    rw [positive_inverse_scale_norm S hS]
    exact (div_lt_one hS).mpr hz
  rw [parameterScaling_apply,Prod.norm_mk,Prod.norm_mk]
  exact max_lt (max_lt hX' ha') hz'

/-- A common positive disk is selected BEFORE EVERY original bounded record/direction.
The infinite sum is the actual original map,with the original norm and decoder. -/
theorem bounded_original_jointSum_analytic (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ delta : ℝ≥0, 0 < delta ∧ (delta : ℝ) ≤ R ∧
      ∀ t : ℝ≥0, 0 < t → t < delta →
        ∀ p : Parameter R, ‖p.1.1‖ ≤ M → ‖p.1.2‖ ≤ A → ‖p.2‖ < (delta : ℝ) →
          AnalyticAt ℂ (jointSum R t) p := by
  have hAp : 0 < A+1 := by linarith
  have hMp : 0 < M+1 := by linarith
  obtain ⟨rho,hrho,hall⟩ := scaled_jointSum_common_analytic (A+1) (M+1) R hAp.le hMp.le hR
  let RR : ℝ≥0 := ⟨R,hR.le⟩
  let reserve : ℝ≥0 := min rho RR
  let delta : ℝ≥0 := reserve/4
  have hreserve : 0 < reserve := lt_min hrho (by exact_mod_cast hR)
  have hdelta : 0 < delta := div_pos hreserve (by norm_num)
  have hdreserve : delta ≤ reserve := div_le_self hreserve.le (by norm_num)
  have hdR : (delta : ℝ) ≤ R := by
    exact_mod_cast hdreserve.trans (min_le_right rho RR)
  have htwodelta : delta+delta < rho := by
    calc
      delta+delta = reserve/2 := by dsimp only [delta]; ring
      _ < reserve := half_lt_self hreserve
      _ ≤ rho := min_le_left rho RR
  refine ⟨delta,hdelta,hdR,?_⟩
  intro t _ht htd p hX ha hz
  have hdreal : 0 < (delta : ℝ) := by exact_mod_cast hdelta
  have hinside : delta+t < rho := by
    simpa only [add_comm] using! (add_lt_add_left htd delta).trans htwodelta
  let inverse := parameterScaling R (A+1)⁻¹ (M+1)⁻¹ (delta : ℝ)⁻¹
  have hinverse : ‖inverse p‖ < 1 := inverse_scaling_unit_ball R A M delta hA hM hdreal p hX ha hz
  have hscaled := hall delta t hinside (inverse p) hinverse
  have hscaled' : AnalyticAt ℂ
      (fun q : Parameter R => jointSum R t (parameterScaling R (A+1) (M+1) delta q)) (inverse p) := by
    simpa only [parameterScaling_apply] using hscaled
  have hcomp := hscaled'.comp (inverse.analyticAt p)
  convert hcomp using 1
  funext q
  change jointSum R t q = jointSum R t
    (parameterScaling R (A+1) (M+1) delta (parameterScaling R (A+1)⁻¹ (M+1)⁻¹ (delta : ℝ)⁻¹ q))
  rw [parameterScaling_inverse_apply R (A+1) (M+1) delta hAp.ne' hMp.ne' hdreal.ne']

end ProjectiveTwistorEinsteinGerms.OriginalJointInputAnalytic
