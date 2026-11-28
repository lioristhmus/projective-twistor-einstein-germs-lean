module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFiniteSeriesRecurrence
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalJointRecordSeries
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalJointTermFiniteSeries

open FixedTangent Spinor NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace
open ActualOriginalFormalFlow OriginalCoefficientOperatorNorms
open FiniteSeriesNormCalculus DirectionalFiniteSeriesNorm OriginalFiniteSeriesInputs
open OriginalFiniteSeriesRecurrence OriginalJointRecordSeries
open scoped BigOperators ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem hasBound_const (c : F) : HasBound (𝕜 := ℂ) (fun _ : E => c) ‖c‖ := by
  refine ⟨constFormalMultilinearSeries ℂ E c,1,⟨hasFPowerSeriesOnBall_const,?_⟩,?_⟩
  · intro n hn
    exact constFormalMultilinearSeries_apply_of_nonzero (by omega)
  · rw [tsum_eq_single 0 (fun n hn => by
      rw [constFormalMultilinearSeries_apply_of_nonzero hn,norm_zero])]
    rw [constFormalMultilinearSeries_apply_zero,ContinuousMultilinearMap.uncurry0_norm]

def scalarOneSlot (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    NormedOperator ℂ (ContinuousMultilinearMap ℂ (fun _ : Fin 1 => F) F) :=
  (continuousMultilinearCurryFin1 ℂ F F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.lsmul ℂ ℂ)

theorem scalarOneSlot_apply (a : ℂ) (v : Fin 1 → F) : scalarOneSlot F a v = a • v 0 := rfl

theorem scalarOneSlot_norm_le_one : ‖scalarOneSlot F‖ ≤ 1 := by
  refine (scalarOneSlot F).opNorm_le_bound zero_le_one ?_
  intro a
  change ‖(continuousMultilinearCurryFin1 ℂ F F).symm
    (ContinuousLinearMap.lsmul ℂ ℂ a)‖ ≤ 1*‖a‖
  rw [(continuousMultilinearCurryFin1 ℂ F F).symm.norm_map,one_mul]
  exact ContinuousLinearMap.opNorm_lsmul_apply_le a

theorem hasBound_variable_smul (a : E → ℂ) (f : E → F) (A B : ℝ)
    (ha : HasBound (𝕜 := ℂ) a A) (hf : HasBound (𝕜 := ℂ) f B) :
    HasBound (𝕜 := ℂ) (fun x => a x • f x) (A*B) := by
  have h := hasBound_directional_of_norm_le (scalarOneSlot F) a
    (fun _ : Fin 1 => f) A (fun _ : Fin 1 => B) 1
    (scalarOneSlot_norm_le_one (F := F)) ha (fun _ => hf)
  simpa only [scalarOneSlot_apply,Fin.prod_univ_one,one_mul] using! h

theorem hasBound_power (a : E → ℂ) (S : ℝ) (ha : HasBound (𝕜 := ℂ) a S) (k : ℕ) :
    HasBound (𝕜 := ℂ) (fun x => a x^k) (S^k) := by
  induction k with
  | zero => simpa only [pow_zero,norm_one] using (hasBound_const (E := E) (1 : ℂ))
  | succ k ih =>
    simpa only [smul_eq_mul,pow_succ'] using hasBound_variable_smul a (fun x => a x^k) S (S^k) ha ih

theorem record_injection_norm_le_one (t : ℝ) (r : ℕ) :
    ‖(lp.singleContinuousLinearMap ℂ Fiber 1 r : Fiber r →L[ℂ] Record t)‖ ≤ 1 := by
  refine (lp.singleContinuousLinearMap ℂ Fiber 1 r).opNorm_le_bound zero_le_one ?_
  intro V
  rw [lp.singleContinuousLinearMap_apply,lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞)),one_mul]

/-- True finite Taylor witnesses for the SAME actual scaled time/rank term,with exact weight cancellation. -/
theorem scaled_jointTerm_hasBound (R A M S t : ℝ) (hR : 0 < R) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (ht : 0 ≤ t) (u : ℕ × ℕ) :
    HasBound (𝕜 := ℂ) (fun p : Parameter R =>
      jointTerm R t u (((M : ℂ) • p.1.1,(A : ℂ) • p.1.2),(S : ℂ) • p.2))
      (scalarCoefficients A M R u.1 u.2*S^u.1*t^u.2) := by
  have hc := tensor_coefficient_hasBound R A M hR hA hM u.1 u.2
  have hp := hasBound_power (fun p : Parameter R => (S : ℂ) • p.2) S (time_hasBound R S hS) u.1
  have hv := hasBound_variable_smul (fun p : Parameter R => ((S : ℂ) • p.2)^u.1)
    (fun p => fiberEquiv u.2 (tensorCoefficients ((A : ℂ) • p.1.2)
      (toFamily R ((M : ℂ) • p.1.1)) u.1 u.2))
    (S^u.1) (u.2.factorial*scalarCoefficients A M R u.1 u.2) hp hc
  have hw := hasBound_smul hv (weight t u.2 : ℂ)
  have h := hasBound_nonexpansive hw
    (lp.singleContinuousLinearMap ℂ Fiber 1 u.2 : Fiber u.2 →L[ℂ] Record t)
    (record_injection_norm_le_one t u.2)
  have hb : ‖(weight t u.2 : ℂ)‖*(S^u.1*((u.2.factorial : ℝ)*scalarCoefficients A M R u.1 u.2)) =
      scalarCoefficients A M R u.1 u.2*S^u.1*t^u.2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg t ht u.2),weight]
    have hf : (u.2.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero u.2
    field_simp [hf]
  simpa only [jointTerm,lp.singleContinuousLinearMap_apply,hb] using! h

end ProjectiveTwistorEinsteinGerms.OriginalJointTermFiniteSeries
