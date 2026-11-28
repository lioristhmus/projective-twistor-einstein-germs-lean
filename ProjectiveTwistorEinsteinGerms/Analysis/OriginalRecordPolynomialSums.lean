module

public import ProjectiveTwistorEinsteinGerms.Analysis.AbsolutePolynomialPowerSeries
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFormalGenerator

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalRecordPolynomialSums

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedSpencerLinear
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open ActualOriginalFormalEvaluation ActualOriginalFormalGenerator
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow OriginalTensorRecordSum AbsolutePolynomialPowerSeries
open scoped BigOperators

def variableOrder : RecordVariable → ℕ
  | .inl _ => 0
  | .inr ⟨r,_q⟩ => r

def variableRead : (x : RecordVariable) → GroupedInput (variableOrder x) →ₗ[ℂ] ℂ
  | .inl _ => (LinearMap.proj scalarZero).comp (LinearMap.snd ℂ _ _)
  | .inr ⟨r,c,q⟩ => if c != 0 then minusRead r (q.2,q.1) else plusRead r q

theorem variableRead_assignment (F : Family) (x : RecordVariable) :
    variableRead x (F (variableOrder x)) = recordAssignment (freeFields F) (scalarField F) x := by
  rcases x with u | ⟨r,c,q⟩
  · rfl
  · change (if c != 0 then minusRead r (q.2,q.1) else plusRead r q) (F r) =
      if c != 0 then mixedComponent ℂ r (r+4) q.2 q.1 (F r).1.2
        else mixedComponent ℂ (r+4) r q.1 q.2 (F r).1.1
    split_ifs <;> rfl

def variableFiberRead (x : RecordVariable) : Fiber (variableOrder x) →L[ℂ] ℂ :=
  ((variableRead x).comp (fiberEquiv (variableOrder x)).symm.toLinearMap).toContinuousLinearMap

def variableObservation (t : ℝ) (x : RecordVariable) : Record t →L[ℂ] ℂ :=
  (variableFiberRead x).comp (decodeFiber t (variableOrder x))

theorem variableObservation_toFamily (t : ℝ) (x : RecordVariable) (X : Record t) :
    variableObservation t x X = recordAssignment (freeFields (toFamily t X)) (scalarField (toFamily t X)) x := by
  change variableRead x ((fiberEquiv (variableOrder x)).symm (decodeFiber t (variableOrder x) X)) = _
  rw [decodeFiber_toFamily,LinearEquiv.symm_apply_apply,variableRead_assignment]

theorem variableObservation_coefficient (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (x : RecordVariable) (k : ℕ) :
    variableObservation t x (recordCoefficient t ht T hT k) =
      recordAssignment (freeFields (T k)) (scalarField (T k)) x := by
  rw [variableObservation_toFamily,recordCoefficient_toFamily]

theorem variable_absHasSum (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) (z : ℂ) (hz : ‖z‖ ≤ s) (x : RecordVariable) :
    AbsHasSum (recordSeries T x) z
      (recordAssignment (freeFields (toFamily t (recordSolution t ht T hT z)))
        (scalarField (toFamily t (recordSolution t ht T hT z))) x) := by
  let L := variableObservation t x
  have hb := record_norm_series_summable T s t hs ht h hT
  have hterm : ∀ k, ‖z^k • recordCoefficient t ht T hT k‖ ≤ ‖recordCoefficient t ht T hT k‖*s^k := by
    intro k
    calc
      _ = ‖recordCoefficient t ht T hT k‖*‖z‖^k := by rw [norm_smul,norm_pow,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)
  have hbound : ∀ k, ‖z^k*PowerSeries.coeff k (recordSeries T x)‖ ≤
      ‖L‖*(‖recordCoefficient t ht T hT k‖*s^k) := by
    intro k
    rw [coeff_recordSeries]
    have he : L (z^k • recordCoefficient t ht T hT k) =
        z^k*recordAssignment (freeFields (T k)) (scalarField (T k)) x := by
      dsimp only [L]
      rw [map_smul,variableObservation_coefficient,smul_eq_mul]
    rw [← he]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hterm k) (norm_nonneg L))
  refine ⟨Summable.of_nonneg_of_le (fun k => norm_nonneg _) hbound (hb.mul_left ‖L‖),?_⟩
  have hm := L.hasSum (recordSolution_hasSum T s t hs ht h hT z hz)
  dsimp only [L] at hm
  simpa only [map_smul,smul_eq_mul,variableObservation_toFamily,recordCoefficient_toFamily,
    coeff_recordSeries] using hm

/-- Every ORIGINAL polynomial evaluates on the actual Record sum at the SAME time. -/
theorem actual_polynomial_absHasSum (T : ℕ → Family) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (T u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (T k)) (z : ℂ) (hz : ‖z‖ ≤ s) (P : RecordPolynomial) :
    AbsHasSum (formalRecordEvaluation T P) z
      (recordEvaluation (freeFields (toFamily t (recordSolution t ht T hT z)))
        (scalarField (toFamily t (recordSolution t ht T hT z))) P) :=
  polynomial_absHasSum (recordSeries T)
    (recordAssignment (freeFields (toFamily t (recordSolution t ht T hT z)))
      (scalarField (toFamily t (recordSolution t ht T hT z)))) z
    (fun x => variable_absHasSum T s t hs ht h hT z hz x) P

end ProjectiveTwistorEinsteinGerms.OriginalRecordPolynomialSums
