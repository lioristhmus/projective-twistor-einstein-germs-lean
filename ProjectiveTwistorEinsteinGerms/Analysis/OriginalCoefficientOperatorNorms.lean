module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalTimeCoefficientInputAnalytic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCoefficientOperatorNorms

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualGroupedCoefficientAnalytic
open ActualOriginalLeadingFamily OriginalTimeCoefficientInputAnalytic
open scoped BigOperators

/-- Select normed parents before instantiating a continuous operator type. -/
abbrev NormedOperator (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] := U →L[ℂ] V

/-- The actual original initial-record projection,with its exact inverse radius/factorial weight. -/
theorem initial_coordinate_norm_le (R : ℝ) (hR : 0 < R) (r : ℕ) :
    ‖fiberCoordinate R r‖ ≤ (weight R r)⁻¹ := by
  refine (fiberCoordinate R r).opNorm_le_bound (inv_nonneg.mpr (weight_pos R hR r).le) ?_
  intro X
  change ‖(weight R r : ℂ)⁻¹ • X r‖ ≤ (weight R r)⁻¹*‖X‖
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_pos R hR r).le]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) X r)
    (inv_nonneg.mpr (weight_pos R hR r).le)

theorem initial_coordinate_norm_le_factorial (R : ℝ) (hR : 0 < R) (r : ℕ) :
    ‖fiberCoordinate R r‖ ≤ (r.factorial : ℝ)/R^r := by
  calc
    _ ≤ (weight R r)⁻¹ := initial_coordinate_norm_le R hR r
    _ = _ := by rw [weight,inv_div]

theorem leading_fiber_norm_le (r : ℕ) (a : EuclideanSpace ℂ Index) :
    ‖leadingFiber r a‖ ≤ ‖a‖ := by
  refine (leadingFiber r a).opNorm_le_bound (norm_nonneg a) ?_
  intro V
  change ‖fiberEquiv r (leadingAt a r ((fiberEquiv (r+1)).symm V))‖ ≤ ‖a‖*‖V‖
  rw [fiber_norm]
  calc
    _ ≤ ‖a‖*groupedNorm (r+1) ((fiberEquiv (r+1)).symm V) := leadingAt_norm_le a r _
    _ = _ := by rw [← fiber_norm,LinearEquiv.apply_symm_apply]

def normedLeadingDirection (r : ℕ) : NormedOperator (EuclideanSpace ℂ Index)
    (NormedOperator (Fiber (r+1)) (Fiber r)) :=
  (leadingFiberDirectionLinear r).mkContinuous 1 (fun a => by
    simpa only [one_mul] using! leading_fiber_norm_le r a)

theorem normedLeadingDirection_apply (r : ℕ) (a : EuclideanSpace ℂ Index) (V : Fiber (r+1)) :
    normedLeadingDirection r a V = leadingFiberDirection r a V := rfl

/-- Sharp coefficient ONE for the SAME original finite leading operator. -/
theorem leading_direction_norm_le_one (r : ℕ) : ‖normedLeadingDirection r‖ ≤ 1 := by
  refine (normedLeadingDirection r).opNorm_le_bound (by norm_num : (0 : ℝ) ≤ 1) ?_
  intro a
  change ‖leadingFiber r a‖ ≤ 1*‖a‖
  simpa only [one_mul] using! leading_fiber_norm_le r a

theorem original_coefficient_norm_le {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (a : EuclideanSpace ℂ Index) :
    ‖fiberCoefficient j r hd hw a‖ ≤ groupedBudget j r*‖a‖ := by
  exact (fiberCoefficientML j r a).mkContinuous_norm_le
    (mul_nonneg (groupedBudget_nonneg j r) (norm_nonneg a))
    (fiberCoefficientML_bound j r hd hw a)

def normedOriginalCoefficientDirection {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) : NormedOperator (EuclideanSpace ℂ Index)
      (ContinuousMultilinearMap ℂ (fun i => Fiber (j i)) (Fiber (r+1))) :=
  (fiberCoefficientDirectionLinear j r hd hw).mkContinuous (groupedBudget j r)
    (fun a => by
      simpa only [fiberCoefficientDirectionLinear] using! original_coefficient_norm_le j r hd hw a)

theorem normedOriginalCoefficientDirection_apply {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (a : EuclideanSpace ℂ Index) (V : ∀ i, Fiber (j i)) :
    normedOriginalCoefficientDirection j r hd hw a V = fiberCoefficientDirection j r hd hw a V := rfl

/-- The accepted original grouped budget is preserved as a DIRECTION operator norm. -/
theorem original_coefficient_direction_norm_le {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) :
    ‖normedOriginalCoefficientDirection j r hd hw‖ ≤ groupedBudget j r := by
  refine (normedOriginalCoefficientDirection j r hd hw).opNorm_le_bound (groupedBudget_nonneg j r) ?_
  intro a
  change ‖fiberCoefficient j r hd hw a‖ ≤ groupedBudget j r*‖a‖
  exact original_coefficient_norm_le j r hd hw a

end ProjectiveTwistorEinsteinGerms.OriginalCoefficientOperatorNorms
