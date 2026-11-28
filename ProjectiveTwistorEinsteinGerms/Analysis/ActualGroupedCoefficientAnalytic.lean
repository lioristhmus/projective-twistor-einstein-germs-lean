module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedWeightedCoefficient
public import Mathlib.Analysis.Analytic.CPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGroupedCoefficientAnalytic

open FixedTangent Spinor OriginalOrderedTensorInputs
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace
open scoped BigOperators ENNReal

/-- Actual decoded coordinate,retaining the original inverse radius weight. -/
def fiberCoordinate (R : ℝ) (j : ℕ) : Record R →L[ℂ] Fiber j :=
  (weight R j : ℂ)⁻¹ • lp.evalCLM ℂ Fiber 1 j

theorem fiberCoordinate_decode (R : ℝ) (j : ℕ) (X : Record R) :
    (fiberEquiv j).symm (fiberCoordinate R j X) = toFamily R X j := rfl

theorem groupedCoefficient_direction_add {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (a b : EuclideanSpace ℂ Index) (V : ∀ i, GroupedInput (j i)) :
    groupedCoefficient j r (a+b) V = groupedCoefficient j r a V + groupedCoefficient j r b V := by
  simp [groupedCoefficient_apply,pairInput,add_smul,Finset.sum_add_distrib]

theorem groupedCoefficient_direction_smul {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (c : ℂ) (a : EuclideanSpace ℂ Index) (V : ∀ i, GroupedInput (j i)) :
    groupedCoefficient j r (c • a) V = c • groupedCoefficient j r a V := by
  simp [groupedCoefficient_apply,pairInput,smul_smul,Finset.smul_sum]

def fiberCoefficientML {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (a : EuclideanSpace ℂ Index) :
    MultilinearMap ℂ (fun i => Fiber (j i)) (Fiber (r+1)) :=
  ((fiberEquiv (r+1)).toLinearMap.compMultilinearMap (groupedCoefficient j (r+1) a)).compLinearMap
    (fun i => (fiberEquiv (j i)).symm.toLinearMap)

theorem fiberCoefficientML_apply {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (a : EuclideanSpace ℂ Index) (V : ∀ i, Fiber (j i)) :
    fiberCoefficientML j r a V = fiberEquiv (r+1)
      (groupedCoefficient j (r+1) a (fun i => (fiberEquiv (j i)).symm (V i))) := rfl

/-- Continuity is proved from the ORIGINAL independent-input estimate. -/
theorem fiberCoefficientML_bound {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (a : EuclideanSpace ℂ Index) (V : ∀ i, Fiber (j i)) :
    ‖fiberCoefficientML j r a V‖ ≤ (groupedBudget j r * ‖a‖) * ∏ i, ‖V i‖ := by
  rw [fiberCoefficientML_apply,fiber_norm]
  have h := grouped_full_input_bound j r hd hw a (fun i => (fiberEquiv (j i)).symm (V i))
  have he (i : Fin d) : groupedNorm (j i) ((fiberEquiv (j i)).symm (V i)) = ‖V i‖ := by
    rw [← fiber_norm,LinearEquiv.apply_symm_apply]
  simpa only [he] using h

def fiberCoefficient {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (a : EuclideanSpace ℂ Index) :
    ContinuousMultilinearMap ℂ (fun i => Fiber (j i)) (Fiber (r+1)) :=
  (fiberCoefficientML j r a).mkContinuous (groupedBudget j r * ‖a‖)
    (fiberCoefficientML_bound j r hd hw a)

theorem fiberCoefficient_apply {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (a : EuclideanSpace ℂ Index) (V : ∀ i, Fiber (j i)) :
    fiberCoefficient j r hd hw a V = fiberEquiv (r+1)
      (groupedCoefficient j (r+1) a (fun i => (fiberEquiv (j i)).symm (V i))) := rfl

def fiberCoefficientDirectionLinear {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) :
    EuclideanSpace ℂ Index →ₗ[ℂ] ContinuousMultilinearMap ℂ (fun i => Fiber (j i)) (Fiber (r+1)) where
  toFun := fiberCoefficient j r hd hw
  map_add' a b := by
    apply ContinuousMultilinearMap.ext
    intro V
    change fiberCoefficient j r hd hw (a+b) V =
      fiberCoefficient j r hd hw a V + fiberCoefficient j r hd hw b V
    rw [fiberCoefficient_apply,fiberCoefficient_apply,fiberCoefficient_apply,
      groupedCoefficient_direction_add,map_add]
  map_smul' c a := by
    apply ContinuousMultilinearMap.ext
    intro V
    change fiberCoefficient j r hd hw (c • a) V = c • fiberCoefficient j r hd hw a V
    rw [fiberCoefficient_apply,fiberCoefficient_apply,groupedCoefficient_direction_smul,map_smul]

/-- The tangent parameter is finite dimensional;its linear family of actual
continuous multilinear maps is therefore continuous,with no new hypothesis. -/
def fiberCoefficientDirection {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) :
    EuclideanSpace ℂ Index →L[ℂ] ContinuousMultilinearMap ℂ (fun i => Fiber (j i)) (Fiber (r+1)) :=
  (fiberCoefficientDirectionLinear j r hd hw).toContinuousLinearMap

def parameterCoordinates {d : ℕ} (R : ℝ) (j : Fin d → ℕ) :
    (Record R × EuclideanSpace ℂ Index) →L[ℂ] (EuclideanSpace ℂ Index × (∀ i, Fiber (j i))) :=
  (ContinuousLinearMap.snd ℂ _ _).prod
    (ContinuousLinearMap.pi (fun i => (fiberCoordinate R (j i)).comp (ContinuousLinearMap.fst ℂ _ _)))

/-- Joint complex analyticity of the SAME original finite coefficient,
on the actual Banach input and tangent parameter. -/
theorem actual_coefficient_analyticAt {d : ℕ} (j : Fin d → ℕ) (r : ℕ) (hd : 2 ≤ d)
    (hw : (∑ i, j i)+2*d=(r+1)+3) (R : ℝ) (p : Record R × EuclideanSpace ℂ Index) :
    AnalyticAt ℂ (fun q : Record R × EuclideanSpace ℂ Index =>
      fiberEquiv (r+1) (groupedCoefficient j (r+1) q.2 (fun i => toFamily R q.1 (j i)))) p := by
  have h := (fiberCoefficientDirection j r hd hw).analyticAt_uncurry_of_multilinear.comp
    ((parameterCoordinates R j).analyticAt p)
  convert h using 1
  funext q
  rfl

end ProjectiveTwistorEinsteinGerms.ActualGroupedCoefficientAnalytic
end
