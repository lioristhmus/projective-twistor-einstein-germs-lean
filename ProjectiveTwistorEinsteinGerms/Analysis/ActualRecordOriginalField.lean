module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedAnalyticRecordSpace
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedPaperExpansion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualRecordOriginalField

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalRecordPolynomialIdentities
open OrderedSpencerLinear
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds NormalizedQGroupedPaperExpansion
open ActualGroupedAnalyticRecordSpace
open scoped BigOperators

def freeFields (F : Family) : FreeLists ℂ := fun j => (F j).1

def scalarField (F : Family) : ℂ := (F 0).2 scalarZero

/-- Every actual grouped family is EXACTLY an original U/Lambda family.
The scalar at positive orders is absent,not independently chosen or frozen. -/
theorem originalGrouped_family (F : Family) (j : ℕ) :
    originalGrouped (freeFields F) (scalarField F) j = F j := by
  apply Prod.ext
  · rfl
  · funext k
    change scalarField F = (F j).2 k
    by_cases hj : j = 0
    · subst j
      have hk : k = scalarZero := by
        apply Fin.ext
        change k.val = 0
        have hb : k.val < 1 := by simp
        omega
      rw [hk]
      rfl
    · have hk : k.val < 0 := by simpa only [ScalarIndex,ite_eq_right hj] using k.isLt
      exact False.elim (Nat.not_lt_zero _ hk)

def familyEquivOriginal : Family ≃ (FreeLists ℂ × ℂ) where
  toFun F := (freeFields F,scalarField F)
  invFun p := originalGrouped p.1 p.2
  left_inv F := funext (originalGrouped_family F)
  right_inv p := by rcases p with ⟨U,Λ⟩; rfl

/-- The EXISTING original QPoint field on the decoded analytic record.
This definition is independent of any analytic-series identification. -/
def originalField (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) : Family :=
  fun r => originalPointValue r (freeFields (toFamily R X)) (scalarField (toFamily R X)) a

/-- Every component has the already constructed finite original grouped
expansion on the SAME physical analytic input family. -/
theorem originalField_finite_expansion (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) (r : ℕ) :
    (∑ v ∈ paperSupport r, groupedCoefficient (fun i : Fin v.length => v.get i) r a
      (fun i => toFamily R X (v.get i))) = originalField R X a r := by
  simpa only [originalGrouped_family,originalField] using
    actual_grouped_expansion r (freeFields (toFamily R X)) (scalarField (toFamily R X)) a

theorem originalField_positive_component (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (k : Coordinates (r + 4) r) :
    mixedComponent ℂ (r + 4) r k.1 k.2 (originalField R X a r).1.1 =
      recordEvaluation (freeFields (toFamily R X)) (scalarField (toFamily R X))
        (OriginalRecordPointHorizontal.QPoint (fun h => a h) r (0,k)) :=
  originalPointValue_positive_component r _ _ a k

theorem originalField_negative_component (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index)
    (r : ℕ) (k : Coordinates r (r + 4)) :
    mixedComponent ℂ r (r + 4) k.1 k.2 (originalField R X a r).1.2 =
      recordEvaluation (freeFields (toFamily R X)) (scalarField (toFamily R X))
        (OriginalRecordPointHorizontal.QPoint (fun h => a h) r (1,(k.2,k.1))) :=
  originalPointValue_negative_component r _ _ a k

theorem originalField_scalar_zero (R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) (r : ℕ) :
    (originalField R X a r).2 = 0 := rfl

end ProjectiveTwistorEinsteinGerms.ActualRecordOriginalField
end
