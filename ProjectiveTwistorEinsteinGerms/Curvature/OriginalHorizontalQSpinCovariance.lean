module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOuterPointSpinInsertion
public import ProjectiveTwistorEinsteinGerms.Spinor.SpinPointInsertionCovariance

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalQSpinCovariance

open FixedTangent PlaneWaves Spinor FullSpinGroup TensorCurvature HighestCurvature FiniteCurvature
open OriginalRecordHorizontal OriginalRecordPointHorizontal OriginalRecordPolynomialIdentities
open SameMetricRealPrefixSpinCandidate OriginalComplexSpinCandidate OriginalOuterPointSpinInsertion
open FiniteSpinAllJetProjection SpinPointInsertionCovariance
open scoped BigOperators

theorem prePoint_candidate_active (g : Spin) (a : Point) (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    prePoint (vectorAction g a) r (candidateJet (freeAction g U) Λ (r+1)) =
      jetPullback g⁻¹ r (prePoint a r (candidateJet U Λ (r+1))) := by
  have h := prePoint_active g a r (candidateFamily U Λ (r+1))
  rw [← candidateFamily_active g U Λ (r+1)] at h
  simpa only [candidateFamily,components_tensor] using h

/-- The original horizontal free readout:Lambda's derivative is ZERO,so no scalarJet is subtracted. -/
def horizontalValue (a : Point) (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    FreePlus ℂ r × FreeMinus ℂ r :=
  (plusInput (prePoint a r (candidateJet U Λ (r+1))),
    minusInput (prePoint a r (candidateJet U Λ (r+1))))

theorem horizontalValue_active (g : Spin) (a : Point) (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    horizontalValue (vectorAction g a) (freeAction g U) Λ r =
      (FiniteSpinCovariantAction.active g (r+4) r (horizontalValue a U Λ r).1,
        FiniteSpinCovariantAction.active g r (r+4) (horizontalValue a U Λ r).2) := by
  unfold horizontalValue
  rw [prePoint_candidate_active,plusInput_pullback,minusInput_pullback]
  rfl

theorem coefficient_prePoint (a : Point) (r : ℕ) (J : Jet (r+1)) (row : Row r) :
    coefficientMap r (prePoint a r J) row =
      ∑ i : Index, a i * coefficientMap r (fun v => J (Fin.cons i v)) row := by
  have hJ : prePoint a r J = ∑ i : Index, a i • (fun v => J (Fin.cons i v)) := by
    funext v b c d e
    simp only [prePoint,Finset.sum_apply,Pi.smul_apply]
  rw [hJ,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

/-- Exact EXISTING HPoint generator evaluation,including the ORIGINAL coefficientMap row. -/
theorem HPoint_originalRecord_evaluation (a : Point) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (q : ProjectionRow r) :
    recordEvaluation U Λ (HPoint a (originalRecordVariable r q)) =
      coefficientMap r (prePoint a r (candidateJet U Λ (r+1)))
        (.inr (.inr (.inr (.inr q)))) := by
  have he (i : Index) : evaluatePolynomialJet U Λ
      (fun v => polynomialCandidate (r+1) (Fin.cons i v)) =
        fun v => candidateJet U Λ (r+1) (Fin.cons i v) := by
    funext v b c d e
    exact congrArg (fun J : Jet (r+1) => J (Fin.cons i v) b c d e)
      (evaluate_polynomialCandidate U Λ (r+1))
  have hH : HPoint a (originalRecordVariable r q) =
      ∑ i : Index, a i • HRecord i (originalRecordVariable r q) := by
    simp only [HPoint,_root_.sum_apply,Derivation.smul_apply]
  rw [hH,map_sum,coefficient_prePoint]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [map_smul,HRecord_originalRecordVariable,evaluate_coefficientMapPolynomial,he]
  rfl

theorem horizontalValue_plus_component (a : Point) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (k : Fin ((r+4)+1) × Fin (r+1)) :
    mixedComponent ℂ (r+4) r k.1 k.2 (horizontalValue a U Λ r).1 =
      recordEvaluation U Λ (HPoint a (originalRecordVariable r (0,k))) := by
  rw [HPoint_originalRecord_evaluation,coefficientMap_projection_plus]
  rfl

theorem horizontalValue_minus_component (a : Point) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (k : Fin ((r+4)+1) × Fin (r+1)) :
    mixedComponent ℂ r (r+4) k.2 k.1 (horizontalValue a U Λ r).2 =
      recordEvaluation U Λ (HPoint a (originalRecordVariable r (1,k))) := by
  rw [HPoint_originalRecord_evaluation,coefficientMap_projection_minus]
  rfl

def leadingValue (a : Point) (U : FreeLists ℂ) (r : ℕ) : FreePlus ℂ r × FreeMinus ℂ r :=
  (insertPlusPoint a r (U (r+1)).1,insertMinusPoint a r (U (r+1)).2)

theorem leadingValue_active (g : Spin) (a : Point) (U : FreeLists ℂ) (r : ℕ) :
    leadingValue (vectorAction g a) (freeAction g U) r =
      (FiniteSpinCovariantAction.active g (r+4) r (leadingValue a U r).1,
        FiniteSpinCovariantAction.active g r (r+4) (leadingValue a U r).2) :=
  Prod.ext (insertPlusPoint_active g a r (U (r+1)).1)
    (insertMinusPoint_active g a r (U (r+1)).2)

theorem leadingPoint_plus_component (a : Point) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (k : Fin ((r+4)+1) × Fin (r+1)) :
    recordEvaluation U Λ (leadingPoint a r (0,k)) =
      mixedComponent ℂ (r+4) r k.1 k.2 (leadingValue a U r).1 := by
  simpa [leadingValue] using ((HPoint_generator a r (0,k)).2 U Λ).trans
    (signed_projection_prePoint a r (U (r+1)).1 (U (r+1)).2 0 k)

theorem leadingPoint_minus_component (a : Point) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (k : Fin ((r+4)+1) × Fin (r+1)) :
    recordEvaluation U Λ (leadingPoint a r (1,k)) =
      mixedComponent ℂ r (r+4) k.2 k.1 (leadingValue a U r).2 := by
  simpa [leadingValue] using ((HPoint_generator a r (1,k)).2 U Λ).trans
    (signed_projection_prePoint a r (U (r+1)).1 (U (r+1)).2 1 k)

/-- Subtract ONLY the SAME original coefficient-one leading term,as addition of minus-one times it.
The next two theorems identify every component with the EXISTING QPoint. -/
def nonlinearValue (a : Point) (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    FreePlus ℂ r × FreeMinus ℂ r :=
  horizontalValue a U Λ r + (-1 : ℂ) • leadingValue a U r

theorem nonlinearValue_plus_component (a : Point) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (k : Fin ((r+4)+1) × Fin (r+1)) :
    mixedComponent ℂ (r+4) r k.1 k.2 (nonlinearValue a U Λ r).1 =
      recordEvaluation U Λ (QPoint a r (0,k)) := by
  change mixedComponent ℂ (r+4) r k.1 k.2
    ((horizontalValue a U Λ r).1 + (-1 : ℂ) • (leadingValue a U r).1) = _
  rw [map_add,map_smul,horizontalValue_plus_component,
    ← leadingPoint_plus_component a U Λ r k]
  have h := congrArg (recordEvaluation U Λ) (HPoint_generator a r (0,k)).1
  rw [map_add] at h
  simpa only [smul_eq_mul,neg_one_mul,sub_eq_add_neg] using
    (sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _)))

theorem nonlinearValue_minus_component (a : Point) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (k : Fin ((r+4)+1) × Fin (r+1)) :
    mixedComponent ℂ r (r+4) k.2 k.1 (nonlinearValue a U Λ r).2 =
      recordEvaluation U Λ (QPoint a r (1,k)) := by
  change mixedComponent ℂ r (r+4) k.2 k.1
    ((horizontalValue a U Λ r).2 + (-1 : ℂ) • (leadingValue a U r).2) = _
  rw [map_add,map_smul,horizontalValue_minus_component,
    ← leadingPoint_minus_component a U Λ r k]
  have h := congrArg (recordEvaluation U Λ) (HPoint_generator a r (1,k)).1
  rw [map_add] at h
  simpa only [smul_eq_mul,neg_one_mul,sub_eq_add_neg] using
    (sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _)))

theorem nonlinearValue_active (g : Spin) (a : Point) (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    nonlinearValue (vectorAction g a) (freeAction g U) Λ r =
      (FiniteSpinCovariantAction.active g (r+4) r (nonlinearValue a U Λ r).1,
        FiniteSpinCovariantAction.active g r (r+4) (nonlinearValue a U Λ r).2) := by
  apply Prod.ext
  · change (horizontalValue (vectorAction g a) (freeAction g U) Λ r).1 +
      (-1 : ℂ) • (leadingValue (vectorAction g a) (freeAction g U) r).1 =
      FiniteSpinCovariantAction.active g (r+4) r
        ((horizontalValue a U Λ r).1 + (-1 : ℂ) • (leadingValue a U r).1)
    rw [horizontalValue_active,leadingValue_active]
    rw [map_add,map_smul]
  · change (horizontalValue (vectorAction g a) (freeAction g U) Λ r).2 +
      (-1 : ℂ) • (leadingValue (vectorAction g a) (freeAction g U) r).2 =
      FiniteSpinCovariantAction.active g r (r+4)
        ((horizontalValue a U Λ r).2 + (-1 : ℂ) • (leadingValue a U r).2)
    rw [horizontalValue_active,leadingValue_active]
    rw [map_add,map_smul]

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalQSpinCovariance
