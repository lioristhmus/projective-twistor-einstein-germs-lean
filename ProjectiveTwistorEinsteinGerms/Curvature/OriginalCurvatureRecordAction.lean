module

public import ProjectiveTwistorEinsteinGerms.Curvature.JetSpinProjection
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureSpinSplit
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureRows

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalCurvatureRecordAction

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalRecordRankZeroCurvature OriginalRecordHorizontalBracket
open OriginalCurvatureSpinSplit SpinConnectionAlgebra JetSpinProjection ChiralCurvatureAction
open OriginalHorizontalQRecursion OriginalUpperRowsTensorBridge
open scoped BigOperators

def spinPlus (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) : SpinMatrix := alpha (evaluatedMatrix U Λ a b)
def spinMinus (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) : SpinMatrix := beta (evaluatedMatrix U Λ a b)

theorem spinPlus_trace (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) : TraceFree (spinPlus U Λ a b) :=
  trace_alpha _ (evaluatedMatrix_eta_skew U Λ a b)

theorem spinMinus_trace (U : FreeLists ℂ) (Λ : ℂ) (a b : Index) : TraceFree (spinMinus U Λ a b) :=
  trace_beta _ (evaluatedMatrix_eta_skew U Λ a b)

theorem fullRaised_spin (U : FreeLists ℂ) (Λ : ℂ) (a b c e : Index) :
    fullRaisedCurvature U Λ a b c e = tensorSum (spinPlus U Λ a b) (spinMinus U Λ a b) e c := by
  exact decomposition_apply _ (evaluatedMatrix_eta_skew U Λ a b) e c

/-- The actual K tensor, including every ordered derivative and every
curvature slot, is the two-factor spin action with the SAME full curvature. -/
theorem fullCurvatureAction_jetAction (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) :
    fullCurvatureAction U Λ r a b =
      jetAction (spinPlus U Λ a b) (spinMinus U Λ a b) r (candidateJet U Λ r) := by
  funext v c d e f
  simp only [fullCurvatureAction, jetAction, derivativeAction, curvatureAction,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fullRaised_spin]

theorem scalar_action_formula (A B : SpinMatrix) (Λ : ℂ) (a b c d : Index) :
    curvatureAction A B (scalarPart Λ) a b c d = (Λ / 3) *
      (((∑ e : Index, tensorSum A B e a * metric e d) +
          (∑ e : Index, tensorSum A B e d * metric a e)) * metric b c +
        metric a d * ((∑ e : Index, tensorSum A B e b * metric e c) +
          (∑ e : Index, tensorSum A B e c * metric b e)) -
        ((∑ e : Index, tensorSum A B e b * metric e d) +
          (∑ e : Index, tensorSum A B e d * metric b e)) * metric a c -
        metric b d * ((∑ e : Index, tensorSum A B e a * metric e c) +
          (∑ e : Index, tensorSum A B e c * metric a e))) := by
  simp [curvatureAction, scalarPart, update_four, Fin.sum_univ_four,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem scalar_action_zero (A B : SpinMatrix) (hA : TraceFree A) (hB : TraceFree B) (Λ : ℂ) :
    curvatureAction A B (scalarPart Λ) = 0 := by
  have hN := tensorSum_eta_skew A B hA hB
  have h (i j : Index) : (∑ e : Index, tensorSum A B e i * metric e j) +
      (∑ e : Index, tensorSum A B e j * metric i e) = 0 := by
    simpa only [mul_comm] using hN i j
  funext a b c d
  rw [scalar_action_formula, h a d, h b c, h b d, h a c]
  simp

theorem jetAction_sub (A B : SpinMatrix) (r : ℕ) (J T : Jet r) :
    jetAction A B r (J - T) = jetAction A B r J - jetAction A B r T := by
  funext v a b c d
  simp only [jetAction, derivativeAction, curvatureAction, Pi.sub_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  ring

theorem jetAction_scalar_zero (A B : SpinMatrix) (hA : TraceFree A) (hB : TraceFree B)
    (r : ℕ) (Λ : ℂ) : jetAction A B r (scalarJet r Λ) = 0 := by
  cases r with
  | zero =>
      funext v a b c d
      change derivativeAction A B 0 (scalarJet 0 Λ) v a b c d +
        curvatureAction A B (scalarPart Λ) a b c d = 0
      rw [scalar_action_zero A B hA hB]
      simp [derivativeAction]
  | succ r =>
      change jetAction A B (r + 1) 0 = 0
      funext v a b c d
      simp [jetAction, derivativeAction, curvatureAction]

theorem jetAction_remove_scalar (A B : SpinMatrix) (hA : TraceFree A) (hB : TraceFree B)
    (r : ℕ) (Λ : ℂ) (J : Jet r) :
    jetAction A B r (J - scalarJet r Λ) = jetAction A B r J := by
  rw [jetAction_sub, jetAction_scalar_zero A B hA hB, sub_zero]

theorem candidate_source_plusInput (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    plusInput (candidateJet U Λ r - scalarJet r Λ) = (U r).1 := by
  apply mixedComponent_ext
  intro i j
  let row : Row r := .inr (.inr (.inr (.inr ((0 : Fin 2), (i, j)))))
  have h := congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows r) row
  change coefficientMapPolynomial r (polynomialCandidate r) row =
    originalRecordVariable r ((0 : Fin 2), (i, j)) + cosmologicalVariable *
      MvPolynomial.C (coefficientMap r (scalarJet r 1) row) at h
  have he := congrArg (recordEvaluation U Λ) h
  rw [evaluate_coefficientMapPolynomial, evaluate_polynomialCandidate, map_add, map_mul] at he
  have hx : recordEvaluation U Λ (originalRecordVariable r ((0 : Fin 2), (i, j))) =
      mixedComponent ℂ (r + 4) r i j (U r).1 := by
    simp [originalRecordVariable, recordEvaluation, recordAssignment]
  have hΛ : recordEvaluation U Λ cosmologicalVariable = Λ := by
    simp [cosmologicalVariable, recordEvaluation, recordAssignment]
  have hC (z : ℂ) : recordEvaluation U Λ (MvPolynomial.C z) = z := by simp [recordEvaluation]
  rw [hx, hΛ, hC] at he
  have hs := congrArg (fun J : Jet r => coefficientMap r J row) (scalarJet_smul r Λ)
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hs
  rw [← coefficientMap_projection_plus (candidateJet U Λ r - scalarJet r Λ) (i, j)]
  change coefficientMap r (candidateJet U Λ r - scalarJet r Λ) row = _
  rw [map_sub, Pi.sub_apply, he, hs]
  ring

theorem candidate_source_minusInput (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    minusInput (candidateJet U Λ r - scalarJet r Λ) = (U r).2 := by
  apply mixedComponent_ext
  intro i j
  let row : Row r := .inr (.inr (.inr (.inr ((1 : Fin 2), (j, i)))))
  have h := congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows r) row
  change coefficientMapPolynomial r (polynomialCandidate r) row =
    originalRecordVariable r ((1 : Fin 2), (j, i)) + cosmologicalVariable *
      MvPolynomial.C (coefficientMap r (scalarJet r 1) row) at h
  have he := congrArg (recordEvaluation U Λ) h
  rw [evaluate_coefficientMapPolynomial, evaluate_polynomialCandidate, map_add, map_mul] at he
  have hx : recordEvaluation U Λ (originalRecordVariable r ((1 : Fin 2), (j, i))) =
      mixedComponent ℂ r (r + 4) i j (U r).2 := by
    simp [originalRecordVariable, recordEvaluation, recordAssignment]
  have hΛ : recordEvaluation U Λ cosmologicalVariable = Λ := by
    simp [cosmologicalVariable, recordEvaluation, recordAssignment]
  have hC (z : ℂ) : recordEvaluation U Λ (MvPolynomial.C z) = z := by simp [recordEvaluation]
  rw [hx, hΛ, hC] at he
  have hs := congrArg (fun J : Jet r => coefficientMap r J row) (scalarJet_smul r Λ)
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at hs
  rw [← coefficientMap_projection_minus (candidateJet U Λ r - scalarJet r Λ) (j, i)]
  change coefficientMap r (candidateJet U Λ r - scalarJet r Λ) row = _
  rw [map_sub, Pi.sub_apply, he, hs]
  ring

/-- ORIGINAL positive K acts on U_r itself, in all r+4 unprimed and r
primed symmetric slots. No lower candidate jet remains in this conclusion. -/
theorem Kplus_free_record (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) :
    Kplus U Λ r a b = plusInputAction (spinPlus U Λ a b) (spinMinus U Λ a b) r (U r).1 := by
  apply mixedComponent_ext
  intro i j
  unfold Kplus plusRows
  rw [mixedComponent_inverse, KRows_all_slots, coefficientMap_projection_plus,
    fullCurvatureAction_jetAction,
    ← jetAction_remove_scalar _ _ (spinPlus_trace U Λ a b) (spinMinus_trace U Λ a b) r Λ
      (candidateJet U Λ r),
    plusInput_jetAction _ _ (spinMinus_trace U Λ a b), candidate_source_plusInput]

/-- Original negative component-count order and the TWO independent spin
factors are exchanged exactly as in the source, with the same Lambda. -/
theorem Kminus_free_record (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a b : Index) :
    Kminus U Λ r a b = minusInputAction (spinPlus U Λ a b) (spinMinus U Λ a b) r (U r).2 := by
  apply mixedComponent_ext
  intro i j
  unfold Kminus minusRows
  rw [mixedComponent_inverse, KRows_all_slots, coefficientMap_projection_minus,
    fullCurvatureAction_jetAction,
    ← jetAction_remove_scalar _ _ (spinPlus_trace U Λ a b) (spinMinus_trace U Λ a b) r Λ
      (candidateJet U Λ r),
    minusInput_jetAction _ _ (spinPlus_trace U Λ a b), candidate_source_minusInput]

end ProjectiveTwistorEinsteinGerms.OriginalCurvatureRecordAction
end
