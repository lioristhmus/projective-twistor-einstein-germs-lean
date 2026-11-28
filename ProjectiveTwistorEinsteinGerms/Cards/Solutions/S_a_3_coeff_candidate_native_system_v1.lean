module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_3_coeff_candidate_native_system

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor FiniteCurvature FormalOriginalCompletedCurvature

/-- A slot-indexed family read at the word `List.ofFn u`. -/
theorem S_a_3_coeff_candidate_native_system_v1.ofFn_eval {X : Type}
    (Ψ : (s : ℕ) → (Fin s → Index) → X) (r : ℕ) (u : Fin r → Index) :
    Ψ (List.ofFn u).length (List.ofFn u).get = Ψ r u := by
  have key : ∀ (w : List Index) (h : w.length = r),
      Ψ w.length w.get = Ψ r (fun i => w.get (Fin.cast h.symm i)) := by
    intro w h
    subst h
    rfl
  have hu : (fun i : Fin r => (List.ofFn u).get (Fin.cast List.length_ofFn.symm i)) = u := by
    funext i
    simp
  rw [key (List.ofFn u) List.length_ofFn, hu]

/-- Evaluation commutes with the polynomial extension of the constant matrix. -/
theorem S_a_3_coeff_candidate_native_system_v1.eval_coefficientMap {R : Type} [CommRing R]
    [Algebra ℂ R] (U : FreeLists R) (Λ : R) (r : ℕ) (J : PolynomialJet r) (row : Row r) :
    originalEvaluation U Λ (OriginalRecordPolynomialIdentities.coefficientMapPolynomial r J row) =
      coefficientMapOver r (fun v a b c d => originalEvaluation U Λ (J v a b c d)) row := by
  classical
  have hunit : ∀ (v : Fin r → Index) (a b c d : Index),
      (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ))))) :
        HighestCurvature.Jet r) = unitJet r (v, a, b, c, d) := by
    intro v a b c d
    funext v' a' b' c' d'
    simp only [unitJet, Pi.single_apply, Prod.mk.injEq, ite_apply, Pi.zero_apply]
    split_ifs <;> simp_all
  simp only [OriginalRecordPolynomialIdentities.coefficientMapPolynomial, coefficientMapOver,
    map_sum, map_mul, originalEvaluation, MvPolynomial.aeval_C, Fintype.sum_prod_type, hunit,
    Algebra.commutes]

theorem S_a_3_coeff_candidate_native_system_v1 : T_a_3_coeff_candidate_native_system := by
  unfold T_a_3_coeff_candidate_native_system
  intro R _ _ U Λ r
  have hJ : atOrderJetOver r (completedRawOver U Λ) =
      fun v a b c d => originalEvaluation U Λ (polynomialCandidate r v a b c d) := by
    funext v a b c d
    exact congrFun (congrFun (congrFun (congrFun
      (S_a_3_coeff_candidate_native_system_v1.ofFn_eval
        (fun s (w : Fin s → Index) (a b c d : Index) =>
          originalEvaluation U Λ (polynomialCandidate s w a b c d)) r v) a) b) c) d
  funext row
  have hId := congrArg (originalEvaluation U Λ)
    (congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows r) row)
  rw [S_a_3_coeff_candidate_native_system_v1.eval_coefficientMap, ← hJ] at hId
  rw [hId]
  rcases row with _ | ⟨v, b, c⟩ | _ | ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · simp only [polynomialRightHandSide, map_zero]
    rfl
  · by_cases hr : r = 0
    · simp [polynomialRightHandSide, rightHandSideOver, hr, cosmologicalVariable,
        originalEvaluation, originalAssignment]
    · simp [polynomialRightHandSide, rightHandSideOver, hr]
  · simp only [polynomialRightHandSide, map_zero]
    rfl
  · change originalEvaluation U Λ (substituteRaw (polynomialStage r)
        (OrderedCurvature.correction (List.ofFn pre) (List.ofFn suf) a b q)) =
      evaluateOver (completedRawOver U Λ)
        (OrderedCurvature.correction (List.ofFn pre) (List.ofFn suf) a b q)
    have hb := OrderedCurvature.correction_mem_bounded (List.ofFn pre) (List.ofFn suf) a b q
    have he : Set.EqOn ((originalEvaluation U Λ).comp (substituteRaw (polynomialStage r)))
        (evaluateOver (completedRawOver U Λ))
        (OrderedCurvature.bounded ((List.ofFn suf).length + (List.ofFn pre).length)) := by
      apply AlgHom.eqOn_adjoin_iff.mpr
      rintro _ ⟨y, hy, rfl⟩
      have hy' : y.derivatives.length ≤ (List.ofFn suf).length + (List.ofFn pre).length := hy
      rw [List.length_ofFn, List.length_ofFn] at hy'
      have hps := ps.property
      have hlow := OriginalRecordHorizontal.polynomialStage_lower r y.derivatives (by omega)
      simp only [AlgHom.comp_apply, substituteRaw, evaluateOver, MvPolynomial.aeval_X, hlow]
      rfl
    exact he hb
  · simp [polynomialRightHandSide, rightHandSideOver, originalRecordVariable,
      cosmologicalVariable, originalEvaluation, originalAssignment]

end ProjectiveTwistorEinsteinGerms.Cards
