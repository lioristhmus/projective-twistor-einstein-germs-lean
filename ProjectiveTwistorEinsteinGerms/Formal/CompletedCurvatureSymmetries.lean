module

public import ProjectiveTwistorEinsteinGerms.Formal.OriginalCompletedCurvature
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalCompletedCurvatureSymmetries

open FixedTangent Spinor HighestCurvature OrderZeroCurvature TensorCurvature FiniteCurvature
open FormalOrderedTensorSlots FormalFourSlotTransform FormalOriginalCompletedCurvature

/-- Already proved SAME original nonlinear completion, not a new symmetry premise. -/
theorem original_candidate_isAlgebraic (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (v : Fin r → Index) :
    IsAlgebraic (candidateJet U Λ r v) := by
  have hc := (ActualOriginalCandidateConsistency.candidate_nativeFiniteCompletion U Λ r).1 r le_rfl
  have ha := (nativeAlgebraic_iff (candidateFamily U Λ r)).mp hc.algebraic v
  simpa only [candidateFamily,components_tensor] using ha

/-- Literal polynomial equality from original unrestricted evaluation extensionality. -/
theorem polynomialCandidate_first_swap (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    polynomialCandidate r v b a c d = -polynomialCandidate r v a b c d := by
  apply OriginalRecordPolynomialIdentities.recordEvaluation_ext
  intro U Λ
  rw [map_neg]
  have he := evaluate_polynomialCandidate U Λ r
  have hl := congrArg (fun J : Jet r => J v b a c d) he
  have hr := congrArg (fun J : Jet r => J v a b c d) he
  exact hl.trans ((original_candidate_isAlgebraic U Λ r v).first_swap a b c d |>.trans
    (congrArg Neg.neg hr.symm))

theorem polynomialCandidate_last_swap (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    polynomialCandidate r v a b d c = -polynomialCandidate r v a b c d := by
  apply OriginalRecordPolynomialIdentities.recordEvaluation_ext
  intro U Λ
  rw [map_neg]
  have he := evaluate_polynomialCandidate U Λ r
  have hl := congrArg (fun J : Jet r => J v a b d c) he
  have hr := congrArg (fun J : Jet r => J v a b c d) he
  exact hl.trans ((original_candidate_isAlgebraic U Λ r v).last_swap a b c d |>.trans
    (congrArg Neg.neg hr.symm))

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Original completedC over an arbitrary commutative complex algebra. -/
theorem completedC_first_swap (U : FreeLists R) (Λ : R) (r : ℕ)
    (v : Fin r → Index) (a b c d : Index) :
    completedC U Λ r (Sum.elim v (four b a c d)) =
      -completedC U Λ r (Sum.elim v (four a b c d)) := by
  change originalEvaluation U Λ (polynomialCandidate r v b a c d) =
    -originalEvaluation U Λ (polynomialCandidate r v a b c d)
  rw [polynomialCandidate_first_swap,map_neg]

theorem completedC_last_swap (U : FreeLists R) (Λ : R) (r : ℕ)
    (v : Fin r → Index) (a b c d : Index) :
    completedC U Λ r (Sum.elim v (four a b d c)) =
      -completedC U Λ r (Sum.elim v (four a b c d)) := by
  change originalEvaluation U Λ (polynomialCandidate r v a b d c) =
    -originalEvaluation U Λ (polynomialCandidate r v a b c d)
  rw [polynomialCandidate_last_swap,map_neg]

end ProjectiveTwistorEinsteinGerms.FormalCompletedCurvatureSymmetries
