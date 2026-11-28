module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalFiniteNormalTaylor
public import ProjectiveTwistorEinsteinGerms.Formal.OriginalJacobiGauss

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPrescribedCurvatureExistence

open FixedTangent Spinor HighestCurvature FiniteCurvature
open FormalOriginalCompletedCurvature FormalPrescribedMetric
open scoped BigOperators

def recordOrder : RecordVariable → ℕ
  | .inl _ => 0
  | .inr ⟨r, _⟩ => r

/-- Every polynomial has finitely many original record variables. A real prefix
long enough to contain those variables gives an identity in the UNRESTRICTED
original polynomial ring, without a precomputed support bound or input relation. -/
theorem record_polynomial_zero_of_real_prefix (N : ℕ) (p : RecordPolynomial)
    (hReal : ∀ (U : FreeLists ℂ), LorentzRealPrefix N U → ∀ t : ℝ,
      recordEvaluation U (t : ℂ) p = 0) : p = 0 := by
  classical
  let W := max N (p.vars.sup recordOrder)
  have hNW : N ≤ W := le_max_left _ _
  have hRange : ∀ z : p.vars, ∃ w : PrefixVariable W, includePrefixVariable W w = z.1 := by
    rintro ⟨z, hz⟩
    rcases z with u | ⟨r, q⟩
    · cases u
      exact ⟨.inl (), rfl⟩
    · have hr : r ≤ W := (Finset.le_sup (f := recordOrder) hz).trans (le_max_right _ _)
      exact ⟨.inr ⟨⟨r, Nat.lt_succ_of_le hr⟩, q⟩, rfl⟩
  choose f hf using hRange
  obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_coe_vars_eq p
  let qW : PrefixPolynomial W := MvPolynomial.rename f q
  have hBack : MvPolynomial.rename (includePrefixVariable W) qW = p := by
    change MvPolynomial.rename (includePrefixVariable W) (MvPolynomial.rename f q) = p
    rw [MvPolynomial.rename_rename]
    have he : includePrefixVariable W ∘ f = (fun z : p.vars => z.1) := funext hf
    rw [he, hq]
  have hEval (U : FreeLists ℂ) (Λ : ℂ) :
      prefixEvaluation U Λ W qW = recordEvaluation U Λ p := by
    have h := congrArg (recordEvaluation U Λ) hBack
    simpa only [recordEvaluation, MvPolynomial.aeval_rename, prefixEvaluation, prefixAssignment] using h
  have hZero : qW = 0 := by
    apply eq_zero_of_original_real_prefix W qW
    intro U hU t
    exact (hEval U (t : ℂ)).trans (hReal U (fun r hr => hU r (hr.trans hNW)) t)
  rw [← hBack, hZero, map_zero]

/-- The SAME actual origin-jet residual polynomial vanishes identically.
Its numerical zero comes from original finite normal witnesses through r+2. -/
theorem originJetResidualPolynomial_zero (r : ℕ)
    (v : CoordinateCovariantJets.Slots r → Index) :
    FormalOriginalPolynomialMetric.originJetResidualPolynomial r v = 0 := by
  apply record_polynomial_zero_of_real_prefix (r + 2)
  intro U hU t
  exact OriginalFiniteNormalTaylor.origin_residual_vanishes_on_real_prefix r U hU t v

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Actual prescribed ALL ordered FULL curvature of the SAME candidate, over
every commutative complex coefficient algebra. No metric witness is an input. -/
theorem candidate_hasCompletedCurvature (U : FreeLists R) (Λ : R) :
    HasCompletedCurvature (candidateMetric U Λ) U Λ := by
  intro r v
  have he := congrArg (originalEvaluation U Λ) (originJetResidualPolynomial_zero r v)
  rw [FormalOriginalPolynomialMetric.evaluate_originJetResidualPolynomial, map_zero] at he
  exact sub_eq_zero.mp he

/-- Existence AND uniqueness for marked geodesic-normal formal metrics with
the original complete prescribed C(U,Lambda). Einstein is a separate gate. -/
theorem existsUnique_marked_normal_prescribed_curvature (U : FreeLists R) (Λ : R) :
    ∃! g : FormalNormalMetric.Metric R,
      FormalNormalMetric.IsMarkedMetric g ∧ FormalNormalMetric.GeodesicNormal g ∧
        HasCompletedCurvature g U Λ := by
  refine ⟨candidateMetric U Λ,
    ⟨candidate_isMarkedMetric U Λ, FormalOriginalJacobiGauss.candidate_isGeodesicNormal U Λ,
      candidate_hasCompletedCurvature U Λ⟩, ?_⟩
  intro g hg
  exact metric_unique_of_completed_curvature g (candidateMetric U Λ)
    hg.1 (candidate_isMarkedMetric U Λ) hg.2.1
    (FormalOriginalJacobiGauss.candidate_isGeodesicNormal U Λ) U Λ hg.2.2
    (candidate_hasCompletedCurvature U Λ)

end ProjectiveTwistorEinsteinGerms.OriginalPrescribedCurvatureExistence
