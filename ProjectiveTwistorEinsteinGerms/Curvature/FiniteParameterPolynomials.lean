module

public import ProjectiveTwistorEinsteinGerms.Curvature.PolynomialCandidate

/-!
# Coefficients in the actual finite original free prefix

The polynomial variables are Lambda and both original canonical mixed records
through the target order. Higher original inputs are set to zero only to
construct a finite-variable polynomial: proved prefix dependence preserves the
actual candidate value. Neither consistency nor analytic realization is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteCurvature

open FixedTangent Spinor HighestCurvature

abbrev PrefixVariable (N : ℕ) := Unit ⊕ (Σ r : Fin (N + 1), ProjectionRow r.val)
abbrev PrefixPolynomial (N : ℕ) := MvPolynomial (PrefixVariable N) ℂ

theorem finite_prefixVariable (N : ℕ) : Finite (PrefixVariable N) := by
  classical
  infer_instance

def includePrefixVariable (N : ℕ) : PrefixVariable N → RecordVariable
  | .inl _ => .inl ()
  | .inr ⟨r, q⟩ => .inr ⟨r.val, q⟩

def prefixAssignment (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ) : PrefixVariable N → ℂ :=
  recordAssignment U Λ ∘ includePrefixVariable N

def prefixEvaluation (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ) : PrefixPolynomial N →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (prefixAssignment U Λ N)

def projectToPrefix (N : ℕ) : RecordVariable → PrefixPolynomial N
  | .inl _ => MvPolynomial.X (.inl ())
  | .inr ⟨r, q⟩ => if h : r ≤ N then
      MvPolynomial.X (.inr ⟨⟨r, Nat.lt_succ_of_le h⟩, q⟩) else 0

def restrictPolynomial (N : ℕ) : RecordPolynomial →ₐ[ℂ] PrefixPolynomial N :=
  MvPolynomial.aeval (projectToPrefix N)

def truncateLists (U : FreeLists ℂ) (N : ℕ) : FreeLists ℂ :=
  fun r => if r ≤ N then U r else 0

theorem truncateLists_of_le (U : FreeLists ℂ) (N r : ℕ) (h : r ≤ N) :
    truncateLists U N r = U r := by
  simp only [truncateLists, ite_eq_left h]

theorem candidateJet_truncateLists (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    candidateJet (truncateLists U r) Λ r = candidateJet U Λ r :=
  candidateJet_eq_of_prefix _ _ Λ r (fun j hj => truncateLists_of_le U r j hj)

theorem prefixEvaluation_projectToPrefix (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ)
    (x : RecordVariable) :
    prefixEvaluation U Λ N (projectToPrefix N x) = recordAssignment (truncateLists U N) Λ x := by
  rcases x with u | ⟨r, t, k⟩
  · simp [prefixEvaluation, projectToPrefix, prefixAssignment, includePrefixVariable, recordAssignment]
  · by_cases h : r ≤ N <;>
      simp [prefixEvaluation, projectToPrefix, h, prefixAssignment, includePrefixVariable,
        recordAssignment, truncateLists]

theorem prefixEvaluation_restrictPolynomial (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ)
    (p : RecordPolynomial) :
    prefixEvaluation U Λ N (restrictPolynomial N p) =
      recordEvaluation (truncateLists U N) Λ p := by
  have he : (prefixEvaluation U Λ N).comp (restrictPolynomial N) =
      recordEvaluation (truncateLists U N) Λ := by
    apply MvPolynomial.algHom_ext
    intro x
    change prefixEvaluation U Λ N (MvPolynomial.aeval (projectToPrefix N) (MvPolynomial.X x)) =
      MvPolynomial.aeval (recordAssignment (truncateLists U N) Λ) (MvPolynomial.X x)
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact prefixEvaluation_projectToPrefix U Λ N x
  exact congrArg (fun f : RecordPolynomial →ₐ[ℂ] ℂ => f p) he

def finitePolynomialCandidate (r : ℕ) :
    (Fin r → Index) → Index → Index → Index → Index → PrefixPolynomial r :=
  fun v a b c d => restrictPolynomial r (polynomialCandidate r v a b c d)

theorem evaluate_finitePolynomialCandidate (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (v : Fin r → Index) (a b c d : Index) :
    prefixEvaluation U Λ r (finitePolynomialCandidate r v a b c d) =
      candidateJet U Λ r v a b c d := by
  change prefixEvaluation U Λ r (restrictPolynomial r (polynomialCandidate r v a b c d)) = _
  rw [prefixEvaluation_restrictPolynomial]
  have hp := congrArg (fun J : Jet r => J v a b c d)
    (evaluate_polynomialCandidate (truncateLists U r) Λ r)
  exact hp.trans (congrArg (fun J : Jet r => J v a b c d) (candidateJet_truncateLists U Λ r))

/-- Each actual original candidate component has a concrete polynomial in
exactly the finite original parameter type, uniformly for independent lists. -/
theorem exists_finite_original_polynomial (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    ∃ p : PrefixPolynomial r, ∀ (U : FreeLists ℂ) (Λ : ℂ),
      prefixEvaluation U Λ r p = candidateJet U Λ r v a b c d :=
  ⟨finitePolynomialCandidate r v a b c d, fun U Λ =>
    evaluate_finitePolynomialCandidate U Λ r v a b c d⟩

end ProjectiveTwistorEinsteinGerms.FiniteCurvature
