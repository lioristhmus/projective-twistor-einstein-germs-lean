module

public import ProjectiveTwistorEinsteinGerms.Formal.OriginalPolynomialMetric
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteParameterPolynomials
public import Mathlib.Algebra.MvPolynomial.Variables

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalOriginalPolynomialPrefix

open FixedTangent Spinor FiniteCurvature FormalNormalMetric FormalOrderedTensorSlots
open FormalOrderedCovariantJets FormalOriginalCompletedCurvature FormalPrescribedMetric
open FormalOriginalPolynomialMetric

/-- Lambda is always kept; only curvature record variables carry an order. -/
def recordOrder : RecordVariable → ℕ
  | .inl _ => 0
  | .inr ⟨r, _⟩ => r

/-- A bound depending ONLY on the polynomial, never on its evaluated U or Lambda.
No enumeration of the actual inverse/curvature coefficient is performed. -/
def polynomialPrefixBound (p : RecordPolynomial) : ℕ := p.vars.sup recordOrder

theorem variable_order_le_bound (p : RecordPolynomial) (x : RecordVariable) (hx : x ∈ p.vars) :
    recordOrder x ≤ polynomialPrefixBound p := Finset.le_sup hx

def finiteOriginalPolynomial (p : RecordPolynomial) : PrefixPolynomial (polynomialPrefixBound p) :=
  restrictPolynomial (polynomialPrefixBound p) p

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Same finite original prefix evaluation over EVERY original complex coefficient algebra. -/
def prefixEvaluationOver (U : FreeLists R) (Λ : R) (N : ℕ) : PrefixPolynomial N →ₐ[ℂ] R :=
  MvPolynomial.aeval (originalAssignment U Λ ∘ includePrefixVariable N)

theorem prefixEvaluationOver_complex (U : FreeLists ℂ) (Λ : ℂ) (N : ℕ) :
    prefixEvaluationOver U Λ N = prefixEvaluation U Λ N := rfl

theorem evaluate_projectToPrefix_of_le (U : FreeLists R) (Λ : R) (N : ℕ)
    (x : RecordVariable) (hx : recordOrder x ≤ N) :
    prefixEvaluationOver U Λ N (projectToPrefix N x) = originalAssignment U Λ x := by
  rcases x with u | ⟨r, q⟩
  · cases u
    simp only [prefixEvaluationOver,projectToPrefix,MvPolynomial.aeval_X,
      Function.comp_apply,includePrefixVariable]
  · change r ≤ N at hx
    simp only [prefixEvaluationOver,projectToPrefix,dite_eq_left hx,MvPolynomial.aeval_X,
      Function.comp_apply,includePrefixVariable]

/-- Restriction is exact once it contains every variable that actually occurs. -/
theorem evaluate_restrictPolynomial (U : FreeLists R) (Λ : R) (N : ℕ) (p : RecordPolynomial)
    (hN : polynomialPrefixBound p ≤ N) :
    prefixEvaluationOver U Λ N (restrictPolynomial N p) = originalEvaluation U Λ p := by
  change prefixEvaluationOver U Λ N (MvPolynomial.aeval (projectToPrefix N) p) =
    MvPolynomial.aeval (originalAssignment U Λ) p
  rw [MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval₂Hom (algebraMap ℂ R)
      (fun x => prefixEvaluationOver U Λ N (projectToPrefix N x)) p =
    MvPolynomial.eval₂Hom (algebraMap ℂ R) (originalAssignment U Λ) p
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro x hx _
  exact evaluate_projectToPrefix_of_le U Λ N x ((variable_order_le_bound p x hx).trans hN)

theorem evaluate_finiteOriginalPolynomial (U : FreeLists R) (Λ : R) (p : RecordPolynomial) :
    prefixEvaluationOver U Λ (polynomialPrefixBound p) (finiteOriginalPolynomial p) =
      originalEvaluation U Λ p :=
  evaluate_restrictPolynomial U Λ (polynomialPrefixBound p) p le_rfl

theorem originalEvaluation_eq_of_prefix (U V : FreeLists R) (Λ : R) (p : RecordPolynomial)
    (hUV : ∀ r ≤ polynomialPrefixBound p, U r = V r) :
    originalEvaluation U Λ p = originalEvaluation V Λ p := by
  change MvPolynomial.eval₂Hom (algebraMap ℂ R) (originalAssignment U Λ) p =
    MvPolynomial.eval₂Hom (algebraMap ℂ R) (originalAssignment V Λ) p
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro x hx _
  rcases x with u | ⟨r, q⟩
  · rfl
  · have hr : r ≤ polynomialPrefixBound p := variable_order_le_bound p (.inr ⟨r, q⟩) hx
    simp only [originalAssignment,hUV r hr]

theorem finite_metric_coefficient_evaluates (U : FreeLists R) (Λ : R)
    (d : Index →₀ ℕ) (i j : Index) :
    prefixEvaluationOver U Λ (polynomialPrefixBound (MvPowerSeries.coeff d (polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (polynomialMetric i j))) =
      MvPowerSeries.coeff d (candidateMetric U Λ i j) :=
  (evaluate_finiteOriginalPolynomial U Λ _).trans (evaluate_metric_coefficient U Λ d i j)

theorem finite_inverse_coefficient_evaluates (U : FreeLists R) (Λ : R)
    (d : Index →₀ ℕ) (i j : Index) :
    prefixEvaluationOver U Λ (polynomialPrefixBound (MvPowerSeries.coeff d (inverse polynomialMetric i j)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (inverse polynomialMetric i j))) =
      MvPowerSeries.coeff d (inverse (candidateMetric U Λ) i j) :=
  (evaluate_finiteOriginalPolynomial U Λ _).trans (evaluate_inverse_coefficient U Λ d i j)

theorem finite_curvatureJet_coefficient_evaluates (U : FreeLists R) (Λ : R)
    (r : ℕ) (v : Slots r → Index) (d : Index →₀ ℕ) :
    prefixEvaluationOver U Λ
        (polynomialPrefixBound (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v)))
        (finiteOriginalPolynomial (MvPowerSeries.coeff d (curvatureJet polynomialMetric r v))) =
      MvPowerSeries.coeff d (curvatureJet (candidateMetric U Λ) r v) :=
  (evaluate_finiteOriginalPolynomial U Λ _).trans (evaluate_curvatureJet_coefficient U Λ r v d)

theorem finite_originJetResidual_evaluates (U : FreeLists R) (Λ : R)
    (r : ℕ) (v : Slots r → Index) :
    prefixEvaluationOver U Λ (polynomialPrefixBound (originJetResidualPolynomial r v))
        (finiteOriginalPolynomial (originJetResidualPolynomial r v)) =
      MvPowerSeries.constantCoeff (curvatureJet (candidateMetric U Λ) r v) - completedC U Λ r v :=
  (evaluate_finiteOriginalPolynomial U Λ _).trans (evaluate_originJetResidualPolynomial U Λ r v)

theorem finite_normalCoefficient_evaluates (U : FreeLists R) (Λ : R)
    (d : Index →₀ ℕ) (i : Index) :
    prefixEvaluationOver U Λ (polynomialPrefixBound (normalCoefficientPolynomial d i))
        (finiteOriginalPolynomial (normalCoefficientPolynomial d i)) =
      MvPowerSeries.coeff d (quadraticContract (christoffel (candidateMetric U Λ) i)) :=
  (evaluate_finiteOriginalPolynomial U Λ _).trans (evaluate_normalCoefficientPolynomial U Λ d i)

/-- Exact finite original input dependence of the SAME actual normal coefficient. -/
theorem candidate_normal_coefficient_eq_of_prefix (U V : FreeLists R) (Λ : R)
    (d : Index →₀ ℕ) (i : Index)
    (hUV : ∀ r ≤ polynomialPrefixBound (normalCoefficientPolynomial d i), U r = V r) :
    MvPowerSeries.coeff d (quadraticContract (christoffel (candidateMetric U Λ) i)) =
      MvPowerSeries.coeff d (quadraticContract (christoffel (candidateMetric V Λ) i)) :=
  (evaluate_normalCoefficientPolynomial U Λ d i).symm.trans
    ((originalEvaluation_eq_of_prefix U V Λ _ hUV).trans (evaluate_normalCoefficientPolynomial V Λ d i))

end ProjectiveTwistorEinsteinGerms.FormalOriginalPolynomialPrefix
