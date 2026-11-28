module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualHorizontalQUpperProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalQValenceBudget

open FixedTangent PlaneWaves Spinor HighestCurvature FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion
open OriginalHorizontalLowerPolynomial OriginalCandidateWeightedHomogeneity OriginalRecordPointHorizontal
open ActualHorizontalQUpperProjection
open scoped BigOperators

/-- Original unprimed/primed free-input ranks, including ZERO scalar slots
for the independent cosmological variable. Chirality agrees with Qplus/Qminus. -/
def leftValence : RecordVariable → ℕ
  | .inl _ => 0
  | .inr ⟨r, q⟩ => if q.1 = 0 then r + 4 else r

def rightValence : RecordVariable → ℕ
  | .inl _ => 0
  | .inr ⟨r, q⟩ => if q.1 = 0 then r else r + 4

def scalarWeight : RecordVariable → ℕ := Pi.single (.inl ()) 1

def scalarMultiplicity (d : RecordVariable →₀ ℕ) : ℕ := d (.inl ())

def totalValence (d : RecordVariable →₀ ℕ) : ℕ :=
  Finsupp.weight (fun z => leftValence z + rightValence z) d

theorem variable_valence (z : RecordVariable) :
    leftValence z + rightValence z + 4 * scalarWeight z = 2 * recordWeight z := by
  classical
  rcases z with u | ⟨r, q⟩
  · cases u
    simp [leftValence, rightValence, scalarWeight, recordWeight]
  · by_cases h : q.1 = 0 <;>
      simp [leftValence, rightValence, scalarWeight, recordWeight, h] <;> omega

theorem scalarMultiplicity_weight (d : RecordVariable →₀ ℕ) :
    Finsupp.weight scalarWeight d = scalarMultiplicity d := by
  classical
  exact Finsupp.weight_single_one_apply (.inl ()) d

/-- Exact additive identity; no natural subtraction or degree-gap premise. -/
theorem valence_weight_identity (d : RecordVariable →₀ ℕ) :
    totalValence d + 4 * scalarMultiplicity d = 2 * Finsupp.weight recordWeight d := by
  rw [← scalarMultiplicity_weight]
  simp only [totalValence, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  calc
    d z * (leftValence z + rightValence z) + 4 * (d z * scalarWeight z) =
        d z * (leftValence z + rightValence z + 4 * scalarWeight z) := by ring
    _ = d z * (2 * recordWeight z) := congrArg (fun n : ℕ => d z * n) (variable_valence z)
    _ = 2 * (d z * recordWeight z) := by ring

theorem coefficient_valence_of_weight (P : RecordPolynomial) (k : ℕ)
    (hP : MvPolynomial.IsWeightedHomogeneous recordWeight P k)
    (d : RecordVariable →₀ ℕ) (hd : P.coeff d ≠ 0) :
    totalValence d + 4 * scalarMultiplicity d = 2 * k := by
  rw [valence_weight_identity, hP hd]

theorem QPoint_basis (h : Index) (r : ℕ) (q : ProjectionRow r) :
    QPoint (Pi.single h 1) r q = QRecord h r q := by
  classical
  simp [QPoint, Pi.single_apply]

/-- Public bridge from the already proved actual Point generator contract,
specialized to the original basis derivation, without a new homogeneity axiom. -/
theorem original_QRecord_weight (h : Index) (r : ℕ) (q : ProjectionRow r) :
    MvPolynomial.IsWeightedHomogeneous recordWeight (QRecord h r q) (r + 3) := by
  have hw := (QPoint_properties (Pi.single h 1) r q).2.1
  rw [QPoint_basis] at hw
  exact hw

theorem QRecord_coefficient_valence (h : Index) (r : ℕ) (q : ProjectionRow r)
    (d : RecordVariable →₀ ℕ) (hd : (QRecord h r q).coeff d ≠ 0) :
    totalValence d + 4 * scalarMultiplicity d = 2 * r + 6 := by
  have hval := coefficient_valence_of_weight _ _ (original_QRecord_weight h r q) d hd
  omega

theorem QPoint_coefficient_valence (a : Point) (r : ℕ) (q : ProjectionRow r)
    (d : RecordVariable →₀ ℕ) (hd : (QPoint a r q).coeff d ≠ 0) :
    totalValence d + 4 * scalarMultiplicity d = 2 * r + 6 := by
  have hval := coefficient_valence_of_weight _ _ (QPoint_properties a r q).2.1 d hd
  omega

/-- An actual nonzero Q coefficient uses only the original strictly lower
record orders; the independent scalar variable remains unrestricted. -/
theorem QRecord_record_order_lt (h : Index) (r : ℕ) (q : ProjectionRow r)
    (d : RecordVariable →₀ ℕ) (hd : (QRecord h r q).coeff d ≠ 0)
    (j : ℕ) (z : ProjectionRow j) (hz : d (.inr ⟨j, z⟩) ≠ 0) : j < r := by
  classical
  have hvars : (.inr ⟨j, z⟩ : RecordVariable) ∈ (QRecord h r q).vars :=
    (MvPolynomial.mem_vars_iff_mem_support _).mpr
      ⟨d, MvPolynomial.mem_support_iff.mpr hd, Finsupp.mem_support_iff.mpr hz⟩
  obtain ⟨v, he⟩ := QRecord_vars_lower h r q _ hvars
  rcases v with u | ⟨j', z'⟩
  · cases he
  · have ho := congrArg indexWeight he
    change j'.val = j at ho
    have hj := j'.isLt
    omega

/-- Counts of a GIVEN ordered list. This preserves its order; it does not
choose or reconstruct the recursive ordered expansion from a commutative polynomial. -/
def orderedMonomial {a : ℕ} (z : Fin a → RecordVariable) : RecordVariable →₀ ℕ :=
  ∑ i : Fin a, Finsupp.single (z i) 1

theorem weight_orderedMonomial {a : ℕ} (w : RecordVariable → ℕ) (z : Fin a → RecordVariable) :
    Finsupp.weight w (orderedMonomial z) = ∑ i : Fin a, w (z i) := by
  simp only [orderedMonomial, map_sum, Finsupp.weight_single, one_smul]

theorem totalValence_orderedMonomial {a : ℕ} (z : Fin a → RecordVariable) :
    totalValence (orderedMonomial z) =
      (∑ i : Fin a, leftValence (z i)) + ∑ i : Fin a, rightValence (z i) := by
  rw [totalValence, weight_orderedMonomial, Finset.sum_add_distrib]

theorem scalarMultiplicity_orderedMonomial {a : ℕ} (z : Fin a → RecordVariable) :
    scalarMultiplicity (orderedMonomial z) = ∑ i : Fin a, scalarWeight (z i) := by
  rw [← scalarMultiplicity_weight, weight_orderedMonomial]

/-- This conclusion requires a nonzero coefficient of the SAME aggregated
original Q monomial. It does not assert noncancellation for each ordered summand. -/
theorem QRecord_ordered_valence (h : Index) (r : ℕ) (q : ProjectionRow r)
    {a : ℕ} (z : Fin a → RecordVariable)
    (hz : (QRecord h r q).coeff (orderedMonomial z) ≠ 0) :
    (∑ i : Fin a, leftValence (z i)) + (∑ i : Fin a, rightValence (z i)) +
      4 * scalarMultiplicity (orderedMonomial z) = 2 * r + 6 := by
  have hv := QRecord_coefficient_valence h r q (orderedMonomial z) hz
  rwa [totalValence_orderedMonomial] at hv

/-- The polynomial used above is exactly a full component of the ORIGINAL
positive/negative Q tensor, including the original negative count swap. -/
theorem Qplus_component (U : FreeLists ℂ) (Λ : ℂ) (h : Index) (r : ℕ)
    (a : Fin (r + 5)) (b : Fin (r + 1)) :
    mixedComponent ℂ (r + 4) r a b (Qplus U Λ h r) =
      recordEvaluation U Λ (QRecord h r ((0 : Fin 2), (a, b))) := by
  rw [Qplus, mixedComponent_inverse]

theorem Qminus_component (U : FreeLists ℂ) (Λ : ℂ) (h : Index) (r : ℕ)
    (a : Fin (r + 1)) (b : Fin (r + 5)) :
    mixedComponent ℂ r (r + 4) a b (Qminus U Λ h r) =
      recordEvaluation U Λ (QRecord h r ((1 : Fin 2), (b, a))) := by
  rw [Qminus, mixedComponent_inverse]

end ProjectiveTwistorEinsteinGerms.OriginalQValenceBudget
end
