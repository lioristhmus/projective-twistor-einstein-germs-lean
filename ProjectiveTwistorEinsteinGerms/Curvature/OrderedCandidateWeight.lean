module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedCandidateWords
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalQValenceBudget

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedCandidateWeight

open FixedTangent PlaneWaves Spinor HighestCurvature OrderZeroCurvature FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion OriginalRecordPointHorizontal
open OriginalCandidateWeightedHomogeneity OrderedWordExpansion OrderedCandidateWords
open OriginalQValenceBudget
open scoped BigOperators

theorem record_atom (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 2) (atom (.inr ⟨r, q⟩)) :=
  homogeneous_atom recordWeight (.inr ⟨r, q⟩)

theorem cosmological_atom : Homogeneous recordWeight 2 (atom (.inl ())) :=
  homogeneous_atom recordWeight (.inl ())

theorem correction_weight (F : RawFamilyWords)
    (hF : ∀ w a b c d, Homogeneous recordWeight (w.length + 2) (F w a b c d))
    (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    Homogeneous recordWeight (pre.length + suf.length + 4) (correctionWord F pre suf a b q) := by
  apply homogeneous_substitute
    (fun z : OrderedCurvature.Variable => F z.derivatives (z.slots 0) (z.slots 1) (z.slots 2) (z.slots 3))
    ?_ (OrderedRawCurvatureWords.correction_jet_weight pre suf a b q)
  intro z
  simpa only [OrderedRawCurvatureWords.grade, Nat.one_mul] using
    hF z.derivatives (z.slots 0) (z.slots 1) (z.slots 2) (z.slots 3)

theorem rightHandSide_weight (r : ℕ) (F : RawFamilyWords)
    (hF : ∀ w a b c d, Homogeneous recordWeight (w.length + 2) (F w a b c d))
    (row : Row r) : Homogeneous recordWeight (r + 2) (rightHandSideWord r F row) := by
  rcases row with ar | row
  · exact homogeneous_nil recordWeight _
  rcases row with ⟨v, b, c⟩ | row
  · by_cases hr : r = 0
    · subst r
      exact homogeneous_scale _ cosmological_atom
    · simpa only [rightHandSideWord, ite_eq_right hr] using homogeneous_nil recordWeight (r + 2)
  rcases row with br | row
  · exact homogeneous_nil recordWeight _
  rcases row with ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · have hc := correction_weight F hF (List.ofFn pre) (List.ofFn suf) a b q
    have he : (List.ofFn pre).length + (List.ofFn suf).length + 4 = r + 2 := by
      simp only [List.length_ofFn]
      have hp := ps.property
      omega
    rwa [he] at hc
  · apply homogeneous_append (record_atom r (t, k))
    cases r with
    | zero => exact homogeneous_scale _ cosmological_atom
    | succ r =>
        have hz : coefficientMap (r + 1) (scalarJet (r + 1) 1)
            (.inr (.inr (.inr (.inr (t, k))))) = 0 := by
          simp only [scalarJet, map_zero, Pi.zero_apply]
        rw [hz]
        exact homogeneous_scale_zero recordWeight _ _

theorem synthesis_weight (r n : ℕ) (b : Row r → RecordWords)
    (hb : ∀ row, Homogeneous recordWeight n (b row))
    (v : Fin r → Index) (a c d e : Index) :
    Homogeneous recordWeight n (synthesisWord r b v a c d e) := by
  classical
  let _ := Fintype.ofFinite (Row r)
  apply homogeneous_finiteSum
  intro row
  exact homogeneous_scale _ (hb row)

/-- Termwise induction through the SAME rank replacement and fixed matrix;
no support statement of a collected polynomial is used. -/
theorem stage_weight (r : ℕ) : ∀ w a b c d,
    Homogeneous recordWeight (w.length + 2) (stageWord r w a b c d) := by
  induction r with
  | zero => intro w a b c d; exact homogeneous_nil recordWeight _
  | succ r ih =>
      intro w a b c d
      change Homogeneous recordWeight (w.length + 2)
        (replaceTopWord r (stageWord r)
          (synthesisWord r (rightHandSideWord r (stageWord r))) w a b c d)
      by_cases hw : w.length = r
      · simp only [replaceTopWord, dite_eq_left hw]
        have hc := synthesis_weight r (r + 2) _ (rightHandSide_weight r (stageWord r) ih)
          (OrderedCurvature.tupleOfWord w hw) a b c d
        simpa only [hw] using hc
      · simp only [replaceTopWord, dite_eq_right hw]
        exact ih w a b c d

theorem candidate_weight (r : ℕ) (v : Fin r → Index) (a b c d : Index) :
    Homogeneous recordWeight (r + 2) (candidateWord r v a b c d) :=
  synthesis_weight r (r + 2) _ (rightHandSide_weight r (stageWord r) (stage_weight r)) v a b c d

theorem coefficient_weight (r n : ℕ) (J : JetWords r)
    (hJ : ∀ v a b c d, Homogeneous recordWeight n (J v a b c d)) (row : Row r) :
    Homogeneous recordWeight n (coefficientWord r J row) := by
  apply homogeneous_finiteSum
  intro v
  apply homogeneous_finiteSum
  intro a
  apply homogeneous_finiteSum
  intro b
  apply homogeneous_finiteSum
  intro c
  apply homogeneous_finiteSum
  intro d
  exact homogeneous_scale _ (hJ v a b c d)

theorem generator_weight (h : Index) (z : RecordVariable) :
    Homogeneous recordWeight (recordWeight z + 1) (generatorWord h z) := by
  rcases z with u | ⟨r, q⟩
  · exact homogeneous_nil recordWeight _
  · have hc := coefficient_weight r (r + 3)
        (fun v => candidateWord (r + 1) (Fin.cons h v))
        (fun v a b c d => by
          simpa only [Nat.add_assoc] using candidate_weight (r + 1) (Fin.cons h v) a b c d)
        (.inr (.inr (.inr (.inr q))))
    simpa only [generatorWord, recordWeight, Nat.add_assoc] using hc

theorem horizontal_weight (h : Index) {n : ℕ} {P : RecordWords}
    (hP : Homogeneous recordWeight n P) :
    Homogeneous recordWeight (n + 1) (horizontalWord h P) :=
  homogeneous_derive (generatorWord h) (generator_weight h) hP

theorem leading_weight (h : Index) (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 3) (leadingWord h r q) := by
  unfold leadingWord
  split_ifs
  · simpa only [recordWeight, Nat.add_assoc] using
      homogeneous_atom recordWeight (.inr ⟨r + 1,
        (q.1, (insertCount h.2 q.2.1, insertCount h.1 q.2.2))⟩ : RecordVariable)
  · simpa only [recordWeight, Nat.add_assoc] using
      homogeneous_atom recordWeight (.inr ⟨r + 1,
        (q.1, (insertCount h.1 q.2.1, insertCount h.2 q.2.2))⟩ : RecordVariable)

/-- EVERY individual nonzero ordered Q term has the correct weight before
any coefficient collection, including terms that cancel after aggregation. -/
theorem Q_weight (h : Index) (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 3) (QWord h r q) := by
  have hg : Homogeneous recordWeight (r + 3) (generatorWord h (.inr ⟨r, q⟩)) := by
    simpa only [recordWeight, Nat.add_assoc] using generator_weight h (.inr ⟨r, q⟩)
  exact homogeneous_subtract hg (leading_weight h r q)

theorem Q_term_weight (h : Index) (r : ℕ) (q : ProjectionRow r)
    (t : ℂ × List RecordVariable) (ht : t ∈ QWord h r q) (hc : t.1 ≠ 0) :
    wordWeight recordWeight t.2 = r + 3 := Q_weight h r q t ht hc

def wordSpinValence : List RecordVariable → ℕ
  | [] => 0
  | z :: v => leftValence z + rightValence z + wordSpinValence v

def wordScalarCount : List RecordVariable → ℕ
  | [] => 0
  | z :: v => scalarWeight z + wordScalarCount v

theorem word_valence_identity (v : List RecordVariable) :
    wordSpinValence v + 4 * wordScalarCount v = 2 * wordWeight recordWeight v := by
  induction v with
  | nil => rfl
  | cons z v ih =>
      have hz := variable_valence z
      change (leftValence z + rightValence z + wordSpinValence v) +
        4 * (scalarWeight z + wordScalarCount v) = 2 * (recordWeight z + wordWeight recordWeight v)
      omega

/-- Actual constructed candidate/Q words satisfy the original input-valence
budget BEFORE collection, even when the aggregated monomial coefficient is zero. -/
theorem Q_term_valence (h : Index) (r : ℕ) (q : ProjectionRow r)
    (t : ℂ × List RecordVariable) (ht : t ∈ QWord h r q) (hc : t.1 ≠ 0) :
    wordSpinValence t.2 + 4 * wordScalarCount t.2 = 2 * r + 6 := by
  have hv := word_valence_identity t.2
  rw [Q_term_weight h r q t ht hc] at hv
  omega

def QPointWord (a : Point) (r : ℕ) (q : ProjectionRow r) : RecordWords :=
  finiteSum (fun h : Index => scale (a h) (QWord h r q))

theorem aggregate_QPoint (a : Point) (r : ℕ) (q : ProjectionRow r) :
    aggregate (QPointWord a r q) = QPoint a r q := by
  change evaluate MvPolynomial.X (finiteSum _) = _
  rw [evaluate_finiteSum]
  unfold QPoint
  apply Finset.sum_congr rfl
  intro h _
  rw [evaluate_scale]
  change a h • aggregate (QWord h r q) = _
  rw [aggregate_Q]

theorem QPoint_weight (a : Point) (r : ℕ) (q : ProjectionRow r) :
    Homogeneous recordWeight (r + 3) (QPointWord a r q) :=
  homogeneous_finiteSum _ (fun h => homogeneous_scale (a h) (Q_weight h r q))

theorem QPoint_term_valence (a : Point) (r : ℕ) (q : ProjectionRow r)
    (t : ℂ × List RecordVariable) (ht : t ∈ QPointWord a r q) (hc : t.1 ≠ 0) :
    wordSpinValence t.2 + 4 * wordScalarCount t.2 = 2 * r + 6 := by
  have hv := word_valence_identity t.2
  have hw := QPoint_weight a r q t ht hc
  rw [hw] at hv
  omega

end ProjectiveTwistorEinsteinGerms.OrderedCandidateWeight
end
