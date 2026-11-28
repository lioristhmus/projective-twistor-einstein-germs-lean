module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedWordSubstitution
public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedRawCurvatureWords
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OrderedCandidateWords

open FixedTangent Spinor HighestCurvature OrderZeroCurvature FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalRecordHorizontal OriginalHorizontalHighestInsertion
open OrderedWordExpansion
open scoped BigOperators

abbrev RecordWords := Expansion RecordVariable
abbrev RawFamilyWords := List Index → Index → Index → Index → Index → RecordWords
abbrev JetWords (r : ℕ) := (Fin r → Index) → Index → Index → Index → Index → RecordWords
abbrev aggregate (P : RecordWords) : RecordPolynomial := evaluate MvPolynomial.X P

def aggregateRaw (F : RawFamilyWords) : PolynomialRawFamily :=
  fun w a b c d => aggregate (F w a b c d)

def aggregateJet {r : ℕ} (J : JetWords r) : PolynomialJet r :=
  fun v a b c d => aggregate (J v a b c d)

/-- Substitution into the ORIGINAL all-slot curvature correction, preserving
every ordered inner block in the original factor position. -/
def correctionWord (F : RawFamilyWords) (pre suf : List Index) (a b : Index) (q : Fin 4 → Index) :
    RecordWords :=
  substitute (fun z : OrderedCurvature.Variable =>
    F z.derivatives (z.slots 0) (z.slots 1) (z.slots 2) (z.slots 3))
    (OrderedRawCurvatureWords.correctionWord pre suf a b q)

theorem aggregate_correction (F : RawFamilyWords) (pre suf : List Index)
    (a b : Index) (q : Fin 4 → Index) :
    aggregate (correctionWord F pre suf a b q) =
      substituteRaw (aggregateRaw F) (OrderedCurvature.correction pre suf a b q) := by
  change evaluate MvPolynomial.X (substitute _ _) = _
  rw [evaluate_substitute]
  let g := substituteRaw (aggregateRaw F)
  have hm := map_evaluate g
    (MvPolynomial.X : OrderedCurvature.Variable → OrderedCurvature.Poly)
    (OrderedRawCurvatureWords.correctionWord pre suf a b q)
  calc
    _ = g (evaluate MvPolynomial.X (OrderedRawCurvatureWords.correctionWord pre suf a b q)) := by
      simpa only [g, substituteRaw, MvPolynomial.aeval_X, aggregateRaw, aggregate] using hm.symm
    _ = _ := congrArg g (OrderedRawCurvatureWords.aggregate_correction pre suf a b q)

def rightHandSideWord (r : ℕ) (F : RawFamilyWords) : Row r → RecordWords
  | .inl _ => []
  | .inr (.inl (_, b, c)) => if r = 0 then scale (metric b c) (atom (.inl ())) else []
  | .inr (.inr (.inl _)) => []
  | .inr (.inr (.inr (.inl ⟨_, pre, suf, a, b, q⟩))) =>
      correctionWord F (List.ofFn pre) (List.ofFn suf) a b q
  | .inr (.inr (.inr (.inr (t, k)))) => atom (.inr ⟨r, (t, k)⟩) ++
      scale (coefficientMap r (scalarJet r 1) (.inr (.inr (.inr (.inr (t, k)))))) (atom (.inl ()))

theorem aggregate_rightHandSide (r : ℕ) (F : RawFamilyWords) :
    (fun row => aggregate (rightHandSideWord r F row)) =
      polynomialRightHandSide r (aggregateRaw F) := by
  funext row
  rcases row with ar | row
  · rfl
  rcases row with ⟨v, b, c⟩ | row
  · by_cases hr : r = 0 <;>
      simp [rightHandSideWord, polynomialRightHandSide, hr, aggregate, evaluate_scale,
        evaluate_atom, cosmologicalVariable, ← MvPolynomial.C_mul', mul_comm, evaluate]
  rcases row with br | row
  · rfl
  rcases row with ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · exact aggregate_correction F (List.ofFn pre) (List.ofFn suf) a b q
  · simp only [rightHandSideWord, polynomialRightHandSide, aggregate, evaluate_append,
      evaluate_atom, evaluate_scale, originalRecordVariable, cosmologicalVariable,
      ← MvPolynomial.C_mul', mul_comm]

/-- The SAME fixed constant left inverse, on the SAME finite row basis.
Only coefficient lists replace the commutative polynomial values. -/
def synthesisWord (r : ℕ) (b : Row r → RecordWords) : JetWords r := by
  classical
  letI := Fintype.ofFinite (Row r)
  exact fun v a c d e => finiteSum (fun row : Row r =>
    scale (constantLeftInverse r (Pi.single row (1 : ℂ)) v a c d e) (b row))

theorem aggregate_synthesis (r : ℕ) (b : Row r → RecordWords) :
    aggregateJet (synthesisWord r b) = polynomialSynthesis r (fun row => aggregate (b row)) := by
  classical
  let _ := Fintype.ofFinite (Row r)
  funext v a c d e
  unfold aggregateJet synthesisWord polynomialSynthesis aggregate
  rw [evaluate_finiteSum]
  apply Finset.sum_congr rfl
  intro row _
  rw [evaluate_scale]
  exact MvPolynomial.C_mul'.symm.trans (mul_comm _ _)

def replaceTopWord (r : ℕ) (F : RawFamilyWords) (J : JetWords r) : RawFamilyWords :=
  fun w => if h : w.length = r then J (OrderedCurvature.tupleOfWord w h) else F w

def stageWord : ℕ → RawFamilyWords
  | 0 => fun _ _ _ _ _ => []
  | r + 1 => replaceTopWord r (stageWord r) (synthesisWord r (rightHandSideWord r (stageWord r)))

def candidateWord (r : ℕ) : JetWords r :=
  synthesisWord r (rightHandSideWord r (stageWord r))

theorem aggregate_replaceTop (r : ℕ) (F : RawFamilyWords) (J : JetWords r) :
    aggregateRaw (replaceTopWord r F J) = polynomialReplaceTop r (aggregateRaw F) (aggregateJet J) := by
  funext w a b c d
  by_cases h : w.length = r <;>
    simp [replaceTopWord, polynomialReplaceTop, aggregateRaw, aggregateJet, h]

theorem aggregate_stage (r : ℕ) : aggregateRaw (stageWord r) = polynomialStage r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change aggregateRaw (replaceTopWord r (stageWord r)
        (synthesisWord r (rightHandSideWord r (stageWord r)))) =
          polynomialReplaceTop r (polynomialStage r)
            (polynomialSynthesis r (polynomialRightHandSide r (polynomialStage r)))
      rw [aggregate_replaceTop, aggregate_synthesis, aggregate_rightHandSide, ih]

theorem aggregate_candidate (r : ℕ) : aggregateJet (candidateWord r) = polynomialCandidate r := by
  change aggregateJet (synthesisWord r (rightHandSideWord r (stageWord r))) =
    polynomialSynthesis r (polynomialRightHandSide r (polynomialStage r))
  rw [aggregate_synthesis, aggregate_rightHandSide, aggregate_stage]

/-- Original row projection, with its actual component coefficients, all
ordered derivative tuples and all four curvature positions. -/
def coefficientWord (r : ℕ) (J : JetWords r) (row : Row r) : RecordWords :=
  finiteSum (fun v : Fin r → Index => finiteSum (fun a : Index => finiteSum (fun b : Index =>
    finiteSum (fun c : Index => finiteSum (fun d : Index =>
      scale (coefficientMap r
        (Pi.single v (Pi.single a (Pi.single b (Pi.single c (Pi.single d (1 : ℂ)))))) row)
        (J v a b c d))))))

theorem aggregate_coefficient (r : ℕ) (J : JetWords r) (row : Row r) :
    aggregate (coefficientWord r J row) = coefficientMapPolynomial r (aggregateJet J) row := by
  classical
  unfold coefficientWord coefficientMapPolynomial aggregateJet aggregate
  simp only [evaluate_finiteSum, evaluate_scale]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact MvPolynomial.C_mul'.symm.trans (mul_comm _ _)

def generatorWord (h : Index) : RecordVariable → RecordWords
  | .inl _ => []
  | .inr ⟨r, q⟩ => coefficientWord r
      (fun v => candidateWord (r + 1) (Fin.cons h v)) (.inr (.inr (.inr (.inr q))))

theorem aggregate_generator (h : Index) (z : RecordVariable) :
    aggregate (generatorWord h z) = HRecord h (MvPolynomial.X z) := by
  rcases z with u | ⟨r, q⟩
  · simp [generatorWord, aggregate, evaluate, HRecord]
  · change aggregate (coefficientWord r (fun v => candidateWord (r + 1) (Fin.cons h v))
      (.inr (.inr (.inr (.inr q))))) = _
    rw [aggregate_coefficient]
    have hj : aggregateJet (fun v => candidateWord (r + 1) (Fin.cons h v)) =
        (fun v => polynomialCandidate (r + 1) (Fin.cons h v)) := by
      funext v a b c d
      exact congrFun (congrFun (congrFun (congrFun (congrFun
        (aggregate_candidate (r + 1)) (Fin.cons h v)) a) b) c) d
    rw [hj]
    exact (HRecord_originalRecordVariable h r q).symm

def leadingWord (h : Index) (r : ℕ) (q : ProjectionRow r) : RecordWords :=
  if q.1 != 0 then atom (.inr ⟨r + 1,
    (q.1, (insertCount h.2 q.2.1, insertCount h.1 q.2.2))⟩)
  else atom (.inr ⟨r + 1, (q.1, (insertCount h.1 q.2.1, insertCount h.2 q.2.2))⟩)

theorem aggregate_leading (h : Index) (r : ℕ) (q : ProjectionRow r) :
    aggregate (leadingWord h r q) = leadingRecord h r q := by
  unfold leadingWord leadingRecord
  split_ifs <;> exact evaluate_atom MvPolynomial.X _

def horizontalWord (h : Index) (P : RecordWords) : RecordWords := derive (generatorWord h) P

theorem aggregate_horizontal (h : Index) (P : RecordWords) :
    aggregate (horizontalWord h P) = HRecord h (aggregate P) :=
  evaluate_derive MvPolynomial.X (generatorWord h) (HRecord h) (aggregate_generator h) P

/-- Constructed from the actual generator and its SAME coefficient-one
highest-input term. It is not a chosen ordered lift of a collected polynomial. -/
def QWord (h : Index) (r : ℕ) (q : ProjectionRow r) : RecordWords :=
  subtract (generatorWord h (.inr ⟨r, q⟩)) (leadingWord h r q)

theorem aggregate_Q (h : Index) (r : ℕ) (q : ProjectionRow r) :
    aggregate (QWord h r q) = QRecord h r q := by
  change evaluate MvPolynomial.X (subtract _ _) = _
  rw [evaluate_subtract]
  change aggregate (generatorWord h (.inr ⟨r, q⟩)) - aggregate (leadingWord h r q) = _
  unfold QRecord originalRecordVariable
  rw [aggregate_generator, aggregate_leading]

end ProjectiveTwistorEinsteinGerms.OrderedCandidateWords
end
