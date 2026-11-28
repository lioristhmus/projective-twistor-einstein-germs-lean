module

public import ProjectiveTwistorEinsteinGerms.Curvature.RecursiveCandidate

/-!
# Actual coefficient polynomials evaluating to the original recursive candidate

Variables are the numerical cosmological parameter and the original two
canonical mixed records at each order. The constant left inverse is extended
by its values on the finite row basis. No large matrix or polynomial is
enumerated. General source consistency is not inferred from polynomiality.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteCurvature

open FixedTangent Spinor OrderZeroCurvature HighestCurvature OrderedCurvature
open scoped BigOperators

abbrev RecordVariable := Unit ⊕ (Σ r : ℕ, ProjectionRow r)
abbrev RecordPolynomial := MvPolynomial RecordVariable ℂ
abbrev PolynomialRawFamily := List Index → Index → Index → Index → Index → RecordPolynomial
abbrev PolynomialJet (r : ℕ) := (Fin r → Index) → Index → Index → Index → Index → RecordPolynomial

def recordAssignment (U : FreeLists ℂ) (Λ : ℂ) : RecordVariable → ℂ
  | .inl _ => Λ
  | .inr ⟨r, t, k⟩ => if t != 0 then mixedComponent ℂ r (r + 4) k.2 k.1 (U r).2
      else mixedComponent ℂ (r + 4) r k.1 k.2 (U r).1

def recordEvaluation (U : FreeLists ℂ) (Λ : ℂ) : RecordPolynomial →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (recordAssignment U Λ)

def cosmologicalVariable : RecordPolynomial := MvPolynomial.X (.inl ())

def originalRecordVariable (r : ℕ) (q : ProjectionRow r) : RecordPolynomial :=
  MvPolynomial.X (.inr ⟨r, q⟩)

def evaluatePolynomialRaw (U : FreeLists ℂ) (Λ : ℂ) (F : PolynomialRawFamily) : RawFamily :=
  fun w a b c d => recordEvaluation U Λ (F w a b c d)

def evaluatePolynomialJet (U : FreeLists ℂ) (Λ : ℂ) {r : ℕ} (J : PolynomialJet r) : Jet r :=
  fun v a b c d => recordEvaluation U Λ (J v a b c d)

def substituteRaw (F : PolynomialRawFamily) : Poly →ₐ[ℂ] RecordPolynomial :=
  MvPolynomial.aeval (fun x => F x.derivatives (x.slots 0) (x.slots 1) (x.slots 2) (x.slots 3))

theorem evaluate_substituteRaw (U : FreeLists ℂ) (Λ : ℂ) (F : PolynomialRawFamily) (p : Poly) :
    recordEvaluation U Λ (substituteRaw F p) = evaluate (evaluatePolynomialRaw U Λ F) p := by
  change recordEvaluation U Λ (MvPolynomial.aeval _ p) = MvPolynomial.aeval _ p
  exact MvPolynomial.comp_aeval_apply
    (fun x : Variable => F x.derivatives (x.slots 0) (x.slots 1) (x.slots 2) (x.slots 3))
    (recordEvaluation U Λ) p

theorem scalarJet_smul (r : ℕ) (Λ : ℂ) : scalarJet r Λ = Λ • scalarJet r 1 := by
  cases r with
  | zero =>
    funext v a b c d
    change (Λ / 3) * (metric a d * metric b c - metric b d * metric a c) =
      Λ * ((1 / 3) * (metric a d * metric b c - metric b d * metric a c))
    ring
  | succ n => simp only [scalarJet, smul_zero]

def polynomialRightHandSide (r : ℕ) (F : PolynomialRawFamily) : Row r → RecordPolynomial
  | .inl _ => 0
  | .inr (.inl (_, b, c)) =>
      if r = 0 then cosmologicalVariable * MvPolynomial.C (metric b c) else 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl ⟨_, pre, suf, a, b, q⟩))) =>
      substituteRaw F (correction (List.ofFn pre) (List.ofFn suf) a b q)
  | .inr (.inr (.inr (.inr (t, k)))) => originalRecordVariable r (t, k) +
      cosmologicalVariable * MvPolynomial.C
        (coefficientMap r (scalarJet r 1) (.inr (.inr (.inr (.inr (t, k))))))

theorem evaluate_polynomialRightHandSide (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (F : PolynomialRawFamily) :
    (fun row => recordEvaluation U Λ (polynomialRightHandSide r F row)) =
      rightHandSide r Λ (evaluatePolynomialRaw U Λ F) (U r).1 (U r).2 := by
  funext row
  rcases row with ar | row
  · simp only [polynomialRightHandSide, rightHandSide, map_zero]
  rcases row with ⟨v, b, c⟩ | row
  · by_cases hr : r = 0 <;>
      simp [polynomialRightHandSide, rightHandSide, hr, cosmologicalVariable,
        recordEvaluation, recordAssignment]
  rcases row with br | row
  · simp only [polynomialRightHandSide, rightHandSide, map_zero]
  rcases row with ⟨ps, pre, suf, a, b, q⟩ | ⟨t, k⟩
  · exact evaluate_substituteRaw U Λ F _
  · simp only [polynomialRightHandSide, rightHandSide, map_add, map_mul,
      originalRecordVariable, cosmologicalVariable, recordEvaluation,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, recordAssignment]
    change (if t != 0 then mixedComponent ℂ r (r + 4) k.2 k.1 (U r).2
        else mixedComponent ℂ (r + 4) r k.1 k.2 (U r).1) +
      Λ * coefficientMap r (scalarJet r 1) (.inr (.inr (.inr (.inr (t, k))))) = _
    simp only [scalarJet_smul r Λ, map_smul, Pi.smul_apply, smul_eq_mul]

private theorem sum_basis_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℂ) :
    (∑ i, b i • Pi.single i (1 : ℂ)) = b := by
  classical
  funext j
  simp [Pi.single_apply]

theorem leftInverse_coordinates (r : ℕ) (b : Row r → ℂ) (v : Fin r → Index)
    (a c d e : Index) :
    constantLeftInverse r b v a c d e =
      (letI := Classical.decEq (Row r); letI := Fintype.ofFinite (Row r)
        ∑ row, b row * constantLeftInverse r (Pi.single row (1 : ℂ)) v a c d e) := by
  classical
  let _ := Fintype.ofFinite (Row r)
  change constantLeftInverse r b v a c d e =
    ∑ row, b row * constantLeftInverse r (Pi.single row (1 : ℂ)) v a c d e
  calc
    _ = constantLeftInverse r (∑ row, b row • Pi.single row (1 : ℂ)) v a c d e := by
      rw [sum_basis_decomposition]
    _ = _ := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

def polynomialSynthesis (r : ℕ) (b : Row r → RecordPolynomial) : PolynomialJet r := by
  classical
  letI := Fintype.ofFinite (Row r)
  exact fun v a c d e => ∑ row, b row *
    MvPolynomial.C (constantLeftInverse r (Pi.single row (1 : ℂ)) v a c d e)

theorem evaluate_polynomialSynthesis (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (b : Row r → RecordPolynomial) :
    evaluatePolynomialJet U Λ (polynomialSynthesis r b) =
      constantLeftInverse r (fun row => recordEvaluation U Λ (b row)) := by
  classical
  let _ := Fintype.ofFinite (Row r)
  funext v a c d e
  change recordEvaluation U Λ (polynomialSynthesis r b v a c d e) = _
  rw [leftInverse_coordinates]
  simp [polynomialSynthesis, recordEvaluation]

theorem replaceTop_apply (r : ℕ) (F : RawFamily) (J : Jet r) (w : List Index) :
    replaceTop r F J w = if h : w.length = r then J (tupleOfWord w h) else F w := by
  by_cases h : w.length = r
  · simp only [dite_eq_left h]
    funext a b c d
    change F w a b c d + liftTop (J - atOrderJet r F) w a b c d = _
    simp only [liftTop, dite_eq_left h, Pi.sub_apply, atOrderJet, ofFn_tupleOfWord]
    ring
  · simp only [dite_eq_right h]
    funext a b c d
    change F w a b c d + liftTop (J - atOrderJet r F) w a b c d = _
    simp only [liftTop, dite_eq_right h, Pi.zero_apply, add_zero]

def polynomialReplaceTop (r : ℕ) (F : PolynomialRawFamily) (J : PolynomialJet r) :
    PolynomialRawFamily := fun w => if h : w.length = r then J (tupleOfWord w h) else F w

theorem evaluate_polynomialReplaceTop (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (F : PolynomialRawFamily) (J : PolynomialJet r) :
    evaluatePolynomialRaw U Λ (polynomialReplaceTop r F J) =
      replaceTop r (evaluatePolynomialRaw U Λ F) (evaluatePolynomialJet U Λ J) := by
  funext w a b c d
  rw [replaceTop_apply]
  by_cases h : w.length = r <;>
    simp [polynomialReplaceTop, evaluatePolynomialRaw, evaluatePolynomialJet, h]

def polynomialStage : ℕ → PolynomialRawFamily
  | 0 => 0
  | r + 1 => polynomialReplaceTop r (polynomialStage r)
      (polynomialSynthesis r (polynomialRightHandSide r (polynomialStage r)))

def polynomialCandidate (r : ℕ) : PolynomialJet r :=
  polynomialSynthesis r (polynomialRightHandSide r (polynomialStage r))

theorem evaluate_polynomialStage (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    evaluatePolynomialRaw U Λ (polynomialStage r) = candidateStage U Λ r := by
  induction r with
  | zero =>
    funext w a b c d
    exact map_zero (recordEvaluation U Λ)
  | succ r ih =>
    change evaluatePolynomialRaw U Λ (polynomialReplaceTop r (polynomialStage r)
      (polynomialSynthesis r (polynomialRightHandSide r (polynomialStage r)))) =
      replaceTop r (candidateStage U Λ r)
        (affineCandidate r Λ (candidateStage U Λ r) (U r).1 (U r).2)
    simp only [evaluate_polynomialReplaceTop, evaluate_polynomialSynthesis,
      evaluate_polynomialRightHandSide, ih, affineCandidate]

theorem evaluate_polynomialCandidate (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    evaluatePolynomialJet U Λ (polynomialCandidate r) = candidateJet U Λ r := by
  unfold polynomialCandidate candidateJet affineCandidate
  rw [evaluate_polynomialSynthesis, evaluate_polynomialRightHandSide, evaluate_polynomialStage]

end ProjectiveTwistorEinsteinGerms.FiniteCurvature
