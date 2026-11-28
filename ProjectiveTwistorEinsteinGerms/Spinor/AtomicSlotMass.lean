module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicShiftObservation
public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicRepresentationTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicSlotMass

open FixedTangent Spinor FixedValenceDiagram FixedValenceAtomicMass FixedValenceShiftAtoms
open AtomicMassTransfer AtomicRepresentationTransport AtomicShiftObservation

variable {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}

/-- The exact coefficient-one original atom shift; all old port ordering is retained. -/
def raisedLeftRepresentation (v : Fin a) (A : Atom p q n m) :
    Atom (Function.update p v (p v + 1)) q (n + 1) m →₀ ℂ := Finsupp.single (raiseLeft A v) 1

def raisedRightRepresentation (v : Fin a) (A : Atom p q n m) :
    Atom p (Function.update q v (q v + 1)) n (m + 1) →₀ ℂ := Finsupp.single (raiseRight A v) 1

theorem raisedLeft_coefficientMass (v : Fin a) (A : Atom p q n m) :
    FiniteAtomicMass.coefficientMass (raisedLeftRepresentation v A) = 1 := by
  rw [raisedLeftRepresentation, coefficientMass_single]
  exact norm_one

theorem raisedRight_coefficientMass (v : Fin a) (A : Atom p q n m) :
    FiniteAtomicMass.coefficientMass (raisedRightRepresentation v A) = 1 := by
  rw [raisedRightRepresentation, coefficientMass_single]
  exact norm_one

theorem raisedLeft_eval (v : Fin a)  (uw : LeftTests p q v) (A : Atom p q n m) :
    (leftObservation p q (n + 1) m v) uw
      (FiniteAtomicMass.synthesis (atomMap (p := (Function.update p v (p v + 1))) (q := q) (n := (n + 1)) (m := m)) ((raisedLeftRepresentation v) A)) =
      (leftShiftObserved p q n m v) uw (atomMap A) := by
  change (leftObservation p q (n + 1) m v) uw
    (FixedValenceDiagram.synthesis _ _ _ _ (Finsupp.single (raiseLeft A v) 1)) = _
  rw [synthesis_single, one_smul]
  exact raiseLeft_actual A v uw.1 uw.2

/-- Same original infimum; the observed slot operation fixes the target uniquely. -/
theorem shiftLeft_mass_le (v : Fin a)  (B : diagramSpan p q n m)
    (T : diagramSpan (Function.update p v (p v + 1)) q (n + 1) m)
    (h : ∀ uw, (leftObservation p q (n + 1) m v) uw T.val = (leftShiftObserved p q n m v) uw B.val) :
    atomicMass T ≤ atomicMass B := by
  have hbound := mass_transfer_of_eval (atomMap (p := p) (q := q) (n := n) (m := m)) (atomMap (p := (Function.update p v (p v + 1))) (q := q) (n := (n + 1)) (m := m))
    (raisedLeftRepresentation v) (leftObservation p q (n + 1) m v) (leftShiftObserved p q n m v)
    (leftObservation_separates p q (n + 1) m v) (raisedLeft_eval v)
    (1 : ℝ) (by positivity) (fun A => (raisedLeft_coefficientMass v A).le) B T h
  simpa only [atomicMass, one_mul] using hbound

/-- Existence and mass bound are DERIVED from finite representations,
not supplied as structure fields or additional raw-transfer assumptions. -/
theorem shiftLeft_exists (v : Fin a)  (B : diagramSpan p q n m) :
    ∃ T : diagramSpan (Function.update p v (p v + 1)) q (n + 1) m,
      (∀ uw, (leftObservation p q (n + 1) m v) uw T.val = (leftShiftObserved p q n m v) uw B.val) ∧
      atomicMass T ≤ atomicMass B := by
  have hex := exists_transfer_of_atoms (atomMap (p := p) (q := q) (n := n) (m := m)) (atomMap (p := (Function.update p v (p v + 1))) (q := q) (n := (n + 1)) (m := m))
    (raisedLeftRepresentation v) (leftObservation p q (n + 1) m v) (leftShiftObserved p q n m v)
    (leftObservation_separates p q (n + 1) m v) (raisedLeft_eval v)
    (1 : ℝ) (by positivity) (fun A => (raisedLeft_coefficientMass v A).le) B
  obtain ⟨T, hT, _⟩ := hex
  let T' : diagramSpan (Function.update p v (p v + 1)) q (n + 1) m := ⟨T.val, T.property⟩
  exact ⟨T', hT, shiftLeft_mass_le v B T' hT⟩

theorem raisedRight_eval (v : Fin a)  (uw : RightTests p q v) (A : Atom p q n m) :
    (rightObservation p q n (m + 1) v) uw
      (FiniteAtomicMass.synthesis (atomMap (p := p) (q := (Function.update q v (q v + 1))) (n := n) (m := (m + 1))) ((raisedRightRepresentation v) A)) =
      (rightShiftObserved p q n m v) uw (atomMap A) := by
  change (rightObservation p q n (m + 1) v) uw
    (FixedValenceDiagram.synthesis _ _ _ _ (Finsupp.single (raiseRight A v) 1)) = _
  rw [synthesis_single, one_smul]
  exact raiseRight_actual A v uw.1 uw.2

/-- Same original infimum; the observed slot operation fixes the target uniquely. -/
theorem shiftRight_mass_le (v : Fin a)  (B : diagramSpan p q n m)
    (T : diagramSpan p (Function.update q v (q v + 1)) n (m + 1))
    (h : ∀ uw, (rightObservation p q n (m + 1) v) uw T.val = (rightShiftObserved p q n m v) uw B.val) :
    atomicMass T ≤ atomicMass B := by
  have hbound := mass_transfer_of_eval (atomMap (p := p) (q := q) (n := n) (m := m)) (atomMap (p := p) (q := (Function.update q v (q v + 1))) (n := n) (m := (m + 1)))
    (raisedRightRepresentation v) (rightObservation p q n (m + 1) v) (rightShiftObserved p q n m v)
    (rightObservation_separates p q n (m + 1) v) (raisedRight_eval v)
    (1 : ℝ) (by positivity) (fun A => (raisedRight_coefficientMass v A).le) B T h
  simpa only [atomicMass, one_mul] using hbound

/-- Existence and mass bound are DERIVED from finite representations,
not supplied as structure fields or additional raw-transfer assumptions. -/
theorem shiftRight_exists (v : Fin a)  (B : diagramSpan p q n m) :
    ∃ T : diagramSpan p (Function.update q v (q v + 1)) n (m + 1),
      (∀ uw, (rightObservation p q n (m + 1) v) uw T.val = (rightShiftObserved p q n m v) uw B.val) ∧
      atomicMass T ≤ atomicMass B := by
  have hex := exists_transfer_of_atoms (atomMap (p := p) (q := q) (n := n) (m := m)) (atomMap (p := p) (q := (Function.update q v (q v + 1))) (n := n) (m := (m + 1)))
    (raisedRightRepresentation v) (rightObservation p q n (m + 1) v) (rightShiftObserved p q n m v)
    (rightObservation_separates p q n (m + 1) v) (raisedRight_eval v)
    (1 : ℝ) (by positivity) (fun A => (raisedRight_coefficientMass v A).le) B
  obtain ⟨T, hT, _⟩ := hex
  let T' : diagramSpan p (Function.update q v (q v + 1)) n (m + 1) := ⟨T.val, T.property⟩
  exact ⟨T', hT, shiftRight_mass_le v B T' hT⟩

theorem leftLeak_eval (v : Fin a) (hn : 0 < n) (uw : LeftTests p q v) (A : Atom p q n m) :
    (leftObservation p q (n - 1) m v) uw
      (FiniteAtomicMass.synthesis (atomMap (p := (Function.update p v (p v + 1))) (q := q) (n := (n - 1)) (m := m)) ((fun A => leftRepresentation A v) A)) =
      (leftLeakObserved p q n m v) uw (atomMap A) := by
  exact (leftLeakage_actual A v uw.1 uw.2 hn).trans
    (leftLeakObserved_eq p q n m v uw (atomMap A) hn).symm

/-- Same original infimum; the observed slot operation fixes the target uniquely. -/
theorem leakLeft_mass_le (v : Fin a) (hn : 0 < n) (B : diagramSpan p q n m)
    (T : diagramSpan (Function.update p v (p v + 1)) q (n - 1) m)
    (h : ∀ uw, (leftObservation p q (n - 1) m v) uw T.val = (leftLeakObserved p q n m v) uw B.val) :
    atomicMass T ≤ (1 / ((n + 1 : ℕ) : ℝ)) * atomicMass B := by
  have hbound := mass_transfer_of_eval (atomMap (p := p) (q := q) (n := n) (m := m)) (atomMap (p := (Function.update p v (p v + 1))) (q := q) (n := (n - 1)) (m := m))
    (fun A => leftRepresentation A v) (leftObservation p q (n - 1) m v) (leftLeakObserved p q n m v)
    (leftObservation_separates p q (n - 1) m v) (leftLeak_eval v hn)
    (1 / ((n + 1 : ℕ) : ℝ)) (by positivity) (fun A => leftRepresentation_mass_le A v hn) B T h
  simpa only [atomicMass, one_mul] using hbound

/-- Existence and mass bound are DERIVED from finite representations,
not supplied as structure fields or additional raw-transfer assumptions. -/
theorem leakLeft_exists (v : Fin a) (hn : 0 < n) (B : diagramSpan p q n m) :
    ∃ T : diagramSpan (Function.update p v (p v + 1)) q (n - 1) m,
      (∀ uw, (leftObservation p q (n - 1) m v) uw T.val = (leftLeakObserved p q n m v) uw B.val) ∧
      atomicMass T ≤ (1 / ((n + 1 : ℕ) : ℝ)) * atomicMass B := by
  have hex := exists_transfer_of_atoms (atomMap (p := p) (q := q) (n := n) (m := m)) (atomMap (p := (Function.update p v (p v + 1))) (q := q) (n := (n - 1)) (m := m))
    (fun A => leftRepresentation A v) (leftObservation p q (n - 1) m v) (leftLeakObserved p q n m v)
    (leftObservation_separates p q (n - 1) m v) (leftLeak_eval v hn)
    (1 / ((n + 1 : ℕ) : ℝ)) (by positivity) (fun A => leftRepresentation_mass_le A v hn) B
  obtain ⟨T, hT, _⟩ := hex
  let T' : diagramSpan (Function.update p v (p v + 1)) q (n - 1) m := ⟨T.val, T.property⟩
  exact ⟨T', hT, leakLeft_mass_le v hn B T' hT⟩

theorem rightLeak_eval (v : Fin a) (hm : 0 < m) (uw : RightTests p q v) (A : Atom p q n m) :
    (rightObservation p q n (m - 1) v) uw
      (FiniteAtomicMass.synthesis (atomMap (p := p) (q := (Function.update q v (q v + 1))) (n := n) (m := (m - 1))) ((fun A => rightRepresentation A v) A)) =
      (rightLeakObserved p q n m v) uw (atomMap A) := by
  exact (rightLeakage_actual A v uw.1 uw.2 hm).trans
    (rightLeakObserved_eq p q n m v uw (atomMap A) hm).symm

/-- Same original infimum; the observed slot operation fixes the target uniquely. -/
theorem leakRight_mass_le (v : Fin a) (hm : 0 < m) (B : diagramSpan p q n m)
    (T : diagramSpan p (Function.update q v (q v + 1)) n (m - 1))
    (h : ∀ uw, (rightObservation p q n (m - 1) v) uw T.val = (rightLeakObserved p q n m v) uw B.val) :
    atomicMass T ≤ (1 / ((m + 1 : ℕ) : ℝ)) * atomicMass B := by
  have hbound := mass_transfer_of_eval (atomMap (p := p) (q := q) (n := n) (m := m)) (atomMap (p := p) (q := (Function.update q v (q v + 1))) (n := n) (m := (m - 1)))
    (fun A => rightRepresentation A v) (rightObservation p q n (m - 1) v) (rightLeakObserved p q n m v)
    (rightObservation_separates p q n (m - 1) v) (rightLeak_eval v hm)
    (1 / ((m + 1 : ℕ) : ℝ)) (by positivity) (fun A => rightRepresentation_mass_le A v hm) B T h
  simpa only [atomicMass, one_mul] using hbound

/-- Existence and mass bound are DERIVED from finite representations,
not supplied as structure fields or additional raw-transfer assumptions. -/
theorem leakRight_exists (v : Fin a) (hm : 0 < m) (B : diagramSpan p q n m) :
    ∃ T : diagramSpan p (Function.update q v (q v + 1)) n (m - 1),
      (∀ uw, (rightObservation p q n (m - 1) v) uw T.val = (rightLeakObserved p q n m v) uw B.val) ∧
      atomicMass T ≤ (1 / ((m + 1 : ℕ) : ℝ)) * atomicMass B := by
  have hex := exists_transfer_of_atoms (atomMap (p := p) (q := q) (n := n) (m := m)) (atomMap (p := p) (q := (Function.update q v (q v + 1))) (n := n) (m := (m - 1)))
    (fun A => rightRepresentation A v) (rightObservation p q n (m - 1) v) (rightLeakObserved p q n m v)
    (rightObservation_separates p q n (m - 1) v) (rightLeak_eval v hm)
    (1 / ((m + 1 : ℕ) : ℝ)) (by positivity) (fun A => rightRepresentation_mass_le A v hm) B
  obtain ⟨T, hT, _⟩ := hex
  let T' : diagramSpan p (Function.update q v (q v + 1)) n (m - 1) := ⟨T.val, T.property⟩
  exact ⟨T', hT, leakRight_mass_le v hm B T' hT⟩

end ProjectiveTwistorEinsteinGerms.AtomicSlotMass
end
