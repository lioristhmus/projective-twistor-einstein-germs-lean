module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualCoefficientSubstitution

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicOutputTransport

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceShiftAtoms
open BiTensorDiagonal AtomicShiftObservation AtomicMassTransfer AtomicRepresentationTransport
open ContractionOutputDegree ActualFirstOpening DiagramBlockEmbedding
open scoped BigOperators

/-- Only proved output-rank equalities are transported. The actual
graphs, owners, port order, input valences and all tensor normalizations stay. -/
def castAtom {a : ℕ} {p q : Fin a → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (A : Atom p q n m) : Atom p q n' m' where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges
  left := A.left
  right := A.right
  left_valid := A.left_valid
  right_valid := A.right_valid
  left_loopFree := A.left_loopFree
  right_loopFree := A.right_loopFree
  left_output := A.left_output.trans hn
  right_output := A.right_output.trans hm

theorem castAtom_joint {a : ℕ} {p q : Fin a → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (A : Atom p q n m) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal n' m' (atomMap (castAtom hn hm A) U) = jointDiagonal n m (atomMap A U) :=
  (joint_atomMap (castAtom hn hm A) U).trans (joint_atomMap A U).symm

def representation {a : ℕ} {p q : Fin a → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (A : Atom p q n m) : Atom p q n' m' →₀ ℂ :=
  Finsupp.single (castAtom hn hm A) 1

theorem representation_mass {a : ℕ} {p q : Fin a → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (A : Atom p q n m) :
    FiniteAtomicMass.coefficientMass (representation hn hm A) = 1 := by
  rw [representation, coefficientMass_single]
  exact norm_one

def transportRep {a : ℕ} {p q : Fin a → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (c : Atom p q n m →₀ ℂ) : Atom p q n' m' →₀ ℂ :=
  transport (representation hn hm) c

theorem transportRep_mass_le {a : ℕ} {p q : Fin a → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (c : Atom p q n m →₀ ℂ) :
    FiniteAtomicMass.coefficientMass (transportRep hn hm c) ≤ FiniteAtomicMass.coefficientMass c := by
  have h := coefficientMass_transport_le (representation hn hm) (1 : ℝ)
    (fun A => (representation_mass hn hm A).le) c
  simpa only [transportRep, one_mul] using h

theorem representation_eval {a : ℕ} {p q : Fin a → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (U : ∀ i, MixedInput ℂ (p i) (q i)) (A : Atom p q n m) :
    coefficientEval p q n' m' U
      (FiniteAtomicMass.synthesis atomMap (representation hn hm A)) =
      coefficientEval p q n m U (atomMap A) := by
  change jointDiagonal _ _ (FixedValenceDiagram.synthesis _ _ _ _
    (Finsupp.single (castAtom hn hm A) 1) U) = _
  rw [synthesis_single, one_smul]
  exact castAtom_joint hn hm A U

theorem transportRep_eval {a : ℕ} {p q : Fin a → ℕ} {n m n' m' : ℕ}
    (hn : n = n') (hm : m = m') (U : ∀ i, MixedInput ℂ (p i) (q i))
    (c : Atom p q n m →₀ ℂ) :
    coefficientEval p q n' m' U (FiniteAtomicMass.synthesis atomMap (transportRep hn hm c)) =
      coefficientEval p q n m U (FiniteAtomicMass.synthesis atomMap c) :=
  eval_transport _ _ (representation hn hm) (coefficientEval p q n' m' U)
    (coefficientEval p q n m U) (representation_eval hn hm U) c

theorem left_position_balance {a : ℕ} {P Q : Fin (a + 1) → ℕ} {L R : ℕ}
    (A : Atom P Q L R) (v : Fin (a + 1)) (N : ℕ) (hp : P v = N) :
    L + 2 * A.leftEdges = (∑ i : Fin a, P (v.succAbove i)) + N := by
  have h := outputDegree_balance A.left P A.left_valid
  rw [← actual_output_rank, A.left_output, Fin.sum_univ_succAbove _ v, hp] at h
  omega

theorem right_position_balance {a : ℕ} {P Q : Fin (a + 1) → ℕ} {L R : ℕ}
    (A : Atom P Q L R) (v : Fin (a + 1)) (M : ℕ) (hq : Q v = M) :
    R + 2 * A.rightEdges = (∑ i : Fin a, Q (v.succAbove i)) + M := by
  have h := outputDegree_balance A.right Q A.right_valid
  rw [← actual_output_rank, A.right_output, Fin.sum_univ_succAbove _ v, hq] at h
  omega

end ProjectiveTwistorEinsteinGerms.AtomicOutputTransport
end
