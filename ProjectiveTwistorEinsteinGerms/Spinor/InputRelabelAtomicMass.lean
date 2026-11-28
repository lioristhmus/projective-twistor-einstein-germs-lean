module

public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramInputRelabel
public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicRepresentationTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.InputRelabelAtomicMass

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor FixedValenceDiagram FixedValenceAtomicMass
open DiagramInputRelabel AtomicMassTransfer AtomicRepresentationTransport

def pullInputs {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ)
    (V : ∀ j, MixedInput ℂ (p (σ.symm j)) (q (σ.symm j))) :
    ∀ i, MixedInput ℂ (p i) (q i) := fun i =>
  castTensor (congrArg p (σ.symm_apply_apply i)) (congrArg q (σ.symm_apply_apply i)) (V (σ i))

theorem push_pull {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ)
    (V : ∀ j, MixedInput ℂ (p (σ.symm j)) (q (σ.symm j))) :
    pushInputs σ p q (pullInputs σ p q V) = V := by
  funext j
  apply joint_diagonal_injective (p (σ.symm j)) (q (σ.symm j))
  change jointDiagonal (p (σ.symm j)) (q (σ.symm j)) (pullInputs σ p q V (σ.symm j)) = _
  unfold pullInputs
  rw [joint_castTensor]
  exact congrArg (fun k => jointDiagonal (p (σ.symm k)) (q (σ.symm k)) (V k)) (σ.apply_symm_apply j)

theorem pull_push {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) : pullInputs σ p q (pushInputs σ p q U) = U := by
  funext i
  apply joint_diagonal_injective (p i) (q i)
  unfold pullInputs
  rw [joint_castTensor]
  exact congrArg (fun k => jointDiagonal (p k) (q k) (U k)) (σ.symm_apply_apply i)

def observation {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ) (n m : ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    CoefficientMap (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m →ₗ[ℂ] BiPoly :=
  AtomicShiftObservation.coefficientEval _ _ n m (pushInputs σ p q U)

theorem observation_separates {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ) (n m : ℕ)
    (B C : CoefficientMap (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m)
    (h : ∀ U, observation σ p q n m U B = observation σ p q n m U C) : B = C := by
  apply MultilinearMap.ext
  intro V
  apply joint_diagonal_injective n m
  have he := h (pullInputs σ p q V)
  change jointDiagonal n m (B (pushInputs σ p q (pullInputs σ p q V))) =
    jointDiagonal n m (C (pushInputs σ p q (pullInputs σ p q V))) at he
  rwa [push_pull] at he

private theorem base_separates {a : ℕ} (p q : Fin a → ℕ) (n m : ℕ)
    (B C : CoefficientMap p q n m)
    (h : ∀ U, AtomicShiftObservation.coefficientEval p q n m U B =
      AtomicShiftObservation.coefficientEval p q n m U C) : B = C := by
  apply MultilinearMap.ext
  intro U
  apply joint_diagonal_injective n m
  exact h U

/-- A single original relabelled atom with coefficient ONE. -/
def forwardRepresentation {a b : ℕ} (σ : Fin a ≃ Fin b) {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) : Atom (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m →₀ ℂ :=
  Finsupp.single (relabelAtom σ A) 1

def backwardRepresentation {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ) {n m : ℕ}
    (A : Atom (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m) : Atom p q n m →₀ ℂ :=
  Finsupp.single (unrelabelAtom σ p q A) 1

theorem forward_cost {a b : ℕ} (σ : Fin a ≃ Fin b) {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) : FiniteAtomicMass.coefficientMass (forwardRepresentation σ A) = 1 := by
  rw [forwardRepresentation, coefficientMass_single]
  exact norm_one

theorem backward_cost {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ) {n m : ℕ}
    (A : Atom (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m) :
    FiniteAtomicMass.coefficientMass (backwardRepresentation σ p q A) = 1 := by
  rw [backwardRepresentation, coefficientMass_single]
  exact norm_one

theorem forward_eval {a b : ℕ} (σ : Fin a ≃ Fin b) {p q : Fin a → ℕ} {n m : ℕ}
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (A : Atom p q n m) :
    observation σ p q n m U
      (FiniteAtomicMass.synthesis atomMap (forwardRepresentation σ A)) =
      AtomicShiftObservation.coefficientEval p q n m U (atomMap A) := by
  change jointDiagonal n m (FixedValenceDiagram.synthesis _ _ _ _
    (Finsupp.single (relabelAtom σ A) 1) (pushInputs σ p q U)) = jointDiagonal n m (atomMap A U)
  rw [synthesis_single, one_smul]
  exact joint_atom σ A U

theorem backward_eval {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ) {n m : ℕ}
    (U : ∀ i, MixedInput ℂ (p i) (q i))
    (A : Atom (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m) :
    AtomicShiftObservation.coefficientEval p q n m U
      (FiniteAtomicMass.synthesis atomMap (backwardRepresentation σ p q A)) =
      observation σ p q n m U (atomMap A) := by
  change jointDiagonal n m (FixedValenceDiagram.synthesis _ _ _ _
    (Finsupp.single (unrelabelAtom σ p q A) 1) U) = jointDiagonal n m (atomMap A (pushInputs σ p q U))
  rw [synthesis_single, one_smul]
  exact joint_inverse_atom σ p q A U

theorem mass_le {a b : ℕ} (σ : Fin a ≃ Fin b) {p q : Fin a → ℕ} {n m : ℕ}
    (B : diagramSpan p q n m)
    (T : diagramSpan (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m)
    (h : ∀ U, T.val (pushInputs σ p q U) = B.val U) : atomicMass T ≤ atomicMass B := by
  have he : ∀ U, observation σ p q n m U T.val = AtomicShiftObservation.coefficientEval p q n m U B.val :=
    fun U => congrArg (jointDiagonal n m) (h U)
  have hb := mass_transfer_of_eval
    (atomMap (p := p) (q := q) (n := n) (m := m))
    (atomMap (p := fun j => p (σ.symm j)) (q := fun j => q (σ.symm j)) (n := n) (m := m))
    (forwardRepresentation σ) (observation σ p q n m)
    (AtomicShiftObservation.coefficientEval p q n m) (observation_separates σ p q n m)
    (fun U A => forward_eval σ U A) (1 : ℝ) (by positivity) (fun A => (forward_cost σ A).le) B T he
  simpa only [atomicMass, one_mul] using hb

/-- Equality of the SAME original defining infima, proved in BOTH
directions by actual coefficient-one original atom representations. -/
theorem mass_eq {a b : ℕ} (σ : Fin a ≃ Fin b) {p q : Fin a → ℕ} {n m : ℕ}
    (B : diagramSpan p q n m)
    (T : diagramSpan (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m)
    (h : ∀ U, T.val (pushInputs σ p q U) = B.val U) : atomicMass T = atomicMass B := by
  apply le_antisymm (mass_le σ B T h)
  have he : ∀ U, AtomicShiftObservation.coefficientEval p q n m U B.val = observation σ p q n m U T.val :=
    fun U => congrArg (jointDiagonal n m) (h U).symm
  have hb := mass_transfer_of_eval
    (atomMap (p := fun j => p (σ.symm j)) (q := fun j => q (σ.symm j)) (n := n) (m := m))
    (atomMap (p := p) (q := q) (n := n) (m := m))
    (backwardRepresentation σ p q) (AtomicShiftObservation.coefficientEval p q n m)
    (observation σ p q n m) (base_separates p q n m)
    (fun U A => backward_eval σ p q U A) (1 : ℝ) (by positivity)
    (fun A => (backward_cost σ p q A).le) T B he
  simpa only [atomicMass, one_mul] using hb

/-- The relabelled ORIGINAL coefficient exists and preserves its mass.
Neither span membership nor the mass equality is an assumed structure field. -/
theorem exists_reindex {a b : ℕ} (σ : Fin a ≃ Fin b) {p q : Fin a → ℕ} {n m : ℕ}
    (B : diagramSpan p q n m) :
    ∃ T : diagramSpan (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m,
      (∀ U, T.val (pushInputs σ p q U) = B.val U) ∧ atomicMass T = atomicMass B := by
  obtain ⟨T, hT, _⟩ := exists_transfer_of_atoms
    (atomMap (p := p) (q := q) (n := n) (m := m))
    (atomMap (p := fun j => p (σ.symm j)) (q := fun j => q (σ.symm j)) (n := n) (m := m))
    (forwardRepresentation σ) (observation σ p q n m)
    (AtomicShiftObservation.coefficientEval p q n m) (observation_separates σ p q n m)
    (fun U A => forward_eval σ U A) (1 : ℝ) (by positivity) (fun A => (forward_cost σ A).le) B
  have he : ∀ U, T.val (pushInputs σ p q U) = B.val U := by
    intro U
    apply joint_diagonal_injective n m
    exact hT U
  exact ⟨T, he, mass_eq σ B T he⟩

end ProjectiveTwistorEinsteinGerms.InputRelabelAtomicMass
end
