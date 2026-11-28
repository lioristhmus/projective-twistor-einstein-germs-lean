module

public import ProjectiveTwistorEinsteinGerms.Spinor.CrossEdgeSubstitution

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicCrossEdgeMass

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open NormalizedContractionDiagram ContractionOutputDegree ActualContractionTensor
open BiTensorDiagonal BiContractionSeparation FixedValenceShiftAtoms ActualFirstOpening
open DiagramBlockEmbedding DiagramDerivativeWeights FixedCrossEdge CrossEdgeSubstitution
open AtomicShiftObservation AtomicMassTransfer AtomicRepresentationTransport TensorAverageAdjoint
open scoped BigOperators

def observation {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (L R : ℕ)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) :
    CoefficientMap (degrees s p) (degrees t q) L R →ₗ[ℂ] BiPoly :=
  coefficientEval _ _ _ _ U

theorem observation_separates {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (L R : ℕ)
    (B C : CoefficientMap (degrees s p) (degrees t q) L R)
    (h : ∀ U, observation s t p q L R U B = observation s t p q L R U C) : B = C := by
  apply MultilinearMap.ext
  intro U
  exact joint_diagonal_injective L R (h U)

def leftSource {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (i : Fin a) (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) :
    CoefficientMap p q N M →ₗ[ℂ] BiPoly :=
  (leftKernel s t (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i N).comp
    (coefficientEval p q N M (innerInputs s t p q U))

def rightSource {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (i : Fin a) (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) :
    CoefficientMap p q N M →ₗ[ℂ] BiPoly :=
  (rightKernel s t (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i M).comp
    (coefficientEval p q N M (innerInputs s t p q U))

def leftTerm {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < s i) (j : Fin b) :
    Atom (degrees s p) (degrees t q) (((∑ k : Fin a, s k) + N) - 2)
      ((∑ k : Fin a, t k) + M) →₀ ℂ :=
  if hj : j ∈ available A.left p then
    Finsupp.single (embeddedCrossLeft A s t i j hi (available_free A.left p j hj))
      (weight A.left p j : ℂ)
  else 0

def rightTerm {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < t i) (j : Fin b) :
    Atom (degrees s p) (degrees t q) ((∑ k : Fin a, s k) + N)
      (((∑ k : Fin a, t k) + M) - 2) →₀ ℂ :=
  if hj : j ∈ available A.right q then
    Finsupp.single (embeddedCrossRight A s t i j hi (available_free A.right q j hj))
      (weight A.right q j : ℂ)
  else 0

def leftRepresentation {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < s i) :
    Atom (degrees s p) (degrees t q) (((∑ k : Fin a, s k) + N) - 2)
      ((∑ k : Fin a, t k) + M) →₀ ℂ := ∑ j : Fin b, leftTerm A s t i hi j

def rightRepresentation {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < t i) :
    Atom (degrees s p) (degrees t q) ((∑ k : Fin a, s k) + N)
      (((∑ k : Fin a, t k) + M) - 2) →₀ ℂ := ∑ j : Fin b, rightTerm A s t i hi j

theorem leftTerm_mass_le {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < s i) (j : Fin b) :
    FiniteAtomicMass.coefficientMass (leftTerm A s t i hi j) ≤ weight A.left p j := by
  by_cases hj : j ∈ available A.left p
  · simp only [leftTerm, dite_eq_left hj, coefficientMass_single, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (weight_nonneg A.left p j), le_refl]
  · simp only [leftTerm, dite_eq_right hj, FiniteAtomicMass.coefficientMass_zero]
    exact weight_nonneg A.left p j

theorem rightTerm_mass_le {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < t i) (j : Fin b) :
    FiniteAtomicMass.coefficientMass (rightTerm A s t i hi j) ≤ weight A.right q j := by
  by_cases hj : j ∈ available A.right q
  · simp only [rightTerm, dite_eq_left hj, coefficientMass_single, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (weight_nonneg A.right q j), le_refl]
  · simp only [rightTerm, dite_eq_right hj, FiniteAtomicMass.coefficientMass_zero]
    exact weight_nonneg A.right q j

/-- Target atom collisions can only decrease the coefficient cost. The
total is at most ONE, with no external or inner arity factor. -/
theorem leftRepresentation_mass_le {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (A : Atom p q N M) (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < s i) (hN : 0 < N) :
    FiniteAtomicMass.coefficientMass (leftRepresentation A s t i hi) ≤ 1 := by
  have hn : outputDegree A.left p = N := by rw [← actual_output_rank, A.left_output]
  calc
    _ ≤ ∑ j : Fin b, FiniteAtomicMass.coefficientMass (leftTerm A s t i hi j) :=
      coefficientMass_sum_le _ _
    _ ≤ ∑ j : Fin b, weight A.left p j :=
      Finset.sum_le_sum (fun j _ => leftTerm_mass_le A s t i hi j)
    _ = 1 := weight_sum A.left p (by simpa only [hn] using hN)

theorem rightRepresentation_mass_le {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (A : Atom p q N M) (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < t i) (hM : 0 < M) :
    FiniteAtomicMass.coefficientMass (rightRepresentation A s t i hi) ≤ 1 := by
  have hm : outputDegree A.right q = M := by rw [← actual_output_rank, A.right_output]
  calc
    _ ≤ ∑ j : Fin b, FiniteAtomicMass.coefficientMass (rightTerm A s t i hi j) :=
      coefficientMass_sum_le _ _
    _ ≤ ∑ j : Fin b, weight A.right q j :=
      Finset.sum_le_sum (fun j _ => rightTerm_mass_le A s t i hi j)
    _ = 1 := weight_sum A.right q (by simpa only [hm] using hM)

theorem leftRepresentation_eval {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (i : Fin a) (hi : 0 < s i)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) (A : Atom p q N M) :
    observation s t p q (((∑ k : Fin a, s k) + N) - 2) ((∑ k : Fin a, t k) + M) U
        (FiniteAtomicMass.synthesis atomMap (leftRepresentation A s t i hi)) =
      leftSource s t p q N M i U (atomMap A) := by
  let graph := fun j : Fin b => jointValue
    (ContractionEdgeAddition.addDiagram (prepend a A.left) (Fin.castAdd b i) (Fin.natAdd a j))
    (prepend a A.right) (degrees s p) (degrees t q)
    (fun k => jointDiagonal (degrees s p k) (degrees t q k) (U k))
  have hs : leftSource s t p q N M i U (atomMap A) =
      ∑ j ∈ available A.left p, (weight A.left p j : ℂ) • graph j := by
    change leftKernel _ _ _ _ _ (jointDiagonal N M (atomMap A (innerInputs s t p q U))) = _
    rw [joint_atomMap, ActualDiagramMultilinear.joint_diagram_value
      A.left A.right p q A.left_valid A.right_valid]
    have hn : outputDegree A.left p = N := by rw [← actual_output_rank, A.left_output]
    simpa only [hn] using left_substitution A.left A.right s t p q U i hi A.left_valid
  have ht (j : Fin b) :
      observation s t p q (((∑ k : Fin a, s k) + N) - 2) ((∑ k : Fin a, t k) + M) U
        (FiniteAtomicMass.synthesis atomMap (leftTerm A s t i hi j)) =
      if j ∈ available A.left p then (weight A.left p j : ℂ) • graph j else 0 := by
    by_cases hj : j ∈ available A.left p
    · let ha := embeddedCrossLeft A s t i j hi (available_free A.left p j hj)
      have hv : jointDiagonal _ _ (atomMap ha U) = graph j := by
        exact (joint_atomMap ha U).trans
          (ActualDiagramMultilinear.joint_diagram_value ha.left ha.right _ _ ha.left_valid ha.right_valid U)
      simp only [leftTerm, dite_eq_left hj, ite_eq_left hj]
      change jointDiagonal _ _ (FixedValenceDiagram.synthesis _ _ _ _
        (Finsupp.single ha (weight A.left p j : ℂ)) U) = _
      rw [synthesis_single, smul_apply, joint_smul, hv]
    · simp only [leftTerm, dite_eq_right hj, ite_eq_right hj, map_zero]
  rw [hs, leftRepresentation, map_sum, map_sum]
  simp only [ht, available, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]

theorem rightRepresentation_eval {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (i : Fin a) (hi : 0 < t i)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) (A : Atom p q N M) :
    observation s t p q ((∑ k : Fin a, s k) + N) (((∑ k : Fin a, t k) + M) - 2) U
        (FiniteAtomicMass.synthesis atomMap (rightRepresentation A s t i hi)) =
      rightSource s t p q N M i U (atomMap A) := by
  let graph := fun j : Fin b => jointValue (prepend a A.left)
    (ContractionEdgeAddition.addDiagram (prepend a A.right) (Fin.castAdd b i) (Fin.natAdd a j))
    (degrees s p) (degrees t q)
    (fun k => jointDiagonal (degrees s p k) (degrees t q k) (U k))
  have hs : rightSource s t p q N M i U (atomMap A) =
      ∑ j ∈ available A.right q, (weight A.right q j : ℂ) • graph j := by
    change rightKernel _ _ _ _ _ (jointDiagonal N M (atomMap A (innerInputs s t p q U))) = _
    rw [joint_atomMap, ActualDiagramMultilinear.joint_diagram_value
      A.left A.right p q A.left_valid A.right_valid]
    have hm : outputDegree A.right q = M := by rw [← actual_output_rank, A.right_output]
    simpa only [hm] using right_substitution A.left A.right s t p q U i hi A.right_valid
  have ht (j : Fin b) :
      observation s t p q ((∑ k : Fin a, s k) + N) (((∑ k : Fin a, t k) + M) - 2) U
        (FiniteAtomicMass.synthesis atomMap (rightTerm A s t i hi j)) =
      if j ∈ available A.right q then (weight A.right q j : ℂ) • graph j else 0 := by
    by_cases hj : j ∈ available A.right q
    · let ha := embeddedCrossRight A s t i j hi (available_free A.right q j hj)
      have hv : jointDiagonal _ _ (atomMap ha U) = graph j := by
        exact (joint_atomMap ha U).trans
          (ActualDiagramMultilinear.joint_diagram_value ha.left ha.right _ _ ha.left_valid ha.right_valid U)
      simp only [rightTerm, dite_eq_left hj, ite_eq_left hj]
      change jointDiagonal _ _ (FixedValenceDiagram.synthesis _ _ _ _
        (Finsupp.single ha (weight A.right q j : ℂ)) U) = _
      rw [synthesis_single, smul_apply, joint_smul, hv]
    · simp only [rightTerm, dite_eq_right hj, ite_eq_right hj, map_zero]
  rw [hs, rightRepresentation, map_sum, map_sum]
  simp only [ht, available, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]

theorem left_mass_le {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < s i) (hN : 0 < N)
    (B : diagramSpan p q N M)
    (T : diagramSpan (degrees s p) (degrees t q)
      (((∑ k : Fin a, s k) + N) - 2) ((∑ k : Fin a, t k) + M))
    (h : ∀ U, observation s t p q _ _ U T.val = leftSource s t p q N M i U B.val) :
    atomicMass T ≤ atomicMass B := by
  have hb := mass_transfer_of_eval (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := ((∑ k : Fin a, s k) + N) - 2) (m := (∑ k : Fin a, t k) + M))
    (fun A => leftRepresentation A s t i hi) (observation s t p q _ _)
    (leftSource s t p q N M i) (observation_separates s t p q _ _)
    (leftRepresentation_eval s t p q N M i hi) (1 : ℝ) (by positivity)
    (fun A => leftRepresentation_mass_le A s t i hi hN) B T h
  simpa only [atomicMass, one_mul] using hb

theorem right_mass_le {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < t i) (hM : 0 < M)
    (B : diagramSpan p q N M)
    (T : diagramSpan (degrees s p) (degrees t q)
      ((∑ k : Fin a, s k) + N) (((∑ k : Fin a, t k) + M) - 2))
    (h : ∀ U, observation s t p q _ _ U T.val = rightSource s t p q N M i U B.val) :
    atomicMass T ≤ atomicMass B := by
  have hb := mass_transfer_of_eval (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := (∑ k : Fin a, s k) + N) (m := ((∑ k : Fin a, t k) + M) - 2))
    (fun A => rightRepresentation A s t i hi) (observation s t p q _ _)
    (rightSource s t p q N M i) (observation_separates s t p q _ _)
    (rightRepresentation_eval s t p q N M i hi) (1 : ℝ) (by positivity)
    (fun A => rightRepresentation_mass_le A s t i hi hM) B T h
  simpa only [atomicMass, one_mul] using hb

/-- SAME original infimum mass; actual target existence is derived from
finite cross-edge representations and separating all-input observations. -/
theorem left_exists {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < s i) (hN : 0 < N)
    (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees s p) (degrees t q)
      (((∑ k : Fin a, s k) + N) - 2) ((∑ k : Fin a, t k) + M),
      (∀ U, observation s t p q _ _ U T.val = leftSource s t p q N M i U B.val) ∧
      atomicMass T ≤ atomicMass B := by
  have he := exists_transfer_of_atoms (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := ((∑ k : Fin a, s k) + N) - 2) (m := (∑ k : Fin a, t k) + M))
    (fun A => leftRepresentation A s t i hi) (observation s t p q _ _)
    (leftSource s t p q N M i) (observation_separates s t p q _ _)
    (leftRepresentation_eval s t p q N M i hi) (1 : ℝ) (by positivity)
    (fun A => leftRepresentation_mass_le A s t i hi hN) B
  obtain ⟨T, hT, _⟩ := he
  let T' : diagramSpan (degrees s p) (degrees t q)
      (((∑ k : Fin a, s k) + N) - 2) ((∑ k : Fin a, t k) + M) := ⟨T.val, T.property⟩
  exact ⟨T', hT, left_mass_le s t i hi hN B T' hT⟩

theorem right_exists {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (i : Fin a) (hi : 0 < t i) (hM : 0 < M)
    (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees s p) (degrees t q)
      ((∑ k : Fin a, s k) + N) (((∑ k : Fin a, t k) + M) - 2),
      (∀ U, observation s t p q _ _ U T.val = rightSource s t p q N M i U B.val) ∧
      atomicMass T ≤ atomicMass B := by
  have he := exists_transfer_of_atoms (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := (∑ k : Fin a, s k) + N) (m := ((∑ k : Fin a, t k) + M) - 2))
    (fun A => rightRepresentation A s t i hi) (observation s t p q _ _)
    (rightSource s t p q N M i) (observation_separates s t p q _ _)
    (rightRepresentation_eval s t p q N M i hi) (1 : ℝ) (by positivity)
    (fun A => rightRepresentation_mass_le A s t i hi hM) B
  obtain ⟨T, hT, _⟩ := he
  let T' : diagramSpan (degrees s p) (degrees t q)
      ((∑ k : Fin a, s k) + N) (((∑ k : Fin a, t k) + M) - 2) := ⟨T.val, T.property⟩
  exact ⟨T', hT, right_mass_le s t i hi hM B T' hT⟩

end ProjectiveTwistorEinsteinGerms.AtomicCrossEdgeMass
end
