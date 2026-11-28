module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpectatorEdgeEmbedding

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.AtomicSpectatorEdgeMass

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open BiTensorDiagonal DiagramBlockEmbedding SpectatorEdgeEmbedding AtomicFreeFactorExtension
open AtomicShiftObservation AtomicMassTransfer AtomicRepresentationTransport AtomicCrossEdgeMass
open scoped BigOperators

def leftSource {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ) (i j : Fin a)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) :
    CoefficientMap p q N M →ₗ[ℂ] BiPoly :=
  (multiplyLinear (spectatorLeft s t
    (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i j)).comp
      (coefficientEval p q N M (innerInputs s t p q U))

def rightSource {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ) (i j : Fin a)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) :
    CoefficientMap p q N M →ₗ[ℂ] BiPoly :=
  (multiplyLinear (spectatorRight s t
    (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i j)).comp
      (coefficientEval p q N M (innerInputs s t p q U))

def leftRepresentation {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < s i) (hj : 0 < s j) :
    Atom (degrees s p) (degrees t q) (((∑ k : Fin a, s k) + N) - 2)
      ((∑ k : Fin a, t k) + M) →₀ ℂ :=
  Finsupp.single (outerEdgeLeft A s t i j hji hi hj) 1

def rightRepresentation {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < t i) (hj : 0 < t j) :
    Atom (degrees s p) (degrees t q) ((∑ k : Fin a, s k) + N)
      (((∑ k : Fin a, t k) + M) - 2) →₀ ℂ :=
  Finsupp.single (outerEdgeRight A s t i j hji hi hj) 1

theorem leftRepresentation_mass {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < s i) (hj : 0 < s j) :
    FiniteAtomicMass.coefficientMass (leftRepresentation A s t i j hji hi hj) = 1 := by
  rw [leftRepresentation, coefficientMass_single]
  exact norm_one

theorem rightRepresentation_mass {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < t i) (hj : 0 < t j) :
    FiniteAtomicMass.coefficientMass (rightRepresentation A s t i j hji hi hj) = 1 := by
  rw [rightRepresentation, coefficientMass_single]
  exact norm_one

theorem leftRepresentation_eval {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < s i) (hj : 0 < s j)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) (A : Atom p q N M) :
    observation s t p q (((∑ k : Fin a, s k) + N) - 2) ((∑ k : Fin a, t k) + M) U
      (FiniteAtomicMass.synthesis atomMap (leftRepresentation A s t i j hji hi hj)) =
      leftSource s t p q N M i j U (atomMap A) := by
  change jointDiagonal _ _ (FixedValenceDiagram.synthesis _ _ _ _
    (Finsupp.single (outerEdgeLeft A s t i j hji hi hj) 1) U) = _
  rw [synthesis_single, one_smul]
  exact outerEdgeLeft_actual A s t i j hji hi hj U

theorem rightRepresentation_eval {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ) (N M : ℕ)
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < t i) (hj : 0 < t j)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) (A : Atom p q N M) :
    observation s t p q ((∑ k : Fin a, s k) + N) (((∑ k : Fin a, t k) + M) - 2) U
      (FiniteAtomicMass.synthesis atomMap (rightRepresentation A s t i j hji hi hj)) =
      rightSource s t p q N M i j U (atomMap A) := by
  change jointDiagonal _ _ (FixedValenceDiagram.synthesis _ _ _ _
    (Finsupp.single (outerEdgeRight A s t i j hji hi hj) 1) U) = _
  rw [synthesis_single, one_smul]
  exact outerEdgeRight_actual A s t i j hji hi hj U

theorem left_mass_le {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < s i) (hj : 0 < s j)
    (B : diagramSpan p q N M)
    (T : diagramSpan (degrees s p) (degrees t q)
      (((∑ k : Fin a, s k) + N) - 2) ((∑ k : Fin a, t k) + M))
    (h : ∀ U, observation s t p q _ _ U T.val = leftSource s t p q N M i j U B.val) :
    atomicMass T ≤ atomicMass B := by
  have hb := mass_transfer_of_eval (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := ((∑ k : Fin a, s k) + N) - 2) (m := (∑ k : Fin a, t k) + M))
    (fun A => leftRepresentation A s t i j hji hi hj) (observation s t p q _ _)
    (leftSource s t p q N M i j) (observation_separates s t p q _ _)
    (leftRepresentation_eval s t p q N M i j hji hi hj) (1 : ℝ) (by positivity)
    (fun A => (leftRepresentation_mass A s t i j hji hi hj).le) B T h
  simpa only [atomicMass, one_mul] using hb

theorem right_mass_le {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < t i) (hj : 0 < t j)
    (B : diagramSpan p q N M)
    (T : diagramSpan (degrees s p) (degrees t q)
      ((∑ k : Fin a, s k) + N) (((∑ k : Fin a, t k) + M) - 2))
    (h : ∀ U, observation s t p q _ _ U T.val = rightSource s t p q N M i j U B.val) :
    atomicMass T ≤ atomicMass B := by
  have hb := mass_transfer_of_eval (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := (∑ k : Fin a, s k) + N) (m := ((∑ k : Fin a, t k) + M) - 2))
    (fun A => rightRepresentation A s t i j hji hi hj) (observation s t p q _ _)
    (rightSource s t p q N M i j) (observation_separates s t p q _ _)
    (rightRepresentation_eval s t p q N M i j hji hi hj) (1 : ℝ) (by positivity)
    (fun A => (rightRepresentation_mass A s t i j hji hi hj).le) B T h
  simpa only [atomicMass, one_mul] using hb

theorem left_exists {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < s i) (hj : 0 < s j)
    (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees s p) (degrees t q)
      (((∑ k : Fin a, s k) + N) - 2) ((∑ k : Fin a, t k) + M),
      (∀ U, observation s t p q _ _ U T.val = leftSource s t p q N M i j U B.val) ∧
      atomicMass T ≤ atomicMass B := by
  have he := exists_transfer_of_atoms (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := ((∑ k : Fin a, s k) + N) - 2) (m := (∑ k : Fin a, t k) + M))
    (fun A => leftRepresentation A s t i j hji hi hj) (observation s t p q _ _)
    (leftSource s t p q N M i j) (observation_separates s t p q _ _)
    (leftRepresentation_eval s t p q N M i j hji hi hj) (1 : ℝ) (by positivity)
    (fun A => (leftRepresentation_mass A s t i j hji hi hj).le) B
  obtain ⟨T, hT, _⟩ := he
  let T' : diagramSpan (degrees s p) (degrees t q)
      (((∑ k : Fin a, s k) + N) - 2) ((∑ k : Fin a, t k) + M) := ⟨T.val, T.property⟩
  exact ⟨T', hT, left_mass_le s t i j hji hi hj B T' hT⟩

theorem right_exists {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ}
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < t i) (hj : 0 < t j)
    (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees s p) (degrees t q)
      ((∑ k : Fin a, s k) + N) (((∑ k : Fin a, t k) + M) - 2),
      (∀ U, observation s t p q _ _ U T.val = rightSource s t p q N M i j U B.val) ∧
      atomicMass T ≤ atomicMass B := by
  have he := exists_transfer_of_atoms (atomMap (p := p) (q := q) (n := N) (m := M))
    (atomMap (p := degrees s p) (q := degrees t q)
      (n := (∑ k : Fin a, s k) + N) (m := ((∑ k : Fin a, t k) + M) - 2))
    (fun A => rightRepresentation A s t i j hji hi hj) (observation s t p q _ _)
    (rightSource s t p q N M i j) (observation_separates s t p q _ _)
    (rightRepresentation_eval s t p q N M i j hji hi hj) (1 : ℝ) (by positivity)
    (fun A => (rightRepresentation_mass A s t i j hji hi hj).le) B
  obtain ⟨T, hT, _⟩ := he
  let T' : diagramSpan (degrees s p) (degrees t q)
      ((∑ k : Fin a, s k) + N) (((∑ k : Fin a, t k) + M) - 2) := ⟨T.val, T.property⟩
  exact ⟨T', hT, right_mass_le s t i j hji hi hj B T' hT⟩

end ProjectiveTwistorEinsteinGerms.AtomicSpectatorEdgeMass
end
