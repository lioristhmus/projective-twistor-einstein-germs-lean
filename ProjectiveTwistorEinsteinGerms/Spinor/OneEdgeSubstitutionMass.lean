module

public import ProjectiveTwistorEinsteinGerms.Spinor.OneEdgePairRepresentation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OneEdgeSubstitutionMass

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open BiTensorDiagonal DiagramBlockEmbedding AtomicFreeFactorExtension AtomicCrossEdgeMass
open OneEdgePairRepresentation
open scoped BigOperators

/-- The original bare outer valence budget, not a restriction on atom
labels, covers EVERY outer/inner pair. Both original mass infima apply. -/
theorem mass_le {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 1)
    (B : diagramSpan P Q L R) (C : diagramSpan p q N M)
    (T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) L R)
    (h : ∀ U, observation _ _ p q L R U T.val =
      jointDiagonal L R (B.val (insertFamily P Q v N M hp hq
        (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U)))) :
    atomicMass T ≤ atomicMass B * atomicMass C := by
  have hb := ActualCoefficientSubstitution.substitution_mass_le P Q v p q N M L R hp hq
    (representation P Q v p q N M L R hp hq hbudget) (1 : ℝ) (by positivity)
    (representation_mass P Q v p q N M L R hp hq hbudget)
    (representation_eval P Q v p q N M L R hp hq hbudget) B C T h
  simpa only [one_mul] using hb

theorem substitution_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 1)
    (B : diagramSpan P Q L R) (C : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) L R,
      (∀ U, observation _ _ p q L R U T.val =
        jointDiagonal L R (B.val (insertFamily P Q v N M hp hq
          (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U)))) ∧
      atomicMass T ≤ atomicMass B * atomicMass C := by
  obtain ⟨T, hT, hb⟩ := ActualCoefficientSubstitution.substitution_exists P Q v p q N M L R hp hq
    (representation P Q v p q N M L R hp hq hbudget) (1 : ℝ) (by positivity)
    (representation_mass P Q v p q N M L R hp hq hbudget)
    (representation_eval P Q v p q N M L R hp hq hbudget) B C
  exact ⟨T, hT, by simpa only [one_mul] using hb⟩

/-- The previous actual raw opening decreases the total degree budget
by TWO, hence a source with <=2 bare edges leaves <=1 after opening. -/
theorem opened_left_budget {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k L R : ℕ) (hp : P v = k + 1)
    (h : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 2) :
    ((∑ i, Function.update P v k i) + (∑ i, Q i) - ((L + 1) + R)) / 2 ≤ 1 := by
  have hs := ContractionOutputDegree.sum_updated_degree P v k hp
  omega

theorem opened_right_budget {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k L R : ℕ) (hq : Q v = k + 1)
    (h : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 2) :
    ((∑ i, P i) + (∑ i, Function.update Q v k i) - (L + (R + 1))) / 2 ≤ 1 := by
  have hs := ContractionOutputDegree.sum_updated_degree Q v k hq
  omega

end ProjectiveTwistorEinsteinGerms.OneEdgeSubstitutionMass
end
