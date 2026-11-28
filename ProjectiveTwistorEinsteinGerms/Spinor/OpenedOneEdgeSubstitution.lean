module

public import ProjectiveTwistorEinsteinGerms.Spinor.OneEdgeSubstitutionMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OpenedOneEdgeSubstitution

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open BiTensorDiagonal DiagramBlockEmbedding AtomicFreeFactorExtension AtomicCrossEdgeMass
open OuterPairRepresentationCore
open scoped BigOperators

/-- The SAME actual raw opening followed by actual specified-position
inner substitution: all output coefficients and both infimum bounds are
derived. The inverse input-degree gain survives without arity loss. -/
theorem left_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hp : P v = k + 1)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 2)
    (B : diagramSpan P Q L R) (C : diagramSpan p q k (Q v)) :
    ∃ O : diagramSpan (Function.update P v k) Q (L + 1) R,
      (∀ uw, AtomicOpeningMass.leftObservation P Q L R v k uw O.val =
        AtomicOpeningMass.leftSource P Q L R v k hp uw B.val) ∧
      ∃ T : diagramSpan
        (degrees (fun i => Function.update P v k (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) (L + 1) R,
        (∀ U : Inputs (Function.update P v k) Q v p q,
          observation _ _ p q (L + 1) R U T.val =
            jointDiagonal (L + 1) R (O.val
              (insertFamily (Function.update P v k) Q v k (Q v)
                (Function.update_self v k P) rfl
                (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U)))) ∧
        atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
  obtain ⟨O, hO, hbO⟩ := AtomicOpeningMass.openingLeft_two_exists v k hp B hbudget
  have h1 := OneEdgeSubstitutionMass.opened_left_budget P Q v k L R hp hbudget
  obtain ⟨T, hT, hbT⟩ := OneEdgeSubstitutionMass.substitution_exists
    (Function.update P v k) Q v p q k (Q v) (L + 1) R (Function.update_self v k P) rfl h1 O C
  refine ⟨O, hO, T, hT, hbT.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hbO (atomicMass_nonneg C)

theorem right_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k L R : ℕ) (hq : Q v = k + 1)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 2)
    (B : diagramSpan P Q L R) (C : diagramSpan p q (P v) k) :
    ∃ O : diagramSpan P (Function.update Q v k) L (R + 1),
      (∀ uw, AtomicOpeningMass.rightObservation P Q L R v k uw O.val =
        AtomicOpeningMass.rightSource P Q L R v k hq uw B.val) ∧
      ∃ T : diagramSpan
        (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v k (v.succAbove i)) q) L (R + 1),
        (∀ U : Inputs P (Function.update Q v k) v p q,
          observation _ _ p q L (R + 1) U T.val =
            jointDiagonal L (R + 1) (O.val
              (insertFamily P (Function.update Q v k) v (P v) k rfl
                (Function.update_self v k Q)
                (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U)))) ∧
        atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
  obtain ⟨O, hO, hbO⟩ := AtomicOpeningMass.openingRight_two_exists v k hq B hbudget
  have h1 := OneEdgeSubstitutionMass.opened_right_budget P Q v k L R hq hbudget
  obtain ⟨T, hT, hbT⟩ := OneEdgeSubstitutionMass.substitution_exists
    P (Function.update Q v k) v p q (P v) k L (R + 1) rfl (Function.update_self v k Q) h1 O C
  refine ⟨O, hO, T, hT, hbT.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hbO (atomicMass_nonneg C)

end ProjectiveTwistorEinsteinGerms.OpenedOneEdgeSubstitution
end
