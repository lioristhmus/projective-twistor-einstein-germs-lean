module

public import ProjectiveTwistorEinsteinGerms.Spinor.OuterPairRepresentationCore

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OneEdgePairRepresentation

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceShiftAtoms
open BiTensorDiagonal BiContractionSeparation DiagramBlockEmbedding ContractionEdgeAddition
open SpecifiedCrossEdgeInsertion OuterAtomReadout DiagramOrderCanonical OrientedOuterEdge
open AtomicOutputTransport OuterPairRepresentationCore
open scoped BigOperators

private theorem leftSource_apply {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (N M : ℕ) (i : Fin a) (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k))
    (B : CoefficientMap p q N M) :
    AtomicCrossEdgeMass.leftSource s t p q N M i U B =
      CrossEdgeSubstitution.leftKernel s t
        (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i N
        (jointDiagonal N M (B (innerInputs s t p q U))) := rfl

private theorem rightSource_apply {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (N M : ℕ) (i : Fin a) (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k))
    (B : CoefficientMap p q N M) :
    AtomicCrossEdgeMass.rightSource s t p q N M i U B =
      CrossEdgeSubstitution.rightKernel s t
        (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i M
        (jointDiagonal N M (B (innerInputs s t p q U))) := rfl

theorem left_case {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (A : Atom P Q L R) (C : Atom p q N M) (hl : A.leftEdges = 1) (hr : A.rightEdges = 0) :
    PairExists P Q v p q N M L R hp hq A C := by
  let u := A.left.owner (uniqueEdge A.leftEdges hl, 0)
  let w := A.left.owner (uniqueEdge A.leftEdges hl, 1)
  have huw : u ≠ w := A.left_loopFree _
  have hu : 0 < P u := owner_degree_pos A.left P A.left_valid _
  have hw : 0 < P w := owner_degree_pos A.left P A.left_valid _
  have hL := left_position_balance A v N hp
  have hR := right_position_balance A v M hq
  rw [hl] at hL
  rw [hr] at hR
  by_cases h0 : u = v
  · have hwv : w ≠ v := by intro h; exact huw (h0.trans h.symm)
    obtain ⟨i, hwi⟩ := (Fin.eq_self_or_eq_succAbove v w).resolve_left hwv
    have hi : 0 < P (v.succAbove i) := by simpa only [hwi] using hw
    have hV : 0 < P v := by simpa only [h0] using hu
    have hN : 0 < N := by simpa only [hp] using hV
    apply left_incident P Q v p q N M L R hp hq A C i hi hN
      (by omega) (by omega) (-1 : ℂ) (by simp)
    intro U
    let W := atomMap C (innerInputs _ _ p q U)
    let V := externalInputs (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) p q U
    rw [ActualCoefficientSubstitution.source_apply, OuterAtomReadout.left_value A hl hr]
    change jointValue (addDiagram (empty (a + 1)) u w) (empty (a + 1)) P Q
      (fun k => jointDiagonal (P k) (Q k) (AtomicFreeFactorExtension.insertFamily P Q v N M hp hq W V k)) = _
    rw [h0, hwi, reverse_left P Q _ (v.succAbove i) v (Fin.ne_succAbove v i) hi hV,
      jointValue_actual]
    have hk := SpecifiedCrossEdgeInsertion.outer_left_kernel P Q v N M hp hq W V i hi
    simpa only [neg_one_smul, leftSource_apply, W, V] using congrArg (fun Z : BiPoly => -Z) hk
  · by_cases h1 : w = v
    · obtain ⟨i, hui⟩ := (Fin.eq_self_or_eq_succAbove v u).resolve_left h0
      have hi : 0 < P (v.succAbove i) := by simpa only [hui] using hu
      have hV : 0 < P v := by simpa only [h1] using hw
      have hN : 0 < N := by simpa only [hp] using hV
      apply left_incident P Q v p q N M L R hp hq A C i hi hN
        (by omega) (by omega) (1 : ℂ) (by simp)
      intro U
      let W := atomMap C (innerInputs _ _ p q U)
      let V := externalInputs (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) p q U
      rw [ActualCoefficientSubstitution.source_apply, OuterAtomReadout.left_value A hl hr]
      change jointValue (addDiagram (empty (a + 1)) u w) (empty (a + 1)) P Q
        (fun k => jointDiagonal (P k) (Q k) (AtomicFreeFactorExtension.insertFamily P Q v N M hp hq W V k)) = _
      rw [hui, h1, jointValue_actual]
      simpa only [one_smul, leftSource_apply, W, V] using
        SpecifiedCrossEdgeInsertion.outer_left_kernel P Q v N M hp hq W V i hi
    · obtain ⟨i, hui⟩ := (Fin.eq_self_or_eq_succAbove v u).resolve_left h0
      obtain ⟨j, hwj⟩ := (Fin.eq_self_or_eq_succAbove v w).resolve_left h1
      have hji : j ≠ i := by intro h; apply huw; rw [hui, hwj, h]
      have hi : 0 < P (v.succAbove i) := by simpa only [hui] using hu
      have hj : 0 < P (v.succAbove j) := by simpa only [hwj] using hw
      apply left_spectator P Q v p q N M L R hp hq A C i j hji hi hj (by omega) (by omega)
      intro U
      let W := atomMap C (innerInputs _ _ p q U)
      let V := externalInputs (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) p q U
      rw [ActualCoefficientSubstitution.source_apply, OuterAtomReadout.left_value A hl hr]
      change jointValue (addDiagram (empty (a + 1)) u w) (empty (a + 1)) P Q
        (fun k => jointDiagonal (P k) (Q k) (AtomicFreeFactorExtension.insertFamily P Q v N M hp hq W V k)) = _
      rw [hui, hwj, jointValue_actual]
      exact SpecifiedSpectatorInsertion.outer_left_value P Q v N M hp hq W V i j hji hi

theorem right_case {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (A : Atom P Q L R) (C : Atom p q N M) (hl : A.leftEdges = 0) (hr : A.rightEdges = 1) :
    PairExists P Q v p q N M L R hp hq A C := by
  let u := A.right.owner (uniqueEdge A.rightEdges hr, 0)
  let w := A.right.owner (uniqueEdge A.rightEdges hr, 1)
  have huw : u ≠ w := A.right_loopFree _
  have hu : 0 < Q u := owner_degree_pos A.right Q A.right_valid _
  have hw : 0 < Q w := owner_degree_pos A.right Q A.right_valid _
  have hL := left_position_balance A v N hp
  have hR := right_position_balance A v M hq
  rw [hl] at hL
  rw [hr] at hR
  by_cases h0 : u = v
  · have hwv : w ≠ v := by intro h; exact huw (h0.trans h.symm)
    obtain ⟨i, hwi⟩ := (Fin.eq_self_or_eq_succAbove v w).resolve_left hwv
    have hi : 0 < Q (v.succAbove i) := by simpa only [hwi] using hw
    have hV : 0 < Q v := by simpa only [h0] using hu
    have hM : 0 < M := by simpa only [hq] using hV
    apply right_incident P Q v p q N M L R hp hq A C i hi hM
      (by omega) (by omega) (-1 : ℂ) (by simp)
    intro U
    let W := atomMap C (innerInputs _ _ p q U)
    let V := externalInputs (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) p q U
    rw [ActualCoefficientSubstitution.source_apply, OuterAtomReadout.right_value A hl hr]
    change jointValue (empty (a + 1)) (addDiagram (empty (a + 1)) u w) P Q
      (fun k => jointDiagonal (P k) (Q k) (AtomicFreeFactorExtension.insertFamily P Q v N M hp hq W V k)) = _
    rw [h0, hwi, reverse_right P Q _ (v.succAbove i) v (Fin.ne_succAbove v i) hi hV,
      jointValue_actual]
    have hk := SpecifiedCrossEdgeInsertion.outer_right_kernel P Q v N M hp hq W V i hi
    simpa only [neg_one_smul, rightSource_apply, W, V] using congrArg (fun Z : BiPoly => -Z) hk
  · by_cases h1 : w = v
    · obtain ⟨i, hui⟩ := (Fin.eq_self_or_eq_succAbove v u).resolve_left h0
      have hi : 0 < Q (v.succAbove i) := by simpa only [hui] using hu
      have hV : 0 < Q v := by simpa only [h1] using hw
      have hM : 0 < M := by simpa only [hq] using hV
      apply right_incident P Q v p q N M L R hp hq A C i hi hM
        (by omega) (by omega) (1 : ℂ) (by simp)
      intro U
      let W := atomMap C (innerInputs _ _ p q U)
      let V := externalInputs (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) p q U
      rw [ActualCoefficientSubstitution.source_apply, OuterAtomReadout.right_value A hl hr]
      change jointValue (empty (a + 1)) (addDiagram (empty (a + 1)) u w) P Q
        (fun k => jointDiagonal (P k) (Q k) (AtomicFreeFactorExtension.insertFamily P Q v N M hp hq W V k)) = _
      rw [hui, h1, jointValue_actual]
      simpa only [one_smul, rightSource_apply, W, V] using
        SpecifiedCrossEdgeInsertion.outer_right_kernel P Q v N M hp hq W V i hi
    · obtain ⟨i, hui⟩ := (Fin.eq_self_or_eq_succAbove v u).resolve_left h0
      obtain ⟨j, hwj⟩ := (Fin.eq_self_or_eq_succAbove v w).resolve_left h1
      have hji : j ≠ i := by intro h; apply huw; rw [hui, hwj, h]
      have hi : 0 < Q (v.succAbove i) := by simpa only [hui] using hu
      have hj : 0 < Q (v.succAbove j) := by simpa only [hwj] using hw
      apply right_spectator P Q v p q N M L R hp hq A C i j hji hi hj (by omega) (by omega)
      intro U
      let W := atomMap C (innerInputs _ _ p q U)
      let V := externalInputs (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) p q U
      rw [ActualCoefficientSubstitution.source_apply, OuterAtomReadout.right_value A hl hr]
      change jointValue (empty (a + 1)) (addDiagram (empty (a + 1)) u w) P Q
        (fun k => jointDiagonal (P k) (Q k) (AtomicFreeFactorExtension.insertFamily P Q v N M hp hq W V k)) = _
      rw [hui, hwj, jointValue_actual]
      exact SpecifiedSpectatorInsertion.outer_right_value P Q v N M hp hq W V i j hji hi

/-- EVERY original atom of the fixed valences is covered by the
derived edge budget, not by a new restricted atom definition. -/
theorem all_pairs {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 1)
    (A : Atom P Q L R) (C : Atom p q N M) :
    PairExists P Q v p q N M L R hp hq A C := by
  rcases atom_zero_or_one A hbudget with h | h | h
  · exact free_case P Q v p q N M L R hp hq A C h.1 h.2
  · exact left_case P Q v p q N M L R hp hq A C h.1 h.2
  · exact right_case P Q v p q N M L R hp hq A C h.1 h.2

def representation {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 1)
    (A : Atom P Q L R) (C : Atom p q N M) :
    Atom (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) L R →₀ ℂ :=
  Classical.choose (all_pairs P Q v p q N M L R hp hq hbudget A C)

theorem representation_mass {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 1)
    (A : Atom P Q L R) (C : Atom p q N M) :
    FiniteAtomicMass.coefficientMass (representation P Q v p q N M L R hp hq hbudget A C) ≤ 1 :=
  (Classical.choose_spec (all_pairs P Q v p q N M L R hp hq hbudget A C)).1

theorem representation_eval {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (L + R)) / 2 ≤ 1)
    (U : Inputs P Q v p q) (A : Atom P Q L R) (C : Atom p q N M) :
    AtomicCrossEdgeMass.observation _ _ p q L R U
        (FiniteAtomicMass.synthesis atomMap (representation P Q v p q N M L R hp hq hbudget A C)) =
      jointDiagonal L R (atomMap A (AtomicFreeFactorExtension.insertFamily P Q v N M hp hq
        (atomMap C (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) := by
  exact ((Classical.choose_spec (all_pairs P Q v p q N M L R hp hq hbudget A C)).2 U).trans
    (ActualCoefficientSubstitution.source_apply P Q v p q N M L R hp hq U (atomMap A) (atomMap C))

end ProjectiveTwistorEinsteinGerms.OneEdgePairRepresentation
end
