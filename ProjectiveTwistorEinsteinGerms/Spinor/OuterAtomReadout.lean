module

public import ProjectiveTwistorEinsteinGerms.Spinor.OrientedOuterEdge
public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicOutputTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OuterAtomReadout

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceShiftAtoms
open NormalizedContractionDiagram BiTensorDiagonal BiContractionSeparation
open DiagramOrderCanonical SpecifiedCrossEdgeInsertion ContractionEdgeAddition
open scoped BigOperators

def uniqueEdge (e : ℕ) (he : e = 1) : Fin e := Fin.cast he.symm 0

theorem zero_value {n : ℕ} {p q : Fin n → ℕ} {L R : ℕ} (A : Atom p q L R)
    (hl : A.leftEdges = 0) (hr : A.rightEdges = 0) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal L R (atomMap A U) = ∏ i : Fin n, jointDiagonal (p i) (q i) (U i) := by
  rcases A with ⟨e, f, D, E, hD, hE, hDL, hEL, hDO, hEO⟩
  change e = 0 at hl
  change f = 0 at hr
  subst e
  subst f
  rw [joint_atomMap, ActualDiagramMultilinear.joint_diagram_value _ _ _ _ hD hE]
  exact jointValue_zero D E p q _

theorem left_value {n : ℕ} {p q : Fin n → ℕ} {L R : ℕ} (A : Atom p q L R)
    (hl : A.leftEdges = 1) (hr : A.rightEdges = 0) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal L R (atomMap A U) =
      jointValue (addDiagram (empty n) (A.left.owner (uniqueEdge A.leftEdges hl, 0))
        (A.left.owner (uniqueEdge A.leftEdges hl, 1))) (empty n) p q
        (fun i => jointDiagonal (p i) (q i) (U i)) := by
  rcases A with ⟨e, f, D, E, hD, hE, hDL, hEL, hDO, hEO⟩
  change e = 1 at hl
  change f = 0 at hr
  subst e
  subst f
  rw [joint_atomMap, ActualDiagramMultilinear.joint_diagram_value _ _ _ _ hD hE]
  exact jointValue_single_left D E p q _

theorem right_value {n : ℕ} {p q : Fin n → ℕ} {L R : ℕ} (A : Atom p q L R)
    (hl : A.leftEdges = 0) (hr : A.rightEdges = 1) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal L R (atomMap A U) =
      jointValue (empty n) (addDiagram (empty n) (A.right.owner (uniqueEdge A.rightEdges hr, 0))
        (A.right.owner (uniqueEdge A.rightEdges hr, 1))) p q
        (fun i => jointDiagonal (p i) (q i) (U i)) := by
  rcases A with ⟨e, f, D, E, hD, hE, hDL, hEL, hDO, hEO⟩
  change e = 0 at hl
  change f = 1 at hr
  subst e
  subst f
  rw [joint_atomMap, ActualDiagramMultilinear.joint_diagram_value _ _ _ _ hD hE]
  exact jointValue_single_right D E p q _

end ProjectiveTwistorEinsteinGerms.OuterAtomReadout
end
