module

public import ProjectiveTwistorEinsteinGerms.Spinor.OuterAtomReadout

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OuterPairRepresentationCore

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open BiTensorDiagonal DiagramBlockEmbedding AtomicShiftObservation AtomicMassTransfer
open AtomicOutputTransport OuterAtomReadout
open scoped BigOperators

abbrev Inputs {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (p q : Fin b → ℕ) :=
  ∀ k, MixedInput ℂ (degrees (fun i => P (v.succAbove i)) p k)
    (degrees (fun i => Q (v.succAbove i)) q k)

def PairExists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (p q : Fin b → ℕ)
    (N M L R : ℕ) (hp : P v = N) (hq : Q v = M) (A : Atom P Q L R) (C : Atom p q N M) : Prop :=
  ∃ r : Atom (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) L R →₀ ℂ,
    FiniteAtomicMass.coefficientMass r ≤ 1 ∧ ∀ U : Inputs P Q v p q,
      coefficientEval _ _ L R U (FiniteAtomicMass.synthesis atomMap r) =
        ActualCoefficientSubstitution.source P Q v p q N M L R hp hq U (atomMap A) (atomMap C)

theorem liftRepresentation {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (A : Atom P Q L R) (C : Atom p q N M) {l r : ℕ} (hl : l = L) (hr : r = R)
    (c : Atom (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) l r →₀ ℂ)
    (hc : FiniteAtomicMass.coefficientMass c ≤ 1)
    (he : ∀ U : Inputs P Q v p q,
      coefficientEval _ _ l r U (FiniteAtomicMass.synthesis atomMap c) =
        ActualCoefficientSubstitution.source P Q v p q N M L R hp hq U (atomMap A) (atomMap C)) :
    PairExists P Q v p q N M L R hp hq A C := by
  refine ⟨transportRep hl hr c, (transportRep_mass_le hl hr c).trans hc, ?_⟩
  intro U
  exact (transportRep_eval hl hr U c).trans (he U)

theorem free_case {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (A : Atom P Q L R) (C : Atom p q N M) (hl : A.leftEdges = 0) (hr : A.rightEdges = 0) :
    PairExists P Q v p q N M L R hp hq A C := by
  have hL := left_position_balance A v N hp
  have hR := right_position_balance A v M hq
  rw [hl] at hL
  rw [hr] at hR
  apply liftRepresentation P Q v p q N M L R hp hq A C (by omega) (by omega)
    (AtomicFreeFactorExtension.representation (fun i => P (v.succAbove i))
      (fun i => Q (v.succAbove i)) C)
    (AtomicFreeFactorExtension.representation_mass _ _ C).le
  intro U
  have he := AtomicFreeFactorExtension.representation_eval
    (fun i => P (v.succAbove i)) (fun i => Q (v.succAbove i)) p q N M U C
  refine he.trans ?_
  rw [ActualCoefficientSubstitution.source_apply, zero_value A hl hr,
    Fin.prod_univ_succAbove _ v, AtomicFreeFactorExtension.insert_joint_same]
  simp only [AtomicFreeFactorExtension.insert_joint_other]
  exact mul_comm _ _

theorem left_incident {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (A : Atom P Q L R) (C : Atom p q N M) (i : Fin a)
    (hi : 0 < P (v.succAbove i)) (hN : 0 < N)
    (hl : ((∑ k : Fin a, P (v.succAbove k)) + N) - 2 = L)
    (hr : (∑ k : Fin a, Q (v.succAbove k)) + M = R) (sgn : ℂ) (hs : ‖sgn‖ ≤ 1)
    (he : ∀ U : Inputs P Q v p q,
      ActualCoefficientSubstitution.source P Q v p q N M L R hp hq U (atomMap A) (atomMap C) =
        sgn • AtomicCrossEdgeMass.leftSource (fun k => P (v.succAbove k))
          (fun k => Q (v.succAbove k)) p q N M i U (atomMap C)) :
    PairExists P Q v p q N M L R hp hq A C := by
  let c := AtomicCrossEdgeMass.leftRepresentation C (fun k => P (v.succAbove k))
    (fun k => Q (v.succAbove k)) i hi
  apply liftRepresentation P Q v p q N M L R hp hq A C hl hr (sgn • c)
  · rw [FiniteAtomicMass.coefficientMass_smul]
    exact (mul_le_mul hs (AtomicCrossEdgeMass.leftRepresentation_mass_le C _ _ i hi hN)
      (FiniteAtomicMass.coefficientMass_nonneg c) (by positivity)).trans_eq (one_mul 1)
  · intro U
    rw [map_smul, map_smul]
    exact (congrArg (fun Z : BiPoly => sgn • Z)
      (AtomicCrossEdgeMass.leftRepresentation_eval _ _ p q N M i hi U C)).trans (he U).symm

theorem right_incident {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (A : Atom P Q L R) (C : Atom p q N M) (i : Fin a)
    (hi : 0 < Q (v.succAbove i)) (hM : 0 < M)
    (hl : (∑ k : Fin a, P (v.succAbove k)) + N = L)
    (hr : ((∑ k : Fin a, Q (v.succAbove k)) + M) - 2 = R) (sgn : ℂ) (hs : ‖sgn‖ ≤ 1)
    (he : ∀ U : Inputs P Q v p q,
      ActualCoefficientSubstitution.source P Q v p q N M L R hp hq U (atomMap A) (atomMap C) =
        sgn • AtomicCrossEdgeMass.rightSource (fun k => P (v.succAbove k))
          (fun k => Q (v.succAbove k)) p q N M i U (atomMap C)) :
    PairExists P Q v p q N M L R hp hq A C := by
  let c := AtomicCrossEdgeMass.rightRepresentation C (fun k => P (v.succAbove k))
    (fun k => Q (v.succAbove k)) i hi
  apply liftRepresentation P Q v p q N M L R hp hq A C hl hr (sgn • c)
  · rw [FiniteAtomicMass.coefficientMass_smul]
    exact (mul_le_mul hs (AtomicCrossEdgeMass.rightRepresentation_mass_le C _ _ i hi hM)
      (FiniteAtomicMass.coefficientMass_nonneg c) (by positivity)).trans_eq (one_mul 1)
  · intro U
    rw [map_smul, map_smul]
    exact (congrArg (fun Z : BiPoly => sgn • Z)
      (AtomicCrossEdgeMass.rightRepresentation_eval _ _ p q N M i hi U C)).trans (he U).symm

theorem left_spectator {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (A : Atom P Q L R) (C : Atom p q N M) (i j : Fin a) (hji : j ≠ i)
    (hi : 0 < P (v.succAbove i)) (hj : 0 < P (v.succAbove j))
    (hl : ((∑ k : Fin a, P (v.succAbove k)) + N) - 2 = L)
    (hr : (∑ k : Fin a, Q (v.succAbove k)) + M = R)
    (he : ∀ U : Inputs P Q v p q,
      ActualCoefficientSubstitution.source P Q v p q N M L R hp hq U (atomMap A) (atomMap C) =
        AtomicSpectatorEdgeMass.leftSource (fun k => P (v.succAbove k))
          (fun k => Q (v.succAbove k)) p q N M i j U (atomMap C)) :
    PairExists P Q v p q N M L R hp hq A C := by
  apply liftRepresentation P Q v p q N M L R hp hq A C hl hr
    (AtomicSpectatorEdgeMass.leftRepresentation C _ _ i j hji hi hj)
    (AtomicSpectatorEdgeMass.leftRepresentation_mass C _ _ i j hji hi hj).le
  intro U
  exact (AtomicSpectatorEdgeMass.leftRepresentation_eval _ _ p q N M i j hji hi hj U C).trans (he U).symm

theorem right_spectator {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M L R : ℕ) (hp : P v = N) (hq : Q v = M)
    (A : Atom P Q L R) (C : Atom p q N M) (i j : Fin a) (hji : j ≠ i)
    (hi : 0 < Q (v.succAbove i)) (hj : 0 < Q (v.succAbove j))
    (hl : (∑ k : Fin a, P (v.succAbove k)) + N = L)
    (hr : ((∑ k : Fin a, Q (v.succAbove k)) + M) - 2 = R)
    (he : ∀ U : Inputs P Q v p q,
      ActualCoefficientSubstitution.source P Q v p q N M L R hp hq U (atomMap A) (atomMap C) =
        AtomicSpectatorEdgeMass.rightSource (fun k => P (v.succAbove k))
          (fun k => Q (v.succAbove k)) p q N M i j U (atomMap C)) :
    PairExists P Q v p q N M L R hp hq A C := by
  apply liftRepresentation P Q v p q N M L R hp hq A C hl hr
    (AtomicSpectatorEdgeMass.rightRepresentation C _ _ i j hji hi hj)
    (AtomicSpectatorEdgeMass.rightRepresentation_mass C _ _ i j hji hi hj).le
  intro U
  exact (AtomicSpectatorEdgeMass.rightRepresentation_eval _ _ p q N M i j hji hi hj U C).trans (he U).symm

end ProjectiveTwistorEinsteinGerms.OuterPairRepresentationCore
end
