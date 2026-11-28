module

public import ProjectiveTwistorEinsteinGerms.Spinor.CoherentGrid
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Bases selected inside the source's common finite coherent grid

The chosen vectors belong to the original mixed tensor space. Each has an
actual preimage in the same grid of size 2N+5 in both real coordinates.
No new spanning or basis witness is assumed.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SelectedCoherentBasis

open Module Spinor
open scoped BigOperators

def vectors (N : ℕ) (r : Fin (N + 1)) : Set (FreePlus ℂ r.val) :=
  Set.range (fun a : CoherentGrid.GridIndex (2 * N + 4) =>
    coherentPlus r.val (CoherentGrid.point (2 * N + 4) a))

theorem span_vectors (N : ℕ) (r : Fin (N + 1)) : Submodule.span ℂ (vectors N r) = ⊤ :=
  span_commonPositiveGrid N r.val (Nat.le_of_lt_succ r.isLt)

abbrev RecordSpace (r : ℕ) := (Fin (r + 5) × Fin (r + 1)) → ℂ

def recordVectors (N : ℕ) (r : Fin (N + 1)) : Set (RecordSpace r.val) :=
  Set.range (fun a : CoherentGrid.GridIndex (2 * N + 4) =>
    mixedRecordLinearEquiv ℂ (r.val + 4) r.val
      (coherentPlus r.val (CoherentGrid.point (2 * N + 4) a)))

theorem span_recordVectors (N : ℕ) (r : Fin (N + 1)) :
    Submodule.span ℂ (recordVectors N r) = ⊤ := by
  have h := (Submodule.map_eq_top_iff
    (e := mixedRecordLinearEquiv ℂ (r.val + 4) r.val)).mpr (span_vectors N r)
  rw [Submodule.map_span] at h
  unfold vectors at h
  rw [← Set.range_comp] at h
  exact h

def selectedSet (N : ℕ) (r : Fin (N + 1)) : Set (RecordSpace r.val) :=
  (linearIndepOn_empty ℂ (id : RecordSpace r.val → RecordSpace r.val)).extend
    (Set.empty_subset (recordVectors N r))

abbrev BasisIndex (N : ℕ) (r : Fin (N + 1)) := ↥(selectedSet N r)

def recordBasis (N : ℕ) (r : Fin (N + 1)) : Basis (BasisIndex N r) ℂ (RecordSpace r.val) :=
  Basis.ofSpan (span_recordVectors N r).ge

def complexBasis (N : ℕ) (r : Fin (N + 1)) : Basis (BasisIndex N r) ℂ (FreePlus ℂ r.val) :=
  (recordBasis N r).map (mixedRecordLinearEquiv ℂ (r.val + 4) r.val).symm

theorem recordBasis_mem_vectors (N : ℕ) (r : Fin (N + 1)) (i : BasisIndex N r) :
    recordBasis N r i ∈ recordVectors N r :=
  Basis.ofSpan_subset (span_recordVectors N r).ge (Set.mem_range_self i)

def gridIndex (N : ℕ) (r : Fin (N + 1)) (i : BasisIndex N r) :
    CoherentGrid.GridIndex (2 * N + 4) :=
  Classical.choose (recordBasis_mem_vectors N r i)

theorem gridIndex_spec (N : ℕ) (r : Fin (N + 1)) (i : BasisIndex N r) :
    coherentPlus r.val (CoherentGrid.point (2 * N + 4) (gridIndex N r i)) = complexBasis N r i :=
  by
    apply (mixedRecordLinearEquiv ℂ (r.val + 4) r.val).injective
    rw [complexBasis, Basis.map_apply, LinearEquiv.apply_symm_apply]
    exact Classical.choose_spec (recordBasis_mem_vectors N r i)

theorem gridIndex_injective (N : ℕ) (r : Fin (N + 1)) : Function.Injective (gridIndex N r) := by
  intro i j h
  apply (complexBasis N r).injective
  rw [← gridIndex_spec N r i, ← gridIndex_spec N r j, h]

instance (N : ℕ) (r : Fin (N + 1)) : Fintype (BasisIndex N r) :=
  Fintype.ofInjective (gridIndex N r) (gridIndex_injective N r)

def point (N : ℕ) (r : Fin (N + 1)) (i : BasisIndex N r) : ℂ :=
  CoherentGrid.point (2 * N + 4) (gridIndex N r i)

theorem basis_eq_coherent (N : ℕ) (r : Fin (N + 1)) (i : BasisIndex N r) :
    complexBasis N r i = coherentPlus r.val (point N r i) :=
  (gridIndex_spec N r i).symm

def recordIndexEquiv (N : ℕ) (r : Fin (N + 1)) :
    BasisIndex N r ≃ Fin (r.val + 5) × Fin (r.val + 1) :=
  (recordBasis N r).indexEquiv (Pi.basisFun ℂ (Fin (r.val + 5) × Fin (r.val + 1)))

theorem card_basisIndex (N : ℕ) (r : Fin (N + 1)) :
    Fintype.card (BasisIndex N r) = (r.val + 5) * (r.val + 1) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr (recordIndexEquiv N r)

def coordinates (N : ℕ) (r : Fin (N + 1)) :
    FreePlus ℂ r.val ≃ₗ[ℂ] (BasisIndex N r → ℂ) :=
  (complexBasis N r).equivFun

theorem reconstruct (N : ℕ) (r : Fin (N + 1)) (U : FreePlus ℂ r.val) :
    ∑ i, coordinates N r U i • coherentPlus r.val (point N r i) = U := by
  simp_rw [← basis_eq_coherent]
  exact (complexBasis N r).sum_repr U

end ProjectiveTwistorEinsteinGerms.SelectedCoherentBasis
