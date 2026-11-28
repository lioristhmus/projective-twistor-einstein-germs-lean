module

public import ProjectiveTwistorEinsteinGerms.Spinor.Coordinates
public import Mathlib.Data.Fintype.EquivFin

/-!
# All-degree symmetric covariant component records

Binary slot configurations with the same number of ones differ by a slot
permutation. This closes both directions between arbitrary component records
and the actual symmetric multilinear input space in every degree, including zero.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Spinor

open FixedTangent
open scoped BigOperators

theorem onesCount_eq_card {n : ℕ} (a : Fin n → SpinIndex) :
    (onesCount a).val = Fintype.card {i : Fin n // a i = 1} := by
  change (∑ i, (a i).val) = _
  rw [Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  generalize a i = k
  fin_cases k <;> norm_num

theorem card_zero_fiber {n : ℕ} (a : Fin n → SpinIndex) :
    Fintype.card {i : Fin n // a i = 0} = n - Fintype.card {i : Fin n // a i = 1} := by
  have hz (i : Fin n) : a i = 0 ↔ ¬ a i = 1 := by
    generalize a i = k
    fin_cases k <;> norm_num
  simp_rw [hz]
  rw [Fintype.card_subtype_compl, Fintype.card_fin]

theorem exists_perm_of_onesCount_eq {n : ℕ} (a b : Fin n → SpinIndex)
    (h : onesCount a = onesCount b) : ∃ σ : Equiv.Perm (Fin n), a ∘ σ = b := by
  have h1 := congrArg Fin.val h
  rw [onesCount_eq_card, onesCount_eq_card] at h1
  have hc (k : SpinIndex) :
      Fintype.card {i : Fin n // b i = k} = Fintype.card {i : Fin n // a i = k} := by
    fin_cases k
    · change Fintype.card {i : Fin n // b i = 0} = Fintype.card {i : Fin n // a i = 0}
      rw [card_zero_fiber b, card_zero_fiber a, h1]
    · exact h1.symm
  let e (k : SpinIndex) : {i : Fin n // b i = k} ≃ {i : Fin n // a i = k} :=
    Fintype.equivOfCardEq (hc k)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext i
  exact Equiv.ofFiberEquiv_map e i

/-- The first `k` slots are one; symmetry makes their positions immaterial. -/
def canonicalSlots {n : ℕ} (k : Fin (n + 1)) (i : Fin n) : SpinIndex :=
  if i.val < k.val then 1 else 0

theorem onesCount_canonicalSlots {n : ℕ} (k : Fin (n + 1)) :
    onesCount (canonicalSlots k) = k := by
  apply Fin.ext
  rw [onesCount_eq_card]
  have hp (i : Fin n) : canonicalSlots k i = 1 ↔ i.val < k.val := by
    simp [canonicalSlots]
  simp_rw [hp]
  let e : {i : Fin n // i.val < k.val} ≃ Fin k.val :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun j => ⟨⟨j.val, by have := j.isLt; have := k.isLt; omega⟩, j.isLt⟩
      left_inv := by intro i; apply Subtype.ext; apply Fin.ext; rfl
      right_inv := by intro i; apply Fin.ext; rfl }
  simpa only [Fintype.card_fin] using Fintype.card_congr e

variable (R : Type*) [CommRing R]

def generalRecord {n : ℕ} (ψ : symmetricForms R n) (k : Fin (n + 1)) : R :=
  ψ.val (fun i => basisVector R (canonicalSlots k i))

theorem component_eq_generalRecord {n : ℕ} (ψ : symmetricForms R n)
    (a : Fin n → SpinIndex) :
    ψ.val (fun i => basisVector R (a i)) = generalRecord R ψ (onesCount a) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_onesCount_eq a (canonicalSlots (onesCount a))
    (by rw [onesCount_canonicalSlots])
  have hs := ψ.property σ (fun i => basisVector R (a i))
  have hv : ((fun i => basisVector R (a i)) ∘ σ) =
      (fun i => basisVector R (canonicalSlots (onesCount a) i)) := by
    funext i
    change basisVector R ((a ∘ σ) i) = _
    rw [hσ]
  rw [hv] at hs
  exact hs.symm

theorem generalRecord_fromRecord (n : ℕ) (u : Fin (n + 1) → R) :
    generalRecord R (fromRecord R n u) = u := by
  funext k
  change (fromRecord R n u).val (fun i => basisVector R (canonicalSlots k i)) = _
  rw [fromRecord_component, onesCount_canonicalSlots]

theorem fromRecord_generalRecord {n : ℕ} (ψ : symmetricForms R n) :
    fromRecord R n (generalRecord R ψ) = ψ := by
  apply Subtype.ext
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R SpinIndex)
  intro a
  simp only [Pi.basisFun_apply]
  change (fromRecord R n (generalRecord R ψ)).val (fun i => basisVector R (a i)) =
    ψ.val (fun i => basisVector R (a i))
  rw [fromRecord_component]
  exact (component_eq_generalRecord R ψ a).symm

def recordLinearEquiv (n : ℕ) : symmetricForms R n ≃ₗ[R] (Fin (n + 1) → R) where
  toFun := generalRecord R
  invFun := fromRecord R n
  left_inv := fromRecord_generalRecord R
  right_inv := generalRecord_fromRecord R n
  map_add' ψ φ := by funext k; rfl
  map_smul' c ψ := by funext k; rfl

theorem generalRecord_four (ψ : SymmetricFour R) : generalRecord R ψ = record ψ := by
  have hψ : fromRecord R 4 (record ψ) = ψ := fourFromRecord_record R ψ
  calc
    _ = generalRecord R (fromRecord R 4 (record ψ)) := congrArg (generalRecord R) hψ.symm
    _ = record ψ := generalRecord_fromRecord R 4 (record ψ)

end ProjectiveTwistorEinsteinGerms.Spinor
