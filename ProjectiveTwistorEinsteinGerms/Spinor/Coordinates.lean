module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderZero

/-!
# Covariant forms from fixed-basis tensor components

Finite coordinate arrays are turned into actual multilinear forms, with the
basis-component inverse proved. In particular every five-entry order-zero
record gives a symmetric covariant spinor, without binomial rescaling.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Spinor

open FixedTangent
open scoped BigOperators

variable (R : Type*) [CommRing R]
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Sum of coordinate monomials, multilinear in the actual vector arguments. -/
def coordinateForm (c : (ι → κ) → R) :
    MultilinearMap R (fun _ : ι => κ → R) R :=
  ∑ a, c a • (MultilinearMap.mkPiAlgebra R ι R).compLinearMap
    (fun i => LinearMap.proj (a i))

theorem coordinateForm_basis (c : (ι → κ) → R) (a : ι → κ) :
    coordinateForm R c (fun i => Pi.single (a i) 1) = c a := by
  classical
  simp only [coordinateForm, sum_apply, smul_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply, smul_eq_mul]
  have hp (b : ι → κ) : (∏ i, (Pi.single (a i) 1 : κ → R) (b i)) =
      if b = a then 1 else 0 := by
    simp only [Pi.single_apply, Fintype.prod_boole, ← funext_iff]
  simp_rw [hp]
  simp

theorem coordinateForm_components (f : MultilinearMap R (fun _ : ι => κ → R) R) :
    coordinateForm R (fun a => f (fun i => Pi.single (a i) 1)) = f := by
  apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R κ)
  intro a
  simpa only [Pi.basisFun_apply] using
    coordinateForm_basis R (fun a => f (fun i => Pi.single (a i) 1)) a

theorem coordinateForm_invariant (c : (ι → κ) → R)
    (hc : ∀ (σ : Equiv.Perm ι) (a : ι → κ), c (a ∘ σ) = c a)
    (σ : Equiv.Perm ι) (v : ι → κ → R) :
    coordinateForm R c (v ∘ σ) = coordinateForm R c v := by
  have hm : (coordinateForm R c).domDomCongr σ = coordinateForm R c := by
    apply Module.Basis.ext_multilinear (fun _ => Pi.basisFun R κ)
    intro a
    simp only [MultilinearMap.domDomCongr_apply, Pi.basisFun_apply]
    change coordinateForm R c (fun i => Pi.single ((a ∘ σ) i) 1) =
      coordinateForm R c (fun i => Pi.single (a i) 1)
    rw [coordinateForm_basis, coordinateForm_basis, hc σ a]
  exact congrArg (fun f => f v) hm

def onesCount {n : ℕ} (a : Fin n → SpinIndex) : Fin (n + 1) :=
  ⟨∑ i, (a i).val, by
    have h : (∑ i, (a i).val) ≤ n := by
      calc
        _ ≤ ∑ _i : Fin n, 1 := by
          apply Finset.sum_le_sum
          intro i _
          have := (a i).isLt
          omega
        _ = n := by simp
    omega⟩

theorem onesCount_comp {n : ℕ} (a : Fin n → SpinIndex) (σ : Equiv.Perm (Fin n)) :
    onesCount (a ∘ σ) = onesCount a := by
  apply Fin.ext
  exact Equiv.sum_comp σ (fun i => (a i).val)

/-- Symmetry is proved from the slot counts, rather than assumed as extra data. -/
def fromRecord (n : ℕ) (u : Fin (n + 1) → R) : symmetricForms R n :=
  ⟨coordinateForm R (fun a => u (onesCount a)), by
    intro σ v
    exact coordinateForm_invariant R _ (by intro σ a; rw [onesCount_comp]) σ v⟩

theorem fromRecord_component (n : ℕ) (u : Fin (n + 1) → R)
    (a : Fin n → SpinIndex) :
    (fromRecord R n u).val (fun i => basisVector R (a i)) = u (onesCount a) := by
  change coordinateForm R (fun b : Fin n → SpinIndex => u (onesCount b))
    (fun i => Pi.single (a i) 1) = _
  exact coordinateForm_basis R (fun b : Fin n → SpinIndex => u (onesCount b)) a

def fourFromRecord (u : Fin 5 → R) : SymmetricFour R := fromRecord R 4 u

theorem component_fourFromRecord (u : Fin 5 → R) (a b c d : SpinIndex) :
    component (fourFromRecord R u) a b c d = u (countIndex a b c d) := by
  have hv : ![basisVector R a, basisVector R b, basisVector R c, basisVector R d] =
      (fun i => basisVector R (![a, b, c, d] i)) := by
    funext i
    fin_cases i <;> rfl
  change (fromRecord R 4 u).val _ = _
  rw [hv, fromRecord_component]
  congr 1
  apply Fin.ext
  simp [onesCount, countIndex, Fin.sum_univ_succ, Nat.add_assoc]

theorem record_fourFromRecord (u : Fin 5 → R) : record (fourFromRecord R u) = u := by
  funext i
  fin_cases i <;> simp [record, component_fourFromRecord, countIndex]

theorem fourFromRecord_record (ψ : SymmetricFour R) : fourFromRecord R (record ψ) = ψ := by
  apply record_injective
  rw [record_fourFromRecord]

/-- Literal component records, with no factorial/binomial normalization. -/
def fourRecordLinearEquiv : SymmetricFour R ≃ₗ[R] (Fin 5 → R) where
  toFun := record
  invFun := fourFromRecord R
  left_inv := fourFromRecord_record R
  right_inv := record_fourFromRecord R
  map_add' ψ φ := by funext i; fin_cases i <;> rfl
  map_smul' c ψ := by funext i; fin_cases i <;> rfl

end ProjectiveTwistorEinsteinGerms.Spinor
