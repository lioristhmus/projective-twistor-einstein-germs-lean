module

public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinSlotAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteBiTensorPullback

open FixedTangent SpinConnectionAlgebra NestedFreeProjection Equiv
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Finite covariant kernel on ALL independent slots,no symmetry hypothesis. -/
def biPullback (A B : SpinMatrix) : BiArray ι κ →ₗ[ℂ] BiArray ι κ where
  toFun T u p := ∑ v : ι → SpinIndex,∑ w : κ → SpinIndex,
    ((∏ i : ι,A (v i) (u i)) * (∏ j : κ,B (w j) (p j))) * T v w
  map_add' T S := by
    funext u p
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c T := by
    funext u p
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _hv
    apply Finset.sum_congr rfl
    intro w _hw
    ring

theorem biPullback_apply (A B : SpinMatrix) (T : BiArray ι κ)
    (u : ι → SpinIndex) (p : κ → SpinIndex) :
    biPullback A B T u p = ∑ v : ι → SpinIndex,∑ w : κ → SpinIndex,
      ((∏ i : ι,A (v i) (u i)) * (∏ j : κ,B (w j) (p j))) * T v w := rfl

/-- Swapping native factors swaps matrices,but introduces NO conjugation. -/
theorem biPullback_flip (A B : SpinMatrix) (T : BiArray ι κ) :
    biPullback B A (fun p u => T u p) = fun p u => biPullback A B T u p := by
  funext p u
  rw [biPullback_apply,biPullback_apply,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _hv
  apply Finset.sum_congr rfl
  intro w _hw
  rw [mul_comm (∏ j : κ,B (w j) (p j)) (∏ i : ι,A (v i) (u i))]

theorem biPullback_reindex (A B : SpinMatrix) (T : BiArray ι κ)
    (π : Perm ι) (τ : Perm κ) :
    biPullback A B (reindex π τ T) = reindex π τ (biPullback A B T) := by
  funext u p
  change (∑ v : ι → SpinIndex,∑ w : κ → SpinIndex,
      ((∏ i : ι,A (v i) (u i)) * (∏ j : κ,B (w j) (p j))) * T (v ∘ π) (w ∘ τ)) =
    ∑ v : ι → SpinIndex,∑ w : κ → SpinIndex,
      ((∏ i : ι,A (v i) ((u ∘ π) i)) * (∏ j : κ,B (w j) ((p ∘ τ) j))) * T v w
  apply Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl SpinIndex))
  intro v
  apply Fintype.sum_equiv (Equiv.arrowCongr τ.symm (Equiv.refl SpinIndex))
  intro w
  change ((∏ i : ι,A (v i) (u i)) * (∏ j : κ,B (w j) (p j))) * T (v ∘ π) (w ∘ τ) =
    ((∏ i : ι,A (v (π i)) (u (π i))) * (∏ j : κ,B (w (τ j)) (p (τ j)))) *
      T (v ∘ π) (w ∘ τ)
  rw [Equiv.prod_comp π (fun i => A (v i) (u i)),
    Equiv.prod_comp τ (fun j => B (w j) (p j))]

/-- The ORIGINAL two normalized permutation sums,including empty slot sets. -/
theorem biPullback_average (A B : SpinMatrix) (T : BiArray ι κ) :
    biPullback A B (average T) = average (biPullback A B T) := by
  rw [TwoSpinSlotAction.average_as_sum T,map_smul,map_sum]
  simp only [map_sum,biPullback_reindex]
  exact (TwoSpinSlotAction.average_as_sum (biPullback A B T)).symm

theorem biPullback_original_average (A B : SpinMatrix) (r : ℕ) (T : HighestSpinor.Array r) :
    biPullback A B (HighestSpinor.average T) = HighestSpinor.average (biPullback A B T) := by
  simpa only [NestedFreeProjection.average_eq_original] using biPullback_average A B T

def pairedAssignments (σ : Type*) : (σ → Index) ≃ (σ → SpinIndex) × (σ → SpinIndex) where
  toFun q := ((fun s => (q s).1),(fun s => (q s).2))
  invFun p := fun s => (p.1 s,p.2 s)
  left_inv q := by
    funext s
    exact Prod.eta (q s)
  right_inv p := by
    rcases p with ⟨u,v⟩
    rfl

theorem sum_paired_assignments {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : (σ → Index) → ℂ) :
    (∑ q : σ → Index,F q) =
      ∑ u : σ → SpinIndex,∑ p : σ → SpinIndex,F (fun s => (u s,p s)) := by
  calc
    _ = ∑ a : (σ → SpinIndex) × (σ → SpinIndex),F ((pairedAssignments σ).symm a) :=
      Fintype.sum_equiv (pairedAssignments σ) _ _ (fun q => by simp)
    _ = _ := Fintype.sum_prod_type _

end ProjectiveTwistorEinsteinGerms.FiniteBiTensorPullback
