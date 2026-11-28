module

public import ProjectiveTwistorEinsteinGerms.Formal.OrderedTensorSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalFourSlotTransform

open FormalFiniteCovariantTensor FormalOrderedTensorSlots
open scoped BigOperators

def zeroSlotsEquiv : Fin 4 ≃ Slots 0 where
  toFun := Sum.inr
  invFun := Sum.elim Fin.elim0 id
  left_inv _ := rfl
  right_inv s := by
    rcases s with i | j
    · exact Fin.elim0 i
    · rfl

theorem zeroSlots_assignment {ι : Type*} (v : Fin 4 → ι) :
    (fun s => v (zeroSlotsEquiv.symm s)) = Sum.elim Fin.elim0 v := by
  funext s
  rcases s with i | j
  · exact Fin.elim0 i
  · rfl

theorem transform_zeroSlots {ι S : Type*} [Fintype ι] [CommRing S]
    (M : ι → ι → S) (T : (Slots 0 → ι) → S) (v : Fin 4 → ι) :
    transform M T (Sum.elim Fin.elim0 v) =
      transform M (fun q : Fin 4 → ι => T (Sum.elim Fin.elim0 q)) v := by
  have h := transform_reindex zeroSlotsEquiv.symm M T v
  simpa only [zeroSlots_assignment] using h.symm

def four {ι : Type*} (a b c d : ι) : Fin 4 → ι :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0)))

theorem sum_fin_functions_zero {ι S : Type*} [Fintype ι] [CommRing S]
    (F : (Fin 0 → ι) → S) :
    (∑ q : Fin 0 → ι, F q) = F Fin.elim0 := by
  classical
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → ι)]
  · intro q _ hq
    apply False.elim
    apply hq
    funext i
    exact Fin.elim0 i
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem sum_four_functions {ι S : Type*} [Fintype ι] [CommRing S]
    (F : (Fin 4 → ι) → S) :
    (∑ q : Fin 4 → ι, F q) = ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, F (four a b c d) := by
  rw [sum_fin_functions_succ 3]
  simp_rw [sum_fin_functions_succ 2,sum_fin_functions_succ 1,
    sum_fin_functions_succ 0,sum_fin_functions_zero]
  rfl

/-- All four covariant slots are transformed; no curvature symmetries are assumed. -/
theorem transform_four {ι S : Type*} [Fintype ι] [CommRing S]
    (M : ι → ι → S) (T : (Fin 4 → ι) → S) (i j k l : ι) :
    transform M T (four i j k l) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        (M i a * M j b * M k c * M l d) * T (four a b c d) := by
  unfold transform
  rw [sum_four_functions]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp only [four,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.prod_univ_zero,mul_one]
  ring

end ProjectiveTwistorEinsteinGerms.FormalFourSlotTransform
