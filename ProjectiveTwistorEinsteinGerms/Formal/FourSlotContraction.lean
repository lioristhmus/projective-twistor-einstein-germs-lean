module

public import ProjectiveTwistorEinsteinGerms.Formal.FourSlotTransform

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalFourSlotContraction

open scoped BigOperators

variable {ι S : Type*} [Fintype ι] [CommRing S]

theorem contract_vector (P : ι → ι → S) (x : ι → S)
    (hx : ∀ b, (∑ u : ι, P b u * x u) = x b) (F : ι → S) :
    (∑ u : ι, (∑ b : ι, P b u * F b) * x u) = ∑ b : ι, x b * F b := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (∑ u : ι, P b u * x u) * F b := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by rw [hx b]

theorem contract_pair (P : ι → ι → S) (x : ι → S)
    (hx : ∀ b, (∑ u : ι, P b u * x u) = x b) (F : ι → ι → S) :
    (∑ u : ι, ∑ v : ι, (∑ b : ι, ∑ c : ι, (P b u * P c v) * F b c) * x u * x v) =
      ∑ b : ι, ∑ c : ι, F b c * x b * x c := by
  have hfirst (v : ι) :
      (∑ u : ι, (∑ b : ι, ∑ c : ι, (P b u * P c v) * F b c) * x u) =
        ∑ b : ι, x b * (∑ c : ι, P c v * F b c) := by
    simpa only [Finset.mul_sum,mul_assoc] using
      (contract_vector P x hx (fun b => ∑ c : ι, P c v * F b c))
  calc
    _ = ∑ v : ι, (∑ u : ι,
        (∑ b : ι, ∑ c : ι, (P b u * P c v) * F b c) * x u) * x v := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ v : ι, (∑ b : ι, x b * (∑ c : ι, P c v * F b c)) * x v := by
      simp_rw [hfirst]
    _ = ∑ b : ι, x b * (∑ v : ι, (∑ c : ι, P c v * F b c) * x v) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = ∑ b : ι, x b * (∑ c : ι, x c * F b c) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [contract_vector P x hx]
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring

private theorem split_four (P : ι → ι → S) (T : ι → ι → ι → ι → S)
    (j u v i : ι) :
    (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      (P a j * P b u * P c v * P d i) * T a b c d) =
      ∑ a : ι, ∑ d : ι, (P a j * P d i) *
        (∑ b : ι, ∑ c : ι, (P b u * P c v) * T a b c d) := by
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∑ b : ι, ∑ d : ι, ∑ c : ι,
        (P a j * P b u * P c v * P d i) * T a b c d := by
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    _ = ∑ d : ι, ∑ b : ι, ∑ c : ι,
        (P a j * P b u * P c v * P d i) * T a b c d := Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring

private theorem sum_swap_pairs (F : ι → ι → ι → ι → S) :
    (∑ u : ι, ∑ v : ι, ∑ a : ι, ∑ d : ι, F u v a d) =
      ∑ a : ι, ∑ d : ι, ∑ u : ι, ∑ v : ι, F u v a d := by
  calc
    _ = ∑ u : ι, ∑ a : ι, ∑ v : ι, ∑ d : ι, F u v a d := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = ∑ a : ι, ∑ u : ι, ∑ v : ι, ∑ d : ι, F u v a d := Finset.sum_comm
    _ = ∑ a : ι, ∑ u : ι, ∑ d : ι, ∑ v : ι, F u v a d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm

/-- Both middle slots of the FULL four-slot transform contract using P*x=x. -/
theorem contract_four (P : ι → ι → S) (x : ι → S)
    (hx : ∀ b, (∑ u : ι, P b u * x u) = x b)
    (T : ι → ι → ι → ι → S) (i j : ι) :
    (∑ u : ι, ∑ v : ι, (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
      (P a j * P b u * P c v * P d i) * T a b c d) * x u * x v) =
      ∑ a : ι, ∑ d : ι, (P a j * P d i) *
        (∑ b : ι, ∑ c : ι, T a b c d * x b * x c) := by
  calc
    _ = ∑ u : ι, ∑ v : ι, (∑ a : ι, ∑ d : ι, (P a j * P d i) *
        (∑ b : ι, ∑ c : ι, (P b u * P c v) * T a b c d)) * x u * x v := by
      simp_rw [split_four]
    _ = ∑ a : ι, ∑ d : ι, (P a j * P d i) *
        (∑ u : ι, ∑ v : ι, (∑ b : ι, ∑ c : ι,
          (P b u * P c v) * T a b c d) * x u * x v) := by
      simp only [Finset.sum_mul,Finset.mul_sum]
      rw [sum_swap_pairs]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro d _
      rw [contract_pair P x hx]

end ProjectiveTwistorEinsteinGerms.FormalFourSlotContraction
