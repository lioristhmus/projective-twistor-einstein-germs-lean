module

public import ProjectiveTwistorEinsteinGerms.Formal.CompletedCurvatureSymmetries

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalCompletedOperatorKernels

open FixedTangent Spinor FormalNormalMetric FormalParallelTransport FormalRadialParallel
open FormalOrderedTensorSlots FormalOrderedCovariantTaylor FormalFourSlotTransform
open FormalParallelCurvatureJacobi FormalOrderedCurvatureUniqueness
open FormalOriginalCompletedCurvature FormalCompletedCurvatureSymmetries
open scoped BigOperators Matrix

section SkewSum

variable {S ι : Type*} [CommRing S] [Algebra ℂ S] [Fintype ι]

/-- Cancellation uses only the complex scalar half, not a domain or field assumption. -/
theorem skew_double_sum_eq_zero (f : ι → ι → S) (hf : ∀ i j, f i j = -f j i) :
    (∑ i, ∑ j, f i j) = 0 := by
  have hs : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    calc
      _ = ∑ j, ∑ i, f i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -f j i := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        exact hf i j
      _ = _ := by simp only [Finset.sum_neg_distrib]
  have hz : (∑ i, ∑ j, f i j) + (∑ i, ∑ j, f i j) = 0 :=
    eq_neg_iff_add_eq_zero.mp hs
  have hh : (algebraMap ℂ S (1 / 2) : S) + algebraMap ℂ S (1 / 2) = 1 := by
    rw [← map_add]
    norm_num
  calc
    _ = (algebraMap ℂ S (1 / 2) + algebraMap ℂ S (1 / 2)) * (∑ i, ∑ j, f i j) := by
      rw [hh,one_mul]
    _ = algebraMap ℂ S (1 / 2) * ((∑ i, ∑ j, f i j) + (∑ i, ∑ j, f i j)) := by ring
    _ = 0 := by rw [hz,mul_zero]

end SkewSum

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def FirstAntisymmetric (C : (r : ℕ) → (Slots r → Index) → R) : Prop :=
  ∀ r (v : Fin r → Index) a b c d,
    C r (Sum.elim v (four b a c d)) = -C r (Sum.elim v (four a b c d))

def LastAntisymmetric (C : (r : ℕ) → (Slots r → Index) → R) : Prop :=
  ∀ r (v : Fin r → Index) a b c d,
    C r (Sum.elim v (four a b d c)) = -C r (Sum.elim v (four a b c d))

theorem prescribedSeries_first_swap (C : (r : ℕ) → (Slots r → Index) → R)
    (hC : FirstAntisymmetric C) (a b c d : Index) :
    prescribedSeries C (four b a c d) = -prescribedSeries C (four a b c d) := by
  apply PowerSeries.ext
  intro r
  rw [map_neg,prescribedSeries_coeff,prescribedSeries_coeff,← mul_neg]
  apply congrArg (fun z : Series R => inverseFactorial (Series R) r * z)
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [hC r v a b c d,map_neg,mul_neg]

theorem prescribedSeries_last_swap (C : (r : ℕ) → (Slots r → Index) → R)
    (hC : LastAntisymmetric C) (a b c d : Index) :
    prescribedSeries C (four a b d c) = -prescribedSeries C (four a b c d) := by
  apply PowerSeries.ext
  intro r
  rw [map_neg,prescribedSeries_coeff,prescribedSeries_coeff,← mul_neg]
  apply congrArg (fun z : Series R => inverseFactorial (Series R) r * z)
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [hC r v a b c d,map_neg,mul_neg]

theorem prescribedLower_right_kernel (C : (r : ℕ) → (Slots r → Index) → R)
    (hC : FirstAntisymmetric C) (i : Index) :
    (∑ j : Index, prescribedLower C i j * velocity j) = 0 := by
  simp only [prescribedLower,Finset.sum_mul]
  apply skew_double_sum_eq_zero
  intro j b
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [prescribedSeries_first_swap C hC b j c i]
  ring

theorem prescribedLower_left_kernel (C : (r : ℕ) → (Slots r → Index) → R)
    (hC : LastAntisymmetric C) (j : Index) :
    (∑ i : Index, velocity i * prescribedLower C i j) = 0 := by
  simp only [prescribedLower,Finset.mul_sum]
  calc
    _ = ∑ i : Index, ∑ c : Index, ∑ b : Index,
        velocity i * (prescribedSeries C (four j b c i) * velocity b * velocity c) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = 0 := by
      apply skew_double_sum_eq_zero
      intro i c
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [prescribedSeries_last_swap C hC j b i c]
      ring

theorem constant_fixedLinear (i : Index) :
    PowerSeries.C (fixedLinear (R := R) i) = ∑ a : Index, velocity a * etaTime a i := by
  unfold fixedLinear
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul]
  change PowerSeries.C (eta i a) * velocity a = velocity a * PowerSeries.C (eta a i)
  rw [eta_symmetric i a,mul_comm]

theorem eta_prescribedOperator (C : (r : ℕ) → (Slots r → Index) → R) :
    etaTime * prescribedOperator C = prescribedLower C := by
  rw [prescribedOperator,← Matrix.mul_assoc,etaTime_squared,one_mul]

theorem prescribedOperator_right_kernel (C : (r : ℕ) → (Slots r → Index) → R)
    (hC : FirstAntisymmetric C) (i : Index) :
    (∑ j : Index, prescribedOperator C i j * velocity j) = 0 := by
  change (∑ j : Index, (∑ q : Index, etaTime i q * prescribedLower C q j) * velocity j) = 0
  calc
    _ = ∑ q : Index, etaTime i q * (∑ j : Index, prescribedLower C q j * velocity j) := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp only [prescribedLower_right_kernel C hC,mul_zero,Finset.sum_const_zero]

theorem prescribedOperator_left_kernel (C : (r : ℕ) → (Slots r → Index) → R)
    (hC : LastAntisymmetric C) (j : Index) :
    (∑ i : Index, PowerSeries.C (fixedLinear i) * prescribedOperator C i j) = 0 := by
  simp only [constant_fixedLinear,Finset.sum_mul]
  calc
    _ = ∑ a : Index, velocity a * (∑ i : Index, etaTime a i * prescribedOperator C i j) := by
      simp only [Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ a : Index, velocity a * prescribedLower C a j := by
      apply Finset.sum_congr rfl
      intro a _
      have he := congrArg (fun M : TimeMatrix R => M a j) (eta_prescribedOperator C)
      change (∑ i : Index, etaTime a i * prescribedOperator C i j) = prescribedLower C a j at he
      rw [he]
    _ = 0 := prescribedLower_left_kernel C hC j

theorem completedOperator_right_kernel (U : FreeLists R) (Λ : R) (i : Index) :
    (∑ j : Index, completedOperator U Λ i j * velocity j) = 0 :=
  prescribedOperator_right_kernel (completedC U Λ) (completedC_first_swap U Λ) i

theorem completedOperator_left_kernel (U : FreeLists R) (Λ : R) (j : Index) :
    (∑ i : Index, PowerSeries.C (fixedLinear i) * completedOperator U Λ i j) = 0 :=
  prescribedOperator_left_kernel (completedC U Λ) (completedC_last_swap U Λ) j

end ProjectiveTwistorEinsteinGerms.FormalCompletedOperatorKernels
