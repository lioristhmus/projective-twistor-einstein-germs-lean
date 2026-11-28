module

public import ProjectiveTwistorEinsteinGerms.Formal.PrescribedMetric
public import ProjectiveTwistorEinsteinGerms.Formal.JacobiHomogeneity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalCompletedOperatorHomogeneity

open FixedTangent Spinor FormalNormalMetric FormalParallelTransport FormalRadialization
open FormalSpatialDiagonal FormalOrderedTensorSlots FormalOrderedCovariantTaylor
open FormalFourSlotTransform FormalParallelCurvatureJacobi FormalOrderedCurvatureUniqueness
open FormalOriginalCompletedCurvature FormalActualVariationGram FormalActualJacobiRecovery
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

omit [Algebra ℂ R] in
theorem homogeneous_coordinate_prod (r : ℕ) (v : Fin r → Index) :
    MvPowerSeries.IsHomogeneous (∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) r := by
  induction r with
  | zero =>
      rw [Fin.prod_univ_zero]
      have h : MvPowerSeries.IsHomogeneous (MvPowerSeries.C (1 : R) : Series R) 0 :=
        homogeneous_C 1
      rw [map_one] at h
      exact @h
  | succ r ih =>
      rw [Fin.prod_univ_succ]
      have hm : MvPowerSeries.IsHomogeneous
          (MvPowerSeries.X (v 0) * ∏ i : Fin r, (MvPowerSeries.X (v i.succ) : Series R))
          (1 + r) := MvPowerSeries.IsHomogeneous.mul (homogeneous_X (R := R) (v 0))
            (ih (fun i => v i.succ))
      rw [Nat.add_comm 1 r] at hm
      exact @hm

theorem inverseFactorial_spatial (r : ℕ) :
    inverseFactorial (Series R) r = MvPowerSeries.C (inverseFactorial R r) := by
  unfold inverseFactorial
  exact MvPowerSeries.algebraMap_apply

theorem prescribedSeries_coefficient_homogeneous
    (C : (r : ℕ) → (Slots r → Index) → R) (w : Fin 4 → Index) (r : ℕ) :
    MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (prescribedSeries C w)) r := by
  rw [prescribedSeries_coeff,inverseFactorial_spatial]
  have hsum : MvPowerSeries.IsHomogeneous
      (∑ v : Fin r → Index, (∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) *
        MvPowerSeries.C (C r (Sum.elim v w))) r := by
    apply homogeneous_sum
    intro v _
    have hm : MvPowerSeries.IsHomogeneous
        ((∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) *
          MvPowerSeries.C (C r (Sum.elim v w))) (r + 0) :=
      MvPowerSeries.IsHomogeneous.mul (homogeneous_coordinate_prod (R := R) r v)
        (homogeneous_C (C r (Sum.elim v w)))
    rw [add_zero] at hm
    exact @hm
  have hm : MvPowerSeries.IsHomogeneous
      (MvPowerSeries.C (inverseFactorial R r) *
        ∑ v : Fin r → Index, (∏ i : Fin r, (MvPowerSeries.X (v i) : Series R)) *
          MvPowerSeries.C (C r (Sum.elim v w))) (0 + r) :=
    MvPowerSeries.IsHomogeneous.mul (homogeneous_C (inverseFactorial R r)) hsum
  rw [zero_add] at hm
  exact @hm

theorem prescribedLower_coefficient_homogeneous
    (C : (r : ℕ) → (Slots r → Index) → R) (r : ℕ) (i j : Index) :
    MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (prescribedLower C i j)) (r + 2) := by
  change MvPowerSeries.IsHomogeneous
    (PowerSeries.coeff r (∑ b : Index, ∑ c : Index,
      prescribedSeries C (four j b c i) * PowerSeries.C (MvPowerSeries.X b) *
        PowerSeries.C (MvPowerSeries.X c))) (r + 2)
  rw [map_sum]
  apply homogeneous_sum
  intro b _
  rw [map_sum]
  apply homogeneous_sum
  intro c _
  rw [PowerSeries.coeff_mul_C,PowerSeries.coeff_mul_C]
  have hm : MvPowerSeries.IsHomogeneous
      (PowerSeries.coeff r (prescribedSeries C (four j b c i)) * MvPowerSeries.X b *
        MvPowerSeries.X c) ((r + 1) + 1) :=
    MvPowerSeries.IsHomogeneous.mul
      (MvPowerSeries.IsHomogeneous.mul (prescribedSeries_coefficient_homogeneous C (four j b c i) r)
        (homogeneous_X (R := R) b)) (homogeneous_X (R := R) c)
  rw [Nat.add_assoc] at hm
  exact @hm

theorem prescribedOperator_coefficient_homogeneous
    (C : (r : ℕ) → (Slots r → Index) → R) (r : ℕ) (i j : Index) :
    MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (prescribedOperator C i j)) (r + 2) := by
  change MvPowerSeries.IsHomogeneous
    (PowerSeries.coeff r (∑ q : Index, etaTime i q * prescribedLower C q j)) (r + 2)
  rw [map_sum]
  apply homogeneous_sum
  intro q _
  change MvPowerSeries.IsHomogeneous
    (PowerSeries.coeff r (PowerSeries.C (MvPowerSeries.C (metricOver R i q)) *
      prescribedLower C q j)) (r + 2)
  rw [PowerSeries.coeff_C_mul]
  have hm : MvPowerSeries.IsHomogeneous
      (MvPowerSeries.C (metricOver R i q) * PowerSeries.coeff r (prescribedLower C q j))
      (0 + (r + 2)) := MvPowerSeries.IsHomogeneous.mul (homogeneous_C (metricOver R i q))
        (prescribedLower_coefficient_homogeneous C r q j)
  rw [zero_add] at hm
  exact @hm

/-- Homogeneity belongs to the SAME literal original completed operator. -/
theorem completedOperator_coefficient_homogeneous (U : FreeLists R) (Λ : R)
    (r : ℕ) (i j : Index) :
    MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (completedOperator U Λ i j)) (r + 2) :=
  prescribedOperator_coefficient_homogeneous (completedC U Λ) r i j

theorem completed_Jacobi_coefficient_homogeneous (U : FreeLists R) (Λ : R)
    (v : Index → R) (n : ℕ) (i : Index) :
    MvPowerSeries.IsHomogeneous
      (PowerSeries.coeff (n + 1)
        (FormalJacobi.series (completedOperator U Λ) (fun j => MvPowerSeries.C (v j)) i)) n :=
  FormalJacobiHomogeneity.series_coefficient_homogeneous
    (fun a b => completedOperator U Λ a b)
    (completedOperator_coefficient_homogeneous U Λ) v n i

theorem completed_Jacobi_fixed_spatial_finite (U : FreeLists R) (Λ : R)
    (v : Index → R) (i : Index) (d : Index →₀ ℕ) :
    (fun m : ℕ => MvPowerSeries.coeff d (PowerSeries.coeff m
      (FormalJacobi.series (completedOperator U Λ) (fun j => MvPowerSeries.C (v j)) i))).HasFiniteSupport :=
  FormalJacobiHomogeneity.spatial_coefficients_finite
    (fun a b => completedOperator U Λ a b)
    (completedOperator_coefficient_homogeneous U Λ) v i d

/-- The actual same-C finite shifted readout recovers the original initialized series. -/
theorem completed_readout_radial (U : FreeLists R) (Λ : R) (i j : Index) :
    PowerSeries.X * radial (recurrenceReadout (completedOperator U Λ) i j) =
      FormalJacobi.series (completedOperator U Λ)
        (fun k => MvPowerSeries.C (initialBasis j k)) i :=
  FormalJacobiHomogeneity.radial_readout_time_shift
    (completedOperator U Λ)
    (completedOperator_coefficient_homogeneous U Λ) i j

end ProjectiveTwistorEinsteinGerms.FormalCompletedOperatorHomogeneity
