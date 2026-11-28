module

public import ProjectiveTwistorEinsteinGerms.Formal.ActualJacobiRecovery
public import ProjectiveTwistorEinsteinGerms.Formal.SpatialDiagonal

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalJacobiHomogeneity

open FixedTangent FormalNormalMetric FormalParallelTransport FormalRadialization
open FormalSpatialDiagonal FormalActualJacobiRecovery FormalActualVariationGram
open scoped BigOperators

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem inverseDenominator_spatial (n : ℕ) :
    FormalJacobi.inverseDenominator (Series R) n =
      MvPowerSeries.C (FormalJacobi.inverseDenominator R n) := by
  unfold FormalJacobi.inverseDenominator
  exact MvPowerSeries.algebraMap_apply

/-- Actual second-order recursion over Series R. The zero initial coefficient is
handled separately; its fictitious degree must not enter the successor arithmetic. -/
theorem coefficients_homogeneous (K : Index → Index → PowerSeries (Series R))
    (hK : ∀ (r : ℕ) (i j : Index),
      MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (K i j)) (r + 2))
    (v : Index → R) (n : ℕ) (i : Index) :
    MvPowerSeries.IsHomogeneous
      (FormalJacobi.coefficients (R := Series R) K (fun j => MvPowerSeries.C (v j)) n i)
      (n - 1) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
      cases n with
      | zero =>
          rw [FormalJacobi.coefficients]
          exact homogeneous_zero 0
      | succ n =>
          cases n with
          | zero =>
              rw [FormalJacobi.coefficients]
              exact homogeneous_C (v i)
          | succ n =>
              rw [FormalJacobi.coefficients_step]
              apply homogeneous_neg
              rw [inverseDenominator_spatial]
              have hc : MvPowerSeries.IsHomogeneous
                  (FormalJacobi.convolution K
                    (FormalJacobi.coefficients K (fun j => MvPowerSeries.C (v j))) n i)
                  (n + 1) := by
                unfold FormalJacobi.convolution
                apply homogeneous_sum
                intro j _
                apply homogeneous_sum
                intro k hk
                have hk' : k ≤ n := by
                  have hlt := Finset.mem_range.mp hk
                  omega
                apply (homogeneous_iff_coeff_zero _ _).mpr
                intro d hd
                by_cases hkn : k = n
                · subst k
                  simp only [Nat.sub_self,FormalJacobi.coefficients,Pi.zero_apply,mul_zero,map_zero]
                · have hp : MvPowerSeries.IsHomogeneous
                      (PowerSeries.coeff k (K i j) *
                        FormalJacobi.coefficients K (fun j => MvPowerSeries.C (v j)) (n - k) j)
                      ((k + 2) + ((n - k) - 1)) :=
                    MvPowerSeries.IsHomogeneous.mul (hK k i j)
                      (ih (n - k) (by omega) j)
                  have he : (k + 2) + ((n - k) - 1) = n + 1 := by omega
                  rw [he] at hp
                  exact MvPowerSeries.IsHomogeneous.coeff_eq_zero (@hp) hd
              have hm : MvPowerSeries.IsHomogeneous
                  (MvPowerSeries.C (FormalJacobi.inverseDenominator R n) *
                    FormalJacobi.convolution K
                      (FormalJacobi.coefficients K (fun j => MvPowerSeries.C (v j))) n i)
                  (0 + (n + 1)) :=
                MvPowerSeries.IsHomogeneous.mul
                  (homogeneous_C (FormalJacobi.inverseDenominator R n)) hc
              rw [zero_add] at hm
              exact @hm

theorem series_coefficient_homogeneous (K : Index → Index → PowerSeries (Series R))
    (hK : ∀ (r : ℕ) (i j : Index),
      MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (K i j)) (r + 2))
    (v : Index → R) (n : ℕ) (i : Index) :
    MvPowerSeries.IsHomogeneous
      (PowerSeries.coeff (n + 1) (FormalJacobi.series K (fun j => MvPowerSeries.C (v j)) i)) n := by
  rw [FormalJacobi.series_coeff]
  have h : MvPowerSeries.IsHomogeneous
      (FormalJacobi.coefficients K (fun j => MvPowerSeries.C (v j)) (n + 1) i)
      ((n + 1) - 1) := coefficients_homogeneous K hK v (n + 1) i
  rw [Nat.add_sub_cancel] at h
  exact @h

theorem coefficient_off_degree (K : Index → Index → PowerSeries (Series R))
    (hK : ∀ (r : ℕ) (i j : Index),
      MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (K i j)) (r + 2))
    (v : Index → R) (m : ℕ) (i : Index) (d : Index →₀ ℕ)
    (hm : m ≠ d.degree + 1) :
    MvPowerSeries.coeff d
      (PowerSeries.coeff m (FormalJacobi.series K (fun j => MvPowerSeries.C (v j)) i)) = 0 := by
  rw [FormalJacobi.series_coeff]
  by_cases hzero : m = 0
  · subst m
    rw [FormalJacobi.coefficients]
    exact map_zero _
  · exact MvPowerSeries.IsHomogeneous.coeff_eq_zero
      (coefficients_homogeneous K hK v m i) (by omega)

theorem spatial_support_singleton (K : Index → Index → PowerSeries (Series R))
    (hK : ∀ (r : ℕ) (i j : Index),
      MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (K i j)) (r + 2))
    (v : Index → R) (i : Index) (d : Index →₀ ℕ) :
    Function.support (fun m : ℕ => MvPowerSeries.coeff d
      (PowerSeries.coeff m (FormalJacobi.series K (fun j => MvPowerSeries.C (v j)) i))) ⊆
        {d.degree + 1} := by
  intro m hm
  change m = d.degree + 1
  by_contra he
  exact hm (coefficient_off_degree K hK v m i d he)

theorem spatial_coefficients_finite (K : Index → Index → PowerSeries (Series R))
    (hK : ∀ (r : ℕ) (i j : Index),
      MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (K i j)) (r + 2))
    (v : Index → R) (i : Index) (d : Index →₀ ℕ) :
    (fun m : ℕ => MvPowerSeries.coeff d
      (PowerSeries.coeff m (FormalJacobi.series K (fun j => MvPowerSeries.C (v j)) i))).HasFiniteSupport :=
  (Set.finite_singleton (d.degree + 1)).subset (spatial_support_singleton K hK v i d)

/-- The actual finite shifted readout is exactly the radial series with its one t shift. -/
theorem radial_readout_time_shift (K : TimeMatrix R)
    (hK : ∀ (r : ℕ) (i j : Index),
      MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (K i j)) (r + 2))
    (i j : Index) :
    PowerSeries.X * radial (recurrenceReadout K i j) =
      FormalJacobi.series K (fun k => MvPowerSeries.C (initialBasis j k)) i := by
  apply PowerSeries.ext
  intro m
  cases m with
  | zero =>
      rw [PowerSeries.coeff_zero_X_mul]
      have h := FormalJacobi.series_coeff (R := Series R) (fun a b => K a b)
        (fun k => MvPowerSeries.C (initialBasis (R := R) j k)) 0 i
      rw [FormalJacobi.coefficients] at h
      exact h.symm
  | succ n =>
      rw [PowerSeries.coeff_succ_X_mul]
      apply MvPowerSeries.ext
      intro d
      rw [spatial_time_coeff,recurrenceReadout_coeff]
      by_cases hd : d.degree = n
      · rw [ite_eq_left hd,hd]
      · rw [ite_eq_right hd]
        exact (coefficient_off_degree (fun a b => K a b) hK (initialBasis j)
          (n + 1) i d (by omega)).symm

theorem recurrenceReadout_coeff_finsum (K : TimeMatrix R)
    (hK : ∀ (r : ℕ) (i j : Index),
      MvPowerSeries.IsHomogeneous (PowerSeries.coeff r (K i j)) (r + 2))
    (i j : Index) (d : Index →₀ ℕ) :
    MvPowerSeries.coeff d (recurrenceReadout K i j) =
      ∑ᶠ m : ℕ, MvPowerSeries.coeff d
        (PowerSeries.coeff m (FormalJacobi.series K (fun k => MvPowerSeries.C (initialBasis j k)) i)) := by
  have h := finsum_eq_single
    (fun m : ℕ => MvPowerSeries.coeff d (PowerSeries.coeff m
      (FormalJacobi.series (R := Series R) (fun a b => K a b)
        (fun k => MvPowerSeries.C (initialBasis j k)) i))) (d.degree + 1)
    (fun m hm => coefficient_off_degree (fun a b => K a b) hK (initialBasis j) m i d hm)
  exact (recurrenceReadout_coeff K i j d).trans h.symm

end ProjectiveTwistorEinsteinGerms.FormalJacobiHomogeneity
