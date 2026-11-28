module

public import ProjectiveTwistorEinsteinGerms.Analysis.BivariateTaylorInvariance
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualScalarInitialTaylor

open Finset Filter Metric BivariateScalarTaylor CharacteristicInverseDomain CharacteristicScalarPDE
open ActualScalarCharacteristicBounds
open scoped BigOperators Topology NNReal

theorem zero_time_degree_sum (c : ℕ → ℕ → ℂ) (n : ℕ) (z : ℂ) :
    (∑ k ∈ range (n+1), c k (n-k)*(0 : ℂ)^k*z^(n-k)) = c 0 n*z^n := by
  calc
    _ = c 0 (n-0)*(0 : ℂ)^0*z^(n-0) := by
      apply sum_eq_single 0
      · intro k _hk hk
        rw [zero_pow hk,mul_zero,zero_mul]
      · intro hn
        exact False.elim (hn (mem_range.mpr (Nat.succ_pos n)))
    _ = _ := by simp

theorem actual_zero_time_hasSum (A M R : ℝ) :
    ∃ radius : ℝ≥0, 0 < radius ∧ ∀ z : ℂ, ‖z‖ < (radius : ℝ) →
      HasSum (fun r => actualCoefficient A M R 0 r*z^r) (scalarSolution A M R (0,z)) := by
  obtain ⟨radius,hradius,hexp⟩ := actual_coefficient_expansion A M R
  refine ⟨radius,hradius,?_⟩
  intro z hz
  have h := (hexp 0 z (by simpa only [norm_zero,zero_add] using hz)).2
  simpa only [zero_time_degree_sum] using h

def actualInitialSeries (A M R : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun r => actualCoefficient A M R 0 r)

theorem hasFPowerSeries_actualInitialSeries (A M R : ℝ) :
    HasFPowerSeriesAt (fun z => scalarSolution A M R (0,z)) (actualInitialSeries A M R) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  obtain ⟨radius,hradius,hseries⟩ := actual_zero_time_hasSum A M R
  have hr : 0 < (radius : ℝ) := hradius
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  have hzn : ‖z‖ < (radius : ℝ) := by simpa only [mem_ball,dist_zero_right] using hz
  simpa only [actualInitialSeries,FormalMultilinearSeries.coeff_ofScalars,zero_add,smul_eq_mul,mul_comm]
    using hseries z hzn

theorem geometric_initial_hasSum (M R : ℝ) (hR : 0 < R) (z : ℂ) (hz : ‖z‖ < R) :
    HasSum (fun r : ℕ => ((M/R^r : ℝ) : ℂ)*z^r) (initialValue M R z) := by
  have hratio : ‖z/(R : ℂ)‖ < 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact (div_lt_one hR).mpr hz
  have h := (hasSum_geometric_of_norm_lt_one hratio).mul_left (M : ℂ)
  simpa [initialValue,div_pow,div_eq_mul_inv,mul_pow,inv_pow,mul_assoc,mul_comm,mul_left_comm] using h

def geometricInitialSeries (M R : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun r => ((M/R^r : ℝ) : ℂ))

theorem hasFPowerSeries_geometricInitialSeries (M R : ℝ) (hR : 0 < R) :
    HasFPowerSeriesAt (initialValue M R) (geometricInitialSeries M R) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [ball_mem_nhds (0 : ℂ) hR] with z hz
  have hzn : ‖z‖ < R := by simpa only [mem_ball,dist_zero_right] using hz
  simpa only [geometricInitialSeries,FormalMultilinearSeries.coeff_ofScalars,zero_add,smul_eq_mul,mul_comm]
    using geometric_initial_hasSum M R hR z hzn

theorem actual_initial_value_eventually (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) :
    (fun z => scalarSolution A M R (0,z)) =ᶠ[𝓝 0] initialValue M R := by
  obtain ⟨rho,T,hrho,_hR8,_hreserve,hT,hdata⟩ := actual_original_bounded_scalar_PDE A M R hM hR
  filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < rho/2 by positivity)] with z hz
  have hzn : ‖z‖ < rho/2 := by simpa only [mem_ball,dist_zero_right] using hz
  exact (hdata 0 z (by simpa only [norm_zero] using hT) hzn).2.2.1

/-- ALL actual ordinary initial Taylor coefficients are exactly the original geometric coefficients. -/
theorem actual_initial_coefficient (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) (r : ℕ) :
    actualCoefficient A M R 0 r = ((M/R^r : ℝ) : ℂ) := by
  have he := (hasFPowerSeries_actualInitialSeries A M R).eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeries_geometricInitialSeries M R hR) (actual_initial_value_eventually A M R hM hR)
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff r) he
  simpa only [actualInitialSeries,geometricInitialSeries,FormalMultilinearSeries.coeff_ofScalars] using hc

end ProjectiveTwistorEinsteinGerms.ActualScalarInitialTaylor
