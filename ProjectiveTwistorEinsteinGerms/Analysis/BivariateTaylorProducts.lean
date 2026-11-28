module

public import ProjectiveTwistorEinsteinGerms.Analysis.BivariateTaylorDerivatives
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BivariateTaylorProducts

open Finset Filter Metric BivariateScalarTaylor BivariateTaylorInvariance
open ActualScalarCharacteristicField CharacteristicInverseDomain
open scoped BigOperators Topology ENNReal

def convolutionSeries (p q : FormalMultilinearSeries ℂ ℂ ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ
    (fun n => ∑ i ∈ range (n+1), p.coeff i*q.coeff (n-i))

theorem hasFPowerSeries_convolution (f g : ℂ → ℂ) (p q : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0) :
    HasFPowerSeriesAt (fun z => f z*g z) (convolutionSeries p q) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  obtain ⟨rp,hp⟩ := hp
  obtain ⟨rq,hq⟩ := hq
  filter_upwards [eball_mem_nhds (0 : ℂ) hp.r_pos,eball_mem_nhds (0 : ℂ) hq.r_pos] with z hz hzq
  have hzp : z ∈ eball (0 : ℂ) p.radius := by
    rw [mem_eball_zero_iff] at hz ⊢
    exact hz.trans_le hp.r_le
  have hzqq : z ∈ eball (0 : ℂ) q.radius := by
    rw [mem_eball_zero_iff] at hzq ⊢
    exact hzq.trans_le hq.r_le
  have hpn : Summable (fun n => ‖z^n*p.coeff n‖) := by
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] using p.summable_norm_apply hzp
  have hqn : Summable (fun n => ‖z^n*q.coeff n‖) := by
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] using q.summable_norm_apply hzqq
  have hps : HasSum (fun n => z^n*p.coeff n) (f z) := by
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,zero_add] using hp.hasSum hz
  have hqs : HasSum (fun n => z^n*q.coeff n) (g z) := by
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,zero_add] using hq.hasSum hzq
  have hm := hasSum_sum_range_mul_of_summable_norm hpn hqn
  rw [hps.tsum_eq,hqs.tsum_eq] at hm
  have hterms : (fun n => z^n*(∑ i ∈ range (n+1), p.coeff i*q.coeff (n-i))) =
      (fun n => ∑ i ∈ range (n+1), (z^i*p.coeff i)*(z^(n-i)*q.coeff (n-i))) := by
    funext n
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hpow : z^i*z^(n-i) = z^n := by
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
    rw [← hpow]
    ring
  simpa only [convolutionSeries,FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add,hterms] using hm

theorem one_variable_product_coefficient (f g : ℂ → ℂ)
    (p q r : FormalMultilinearSeries ℂ ℂ ℂ)
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (hr : HasFPowerSeriesAt (fun z => f z*g z) r 0) (n : ℕ) :
    r.coeff n = ∑ i ∈ range (n+1), p.coeff i*q.coeff (n-i) := by
  have h := hr.eq_formalMultilinearSeries (hasFPowerSeries_convolution f g p q hp hq)
  simpa only [convolutionSeries,FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff n) h

def lineSeries (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (u : PhaseSpace) :
    FormalMultilinearSeries ℂ ℂ ℂ := p.compContinuousLinearMap (ContinuousLinearMap.toSpanSingleton ℂ u)

theorem lineSeries_coeff (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (u : PhaseSpace) (n : ℕ) :
    (lineSeries p u).coeff n = p n (fun _ => u) := by
  unfold lineSeries FormalMultilinearSeries.coeff
  rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
  apply congrArg (p n)
  funext i
  simp

theorem hasFPowerSeries_line (f : PhaseSpace → ℂ) (p : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (hp : HasFPowerSeriesAt f p (0 : PhaseSpace)) (u : PhaseSpace) :
    HasFPowerSeriesAt (fun z : ℂ => f (z • u)) (lineSeries p u) 0 := by
  have h : HasFPowerSeriesAt f p ((ContinuousLinearMap.toSpanSingleton ℂ u) (0 : ℂ)) := by
    simpa using hp
  have hc := HasFPowerSeriesAt.compContinuousLinearMap
    (u := ContinuousLinearMap.toSpanSingleton ℂ u) (x := (0 : ℂ)) h
  simpa [lineSeries,Function.comp_def] using! hc

theorem diagonal_product_coefficient (f g : PhaseSpace → ℂ)
    (p q r : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (hr : HasFPowerSeriesAt (fun u => f u*g u) r 0) (n : ℕ) (u : PhaseSpace) :
    r n (fun _ => u) = ∑ i ∈ range (n+1), p i (fun _ => u)*q (n-i) (fun _ => u) := by
  have h := one_variable_product_coefficient (fun z : ℂ => f (z • u)) (fun z : ℂ => g (z • u))
    (lineSeries p u) (lineSeries q u) (lineSeries r u)
    (hasFPowerSeries_line f p hp u) (hasFPowerSeries_line g q hq u)
    (hasFPowerSeries_line (fun u => f u*g u) r hr u) n
  simpa only [lineSeries_coeff] using h

theorem homogeneous_product_polynomial (f g : PhaseSpace → ℂ)
    (p q r : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (hr : HasFPowerSeriesAt (fun u => f u*g u) r 0) (n : ℕ) :
    homogeneousPolynomial r n =
      ∑ i ∈ range (n+1), homogeneousPolynomial p i*homogeneousPolynomial q (n-i) := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,homogeneousPolynomial_eval]
  exact diagonal_product_coefficient f g p q r hp hq hr n (x,1)

def actualSquareSeries (A M R : ℝ) : FormalMultilinearSeries ℂ PhaseSpace ℂ :=
  Classical.choose ((actual_scalar_analyticAt_zero A M R).mul (actual_scalar_analyticAt_zero A M R))

theorem hasFPowerSeries_actualSquareSeries (A M R : ℝ) :
    HasFPowerSeriesAt (fun u => scalarSolution A M R u*scalarSolution A M R u)
      (actualSquareSeries A M R) ((0,0) : PhaseSpace) :=
  Classical.choose_spec ((actual_scalar_analyticAt_zero A M R).mul (actual_scalar_analyticAt_zero A M R))

theorem actual_square_homogeneous_polynomial (A M R : ℝ) (n : ℕ) :
    homogeneousPolynomial (actualSquareSeries A M R) n =
      ∑ i ∈ range (n+1), homogeneousPolynomial (actualSeries A M R) i*
        homogeneousPolynomial (actualSeries A M R) (n-i) :=
  homogeneous_product_polynomial (scalarSolution A M R) (scalarSolution A M R)
    (actualSeries A M R) (actualSeries A M R) (actualSquareSeries A M R)
    (hasFPowerSeries_actualSeries A M R) (hasFPowerSeries_actualSeries A M R)
    (hasFPowerSeries_actualSquareSeries A M R) n

end ProjectiveTwistorEinsteinGerms.BivariateTaylorProducts
