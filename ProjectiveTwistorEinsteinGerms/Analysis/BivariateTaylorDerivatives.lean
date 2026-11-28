module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualScalarInitialTaylor
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BivariateTaylorDerivatives

open Finset Filter Metric ContinuousLinearMap
open BivariateScalarTaylor BivariateTaylorInvariance ActualScalarCharacteristicField
open CharacteristicInverseDomain CharacteristicScalarPDE
open scoped BigOperators Topology

theorem polynomial_hasDerivAt (p : Polynomial ℂ) (x : ℂ) :
    HasDerivAt (fun y => p.eval y) (p.derivative.eval x) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using! hp.add hq
  | monomial n a =>
    simpa [mul_assoc,Polynomial.derivative_monomial] using! (hasDerivAt_pow n x).const_mul a

def directionSeries (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (v : PhaseSpace) :
    FormalMultilinearSeries ℂ PhaseSpace ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ v).compFormalMultilinearSeries p.derivSeries

theorem directionSeries_apply (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (v : PhaseSpace)
    (n : ℕ) (w : Fin n → PhaseSpace) : directionSeries p v n w = p.derivSeries n w v := rfl

/-- General directional diagonal derivative,without symmetry of the multilinear representative. -/
theorem derivSeries_diagonal_linearDeriv (p : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (n : ℕ) (u v : PhaseSpace) :
    p.derivSeries n (fun _ => u) v = (p (n+1)).linearDeriv (fun _ => u) (fun _ => v) := by
  have h : p.derivSeries n (fun _ => u) v =
      (p (1+n)).linearDeriv (fun _ => u) (fun _ => v) := by
    simp only [FormalMultilinearSeries.derivSeries,compFormalMultilinearSeries_apply,
      FormalMultilinearSeries.changeOriginSeries,compContinuousMultilinearMap_coe,
      ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_coe,Function.comp_apply,map_sum,
      _root_.sum_apply,continuousMultilinearCurryFin1_apply,Matrix.zero_empty]
    simp_rw [Fin.snoc_zero,FormalMultilinearSeries.changeOriginSeriesTerm_apply]
    rw [ContinuousMultilinearMap.linearDeriv_apply]
    let c : Fin (1+n) → {s : Finset (Fin (1+n)) // s.card = n} := fun i =>
      ⟨{i}ᶜ,by rw [card_compl,Fintype.card_fin,card_singleton]; omega⟩
    have hbij : Function.Bijective c := by
      constructor
      · intro i j hij
        exact singleton_injective (compl_injective (Subtype.ext_iff.mp hij))
      · rintro ⟨s,hs⟩
        have hc : sᶜ.card = 1 := by rw [card_compl,Fintype.card_fin,hs]; omega
        obtain ⟨i,hi⟩ := card_eq_one.mp hc
        exact ⟨i,Subtype.ext (compl_eq_comm.mp hi)⟩
    refine (Fintype.sum_bijective c hbij _ _ ?_).symm
    intro i
    apply congrArg (p (1+n))
    funext j
    by_cases hji : j = i
    · subst j
      simp [c,Finset.piecewise]
    · simp [c,Finset.piecewise,hji,Function.update_of_ne]
  have hm := congrArg
    (fun m : ℕ => (p m).linearDeriv (fun _ : Fin m => u) (fun _ : Fin m => v))
    (Nat.add_comm 1 n)
  exact h.trans hm

theorem hasFPowerSeries_direction (f : PhaseSpace → ℂ) (p : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (x v : PhaseSpace) (hp : HasFPowerSeriesAt f p x) :
    HasFPowerSeriesAt (fun u => fderiv ℂ f u v) (directionSeries p v) x := by
  obtain ⟨r,hr⟩ := hp
  refine ⟨r,?_⟩
  simpa [directionSeries,Function.comp_def] using!
    (ContinuousLinearMap.apply ℂ ℂ v).comp_hasFPowerSeriesOnBall hr.fderiv

theorem time_derivative_polynomial (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n : ℕ) :
    homogeneousPolynomial (directionSeries p (1,0)) n = (homogeneousPolynomial p (n+1)).derivative := by
  apply Polynomial.funext
  intro x
  rw [homogeneousPolynomial_eval]
  have hpi : HasFDerivAt (fun t : ℂ => fun _ : Fin (n+1) => ((t,1) : PhaseSpace))
      (ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.inl ℂ ℂ ℂ)) x :=
    hasFDerivAt_pi.mpr (fun _ => hasFDerivAt_prodMk_left x (1 : ℂ))
  have hm := ((p (n+1)).hasFDerivAt (fun _ => ((x,1) : PhaseSpace))).comp_hasDerivAt x hpi.hasDerivAt
  have hm' : HasDerivAt (fun t => p (n+1) (fun _ => ((t,1) : PhaseSpace)))
      (directionSeries p (1,0) n (fun _ => (x,1))) x := by
    rw [directionSeries_apply,derivSeries_diagonal_linearDeriv]
    simpa [Function.comp_def] using! hm
  have heq : (fun t => p (n+1) (fun _ => ((t,1) : PhaseSpace))) =ᶠ[𝓝 x]
      (fun t => (homogeneousPolynomial p (n+1)).eval t) :=
    Filter.Eventually.of_forall (fun t => (homogeneousPolynomial_eval p (n+1) t).symm)
  exact hm'.unique ((polynomial_hasDerivAt (homogeneousPolynomial p (n+1)) x).congr_of_eventuallyEq heq)

theorem spatial_derivative_polynomial (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n : ℕ) :
    homogeneousPolynomial (directionSeries p (0,1)) n =
      Polynomial.C ((n+1 : ℕ) : ℂ)*homogeneousPolynomial p (n+1)-
        Polynomial.X*(homogeneousPolynomial p (n+1)).derivative := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    homogeneousPolynomial_eval]
  let L := p.derivSeries n (fun _ => ((x,1) : PhaseSpace))
  have heuler : L (x,1) = ((n+1 : ℕ) : ℂ)*p (n+1) (fun _ => (x,1)) := by
    simpa only [nsmul_eq_mul] using p.derivSeries_apply_diag n ((x,1) : PhaseSpace)
  have hlin : L (x,1) = x*L (1,0)+L (0,1) := by
    have hs : ((x,1) : PhaseSpace) = x • ((1,0) : PhaseSpace)+(0,1) := by ext <;> simp
    calc
      L (x,1) = L (x • ((1,0) : PhaseSpace)+(0,1)) := congrArg L hs
      _ = x*L (1,0)+L (0,1) := by rw [map_add,map_smul,smul_eq_mul]
  have htime : L (1,0) = (homogeneousPolynomial p (n+1)).derivative.eval x := by
    have h := congrArg (fun q : Polynomial ℂ => q.eval x) (time_derivative_polynomial p n)
    simpa only [homogeneousPolynomial_eval,directionSeries_apply] using h
  change L (0,1) = ((n+1 : ℕ) : ℂ)*p (n+1) (fun _ => (x,1))-
    x*(homogeneousPolynomial p (n+1)).derivative.eval x
  rw [← htime]
  rw [hlin] at heuler
  linear_combination heuler

theorem coeff_X_mul_derivative (p : Polynomial ℂ) (k : ℕ) :
    (Polynomial.X*p.derivative).coeff k = (k : ℂ)*p.coeff k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    push_cast
    ring

theorem coefficient_time_derivative (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (k r : ℕ) :
    coefficient (directionSeries p (1,0)) k r = ((k+1 : ℕ) : ℂ)*coefficient p (k+1) r := by
  have h := congrArg (fun q : Polynomial ℂ => q.coeff k) (time_derivative_polynomial p (k+r))
  rw [homogeneousPolynomial_coeff _ (k+r) k (by omega),Polynomial.coeff_derivative,
    homogeneousPolynomial_coeff p (k+r+1) (k+1) (by omega)] at h
  change homogeneousCoefficient (directionSeries p (1,0)) (k+r) k =
    ((k+1 : ℕ) : ℂ)*homogeneousCoefficient p (k+1+r) (k+1)
  rw [show k+1+r = k+r+1 by omega,h]
  push_cast
  ring

theorem coefficient_spatial_derivative (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (k r : ℕ) :
    coefficient (directionSeries p (0,1)) k r = ((r+1 : ℕ) : ℂ)*coefficient p k (r+1) := by
  have h := congrArg (fun q : Polynomial ℂ => q.coeff k) (spatial_derivative_polynomial p (k+r))
  rw [homogeneousPolynomial_coeff _ (k+r) k (by omega),Polynomial.coeff_sub,
    Polynomial.coeff_C_mul,coeff_X_mul_derivative,
    homogeneousPolynomial_coeff p (k+r+1) k (by omega)] at h
  change homogeneousCoefficient (directionSeries p (0,1)) (k+r) k =
    ((r+1 : ℕ) : ℂ)*homogeneousCoefficient p (k+(r+1)) k
  rw [show k+(r+1) = k+r+1 by omega,h]
  push_cast
  ring

theorem actual_time_derivative_series (A M R : ℝ) :
    HasFPowerSeriesAt
      (fun u : PhaseSpace => deriv (fun t => scalarSolution A M R (t,u.2)) u.1)
      (directionSeries (actualSeries A M R) (1,0)) (0,0) := by
  apply (hasFPowerSeries_direction (scalarSolution A M R) (actualSeries A M R) (0,0) (1,0)
    (hasFPowerSeries_actualSeries A M R)).congr
  filter_upwards [(actual_scalar_analyticAt_zero A M R).eventually_analyticAt] with u hu
  exact (actual_partial_derivatives (scalarSolution A M R) u hu).1.symm

theorem actual_spatial_derivative_series (A M R : ℝ) :
    HasFPowerSeriesAt
      (fun u : PhaseSpace => deriv (fun z => scalarSolution A M R (u.1,z)) u.2)
      (directionSeries (actualSeries A M R) (0,1)) (0,0) := by
  apply (hasFPowerSeries_direction (scalarSolution A M R) (actualSeries A M R) (0,0) (0,1)
    (hasFPowerSeries_actualSeries A M R)).congr
  filter_upwards [(actual_scalar_analyticAt_zero A M R).eventually_analyticAt] with u hu
  exact (actual_partial_derivatives (scalarSolution A M R) u hu).2.symm

end ProjectiveTwistorEinsteinGerms.BivariateTaylorDerivatives
