module

public import ProjectiveTwistorEinsteinGerms.Analysis.BivariateFormalTaylor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BivariateTaylorCoordinatesInverse

open Finset Filter BivariateScalarTaylor BivariateTaylorInvariance BivariateFormalTaylor
open ActualScalarComplexification ActualScalarCharacteristicField FormalGeometricInverse
open scoped BigOperators Topology

theorem coefficient_linear_zero (L : PhaseSpace →L[ℂ] ℂ) :
    coefficient (L.fpowerSeries 0) 0 0 = 0 := by
  simp [coefficient,homogeneousCoefficient]

theorem coefficient_linear_time (L : PhaseSpace →L[ℂ] ℂ) :
    coefficient (L.fpowerSeries 0) 1 0 = L (1,0) := by
  change homogeneousCoefficient (L.fpowerSeries 0) 1 1 = L (1,0)
  have hs : (univ : Finset (Fin 1)).powersetCard 1 = {univ} := by
    simpa only [card_univ,Fintype.card_fin] using powersetCard_self (univ : Finset (Fin 1))
  rw [homogeneousCoefficient,hs,sum_singleton]
  simp [binaryInput,continuousMultilinearCurryFin1_symm_apply]

theorem coefficient_linear_space (L : PhaseSpace →L[ℂ] ℂ) :
    coefficient (L.fpowerSeries 0) 0 1 = L (0,1) := by
  rw [coefficient_zero_time]
  simp [continuousMultilinearCurryFin1_symm_apply]

theorem coefficient_linear_higher (L : PhaseSpace →L[ℂ] ℂ) (k r : ℕ) (h : 2 ≤ k+r) :
    coefficient (L.fpowerSeries 0) k r = 0 := by
  have hn : k+r = (k+r-2)+2 := by omega
  unfold coefficient homogeneousCoefficient
  rw [hn,ContinuousLinearMap.fpowerSeries_apply_add_two]
  simp

theorem coefficient_linear (L : PhaseSpace →L[ℂ] ℂ) (k r : ℕ) :
    coefficient (L.fpowerSeries 0) k r =
      if k = 1 ∧ r = 0 then L (1,0) else if k = 0 ∧ r = 1 then L (0,1) else 0 := by
  by_cases h : k+r ≤ 1
  · have hc : (k = 0 ∧ r = 0) ∨ (k = 1 ∧ r = 0) ∨ (k = 0 ∧ r = 1) := by omega
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp [coefficient_linear_zero]
    · simp [coefficient_linear_time]
    · simp [coefficient_linear_space]
  · rw [coefficient_linear_higher L k r (by omega)]
    have ht : ¬ (k = 1 ∧ r = 0) := by omega
    have hz : ¬ (k = 0 ∧ r = 1) := by omega
    simp [ht,hz]

theorem formalTaylor_time_coordinate :
    formalTaylor ((ContinuousLinearMap.fst ℂ ℂ ℂ).fpowerSeries 0) =
      PowerSeries.C (PowerSeries.X : ComplexTimeSeries) := by
  apply bivariate_ext
  intro r k
  rw [coeff_formalTaylor,coefficient_linear]
  by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1 <;>
    by_cases hr0 : r = 0 <;> by_cases hr1 : r = 1 <;>
    simp [complexCoeff,PowerSeries.coeff_C,PowerSeries.coeff_X,hk0,hk1,hr0,hr1]

theorem formalTaylor_spatial_coordinate :
    formalTaylor ((ContinuousLinearMap.snd ℂ ℂ ℂ).fpowerSeries 0) =
      (PowerSeries.X : ComplexBivariate) := by
  apply bivariate_ext
  intro r k
  rw [coeff_formalTaylor,coefficient_linear]
  by_cases hk0 : k = 0 <;> by_cases hk1 : k = 1 <;>
    by_cases hr0 : r = 0 <;> by_cases hr1 : r = 1 <;>
    simp [complexCoeff,PowerSeries.coeff_X,hk0,hk1,hr0,hr1]

theorem formalTaylor_neg (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) :
    formalTaylor (-p) = -formalTaylor p := by
  apply bivariate_ext
  intro r k
  simp only [complexCoeff,map_neg,formalTaylor,PowerSeries.coeff_mk,coefficient,
    homogeneousCoefficient,FormalMultilinearSeries.neg_apply,neg_apply,sum_neg_distrib]

theorem formalTaylor_sub (p q : FormalMultilinearSeries ℂ PhaseSpace ℂ) :
    formalTaylor (p-q) = formalTaylor p-formalTaylor q := by
  rw [sub_eq_add_neg,formalTaylor_add,formalTaylor_neg,sub_eq_add_neg]

/-- An actual analytic reciprocal is identified using its genuine local unit identity. -/
theorem formalTaylor_reciprocal (g : PhaseSpace → ℂ)
    (p q : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (hp : HasFPowerSeriesAt g p 0)
    (hq : HasFPowerSeriesAt (fun u => (1-g u)⁻¹) q 0)
    (hg : g 0 = 0) (hkernel : PowerSeries.constantCoeff (formalTaylor p) = 0) :
    formalTaylor q = geometricInverse (formalTaylor p) := by
  let pd := constFormalMultilinearSeries ℂ PhaseSpace (1 : ℂ)-p
  have hd : HasFPowerSeriesAt (fun u => 1-g u) pd 0 :=
    hasFPowerSeriesAt_const.sub hp
  have ha : AnalyticAt ℂ (fun u => (1-g u)*(1-g u)⁻¹) 0 := hd.analyticAt.mul hq.analyticAt
  let s := Classical.choose ha
  have hs : HasFPowerSeriesAt (fun u => (1-g u)*(1-g u)⁻¹) s 0 := Classical.choose_spec ha
  have hn : ∀ᶠ u in 𝓝 (0 : PhaseSpace), 1-g u ≠ 0 :=
    hd.continuousAt.eventually_ne (by simp [hg])
  have heq : (fun u => (1-g u)*(1-g u)⁻¹) =ᶠ[𝓝 (0 : PhaseSpace)] (fun _ => (1 : ℂ)) := by
    filter_upwards [hn] with u hu
    exact mul_inv_cancel₀ hu
  have hc := formalTaylor_of_eventuallyEq (fun u => (1-g u)*(1-g u)⁻¹) (fun _ => (1 : ℂ))
    s (constFormalMultilinearSeries ℂ PhaseSpace (1 : ℂ)) hs hasFPowerSeriesAt_const heq
  have hm := formalTaylor_product (fun u => 1-g u) (fun u => (1-g u)⁻¹) pd q s hd hq hs
  have hu : (1-formalTaylor p)*formalTaylor q = 1 := by
    have h := hm.symm.trans hc
    simpa only [pd,formalTaylor_sub,formalTaylor_constant,map_one] using h
  calc
    _ = 1*formalTaylor q := (one_mul _).symm
    _ = (geometricInverse (formalTaylor p)*(1-formalTaylor p))*formalTaylor q := by
      rw [geometricInverse_mul _ hkernel]
    _ = geometricInverse (formalTaylor p)*((1-formalTaylor p)*formalTaylor q) := by rw [mul_assoc]
    _ = _ := by rw [hu,mul_one]

end ProjectiveTwistorEinsteinGerms.BivariateTaylorCoordinatesInverse
