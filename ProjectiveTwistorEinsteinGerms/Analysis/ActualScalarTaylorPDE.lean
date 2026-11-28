module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualScalarRationalTaylor

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualScalarTaylorPDE

open Set Filter Metric ActualScalarCharacteristicBounds ActualScalarCharacteristicField
open CharacteristicScalarPDE CharacteristicInverseDomain NormalizedQGroupedCoefficientBounds
open BivariateScalarTaylor BivariateTaylorDerivatives BivariateFormalTaylor ActualScalarRationalTaylor
open ActualScalarComplexification
open scoped Topology

theorem hasDerivAt_V_composite (a b : ℝ) (f : ℂ → ℂ) (z df : ℂ)
    (hf : HasDerivAt f df z) (hd : denominator b z (f z) ≠ 0) :
    HasDerivAt (fun y => V a b y (f y))
      (partialZ a b z (f z)+partialW a b z (f z)*df) z := by
  have hn := ((hasDerivAt_id' z).const_mul (a : ℂ)).mul (hf.pow 2)
  have hden := ((((hasDerivAt_id' z).pow 2).const_mul (b : ℂ)).mul hf).const_sub 1
  apply (hn.fun_div hden hd).congr_deriv
  dsimp [partialZ,partialW,denominator]
  ring

theorem divergence_of_expanded (A a b : ℝ) (f : PhaseSpace → ℂ) (u : PhaseSpace)
    (hf : AnalyticAt ℂ f u) (hd : denominator b u.2 (f u) ≠ 0)
    (hpde : deriv (fun t => f (t,u.2)) u.1 =
      (A : ℂ)*(1+u.2*partialW a b u.2 (f u))*deriv (fun z => f (u.1,z)) u.2+
        (A : ℂ)*u.2*partialZ a b u.2 (f u)) :
    deriv (fun t => f (t,u.2)) u.1 =
      (A : ℂ)*(deriv (fun z => f (u.1,z)) u.2+
        u.2*deriv (fun z => V a b z (f (u.1,z))) u.2) := by
  have hz := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt u.2
    (hasFDerivAt_prodMk_right u.1 u.2).hasDerivAt
  have hp := (actual_partial_derivatives f u hf).2
  have hzf : HasDerivAt (fun z => f (u.1,z)) (deriv (fun z => f (u.1,z)) u.2) u.2 := by
    simpa only [hp] using! hz
  have hv := hasDerivAt_V_composite a b (fun z => f (u.1,z)) u.2 _ hzf hd
  rw [hpde,hv.deriv]
  ring

theorem actual_divergence_eventually (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) :
    (fun u : PhaseSpace => deriv (fun t => scalarSolution A M R (t,u.2)) u.1) =ᶠ[𝓝 0]
      (fun u => (A : ℂ)*(deriv (fun z => scalarSolution A M R (u.1,z)) u.2+
        u.2*deriv (fun z => V groupedA groupedB z (scalarSolution A M R (u.1,z))) u.2)) := by
  obtain ⟨rho,T,hrho,_hR8,_hreserve,hT,hdata⟩ := actual_original_bounded_scalar_PDE A M R hM hR
  have hopen : IsOpen {u : PhaseSpace | ‖u.1‖ < T ∧ ‖u.2‖ < rho/2} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have hzero : (0 : PhaseSpace) ∈ {u : PhaseSpace | ‖u.1‖ < T ∧ ‖u.2‖ < rho/2} := by
    simp only [Set.mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,norm_zero]
    exact ⟨hT,by positivity⟩
  filter_upwards [hopen.mem_nhds hzero] with u hu
  rcases hdata u.1 u.2 hu.1 hu.2 with ⟨ha,_hbound,_hinit,hden,hpde⟩
  have hd : denominator groupedB u.2 (scalarSolution A M R u) ≠ 0 := by
    intro he
    rw [he,norm_zero] at hden
    norm_num at hden
  exact divergence_of_expanded A groupedA groupedB (scalarSolution A M R) u ha hd hpde

def actualVFunction (A M R : ℝ) (u : PhaseSpace) : ℂ :=
  V groupedA groupedB u.2 (scalarSolution A M R u)

theorem actual_V_spatial_derivative_series (A M R : ℝ) :
    HasFPowerSeriesAt
      (fun u : PhaseSpace => deriv (fun z => actualVFunction A M R (u.1,z)) u.2)
      (directionSeries (actualVSeries A M R) (0,1)) 0 := by
  have hp : HasFPowerSeriesAt (actualVFunction A M R) (actualVSeries A M R) 0 :=
    hasFPowerSeries_actualVSeries A M R
  apply (hasFPowerSeries_direction (actualVFunction A M R) (actualVSeries A M R) 0 (0,1) hp).congr
  filter_upwards [hp.analyticAt.eventually_analyticAt] with u hu
  exact (actual_partial_derivatives (actualVFunction A M R) u hu).2.symm

theorem analyticTaylor_add (f g : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylor (fun u => f u+g u) (hf.add hg) = analyticTaylor f hf+analyticTaylor g hg := by
  have hp : HasFPowerSeriesAt (fun u => f u+g u) (Classical.choose hf+Classical.choose hg) 0 :=
    (Classical.choose_spec hf).add (Classical.choose_spec hg)
  exact (analyticTaylor_eq_series _ (hf.add hg) _ hp).trans (formalTaylor_add _ _)

theorem analyticTaylor_of_eventuallyEq (f g : PhaseSpace → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (heq : f =ᶠ[𝓝 0] g) :
    analyticTaylor f hf = analyticTaylor g hg :=
  formalTaylor_of_eventuallyEq f g (Classical.choose hf) (Classical.choose hg)
    (Classical.choose_spec hf) (Classical.choose_spec hg) heq

/-- The actual bounded scalar solution satisfies the SAME original formal rational PDE. -/
theorem actual_formal_scalar_PDE (A M R : ℝ) (hM : 0 ≤ M) (hR : 0 < R) :
    complexTimeDerivative (formalTaylor (actualSeries A M R)) =
      PowerSeries.C (PowerSeries.C (A : ℂ))*
        (PowerSeries.derivative (formalTaylor (actualSeries A M R))+
          complexEuler (complexV groupedA groupedB (formalTaylor (actualSeries A M R)))) := by
  let ft := fun u : PhaseSpace => deriv (fun t => scalarSolution A M R (t,u.2)) u.1
  let fz := fun u : PhaseSpace => deriv (fun z => scalarSolution A M R (u.1,z)) u.2
  let vz := fun u : PhaseSpace => deriv (fun z => actualVFunction A M R (u.1,z)) u.2
  have hft : HasFPowerSeriesAt ft (directionSeries (actualSeries A M R) (1,0)) 0 :=
    actual_time_derivative_series A M R
  have hfz : HasFPowerSeriesAt fz (directionSeries (actualSeries A M R) (0,1)) 0 :=
    actual_spatial_derivative_series A M R
  have hvz : HasFPowerSeriesAt vz (directionSeries (actualVSeries A M R) (0,1)) 0 :=
    actual_V_spatial_derivative_series A M R
  have ht : analyticTaylor ft hft.analyticAt = complexTimeDerivative (formalTaylor (actualSeries A M R)) :=
    (analyticTaylor_eq_series ft hft.analyticAt _ hft).trans (formalTaylor_timeDerivative _)
  have hz : analyticTaylor fz hfz.analyticAt = PowerSeries.derivative (formalTaylor (actualSeries A M R)) :=
    (analyticTaylor_eq_series fz hfz.analyticAt _ hfz).trans (formalTaylor_spatialDerivative _)
  have hv : analyticTaylor vz hvz.analyticAt =
      PowerSeries.derivative (complexV groupedA groupedB (formalTaylor (actualSeries A M R))) :=
    (analyticTaylor_eq_series vz hvz.analyticAt _ hvz).trans
      ((formalTaylor_spatialDerivative _).trans (congrArg PowerSeries.derivative (actual_rational_formalTaylor A M R)))
  have hright : AnalyticAt ℂ (fun u : PhaseSpace => (A : ℂ)*(fz u+u.2*vz u)) 0 :=
    analyticAt_const.mul (hfz.analyticAt.add (analyticAt_snd.mul hvz.analyticAt))
  have hr := analyticTaylor_mul (fun _ : PhaseSpace => (A : ℂ)) (fun u => fz u+u.2*vz u)
    analyticAt_const (hfz.analyticAt.add (analyticAt_snd.mul hvz.analyticAt))
  have hs := analyticTaylor_add fz (fun u => u.2*vz u) hfz.analyticAt (analyticAt_snd.mul hvz.analyticAt)
  have hm := analyticTaylor_mul (fun u : PhaseSpace => u.2) vz analyticAt_snd hvz.analyticAt
  rw [analyticTaylor_constant,hs,hm,analyticTaylor_spatial_coordinate,hz,hv] at hr
  have heq := analyticTaylor_of_eventuallyEq ft (fun u => (A : ℂ)*(fz u+u.2*vz u))
    hft.analyticAt hright (actual_divergence_eventually A M R hM hR)
  exact ht.symm.trans (heq.trans hr)

end ProjectiveTwistorEinsteinGerms.ActualScalarTaylorPDE
