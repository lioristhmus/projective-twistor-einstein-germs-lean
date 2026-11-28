module

public import ProjectiveTwistorEinsteinGerms.Analysis.BivariateTaylorCoordinatesInverse

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualScalarRationalTaylor

open Filter BivariateScalarTaylor BivariateFormalTaylor BivariateTaylorCoordinatesInverse
open ActualScalarComplexification ActualScalarCharacteristicField ActualScalarCharacteristicBounds
open CharacteristicInverseDomain NormalizedQGroupedCoefficientBounds FormalGeometricInverse
open scoped Topology

/-- Ordinary Taylor series of a genuinely analytic germ,with outer z and inner tau. -/
def analyticTaylor (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) : ComplexBivariate :=
  formalTaylor (Classical.choose hf)

theorem analyticTaylor_eq_series (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0)
    (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (hp : HasFPowerSeriesAt f p 0) :
    analyticTaylor f hf = formalTaylor p :=
  formalTaylor_of_eventuallyEq f f (Classical.choose hf) p (Classical.choose_spec hf) hp
    (Filter.Eventually.of_forall (fun _ => rfl))

theorem analyticTaylor_congr (f g : PhaseSpace → ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (heq : ∀ u, f u = g u) :
    analyticTaylor f hf = analyticTaylor g hg :=
  formalTaylor_of_eventuallyEq f g (Classical.choose hf) (Classical.choose hg)
    (Classical.choose_spec hf) (Classical.choose_spec hg) (Filter.Eventually.of_forall heq)

theorem analyticTaylor_constant (a : ℂ) :
    analyticTaylor (fun _ : PhaseSpace => a) analyticAt_const = PowerSeries.C (PowerSeries.C a) := by
  rw [analyticTaylor_eq_series _ _ _ hasFPowerSeriesAt_const,formalTaylor_constant]

theorem analyticTaylor_mul (f g : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    analyticTaylor (fun u => f u*g u) (hf.mul hg) = analyticTaylor f hf*analyticTaylor g hg :=
  formalTaylor_product f g (Classical.choose hf) (Classical.choose hg) (Classical.choose (hf.mul hg))
    (Classical.choose_spec hf) (Classical.choose_spec hg) (Classical.choose_spec (hf.mul hg))

theorem analyticTaylor_pow (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    analyticTaylor (fun u => f u^n) (hf.pow n) = (analyticTaylor f hf)^n := by
  induction n with
  | zero =>
    have h := analyticTaylor_congr (fun u => f u^0) (fun _ => (1 : ℂ)) (hf.pow 0)
      analyticAt_const (fun _ => pow_zero _)
    exact h.trans (by simpa only [map_one,pow_zero] using analyticTaylor_constant (1 : ℂ))
  | succ n ih =>
    have hc := analyticTaylor_congr (fun u => f u^(n+1)) (fun u => f u^n*f u)
      (hf.pow (n+1)) ((hf.pow n).mul hf) (fun _ => pow_succ _ _)
    have h := analyticTaylor_mul (fun u => f u^n) f (hf.pow n) hf
    rw [ih] at h
    exact hc.trans (h.trans (pow_succ _ _).symm)

theorem analyticTaylor_time_coordinate :
    analyticTaylor (fun u : PhaseSpace => u.1) analyticAt_fst =
      PowerSeries.C (PowerSeries.X : ComplexTimeSeries) := by
  have hp : HasFPowerSeriesAt (fun u : PhaseSpace => u.1)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).fpowerSeries 0) 0 := by
    simpa using! (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFPowerSeriesAt 0
  exact (analyticTaylor_eq_series _ analyticAt_fst _ hp).trans formalTaylor_time_coordinate

theorem analyticTaylor_spatial_coordinate :
    analyticTaylor (fun u : PhaseSpace => u.2) analyticAt_snd = (PowerSeries.X : ComplexBivariate) := by
  have hp : HasFPowerSeriesAt (fun u : PhaseSpace => u.2)
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).fpowerSeries 0) 0 := by
    simpa using! (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFPowerSeriesAt 0
  exact (analyticTaylor_eq_series _ analyticAt_snd _ hp).trans formalTaylor_spatial_coordinate

theorem analyticTaylor_reciprocal (g : PhaseSpace → ℂ) (hg : AnalyticAt ℂ g 0)
    (hz : g 0 = 0) (hk : PowerSeries.constantCoeff (analyticTaylor g hg) = 0) :
    analyticTaylor (fun u => (1-g u)⁻¹)
        ((analyticAt_const.sub hg).inv (by simp [hz])) = geometricInverse (analyticTaylor g hg) := by
  exact formalTaylor_reciprocal g (Classical.choose hg)
    (Classical.choose ((analyticAt_const.sub hg).inv (by simp [hz])))
    (Classical.choose_spec hg)
    (Classical.choose_spec ((analyticAt_const.sub hg).inv (by simp [hz]))) hz hk

def kernelFunction (b : ℝ) (f : PhaseSpace → ℂ) (u : PhaseSpace) : ℂ := (b : ℂ)*u.2^2*f u

theorem kernelFunction_analyticAt_zero (b : ℝ) (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (kernelFunction b f) 0 :=
  (analyticAt_const.mul (analyticAt_snd.pow 2)).mul hf

theorem kernelFunction_zero (b : ℝ) (f : PhaseSpace → ℂ) : kernelFunction b f 0 = 0 := by
  simp [kernelFunction]

theorem analyticTaylor_kernel (b : ℝ) (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) :
    analyticTaylor (kernelFunction b f) (kernelFunction_analyticAt_zero b f hf) =
      complexKernel b (analyticTaylor f hf) := by
  have h := analyticTaylor_mul (fun u : PhaseSpace => (b : ℂ)*u.2^2) f
    (analyticAt_const.mul (analyticAt_snd.pow 2)) hf
  have hz := analyticTaylor_mul (fun _ : PhaseSpace => (b : ℂ)) (fun u => u.2^2)
    analyticAt_const (analyticAt_snd.pow 2)
  have hz2 := analyticTaylor_pow (fun u : PhaseSpace => u.2) analyticAt_snd 2
  rw [hz,analyticTaylor_constant,hz2,analyticTaylor_spatial_coordinate] at h
  exact h

/-- Vanishing of the entire outer spatial constant coefficient,at ALL time orders. -/
theorem complexKernel_constantCoeff (b : ℝ) (F : ComplexBivariate) :
    PowerSeries.constantCoeff (complexKernel b F) = 0 := by
  simp [complexKernel]

theorem reciprocalKernel_analyticAt_zero (b : ℝ) (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun u => (1-kernelFunction b f u)⁻¹) 0 :=
  (analyticAt_const.sub (kernelFunction_analyticAt_zero b f hf)).inv (by simp [kernelFunction_zero])

theorem analyticTaylor_reciprocalKernel (b : ℝ) (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) :
    analyticTaylor (fun u => (1-kernelFunction b f u)⁻¹) (reciprocalKernel_analyticAt_zero b f hf) =
      geometricInverse (complexKernel b (analyticTaylor f hf)) := by
  have hk : PowerSeries.constantCoeff
      (analyticTaylor (kernelFunction b f) (kernelFunction_analyticAt_zero b f hf)) = 0 := by
    rw [analyticTaylor_kernel b f hf,complexKernel_constantCoeff]
  have h := analyticTaylor_reciprocal (kernelFunction b f) (kernelFunction_analyticAt_zero b f hf)
    (kernelFunction_zero b f) hk
  exact h.trans (congrArg geometricInverse (analyticTaylor_kernel b f hf))

def numeratorFunction (a : ℝ) (f : PhaseSpace → ℂ) (u : PhaseSpace) : ℂ := (a : ℂ)*u.2*(f u)^2

theorem numeratorFunction_analyticAt_zero (a : ℝ) (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (numeratorFunction a f) 0 := (analyticAt_const.mul analyticAt_snd).mul (hf.pow 2)

theorem analyticTaylor_numerator (a : ℝ) (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) :
    analyticTaylor (numeratorFunction a f) (numeratorFunction_analyticAt_zero a f hf) =
      complexNumerator a (analyticTaylor f hf) := by
  have h := analyticTaylor_mul (fun u : PhaseSpace => (a : ℂ)*u.2) (fun u => f u^2)
    (analyticAt_const.mul analyticAt_snd) (hf.pow 2)
  have hz := analyticTaylor_mul (fun _ : PhaseSpace => (a : ℂ)) (fun u => u.2)
    analyticAt_const analyticAt_snd
  rw [hz,analyticTaylor_constant,analyticTaylor_spatial_coordinate,analyticTaylor_pow f hf 2] at h
  exact h

theorem rationalFunction_analyticAt_zero (a b : ℝ) (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun u => V a b u.2 (f u)) 0 := by
  simpa only [V,denominator,div_eq_mul_inv,Pi.mul_apply,numeratorFunction,kernelFunction] using!
    (numeratorFunction_analyticAt_zero a f hf).mul (reciprocalKernel_analyticAt_zero b f hf)

/-- Taylor of the actual original rational function equals the SAME formal rational V. -/
theorem analyticTaylor_rationalFunction (a b : ℝ) (f : PhaseSpace → ℂ) (hf : AnalyticAt ℂ f 0) :
    analyticTaylor (fun u => V a b u.2 (f u)) (rationalFunction_analyticAt_zero a b f hf) =
      complexV a b (analyticTaylor f hf) := by
  have h : analyticTaylor (fun u => numeratorFunction a f u*(1-kernelFunction b f u)⁻¹)
      ((numeratorFunction_analyticAt_zero a f hf).mul (reciprocalKernel_analyticAt_zero b f hf)) =
      complexV a b (analyticTaylor f hf) := by
    rw [analyticTaylor_mul _ _ (numeratorFunction_analyticAt_zero a f hf)
      (reciprocalKernel_analyticAt_zero b f hf),analyticTaylor_numerator a f hf,
      analyticTaylor_reciprocalKernel b f hf]
    rfl
  have hc := analyticTaylor_congr (fun u => V a b u.2 (f u))
    (fun u => numeratorFunction a f u*(1-kernelFunction b f u)⁻¹)
    (rationalFunction_analyticAt_zero a b f hf)
    ((numeratorFunction_analyticAt_zero a f hf).mul (reciprocalKernel_analyticAt_zero b f hf))
    (fun _ => by simp only [V,denominator,div_eq_mul_inv,numeratorFunction,kernelFunction])
  exact hc.trans h

def actualVSeries (A M R : ℝ) : FormalMultilinearSeries ℂ PhaseSpace ℂ :=
  Classical.choose (rationalFunction_analyticAt_zero groupedA groupedB (scalarSolution A M R)
    (actual_scalar_analyticAt_zero A M R))

theorem hasFPowerSeries_actualVSeries (A M R : ℝ) :
    HasFPowerSeriesAt (fun u => V groupedA groupedB u.2 (scalarSolution A M R u))
      (actualVSeries A M R) 0 :=
  Classical.choose_spec (rationalFunction_analyticAt_zero groupedA groupedB (scalarSolution A M R)
    (actual_scalar_analyticAt_zero A M R))

theorem actual_rational_formalTaylor (A M R : ℝ) :
    formalTaylor (actualVSeries A M R) =
      complexV groupedA groupedB (formalTaylor (actualSeries A M R)) :=
  analyticTaylor_rationalFunction groupedA groupedB (scalarSolution A M R)
    (actual_scalar_analyticAt_zero A M R)

end ProjectiveTwistorEinsteinGerms.ActualScalarRationalTaylor
