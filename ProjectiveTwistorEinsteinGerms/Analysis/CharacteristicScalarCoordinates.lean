module

public import ProjectiveTwistorEinsteinGerms.Analysis.ComplexAnalyticPrimitive
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CharacteristicScalarCoordinates

open Set Filter Metric ComplexAnalyticPrimitive ComplexRadialIntegral ComplexPowerRadialAnalytic
open scoped Topology

def baseDenominator (b : ℝ) (y : ℂ) : ℂ := 1-(b : ℂ)*y
def turningFactor (a b : ℝ) (y : ℂ) : ℂ := 2+scalarC a b*y
def spatialPolynomial (a b : ℝ) (y : ℂ) : ℂ :=
  (baseDenominator b y)^2+(a : ℂ)*y*(2-(b : ℂ)*y)
def invariantFactor (a b : ℝ) (y : ℂ) : ℂ := Complex.exp (actualPrimitive a b y)
def halfFactor (a b : ℝ) (y : ℂ) : ℂ := Complex.exp (actualPrimitive a b y/2)
def integrand (a b : ℝ) (y : ℂ) : ℂ := 2*halfFactor a b y*baseDenominator b y/turningFactor a b y
def averagedFactor (a b : ℝ) : ℂ → ℂ := radialIntegral (integrand a b)
def timeFactor (a b : ℝ) (y : ℂ) : ℂ := averagedFactor a b y/halfFactor a b y

theorem baseDenominator_zero (b : ℝ) : baseDenominator b 0 = 1 := by simp [baseDenominator]
theorem turningFactor_zero (a b : ℝ) : turningFactor a b 0 = 2 := by simp [turningFactor]
theorem spatialPolynomial_zero (a b : ℝ) : spatialPolynomial a b 0 = 1 := by
  simp [spatialPolynomial,baseDenominator_zero]
theorem invariantFactor_zero (a b : ℝ) : invariantFactor a b 0 = 1 := by
  simp only [invariantFactor,actualPrimitive_zero,Complex.exp_zero]
theorem halfFactor_zero (a b : ℝ) : halfFactor a b 0 = 1 := by
  simp only [halfFactor,actualPrimitive_zero,zero_div,Complex.exp_zero]
theorem halfFactor_ne_zero (a b : ℝ) (y : ℂ) : halfFactor a b y ≠ 0 := Complex.exp_ne_zero _
theorem integrand_zero (a b : ℝ) : integrand a b 0 = 1 := by
  norm_num [integrand,halfFactor_zero,baseDenominator_zero,turningFactor_zero]
theorem averagedFactor_zero (a b : ℝ) : averagedFactor a b 0 = 1 := by
  rw [averagedFactor,radialIntegral_zero,integrand_zero]
theorem timeFactor_zero (a b : ℝ) : timeFactor a b 0 = 1 := by
  simp only [timeFactor,averagedFactor_zero,halfFactor_zero,div_one]

theorem invariantFactor_analyticAt_zero (a b : ℝ) : AnalyticAt ℂ (invariantFactor a b) 0 :=
  (primitive_analyticAt_zero (q a b) (q_analyticAt_zero a b)).cexp'
theorem halfFactor_analyticAt_zero (a b : ℝ) : AnalyticAt ℂ (halfFactor a b) 0 :=
  ((primitive_analyticAt_zero (q a b) (q_analyticAt_zero a b)).div_const (c := (2 : ℂ))).cexp'
theorem integrand_analyticAt_zero (a b : ℝ) : AnalyticAt ℂ (integrand a b) 0 := by
  have hd : AnalyticAt ℂ (baseDenominator b) 0 :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have ht : AnalyticAt ℂ (turningFactor a b) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  exact ((analyticAt_const.mul (halfFactor_analyticAt_zero a b)).mul hd).div ht
    (by rw [turningFactor_zero]; norm_num)
theorem averagedFactor_analyticAt_zero (a b : ℝ) : AnalyticAt ℂ (averagedFactor a b) 0 :=
  actual_radialIntegral_analyticAt_zero (integrand a b) (integrand_analyticAt_zero a b)
theorem timeFactor_analyticAt_zero (a b : ℝ) : AnalyticAt ℂ (timeFactor a b) 0 :=
  (averagedFactor_analyticAt_zero a b).div (halfFactor_analyticAt_zero a b) (halfFactor_ne_zero a b 0)

theorem hasDerivAt_invariantFactor (a b : ℝ) (y : ℂ)
    (hp : HasDerivAt (actualPrimitive a b) (q a b y) y) :
    HasDerivAt (invariantFactor a b) (invariantFactor a b y*q a b y) y :=
  (Complex.hasDerivAt_exp _).comp y hp

theorem hasDerivAt_halfFactor (a b : ℝ) (y : ℂ)
    (hp : HasDerivAt (actualPrimitive a b) (q a b y) y) :
    HasDerivAt (halfFactor a b) (halfFactor a b y*q a b y/2) y := by
  have h := (Complex.hasDerivAt_exp _).comp y (hp.div_const (2 : ℂ))
  apply h.congr_deriv
  dsimp [halfFactor]
  ring

theorem spatialPolynomial_half_identity (a b : ℝ) (y : ℂ)
    (hd : baseDenominator b y ≠ 0) (ht : turningFactor a b y ≠ 0) :
    spatialPolynomial a b y-y*baseDenominator b y*turningFactor a b y*q a b y/2 =
      baseDenominator b y*turningFactor a b y/2 := by
  have hq : baseDenominator b y*turningFactor a b y*q a b y = (a : ℂ)*(1+(b : ℂ)*y) := by
    unfold q
    change baseDenominator b y*turningFactor a b y*
      ((a : ℂ)*(1+(b : ℂ)*y)/(baseDenominator b y*turningFactor a b y)) = _
    field_simp [hd,ht]
  have he : y*baseDenominator b y*turningFactor a b y*q a b y/2 =
      y*((a : ℂ)*(1+(b : ℂ)*y))/2 := by
    calc
      _ = y*(baseDenominator b y*turningFactor a b y*q a b y)/2 := by ring
      _ = _ := by rw [hq]
  rw [he]
  unfold spatialPolynomial baseDenominator turningFactor scalarC
  ring

/-- The actual quotient derivative and actual radial Euler identity give the time coordinate. -/
theorem timeFactor_differential_identity (a b rho : ℝ)
    (hE : AnalyticOnNhd ℂ (integrand a b) (ball 0 rho)) (y : ℂ) (hy : y ∈ ball (0 : ℂ) rho)
    (hp : HasDerivAt (actualPrimitive a b) (q a b y) y)
    (hd : baseDenominator b y ≠ 0) (ht : turningFactor a b y ≠ 0) :
    spatialPolynomial a b y*timeFactor a b y+
      y*baseDenominator b y*turningFactor a b y*deriv (timeFactor a b) y = (baseDenominator b y)^2 := by
  have hK : HasDerivAt (averagedFactor a b) (deriv (averagedFactor a b) y) y :=
    (hasDerivAt_radialIntegral rho (integrand a b) hE y hy).differentiableAt.hasDerivAt
  have hs := hasDerivAt_halfFactor a b y hp
  have hdk : deriv (timeFactor a b) y =
      (deriv (averagedFactor a b) y*halfFactor a b y-
        averagedFactor a b y*(halfFactor a b y*q a b y/2))/(halfFactor a b y)^2 :=
    (hK.div hs (halfFactor_ne_zero a b y)).deriv
  have he : averagedFactor a b y+2*y*deriv (averagedFactor a b) y = integrand a b y :=
    radialIntegral_euler rho (integrand a b) hE y hy
  have hsne := halfFactor_ne_zero a b y
  rw [hdk]
  unfold timeFactor
  calc
    spatialPolynomial a b y*(averagedFactor a b y/halfFactor a b y)+
        y*baseDenominator b y*turningFactor a b y*
        ((deriv (averagedFactor a b) y*halfFactor a b y-
          averagedFactor a b y*(halfFactor a b y*q a b y/2))/(halfFactor a b y)^2) =
        ((spatialPolynomial a b y-y*baseDenominator b y*turningFactor a b y*q a b y/2)*
          averagedFactor a b y+y*baseDenominator b y*turningFactor a b y*deriv (averagedFactor a b) y)/
          halfFactor a b y := by field_simp [hsne]; ring
    _ = (baseDenominator b y*turningFactor a b y/2*
        (averagedFactor a b y+2*y*deriv (averagedFactor a b) y))/halfFactor a b y := by
      rw [spatialPolynomial_half_identity a b y hd ht]
      ring
    _ = (baseDenominator b y*turningFactor a b y/2*integrand a b y)/halfFactor a b y := by rw [he]
    _ = (baseDenominator b y)^2 := by
      unfold integrand
      field_simp [hsne,ht]

/-- Every condition refers to the constructed functions,on one genuine positive common disk. -/
theorem actual_scalar_coordinate_disk (a b : ℝ) :
    ∃ rho : ℝ, 0 < rho ∧
      AnalyticOnNhd ℂ (invariantFactor a b) (ball 0 rho) ∧
      AnalyticOnNhd ℂ (halfFactor a b) (ball 0 rho) ∧
      AnalyticOnNhd ℂ (integrand a b) (ball 0 rho) ∧
      AnalyticOnNhd ℂ (averagedFactor a b) (ball 0 rho) ∧
      AnalyticOnNhd ℂ (timeFactor a b) (ball 0 rho) ∧
      ∀ y ∈ ball (0 : ℂ) rho, baseDenominator b y ≠ 0 ∧ turningFactor a b y ≠ 0 ∧
        HasDerivAt (invariantFactor a b) (invariantFactor a b y*q a b y) y ∧
        HasDerivAt (halfFactor a b) (halfFactor a b y*q a b y/2) y ∧
        spatialPolynomial a b y*timeFactor a b y+
          y*baseDenominator b y*turningFactor a b y*deriv (timeFactor a b) y = (baseDenominator b y)^2 := by
  obtain ⟨r0,hr0,_hq,_hp,hp⟩ := actualPrimitive_local_disk a b
  have hn : ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ ball (0 : ℂ) r0 ∧
      AnalyticAt ℂ (invariantFactor a b) y ∧ AnalyticAt ℂ (halfFactor a b) y ∧
      AnalyticAt ℂ (integrand a b) y ∧ AnalyticAt ℂ (averagedFactor a b) y ∧ AnalyticAt ℂ (timeFactor a b) y := by
    filter_upwards [ball_mem_nhds _ hr0,(invariantFactor_analyticAt_zero a b).eventually_analyticAt,
      (halfFactor_analyticAt_zero a b).eventually_analyticAt,(integrand_analyticAt_zero a b).eventually_analyticAt,
      (averagedFactor_analyticAt_zero a b).eventually_analyticAt,(timeFactor_analyticAt_zero a b).eventually_analyticAt]
      with y hy hh hs he hK hk
    exact ⟨hy,hh,hs,he,hK,hk⟩
  obtain ⟨rho,hrho,hsub⟩ := Metric.mem_nhds_iff.mp hn
  have hE : AnalyticOnNhd ℂ (integrand a b) (ball 0 rho) := fun y hy => (hsub hy).2.2.2.1
  refine ⟨rho,hrho,fun y hy => (hsub hy).2.1,fun y hy => (hsub hy).2.2.1,hE,
    fun y hy => (hsub hy).2.2.2.2.1,fun y hy => (hsub hy).2.2.2.2.2,?_⟩
  intro y hy
  have hp' := hp y (hsub hy).1
  have hden : baseDenominator b y*turningFactor a b y ≠ 0 := hp'.2
  rcases mul_ne_zero_iff.mp hden with ⟨hd,ht⟩
  exact ⟨hd,ht,hasDerivAt_invariantFactor a b y hp'.1,hasDerivAt_halfFactor a b y hp'.1,
    timeFactor_differential_identity a b rho hE y hy hp'.1 hd ht⟩

end ProjectiveTwistorEinsteinGerms.CharacteristicScalarCoordinates
