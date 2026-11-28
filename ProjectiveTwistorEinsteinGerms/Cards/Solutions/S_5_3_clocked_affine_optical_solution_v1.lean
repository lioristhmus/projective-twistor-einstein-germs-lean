module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_clocked_affine_optical_solution
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_half_density_change
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

theorem S_5_3_clocked_affine_optical_solution_v1.main (halfDensity : T_5_3_half_density_change) (S M : ℂ → Fin 2 → Fin 2 → ℂ) (time density : ℂ → ℂ) (m u a b : ℂ)
    (physical : AnalyticAt ℂ M (time u)) (regular : (matDeriv 1 M (time u)).det ≠ 0)
    (zero : opticalPotential M (time u) = 0)
    (graph : S =ᶠ[𝓝 u] M ∘ time) (timeA : AnalyticAt ℂ time u)
    (densityA : AnalyticAt ℂ density u) (densityUnit : density u ≠ 0) (mUnit : m ≠ 0)
    (rate : ∀ᶠ s in 𝓝 u, HasDerivAt time ((m * (density s)^2)⁻¹) s) :
    let y := fun s => density s * (a + b * time s)
    HasDerivAt y (deriv y u) u ∧ HasDerivAt (deriv y) (-(opticalPotential S u * y u)) u := by
  intro y
  let z := fun s : ℂ => a + b * s
  let w := fun s : ℂ => (density s)⁻¹
  have lin (s : ℂ) : HasDerivAt z b s := by
    have h : HasDerivAt (fun x : ℂ => x) 1 s := hasDerivAt_id s
    exact ((h.const_mul b).const_add a).congr_deriv (mul_one b)
  have zA : AnalyticAt ℂ z (time u) := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have yA : AnalyticAt ℂ y u := densityA.mul (analyticAt_const.add (analyticAt_const.mul timeA))
  have atU := rate.self_of_nhds.deriv
  have timeUnit : deriv time u ≠ 0 := by
    rw [atU]
    exact inv_ne_zero (mul_ne_zero mUnit (pow_ne_zero 2 densityUnit))
  have transform : ∀ᶠ s in 𝓝 u, deriv time s = m⁻¹ * (w s)^2 ∧ z (time s) = w s * y s := by
    have near := densityA.continuousAt.eventually_ne densityUnit
    filter_upwards [rate,near] with s ds nz
    refine ⟨?_,?_⟩
    · rw [ds.deriv]
      simp only [w,mul_inv_rev,inv_pow,mul_comm]
    · change a + b * time s = (density s)⁻¹ * (density s * (a + b * time s))
      rw [← mul_assoc,inv_mul_cancel₀ nz,one_mul]
  have zSecond : iteratedDeriv 2 z (time u) = 0 := by
    rw [iteratedDeriv_succ,iteratedDeriv_one,show deriv z = fun _ => b from funext fun s => (lin s).deriv]
    exact deriv_const _ _
  have equality := halfDensity M time w y z u m⁻¹ physical timeA (densityA.inv densityUnit) yA zA
    timeUnit regular (inv_ne_zero mUnit) transform
  have pot : opticalPotential S u = opticalPotential (M ∘ time) u := by
    unfold opticalPotential matrixSchwarzian matDeriv
    rw [graph.iteratedDeriv_eq 1,graph.iteratedDeriv_eq 2,graph.iteratedDeriv_eq 3]
  rw [zSecond,zero,zero_mul,add_zero,← pot] at equality
  have cUnit : w u / (deriv time u)^2 ≠ 0 :=
    div_ne_zero (inv_ne_zero densityUnit) (pow_ne_zero 2 timeUnit)
  have ySecond := (mul_eq_zero.mp equality.symm).resolve_left cUnit
  refine ⟨yA.differentiableAt.hasDerivAt,yA.deriv.differentiableAt.hasDerivAt.congr_deriv ?_⟩
  rw [iteratedDeriv_succ,iteratedDeriv_one,add_eq_zero_iff_eq_neg] at ySecond
  exact ySecond

theorem S_5_3_clocked_affine_optical_solution_v1 (h1 : T_5_3_half_density_change) : T_5_3_clocked_affine_optical_solution :=
  @S_5_3_clocked_affine_optical_solution_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
