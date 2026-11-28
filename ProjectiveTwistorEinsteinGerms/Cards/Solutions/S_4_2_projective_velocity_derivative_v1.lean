module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_projective_velocity_derivative

import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter


theorem S_4_2_projective_velocity_derivative_v1 : T_4_2_projective_velocity_derivative := by
  classical
  intro g c k p hc hk kn cn line
  obtain ⟨i,hi⟩ : ∃ i : Index, k p i ≠ 0 := by
    by_contra! h
    exact kn (funext h)
  let a := fun t => deriv c t i / k t i
  have ddv : DifferentiableAt ℂ (fun t => deriv c t i) p := differentiableAt_pi.mp hc.deriv.differentiableAt i
  have dki : DifferentiableAt ℂ (fun t => k t i) p := differentiableAt_pi.mp hk.differentiableAt i
  have da : DifferentiableAt ℂ a p := ddv.div dki hi
  have same : deriv c =ᶠ[𝓝 p] fun t => a t • k t := by
    filter_upwards [line,dki.continuousAt.eventually_ne hi] with t h nz
    obtain ⟨b,e⟩ := h
    have ab : a t = b := by simp [a,e,Pi.smul_apply,smul_eq_mul,nz]
    rw [ab,e]
  have v := same.self_of_nhds
  have an : a p ≠ 0 := fun h => cn (by simpa [h] using v)
  have dd := ((da.hasDerivAt.fun_smul hk.differentiableAt.hasDerivAt).congr_of_eventuallyEq same).deriv
  let U := deriv k p + christoffelAction g (c p) (deriv c p) (k p)
  have conn (s : ℂ) (w : Point) :
      christoffelAction g (c p) (deriv c p) (s • w) =
        s • christoffelAction g (c p) (deriv c p) w := by
    funext m
    simp only [christoffelAction,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have A : deriv (deriv c) p + christoffelAction g (c p) (deriv c p) (deriv c p) =
      a p • U + deriv a p • k p := by
    rw [dd,show christoffelAction g (c p) (deriv c p) (deriv c p) =
        a p • christoffelAction g (c p) (deriv c p) (k p) from
        (congrArg (christoffelAction g (c p) (deriv c p)) v).trans (conn _ _)]
    simp only [U,smul_add]
    abel
  constructor
  · rintro ⟨b,h⟩
    rw [A,v,smul_smul] at h
    have e : a p • U = (b*a p - deriv a p) • k p := by
      rw [sub_smul]
      exact eq_sub_of_add_eq h
    refine ⟨(a p)⁻¹ * (b*a p - deriv a p),?_⟩
    have eq := congrArg (fun v : Point => (a p)⁻¹ • v) e
    simpa only [smul_smul,inv_mul_cancel₀ an,one_smul] using eq
  · rintro ⟨b,h⟩
    refine ⟨(a p * b + deriv a p) / a p,?_⟩
    rw [A,show U = b • k p from h,v,smul_smul,smul_smul,div_mul_cancel₀ _ an,add_smul]
end ProjectiveTwistorEinsteinGerms.Cards
