module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_common_plaque_velocity
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_common_plaque_velocity_v1 : T_4_3_common_plaque_velocity := by
  intro q p e he C Z t y hC hreg hfib hE X
  have hsame : C =ᶠ[𝓝 t] fun r => X (C r p) := by
    filter_upwards [hfib] with r hr
    have h := he (C r,Z r)
    rw [hr.2] at h
    have he' := e.left_inv hr.1
    rw [h] at he'
    exact (congrArg Prod.fst he').symm
  let ev : Point →L[ℂ] ℂ := ContinuousLinearMap.proj p
  have hp := ev.hasFDerivAt.comp_hasDerivAt t hC.hasDerivAt
  have hX : DifferentiableAt ℂ X (C t p) :=
    hE.fst.comp (C t p) (hasFDerivAt_prodMk_right y (C t p)).differentiableAt
  change HasDerivAt (fun r : ℂ => C r p) (deriv C t p) t at hp
  have ds := hX.hasDerivAt.scomp t hp
  have hv : deriv C t = (deriv C t p) • deriv X (C t p) := hsame.deriv_eq.trans ds.deriv
  have hne : deriv C t p ≠ 0 := by
    intro h
    rw [h,zero_smul] at hv
    exact hreg hv
  refine ⟨hsame.self_of_nhds,hne,?_⟩
  calc
    deriv X (C t p) = (deriv C t p)⁻¹ • ((deriv C t p) • deriv X (C t p)) := by
      rw [smul_smul,inv_mul_cancel₀ hne,one_smul]
    _ = (deriv C t p)⁻¹ • deriv C t := by rw [← hv]

end ProjectiveTwistorEinsteinGerms.Cards

