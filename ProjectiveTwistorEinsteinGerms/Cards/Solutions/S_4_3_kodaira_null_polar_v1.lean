module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_null_polar
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_tangent_hyperplane
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

theorem S_4_3_kodaira_null_polar_v1 (htan : T_4_3_projective_tangent_hyperplane) :
    T_4_3_kodaira_null_polar := by
  intro M K V r z p hsym dk dv dr hloc hjet hK hM
  refine htan V r z p (K z).toLinearMap (M (V z)).toLinearMap dv dr
    (hloc.mono fun _ h => ⟨h.1,h.2.1⟩) ?_ ?_ hloc.self_of_nhds.2.2.1 hloc.self_of_nhds.2.2.2 ?_
  · exact fun h => hK (ContinuousLinearMap.ext fun v => congrArg (fun L : MPt →ₗ[ℂ] ℂ => L v) h)
  · exact fun h => hM (ContinuousLinearMap.ext fun v => congrArg (fun L : MPt →ₗ[ℂ] ℂ => L v) h)
  intro a
  have hD := dk.hasFDerivAt.clm_apply dv.hasFDerivAt
  have h₁ : (fun w => K w (V w)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := hloc.mono fun _ h => h.2.2.1
  have h₂ : (fun w => M (V w) (V w)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := hloc.mono fun _ h => h.2.2.2
  have hD₀ := dk.hasFDerivAt.clm_apply (hasFDerivAt_const (V z) z)
  have hterm : fderiv ℂ K z a (V z) = 0 := by
    have h := hjet a
    rw [hD₀.fderiv] at h
    simpa using h
  have hval := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L a) (hD.fderiv.symm.trans h₁.fderiv_eq)
  have hDD := (M.hasFDerivAt.comp z dv.hasFDerivAt).clm_apply dv.hasFDerivAt
  have hval₂ := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L a) (hDD.fderiv.symm.trans h₂.fderiv_eq)
  have ha : K z (fderiv ℂ V z a) = 0 := by simpa [hterm] using hval
  refine ⟨ha,?_⟩
  have hb : M (V z) (fderiv ℂ V z a) + M (fderiv ℂ V z a) (V z) = 0 := by
    simpa using hval₂
  rw [hsym (fderiv ℂ V z a) (V z)] at hb
  linear_combination (1 / 2 : ℂ) * hb

end ProjectiveTwistorEinsteinGerms.Cards
