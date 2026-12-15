module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_hit_slice_coordinates
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

theorem S_4_3_hit_slice_coordinates_v1 : T_4_3_hit_slice_coordinates := by
  intro c
  let P := fun u : MPt × (ℂ × ℂ) => ![u.1 (p1Other c.1,p1Hat c.2),u.1 (p1Hat c.1,p1Other c.2),
    u.1 (p1Other c.1,p1Other c.2),u.2.1,u.2.2]
  have hP : Differentiable ℂ P := by
    intro u
    rw [differentiableAt_pi]
    intro i
    fin_cases i <;> simp [P] <;> fun_prop
  have hB : Differentiable ℂ (hitBase c) := by
    intro w
    rw [differentiableAt_pi]
    intro i
    unfold hitBase
    split_ifs <;> fun_prop
  have hD : Differentiable ℂ hitDir := by unfold hitDir; fun_prop
  refine ⟨P,hP,hB.prodMk hD,?_,?_⟩
  · intro w
    refine ⟨?_,by simp [hitBase]⟩
    funext j
    obtain ⟨a,b⟩ := c
    cases a <;> cases b <;> fin_cases j <;> simp [P,hitBase,hitDir,p1Hat,p1Other]
  · intro u hu
    obtain ⟨x,z₁,z₂⟩ := u
    refine Prod.ext ?_ (by rfl)
    funext j
    obtain ⟨a,b⟩ := c
    obtain ⟨j,k⟩ := j
    cases a <;> cases b <;> fin_cases j <;> fin_cases k <;>
      simp_all [P,hitBase,p1Hat,p1Other]

end ProjectiveTwistorEinsteinGerms.Cards
