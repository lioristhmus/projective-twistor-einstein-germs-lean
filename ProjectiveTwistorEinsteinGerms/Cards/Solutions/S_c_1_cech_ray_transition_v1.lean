module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_cech_ray_transition
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Constructions
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial

set_option maxHeartbeats 700000 in
/-- Expand the frames and multipliers on all sixteen chart pairs. -/
theorem S_c_1_cech_ray_transition_v1 : T_c_1_cech_ray_transition := by
  intro P pres i j z valid
  have fi := pres.2.2.2.1 i
  have fj := pres.2.2.2.1 j
  obtain ⟨i₁,i₂⟩ := i
  obtain ⟨j₁,j₂⟩ := j
  funext ⟨a,b⟩
  cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;> fin_cases a <;> fin_cases b <;>
    simp_all [generationFlatNull,generationHilbertFrameSign,nullDir,p1Spinor,p1Hat,
      k5Multiplier,k5Transition,k5FlipPi,k5FlipKappa,k5Overlap,Pi.smul_apply,smul_eq_mul]
  all_goals try field_simp [*]

end ProjectiveTwistorEinsteinGerms.Cards
