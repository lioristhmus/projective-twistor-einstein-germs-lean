module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_marked_initial_screen_basis_analytic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_5_3_marked_initial_screen_basis_analytic_v1.main {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E → Matrix Index Index ℂ) (z : E → ℂ × ℂ) (p : E)
    (hA : ∀ i j, AnalyticAt ℂ (fun u => A u i j) p) (hz : AnalyticAt ℂ z p)
    (c : Bool × Bool) (i j : Index) :
    AnalyticAt ℂ (fun u => markedInitialScreenBasis (A u) c (z u) i j) p := by
  have factor (b : Bool) (f : E → ℂ) (hf : AnalyticAt ℂ f p) (i j : SpinIndex) :
      AnalyticAt ℂ (fun u => markedScreenSpinBasis b (f u) i j) p := by
    cases b <;> fin_cases i <;> fin_cases j <;> first | exact hf | exact analyticAt_const
  have tensor (a b : Index) : AnalyticAt ℂ (fun u => FullSpinGroup.vectorMatrix
      (markedScreenSpinBasis c.1 (z u).1,markedScreenSpinBasis c.2 (z u).2) a b) p :=
    (factor c.1 _ (analyticAt_fst.comp hz) _ _).fun_mul (factor c.2 _ (analyticAt_snd.comp hz) _ _)
  unfold markedInitialScreenBasis
  simp only [Matrix.mul_apply]
  apply Finset.analyticAt_fun_sum
  intro l _
  apply (hA i l).fun_mul
  exact Finset.analyticAt_fun_sum Finset.univ fun m _ => (tensor l m).fun_mul analyticAt_const

theorem S_5_3_marked_initial_screen_basis_analytic_v1 : T_5_3_marked_initial_screen_basis_analytic := by
  unfold T_5_3_marked_initial_screen_basis_analytic
  exact S_5_3_marked_initial_screen_basis_analytic_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
