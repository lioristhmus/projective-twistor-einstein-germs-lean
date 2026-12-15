module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_moving_covector_jet_congruence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology BigOperators

theorem S_9_7_moving_covector_jet_congruence_v1_v1
    (hComp : T_6_jet_multivariate_comp_congruent)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_moving_covector_jet_congruence_v1 := by
  classical
  intro ι κ _ _ N F G X V hX hV hF hG hFG
  let e (k : κ) : κ → ℂ := Pi.single k 1
  have hInput : AnalyticAt ℂ (fun ε => (ε, X ε)) 0 := analyticAt_id.prod hX
  have hComponent (k : κ) : AnalyticAt ℂ (fun ε => V ε k) 0 :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) k).analyticAt _).comp hV
  have hFA (k : κ) : AnalyticAt ℂ (fun ε => F (ε, X ε) (e k)) 0 :=
    (hF (e k)).comp_of_eq hInput rfl
  have hGA (k : κ) : AnalyticAt ℂ (fun ε => G (ε, X ε) (e k)) 0 :=
    (hG (e k)).comp_of_eq hInput rfl
  have hComp' (k : κ) : jetTrunc N (fun ε => F (ε, X ε) (e k)) =
      jetTrunc N (fun ε => G (ε, X ε) (e k)) :=
    hComp ι N (fun p => F p (e k)) (fun p => G p (e k)) X X hX hX
      (hF (e k)) (hG (e k)) (hFG.mono fun _ h => h (e k)) rfl
  have hEval (B : ℂ × (ι → ℂ) → (κ → ℂ) →L[ℂ] ℂ) :
      (fun ε => B (ε, X ε) (V ε)) = fun ε => ∑ k : κ, V ε k * B (ε, X ε) (e k) := by
    funext ε
    have hB : (∑ k : κ, V ε k • e k) = V ε := by
      funext j
      simp [e, Pi.single_apply, mul_ite]
    calc
      B (ε, X ε) (V ε) = B (ε, X ε) (∑ k : κ, V ε k • e k) :=
        congrArg (fun v => B (ε, X ε) v) hB.symm
      _ = ∑ k : κ, V ε k * B (ε, X ε) (e k) := by simp [map_sum, smul_eq_mul]
  have hSum := hCal.1.2.2.2.2.2.2.2.2.2.1
  have hMul := hCal.1.2.2.2.2.2.2.1
  rw [hEval F, hEval G,
    hSum N Finset.univ (fun k ε => V ε k * F (ε, X ε) (e k)) (fun k _ => (hComponent k).fun_mul (hFA k)),
    hSum N Finset.univ (fun k ε => V ε k * G (ε, X ε) (e k)) (fun k _ => (hComponent k).fun_mul (hGA k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hMul N (hComponent k) (hFA k), hMul N (hComponent k) (hGA k), hComp' k]

end ProjectiveTwistorEinsteinGerms.Cards

end
