module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_jet_clock_scaling_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology BigOperators

theorem S_9_7_jet_clock_scaling_v1_v1
    (hR : T_6_jet_trunc_remainder) (hQR : T_6_jet_trunc_of_remainder)
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_jet_clock_scaling_v1 := by
  intro N f g hf hg hfg t
  let D := fun ε => f ε - g ε
  have hSub := hCal.1.2.2.2.2.2.2.2.2.1
  have hZero := hCal.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hD : AnalyticAt ℂ D 0 := hf.fun_sub hg
  have hDz : jetTrunc N D = 0 := by
    change jetTrunc N (fun ε => f ε - g ε) = 0
    rw [hSub N hf hg, hfg, sub_self]
  have hP : jetTruncPoly N D = 0 := by
    unfold jetTruncPoly
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [(hZero N D).mp hDz k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), map_zero, zero_mul]
  obtain ⟨R, hRa, hRe⟩ := hR N D hD
  have hScale : AnalyticAt ℂ (fun ε : ℂ => t * ε) 0 := analyticAt_const.fun_mul analyticAt_id
  have hSc0 : t * (0 : ℂ) = 0 := mul_zero _
  let Q := fun ε => t ^ (N + 1) * R (t * ε)
  have hQA : AnalyticAt ℂ Q 0 :=
    analyticAt_const.fun_mul (hRa.comp_of_eq hScale hSc0)
  have hF : AnalyticAt ℂ (fun ε => ε * f (t * ε)) 0 :=
    analyticAt_id.fun_mul (hf.comp_of_eq hScale hSc0)
  have hG : AnalyticAt ℂ (fun ε => ε * g (t * ε)) 0 :=
    analyticAt_id.fun_mul (hg.comp_of_eq hScale hSc0)
  have hQ : jetTrunc (N + 1) (fun ε => ε * f (t * ε) - ε * g (t * ε)) = 0 := by
    have hEq : ∀ ε : ℂ, ε * f (t * ε) - ε * g (t * ε) =
        (0 : Polynomial ℂ).eval ε + ε ^ (N + 1 + 1) * Q ε := by
      intro ε
      rw [← mul_sub]
      change ε * D (t * ε) = _
      rw [hRe, hP, Polynomial.eval_zero, Polynomial.eval_zero, zero_add, zero_add, mul_pow, pow_succ]
      dsimp [Q]
      ring
    rw [hQR (N + 1) _ Q 0 hQA (Filter.Eventually.of_forall hEq), map_zero]
  rw [hSub (N + 1) hF hG] at hQ
  exact sub_eq_zero.mp hQ

end ProjectiveTwistorEinsteinGerms.Cards

end
