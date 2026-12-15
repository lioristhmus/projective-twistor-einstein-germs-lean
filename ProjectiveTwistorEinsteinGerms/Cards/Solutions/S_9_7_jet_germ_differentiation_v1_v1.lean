module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Tactic.Ring
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_jet_germ_differentiation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter
open scoped Topology

private theorem ampTaylorCoeff_deriv_next (f : ℂ → ℂ) (k : ℕ) :
    ampTaylorCoeff f (k + 1) = ((k + 1 : ℂ))⁻¹ * ampTaylorCoeff (deriv f) k := by
  simp only [ampTaylorCoeff, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv, smul_eq_mul]
  ring

theorem S_9_7_jet_germ_differentiation_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_jet_germ_differentiation_v1 := by
  intro E _ _ N F G x hF hG hJets
  have hConst := hCal.1.2.2.1
  have hCong := hCal.1.2.1
  have hCoeff := hCal.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hZero := hCal.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hLineDeriv := hCal.2.1.2.2.2.1
  have hLine : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
  refine ⟨?_, ?_⟩
  · let F₀ := fun ε : ℂ => F (ε, x)
    let G₀ := fun _ : ℂ => G x
    have hEqAt : x ∈ {y | jetTrunc (N + 1) (fun ε => F (ε, y)) =
        algebraMap ℂ (JetAlgebra (N + 1)) (G y)} := mem_of_mem_nhds hJets
    have hJet : jetTrunc (N + 1) F₀ = jetTrunc (N + 1) G₀ := by
      rw [hConst]
      exact hEqAt
    have hDiff : (fun ε => fderiv ℂ F (ε, x) (1, 0)) =ᶠ[𝓝 (0 : ℂ)] deriv F₀ := by
      filter_upwards [hLine.continuousAt.eventually hF.eventually_analyticAt] with ε hε
      have hI : HasDerivAt (fun τ : ℂ => (τ, x)) (1, 0) ε :=
        ((hasFDerivAt_id ε).prodMk (hasFDerivAt_const x ε)).hasDerivAt
      exact (hε.differentiableAt.hasFDerivAt.comp_hasDerivAt ε hI).deriv.symm
    rw [hCong N hDiff]
    apply (hZero N (deriv F₀)).mpr
    intro k hk
    have h := (hCoeff (N + 1) F₀ G₀).mp hJet (k + 1) (Nat.succ_le_succ hk)
    rw [ampTaylorCoeff_deriv_next F₀, ampTaylorCoeff_deriv_next G₀] at h
    have hGzero : deriv G₀ = fun _ => 0 := by
      funext ε
      exact deriv_const ε (G x)
    rw [hGzero] at h
    have hz : ampTaylorCoeff (fun _ : ℂ => (0 : ℂ)) k = 0 :=
      (hZero N (fun _ : ℂ => (0 : ℂ))).mp (hCal.1.2.2.2.1 N) k hk
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero k))
  · intro v
    let L := fun t : ℂ => x + t • v
    let F₁ := fun p : ℂ × ℂ => F (p.1, L p.2)
    let G₁ := fun p : ℂ × ℂ => G (L p.2)
    have hL : ∀ t, HasDerivAt L v t := fun t => by
      simpa [L] using ((hasDerivAt_id t).smul_const v).const_add x
    have hLA : AnalyticAt ℂ L 0 :=
      analyticAt_const.fun_add ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) v).analyticAt 0)
    have hL0 : L 0 = x := by simp [L]
    have hF₁ : AnalyticAt ℂ F₁ (0, 0) := by
      apply hF.comp_of_eq (analyticAt_fst.prod (hLA.comp_of_eq analyticAt_snd rfl))
      exact Prod.ext rfl hL0
    have hG₁ : AnalyticAt ℂ G₁ (0, 0) :=
      hG.comp_of_eq (hLA.comp_of_eq analyticAt_snd rfl) hL0
    have hNear : ∀ᶠ t in 𝓝 (0 : ℂ),
        jetTrunc (N + 1) (fun ε => F₁ (ε, t)) =
          jetTrunc (N + 1) (fun ε => G₁ (ε, t)) := by
      have hNear := hLA.continuousAt.eventually (hL0.symm ▸ hJets)
      filter_upwards [hNear] with t ht
      change jetTrunc (N + 1) (fun ε => F (ε, L t)) = jetTrunc (N + 1) (fun _ => G (L t))
      rw [hConst]
      exact ht
    have hD := hLineDeriv (N + 1) hF₁ hG₁ hNear
    have hFdiff : (fun ε => fderiv ℂ F (ε, x) (0, v)) =ᶠ[𝓝 (0 : ℂ)]
        (fun ε => deriv (fun t => F₁ (ε, t)) 0) := by
      filter_upwards [hLine.continuousAt.eventually hF.eventually_analyticAt] with ε hε
      have hI : HasDerivAt (fun t : ℂ => (ε, L t)) (0, v) 0 := by
        simpa using ((hasFDerivAt_const ε (0 : ℂ)).prodMk (hL 0).hasFDerivAt).hasDerivAt
      have hE : HasFDerivAt F (fderiv ℂ F (ε, x)) (ε, L 0) := by
        rw [hL0]
        exact hε.differentiableAt.hasFDerivAt
      exact (hE.comp_hasDerivAt (0 : ℂ) hI).deriv.symm
    have hGdiff : ∀ ε : ℂ, deriv (fun t => G₁ (ε, t)) 0 = fderiv ℂ G x v := by
      intro ε
      have hE : HasFDerivAt G (fderiv ℂ G x) (L 0) := by
        rw [hL0]
        exact hG.differentiableAt.hasFDerivAt
      exact (hE.comp_hasDerivAt (0 : ℂ) (hL 0)).deriv
    rw [hCong (N + 1) hFdiff, hD, hCong (N + 1) (Filter.Eventually.of_forall hGdiff), hConst]

end ProjectiveTwistorEinsteinGerms.Cards

end
