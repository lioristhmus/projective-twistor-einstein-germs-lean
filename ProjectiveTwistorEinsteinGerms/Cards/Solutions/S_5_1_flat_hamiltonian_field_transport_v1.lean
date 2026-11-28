module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_flat_hamiltonian_field_transport
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_bracket_chart_naturality
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_1_flat_hamiltonian_field_transport_v1.bracketRead (h f : P9Pt → ℂ) (x : P9Pt) :
    p9Bracket h f x = fderiv ℂ f x (p81ContactVector h x) - p9D 0 h x * f x := by
  unfold p9Bracket
  congr 1
  have basis (v : P9Pt) : fderiv ℂ f x v = ∑ i : Fin 5, v i * p9D i f x := by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum,map_smul,smul_eq_mul,p9D]
  rw [basis]
  simp [p9ContactField,p81ContactVector,Fin.sum_univ_succ]
  ring

theorem S_5_1_flat_hamiltonian_field_transport_v1.main (nat : T_5_contact_bracket_chart_naturality) (flat : T_5_flat_charts_contact) (i j : K5Chart) (x : P9Pt) (hx : x ∈ k5Overlap i j)
    (h : P9Pt → ℂ) (ah : DifferentiableAt ℂ h (k5Transition i j x)) :
    let T := k5Transition i j
    let H := fun y => (k5Multiplier i j y)⁻¹ * h (T y)
    fderiv ℂ T x (p81ContactVector H x) = p81ContactVector h (T x) := by
  intro T H
  let w := fun y => (k5Multiplier i j y)⁻¹
  let v := p81ContactVector H x
  let target := p81ContactVector h (T x)
  have atT := (flat.1 i j x hx).1
  have aw : DifferentiableAt ℂ w x := by
    by_cases u : i.1 = j.1 <;> by_cases s : i.2 = j.2 <;> simp [w,k5Multiplier,u,s] <;> fun_prop
  have dc := hasFDerivAt_const (𝕜 := ℂ) (1:ℂ) (T x)
  have one := nat i j h (fun _ => 1) x hx ah dc.differentiableAt
  have unit : w x ≠ 0 := inv_ne_zero one.1
  have scale : fderiv ℂ w x v - p9D 0 H x * w x = w x * (0 - p9D 0 h (T x)) := by
    have a := one.2
    change p9Bracket H (fun y => w y * 1) x = w x * p9Bracket h (fun _ => 1) (T x) at a
    simp only [mul_one,bracketRead] at a
    rw [dc.fderiv] at a
    exact a
  funext d
  let q := fun y : P9Pt => y d
  let g := fun y => q (T y)
  let π : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj d
  have dq : HasFDerivAt q π (T x) := hasFDerivAt_apply d (T x) (𝕜 := ℂ)
  have dg : HasFDerivAt g (π.comp (fderiv ℂ T x)) x := dq.comp x atT.hasFDerivAt
  have a := (nat i j h q x hx ah dq.differentiableAt).2
  change p9Bracket H (fun y => w y * g y) x = w x * p9Bracket h q (T x) at a
  rw [bracketRead,bracketRead,(aw.hasFDerivAt.fun_mul dg).fderiv,dq.fderiv] at a
  change w x * ((fderiv ℂ T x v) d) + g x * (fderiv ℂ w x v) -
    p9D 0 H x * (w x * g x) = w x * (target d - p9D 0 h (T x) * g x) at a
  apply mul_left_cancel₀ unit
  change w x * (fderiv ℂ T x v) d = w x * target d
  linear_combination a - (g x) * scale

theorem S_5_1_flat_hamiltonian_field_transport_v1 (h1 : T_5_contact_bracket_chart_naturality) (h2 : T_5_flat_charts_contact) : T_5_1_flat_hamiltonian_field_transport :=
  @S_5_1_flat_hamiltonian_field_transport_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
