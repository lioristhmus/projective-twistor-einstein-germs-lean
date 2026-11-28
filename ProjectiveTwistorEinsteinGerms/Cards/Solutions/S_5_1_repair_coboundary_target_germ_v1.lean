module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_repair_coboundary_target_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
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
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_1_repair_coboundary_target_germ_v1.main (flat : T_5_flat_charts_contact) (atlas : T_5_flat_charts_cocycle)
    (S : K5Chart → K5Chart → Set P9Pt) (op : ∀ i j, IsOpen (S i j))
    (regular : ∀ i j, S i j ⊆ k5Overlap i j)
    (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ)
    (b : K5Chart → K5Chart → P9Pt → ℂ)
    (pointLaw : ∀ i j k x, x ∈ S i j → x ∈ S i k → k5Transition i j x ∈ S j k →
      let w := k5Transition i k x
      let y := k5Transition i j x
      b j k w + k5Multiplier j k y * b i j y - b i k w = h i j k w)
    (i j k : K5Chart) (x : P9Pt) (ij : x ∈ S i j) (ik : x ∈ S i k)
    (jk : k5Transition i j x ∈ S j k) (ki : k5Transition i k x ∈ S k i) :
    (fun w => b j k w + contactSectionPush j k (b i j) w - b i k w) =ᶠ[𝓝 (k5Transition i k x)]
      h i j k := by
  let w₀ := k5Transition i k x
  have back : k5Transition k i w₀ = x := (atlas.2.1 i k x (regular i k ik)).2
  have revContinuous : ContinuousAt (k5Transition k i) w₀ :=
    (flat.1 k i w₀ (regular k i ki)).1.continuousAt
  have firstContinuous : ContinuousAt (k5Transition i j) (k5Transition k i w₀) :=
    back.symm ▸ (flat.1 i j x (regular i j ij)).1.continuousAt
  have toFirst : Tendsto (k5Transition k i) (𝓝 w₀) (𝓝 x) := back ▸ revContinuous.tendsto
  have toSecond : Tendsto (k5Transition i j ∘ k5Transition k i) (𝓝 w₀)
      (𝓝 (k5Transition i j x)) := by
    have comp := (firstContinuous.comp revContinuous).tendsto
    simpa only [Function.comp_apply,back] using comp
  change (fun w => b j k w + contactSectionPush j k (b i j) w - b i k w) =ᶠ[𝓝 w₀] h i j k
  filter_upwards [(op k i).mem_nhds ki, toFirst.eventually ((op i j).mem_nhds ij),
    toFirst.eventually ((op i k).mem_nhds ik), toSecond.eventually ((op j k).mem_nhds jk)]
    with w hw h₁ h₂ h₃
  let z := k5Transition k i w
  let y := k5Transition i j z
  have finish : k5Transition i k z = w := (atlas.2.1 k i w (regular k i hw)).2
  have check : k5Transition j k y = w :=
    ((atlas.2.2.1 i j k z (regular i j h₁) (regular j k h₃)).2.1).trans finish
  have middle : k5Transition k j w = y := check ▸ (atlas.2.1 j k y (regular j k h₃)).2
  have repair := pointLaw i j k z h₁ h₂ h₃
  change b j k (k5Transition i k z) + k5Multiplier j k y * b i j y - b i k (k5Transition i k z) =
    h i j k (k5Transition i k z) at repair
  rw [finish] at repair
  simpa only [contactSectionPush,middle] using repair

theorem S_5_1_repair_coboundary_target_germ_v1 (h1 : T_5_flat_charts_contact) (h2 : T_5_flat_charts_cocycle) : T_5_1_repair_coboundary_target_germ :=
  @S_5_1_repair_coboundary_target_germ_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
