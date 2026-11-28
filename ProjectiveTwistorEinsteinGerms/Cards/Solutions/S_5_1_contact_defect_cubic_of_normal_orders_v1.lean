module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_defect_cubic_of_normal_orders
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_1_contact_defect_cubic_of_normal_orders_v1.main (ideal : T_5_ideal_calculus)
    {U : Set P9Pt} (op : IsOpen U) (V : P9Pt → P9Pt)
    (v0 : (fun x => V x 0) ∈ k5Ideal U 3)
    (v1 : (fun x => V x 1) ∈ k5Ideal U 3)
    (v4 : (fun x => V x 4) ∈ k5Ideal U 2) :
    (fun x => -k5Alpha x (V x)) ∈ k5CubicGauge U := by
  obtain ⟨holo,_,add,mul,gen,_,_,_,_,congr,_,_⟩ := ideal 5 k5NormalIdx U op
  let rho := fun x : P9Pt => x 2
  let s := fun x : P9Pt => x 3
  have rho0 : rho ∈ k5Ideal U 0 := (holo rho).mpr (fun x _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt x)
  have s1 : s ∈ k5Ideal U 1 := gen 3 (by simp [k5NormalIdx])
  have zero : (fun _ : P9Pt => (0 : ℂ)) ∈ k5Ideal U 3 := by
    refine congr 3 _ _ (add 3 _ _ v0 v0).2 ?_
    intro x _
    simp
  have h : (fun x => k5Alpha x (V x)) ∈ k5Ideal U 3 :=
    (add 3 _ _ (add 3 _ _ v0 (mul 0 3 rho _ rho0 v1)).1 (mul 1 2 s _ s1 v4)).1
  refine congr 3 _ _ (add 3 _ _ zero h).2 ?_
  intro x _
  simp

theorem S_5_1_contact_defect_cubic_of_normal_orders_v1 (h1 : T_5_ideal_calculus) : T_5_1_contact_defect_cubic_of_normal_orders :=
  @S_5_1_contact_defect_cubic_of_normal_orders_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
