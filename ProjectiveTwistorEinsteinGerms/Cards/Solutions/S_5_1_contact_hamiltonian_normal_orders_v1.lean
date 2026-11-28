module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_hamiltonian_normal_orders
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_1_contact_hamiltonian_normal_orders_v1.main (ideal : T_5_ideal_calculus)
    {U : Set P9Pt} (op : IsOpen U) (h : P9Pt → ℂ) (cubic : h ∈ k5CubicGauge U)
    (d : Fin 5) : (fun x => p81ContactVector h x d) ∈ k5Ideal U (if d ∈ k5NormalIdx then 3 else 2) := by
  obtain ⟨holo,_,add,mul,gen,_,_,deriv,tangent,congr,_,_⟩ := ideal 5 k5NormalIdx U op
  have h3 : h ∈ k5Ideal U 3 := cubic
  have pd (j : Fin 5) : p9D j h ∈ k5Ideal U 2 := deriv 2 h j h3
  have pd2 : p9D 2 h ∈ k5Ideal U 3 := tangent 3 h 2 (by simp [k5NormalIdx]) h3
  have pd4 : p9D 4 h ∈ k5Ideal U 3 := tangent 3 h 4 (by simp [k5NormalIdx]) h3
  let rho := fun x : P9Pt => x 2
  let s := fun x : P9Pt => x 3
  have rho0 : rho ∈ k5Ideal U 0 := (holo rho).mpr (fun x _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt x)
  have s1 : s ∈ k5Ideal U 1 := gen 3 (by simp [k5NormalIdx])
  have row0 : h - rho * p9D 2 h - s * p9D 3 h ∈ k5Ideal U 3 :=
    (add 3 _ _ (add 3 h _ h3 (mul 0 3 rho _ rho0 pd2)).2 (mul 1 2 s _ s1 (pd 3))).2
  have row2 : rho * p9D 0 h - p9D 1 h ∈ k5Ideal U 2 :=
    (add 2 _ _ (mul 0 2 rho _ rho0 (pd 0)) (pd 1)).2
  have row3 : s * p9D 0 h - p9D 4 h ∈ k5Ideal U 3 :=
    (add 3 _ _ (mul 1 2 s _ s1 (pd 0)) pd4).2
  fin_cases d
  · change (fun x => p81ContactVector h x 0) ∈ k5Ideal U 3
    refine congr 3 _ _ row0 ?_
    intro x _
    rfl
  · simpa [p81ContactVector,k5NormalIdx] using pd2
  · change (fun x => p81ContactVector h x 2) ∈ k5Ideal U 2
    refine congr 2 _ _ row2 ?_
    intro x _
    rfl
  · change (fun x => p81ContactVector h x 3) ∈ k5Ideal U 3
    refine congr 3 _ _ row3 ?_
    intro x _
    rfl
  · simpa [p81ContactVector,k5NormalIdx] using pd 3

theorem S_5_1_contact_hamiltonian_normal_orders_v1 (h1 : T_5_ideal_calculus) : T_5_1_contact_hamiltonian_normal_orders :=
  @S_5_1_contact_hamiltonian_normal_orders_v1.main h1

end ProjectiveTwistorEinsteinGerms.Cards
