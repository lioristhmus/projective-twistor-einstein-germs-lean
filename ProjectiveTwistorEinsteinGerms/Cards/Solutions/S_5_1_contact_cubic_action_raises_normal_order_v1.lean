module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_cubic_action_raises_normal_order
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_contact_hamiltonian_normal_orders
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_1_contact_cubic_action_raises_normal_order_v1.main (ideal : T_5_ideal_calculus) (contactHamiltonian_normal_orders : T_5_1_contact_hamiltonian_normal_orders)
    {U : Set P9Pt} (op : IsOpen U) (m : ℕ) (h f : P9Pt → ℂ)
    (h3 : h ∈ k5CubicGauge U) (fm : f ∈ k5Ideal U m) :
    (fun z => p9ContactField h f z) ∈ k5Ideal U (m+2) := by
  obtain ⟨holo,lower,add,mul,_,_,derHol,der,tan,congr,_,_⟩ := ideal 5 k5NormalIdx U op
  let X := fun d z => p81ContactVector h z d
  have part (d : Fin 5) : X d * p9D d f ∈ k5Ideal U (m+2) := by
    have rv := contactHamiltonian_normal_orders op h h3 d
    by_cases normal : d ∈ k5NormalIdx
    · have order3 : X d ∈ k5Ideal U 3 := by simpa only [X, ite_eq_left normal] using rv
      cases m with
      | zero =>
          have df : p9D d f ∈ k5Ideal U 0 := (holo _).mpr (derHol f d ((holo f).mp fm))
          exact mul 2 0 _ _ (lower 2 _ order3) df
      | succ m =>
          have df : p9D d f ∈ k5Ideal U m := der m f d fm
          rw [show m.succ + 2 = 3 + m by omega]
          exact mul 3 m _ _ order3 df
    · have order2 : X d ∈ k5Ideal U 2 := by simpa only [X, ite_eq_right normal] using rv
      have df : p9D d f ∈ k5Ideal U m := tan m f d normal fm
      rw [Nat.add_comm m 2]
      exact mul 2 m _ _ order2 df
  have zero : (0 : P9Pt → ℂ) ∈ k5Ideal U (m+2) := by
    have r := part 0
    have same := (add (m+2) _ _ r r).2
    rw [sub_self] at same
    exact same
  have parts (s : Finset (Fin 5)) : (∑ d ∈ s, X d * p9D d f) ∈ k5Ideal U (m+2) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using zero
    | insert d s hd hs =>
        rw [Finset.sum_insert hd]
        exact (add (m+2) _ _ (part d) hs).1
  refine congr (m+2) _ _ (parts Finset.univ) ?_
  intro z _
  simp [X,p9ContactField,p81ContactVector,Fin.sum_univ_succ]
  ring

theorem S_5_1_contact_cubic_action_raises_normal_order_v1 (h1 : T_5_ideal_calculus) (h2 : T_5_1_contact_hamiltonian_normal_orders) : T_5_1_contact_cubic_action_raises_normal_order :=
  @S_5_1_contact_cubic_action_raises_normal_order_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
