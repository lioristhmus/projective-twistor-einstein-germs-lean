module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_gauge_propagation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_gauge_propagation_v1.D_smul (a : Fin 4) (x : C1Pt) (g : C1Pt → ℂ) (k : ℂ)
    (hg : DifferentiableAt ℂ g x) : c1D a (fun y => k * g y) x = k * c1D a g x := by
  simp only [c1D]
  rw [fderiv_const_mul hg]
  simp

theorem S_c_1_gauge_propagation_v1.D_sum (a : Fin 4) (x : C1Pt) (g : Fin 4 → C1Pt → ℂ)
    (k : Fin 4 → ℂ) (hg : ∀ i, DifferentiableAt ℂ (g i) x) :
    c1D a (fun y => ∑ i, k i * g i y) x = ∑ i, k i * c1D a (g i) x := by
  simp only [c1D]
  rw [fderiv_fun_sum fun i _ => (hg i).const_mul (k i)]
  simp [fderiv_const_mul, hg]

theorem S_c_1_gauge_propagation_v1.D_congr (a : Fin 4) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1D a f x = c1D a g x := by
  simp only [c1D]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)]

theorem S_c_1_gauge_propagation_v1 (h₁ : T_c_1_partial_calculus) :
    T_c_1_gauge_propagation := by
  have hpc := h₁
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_gauge_propagation
  intro ε _ U hb T hU hhb hbox hdivT x hx b
  have hcomp : ∀ i j, DifferentiableOn ℂ (c1Comp hb i j) U := fun i j =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hhb i) j
  have hDon : ∀ q i j, DifferentiableOn ℂ (c1D q (c1Comp hb i j)) U := fun q i j =>
    (hpc U _ hU (hcomp i j)).1 q
  have hDDon : ∀ p q i j, DifferentiableOn ℂ (c1D p (c1D q (c1Comp hb i j))) U :=
    fun p q i j => (hpc U _ hU (hDon q i j)).1 p
  have hboxOn : ∀ i j, DifferentiableOn ℂ (c1Box ε (c1Comp hb i j)) U := by
    intro i j
    show DifferentiableOn ℂ (fun y => ∑ a, c1EtaInv ε a * c1D a (c1D a (c1Comp hb i j)) y) U
    exact DifferentiableOn.fun_sum fun a _ => (hDDon a a i j).const_mul _
  have stepA : ∀ c a, c1D c (c1D c (c1D a (c1Comp hb a b))) x =
      c1D a (c1D c (c1D c (c1Comp hb a b))) x := by
    intro c a
    rw [S_c_1_gauge_propagation_v1.D_congr c U hU x hx (c1D c (c1D a (c1Comp hb a b)))
      (c1D a (c1D c (c1Comp hb a b))) fun y hy => (hpc U _ hU (hcomp a b)).2 c a y hy]
    exact (hpc U _ hU (hDon c a b)).2 c a x hx
  have stepB : ∀ c, c1D c (c1D c (c1Div ε hb b)) x =
      ∑ a, c1EtaInv ε a * c1D c (c1D c (c1D a (c1Comp hb a b))) x := by
    intro c
    rw [S_c_1_gauge_propagation_v1.D_congr c U hU x hx (c1D c (c1Div ε hb b))
      (fun y => ∑ a, c1EtaInv ε a * c1D c (c1D a (c1Comp hb a b)) y) fun y hy =>
        S_c_1_gauge_propagation_v1.D_sum c y (fun a => c1D a (c1Comp hb a b)) (c1EtaInv ε)
          fun a => (hDon a a b).differentiableAt (hU.mem_nhds hy)]
    exact S_c_1_gauge_propagation_v1.D_sum c x (fun a => c1D c (c1D a (c1Comp hb a b)))
      (c1EtaInv ε) fun a => (hDDon c a a b).differentiableAt (hU.mem_nhds hx)
  have stepC : ∀ a, ∑ c, c1EtaInv ε c * c1D a (c1D c (c1D c (c1Comp hb a b))) x =
      c1D a (c1Box ε (c1Comp hb a b)) x := fun a =>
    (S_c_1_gauge_propagation_v1.D_sum a x (fun c => c1D c (c1D c (c1Comp hb a b)))
      (c1EtaInv ε) fun c => (hDDon c c a b).differentiableAt (hU.mem_nhds hx)).symm
  have stepD : ∀ a, c1D a (c1Comp T a b) x = -1 / 2 * c1D a (c1Box ε (c1Comp hb a b)) x := by
    intro a
    rw [S_c_1_gauge_propagation_v1.D_congr a U hU x hx (c1Comp T a b)
      (fun y => -1 / 2 * c1Box ε (c1Comp hb a b) y) fun y hy => by
        show T y a b = -1 / 2 * c1Box ε (c1Comp hb a b) y
        rw [hbox y hy a b]
        ring]
    exact S_c_1_gauge_propagation_v1.D_smul a x _ _
      ((hboxOn a b).differentiableAt (hU.mem_nhds hx))
  show ∑ c, c1EtaInv ε c * c1D c (c1D c (c1Div ε hb b)) x = 0
  calc ∑ c, c1EtaInv ε c * c1D c (c1D c (c1Div ε hb b)) x
      = ∑ c, ∑ a, c1EtaInv ε c *
          (c1EtaInv ε a * c1D a (c1D c (c1D c (c1Comp hb a b))) x) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [stepB c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [stepA c a]
    _ = ∑ a, ∑ c, c1EtaInv ε c *
          (c1EtaInv ε a * c1D a (c1D c (c1D c (c1Comp hb a b))) x) := Finset.sum_comm
    _ = ∑ a, c1EtaInv ε a * c1D a (c1Box ε (c1Comp hb a b)) x := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← stepC a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ a, c1EtaInv ε a * (-2 * c1D a (c1Comp T a b) x) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [stepD a]
        ring
    _ = -2 * c1Div ε T b x := by
        simp only [c1Div, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = 0 := by rw [hdivT x hx b, mul_zero]

end ProjectiveTwistorEinsteinGerms.Cards
