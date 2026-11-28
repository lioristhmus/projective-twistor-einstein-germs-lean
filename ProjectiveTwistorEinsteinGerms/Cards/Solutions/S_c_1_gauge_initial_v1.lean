module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_gauge_initial
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_gauge_initial_v1.D_sum (a : Fin 4) (x : C1Pt) (g : Fin 4 → C1Pt → ℂ)
    (k : Fin 4 → ℂ) (hg : ∀ i, DifferentiableAt ℂ (g i) x) :
    c1D a (fun y => ∑ i, k i * g i y) x = ∑ i, k i * c1D a (g i) x := by
  simp only [c1D]
  rw [fderiv_fun_sum fun i _ => (hg i).const_mul (k i)]
  simp [fderiv_const_mul, hg]

/-- A partial derivative is the derivative along the coordinate line. -/
theorem S_c_1_gauge_initial_v1.D_line (F : C1Pt → ℂ) (x : C1Pt) (i : Fin 4)
    (hF : DifferentiableAt ℂ F x) :
    deriv (fun s : ℂ => F (x + s • (Pi.single i 1 : C1Pt))) 0 = c1D i F x := by
  have hg : HasDerivAt (fun s : ℂ => x + s • (Pi.single i 1 : C1Pt))
      ((1 : ℂ) • (Pi.single i 1 : C1Pt)) 0 :=
    ((hasDerivAt_id' (x := (0 : ℂ))).smul_const _).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
  rw [one_smul] at h
  exact h.deriv

/-- Spatial derivatives only see the values on the slice `x^0 = 0`. -/
theorem S_c_1_gauge_initial_v1.slice_D (U : Set C1Pt) (hU : IsOpen U) (f g : C1Pt → ℂ)
    (x : C1Pt) (hx : x ∈ U) (hx0 : x 0 = 0) (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g x) (h : ∀ y ∈ U, y 0 = 0 → f y = g y) (i : Fin 4)
    (hi : i ≠ 0) : c1D i f x = c1D i g x := by
  rw [← S_c_1_gauge_initial_v1.D_line f x i hf, ← S_c_1_gauge_initial_v1.D_line g x i hg]
  apply Filter.EventuallyEq.deriv_eq
  have hcont : Continuous (fun s : ℂ => x + s • (Pi.single i 1 : C1Pt)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ s in nhds (0 : ℂ), x + s • (Pi.single i 1 : C1Pt) ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hx)
  filter_upwards [hmem] with s hs
  apply h _ hs
  simp [hx0, Ne.symm hi]

theorem S_c_1_gauge_initial_v1.lap_sum (g : C1Pt → ℂ) (x : C1Pt) :
    c1LapSpace g x = ∑ i : Fin 3, c1D i.succ (c1D i.succ g) x := by
  rw [Fin.sum_univ_three]
  show c1D 1 (c1D 1 g) x + (c1D 2 (c1D 2 g) x + c1D 3 (c1D 3 g) x) = _
  exact (add_assoc _ _ _).symm

theorem S_c_1_gauge_initial_v1 (h₁ : T_c_1_partial_calculus) : T_c_1_gauge_initial := by
  have hpc := h₁
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_gauge_initial
  intro ε _ U hb A B T hU hhb hA hB hbox hinit hg0 hg1 x hx hx0 b
  have hcompD : ∀ F : C1Field, DifferentiableOn ℂ F U → ∀ i j,
      DifferentiableOn ℂ (c1Comp F i j) U := fun F hF i j =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hF i) j
  have hat : ∀ f : C1Pt → ℂ, DifferentiableOn ℂ f U → ∀ y ∈ U, DifferentiableAt ℂ f y :=
    fun f hf y hy => hf.differentiableAt (hU.mem_nhds hy)
  have hD : ∀ F : C1Field, DifferentiableOn ℂ F U → ∀ q i j,
      DifferentiableOn ℂ (c1D q (c1Comp F i j)) U := fun F hF q i j =>
    (hpc U _ hU (hcompD F hF i j)).1 q
  have hsA : ∀ i j, ∀ y ∈ U, y 0 = 0 → c1Comp hb i j y = c1Comp A i j y := by
    intro i j y hy hy0
    show hb y i j = A y i j
    rw [(hinit y hy hy0).1]
  have hsB : ∀ i j, ∀ y ∈ U, y 0 = 0 → c1D 0 (c1Comp hb i j) y = c1Comp B i j y :=
    fun i j y hy hy0 => (hinit y hy hy0).2 i j
  have hsucc : ∀ i : Fin 3, c1EtaInv ε i.succ = 1 := by
    intro i
    fin_cases i <;> rfl
  constructor
  · show ∑ a, c1EtaInv ε a * c1D a (c1Comp hb a b) x = 0
    rw [Fin.sum_univ_succ (n := 3)]
    have e1 : ∀ i : Fin 3, c1EtaInv ε i.succ * c1D i.succ (c1Comp hb i.succ b) x =
        c1D i.succ (c1Comp A i.succ b) x := by
      intro i
      rw [hsucc i, one_mul]
      exact S_c_1_gauge_initial_v1.slice_D U hU _ _ x hx hx0 (hat _ (hcompD hb hhb _ _) x hx)
        (hat _ (hcompD A hA _ _) x hx) (hsA i.succ b) i.succ (Fin.succ_ne_zero i)
    simp only [e1]
    rw [hsB 0 b x hx hx0]
    exact hg0 x hx hx0 b
  · have hβeq : c1D 0 (c1Div ε hb b) x =
        ∑ a, c1EtaInv ε a * c1D 0 (c1D a (c1Comp hb a b)) x :=
      S_c_1_gauge_initial_v1.D_sum 0 x (fun a => c1D a (c1Comp hb a b)) (c1EtaInv ε)
        fun a => hat _ (hD hb hhb a a b) x hx
    rw [hβeq, Fin.sum_univ_succ (n := 3)]
    have e2 : ∀ i : Fin 3, c1EtaInv ε i.succ * c1D 0 (c1D i.succ (c1Comp hb i.succ b)) x =
        c1D i.succ (c1Comp B i.succ b) x := by
      intro i
      rw [hsucc i, one_mul, (hpc U _ hU (hcompD hb hhb i.succ b)).2 0 i.succ x hx]
      exact S_c_1_gauge_initial_v1.slice_D U hU _ _ x hx hx0 (hat _ (hD hb hhb 0 i.succ b) x hx)
        (hat _ (hcompD B hB _ _) x hx) (hsB i.succ b) i.succ (Fin.succ_ne_zero i)
    simp only [e2]
    have e3 : ∀ i : Fin 3, c1EtaInv ε i.succ * c1D i.succ (c1D i.succ (c1Comp hb 0 b)) x =
        c1D i.succ (c1D i.succ (c1Comp A 0 b)) x := by
      intro i
      rw [hsucc i, one_mul]
      refine S_c_1_gauge_initial_v1.slice_D U hU _ _ x hx hx0 (hat _ (hD hb hhb _ _ _) x hx)
        (hat _ (hD A hA _ _ _) x hx) (fun y hy hy0 => ?_) i.succ (Fin.succ_ne_zero i)
      exact S_c_1_gauge_initial_v1.slice_D U hU _ _ y hy hy0 (hat _ (hcompD hb hhb _ _) y hy)
        (hat _ (hcompD A hA _ _) y hy) (hsA 0 b) i.succ (Fin.succ_ne_zero i)
    have hbox0 : c1EtaInv ε 0 * c1D 0 (c1D 0 (c1Comp hb 0 b)) x +
        ∑ i : Fin 3, c1D i.succ (c1D i.succ (c1Comp A 0 b)) x = -2 * T x 0 b := by
      rw [← hbox x hx 0 b]
      show _ = ∑ a, c1EtaInv ε a * c1D a (c1D a (c1Comp hb 0 b)) x
      rw [Fin.sum_univ_succ (n := 3)]
      simp only [e3]
    have hg := hg1 x hx hx0 b
    rw [S_c_1_gauge_initial_v1.lap_sum] at hg
    linear_combination hbox0 + hg

end ProjectiveTwistorEinsteinGerms.Cards
