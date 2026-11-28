module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_trace_reversal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_trace_reversal_v1.D_lin (a : Fin 4) (x : C1Pt) (g h : C1Pt → ℂ) (k : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x) :
    c1D a (fun y => g y - k * h y) x = c1D a g x - k * c1D a h x := by
  simp only [c1D]
  rw [fderiv_fun_sub hg (hh.const_mul k), fderiv_const_mul hh]
  simp

theorem S_c_1_trace_reversal_v1.D_sum (a : Fin 4) (x : C1Pt) (g : Fin 4 → C1Pt → ℂ)
    (k : Fin 4 → ℂ) (hg : ∀ i, DifferentiableAt ℂ (g i) x) :
    c1D a (fun y => ∑ i, k i * g i y) x = ∑ i, k i * c1D a (g i) x := by
  simp only [c1D]
  rw [fderiv_fun_sum fun i _ => (hg i).const_mul (k i)]
  simp [fderiv_const_mul, hg]

theorem S_c_1_trace_reversal_v1.D_congr (a : Fin 4) (U : Set C1Pt) (hU : IsOpen U) (x : C1Pt)
    (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) : c1D a f x = c1D a g x := by
  simp only [c1D]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)]

theorem S_c_1_trace_reversal_v1.eta_symm (ε : ℂ) (a b : Fin 4) :
    c1EtaTensor ε a b = c1EtaTensor ε b a := by
  by_cases h : a = b
  · subst h
    rfl
  · simp [c1EtaTensor, h, Ne.symm h]

theorem S_c_1_trace_reversal_v1.eta_sum (ε : ℂ) (hε : ε ≠ 0) (b : Fin 4)
    (g : Fin 4 → ℂ) : ∑ a, c1EtaInv ε a * (c1EtaTensor ε a b * g a) = g b := by
  fin_cases b <;> simp [c1EtaTensor, c1EtaInv, c1Eta, hε]

theorem S_c_1_trace_reversal_v1.trace_eta (ε : ℂ) (hε : ε ≠ 0) :
    c1Trace ε (c1EtaTensor ε) = 4 := by
  norm_num [c1Trace, Fin.sum_univ_four, c1EtaTensor, c1EtaInv, c1Eta, hε]

/-- The algebraic core of the trace-reversal computation. -/
theorem S_c_1_trace_reversal_v1.alg (ε : ℂ) (hε : ε ≠ 0)
    (P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ) (T : C1Tensor) (Q : Fin 4 → Fin 4 → ℂ)
    (hQ : ∀ p q, Q p q = ∑ e, c1EtaInv ε e * P p q e e)
    (hsym1 : ∀ p q i j, P p q i j = P q p i j) (hsym2 : ∀ p q i j, P p q i j = P p q j i)
    (hgauge : ∀ p j, ∑ a, c1EtaInv ε a * P p a a j = 0)
    (hbox : ∀ i j, ∑ a, c1EtaInv ε a * P a a i j = -2 * T i j) (b c : Fin 4) :
    ∑ a, c1EtaInv ε a * (1 / 2 *
      ((P a c b a - 1 / 2 * c1EtaTensor ε b a * Q a c) +
        (P b a a c - 1 / 2 * c1EtaTensor ε a c * Q b a) -
        (P a a b c - 1 / 2 * c1EtaTensor ε b c * Q a a) -
        (P b c a a - 1 / 2 * c1EtaTensor ε a a * Q b c))) =
      T b c - 1 / 2 * c1Trace ε T * c1EtaTensor ε b c := by
  have split : ∑ a, c1EtaInv ε a * (1 / 2 *
      ((P a c b a - 1 / 2 * c1EtaTensor ε b a * Q a c) +
        (P b a a c - 1 / 2 * c1EtaTensor ε a c * Q b a) -
        (P a a b c - 1 / 2 * c1EtaTensor ε b c * Q a a) -
        (P b c a a - 1 / 2 * c1EtaTensor ε a a * Q b c))) =
      1 / 2 * ∑ a, c1EtaInv ε a * P a c b a
      - 1 / 4 * ∑ a, c1EtaInv ε a * (c1EtaTensor ε a b * Q a c)
      + 1 / 2 * ∑ a, c1EtaInv ε a * P b a a c
      - 1 / 4 * ∑ a, c1EtaInv ε a * (c1EtaTensor ε a c * Q b a)
      - 1 / 2 * ∑ a, c1EtaInv ε a * P a a b c
      + 1 / 4 * c1EtaTensor ε b c * ∑ a, c1EtaInv ε a * Q a a
      - 1 / 2 * ∑ a, c1EtaInv ε a * P b c a a
      + 1 / 4 * ∑ a, c1EtaInv ε a * (c1EtaTensor ε a a * Q b c) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [S_c_1_trace_reversal_v1.eta_symm ε b a]
    ring
  have h1 : ∑ a, c1EtaInv ε a * P a c b a = 0 := by
    rw [← hgauge c b]
    exact Finset.sum_congr rfl fun a _ => by rw [hsym1 a c b a, hsym2 c a b a]
  have h6 : ∑ a, c1EtaInv ε a * Q a a = -2 * c1Trace ε T := by
    calc ∑ a, c1EtaInv ε a * Q a a
        = ∑ a, ∑ e, c1EtaInv ε a * (c1EtaInv ε e * P a a e e) := by
          simp only [hQ, Finset.mul_sum]
      _ = ∑ e, ∑ a, c1EtaInv ε a * (c1EtaInv ε e * P a a e e) := Finset.sum_comm
      _ = ∑ e, c1EtaInv ε e * ∑ a, c1EtaInv ε a * P a a e e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ e, c1EtaInv ε e * (-2 * T e e) := by simp only [hbox]
      _ = -2 * c1Trace ε T := by
          simp only [c1Trace, Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
  have h8 : ∑ a, c1EtaInv ε a * (c1EtaTensor ε a a * Q b c) =
      c1Trace ε (c1EtaTensor ε) * Q b c := by
    simp only [c1Trace, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [split, h1, S_c_1_trace_reversal_v1.eta_sum ε hε b (fun a => Q a c),
    hgauge b c, S_c_1_trace_reversal_v1.eta_sum ε hε c (fun a => Q b a), hbox b c, h6,
    ← hQ b c, h8, S_c_1_trace_reversal_v1.trace_eta ε hε]
  ring

theorem S_c_1_trace_reversal_v1 (h₁ : T_c_1_partial_calculus) : T_c_1_trace_reversal := by
  have hpc := h₁
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_trace_reversal
  intro ε hε U hb T hU hhb hsym hgauge hbox x hx
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hcomp : ∀ i j, DifferentiableOn ℂ (c1Comp hb i j) U := fun i j =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hhb i) j
  have hat : ∀ i j, ∀ y ∈ U, DifferentiableAt ℂ (c1Comp hb i j) y := fun i j y hy =>
    (hcomp i j).differentiableAt (hU.mem_nhds hy)
  have hDat : ∀ q i j, ∀ y ∈ U, DifferentiableAt ℂ (c1D q (c1Comp hb i j)) y :=
    fun q i j y hy => ((hpc U _ hU (hcomp i j)).1 q).differentiableAt (hU.mem_nhds hy)
  -- First derivatives of the trace-reversed components.
  have hfirst : ∀ q i j, ∀ y ∈ U, c1D q (c1Comp (c1TraceReverse ε hb) i j) y =
      c1D q (c1Comp hb i j) y -
        1 / 2 * c1EtaTensor ε i j * ∑ e, c1EtaInv ε e * c1D q (c1Comp hb e e) y := by
    intro q i j y hy
    have hfun : c1Comp (c1TraceReverse ε hb) i j = fun z => c1Comp hb i j z -
        1 / 2 * c1EtaTensor ε i j * ∑ e, c1EtaInv ε e * c1Comp hb e e z := by
      funext z
      simp only [c1Comp, c1TraceReverse, c1Trace]
      ring
    rw [hfun, S_c_1_trace_reversal_v1.D_lin q y (c1Comp hb i j)
      (fun z => ∑ e, c1EtaInv ε e * c1Comp hb e e z) (1 / 2 * c1EtaTensor ε i j) (hat i j y hy)
      (DifferentiableAt.fun_sum fun e _ => (hat e e y hy).const_mul (c1EtaInv ε e)),
      S_c_1_trace_reversal_v1.D_sum q y (fun e => c1Comp hb e e) (c1EtaInv ε)
        fun e => hat e e y hy]
  -- Second derivatives.
  have hH : ∀ p q i j, c1D p (c1D q (c1Comp (c1TraceReverse ε hb) i j)) x =
      c1D p (c1D q (c1Comp hb i j)) x - 1 / 2 * c1EtaTensor ε i j *
        ∑ e, c1EtaInv ε e * c1D p (c1D q (c1Comp hb e e)) x := by
    intro p q i j
    rw [S_c_1_trace_reversal_v1.D_congr p U hU x hx _ _ (hfirst q i j),
      S_c_1_trace_reversal_v1.D_lin p x (c1D q (c1Comp hb i j))
        (fun z => ∑ e, c1EtaInv ε e * c1D q (c1Comp hb e e) z) (1 / 2 * c1EtaTensor ε i j)
        (hDat q i j x hx)
        (DifferentiableAt.fun_sum fun e _ => (hDat q e e x hx).const_mul (c1EtaInv ε e)),
      S_c_1_trace_reversal_v1.D_sum p x (fun e => c1D q (c1Comp hb e e)) (c1EtaInv ε)
        fun e => hDat q e e x hx]
  have hsym2 : ∀ p q i j, c1D p (c1D q (c1Comp hb i j)) x =
      c1D p (c1D q (c1Comp hb j i)) x := by
    intro p q i j
    refine S_c_1_trace_reversal_v1.D_congr p U hU x hx _ _ fun y hy => ?_
    exact S_c_1_trace_reversal_v1.D_congr q U hU y hy _ _ fun z hz => hsym z hz i j
  have hgauge2 : ∀ p j, ∑ a, c1EtaInv ε a * c1D p (c1D a (c1Comp hb a j)) x = 0 := by
    intro p j
    rw [← S_c_1_trace_reversal_v1.D_sum p x (fun a => c1D a (c1Comp hb a j)) (c1EtaInv ε)
      fun a => hDat a a j x hx]
    rw [S_c_1_trace_reversal_v1.D_congr p U hU x hx
      (fun y => ∑ a, c1EtaInv ε a * c1D a (c1Comp hb a j) y) (fun _ => 0)
      fun y hy => hgauge y hy j]
    simp [c1D]
  funext b c
  simp only [c1LinRicci, c1LinRiemann, hH]
  exact S_c_1_trace_reversal_v1.alg ε hε0 (fun p q i j => c1D p (c1D q (c1Comp hb i j)) x)
    (T x) (fun p q => ∑ e, c1EtaInv ε e * c1D p (c1D q (c1Comp hb e e)) x)
    (fun _ _ => rfl) (fun p q i j => (hpc U _ hU (hcomp i j)).2 p q x hx) hsym2 hgauge2
    (fun i j => hbox x hx i j) b c

end ProjectiveTwistorEinsteinGerms.Cards
