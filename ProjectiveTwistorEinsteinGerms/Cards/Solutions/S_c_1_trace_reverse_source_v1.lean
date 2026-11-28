module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_trace_reverse_source
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_trace_reverse_source_v1.ne_zero (ε : ℂ) (hε : ε = 1 ∨ ε = -1) : ε ≠ 0 := by
  rcases hε with rfl | rfl <;> norm_num

theorem S_c_1_trace_reverse_source_v1.trace_eta (ε : ℂ) (hε : ε ≠ 0) :
    c1Trace ε (c1EtaTensor ε) = 4 := by
  norm_num [c1Trace, Fin.sum_univ_four, c1EtaTensor, c1EtaInv, c1Eta, hε]

theorem S_c_1_trace_reverse_source_v1.trace_sub (ε : ℂ) (A : C1Tensor) (k : ℂ) :
    c1Trace ε (fun a b => A a b - k * c1EtaTensor ε a b) =
      c1Trace ε A - k * c1Trace ε (c1EtaTensor ε) := by
  simp only [c1Trace]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem S_c_1_trace_reverse_source_v1.eta_sum (ε : ℂ) (hε : ε ≠ 0) (b : Fin 4)
    (g : Fin 4 → ℂ) : ∑ a, c1EtaInv ε a * (c1EtaTensor ε a b * g a) = g b := by
  fin_cases b <;> simp [c1EtaTensor, c1EtaInv, c1Eta, hε]

theorem S_c_1_trace_reverse_source_v1.D_lin (a : Fin 4) (x : C1Pt) (g h : C1Pt → ℂ) (k : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x) :
    c1D a (fun y => g y - k * h y) x = c1D a g x - k * c1D a h x := by
  simp only [c1D]
  rw [fderiv_fun_sub hg (hh.const_mul k), fderiv_const_mul hh]
  simp

theorem S_c_1_trace_reverse_source_v1.div_reverse (ε : ℂ) (hε : ε ≠ 0) (S : C1Field)
    (x : C1Pt) (hSx : DifferentiableAt ℂ S x) (b : Fin 4) :
    c1Div ε (c1TraceReverse ε S) b x =
      c1Div ε S b x - 1 / 2 * c1D b (fun y => c1Trace ε (S y)) x := by
  have hcomp : ∀ a c, DifferentiableAt ℂ (fun y => S y a c) x := fun a c =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hSx a) c
  have htr : DifferentiableAt ℂ (fun y => c1Trace ε (S y)) x := by
    simp only [c1Trace]
    exact DifferentiableAt.fun_sum fun a _ => (hcomp a a).const_mul _
  have hterm : ∀ a, c1D a (c1Comp (c1TraceReverse ε S) a b) x =
      c1D a (c1Comp S a b) x -
        1 / 2 * c1EtaTensor ε a b * c1D a (fun y => c1Trace ε (S y)) x := by
    intro a
    have hfun : c1Comp (c1TraceReverse ε S) a b =
        fun y => c1Comp S a b y - 1 / 2 * c1EtaTensor ε a b * c1Trace ε (S y) := by
      funext y
      simp only [c1Comp, c1TraceReverse]
      ring
    rw [hfun]
    exact S_c_1_trace_reverse_source_v1.D_lin a x (c1Comp S a b)
      (fun y => c1Trace ε (S y)) (1 / 2 * c1EtaTensor ε a b) (hcomp a b) htr
  have hsplit : ∀ a, c1EtaInv ε a * (c1D a (c1Comp S a b) x -
      1 / 2 * c1EtaTensor ε a b * c1D a (fun y => c1Trace ε (S y)) x) =
      c1EtaInv ε a * c1D a (c1Comp S a b) x - 1 / 2 * (c1EtaInv ε a *
        (c1EtaTensor ε a b * c1D a (fun y => c1Trace ε (S y)) x)) := fun a => by ring
  simp only [c1Div, hterm, hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, S_c_1_trace_reverse_source_v1.eta_sum ε hε b]

theorem S_c_1_trace_reverse_source_v1 : T_c_1_trace_reverse_source := by
  unfold T_c_1_trace_reverse_source
  intro ε hε
  have hε0 := S_c_1_trace_reverse_source_v1.ne_zero ε hε
  refine ⟨fun S => ?_, fun U S hU hS => ?_⟩
  · funext x a b
    have hin : c1TraceReverse ε S x =
        fun a b => S x a b - 1 / 2 * c1Trace ε (S x) * c1EtaTensor ε a b := rfl
    simp only [c1TraceReverse]
    rw [hin, S_c_1_trace_reverse_source_v1.trace_sub,
      S_c_1_trace_reverse_source_v1.trace_eta ε hε0]
    ring
  · have hdiv : ∀ x ∈ U, ∀ b, c1Div ε (c1TraceReverse ε S) b x =
        c1Div ε S b x - 1 / 2 * c1D b (fun y => c1Trace ε (S y)) x := fun x hx b =>
      S_c_1_trace_reverse_source_v1.div_reverse ε hε0 S x
        (hS.differentiableAt (hU.mem_nhds hx)) b
    constructor
    · intro hc x hx b
      rw [hdiv x hx b, hc x hx b]
      ring
    · intro h x hx b
      have h' := h x hx b
      rw [hdiv x hx b] at h'
      rw [sub_eq_zero] at h'
      exact h'

end ProjectiveTwistorEinsteinGerms.Cards
