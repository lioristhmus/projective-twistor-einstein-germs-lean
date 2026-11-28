module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_solves
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_hbar_solution
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_trace_reverse_source
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_trace_reversal
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_potential_solves_v1.trace_diff (ε : ℂ) (h : C1Field) (U : Set C1Pt)
    (hd : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (fun y => c1Trace ε (h y)) U := by
  show DifferentiableOn ℂ (fun y => ∑ a, c1EtaInv ε a * h y a a) U
  exact DifferentiableOn.fun_sum fun a _ =>
    (differentiableOn_pi.1 (differentiableOn_pi.1 hd a) a).const_mul _

theorem S_c_1_potential_solves_v1.tr_diff (ε : ℂ) (h : C1Field) (U : Set C1Pt)
    (hd : DifferentiableOn ℂ h U) : DifferentiableOn ℂ (c1TraceReverse ε h) U := by
  have heq : c1TraceReverse ε h =
      fun x => h x - (1 / 2 * c1Trace ε (h x)) • c1EtaTensor ε := by
    funext x a b
    simp only [c1TraceReverse, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact hd.fun_sub
    (((S_c_1_potential_solves_v1.trace_diff ε h U hd).const_mul (1 / 2)).smul_const _)

theorem S_c_1_potential_solves_v1.eta_symm (ε : ℂ) (a b : Fin 4) :
    c1EtaTensor ε a b = c1EtaTensor ε b a := by
  by_cases h : a = b
  · subst h
    rfl
  · simp [c1EtaTensor, h, Ne.symm h]

theorem S_c_1_potential_solves_v1.tr_symm (ε : ℂ) (h : C1Field) (U : Set C1Pt)
    (hs : IsC1Symmetric h U) : IsC1Symmetric (c1TraceReverse ε h) U := by
  intro x hx a b
  simp only [c1TraceReverse]
  rw [hs x hx a b, S_c_1_potential_solves_v1.eta_symm ε a b]

theorem S_c_1_potential_solves_v1.tr_norm (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (X : C1Tensor)
    (K : ℝ) (hX : ‖X‖ ≤ K) :
    ‖(fun a b => X a b - 1 / 2 * c1Trace ε X * c1EtaTensor ε a b : C1Tensor)‖ ≤ 3 * K := by
  have hcomp : ∀ a b, ‖X a b‖ ≤ K := fun a b =>
    ((norm_le_pi_norm (X a) b).trans (norm_le_pi_norm X a)).trans hX
  have hinv : ∀ a, ‖c1EtaInv ε a‖ = 1 := by
    intro a
    rcases hε with rfl | rfl <;> fin_cases a <;> simp [c1EtaInv]
  have heta : ∀ a b, ‖c1EtaTensor ε a b‖ ≤ 1 := by
    intro a b
    rcases hε with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp [c1EtaTensor, c1Eta]
  have htr : ‖c1Trace ε X‖ ≤ 4 * K := by
    calc ‖c1Trace ε X‖ = ‖∑ a, c1EtaInv ε a * X a a‖ := rfl
      _ ≤ ∑ a, ‖c1EtaInv ε a * X a a‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin 4, K := Finset.sum_le_sum fun a _ => by
          rw [norm_mul, hinv a, one_mul]
          exact hcomp a a
      _ = 4 * K := by simp
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one, Complex.norm_two]
  refine (pi_norm_le_iff_of_nonempty _).2 fun a => (pi_norm_le_iff_of_nonempty _).2 fun b => ?_
  have h1 : ‖1 / 2 * c1Trace ε X * c1EtaTensor ε a b‖ ≤ 1 / 2 * (4 * K) * 1 := by
    rw [norm_mul, norm_mul, hhalf]
    have h0 : 0 ≤ ‖c1Trace ε X‖ := norm_nonneg _
    have h0' : 0 ≤ ‖c1EtaTensor ε a b‖ := norm_nonneg _
    have := heta a b
    nlinarith
  calc ‖X a b - 1 / 2 * c1Trace ε X * c1EtaTensor ε a b‖
      ≤ ‖X a b‖ + ‖1 / 2 * c1Trace ε X * c1EtaTensor ε a b‖ := norm_sub_le _ _
    _ ≤ 3 * K := by linarith [hcomp a b]

theorem S_c_1_potential_solves_v1 (h₁ : T_c_1_hbar_solution) (h₂ : T_c_1_trace_reverse_source)
    (h₃ : T_c_1_trace_reversal) : T_c_1_potential_solves := by
  have hH := h₁
  unfold T_c_1_hbar_solution at hH
  have hrs := h₂
  unfold T_c_1_trace_reverse_source at hrs
  have htr := h₃
  unfold T_c_1_trace_reversal at htr
  unfold T_c_1_potential_solves
  intro ε hε
  obtain ⟨c, C, hc, -, hC, hHε⟩ := hH ε hε
  refine ⟨c, 9 * C, hc, by positivity, ?_⟩
  intro R M S hR hS hM
  obtain ⟨hSd, hSsym, hScons⟩ := hS
  have hTdiv : ∀ x ∈ c1Polydisc R, ∀ b, c1Div ε (c1TraceReverse ε S) b x = 0 :=
    ((hrs ε hε).2 (c1Polydisc R) S Metric.isOpen_ball hSd).1 hScons
  have hTb : ∀ x ∈ c1Polydisc R, ‖c1TraceReverse ε S x‖ ≤ 3 * M := fun x hx =>
    S_c_1_potential_solves_v1.tr_norm ε hε (S x) M (hM x hx)
  obtain ⟨hhd, hhsym, hgauge, hbox, hbd⟩ := hHε R (3 * M) (c1TraceReverse ε S) hR
    (S_c_1_potential_solves_v1.tr_diff ε S _ hSd) (S_c_1_potential_solves_v1.tr_symm ε S _ hSsym)
    hTdiv hTb
  unfold c1Potential
  refine ⟨S_c_1_potential_solves_v1.tr_diff ε _ _ hhd,
    S_c_1_potential_solves_v1.tr_symm ε _ _ hhsym, fun x hx => ?_, fun x hx => ?_⟩
  · have hR' := htr ε hε (c1Polydisc (c * R)) (c1HBar ε (c1TraceReverse ε S))
      (c1TraceReverse ε S) Metric.isOpen_ball hhd hhsym hgauge hbox x hx
    rw [(hrs ε hε).1 S] at hR'
    exact hR'
  · have hb := S_c_1_potential_solves_v1.tr_norm ε hε _ _ (hbd x hx)
    calc ‖c1TraceReverse ε (c1HBar ε (c1TraceReverse ε S)) x‖
        ≤ 3 * (C * R ^ 2 * (3 * M)) := hb
      _ = 9 * C * R ^ 2 * M := by ring

end ProjectiveTwistorEinsteinGerms.Cards
