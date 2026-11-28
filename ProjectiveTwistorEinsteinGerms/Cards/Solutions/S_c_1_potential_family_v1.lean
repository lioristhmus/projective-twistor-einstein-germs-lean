module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_potential_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_family_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_family_hbar
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_constraint_data
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_potential_family_v1.tr_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ε : ℂ) (h : E → C1Tensor) (V : Set E) (hd : DifferentiableOn ℂ h V) :
    DifferentiableOn ℂ (fun q => h q - (1 / 2 * c1Trace ε (h q)) • c1EtaTensor ε) V := by
  have htr : DifferentiableOn ℂ (fun q => c1Trace ε (h q)) V := by
    show DifferentiableOn ℂ (fun q => ∑ a, c1EtaInv ε a * h q a a) V
    exact DifferentiableOn.fun_sum fun a _ =>
      (differentiableOn_pi.1 (differentiableOn_pi.1 hd a) a).const_mul _
  exact hd.fun_sub ((htr.const_mul (1 / 2)).smul_const _)

theorem S_c_1_potential_family_v1.tr_eq (ε : ℂ) (h : C1Field) (x : C1Pt) :
    c1TraceReverse ε h x = h x - (1 / 2 * c1Trace ε (h x)) • c1EtaTensor ε := by
  funext a b
  simp only [c1TraceReverse, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

theorem S_c_1_potential_family_v1.tr_norm (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (X : C1Tensor)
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

theorem S_c_1_potential_family_v1 (h₁ : T_c_1_family_data) (h₂ : T_c_1_family_hbar)
    (h₃ : T_c_1_constraint_data) : T_c_1_potential_family := by
  have hfd := h₁
  unfold T_c_1_family_data at hfd
  have hfh := h₂
  unfold T_c_1_family_hbar at hfh
  have hCD := h₃
  unfold T_c_1_constraint_data at hCD
  unfold T_c_1_potential_family
  intro ε hε
  obtain ⟨cd, Cd, hcd, _hcd1, _hCd, hCDε⟩ := hCD ε hε
  have hc0 : 0 < min (1 / 16) cd := lt_min (by norm_num) hcd
  refine ⟨min (1 / 16) cd / 256, div_pos hc0 (by norm_num), ?_⟩
  intro k U R M S hU hR hS _hsrc hM
  set c0 : ℝ := min (1 / 16) cd
  obtain ⟨T, hTdef⟩ : ∃ T : (Fin k → ℂ) → C1Field, T = fun p => c1TraceReverse ε (S p) :=
    ⟨_, rfl⟩
  have hTj : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × C1Pt => T q.1 q.2)
      (U ×ˢ c1Polydisc R) := by
    have he : (fun q : (Fin k → ℂ) × C1Pt => T q.1 q.2) = fun q =>
        S q.1 q.2 - (1 / 2 * c1Trace ε (S q.1 q.2)) • c1EtaTensor ε := by
      funext q
      rw [hTdef]
      exact S_c_1_potential_family_v1.tr_eq ε (S q.1) q.2
    rw [he]
    exact S_c_1_potential_family_v1.tr_diff ε (fun q : (Fin k → ℂ) × C1Pt => S q.1 q.2) _ hS
  have hTb : ∀ p ∈ U, ∀ x ∈ c1Polydisc R, ‖T p x‖ ≤ 3 * M := fun p hp x hx => by
    rw [hTdef]
    exact S_c_1_potential_family_v1.tr_norm ε hε (S p x) M (hM p hp x hx)
  have hTp : ∀ p ∈ U, DifferentiableOn ℂ (T p) (c1Polydisc R) := fun p hp =>
    hTj.comp ((differentiable_const p).prodMk differentiable_id).differentiableOn
      fun x hx => ⟨hp, hx⟩
  obtain ⟨hA, hB⟩ := hfd ε k U R (3 * M) T hU hR hTj hTb
  have hρR : c0 * R ≤ R / 16 := by
    have : c0 ≤ 1 / 16 := min_le_left _ _
    nlinarith
  have hρcd : c1Polydisc (c0 * R) ⊆ c1Polydisc (cd * R) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  have h16 : c1Polydisc (c0 * R) ⊆ c1Polydisc (R / 16) := Metric.ball_subset_ball hρR
  have hRR : c1Polydisc (c0 * R) ⊆ c1Polydisc R :=
    h16.trans (Metric.ball_subset_ball (by linarith))
  have hH := hfh ε hε k U (c0 * R) (3 * M) (Cd * R ^ 2 * (3 * M)) (Cd * R * (3 * M)) T hU
    (mul_pos hc0 hR) (hTj.mono (Set.prod_mono subset_rfl hRR))
    (hA.mono (Set.prod_mono subset_rfl h16)) (hB.mono (Set.prod_mono subset_rfl h16))
    (fun p hp x hx => hTb p hp x (hRR hx))
    (fun p hp x hx => (hCDε R (3 * M) (T p) hR (hTp p hp) (hTb p hp)).2.2.1 x (hρcd hx))
    (fun p hp x hx => (hCDε R (3 * M) (T p) hR (hTp p hp) (hTb p hp)).2.2.2.1 x (hρcd hx))
  have he : (fun q : (Fin k → ℂ) × C1Pt => c1Potential ε (S q.1) q.2) = fun q =>
      c1HBar ε (T q.1) q.2 - (1 / 2 * c1Trace ε (c1HBar ε (T q.1) q.2)) • c1EtaTensor ε := by
    funext q
    rw [hTdef]
    exact S_c_1_potential_family_v1.tr_eq ε _ q.2
  rw [he, show c0 / 256 * R = c0 * R / 256 by ring]
  exact S_c_1_potential_family_v1.tr_diff ε
    (fun q : (Fin k → ℂ) × C1Pt => c1HBar ε (T q.1) q.2) _ hH

end ProjectiveTwistorEinsteinGerms.Cards
