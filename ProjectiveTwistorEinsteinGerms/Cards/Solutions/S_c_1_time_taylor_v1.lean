module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_time_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_time_taylor_v1.at_rep (x : C1Pt) (t : ℂ) :
    Function.update x 0 t = x + (t - x 0) • (Pi.single 0 1 : C1Pt) := by
  funext i
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi]

theorem S_c_1_time_taylor_v1.at_deriv (F : C1Pt → ℂ) (x : C1Pt) (t : ℂ)
    (hF : DifferentiableAt ℂ F (Function.update x 0 t)) :
    HasDerivAt (fun s => F (Function.update x 0 s)) (c1D 0 F (Function.update x 0 t)) t := by
  have hg : HasDerivAt (fun s : ℂ => x + (s - x 0) • (Pi.single 0 1 : C1Pt))
      ((1 : ℂ) • (Pi.single 0 1 : C1Pt)) t :=
    (((hasDerivAt_id' (x := t)).sub_const (x 0)).smul_const _).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq t hg (S_c_1_time_taylor_v1.at_rep x t)
  rw [one_smul] at h
  have hfun : (fun s => F (Function.update x 0 s)) =
      F ∘ fun s : ℂ => x + (s - x 0) • (Pi.single 0 1 : C1Pt) := by
    funext s
    rw [Function.comp_apply, S_c_1_time_taylor_v1.at_rep x s]
  rw [hfun]
  exact h

theorem S_c_1_time_taylor_v1.at_mem (R : ℝ) (hR : 0 < R) (x : C1Pt)
    (hx : x ∈ c1Polydisc R) (t : ℂ) (ht : ‖t‖ < R) : Function.update x 0 t ∈ c1Polydisc R := by
  have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
  show Function.update x 0 t ∈ Metric.ball 0 R
  rw [mem_ball_zero_iff, pi_norm_lt_iff hR]
  intro i
  by_cases hi : i = 0
  · subst hi
    simpa using ht
  · rw [Function.update_of_ne hi]
    exact (norm_le_pi_norm x i).trans_lt hx'

theorem S_c_1_time_taylor_v1 (h₁ : T_c_1_partial_calculus) : T_c_1_time_taylor := by
  have hpc := h₁
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_time_taylor
  intro R g hg x hx
  have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg x) hx'
  set U := c1Polydisc R
  have hU : IsOpen U := Metric.isOpen_ball
  set D : ℕ → C1Pt → ℂ := fun k => (c1D 0)^[k] g
  have hDs : ∀ k, D (k + 1) = c1D 0 (D k) := fun k =>
    Function.iterate_succ_apply' (c1D 0) k g
  have hDd : ∀ k, DifferentiableOn ℂ (D k) U := by
    intro k
    induction k with
    | zero => exact hg
    | succ k ih => rw [hDs k]; exact (hpc U _ hU ih).1 0
  have hat : ∀ k, ∀ y ∈ U, DifferentiableAt ℂ (D k) y := fun k y hy =>
    (hDd k).differentiableAt (hU.mem_nhds hy)
  set φ : ℂ → ℂ := fun t => g (Function.update x 0 t)
  have hiter : ∀ k, ∀ t : ℂ, ‖t‖ < R → iteratedDeriv k φ t = D k (Function.update x 0 t) := by
    intro k
    induction k with
    | zero => intro t _; exact congrFun iteratedDeriv_zero t
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k φ =ᶠ[nhds t] fun s => D k (Function.update x 0 s) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht)] with s hs
        exact ih s (mem_ball_zero_iff.mp hs)
      rw [hev.deriv_eq, (S_c_1_time_taylor_v1.at_deriv (D k) x t (hat k _
        (S_c_1_time_taylor_v1.at_mem R hR x hx t ht))).deriv, hDs k]
  have hφ : DifferentiableOn ℂ φ (Metric.ball 0 R) := fun t ht =>
    (S_c_1_time_taylor_v1.at_deriv g x t (hat 0 _ (S_c_1_time_taylor_v1.at_mem R hR x hx
      t (mem_ball_zero_iff.mp ht)))).differentiableAt.differentiableWithinAt
  have hz : x 0 ∈ Metric.ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((norm_le_pi_norm x 0).trans_lt hx')
  have hs := Complex.hasSum_taylorSeries_on_ball hφ hz
  have h0R : ‖(0 : ℂ)‖ < R := by simpa using hR
  have key : (fun l : ℕ => (x 0) ^ l / (l.factorial : ℂ) * (c1D 0)^[l] g (c1AtTime 0 x)) =
      fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (x 0 - 0) ^ n • iteratedDeriv n φ 0 := by
    funext n
    have h0 : iteratedDeriv n φ 0 = (c1D 0)^[n] g (c1AtTime 0 x) := hiter n 0 h0R
    rw [h0, smul_eq_mul, smul_eq_mul, sub_zero]
    ring
  have hφx : φ (x 0) = g x := by
    show g (Function.update x 0 (x 0)) = g x
    rw [Function.update_eq_self]
  rw [key, ← hφx]
  exact hs

end ProjectiveTwistorEinsteinGerms.Cards
