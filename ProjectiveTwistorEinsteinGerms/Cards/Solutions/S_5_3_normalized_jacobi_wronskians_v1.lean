module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_wronskians
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
private abbrev Sol (T : ℝ) (R A B : ℂ → Mat) := ∀ t : ℂ, ‖t‖ < T → ∀ i j,
  HasDerivAt (fun s => A s i j) (B t i j) t ∧
  HasDerivAt (fun s => B s i j) (-(R t * A t) i j) t

private theorem constWr {T : ℝ} {R A B C D : ℂ → Mat} (hT : 0 < T)
    (hs : ∀ t : ℂ, ‖t‖ < T → (R t).transpose = R t)
    (hAB : Sol T R A B) (hCD : Sol T R C D) (t : ℂ) (ht : ‖t‖ < T) :
    (A t).transpose*D t - (B t).transpose*C t = (A 0).transpose*D 0 - (B 0).transpose*C 0 := by
  ext i j
  let q := fun t : ℂ => ∑ a, (A t a i * D t a j - B t a i * C t a j)
  have hd (s : ℂ) (h : ‖s‖ < T) : HasDerivAt q 0 s := by
    have d := HasDerivAt.fun_sum (u := Finset.univ) (fun (a : Fin 2) _ =>
      (((hAB s h a i).1).mul ((hCD s h a j).2)).sub
        (((hAB s h a i).2).mul ((hCD s h a j).1)))
    apply d.congr_deriv
    have e := congrArg (fun M : Mat => M 1 0) (hs s h)
    change R s 0 1 = R s 1 0 at e
    simp only [Matrix.mul_apply, Fin.sum_univ_two,e]
    ring
  have hd' (s : ℂ) (h : s ∈ Metric.ball (0 : ℂ) T) := hd s (by simpa only
    [Metric.mem_ball,dist_zero_right] using h)
  have he : q t = q 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) T).isPreconnected
    (fun s h => (hd' s h).differentiableAt.differentiableWithinAt)
    (fun s h => (hd' s h).deriv) (by simpa only [Metric.mem_ball,dist_zero_right] using ht)
    (Metric.mem_ball_self hT)
  simpa only [q,Matrix.sub_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_sub_distrib]
    using he

theorem S_5_3_normalized_jacobi_wronskians_v1 : T_5_3_normalized_jacobi_wronskians := by
  intro T R Y V Z W hT hs data t ht
  obtain ⟨hY,hV,hZ,hW,hd⟩ := data
  have a : Sol T R Y V := fun s h i j => ⟨(hd s h i j).1,(hd s h i j).2.1⟩
  have b : Sol T R Z W := fun s h i j => (hd s h i j).2.2
  have e := constWr hT hs a b t ht
  have f := constWr hT hs a a t ht
  have h := constWr hT hs b b t ht
  simp only [hY,hV,hZ,hW,Matrix.transpose_one,Matrix.transpose_zero,one_mul,zero_mul,mul_zero,
    sub_zero] at e f h
  exact ⟨e,sub_eq_zero.mp f,sub_eq_zero.mp h⟩

end ProjectiveTwistorEinsteinGerms.Cards
