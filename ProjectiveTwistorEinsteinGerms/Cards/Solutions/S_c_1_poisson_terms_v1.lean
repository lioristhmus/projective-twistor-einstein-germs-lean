module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_poisson_terms
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_I1_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_poisson_terms_v1.mem (ρ : ℝ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) (s : ℝ)
    (hs : s ∈ Set.uIcc (0 : ℝ) 1) : Function.update x 1 ((s : ℂ) * x 1) ∈ c1Polydisc ρ := by
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hx' : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
  have hρ : 0 < ρ := (norm_nonneg x).trans_lt hx'
  show Function.update x 1 ((s : ℂ) * x 1) ∈ Metric.ball 0 ρ
  rw [mem_ball_zero_iff, pi_norm_lt_iff hρ]
  intro i
  by_cases hi : i = 1
  · subst hi
    rw [Function.update_self, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt
      ((norm_le_pi_norm x 1).trans_lt hx')
  · rw [Function.update_of_ne hi]
    exact (norm_le_pi_norm x i).trans_lt hx'

theorem S_c_1_poisson_terms_v1.congr (ρ : ℝ) (f f' : C1Pt → ℂ) (x : C1Pt)
    (hx : x ∈ c1Polydisc ρ) (h : ∀ y ∈ c1Polydisc ρ, f y = f' y) :
    c1I1 f x = c1I1 f' x := by
  show (∫ s in (0 : ℝ)..1, x 1 * f (Function.update x 1 ((s : ℂ) * x 1))) =
    ∫ s in (0 : ℝ)..1, x 1 * f' (Function.update x 1 ((s : ℂ) * x 1))
  refine intervalIntegral.integral_congr fun s hs => ?_
  show x 1 * f (Function.update x 1 ((s : ℂ) * x 1)) =
    x 1 * f' (Function.update x 1 ((s : ℂ) * x 1))
  rw [h _ (S_c_1_poisson_terms_v1.mem ρ x hx s hs)]

theorem S_c_1_poisson_terms_v1.add (ρ : ℝ) (f f' : C1Pt → ℂ) (x : C1Pt)
    (hx : x ∈ c1Polydisc ρ) (hf : ContinuousOn f (c1Polydisc ρ))
    (hf' : ContinuousOn f' (c1Polydisc ρ)) :
    c1I1 (fun y => f y + f' y) x = c1I1 f x + c1I1 f' x := by
  have hpath : Continuous (fun t : ℝ => Function.update x 1 ((t : ℂ) * x 1)) :=
    continuous_const.update 1 (Complex.continuous_ofReal.mul continuous_const)
  have hmaps : Set.MapsTo (fun t : ℝ => Function.update x 1 ((t : ℂ) * x 1))
      (Set.uIcc 0 1) (c1Polydisc ρ) := fun t ht => S_c_1_poisson_terms_v1.mem ρ x hx t ht
  have hi : IntervalIntegrable (fun s : ℝ => x 1 * f (Function.update x 1 ((s : ℂ) * x 1)))
      MeasureTheory.volume 0 1 :=
    (continuousOn_const.fun_mul (hf.comp hpath.continuousOn hmaps)).intervalIntegrable
  have hi' : IntervalIntegrable (fun s : ℝ => x 1 * f' (Function.update x 1 ((s : ℂ) * x 1)))
      MeasureTheory.volume 0 1 :=
    (continuousOn_const.fun_mul (hf'.comp hpath.continuousOn hmaps)).intervalIntegrable
  show (∫ s in (0 : ℝ)..1, x 1 * (f (Function.update x 1 ((s : ℂ) * x 1)) +
      f' (Function.update x 1 ((s : ℂ) * x 1)))) =
    (∫ s in (0 : ℝ)..1, x 1 * f (Function.update x 1 ((s : ℂ) * x 1))) +
      ∫ s in (0 : ℝ)..1, x 1 * f' (Function.update x 1 ((s : ℂ) * x 1))
  rw [← intervalIntegral.integral_add hi hi']
  simp only [mul_add]

theorem S_c_1_poisson_terms_v1.iter1 (m : ℕ) (K : C1Pt → ℂ) :
    c1I1^[m + 1] K = c1I1 (c1I1^[m] K) :=
  Function.iterate_succ_apply' c1I1 m K

theorem S_c_1_poisson_terms_v1.iter_diff (hI : T_c_1_I1_calculus) (ρ : ℝ) (k : C1Pt → ℂ)
    (hk : DifferentiableOn ℂ k (c1Polydisc ρ)) :
    ∀ n : ℕ, DifferentiableOn ℂ (c1I1^[n] k) (c1Polydisc ρ) := by
  have hI' := hI
  unfold T_c_1_I1_calculus at hI'
  intro n
  induction n with
  | zero => exact hk
  | succ n ih =>
    rw [S_c_1_poisson_terms_v1.iter1]
    exact (hI' ρ _ ih).1

theorem S_c_1_poisson_terms_v1.iter_add (hI : T_c_1_I1_calculus) (ρ : ℝ) (f f' : C1Pt → ℂ)
    (hf : DifferentiableOn ℂ f (c1Polydisc ρ)) (hf' : DifferentiableOn ℂ f' (c1Polydisc ρ)) :
    ∀ n : ℕ, ∀ x ∈ c1Polydisc ρ,
      (c1I1^[n] (fun y => f y + f' y)) x = (c1I1^[n] f) x + (c1I1^[n] f') x := by
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    rw [S_c_1_poisson_terms_v1.iter1, S_c_1_poisson_terms_v1.iter1,
      S_c_1_poisson_terms_v1.iter1, S_c_1_poisson_terms_v1.congr ρ _ _ x hx ih]
    exact S_c_1_poisson_terms_v1.add ρ _ _ x hx
      (S_c_1_poisson_terms_v1.iter_diff hI ρ f hf n).continuousOn
      (S_c_1_poisson_terms_v1.iter_diff hI ρ f' hf' n).continuousOn

theorem S_c_1_poisson_terms_v1.iter_comm (hI : T_c_1_I1_calculus) (ρ : ℝ) (a : Fin 4)
    (ha : a ≠ 1) (k : C1Pt → ℂ) (hk : DifferentiableOn ℂ k (c1Polydisc ρ)) :
    ∀ n : ℕ, ∀ x ∈ c1Polydisc ρ, c1D a (c1I1^[n] k) x = (c1I1^[n] (c1D a k)) x := by
  have hI' := hI
  unfold T_c_1_I1_calculus at hI'
  intro n
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    rw [S_c_1_poisson_terms_v1.iter1, S_c_1_poisson_terms_v1.iter1,
      (hI' ρ _ (S_c_1_poisson_terms_v1.iter_diff hI ρ k hk n)).2.2 a ha x hx]
    exact S_c_1_poisson_terms_v1.congr ρ _ _ x hx ih

theorem S_c_1_poisson_terms_v1.D_congr (a : Fin 4) (U : Set C1Pt) (hU : IsOpen U)
    (x : C1Pt) (hx : x ∈ U) (f g : C1Pt → ℂ) (h : ∀ y ∈ U, f y = g y) :
    c1D a f x = c1D a g x := by
  simp only [c1D]
  rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)]

theorem S_c_1_poisson_terms_v1.lap_identity (hI : T_c_1_I1_calculus)
    (hpc : T_c_1_partial_calculus) (ρ : ℝ) (k : C1Pt → ℂ)
    (hk : DifferentiableOn ℂ k (c1Polydisc ρ)) (n : ℕ) (x : C1Pt) (hx : x ∈ c1Polydisc ρ) :
    c1LapSpace (c1I1^[n + 2] k) x = (c1I1^[n] k) x + (c1I1^[n + 2] (c1LapTan k)) x := by
  have hI' := hI
  unfold T_c_1_I1_calculus at hI'
  have hp := hpc
  unfold T_c_1_partial_calculus at hp
  have hU : IsOpen (c1Polydisc ρ) := Metric.isOpen_ball
  have hn := S_c_1_poisson_terms_v1.iter_diff hI ρ k hk n
  have h11 : c1D 1 (c1D 1 (c1I1^[n + 2] k)) x = (c1I1^[n] k) x := by
    have e1 : ∀ y ∈ c1Polydisc ρ, c1D 1 (c1I1^[n + 2] k) y = (c1I1^[n + 1] k) y := by
      intro y hy
      rw [S_c_1_poisson_terms_v1.iter1 (n + 1)]
      exact (hI' ρ _ (S_c_1_poisson_terms_v1.iter_diff hI ρ k hk (n + 1))).2.1 y hy
    rw [S_c_1_poisson_terms_v1.D_congr 1 _ hU x hx _ _ e1, S_c_1_poisson_terms_v1.iter1]
    exact (hI' ρ _ hn).2.1 x hx
  have haa : ∀ a : Fin 4, a ≠ 1 →
      c1D a (c1D a (c1I1^[n + 2] k)) x = (c1I1^[n + 2] (c1D a (c1D a k))) x := by
    intro a ha
    rw [S_c_1_poisson_terms_v1.D_congr a _ hU x hx _ _
      (S_c_1_poisson_terms_v1.iter_comm hI ρ a ha k hk (n + 2))]
    exact S_c_1_poisson_terms_v1.iter_comm hI ρ a ha _ ((hp _ k hU hk).1 a) (n + 2) x hx
  have hadd := S_c_1_poisson_terms_v1.iter_add hI ρ _ _
    ((hp _ (c1D 2 k) hU ((hp _ k hU hk).1 2)).1 2)
    ((hp _ (c1D 3 k) hU ((hp _ k hU hk).1 3)).1 3) (n + 2) x hx
  show c1D 1 (c1D 1 (c1I1^[n + 2] k)) x + (c1D 2 (c1D 2 (c1I1^[n + 2] k)) x +
    c1D 3 (c1D 3 (c1I1^[n + 2] k)) x) =
      (c1I1^[n] k) x + (c1I1^[n + 2] (fun y => c1D 2 (c1D 2 k) y + c1D 3 (c1D 3 k) y)) x
  rw [h11, haa 2 (by decide), haa 3 (by decide), hadd]

theorem S_c_1_poisson_terms_v1 (h₁ : T_c_1_I1_calculus) (h₂ : T_c_1_partial_calculus) :
    T_c_1_poisson_terms := by
  have hpc := h₂
  unfold T_c_1_partial_calculus at hpc
  unfold T_c_1_poisson_terms
  intro ρ g hg
  have hU : IsOpen (c1Polydisc ρ) := Metric.isOpen_ball
  have hLj : ∀ j : ℕ, DifferentiableOn ℂ (c1LapTan^[j] g) (c1Polydisc ρ) := by
    intro j
    induction j with
    | zero => exact hg
    | succ j ih =>
      rw [Function.iterate_succ_apply' c1LapTan j g]
      have hd := hpc _ _ hU ih
      exact ((hpc _ _ hU (hd.1 2)).1 2).fun_add ((hpc _ _ hU (hd.1 3)).1 3)
  refine ⟨fun n j => S_c_1_poisson_terms_v1.iter_diff h₁ ρ _ (hLj j) n, fun j x hx => ?_⟩
  rw [Function.iterate_succ_apply' c1LapTan j g]
  exact S_c_1_poisson_terms_v1.lap_identity h₁ h₂ ρ _ (hLj j) (2 * j) x hx

end ProjectiveTwistorEinsteinGerms.Cards
