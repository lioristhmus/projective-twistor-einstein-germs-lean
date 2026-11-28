module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_star
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_star_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_differentiable
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Nat

/-- The Picard iterates along radial segments in the time variable. -/
def S_holo_linear_ode_star_v1.pic {E : Type} (A : E × ℂ → Matrix (Fin 6) (Fin 6) ℂ) :
    ℕ → E × ℂ → Matrix (Fin 6) (Fin 6) ℂ
  | 0 => fun _ => 1
  | n + 1 => fun p => Matrix.of fun l m => ∫ s in (0 : ℝ)..1,
      p.2 * (-((A (p.1, (s : ℂ) * p.2) *
        S_holo_linear_ode_star_v1.pic A n (p.1, (s : ℂ) * p.2)) l m))

theorem S_holo_linear_ode_star_v1.pic_succ {E : Type} (A : E × ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (n : ℕ) (p : E × ℂ) (l m : Fin 6) :
    S_holo_linear_ode_star_v1.pic A (n + 1) p l m = ∫ s in (0 : ℝ)..1,
      p.2 * (-((A (p.1, (s : ℂ) * p.2) *
        S_holo_linear_ode_star_v1.pic A n (p.1, (s : ℂ) * p.2)) l m)) := rfl

theorem S_holo_linear_ode_star_v1.mul_entry_diffOn {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A B : E × ℂ → Matrix (Fin 6) (Fin 6) ℂ} {Ω : Set (E × ℂ)}
    (hA : ∀ a b, DifferentiableOn ℂ (fun p => A p a b) Ω)
    (hB : ∀ a b, DifferentiableOn ℂ (fun p => B p a b) Ω) (a b : Fin 6) :
    DifferentiableOn ℂ (fun p => (A p * B p) a b) Ω := by
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun c _ => (hA a c).mul (hB c b)

/-- `‖(A B) l m‖ ≤ 6 M b` from entrywise bounds. -/
theorem S_holo_linear_ode_star_v1.mul_entry_bound (A B : Matrix (Fin 6) (Fin 6) ℂ) (M b : ℝ)
    (hM : 0 ≤ M) (hA : ∀ a c, ‖A a c‖ ≤ M) (hB : ∀ c d, ‖B c d‖ ≤ b) (l m : Fin 6) :
    ‖(A * B) l m‖ ≤ 6 * (M * b) := by
  rw [Matrix.mul_apply]
  calc ‖∑ c : Fin 6, A l c * B c m‖ ≤ ∑ c : Fin 6, ‖A l c * B c m‖ := norm_sum_le _ _
    _ ≤ ∑ _c : Fin 6, M * b := Finset.sum_le_sum fun c _ => by
        rw [norm_mul]
        exact mul_le_mul (hA l c) (hB c m) (norm_nonneg _) hM
    _ = 6 * (M * b) := by simp

theorem S_holo_linear_ode_star_v1.int_bound (X : ℝ) (n : ℕ) :
    ∫ s in (0 : ℝ)..1, X ^ (n + 1) / ((n + 1)! : ℝ) * (((n + 1 : ℕ) : ℝ) * s ^ (n + 1 - 1)) =
      X ^ (n + 1) / ((n + 1)! : ℝ) := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => X ^ (n + 1) / ((n + 1)! : ℝ) *
      x ^ (n + 1)) (X ^ (n + 1) / ((n + 1)! : ℝ) * (((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1))) x :=
    fun x _ => (hasDerivAt_pow (n + 1) x).const_mul _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_const.mul (continuous_const.mul (continuous_pow _))).continuousOn.intervalIntegrable)]
  simp

theorem S_holo_linear_ode_star_v1.bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E × ℂ → Matrix (Fin 6) (Fin 6) ℂ) (S : Set (E × ℂ)) (M : ℝ) (hM : 0 ≤ M)
    (hS : ∀ p ∈ S, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ S)
    (hA : ∀ p ∈ S, ∀ a c, ‖A p a c‖ ≤ M) :
    ∀ n : ℕ, ∀ p ∈ S, ∀ l m,
      ‖S_holo_linear_ode_star_v1.pic A n p l m‖ ≤ (6 * M * ‖p.2‖) ^ n / (n ! : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro p _ l m
    show ‖(1 : Matrix (Fin 6) (Fin 6) ℂ) l m‖ ≤ _
    rw [Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    intro p hp l m
    rw [S_holo_linear_ode_star_v1.pic_succ]
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖p.2 * (-((A (p.1, (s : ℂ) * p.2) *
          S_holo_linear_ode_star_v1.pic A n (p.1, (s : ℂ) * p.2)) l m))‖ ≤
        (6 * M * ‖p.2‖) ^ (n + 1) / ((n + 1)! : ℝ) * (((n + 1 : ℕ) : ℝ) * s ^ (n + 1 - 1)) := by
      intro s hs
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      have hq := hS p hp s hsI
      have hn2 : ‖(s : ℂ) * p.2‖ = s * ‖p.2‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      have h1 := S_holo_linear_ode_star_v1.mul_entry_bound _ _ M _ hM (hA _ hq)
        (fun c d => ih _ hq c d) l m
      rw [hn2] at h1
      rw [norm_mul, norm_neg, Nat.add_sub_cancel]
      calc ‖p.2‖ * ‖(A (p.1, (s : ℂ) * p.2) *
            S_holo_linear_ode_star_v1.pic A n (p.1, (s : ℂ) * p.2)) l m‖
          ≤ ‖p.2‖ * (6 * (M * ((6 * M * (s * ‖p.2‖)) ^ n / (n ! : ℝ)))) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = (6 * M * ‖p.2‖) ^ (n + 1) / ((n + 1)! : ℝ) * (((n + 1 : ℕ) : ℝ) * s ^ n) := by
            rw [Nat.factorial_succ]
            push_cast
            field_simp
            ring
    calc ‖∫ s in (0 : ℝ)..1, p.2 * (-((A (p.1, (s : ℂ) * p.2) *
          S_holo_linear_ode_star_v1.pic A n (p.1, (s : ℂ) * p.2)) l m))‖
        ≤ ∫ s in (0 : ℝ)..1, (6 * M * ‖p.2‖) ^ (n + 1) / ((n + 1)! : ℝ) *
            (((n + 1 : ℕ) : ℝ) * s ^ (n + 1 - 1)) :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall fun s hs => hpt s hs)
            ((continuous_const.mul (continuous_const.mul
              (continuous_pow _))).continuousOn.intervalIntegrable)
      _ = (6 * M * ‖p.2‖) ^ (n + 1) / ((n + 1)! : ℝ) :=
          S_holo_linear_ode_star_v1.int_bound _ n

theorem S_holo_linear_ode_star_v1 (hP : T_holo_star_primitive)
    (hSD : T_holo_series_differentiable) (hSF : T_holo_series_fderiv) :
    T_holo_linear_ode_star := by
  unfold T_holo_linear_ode_star
  intro E _ _ _ Ω A hΩ hstar hAd
  have hP' := hP
  unfold T_holo_star_primitive at hP'
  have hSD' := hSD
  unfold T_holo_series_differentiable at hSD'
  have hSF' := hSF
  unfold T_holo_series_fderiv at hSF'
  -- the iterates: holomorphy and derivative in time
  have hit : ∀ n : ℕ, (∀ l m, DifferentiableOn ℂ
      (fun p => S_holo_linear_ode_star_v1.pic A n p l m) Ω) ∧
      ∀ l m, ∀ p ∈ Ω, HasDerivAt (fun τ : ℂ => S_holo_linear_ode_star_v1.pic A (n + 1) (p.1, τ) l m)
        (-((A p * S_holo_linear_ode_star_v1.pic A n p) l m)) p.2 := by
    intro n
    induction n with
    | zero =>
      have h0 : ∀ l m, DifferentiableOn ℂ
          (fun p => S_holo_linear_ode_star_v1.pic A 0 p l m) Ω := fun l m =>
        differentiableOn_const _
      refine ⟨h0, fun l m p hp => ?_⟩
      have hf := S_holo_linear_ode_star_v1.mul_entry_diffOn hAd h0 l m
      exact (hP' E Ω (fun p => -((A p * S_holo_linear_ode_star_v1.pic A 0 p) l m)) hΩ hstar
        hf.neg).2 p hp
    | succ n ih =>
      have hd : ∀ l m, DifferentiableOn ℂ
          (fun p => S_holo_linear_ode_star_v1.pic A (n + 1) p l m) Ω := fun l m =>
        (hP' E Ω (fun p => -((A p * S_holo_linear_ode_star_v1.pic A n p) l m)) hΩ hstar
          (S_holo_linear_ode_star_v1.mul_entry_diffOn hAd ih.1 l m).neg).1
      refine ⟨hd, fun l m p hp => ?_⟩
      exact (hP' E Ω (fun p => -((A p * S_holo_linear_ode_star_v1.pic A (n + 1) p) l m)) hΩ hstar
        (S_holo_linear_ode_star_v1.mul_entry_diffOn hAd hd l m).neg).2 p hp
  -- local summable bounds
  have hloc : ∀ x ∈ Ω, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ Ω ∧ ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n l m, ∀ y ∈ Metric.ball x ε, ‖S_holo_linear_ode_star_v1.pic A n y l m‖ ≤ u n := by
    intro x hx
    have : ProperSpace E := FiniteDimensional.proper ℂ E
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    set S : Set (E × ℂ) := (fun z : (E × ℂ) × ℝ => (z.1.1, (z.2 : ℂ) * z.1.2)) ''
      (Metric.closedBall x (ε / 2) ×ˢ Set.Icc (0 : ℝ) 1)
    have hcb : Metric.closedBall x (ε / 2) ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
    have hScpt : IsCompact S := ((isCompact_closedBall x (ε / 2)).prod isCompact_Icc).image
      ((continuous_fst.comp continuous_fst).prodMk
        ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_snd.comp continuous_fst)))
    have hSΩ : S ⊆ Ω := by
      rintro _ ⟨z, hz, rfl⟩
      exact hstar z.1 (hcb hz.1) z.2 hz.2
    have hSstar : ∀ p ∈ S, ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 → (p.1, (σ : ℂ) * p.2) ∈ S := by
      rintro _ ⟨z, hz, rfl⟩ σ hσ
      refine ⟨(z.1, σ * z.2), ⟨hz.1, ⟨mul_nonneg hσ.1 hz.2.1, ?_⟩⟩, ?_⟩
      · calc σ * z.2 ≤ 1 * 1 := mul_le_mul hσ.2 hz.2.2 hz.2.1 zero_le_one
          _ = 1 := one_mul 1
      · exact Prod.ext rfl (by simp only [Complex.ofReal_mul]; ring)
    have hb : ∀ a c, ∃ C : ℝ, ∀ y ∈ S, ‖A y a c‖ ≤ C := fun a c =>
      hScpt.exists_bound_of_continuousOn ((hAd a c).continuousOn.mono hSΩ)
    choose Cf hCf using hb
    set M : ℝ := ∑ a : Fin 6, ∑ c : Fin 6, |Cf a c|
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => abs_nonneg _
    have hAM : ∀ y ∈ S, ∀ a c, ‖A y a c‖ ≤ M := by
      intro y hy a c
      calc ‖A y a c‖ ≤ Cf a c := hCf a c y hy
        _ ≤ |Cf a c| := le_abs_self _
        _ ≤ ∑ c' : Fin 6, |Cf a c'| :=
          Finset.single_le_sum (f := fun c' => |Cf a c'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ c)
        _ ≤ M := Finset.single_le_sum (f := fun a' => ∑ c' : Fin 6, |Cf a' c'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have hbd := S_holo_linear_ode_star_v1.bound A S M hM0 hSstar hAM
    refine ⟨ε / 2, half_pos hε, (Metric.ball_subset_ball (half_le_self hε.le)).trans hball,
      fun n => (6 * M * (‖x‖ + ε / 2)) ^ n / (n ! : ℝ),
      Real.summable_pow_div_factorial _, ?_⟩
    intro n l m y hy
    have hyS : y ∈ S := ⟨(y, 1), ⟨Metric.ball_subset_closedBall hy, ⟨zero_le_one, le_rfl⟩⟩,
      by simp⟩
    have hy2 : ‖y.2‖ ≤ ‖x‖ + ε / 2 := by
      have h1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
        calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
      have h2 : ‖y - x‖ < ε / 2 := by rw [← dist_eq_norm]; exact hy
      linarith [norm_snd_le y]
    calc ‖S_holo_linear_ode_star_v1.pic A n y l m‖ ≤ (6 * M * ‖y.2‖) ^ n / (n ! : ℝ) :=
          hbd n y hyS l m
      _ ≤ (6 * M * (‖x‖ + ε / 2)) ^ n / (n ! : ℝ) := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) hM0) (norm_nonneg _))
          exact mul_le_mul_of_nonneg_left hy2 (mul_nonneg (by norm_num) hM0)
  -- the solution
  let Y : E × ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun p =>
    Matrix.of fun l m => ∑' n, S_holo_linear_ode_star_v1.pic A n p l m
  have hser : ∀ l m, (∀ x ∈ Ω, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ Ω ∧ ∃ u : ℕ → ℝ,
      Summable u ∧ ∀ n, ∀ y ∈ Metric.ball x ε,
        ‖S_holo_linear_ode_star_v1.pic A n y l m‖ ≤ u n) := by
    intro l m x hx
    obtain ⟨ε, hε, hb, u, hu, hbd⟩ := hloc x hx
    exact ⟨ε, hε, hb, u, hu, fun n y hy => hbd n l m y hy⟩
  have hYd : ∀ l m, DifferentiableOn ℂ (fun p => Y p l m) Ω ∧
      ∀ y ∈ Ω, HasSum (fun n => S_holo_linear_ode_star_v1.pic A n y l m) (Y y l m) := fun l m =>
    hSD' (E × ℂ) ℕ Ω (fun n p => S_holo_linear_ode_star_v1.pic A n p l m) hΩ
      (fun n => (hit n).1 l m) (hser l m)
  refine ⟨Y, fun l m => (hYd l m).1, ?_, ?_⟩
  · intro p _
    refine Matrix.ext fun l m => ?_
    show ∑' n, S_holo_linear_ode_star_v1.pic A n (p.1, 0) l m = (1 : Matrix (Fin 6) (Fin 6) ℂ) l m
    rw [tsum_eq_single 0]
    · rfl
    · intro n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [S_holo_linear_ode_star_v1.pic_succ]
      simp
  · intro p hp u
    have hline : HasDerivAt (fun τ : ℂ => (p.1, τ)) ((0 : E), (1 : ℂ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hentry : ∀ l m, HasDerivAt (fun τ : ℂ => Y (p.1, τ) l m)
        (-((A p * Y p) l m)) p.2 := by
      intro l m
      have hYdp := ((hYd l m).1 p hp).differentiableAt (hΩ.mem_nhds hp)
      have h1 := hYdp.hasFDerivAt.comp_hasDerivAt_of_eq p.2 hline rfl
      have hF := (hSF' (E × ℂ) ℕ Ω (fun n p => S_holo_linear_ode_star_v1.pic A n p l m) hΩ
        (fun n => (hit n).1 l m) (hser l m)).1 p hp ((0 : E), (1 : ℂ))
      have hd0 : fderiv ℂ (fun p => S_holo_linear_ode_star_v1.pic A 0 p l m) p
          ((0 : E), (1 : ℂ)) = 0 := by
        show fderiv ℂ (fun _ : E × ℂ => (1 : Matrix (Fin 6) (Fin 6) ℂ) l m) p _ = 0
        rw [fderiv_const_apply]
        rfl
      have hds : ∀ k : ℕ, fderiv ℂ (fun p => S_holo_linear_ode_star_v1.pic A (k + 1) p l m) p
          ((0 : E), (1 : ℂ)) = -((A p * S_holo_linear_ode_star_v1.pic A k p) l m) := by
        intro k
        have hk := (((hit (k + 1)).1 l m p hp).differentiableAt
          (hΩ.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt_of_eq p.2 hline rfl
        exact hk.unique ((hit k).2 l m p hp)
      have hs1 : Summable fun n : ℕ =>
          -((A p * S_holo_linear_ode_star_v1.pic A n p) l m) := by
        simp only [Matrix.mul_apply]
        exact (summable_sum fun c _ =>
          (((hYd c m).2 p hp).summable.mul_left (A p l c))).neg
      have hsd : Summable fun n : ℕ =>
          fderiv ℂ (fun p => S_holo_linear_ode_star_v1.pic A n p l m) p ((0 : E), (1 : ℂ)) :=
        (summable_nat_add_iff 1).mp (by simp only [hds]; exact hs1)
      have hval : ∑' n, fderiv ℂ (fun p => S_holo_linear_ode_star_v1.pic A n p l m) p
          ((0 : E), (1 : ℂ)) = -((A p * Y p) l m) := by
        rw [hsd.tsum_eq_zero_add, hd0, zero_add]
        simp only [hds]
        rw [tsum_neg]
        congr 1
        simp only [Matrix.mul_apply, Matrix.of_apply, Y]
        rw [Summable.tsum_finsetSum fun c _ =>
          (((hYd c m).2 p hp).summable.mul_left (A p l c))]
        exact Finset.sum_congr rfl fun c _ =>
          (((hYd c m).2 p hp).summable.tsum_mul_left (A p l c))
      have hYeq : (fun p => Y p l m) =
          fun z => ∑' i, S_holo_linear_ode_star_v1.pic A i z l m := rfl
      rw [hYeq, hF, hval] at h1
      exact h1
    rw [hasDerivAt_pi]
    intro l
    refine (HasDerivAt.fun_sum (u := Finset.univ)
      fun m _ => (hentry l m).mul_const (u m)).congr_deriv ?_
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

end ProjectiveTwistorEinsteinGerms.Cards
