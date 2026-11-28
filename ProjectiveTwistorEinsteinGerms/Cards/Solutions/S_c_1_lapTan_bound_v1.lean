module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_lapTan_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_partial_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_fderiv_cauchy_bound
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_lapTan_bound_v1.lap_diff (hpc : T_c_1_partial_calculus) (U : Set C1Pt)
    (k : C1Pt → ℂ) (hU : IsOpen U) (hk : DifferentiableOn ℂ k U) :
    DifferentiableOn ℂ (c1LapTan k) U := by
  have hp := hpc
  unfold T_c_1_partial_calculus at hp
  have hd := hp U k hU hk
  exact ((hp U (c1D 2 k) hU (hd.1 2)).1 2).fun_add ((hp U (c1D 3 k) hU (hd.1 3)).1 3)

theorem S_c_1_lapTan_bound_v1.single (a : Fin 4) : ‖(Pi.single a (1 : ℂ) : C1Pt)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases hi : i = a
  · subst hi
    simp
  · rw [Pi.single_eq_of_ne hi]
    simp

/-- One Cauchy step: `‖Δ' h (w)‖ ≤ N (2 / δ²)` from `‖h‖ ≤ N` on the ball of radius `2δ`. -/
theorem S_c_1_lapTan_bound_v1.step (hpc : T_c_1_partial_calculus)
    (hc : T_holo_fderiv_cauchy_bound) (h : C1Pt → ℂ) (w : C1Pt) (δ N : ℝ) (hδ : 0 < δ)
    (hh : DifferentiableOn ℂ h (Metric.ball w (2 * δ)))
    (hN : ∀ v ∈ Metric.ball w (2 * δ), ‖h v‖ ≤ N) :
    ‖c1LapTan h w‖ ≤ N * (2 / δ ^ 2) := by
  have hp := hpc
  unfold T_c_1_partial_calculus at hp
  have hcb := hc
  unfold T_holo_fderiv_cauchy_bound at hcb
  have hD : ∀ a : Fin 4, ∀ v ∈ Metric.ball w δ, ‖c1D a h v‖ ≤ N / δ := by
    intro a v hv
    have hsub : Metric.ball v δ ⊆ Metric.ball w (2 * δ) := by
      apply Metric.ball_subset_ball'
      have := Metric.mem_ball.1 hv
      linarith
    have hf := hcb C1Pt h v δ N hδ (hh.mono hsub) (fun u hu => hN u (hsub hu))
    calc ‖c1D a h v‖ = ‖fderiv ℂ h v (Pi.single a 1)‖ := rfl
      _ ≤ ‖fderiv ℂ h v‖ * ‖(Pi.single a (1 : ℂ) : C1Pt)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ N / δ * 1 := mul_le_mul hf (S_c_1_lapTan_bound_v1.single a) (norm_nonneg _)
          ((norm_nonneg _).trans hf)
      _ = N / δ := mul_one _
  have hDD : ∀ a : Fin 4, ‖c1D a (c1D a h) w‖ ≤ N / δ / δ := by
    intro a
    have hda : DifferentiableOn ℂ (c1D a h) (Metric.ball w (2 * δ)) :=
      (hp _ h Metric.isOpen_ball hh).1 a
    have hf := hcb C1Pt (c1D a h) w δ (N / δ) hδ
      (hda.mono (Metric.ball_subset_ball (by linarith))) (hD a)
    calc ‖c1D a (c1D a h) w‖ = ‖fderiv ℂ (c1D a h) w (Pi.single a 1)‖ := rfl
      _ ≤ ‖fderiv ℂ (c1D a h) w‖ * ‖(Pi.single a (1 : ℂ) : C1Pt)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ N / δ / δ * 1 := mul_le_mul hf (S_c_1_lapTan_bound_v1.single a) (norm_nonneg _)
          ((norm_nonneg _).trans hf)
      _ = N / δ / δ := mul_one _
  calc ‖c1LapTan h w‖ = ‖c1D 2 (c1D 2 h) w + c1D 3 (c1D 3 h) w‖ := rfl
    _ ≤ ‖c1D 2 (c1D 2 h) w‖ + ‖c1D 3 (c1D 3 h) w‖ := norm_add_le _ _
    _ ≤ N / δ / δ + N / δ / δ := add_le_add (hDD 2) (hDD 3)
    _ = N * (2 / δ ^ 2) := by ring

/-- Iterating the Cauchy step `m` times on balls shrinking by `2δ`. -/
theorem S_c_1_lapTan_bound_v1.iter (hpc : T_c_1_partial_calculus)
    (hc : T_holo_fderiv_cauchy_bound) (Ω : Set C1Pt) (hΩ : IsOpen Ω) (δ δ₀ : ℝ)
    (hδ : 0 < δ) :
    ∀ (m : ℕ) (h : C1Pt → ℂ) (N : ℝ) (y : C1Pt), DifferentiableOn ℂ h Ω →
      (∀ w ∈ Metric.ball y (2 * (m : ℝ) * δ + δ₀), w ∈ Ω ∧ ‖h w‖ ≤ N) → 0 < δ₀ →
        ‖(c1LapTan^[m] h) y‖ ≤ N * (2 / δ ^ 2) ^ m := by
  intro m
  induction m with
  | zero =>
    intro h N y _ hb hδ₀
    have h0 := (hb y (Metric.mem_ball_self (by simpa using hδ₀))).2
    simpa using h0
  | succ m ih =>
    intro h N y hh hb hδ₀
    rw [Function.iterate_succ_apply]
    have hLh : DifferentiableOn ℂ (c1LapTan h) Ω :=
      S_c_1_lapTan_bound_v1.lap_diff hpc Ω h hΩ hh
    have key := ih (c1LapTan h) (N * (2 / δ ^ 2)) y hLh (fun w hw => by
      have hw' : dist w y < 2 * (m : ℝ) * δ + δ₀ := Metric.mem_ball.1 hw
      have hsub : Metric.ball w (2 * δ) ⊆
          Metric.ball y (2 * ((m + 1 : ℕ) : ℝ) * δ + δ₀) := by
        apply Metric.ball_subset_ball'
        push_cast
        linarith
      refine ⟨(hb w (hsub (Metric.mem_ball_self (by linarith)))).1, ?_⟩
      exact S_c_1_lapTan_bound_v1.step hpc hc h w δ N hδ
        (hh.mono fun v hv => (hb v (hsub hv)).1) (fun v hv => (hb v (hsub hv)).2)) hδ₀
    calc ‖(c1LapTan^[m] (c1LapTan h)) y‖ ≤ N * (2 / δ ^ 2) * (2 / δ ^ 2) ^ m := key
      _ = N * (2 / δ ^ 2) ^ (m + 1) := by ring

theorem S_c_1_lapTan_bound_v1 (h₁ : T_c_1_partial_calculus) (h₂ : T_holo_fderiv_cauchy_bound) :
    T_c_1_lapTan_bound := by
  unfold T_c_1_lapTan_bound
  intro R N h hh hN
  have hU : IsOpen (c1Polydisc R) := Metric.isOpen_ball
  refine ⟨fun j => ?_, fun j ρ hρR y hy => ?_⟩
  · induction j with
    | zero => exact hh
    | succ j ih =>
      rw [Function.iterate_succ_apply' c1LapTan j h]
      exact S_c_1_lapTan_bound_v1.lap_diff h₁ _ _ hU ih
  · have hy' : ‖y‖ < ρ := mem_ball_zero_iff.mp hy
    have hA0 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    have hr : 0 < R - ρ := by linarith
    have hδ0 : 0 < (R - ρ) / (2 * (j : ℝ) + 1) := div_pos hr hA0
    have hrad : 2 * (j : ℝ) * ((R - ρ) / (2 * (j : ℝ) + 1)) + (R - ρ) / (2 * (j : ℝ) + 1) =
        R - ρ := by
      rw [← add_one_mul]
      exact mul_div_cancel₀ _ hA0.ne'
    have hball : Metric.ball y (2 * (j : ℝ) * ((R - ρ) / (2 * (j : ℝ) + 1)) +
        (R - ρ) / (2 * (j : ℝ) + 1)) ⊆ c1Polydisc R := by
      rw [hrad]
      apply Metric.ball_subset_ball'
      rw [dist_zero_right]
      linarith
    have hkey := S_c_1_lapTan_bound_v1.iter h₁ h₂ (c1Polydisc R) hU _ _ hδ0 j h N y hh
      (fun w hw => ⟨hball hw, hN w (hball hw)⟩) hδ0
    have h2 : 2 / ((R - ρ) / (2 * (j : ℝ) + 1)) ^ 2 =
        2 * (2 * (j : ℝ) + 1) ^ 2 / (R - ρ) ^ 2 := by
      rw [div_pow, div_div_eq_mul_div]
    rw [h2, div_pow, mul_pow, ← pow_mul, ← pow_mul] at hkey
    refine hkey.trans (le_of_eq ?_)
    ring

end ProjectiveTwistorEinsteinGerms.Cards
