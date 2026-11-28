module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_wave_term_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_c_1_iterate_bounds
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_c_1_wave_term_bounds_v1.fact (m : ℕ) : (m : ℝ) ^ m ≤ 4 ^ m * (m.factorial : ℝ) := by
  have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    rwa [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] at h
  have h3 : Real.exp m = Real.exp (1 / 2) ^ (2 * m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h4 : Real.exp (1 / 2) ^ (2 * m) ≤ 4 ^ m := by
    calc Real.exp (1 / 2) ^ (2 * m) ≤ 2 ^ (2 * m) := pow_le_pow_left₀ (Real.exp_pos _).le h2 _
      _ = 4 ^ m := by rw [pow_mul]; norm_num
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf] at h1
  calc (m : ℝ) ^ m ≤ Real.exp m * m.factorial := h1
    _ ≤ 4 ^ m * m.factorial := mul_le_mul_of_nonneg_right (by rw [h3]; exact h4) hf.le

theorem S_c_1_wave_term_bounds_v1.pow2 (j : ℕ) :
    (2 * ((j : ℝ) + 1)) ^ (2 * j) ≤ 64 ^ j * ((2 * j).factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp
  · have h1 : 2 * ((j : ℝ) + 1) ≤ 2 * ((2 * j : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      push_cast
      linarith
    calc (2 * ((j : ℝ) + 1)) ^ (2 * j) ≤ (2 * ((2 * j : ℕ) : ℝ)) ^ (2 * j) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = 2 ^ (2 * j) * ((2 * j : ℕ) : ℝ) ^ (2 * j) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * j) * (4 ^ (2 * j) * ((2 * j).factorial : ℝ)) := by
          gcongr
          exact S_c_1_wave_term_bounds_v1.fact (2 * j)
      _ = 64 ^ j * ((2 * j).factorial : ℝ) := by
          rw [pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
          norm_num

theorem S_c_1_wave_term_bounds_v1.pow1 (l : ℕ) :
    (2 * ((l : ℝ) + 1)) ^ l ≤ 16 ^ l * (l.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    simp
  · have h1 : 2 * ((l : ℝ) + 1) ≤ 4 * (l : ℝ) := by
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    calc (2 * ((l : ℝ) + 1)) ^ l ≤ (4 * (l : ℝ)) ^ l := pow_le_pow_left₀ (by positivity) h1 _
      _ = 4 ^ l * (l : ℝ) ^ l := mul_pow _ _ _
      _ ≤ 4 ^ l * (4 ^ l * (l.factorial : ℝ)) := by
          gcongr
          exact S_c_1_wave_term_bounds_v1.fact l
      _ = 16 ^ l * (l.factorial : ℝ) := by
          rw [← mul_assoc, ← mul_pow]
          norm_num

theorem S_c_1_wave_term_bounds_v1.cancel12 (δ : ℝ) (hδ : δ ≠ 0) (j : ℕ) :
    δ ^ (2 * j) * (12 / δ ^ 2) ^ j = 12 ^ j := by
  rw [div_pow, ← pow_mul, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero _ hδ)]

theorem S_c_1_wave_term_bounds_v1.P_norm (y : C1Pt) : ‖c1AtTime 0 y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun j => ?_
  by_cases hj : j = 0
  · subst hj
    simp [c1AtTime]
  · simp only [c1AtTime, Function.update_of_ne hj]
    exact norm_le_pi_norm y j

theorem S_c_1_wave_term_bounds_v1.P_sub (w z : C1Pt) :
    c1AtTime 0 w - c1AtTime 0 z = c1AtTime 0 (w - z) := by
  funext j
  by_cases hj : j = 0
  · subst hj
    simp [c1AtTime]
  · simp [c1AtTime, hj]

theorem S_c_1_wave_term_bounds_v1.P_idem (x : C1Pt) :
    c1AtTime 0 (c1AtTime 0 x) = c1AtTime 0 x := by
  simp [c1AtTime]

theorem S_c_1_wave_term_bounds_v1.P_diff (y : C1Pt) : DifferentiableAt ℂ (c1AtTime 0) y := by
  have h : (c1AtTime 0 : C1Pt → C1Pt) = fun z => z + (0 - z 0) • (Pi.single 0 1 : C1Pt) := by
    funext z j
    by_cases hj : j = 0
    · subst hj
      simp [c1AtTime]
    · simp [c1AtTime, hj]
  rw [h]
  exact differentiableAt_fun_id.fun_add
    (((differentiableAt_const (0 : ℂ)).fun_sub (differentiableAt_apply (𝕜 := ℂ) 0 y)).smul_const _)

/-- `δ = r / (2 (n + 1))` satisfies `2 (n + 1) δ = r` and `n δ < r`. -/
theorem S_c_1_wave_term_bounds_v1.step (n : ℕ) (r : ℝ) (hr : 0 < r) :
    0 < r / (2 * ((n : ℝ) + 1)) ∧ 2 * ((n : ℝ) + 1) * (r / (2 * ((n : ℝ) + 1))) = r ∧
      (n : ℝ) * (r / (2 * ((n : ℝ) + 1))) < r := by
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hδ : 0 < r / (2 * ((n : ℝ) + 1)) := div_pos hr hn
  have he : 2 * ((n : ℝ) + 1) * (r / (2 * ((n : ℝ) + 1))) = r := mul_div_cancel₀ _ hn.ne'
  refine ⟨hδ, he, ?_⟩
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hδ.le]

theorem S_c_1_wave_term_bounds_v1.dataPart (hbd : ∀ (g : C1Pt → ℂ) (y : C1Pt) (ρ δ N : ℝ)
      (n : ℕ), 0 < δ → (n : ℝ) * δ < ρ → DifferentiableOn ℂ g (Metric.ball y ρ) →
      (∀ z ∈ Metric.ball y ρ, ‖g z‖ ≤ N) →
        (∀ a : Fin 4, ‖(c1D a)^[n] g y‖ ≤ N / δ ^ n) ∧
        (∀ ε : ℂ, ‖ε‖ ≤ 1 → ‖(c1WaveStep ε)^[n] g y‖ ≤ N * (12 / δ ^ 2) ^ n) ∧
        ‖c1LapTan^[n] g y‖ ≤ N * (8 / δ ^ 2) ^ n)
    (ε : ℂ) (hε : ‖ε‖ ≤ 1) (R N : ℝ) (g : C1Pt → ℂ) (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (c1Polydisc R)) (hN : ∀ x ∈ c1Polydisc R, ‖g x‖ ≤ N)
    (hN0 : 0 ≤ N) (j : ℕ) (z : C1Pt) (hz : ‖z‖ < R / 256) (t : ℝ) (ht0 : 0 ≤ t)
    (htR : t < R / 256) :
    t ^ (2 * j) * ‖(c1WaveStep ε)^[j] g z‖ ≤ N * ((2 * j).factorial : ℝ) * (1 / 16) ^ j := by
  have hball : Metric.ball z (R / 2) ⊆ c1Polydisc R := by
    show Metric.ball z (R / 2) ⊆ Metric.ball 0 R
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    linarith
  obtain ⟨δ, hδ, hδe, hjδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * ((j : ℝ) + 1) * δ = R / 2 ∧
      (j : ℝ) * δ < R / 2 := ⟨_, S_c_1_wave_term_bounds_v1.step j (R / 2) (by linarith)⟩
  have hW := (hbd g z (R / 2) δ N j hδ hjδ (hg.mono hball) fun w hw => hN w (hball hw)).2.1 ε hε
  have hV0 := norm_nonneg ((c1WaveStep ε)^[j] g z)
  have hκ : 128 * t ≤ 2 * ((j : ℝ) + 1) * δ := by rw [hδe]; linarith
  have hA : 0 ≤ 2 * ((j : ℝ) + 1) * δ := (mul_pos (by positivity) hδ).le
  have hY : 0 ≤ N * ((2 * j).factorial : ℝ) := mul_nonneg hN0 (Nat.cast_nonneg _)
  have hmain : (16384 : ℝ) ^ j * (t ^ (2 * j) * ‖(c1WaveStep ε)^[j] g z‖) ≤
      768 ^ j * (N * ((2 * j).factorial : ℝ)) := by
    calc (16384 : ℝ) ^ j * (t ^ (2 * j) * ‖(c1WaveStep ε)^[j] g z‖)
        = (128 * t) ^ (2 * j) * ‖(c1WaveStep ε)^[j] g z‖ := by
          rw [show (16384 : ℝ) = 128 ^ 2 by norm_num, ← pow_mul]
          ring
      _ ≤ (2 * ((j : ℝ) + 1) * δ) ^ (2 * j) * ‖(c1WaveStep ε)^[j] g z‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hκ _) hV0
      _ ≤ (2 * ((j : ℝ) + 1) * δ) ^ (2 * j) * (N * (12 / δ ^ 2) ^ j) :=
          mul_le_mul_of_nonneg_left hW (pow_nonneg hA _)
      _ = (2 * ((j : ℝ) + 1)) ^ (2 * j) * N * (δ ^ (2 * j) * (12 / δ ^ 2) ^ j) := by
          rw [mul_pow (2 * ((j : ℝ) + 1)) δ (2 * j)]
          ring
      _ = (2 * ((j : ℝ) + 1)) ^ (2 * j) * (N * 12 ^ j) := by
          rw [S_c_1_wave_term_bounds_v1.cancel12 δ hδ.ne' j]
          ring
      _ ≤ (64 ^ j * ((2 * j).factorial : ℝ)) * (N * 12 ^ j) :=
          mul_le_mul_of_nonneg_right (S_c_1_wave_term_bounds_v1.pow2 j)
            (mul_nonneg hN0 (by positivity))
      _ = 768 ^ j * (N * ((2 * j).factorial : ℝ)) := by
          rw [show (768 : ℝ) = 64 * 12 by norm_num, mul_pow]
          ring
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 16384 ^ j)
  calc (16384 : ℝ) ^ j * (t ^ (2 * j) * ‖(c1WaveStep ε)^[j] g z‖)
      ≤ 768 ^ j * (N * ((2 * j).factorial : ℝ)) := hmain
    _ ≤ 1024 ^ j * (N * ((2 * j).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) j) hY
    _ = 16384 ^ j * (N * ((2 * j).factorial : ℝ) * (1 / 16) ^ j) := by
        rw [show (1024 : ℝ) = 16384 * (1 / 16) by norm_num, mul_pow]
        ring

theorem S_c_1_wave_term_bounds_v1.final (l j : ℕ) (t V N : ℝ) (hY : 0 ≤ N * (l.factorial : ℝ) *
      ((2 * j).factorial : ℝ))
    (hmain : (64 : ℝ) ^ l * 4096 ^ j * (t ^ (l + 2 * j) * V) ≤
      16 ^ l * 768 ^ j * (N * (l.factorial : ℝ) * ((2 * j).factorial : ℝ))) :
    t ^ (l + 2 * j) * V ≤
      N * (l.factorial : ℝ) * ((2 * j).factorial : ℝ) * (1 / 4) ^ l * (1 / 4) ^ j := by
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 64 ^ l * 4096 ^ j)
  calc (64 : ℝ) ^ l * 4096 ^ j * (t ^ (l + 2 * j) * V)
      ≤ 16 ^ l * 768 ^ j * (N * (l.factorial : ℝ) * ((2 * j).factorial : ℝ)) := hmain
    _ ≤ 16 ^ l * 1024 ^ j * (N * (l.factorial : ℝ) * ((2 * j).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity)) hY
    _ = 64 ^ l * 4096 ^ j * (N * (l.factorial : ℝ) * ((2 * j).factorial : ℝ) *
          (1 / 4) ^ l * (1 / 4) ^ j) := by
        rw [show (16 : ℝ) = 64 * (1 / 4) by norm_num,
          show (1024 : ℝ) = 4096 * (1 / 4) by norm_num, mul_pow, mul_pow]
        ring

theorem S_c_1_wave_term_bounds_v1.srcPart (hhol : ∀ (U : Set C1Pt) (g : C1Pt → ℂ), IsOpen U →
      DifferentiableOn ℂ g U → ∀ n : ℕ,
        (∀ a : Fin 4, DifferentiableOn ℂ ((c1D a)^[n] g) U) ∧
        (∀ ε : ℂ, DifferentiableOn ℂ ((c1WaveStep ε)^[n] g) U) ∧
        DifferentiableOn ℂ (c1LapTan^[n] g) U)
    (hbd : ∀ (g : C1Pt → ℂ) (y : C1Pt) (ρ δ N : ℝ)
      (n : ℕ), 0 < δ → (n : ℝ) * δ < ρ → DifferentiableOn ℂ g (Metric.ball y ρ) →
      (∀ z ∈ Metric.ball y ρ, ‖g z‖ ≤ N) →
        (∀ a : Fin 4, ‖(c1D a)^[n] g y‖ ≤ N / δ ^ n) ∧
        (∀ ε : ℂ, ‖ε‖ ≤ 1 → ‖(c1WaveStep ε)^[n] g y‖ ≤ N * (12 / δ ^ 2) ^ n) ∧
        ‖c1LapTan^[n] g y‖ ≤ N * (8 / δ ^ 2) ^ n)
    (ε : ℂ) (hε : ‖ε‖ ≤ 1) (R N : ℝ) (g : C1Pt → ℂ) (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (c1Polydisc R)) (hN : ∀ x ∈ c1Polydisc R, ‖g x‖ ≤ N)
    (hN0 : 0 ≤ N) (j l : ℕ) (z : C1Pt) (hz : ‖z‖ < R / 256) (hzz : c1AtTime 0 z = z) (t : ℝ)
    (ht0 : 0 ≤ t) (htR : t < R / 256) :
    t ^ (l + 2 * j) * ‖(c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] g)) z‖ ≤
      N * (l.factorial : ℝ) * ((2 * j).factorial : ℝ) * (1 / 4) ^ l * (1 / 4) ^ j := by
  have hballS : ∀ w ∈ Metric.ball z (R / 4), Metric.ball w (R / 4) ⊆ c1Polydisc R := by
    intro w hw
    show Metric.ball w (R / 4) ⊆ Metric.ball 0 R
    apply Metric.ball_subset_ball'
    have h1 := dist_triangle w z 0
    have h2 : dist w z < R / 4 := hw
    have h3 : dist z 0 = ‖z‖ := dist_zero_right z
    linarith
  have hzR : Metric.ball z (R / 4) ⊆ c1Polydisc R :=
    hballS z (Metric.mem_ball_self (by linarith))
  have hPball : ∀ w ∈ Metric.ball z (R / 4), c1AtTime 0 w ∈ Metric.ball z (R / 4) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    calc ‖c1AtTime 0 w - z‖ = ‖c1AtTime 0 (w - z)‖ := by
          rw [← S_c_1_wave_term_bounds_v1.P_sub, hzz]
      _ ≤ ‖w - z‖ := S_c_1_wave_term_bounds_v1.P_norm _
      _ < R / 4 := hw
  obtain ⟨δ1, hδ1, hδ1e, hlδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * ((l : ℝ) + 1) * δ = R / 4 ∧
      (l : ℝ) * δ < R / 4 := ⟨_, S_c_1_wave_term_bounds_v1.step l (R / 4) (by linarith)⟩
  obtain ⟨δ2, hδ2, hδ2e, hjδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * ((j : ℝ) + 1) * δ = R / 4 ∧
      (j : ℝ) * δ < R / 4 := ⟨_, S_c_1_wave_term_bounds_v1.step j (R / 4) (by linarith)⟩
  have hD : DifferentiableOn ℂ ((c1D 0)^[l] g) (c1Polydisc R) :=
    (hhol _ g Metric.isOpen_ball hg l).1 0
  have hHb : ∀ w ∈ Metric.ball z (R / 4), ‖c1Slice ((c1D 0)^[l] g) w‖ ≤ N / δ1 ^ l :=
    fun w hw => (hbd g (c1AtTime 0 w) (R / 4) δ1 N l hδ1 hlδ1
      (hg.mono (hballS _ (hPball w hw))) fun v hv => hN v (hballS _ (hPball w hw) hv)).1 0
  have hHd : DifferentiableOn ℂ (c1Slice ((c1D 0)^[l] g)) (Metric.ball z (R / 4)) := by
    intro w hw
    exact ((hD.differentiableAt (Metric.isOpen_ball.mem_nhds (hzR (hPball w hw)))).comp w
      (S_c_1_wave_term_bounds_v1.P_diff w)).differentiableWithinAt
  have hW := (hbd _ z (R / 4) δ2 (N / δ1 ^ l) j hδ2 hjδ2 hHd hHb).2.1 ε hε
  have hV0 := norm_nonneg ((c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] g)) z)
  have hκ1 : 64 * t ≤ 2 * ((l : ℝ) + 1) * δ1 := by rw [hδ1e]; linarith
  have hκ2 : 64 * t ≤ 2 * ((j : ℝ) + 1) * δ2 := by rw [hδ2e]; linarith
  have hA1 : 0 ≤ 2 * ((l : ℝ) + 1) * δ1 := (mul_pos (by positivity) hδ1).le
  have hA2 : 0 ≤ 2 * ((j : ℝ) + 1) * δ2 := (mul_pos (by positivity) hδ2).le
  have hY : 0 ≤ N * (l.factorial : ℝ) * ((2 * j).factorial : ℝ) :=
    mul_nonneg (mul_nonneg hN0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine S_c_1_wave_term_bounds_v1.final l j t _ N hY ?_
  calc (64 : ℝ) ^ l * 4096 ^ j *
        (t ^ (l + 2 * j) * ‖(c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] g)) z‖)
      = (64 * t) ^ l * ((64 * t) ^ (2 * j) *
          ‖(c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] g)) z‖) := by
        rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, ← pow_mul]
        ring
    _ ≤ (2 * ((l : ℝ) + 1) * δ1) ^ l * ((2 * ((j : ℝ) + 1) * δ2) ^ (2 * j) *
          ‖(c1WaveStep ε)^[j] (c1Slice ((c1D 0)^[l] g)) z‖) :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) hκ1 _)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hκ2 _) hV0)
          (mul_nonneg (pow_nonneg (by linarith) _) hV0) (pow_nonneg hA1 _)
    _ ≤ (2 * ((l : ℝ) + 1) * δ1) ^ l * ((2 * ((j : ℝ) + 1) * δ2) ^ (2 * j) *
          (N / δ1 ^ l * (12 / δ2 ^ 2) ^ j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (pow_nonneg hA2 _))
          (pow_nonneg hA1 _)
    _ = (2 * ((l : ℝ) + 1)) ^ l * (2 * ((j : ℝ) + 1)) ^ (2 * j) *
          ((δ1 ^ l * (N / δ1 ^ l)) * (δ2 ^ (2 * j) * (12 / δ2 ^ 2) ^ j)) := by
        rw [mul_pow (2 * ((l : ℝ) + 1)) δ1 l, mul_pow (2 * ((j : ℝ) + 1)) δ2 (2 * j)]
        ring
    _ = (2 * ((l : ℝ) + 1)) ^ l * (2 * ((j : ℝ) + 1)) ^ (2 * j) * (N * 12 ^ j) := by
        rw [mul_div_cancel₀ N (pow_ne_zero l hδ1.ne'),
          S_c_1_wave_term_bounds_v1.cancel12 δ2 hδ2.ne' j]
    _ ≤ (16 ^ l * (l.factorial : ℝ)) * (64 ^ j * ((2 * j).factorial : ℝ)) * (N * 12 ^ j) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (S_c_1_wave_term_bounds_v1.pow1 l)
          (S_c_1_wave_term_bounds_v1.pow2 j) (by positivity) (by positivity))
          (mul_nonneg hN0 (by positivity))
    _ = 16 ^ l * 768 ^ j * (N * (l.factorial : ℝ) * ((2 * j).factorial : ℝ)) := by
        rw [show (768 : ℝ) = 64 * 12 by norm_num, mul_pow]
        ring

theorem S_c_1_wave_term_bounds_v1 (h₁ : T_c_1_iterate_bounds) : T_c_1_wave_term_bounds := by
  have hib := h₁
  unfold T_c_1_iterate_bounds at hib
  obtain ⟨hhol, hbd⟩ := hib
  unfold T_c_1_wave_term_bounds
  intro ε hε R N g hR hg hN j l x hx
  have hx' : ‖x‖ < R / 256 := mem_ball_zero_iff.mp hx
  have hz' : ‖c1AtTime 0 x‖ < R / 256 := (S_c_1_wave_term_bounds_v1.P_norm x).trans_lt hx'
  have htR : ‖x 0‖ < R / 256 := (norm_le_pi_norm x 0).trans_lt hx'
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (Metric.mem_ball_self hR))
  exact ⟨S_c_1_wave_term_bounds_v1.dataPart hbd ε hε R N g hR hg hN hN0 j _ hz' _
      (norm_nonneg _) htR,
    S_c_1_wave_term_bounds_v1.srcPart hhol hbd ε hε R N g hR hg hN hN0 j l _ hz'
      (S_c_1_wave_term_bounds_v1.P_idem x) _ (norm_nonneg _) htR⟩

end ProjectiveTwistorEinsteinGerms.Cards
