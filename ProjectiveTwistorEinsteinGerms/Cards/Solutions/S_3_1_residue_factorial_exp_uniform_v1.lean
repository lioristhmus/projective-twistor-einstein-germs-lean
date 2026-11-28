module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_factorial_exp_uniform
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_component_ev_bounds
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_encoder_formula
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_3_1_residue_factorial_exp_uniform_v1.F1 (N a : ℕ) (ha : a ≤ N) :
    (Nat.factorial N : ℝ) ≤ 2 ^ N * (((Nat.factorial (N - a) * Nat.factorial a : ℕ)) : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial ha
  have hc := Nat.choose_le_two_pow N a
  have hn : Nat.factorial N ≤ 2 ^ N * (Nat.factorial (N - a) * Nat.factorial a) := by
    calc Nat.factorial N = N.choose a * Nat.factorial a * Nat.factorial (N - a) := h.symm
      _ ≤ 2 ^ N * Nat.factorial a * Nat.factorial (N - a) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
      _ = 2 ^ N * (Nat.factorial (N - a) * Nat.factorial a) := by ring
  exact_mod_cast hn

theorem S_3_1_residue_factorial_exp_uniform_v1.F2 (N a : ℕ) (ha : a ≤ N) :
    (((Nat.factorial (N - a) * Nat.factorial a : ℕ)) : ℝ) ≤ (Nat.factorial N : ℝ) := by
  have h : Nat.factorial (N - a) * Nat.factorial a ≤ Nat.factorial N := by
    apply Nat.le_of_dvd (Nat.factorial_pos N)
    rw [Nat.mul_comm]
    exact Nat.factorial_mul_factorial_dvd_factorial ha
  exact_mod_cast h

theorem S_3_1_residue_factorial_exp_uniform_v1.F3 (r : ℕ) :
    (Nat.factorial (r + 4) : ℝ) ≤ (Nat.factorial r : ℝ) * (4 * 2 ^ r) ^ 4 := by
  have h := Nat.factorial_mul_descFactorial (show 4 ≤ r + 4 by omega)
  rw [Nat.add_sub_cancel] at h
  have hd := Nat.descFactorial_le_pow (r + 4) 4
  have h2 : r < 2 ^ r := Nat.lt_pow_self (by norm_num)
  have hr : r + 4 ≤ 4 * 2 ^ r := by omega
  have hn : Nat.factorial (r + 4) ≤ Nat.factorial r * (4 * 2 ^ r) ^ 4 := by
    calc Nat.factorial (r + 4) = Nat.factorial r * (r + 4).descFactorial 4 := h.symm
      _ ≤ Nat.factorial r * (r + 4) ^ 4 := Nat.mul_le_mul_left _ hd
      _ ≤ Nat.factorial r * (4 * 2 ^ r) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 4)
  exact_mod_cast hn

theorem S_3_1_residue_factorial_exp_uniform_v1.dpos (p q : ℕ) : (0 : ℝ) < (((Nat.factorial p * Nat.factorial q : ℕ)) : ℝ) :=
  Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q))

theorem S_3_1_residue_factorial_exp_uniform_v1.dne (p q : ℕ) : (((Nat.factorial p * Nat.factorial q : ℕ)) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero p) (Nat.factorial_ne_zero q))

/-- From a factorial bound of a component to an exponential bound of the array entry. -/
theorem S_3_1_residue_factorial_exp_uniform_v1.G1 (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (k N : ℕ) (hkN : k ≤ N) (z d : ℝ)
    (hd : 0 < d) (hz : z ≤ 2 ^ (k + 2) * (C * (Nat.factorial k : ℝ) * D ^ k))
    (hf : (Nat.factorial k : ℝ) ≤ 2 ^ N * d) :
    z / d ≤ 4 * C * (4 * (D + 1)) ^ N := by
  rw [div_le_iff₀ hd]
  have h1 : (2 : ℝ) ^ k ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hkN
  have h2 : D ^ k ≤ (D + 1) ^ N :=
    (pow_le_pow_left₀ hD (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hkN)
  have hX : (2 : ℝ) ^ k * 2 ^ N * D ^ k ≤ 2 ^ N * 2 ^ N * (D + 1) ^ N :=
    mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (pow_nonneg hD k)
      (by positivity)
  calc z ≤ 2 ^ (k + 2) * (C * (Nat.factorial k : ℝ) * D ^ k) := hz
    _ ≤ 2 ^ (k + 2) * (C * (2 ^ N * d) * D ^ k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hf hC) (pow_nonneg hD k)) (by positivity)
    _ = 4 * C * (2 ^ k * 2 ^ N * D ^ k) * d := by ring
    _ ≤ 4 * C * (2 ^ N * 2 ^ N * (D + 1) ^ N) * d :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hX (mul_nonneg (by norm_num) hC)) hd.le
    _ = 4 * C * (4 * (D + 1)) ^ N * d := by
        rw [show (4 : ℝ) * (D + 1) = 2 * 2 * (D + 1) by ring, mul_pow, mul_pow]

theorem S_3_1_residue_factorial_exp_uniform_v1.h32 (B : ℝ) (r : ℕ) : (32 * B) ^ r = ((2 : ℝ) ^ r) ^ 5 * B ^ r := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm r 5, pow_mul]
  norm_num

theorem S_3_1_residue_factorial_exp_uniform_v1 (hcb : T_3_1_residue_component_ev_bounds) (hform : T_3_1_residue_encoder_formula) :
    T_3_1_residue_factorial_exp_uniform := by
  have hc := hcb
  unfold T_3_1_residue_component_ev_bounds at hc
  obtain ⟨hcP, hcM⟩ := hc
  have hf := hform
  unfold T_3_1_residue_encoder_formula at hf
  obtain ⟨hplus, hlow, hminus⟩ := hf
  unfold T_3_1_residue_factorial_exp_uniform
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C R₀ hC hR
    refine ⟨4 * C, 4 * (R₀⁻¹ + 1), by positivity, by positivity, fun U hU n a j => ?_⟩
    by_cases h4 : 4 ≤ n
    · obtain ⟨r, rfl⟩ : ∃ r, n = r + 4 := ⟨n - 4, by omega⟩
      rw [hplus U r a j]
      by_cases ha : a ≤ r + 4
      · rw [norm_div, Complex.norm_natCast]
        have hz : ‖residuePlusComp r (U r) a j‖ ≤
            2 ^ (r + 2) * (C * (Nat.factorial r : ℝ) * R₀⁻¹ ^ r) :=
          ((hcP r (U r)).1 a j).trans (mul_le_mul_of_nonneg_left
            (by rw [inv_pow]; exact hU r) (by positivity))
        have hfac : (Nat.factorial r : ℝ) ≤ 2 ^ (r + 4) *
            (((Nat.factorial (r + 4 - a) * Nat.factorial a : ℕ)) : ℝ) :=
          (Nat.cast_le.mpr (Nat.factorial_le (by omega))).trans (S_3_1_residue_factorial_exp_uniform_v1.F1 (r + 4) a ha)
        exact S_3_1_residue_factorial_exp_uniform_v1.G1 C R₀⁻¹ hC.le (inv_nonneg.mpr hR.le) r (r + 4) (by omega) _ _
          (S_3_1_residue_factorial_exp_uniform_v1.dpos _ _) hz hfac
      · have hz : residuePlusComp r (U r) a j = 0 := dite_eq_right (by omega)
        rw [hz, zero_div, norm_zero]
        positivity
    · rw [hlow U n a j (by omega), norm_zero]
      positivity
  · intro A B hA hB
    refine ⟨1024 * A * B ^ 4 + 1, (32 * B)⁻¹, by positivity, by positivity, fun U hU r => ?_⟩
    have hK : ∀ a j : ℕ, ‖residuePlusComp r (U r) a j‖ ≤
        A * B ^ (r + 4) * (Nat.factorial (r + 4) : ℝ) := by
      intro a j
      by_cases ha : a ≤ r + 4
      · have e : residuePlusComp r (U r) a j = residuePlusArray U (r + 4) a j *
            (((Nat.factorial (r + 4 - a) * Nat.factorial a : ℕ)) : ℂ) := by
          rw [hplus U r a j, div_mul_cancel₀ _ (S_3_1_residue_factorial_exp_uniform_v1.dne _ _)]
        rw [e, norm_mul, Complex.norm_natCast]
        exact mul_le_mul (hU (r + 4) a j) (S_3_1_residue_factorial_exp_uniform_v1.F2 (r + 4) a ha) (Nat.cast_nonneg _)
          (by positivity)
      · have hz : residuePlusComp r (U r) a j = 0 := dite_eq_right (by omega)
        rw [hz, norm_zero]
        positivity
    have hE := (hcP r (U r)).2 _ hK
    rw [inv_pow, inv_inv]
    calc residueEvNormPlus r (U r)
        ≤ 2 ^ (r + 2) * (A * B ^ (r + 4) * (Nat.factorial (r + 4) : ℝ)) := hE
      _ ≤ 2 ^ (r + 2) * (A * B ^ (r + 4) * ((Nat.factorial r : ℝ) * (4 * 2 ^ r) ^ 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (S_3_1_residue_factorial_exp_uniform_v1.F3 r) (by positivity))
            (by positivity)
      _ = 1024 * A * B ^ 4 * (Nat.factorial r : ℝ) * (((2 : ℝ) ^ r) ^ 5 * B ^ r) := by ring
      _ = 1024 * A * B ^ 4 * (Nat.factorial r : ℝ) * (32 * B) ^ r := by rw [S_3_1_residue_factorial_exp_uniform_v1.h32]
      _ ≤ (1024 * A * B ^ 4 + 1) * (Nat.factorial r : ℝ) * (32 * B) ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
            (Nat.cast_nonneg _)) (by positivity)
  · intro C R₀ hC hR
    refine ⟨4 * C, 4 * (R₀⁻¹ + 1), by positivity, by positivity, fun U hU n a j => ?_⟩
    rw [hminus U n a j]
    by_cases ha : a ≤ n
    · rw [norm_div, Complex.norm_natCast]
      have hz : ‖residueMinusComp n (U n) a j‖ ≤
          2 ^ (n + 2) * (C * (Nat.factorial n : ℝ) * R₀⁻¹ ^ n) :=
        ((hcM n (U n)).1 a j).trans (mul_le_mul_of_nonneg_left
          (by rw [inv_pow]; exact hU n) (by positivity))
      exact S_3_1_residue_factorial_exp_uniform_v1.G1 C R₀⁻¹ hC.le (inv_nonneg.mpr hR.le) n n le_rfl _ _
        (S_3_1_residue_factorial_exp_uniform_v1.dpos _ _) hz (S_3_1_residue_factorial_exp_uniform_v1.F1 n a ha)
    · have hz : residueMinusComp n (U n) a j = 0 := dite_eq_right (by omega)
      rw [hz, zero_div, norm_zero]
      positivity
  · intro A B hA hB
    refine ⟨4 * A + 1, (2 * B)⁻¹, by positivity, by positivity, fun U hU r => ?_⟩
    have hK : ∀ a j : ℕ, ‖residueMinusComp r (U r) a j‖ ≤
        A * B ^ r * (Nat.factorial r : ℝ) := by
      intro a j
      by_cases ha : a ≤ r
      · have e : residueMinusComp r (U r) a j = residueMinusArray U r a j *
            (((Nat.factorial (r - a) * Nat.factorial a : ℕ)) : ℂ) := by
          rw [hminus U r a j, div_mul_cancel₀ _ (S_3_1_residue_factorial_exp_uniform_v1.dne _ _)]
        rw [e, norm_mul, Complex.norm_natCast]
        exact mul_le_mul (hU r a j) (S_3_1_residue_factorial_exp_uniform_v1.F2 r a ha) (Nat.cast_nonneg _) (by positivity)
      · have hz : residueMinusComp r (U r) a j = 0 := dite_eq_right (by omega)
        rw [hz, norm_zero]
        positivity
    have hE := (hcM r (U r)).2 _ hK
    rw [inv_pow, inv_inv]
    calc residueEvNormMinus r (U r)
        ≤ 2 ^ (r + 2) * (A * B ^ r * (Nat.factorial r : ℝ)) := hE
      _ = 4 * A * (Nat.factorial r : ℝ) * (2 * B) ^ r := by
          rw [mul_pow]
          ring
      _ ≤ (4 * A + 1) * (Nat.factorial r : ℝ) * (2 * B) ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
            (Nat.cast_nonneg _)) (by positivity)

end ProjectiveTwistorEinsteinGerms.Cards
