module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O11
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_polynomial
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_p1p1_section_O11_v1.expand (C : ℕ → ℕ → ℂ) (p : ℂ × ℂ) :
    ∑ m ∈ Finset.range (1 + 1), ∑ n ∈ Finset.range (1 + 1), C m n * p.1 ^ m * p.2 ^ n =
      C 0 0 + C 1 0 * p.1 + C 0 1 * p.2 + C 1 1 * (p.1 * p.2) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Comparing a bilinear polynomial with the flip `t ↦ t⁻¹` of another one in one variable. -/
theorem S_p1p1_section_O11_v1.flip (X0 X1 Y0 Y1 X0' X1' Y0' Y1' : ℂ)
    (h : ∀ t u : ℂ, t ≠ 0 →
      X0 + X1 * t + Y0 * u + Y1 * (t * u) = t * (X0' + X1' * t⁻¹ + Y0' * u + Y1' * (t⁻¹ * u))) :
    X0' = X1 ∧ X1' = X0 ∧ Y0' = Y1 ∧ Y1' = Y0 := by
  have e1 := h 1 0 one_ne_zero
  have e2 := h (-1) 0 (by norm_num)
  have e3 := h 1 1 one_ne_zero
  have e4 := h (-1) 1 (by norm_num)
  simp only [inv_one, inv_neg] at e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (e2 - e1) / 2
  · linear_combination -(e1 + e2) / 2
  · linear_combination (e4 - e2 - e3 + e1) / 2
  · linear_combination -(e3 - e1 + e4 - e2) / 2

theorem S_p1p1_section_O11_v1 (hP : T_p1p1_section_polynomial) : T_p1p1_section_O11 := by
  unfold T_p1p1_section_polynomial at hP
  unfold T_p1p1_section_O11
  intro s hd h1 h2
  have h1' : ∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
      s false j p = p.1 ^ ((1 : ℕ) : ℤ) * s true j (p.1⁻¹, p.2) := by
    intro j p hp
    rw [Nat.cast_one, zpow_one]
    exact h1 j p hp
  have h2' : ∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
      s i false p = p.2 ^ ((1 : ℕ) : ℤ) * s i true (p.1, p.2⁻¹) := by
    intro i p hp
    rw [Nat.cast_one, zpow_one]
    exact h2 i p hp
  have hexp : ∀ i j : Bool, ∃ C : ℕ → ℕ → ℂ, ∀ p : ℂ × ℂ,
      s i j p = C 0 0 + C 1 0 * p.1 + C 0 1 * p.2 + C 1 1 * (p.1 * p.2) := by
    intro i j
    obtain ⟨C, hC⟩ := hP 1 1 s hd h1' h2' i j
    exact ⟨C, fun p => (hC p).trans (S_p1p1_section_O11_v1.expand C p)⟩
  obtain ⟨A, hA⟩ := hexp false false
  obtain ⟨B, hB⟩ := hexp true false
  obtain ⟨C, hC⟩ := hexp false true
  obtain ⟨D, hD⟩ := hexp true true
  obtain ⟨b1, b2, b3, b4⟩ := S_p1p1_section_O11_v1.flip (A 0 0) (A 1 0) (A 0 1) (A 1 1)
    (B 0 0) (B 1 0) (B 0 1) (B 1 1) (fun t u ht => by
      have e := h1 false (t, u) ht
      rw [hA, hB] at e
      exact e)
  obtain ⟨c1, c2, c3, c4⟩ := S_p1p1_section_O11_v1.flip (A 0 0) (A 0 1) (A 1 0) (A 1 1)
    (C 0 0) (C 0 1) (C 1 0) (C 1 1) (fun t u ht => by
      have e := h2 false (u, t) ht
      rw [hA, hC] at e
      dsimp only at e
      linear_combination e)
  obtain ⟨d1, d2, d3, d4⟩ := S_p1p1_section_O11_v1.flip (B 0 0) (B 0 1) (B 1 0) (B 1 1)
    (D 0 0) (D 0 1) (D 1 0) (D 1 1) (fun t u ht => by
      have e := h2 true (u, t) ht
      rw [hB, hD] at e
      dsimp only at e
      linear_combination e)
  refine ⟨A 0 0, A 1 0, A 0 1, A 1 1, fun p => ⟨hA p, ?_, ?_, ?_⟩⟩
  · rw [hB p, b1, b2, b3, b4]
  · rw [hC p, c1, c2, c3, c4]
  · rw [hD p, d1, d2, d3, d4, b1, b2, b3, b4]

end ProjectiveTwistorEinsteinGerms.Cards
