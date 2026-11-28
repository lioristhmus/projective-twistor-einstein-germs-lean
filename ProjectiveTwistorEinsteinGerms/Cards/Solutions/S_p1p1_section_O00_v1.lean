module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O00
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_polynomial

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_p1p1_section_O00_v1 (hP : T_p1p1_section_polynomial) : T_p1p1_section_O00 := by
  unfold T_p1p1_section_polynomial at hP
  unfold T_p1p1_section_O00
  intro s hd h1 h2
  have h1' : ∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
      s false j p = p.1 ^ ((0 : ℕ) : ℤ) * s true j (p.1⁻¹, p.2) := by
    intro j p hp
    rw [Nat.cast_zero, zpow_zero, one_mul]
    exact h1 j p hp
  have h2' : ∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
      s i false p = p.2 ^ ((0 : ℕ) : ℤ) * s i true (p.1, p.2⁻¹) := by
    intro i p hp
    rw [Nat.cast_zero, zpow_zero, one_mul]
    exact h2 i p hp
  have hc : ∀ (i j : Bool) (p : ℂ × ℂ), s i j p = s i j (1, 1) := by
    intro i j p
    obtain ⟨C, hC⟩ := hP 0 0 s hd h1' h2' i j
    rw [hC p, hC (1, 1)]
    simp
  have e1 : ∀ j : Bool, s false j (1, 1) = s true j (1, 1) := by
    intro j
    have h := h1 j (1, 1) one_ne_zero
    simpa using h
  have e2 : s false false (1, 1) = s false true (1, 1) := by
    have h := h2 false (1, 1) one_ne_zero
    simpa using h
  refine ⟨s false false (1, 1), fun i j p => ?_⟩
  rw [hc i j p]
  cases i <;> cases j
  · rfl
  · exact e2.symm
  · exact (e1 false).symm
  · rw [← e1 true, ← e2]

end ProjectiveTwistorEinsteinGerms.Cards
