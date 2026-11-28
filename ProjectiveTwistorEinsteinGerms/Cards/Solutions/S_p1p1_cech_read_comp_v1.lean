module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_read_comp

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A coordinate in a cut factor of an overlap is nonzero. -/
theorem S_p1p1_cech_read_comp_v1.ne_zero {R : ℝ} {z : ℂ} {cut : Prop}
    (h : ‖z‖ < R ∧ (cut → R⁻¹ < ‖z‖)) (hc : cut) : z ≠ 0 := by
  intro hz
  subst hz
  have h0 : (0 : ℝ) < R := by simpa using h.1
  have h1 : R⁻¹ < 0 := by simpa using h.2 hc
  linarith [inv_pos.mpr h0]

/-- One factor: the multipliers and coordinate changes compose. -/
theorem S_p1p1_cech_read_comp_v1.factor (k : ℤ) (s t u : Bool) (z : ℂ)
    (hz : (s ≠ t ∨ s ≠ u) → z ≠ 0) :
    p1FactorMult k s t z * p1FactorMult k t u (p1FactorCoord s t z) = p1FactorMult k s u z ∧
      p1FactorCoord t u (p1FactorCoord s t z) = p1FactorCoord s u z := by
  have hinv : z ≠ 0 → z ^ k * z⁻¹ ^ k = 1 := fun h0 => by
    rw [inv_zpow, mul_inv_cancel₀ (zpow_ne_zero k h0)]
  cases s <;> cases t <;> cases u
  · exact ⟨show (1 : ℂ) * 1 = 1 from mul_one 1, rfl⟩
  · exact ⟨show (1 : ℂ) * z ^ k = z ^ k from one_mul _, rfl⟩
  · exact ⟨show z ^ k * z⁻¹ ^ k = 1 from hinv (hz (Or.inl (by decide))),
      show z⁻¹⁻¹ = z from inv_inv z⟩
  · exact ⟨show z ^ k * 1 = z ^ k from mul_one _, rfl⟩
  · exact ⟨show z ^ k * 1 = z ^ k from mul_one _, rfl⟩
  · exact ⟨show z ^ k * z⁻¹ ^ k = 1 from hinv (hz (Or.inl (by decide))),
      show z⁻¹⁻¹ = z from inv_inv z⟩
  · exact ⟨show (1 : ℂ) * z ^ k = z ^ k from one_mul _, rfl⟩
  · exact ⟨show (1 : ℂ) * 1 = 1 from mul_one 1, rfl⟩

theorem S_p1p1_cech_read_comp_v1 : T_p1p1_cech_read_comp := by
  intro a b R σ τ υ g p hp
  have hp' : (‖p.1‖ < R ∧ ((σ.1 ≠ τ.1 ∨ σ.1 ≠ υ.1) → R⁻¹ < ‖p.1‖)) ∧
      (‖p.2‖ < R ∧ ((σ.2 ≠ τ.2 ∨ σ.2 ≠ υ.2) → R⁻¹ < ‖p.2‖)) := hp
  obtain ⟨m1, c1⟩ := S_p1p1_cech_read_comp_v1.factor a σ.1 τ.1 υ.1 p.1
    (S_p1p1_cech_read_comp_v1.ne_zero hp'.1)
  obtain ⟨m2, c2⟩ := S_p1p1_cech_read_comp_v1.factor b σ.2 τ.2 υ.2 p.2
    (S_p1p1_cech_read_comp_v1.ne_zero hp'.2)
  show (p1FactorMult a σ.1 τ.1 p.1 * p1FactorMult b σ.2 τ.2 p.2) *
      ((p1FactorMult a τ.1 υ.1 (p1FactorCoord σ.1 τ.1 p.1) *
          p1FactorMult b τ.2 υ.2 (p1FactorCoord σ.2 τ.2 p.2)) *
        g (p1FactorCoord τ.1 υ.1 (p1FactorCoord σ.1 τ.1 p.1),
          p1FactorCoord τ.2 υ.2 (p1FactorCoord σ.2 τ.2 p.2))) =
    (p1FactorMult a σ.1 υ.1 p.1 * p1FactorMult b σ.2 υ.2 p.2) *
      g (p1FactorCoord σ.1 υ.1 p.1, p1FactorCoord σ.2 υ.2 p.2)
  rw [c1, c2, ← m1, ← m2]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
