module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Uniform constants for "factorial bound of the list ⇔ exponential bound of the encoder
array": the constants on one side depend only on the constants on the other side, not on
the list. Positive lists (`F₂`) and negative lists (`F₋₆`). -/
def T_3_1_residue_factorial_exp_uniform : Prop :=
  (∀ C R₀ : ℝ, 0 < C → 0 < R₀ → ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
    ∀ U : (r : ℕ) → Spinor.FreePlus ℂ r,
      (∀ r : ℕ, residueEvNormPlus r (U r) ≤ C * (Nat.factorial r : ℝ) * (R₀ ^ r)⁻¹) →
      ∀ n a j : ℕ, ‖residuePlusArray U n a j‖ ≤ A * B ^ n) ∧
  (∀ A B : ℝ, 0 ≤ A → 0 < B → ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
    ∀ U : (r : ℕ) → Spinor.FreePlus ℂ r,
      (∀ n a j : ℕ, ‖residuePlusArray U n a j‖ ≤ A * B ^ n) →
      ∀ r : ℕ, residueEvNormPlus r (U r) ≤ C * (Nat.factorial r : ℝ) * (R₀ ^ r)⁻¹) ∧
  (∀ C R₀ : ℝ, 0 < C → 0 < R₀ → ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
    ∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r,
      (∀ r : ℕ, residueEvNormMinus r (U r) ≤ C * (Nat.factorial r : ℝ) * (R₀ ^ r)⁻¹) →
      ∀ n a j : ℕ, ‖residueMinusArray U n a j‖ ≤ A * B ^ n) ∧
  (∀ A B : ℝ, 0 ≤ A → 0 < B → ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
    ∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r,
      (∀ n a j : ℕ, ‖residueMinusArray U n a j‖ ≤ A * B ^ n) →
      ∀ r : ℕ, residueEvNormMinus r (U r) ≤ C * (Nat.factorial r : ℝ) * (R₀ ^ r)⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
