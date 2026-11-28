module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_family

/-!
# Theorem 3.1: holomorphic families of free lists

Parameter base: an open set `T` in `ℂ^k`. A holomorphic family of complete lists has one
factorial bound `C r! R₀^{-r}` for all parameters, and every component `U_{r;a,j}` depends
holomorphically on the parameter (the spaces `W_r^±` are finite dimensional).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphic family of positive lists with one common factorial bound. -/
def IsResidueHoloPlusFamily (k : ℕ) (T : Set (Fin k → ℂ))
    (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreePlus ℂ r) : Prop :=
  IsOpen T ∧
    (∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ t ∈ T, ∀ r : ℕ,
      residueEvNormPlus r (U t r) ≤ C * (Nat.factorial r : ℝ) * (R₀ ^ r)⁻¹) ∧
    ∀ r a j : ℕ, DifferentiableOn ℂ (fun t => residuePlusComp r (U t r) a j) T

/-- Holomorphic family of negative lists with one common factorial bound. -/
def IsResidueHoloMinusFamily (k : ℕ) (T : Set (Fin k → ℂ))
    (U : (Fin k → ℂ) → (r : ℕ) → Spinor.FreeMinus ℂ r) : Prop :=
  IsOpen T ∧
    (∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ ∀ t ∈ T, ∀ r : ℕ,
      residueEvNormMinus r (U t r) ≤ C * (Nat.factorial r : ℝ) * (R₀ ^ r)⁻¹) ∧
    ∀ r a j : ℕ, DifferentiableOn ℂ (fun t => residueMinusComp r (U t r) a j) T

end ProjectiveTwistorEinsteinGerms.Cards
