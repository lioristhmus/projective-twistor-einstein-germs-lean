module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

/-!
# Bounded holomorphic families of representatives and of coefficient arrays

The parameter base is an open set `T` in `ℂ^k` (a chart of a finite-dimensional
complex manifold germ). A bounded holomorphic family of representatives is jointly
holomorphic on `T × (overlap)` for one common standard neighborhood and bounded by
one constant there. A holomorphic family of normal arrays is supported for every
parameter, has one exponential bound for all parameters, and each coefficient is
holomorphic in the parameter.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A bounded holomorphic family of representatives on one common standard neighborhood. -/
def IsCechBoundedFamily (k : ℕ) (T : Set (Fin k → ℂ)) (δ ρ : ℝ)
    (F : (Fin k → ℂ) → CechPt → ℂ) : Prop :=
  IsOpen T ∧ 0 < δ ∧ 1 < ρ ∧
    DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => F q.1 q.2)
      (T ×ˢ cechOverlapDomain δ ρ) ∧
    ∃ M : ℝ, ∀ t ∈ T, ∀ p ∈ cechOverlapDomain δ ρ, ‖F t p‖ ≤ M

/-- A holomorphic family of supported arrays with one common exponential bound. -/
def IsCechHoloArrayFamily (m : ℤ) (k : ℕ) (T : Set (Fin k → ℂ))
    (c : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ) : Prop :=
  IsOpen T ∧ (∀ t ∈ T, CechSupported m (c t)) ∧
    (∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧ ∀ t ∈ T, ∀ n a j : ℕ, ‖c t n a j‖ ≤ A * B ^ n) ∧
    ∀ n a j : ℕ, DifferentiableOn ℂ (fun t => c t n a j) T

end ProjectiveTwistorEinsteinGerms.Cards
