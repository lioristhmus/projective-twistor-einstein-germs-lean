module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- Internal auxiliary card (moser-field, Checks.NormalizedJacobiAtInvertible.normalizedJacobiAtInvertible): at every invertible point of an initialized normalized screen Jacobi pair the graph S = Y^-1 Z is symmetric with invertible derivative, reads the Jacobi kernel, and has Schwarzian and optical potential given by the tidal matrix. -/
def T_5_3_normalized_jacobi_at_invertible : Prop :=
  ∀ (T : ℝ) (R Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ),
    (0 < T) →
    (∀ t : ℂ, ‖t‖ < T → (R t).transpose = R t) →
    (IsNormalizedScreenJacobiPair T R Y V Z W) →
    ∀ (t : ℂ),
    (‖t‖ < T) →
    ((Y t).det ≠ 0) →
    (let S := fun s => (Y s)⁻¹ * Z s
    (S t).transpose = S t ∧ (matDeriv 1 S t).det ≠ 0 ∧
      (∀ a b : Fin 2 → ℂ, (Y t).mulVec a + (Z t).mulVec b = 0 ↔ a = -((S t).mulVec b)) ∧
      matrixSchwarzian S t = ((Y t)⁻¹ * R t * Y t).transpose ∧
      opticalPotential S t = (1/2 : ℂ) * (R t).trace)

end ProjectiveTwistorEinsteinGerms.Cards
