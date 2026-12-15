module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On one positive subdisc, evaluation of a normalized Jacobi pair has
the signed kernel graph a=-Sb, and its matrix Schwarzian is the conjugated
tidal matrix. The source is permitted to vary along the ray. -/
def T_5_3_normalized_jacobi_graph : Prop :=
  ∀ (T : ℝ) (R Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ), 0 < T →
    (∀ t : ℂ, ‖t‖ < T → (R t).transpose = R t) →
    IsNormalizedScreenJacobiPair T R Y V Z W →
    let S : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun t => (Y t)⁻¹ * Z t
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T ∧ ∀ t : ℂ, ‖t‖ < δ →
      (Y t).det ≠ 0 ∧ (S t).transpose = S t ∧ (matDeriv 1 S t).det ≠ 0 ∧
      (∀ a b : Fin 2 → ℂ, (Y t).mulVec a + (Z t).mulVec b = 0 ↔ a = -((S t).mulVec b)) ∧
      matrixSchwarzian S t = ((Y t)⁻¹ * R t * Y t).transpose ∧
      opticalPotential S t = (1/2 : ℂ) * (R t).trace

end ProjectiveTwistorEinsteinGerms.Cards
