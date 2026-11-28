module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_normalized_jacobi_pair

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The actual normalized Jacobi solution matrices of a symmetric tidal
source have the three symplectic Wronskians everywhere on the time disc. -/
def T_5_3_normalized_jacobi_wronskians : Prop :=
  ∀ (T : ℝ) (R Y V Z W : ℂ → Matrix (Fin 2) (Fin 2) ℂ), 0 < T →
    (∀ t : ℂ, ‖t‖ < T → (R t).transpose = R t) →
    IsNormalizedScreenJacobiPair T R Y V Z W → ∀ t : ℂ, ‖t‖ < T →
    (Y t).transpose * W t - (V t).transpose * Z t = 1 ∧
    (Y t).transpose * V t = (V t).transpose * Y t ∧
    (Z t).transpose * W t = (W t).transpose * Z t

end ProjectiveTwistorEinsteinGerms.Cards
