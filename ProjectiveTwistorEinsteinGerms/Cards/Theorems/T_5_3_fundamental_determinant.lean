module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Conservation of the normalized Wronskian over a connected time domain.
The determinant at the actual hitting time is then the contact transition unit. -/
def T_5_3_fundamental_determinant : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A],
    (∀ (D : Set ℂ) (κ : ℂ → A) (F : ℂ → Matrix (Fin 2) (Fin 2) A),
      IsPreconnected D → IsOpticalFundamentalOn D κ F → ∀ t ∈ D, (F t).det = 1) ∧
    (∀ (Z : Type) (D : Z → Set ℂ) (κ : Z → ℂ → A)
      (c : Z → Aˣ) (τ : Z → ℂ) (F : ℂ → Z → Matrix (Fin 2) (Fin 2) A),
      ∀ z, IsPreconnected (D z) → IsOpticalFundamentalOn (D z) (κ z) (fun t => F t z) →
        τ z ∈ D z → (opticalHitMatrix c τ F z).det = (c z : A))

end ProjectiveTwistorEinsteinGerms.Cards
