module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Each actual solution is transported from its initial state by the
normalized fundamental matrix, for all times in its connected domain. -/
def T_5_3_solution_transport : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A]
    (D : Set ℂ) (κ : ℂ → A) (F : ℂ → Matrix (Fin 2) (Fin 2) A) (y dy : ℂ → A),
    IsPreconnected D → IsOpticalFundamentalOn D κ F →
    (∀ t ∈ D, HasDerivAt y (dy t) t ∧ HasDerivAt dy (-(κ t * y t)) t) →
    ∀ t ∈ D, ![y t, dy t] = (F t).mulVec ![y 0, dy 0]

end ProjectiveTwistorEinsteinGerms.Cards
