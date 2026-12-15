module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_artin_analytic_sections
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Equality at an analytic Artin stalk is equality of sections on a sufficiently
small open neighborhood. -/
def T_d_1_artin_analytic_local_equality : Prop :=
  ∀ {X E ι A : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] (H : D1AnalyticAtlas X E ι)
    (U : Set X) (hU : IsOpen U) (x : U) (s t : H.ArtinSections A hU),
    H.artinSectionGerm A hU x s = H.artinSectionGerm A hU x t →
    ∃ (W : Set X) (hW : IsOpen W) (hWU : W ⊆ U) (_ : x.1 ∈ W),
      H.artinSectionRestrict A hU hW hWU s = H.artinSectionRestrict A hU hW hWU t

end ProjectiveTwistorEinsteinGerms.Cards
