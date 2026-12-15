module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_ideal_sections
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- If two actual quotient sections have equal values at a point, they agree
on a common smaller open neighborhood of that point. -/
def T_d_1_analytic_quotient_neighborhood_agreement : Prop :=
  ∀ {X E ι A : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A] (H : D1AnalyticAtlas X E ι)
    (I : ∀ x, Ideal (H.ArtinStalk A x)), H.ArtinLocallySpanned A I →
    ∀ (U : Set X) (hU : IsOpen U) (x : U) (s t : H.ArtinQuotientSections A I hU),
      s.val x = t.val x →
      ∃ (W : Set X) (hW : IsOpen W) (hWU : W ⊆ U) (_ : x.1 ∈ W),
        H.artinQuotientRestrict A I hU hW hWU s = H.artinQuotientRestrict A I hU hW hWU t

end ProjectiveTwistorEinsteinGerms.Cards
