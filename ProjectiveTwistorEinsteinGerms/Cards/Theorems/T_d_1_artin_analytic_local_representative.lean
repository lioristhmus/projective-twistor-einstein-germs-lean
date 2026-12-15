module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_artin_analytic_sections

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Each Artin-analytic ambient germ is represented by an actual section on an
open neighborhood of its point. -/
def T_d_1_artin_analytic_local_representative : Prop :=
  ∀ {X E ι A : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CommRing A] [Algebra ℂ A] (H : D1AnalyticAtlas X E ι) (x : X) (p : H.ArtinStalk A x),
    ∃ (U : Set X) (hU : IsOpen U) (hxU : x ∈ U) (s : H.ArtinSections A hU),
      H.artinSectionGerm A hU ⟨x, hxU⟩ s = p

end ProjectiveTwistorEinsteinGerms.Cards
