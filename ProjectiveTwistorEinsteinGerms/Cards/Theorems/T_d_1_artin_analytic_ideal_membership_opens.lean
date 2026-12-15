module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_artin_analytic_sections
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Span

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A section and the generators of a family of stalk ideals may be defined on
different opens. A germ of the section in the ideal at the common point gives
membership throughout a smaller open neighborhood. -/
def T_d_1_artin_analytic_ideal_membership_opens : Prop :=
  ∀ {X E ι κ A : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CommRing A] [Algebra ℂ A] [Module.Finite ℂ A]
    (H : D1AnalyticAtlas X E ι) (I : ∀ x, Ideal (H.ArtinStalk A x))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (x : U), x.1 ∈ V →
    ∀ (s : H.ArtinSections A hU) (g : κ → H.ArtinSections A hV),
      (∀ y : V, I y.1 = Ideal.span (Set.range fun k => (g k).val y)) →
      s.val x ∈ I x.1 →
      ∃ (W : Set X) (_ : IsOpen W) (hWU : W ⊆ U) (_ : x.1 ∈ W),
        ∀ y : W, s.val ⟨y.1, hWU y.property⟩ ∈ I y.1

end ProjectiveTwistorEinsteinGerms.Cards
