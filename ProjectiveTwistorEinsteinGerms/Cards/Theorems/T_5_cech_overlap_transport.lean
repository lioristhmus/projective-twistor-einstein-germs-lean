module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On the actual product cover, re-centering a pair of overlaps at a common
vertex preserves membership and composes coordinate changes. -/
def T_5_cech_overlap_transport : Prop :=
  ∀ (R : ℝ) (s t u : P1P1Chart) (p : ℂ × ℂ), 1 < R →
    p ∈ p1p1Overlap R s t → p ∈ p1p1Overlap R s u →
      p1p1Coord s t p ∈ p1p1Overlap R t u ∧
      p1p1Coord t u (p1p1Coord s t p) = p1p1Coord s u p

end ProjectiveTwistorEinsteinGerms.Cards
