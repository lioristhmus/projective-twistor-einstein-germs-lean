module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_ray_charts

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On two product charts of the null quadric, the ray operator is an
O(2,2)-valued operator. The local normalized pivot is an admissible slice. -/
def T_5_weighted_ray_transition : Prop :=
  (∀ s p, wNullFrame s p (wPivot s) = 1) ∧
  ∀ (s t : P1P1Chart) (p : ℂ × ℂ),
    (s.1 ≠ t.1 → p.1 ≠ 0) → (s.2 ≠ t.2 → p.2 ≠ 0) →
    ∀ f : D5Poly,
      wRayD (wNullFrame s p) (wRayD (wNullFrame s p) f) =
        p1p1Mult 2 2 s t p •
          wRayD (wNullFrame t (p1p1Coord s t p)) (wRayD (wNullFrame t (p1p1Coord s t p)) f)

end ProjectiveTwistorEinsteinGerms.Cards
