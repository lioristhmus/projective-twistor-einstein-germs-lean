module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Both representations of an overlap point are interior, and every
overlap point already belongs to a slightly smaller product cover. -/
def T_5_weighted_overlap : Prop :=
  ∀ (R : ℝ) (s t : P1P1Chart) (z : ℂ × ℂ), 1 < R → z ∈ p1p1Overlap R s t →
    z ∈ p1p1ChartDomain R ∧ p1p1Coord s t z ∈ p1p1ChartDomain R ∧
    (s.1 ≠ t.1 → z.1 ≠ 0) ∧ (s.2 ≠ t.2 → z.2 ≠ 0) ∧
    ∃ b : ℝ, 1 < b ∧ b < R ∧ z ∈ p1p1Overlap b s t

end ProjectiveTwistorEinsteinGerms.Cards
