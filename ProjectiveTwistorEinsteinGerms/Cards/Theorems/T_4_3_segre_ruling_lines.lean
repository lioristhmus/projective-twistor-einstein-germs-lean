module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- For the actual four marked Segre charts, two point representatives
span only null directions precisely when one of their ruling labels
coincides. The two spin-coordinate tests also detect the points at the
poles and equality across charts. -/
def T_4_3_segre_ruling_lines : Prop :=
  (∀ a b : Bool, ∀ z w : ℂ,
    p1Spinor a z 0 * p1Spinor b w 1 - p1Spinor a z 1 * p1Spinor b w 0 = 0 ↔ P1Same a z b w) ∧
  ∀ (c d : Bool × Bool) (z w : ℂ × ℂ) (s t : ℂ), s ≠ 0 → t ≠ 0 →
    let u := s • nullDir c z + t • nullDir d w
    u (0,0) * u (1,1) - u (0,1) * u (1,0) = 0 ↔
      P1Same c.1 z.1 d.1 w.1 ∨ P1Same c.2 z.2 d.2 w.2

end ProjectiveTwistorEinsteinGerms.Cards
