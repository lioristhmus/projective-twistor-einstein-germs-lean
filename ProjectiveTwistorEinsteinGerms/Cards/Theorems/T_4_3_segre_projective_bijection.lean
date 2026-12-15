module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- Existence of a target Segre direction for every source sky point
under one linear frame gives a bijection on the full marked projective
quadrics, read in all four charts on both sides. -/
def T_4_3_segre_projective_bijection : Prop :=
  ∀ B : MPt ≃ₗ[ℂ] MPt,
    let Rel := fun (c : Bool × Bool) (z : ℂ × ℂ) (d : Bool × Bool) (w : ℂ × ℂ) =>
      ∃ t : ℂ, t ≠ 0 ∧ B (nullDir c z) = t • nullDir d w
    (∀ c z, ∃ d w, Rel c z d w) →
      (∀ d w, ∃ c z, Rel c z d w) ∧
      ∀ c z d w c' z' d' w', Rel c z d w → Rel c' z' d' w' →
        (P1P1Same c.1 c.2 z c'.1 c'.2 z' ↔ P1P1Same d.1 d.2 w d'.1 d'.2 w')

end ProjectiveTwistorEinsteinGerms.Cards
