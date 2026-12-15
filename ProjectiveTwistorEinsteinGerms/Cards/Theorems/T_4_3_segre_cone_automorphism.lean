module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- A linear isomorphism on the marked tensor space mapping all Segre
directions to null vectors also preserves the cone in the inverse
direction. Its determinant polynomial scales by one nonzero constant. -/
def T_4_3_segre_cone_automorphism : Prop :=
  ∀ L : MPt ≃ₗ[ℂ] MPt,
    let q := fun v : MPt => v (0,0) * v (1,1) - v (0,1) * v (1,0)
    (∀ a b z, q (L (nullDir (a,b) z)) = 0) →
    ∃ scale : ℂ, scale ≠ 0 ∧ (∀ v, q (L v) = scale * q v) ∧
      ∀ v, q v = 0 ↔ q (L.symm v) = 0

end ProjectiveTwistorEinsteinGerms.Cards
