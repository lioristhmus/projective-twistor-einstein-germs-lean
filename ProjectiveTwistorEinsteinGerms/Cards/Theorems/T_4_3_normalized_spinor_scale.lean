module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The normalized direction used by the prescribed canonical sky is
the given direction divided by a scalar of norm at least one. Rescaling
its hit back to the given chart therefore shortens the buffered time. -/
def T_4_3_normalized_spinor_scale : Prop :=
  ∀ (c : Bool × Bool) (z : ℂ × ℂ),
    let a := p1Normal c.1 z.1
    let b := p1Normal c.2 z.2
    ‖a.2‖ ≤ 1 ∧ ‖b.2‖ ≤ 1 ∧ ∃ s : ℂ, 1 ≤ ‖s‖ ∧
      nullDir c z = s • nullDir (a.1,b.1) (a.2,b.2)

end ProjectiveTwistorEinsteinGerms.Cards
