module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- A property established locally on the actual correspondence and
invariant under the sphere's chart changes holds over one whole-sky
base neighbourhood. -/
def T_4_3_compact_sky_eventual : Prop :=
  ∀ good : (Bool × Bool) → MPt × (ℂ × ℂ) → Prop,
    (∀ d z, ∀ᶠ u in 𝓝 ((0 : MPt),z), good d u) →
    (∀ᶠ x in 𝓝 (0 : MPt), ∀ s d z w,
      P1P1Same s.1 s.2 z d.1 d.2 w → good d (x,w) → good s (x,z)) →
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ s z, good s (x,z)

end ProjectiveTwistorEinsteinGerms.Cards
