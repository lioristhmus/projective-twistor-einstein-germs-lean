module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- H.3 L4665. For a given relative map through the marked sky,
the actual relative contact line restricts to the prescribed bidegree
on every nearby member. The contact multipliers vary with the base. -/
def T_h_3_relative_polarization_v4 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : RelativeContactSeed E ι)
    (Q : E × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    Q 0 = s.sky →
    (∀ᶠ t in 𝓝 (0 : E × MPt), ∀ a b z i,
      AtlasInChart (s.O t.1) (Q t a b z) i → s.HolAt Q a b t z i) →
    (∀ᶠ t in 𝓝 (0 : E × MPt), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t)) →
    ∀ᶠ t in 𝓝 (0 : E × MPt), ∃ μ,
      IsSkyLineSection (s.O t.1) (s.phi t.1) (s.c t.1) (Q t) (-1) (-1) μ ∧
      SkyNowhereZero (s.O t.1) (Q t) μ

end ProjectiveTwistorEinsteinGerms.Cards
