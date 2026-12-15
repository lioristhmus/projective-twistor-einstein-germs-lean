module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- H.3, L4663–4665 and D.7, L3404. The actual contact line on a
jointly holomorphic deformation of the parametrized sky remains of
bidegree (1,1). No trivializations on nearby skies are assumed. -/
def T_h_3_polarization_persistence_v4 : Prop :=
  ∀ {ι : Type} (seed : RawCentralContactSeed ι)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    Q 0 = seed.sky →
    (∃ V ∈ 𝓝 (0 : MPt), ∀ a b,
      IsAtlasHolOn seed.O seed.phi (V ×ˢ Set.univ) (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2)) →
    (∀ᶠ t in 𝓝 (0 : MPt), IsSkyChartCompatible seed.O seed.phi (Q t)) →
    ∀ᶠ t in 𝓝 (0 : MPt), ∃ μ, IsSkyLineSection seed.O seed.phi seed.c (Q t) (-1) (-1) μ ∧
      SkyNowhereZero seed.O (Q t) μ

end ProjectiveTwistorEinsteinGerms.Cards
