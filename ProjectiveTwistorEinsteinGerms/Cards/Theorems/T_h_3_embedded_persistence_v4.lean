module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- H.3, L4663–4679. For a jointly holomorphic deformation of the parametrized
central sky with submersive incidence evaluation along the central fibre, there
is a common parameter neighbourhood on which each sky is embedded and the
incidence evaluation is submersive in every visible chart. -/
def T_h_3_embedded_persistence_v4 : Prop :=
  ∀ {ι : Type} (seed : RawCentralContactSeed ι)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    Q 0 = seed.sky →
    (∃ V ∈ 𝓝 (0 : MPt), ∀ a b,
      IsAtlasHolOn seed.O seed.phi (V ×ˢ Set.univ) (fun p : MPt × (ℂ × ℂ) => Q p.1 a b p.2)) →
    (∀ᶠ t in 𝓝 (0 : MPt), IsSkyChartCompatible seed.O seed.phi (Q t)) →
    (∀ a b z j, AtlasInChart seed.O (seed.sky a b z) j →
      Function.Surjective
        (fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord seed.phi (Q p.1 a b p.2) j) (0,z))) →
    ∀ᶠ t in 𝓝 (0 : MPt), IsSkyEmbedding seed.O seed.phi (Q t) ∧
      ∀ a b z j, AtlasInChart seed.O (Q t a b z) j →
        Function.Surjective
          (fderiv ℂ (fun p : MPt × (ℂ × ℂ) => atlasCoord seed.phi (Q p.1 a b p.2) j) (t,z))

end ProjectiveTwistorEinsteinGerms.Cards
