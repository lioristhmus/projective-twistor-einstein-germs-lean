module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_relative_contact_seed_v4
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- H.3 L4665–4678. For an analytic map through the original sky,
both embeddedness and injectivity of the vertical contact Kodaira map
persist on one neighbourhood of the pair of marked parameters. -/
def T_h_3_relative_embedding_v4 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (s : RelativeContactSeed E ι)
    (Q : E × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    Q 0 = s.sky →
    (∀ᶠ t in 𝓝 (0 : E × MPt), ∀ a b z i,
      AtlasInChart (s.O t.1) (Q t a b z) i → s.HolAt Q a b t z i) →
    (∀ᶠ t in 𝓝 (0 : E × MPt), IsSkyChartCompatible (s.O t.1) (s.phi t.1) (Q t)) →
    (∀ v : MPt, (∀ a b z i, AtlasInChart (s.O 0) (s.sky a b z) i →
      skyKod (s.phi 0) (s.alpha 0) (fun u => Q (0,u)) 0 v a b z i = 0) → v = 0) →
    ∀ᶠ t in 𝓝 (0 : E × MPt),
      IsSkyEmbedding (s.O t.1) (s.phi t.1) (Q t) ∧
      ∀ v : MPt, (∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
        skyKod (s.phi t.1) (s.alpha t.1) (fun u => Q (t.1,u)) t.2 v a b z i = 0) → v = 0

end ProjectiveTwistorEinsteinGerms.Cards
