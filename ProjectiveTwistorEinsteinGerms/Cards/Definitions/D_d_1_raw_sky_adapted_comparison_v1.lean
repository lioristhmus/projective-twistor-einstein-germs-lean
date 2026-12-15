module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_adapted_artin_graph_charts
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_contact_seed
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

abbrev D1SkyAdaptedPoint := (ℂ × ℂ) × (Fin 3 → ℂ)

/-- The two ambient readings of one embedded central sky. The comparison
retains the actual open coordinate changes and the commuting ambient germs;
it does not require any map of normal sections. -/
structure D1RawSkyAdaptedComparison {ι I X : Type} [TopologicalSpace X]
    (seed : RawCentralContactSeed ι) {H : D1AnalyticAtlas X D1SkyAdaptedPoint I}
    {Q : Set X} (P : D1AdaptedGraphCharts H Q) where
  central : SkySpinPoint ≃ₜ Q
  chartChange : I → ι → OpenPartialHomeomorph (Fin 5 → ℂ) D1SkyAdaptedPoint
  analytic : ∀ i A p, p ∈ (chartChange i A).source → AnalyticAt ℂ (chartChange i A) p
  inverse_analytic : ∀ i A q, q ∈ (chartChange i A).target → AnalyticAt ℂ (chartChange i A).symm q
  center : ∀ a b z i A, (central (skySpinChart a b z)).1 ∈ P.patch i →
    AtlasInChart seed.O (seed.sky a b z) A →
    let p := atlasCoord seed.phi (seed.sky a b z) A
    p ∈ (chartChange i A).source ∧
      chartChange i A p = H.chart i (central (skySpinChart a b z)).1
  transition : ∀ a b a' b' z z' i j A B, P1P1Same a b z a' b' z' →
    (central (skySpinChart a b z)).1 ∈ P.patch i →
    (central (skySpinChart a' b' z')).1 ∈ P.patch j →
    AtlasInChart seed.O (seed.sky a b z) A →
    AtlasInChart seed.O (seed.sky a' b' z') B →
    let p := atlasCoord seed.phi (seed.sky a b z) A
    chartChange j B ∘ seed.phi A B =ᶠ[𝓝 p]
      (H.chart j ∘ (H.chart i).symm) ∘ chartChange i A

end ProjectiveTwistorEinsteinGerms.Cards
