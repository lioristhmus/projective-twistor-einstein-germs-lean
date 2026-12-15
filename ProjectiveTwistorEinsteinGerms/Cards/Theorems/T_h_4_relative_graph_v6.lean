module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_slice_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- The original affine comparison has an analytic chart representative
joint in all parameters and contact coordinates. The equation with the
actual incident charts is a joint germ, even though the given maps need
only be specified on individual parameter fibres. -/
def T_h_4_relative_graph_v6 : Prop :=
  ∀ {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U V : Set E} {P Q : Set (E × MPt)}
    {S : E → CalibratedAffineTuple ι} {T : E → CalibratedAffineTuple κ}
    {X : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)}
    {Y : H1SkyHomogeneousPtV1 E → κ × (Fin 5 → ℂ)},
    H1RelativeContactSkyCoordinatesV1 U P S X →
    H1RelativeContactSkyCoordinatesV1 V Q T Y →
    ∀ p, (p,0) ∈ P → (p,0) ∈ Q →
    ∀ (f : E × MPt → MPt) (h : E → CalibratedAffineHom ι κ),
    AnalyticAt ℂ f (p,0) →
    (∀ᶠ q in 𝓝 p, IsCalibratedAffineComparison (S q) (T q) (h q) ∧
      (h q).base =ᶠ[𝓝 (0 : MPt)] (fun x => f (q,x)) ∧ Thm912SliceTransportV1 (S q) (T q) (h q)) →
    ∀ a b z i, AtlasInChart (S p).O ((S p).Q 0 a b z) i →
    ∀ c d w j, AtlasInChart (T p).O ((T p).Q 0 c d w) j →
    AtlasMapsTo (S p).O (S p).phi (T p).O (T p).phi (h p).Vsrc (h p).f
      ((S p).Q 0 a b z) ((T p).Q 0 c d w) →
    let y := fun r : (E × MPt) × (ℂ × ℂ) =>
      atlasCoord (S r.1.1).phi ((S r.1.1).Q r.1.2 a b r.2) i
    ∃ (F : (E × MPt) × (ℂ × ℂ) → ℂ × ℂ) (Φ : E → P9Pt → P9Pt),
      let y' := fun r : (E × MPt) × (ℂ × ℂ) =>
        atlasCoord (T r.1.1).phi ((T r.1.1).Q (f r.1) c d (F r)) j
      AnalyticAt ℂ F ((p,0),z) ∧ F ((p,0),z) = w ∧
      AnalyticAt ℂ y ((p,0),z) ∧ AnalyticAt ℂ y' ((p,0),z) ∧
      (∀ᶠ r in 𝓝 ((p,0),z), AtlasInChart (S r.1.1).O ((S r.1.1).Q r.1.2 a b r.2) i ∧
        AtlasInChart (T r.1.1).O ((T r.1.1).Q (f r.1) c d (F r)) j) ∧
      let centre := fun q => y ((q,0),z)
      AnalyticAt ℂ centre p ∧
      AnalyticAt ℂ (fun r : E × P9Pt => Φ r.1 r.2) (p,centre p) ∧
      (∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (centre q),
        AtlasMapsTo (S q).O (S q).phi (T q).O (T q).phi (h q).Vsrc (h q).f
          (i,x) (j,Φ q x)) ∧
      ∀ᶠ r in 𝓝 ((p,0),z), Φ r.1.1 (y r) = y' r

end ProjectiveTwistorEinsteinGerms.Cards

end
