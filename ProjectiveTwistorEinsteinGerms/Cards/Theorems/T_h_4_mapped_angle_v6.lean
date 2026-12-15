module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_slice_transport_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- For a chosen visible pair of chart representatives the common angle
depends holomorphically on all variables, including the moving space-time
point. Its graph on each fibre agrees with the very same original affine
map and its inverse, on the atlas neighborhoods of that representative. -/
def T_h_4_mapped_angle_v6 : Prop :=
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
    ∃ F : (E × MPt) × (ℂ × ℂ) → ℂ × ℂ,
      let y' := fun r : (E × MPt) × (ℂ × ℂ) =>
        atlasCoord (T r.1.1).phi ((T r.1.1).Q (f r.1) c d (F r)) j
      AnalyticAt ℂ F ((p,0),z) ∧ F ((p,0),z) = w ∧
      AnalyticAt ℂ y ((p,0),z) ∧ AnalyticAt ℂ y' ((p,0),z) ∧
      (∀ᶠ r in 𝓝 ((p,0),z), AtlasInChart (S r.1.1).O ((S r.1.1).Q r.1.2 a b r.2) i ∧
        AtlasInChart (T r.1.1).O ((T r.1.1).Q (f r.1) c d (F r)) j) ∧
      ∀ᶠ q in 𝓝 p, ∀ᶠ t : MPt × (ℂ × ℂ) in 𝓝 (0,z),
        let r := ((q,t.1),t.2)
        AtlasMapsTo (S q).O (S q).phi (T q).O (T q).phi (h q).Vsrc (h q).f (i,y r) (j,y' r) ∧
        AtlasMapsTo (T q).O (T q).phi (S q).O (S q).phi (h q).Vtgt (h q).fInv (j,y' r) (i,y r)

end ProjectiveTwistorEinsteinGerms.Cards

end
