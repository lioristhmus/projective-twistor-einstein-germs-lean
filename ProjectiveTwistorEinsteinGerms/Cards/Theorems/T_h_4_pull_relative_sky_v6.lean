module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- A relative contact sky presentation on the given atlas restricts along
an analytic parameter map. Only agreement on the actual parent is needed. -/
def T_h_4_pull_relative_sky_v6 : Prop :=
  ∀ {D E ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set D} {B : Set E} {P : Set (E × MPt)}
    {O : E → CalibratedAffineTuple ι} {X : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)}
    (f : D → E) (C : D → CalibratedAffineTuple ι),
    IsOpen U → MapsTo f U B → AnalyticOnNhd ℂ f U → (∀ p ∈ U, C p = O (f p)) →
    H1RelativeContactSkyCoordinatesV1 B P O X →
    H1RelativeContactSkyCoordinatesV1 U
      {p : D × MPt | p.1 ∈ U ∧ (f p.1,p.2) ∈ P} C
      (fun p => X ((f p.1.1,p.1.2),p.2))

end ProjectiveTwistorEinsteinGerms.Cards

end
