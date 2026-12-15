module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- Moving sites in a relative calibrated contact presentation. The visible
coordinates and all four Kodaira columns vary jointly. A single analytic
inverse frame reads every angular point up to its own nonzero scalar. -/
def T_h_4_relative_segre_v6 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (B : Set E) (P : Set (E × MPt)) (S : E → CalibratedAffineTuple ι)
    (Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)),
    H1RelativeContactSkyCoordinatesV1 B P S Qh →
    ∀ o ∈ P,
    let C := fun w : (E × MPt) × (ℂ × ℂ) => S w.1.1
    let W := h1ActualAffineSkyWindowV1 P (fun t => S t.1) Prod.snd
    (∀ a b z i, (o,z) ∈ W a b i →
      (∀ᶠ w in 𝓝 (o,z), w ∈ W a b i) ∧
      AnalyticAt ℂ (fun w => atlasCoord (C w).phi ((C w).Q w.1.2 a b w.2) i) (o,z) ∧
      ∀ v : MPt, AnalyticAt ℂ (fun w =>
        skyKod (C w).phi (C w).alpha (C w).Q w.1.2 v a b w.2 i) (o,z)) ∧
    ∃ R : E × MPt → Index → MPt, AnalyticAt ℂ R o ∧
      ∀ᶠ t in 𝓝 o, ∀ a b z i, AtlasInChart (S t.1).O ((S t.1).Q t.2 a b z) i →
        ∃ c : ℂ, c ≠ 0 ∧ ∀ j, skyKod (S t.1).phi (S t.1).alpha (S t.1).Q
          t.2 (R t j) a b z i = c * nullDir (a,b) z j

end ProjectiveTwistorEinsteinGerms.Cards

end
