module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

/-- A single analytic angular image of all pointwise affine comparisons
with the prescribed moving physical map. Neither a joint contact map nor a
continuous selection of target representatives is assumed. -/
def T_h_4_relative_angle_v6 : Prop :=
  ∀ {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U V : Set E} {P Q : Set (E × MPt)}
    {S : E → CalibratedAffineTuple ι} {T : E → CalibratedAffineTuple κ}
    {X : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)}
    {Y : H1SkyHomogeneousPtV1 E → κ × (Fin 5 → ℂ)},
    H1RelativeContactSkyCoordinatesV1 U P S X →
    H1RelativeContactSkyCoordinatesV1 V Q T Y →
    ∀ p, (p,0) ∈ P → (p,0) ∈ Q →
    ∀ f : E × MPt → MPt, AnalyticAt ℂ f (p,0) → f (p,0) = 0 →
    HasFDerivAt (fun x => f (p,x)) (ContinuousLinearMap.id ℂ MPt) 0 →
    ∀ a b z i, AtlasInChart (S p).O ((S p).Q 0 a b z) i →
    ∀ c d w j, AtlasInChart (T p).O ((T p).Q 0 c d w) j →
    (∃ μ : ℂ, μ ≠ 0 ∧ ∀ u,
      skyKod (T p).phi (T p).alpha (T p).Q 0 u c d w j =
      μ * skyKod (S p).phi (S p).alpha (S p).Q 0 u a b z i) →
    ∃ F : (E × MPt) × (ℂ × ℂ) → ℂ × ℂ,
      AnalyticAt ℂ F ((p,0),z) ∧ F ((p,0),z) = w ∧
      AnalyticAt ℂ (fun y : (E × MPt) × (ℂ × ℂ) =>
        atlasCoord (T y.1.1).phi ((T y.1.1).Q (f y.1) c d (F y)) j) ((p,0),z) ∧
      ∀ᶠ y : (E × MPt) × (ℂ × ℂ) in 𝓝 ((p,0),z),
        AtlasInChart (T y.1.1).O ((T y.1.1).Q (f y.1) c d (F y)) j ∧
        ∀ c' d' w' j', AtlasInChart (T y.1.1).O ((T y.1.1).Q (f y.1) c' d' w') j' →
          ∀ μ : ℂ, μ ≠ 0 →
          (∀ u, skyKod (T y.1.1).phi (T y.1.1).alpha (T y.1.1).Q (f y.1)
              (fderiv ℂ (fun x => f (y.1.1,x)) y.1.2 u) c' d' w' j' =
              μ * skyKod (S y.1.1).phi (S y.1.1).alpha (S y.1.1).Q y.1.2 u a b y.2 i) →
          P1P1Same c d (F y) c' d' w'

end ProjectiveTwistorEinsteinGerms.Cards

end
