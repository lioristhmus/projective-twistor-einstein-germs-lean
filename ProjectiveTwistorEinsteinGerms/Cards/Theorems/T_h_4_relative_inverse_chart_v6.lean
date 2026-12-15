module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter
open scoped Topology

/-- Local chart input for H.4 and J.6. At any moving site and in any visible
original contact chart, one spacetime component completes the actual sky
incidence to analytic coordinates. Their inverse preserves the parameter,
and the forward germ stays on the given parent in that same chart. -/
def T_h_4_relative_inverse_chart_v6 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Ω : Set E) (P : Set (E × MPt)) (C : E → CalibratedAffineTuple ι)
    (Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)),
    H1RelativeContactSkyCoordinatesV1 Ω P C Qh →
    ∀ o ∈ P, ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i : ι),
      AtlasInChart (C o.1).O ((C o.1).Q o.2 a b z₀) i →
      let N := MPt × (ℂ × ℂ)
      let y := fun r : E × N =>
        atlasCoord (C r.1).phi ((C r.1).Q r.2.1 a b r.2.2) i
      let r₀ : E × N := (o.1,o.2,z₀)
      ∃ (j : Index) (J : E × P9Pt × ℂ → N),
        let A := fun r : E × N => (r.1, y r, r.2.1 j)
        AnalyticAt ℂ y r₀ ∧ AnalyticAt ℂ J (A r₀) ∧
        J (A r₀) = r₀.2 ∧
        (∀ᶠ r in 𝓝 r₀, J (A r) = r.2) ∧
        (∀ᶠ t in 𝓝 (A r₀), y (t.1,J t) = t.2.1 ∧ (J t).1 j = t.2.2) ∧
        (∀ᶠ r in 𝓝 r₀, (r.1,r.2.1) ∈ P ∧
          AtlasInChart (C r.1).O ((C r.1).Q r.2.1 a b r.2.2) i)

end ProjectiveTwistorEinsteinGerms.Cards
end
