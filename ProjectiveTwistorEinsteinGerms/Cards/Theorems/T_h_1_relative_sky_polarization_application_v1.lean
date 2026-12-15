module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_relative_contact_sky_coordinates_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set

/-- On a common open relative parent at each physical site, the same homogeneous sky
supplies all five visible labels and the joint Kodaira rows. The resulting
polarization and affine lifts use the original relative contact data. -/
def T_h_1_relative_sky_polarization_application_v1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (B : Set E) (P : Set (E × MPt)) (C : E → CalibratedAffineTuple ι)
    (Qh : H1SkyHomogeneousPtV1 E → ι × (Fin 5 → ℂ)),
    H1RelativeContactSkyCoordinatesV1 B P C Qh →
    ∀ p₀ ∈ P,
    let C' := fun p : E × MPt => C p.1
    let site : E × MPt → MPt := Prod.snd
    ∃ (P' : Set (E × MPt)) (corner : Index → ι) (ref : ι),
      let W := h1ActualAffineSkyWindowV1 P' C' site
      let μ := h1FivePointSkyPolarV1 C' site corner ref
      IsOpen P' ∧ p₀ ∈ P' ∧ P' ⊆ P ∧
      (∀ s ∈ P', ∀ j : Index, (s,(0,0)) ∈ W (decide (j.1 = 1)) (decide (j.2 = 1)) (corner j)) ∧
      (∀ s ∈ P', (s,(1,1)) ∈ W false false ref) ∧
      (∀ a b i k, AnalyticOnNhd ℂ (fun p => h1SkyKodRowV1 C' site a b i p k) (W a b i)) ∧
      (∀ a b i, AnalyticOnNhd ℂ (μ a b i) (W a b i)) ∧
      H1ActualAffineSkyInputV1 P' C' site μ ∧
      ∃ T : Bool → Bool → ι → (E × MPt) × (ℂ × ℂ) → ℂ,
        (∀ a b i, AnalyticOnNhd ℂ (T a b i) (W a b i)) ∧
        (∀ s ∈ P', H1ActualAffineSkyLiftAtV1 (C s.1) s.2 (fun a b z i => T a b i (s,z))) ∧
        (∀ s ∈ P', H1ActualAffineSkyLiftAtV1 (C s.1) s.2 ((C s.1).tau s.2) →
          ∀ a b z i, AtlasInChart (C s.1).O ((C s.1).Q s.2 a b z) i →
            T a b i (s,z) = (C s.1).tau s.2 a b z i)

end ProjectiveTwistorEinsteinGerms.Cards

end
