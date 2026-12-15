module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_actual_five_point_polarization_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Set Filter
open scoped Matrix Topology

/-- Fixed visible labels at five points determine a joint contact polarization in all
visible charts of the given sky. The same polarization supplies the relative D.7 lift. -/
def T_h_1_actual_five_point_polarization_v1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (C : E → CalibratedAffineTuple ι) (site : E → MPt)
    (corner : Index → ι) (ref : ι),
    let W := h1ActualAffineSkyWindowV1 P C site
    IsOpen P →
    (∀ s ∈ P, IsHoloAtlas 5 (C s).U (C s).O (C s).phi) →
    (∀ s ∈ P, IsSkyAt (C s).O (C s).phi (C s).alpha (C s).c (C s).Q (site s)) →
    (∀ a b i, IsOpen (W a b i)) →
    (∀ s ∈ P, ∀ j : Index, (s,(0,0)) ∈ W (decide (j.1 = 1)) (decide (j.2 = 1)) (corner j)) →
    (∀ s ∈ P, (s,(1,1)) ∈ W false false ref) →
    (∀ a b i k, AnalyticOnNhd ℂ (fun p => h1SkyKodRowV1 C site a b i p k) (W a b i)) →
    let μ := h1FivePointSkyPolarV1 C site corner ref
    (∀ s ∈ P, (h1SkyKodCornersV1 C site corner s).det ≠ 0 ∧
      (∀ j, ((h1SkyKodReferenceV1 C site ref s) ᵥ* (h1SkyKodCornersV1 C site corner s)⁻¹) j ≠ 0) ∧
      μ false false ref (s,(1,1)) = 1) ∧
    (∀ a b i, AnalyticOnNhd ℂ (μ a b i) (W a b i)) ∧
    (∀ s ∈ P, IsSkyLineSection (C s).O (C s).phi (C s).c ((C s).Q (site s)) (-1) (-1)
        (fun a b z i => μ a b i (s,z)) ∧
      SkyNowhereZero (C s).O ((C s).Q (site s)) (fun a b z i => μ a b i (s,z))) ∧
    ((∀ s ∈ P, IsCalibratedAffineTorsor (C s).U (C s).O (C s).phi (C s).c (C s).a) →
      (∀ a b i j, DifferentiableOn ℂ
        (fun p : E × (ℂ × ℂ) =>
          (C p.1).a i j (atlasCoord (C p.1).phi ((C p.1).Q (site p.1) a b p.2) i))
        (W a b i ∩ W a b j)) →
      H1ActualAffineSkyInputV1 P C site μ ∧
      ∃ T : Bool → Bool → ι → E × (ℂ × ℂ) → ℂ,
        (∀ a b i, AnalyticOnNhd ℂ (T a b i) (W a b i)) ∧
        (∀ s ∈ P, H1ActualAffineSkyLiftAtV1 (C s) (site s) (fun a b z i => T a b i (s,z))) ∧
        (∀ s ∈ P, H1ActualAffineSkyLiftAtV1 (C s) (site s) ((C s).tau (site s)) →
          ∀ a b z i, AtlasInChart (C s).O ((C s).Q (site s) a b z) i →
            T a b i (s,z) = (C s).tau (site s) a b z i) ∧
        (∀ s ∈ P, IsCalibratedAffineSkyLift (C s).O (C s).phi (C s).c (C s).Q (C s).a (C s).tau →
          ∃ V ∈ 𝓝 (0 : MPt), IsOpen V ∧
            (site s ∈ V → ∀ a b z i, AtlasInChart (C s).O ((C s).Q (site s) a b z) i →
              T a b i (s,z) = (C s).tau (site s) a b z i)))

end ProjectiveTwistorEinsteinGerms.Cards

end
