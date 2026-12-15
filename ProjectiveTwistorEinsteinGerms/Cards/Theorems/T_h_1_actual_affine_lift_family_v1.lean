module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_actual_affine_lift_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- Relative D.7 lift on the original open cover. Its restriction to a valid old lift
agrees chartwise with the original cut, including every visible redundant chart. -/
def T_h_1_actual_affine_lift_family_v1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (C : E → CalibratedAffineTuple ι) (site : E → MPt)
    (μ : Bool → Bool → ι → E × (ℂ × ℂ) → ℂ),
    H1ActualAffineSkyInputV1 P C site μ →
    ∃ T : Bool → Bool → ι → E × (ℂ × ℂ) → ℂ,
      (∀ a b i, DifferentiableOn ℂ (T a b i) (h1ActualAffineSkyWindowV1 P C site a b i)) ∧
      (∀ s ∈ P, H1ActualAffineSkyLiftAtV1 (C s) (site s) (fun a b z i => T a b i (s,z))) ∧
      (∀ s ∈ P, H1ActualAffineSkyLiftAtV1 (C s) (site s) ((C s).tau (site s)) →
        ∀ a b z i, AtlasInChart (C s).O ((C s).Q (site s) a b z) i →
          T a b i (s,z) = (C s).tau (site s) a b z i) ∧
      (∀ s ∈ P, IsCalibratedAffineSkyLift (C s).O (C s).phi (C s).c (C s).Q (C s).a (C s).tau →
        ∃ V ∈ 𝓝 (0 : MPt), IsOpen V ∧
          (site s ∈ V → ∀ a b z i, AtlasInChart (C s).O ((C s).Q (site s) a b z) i →
            T a b i (s,z) = (C s).tau (site s) a b z i))

end ProjectiveTwistorEinsteinGerms.Cards

end
