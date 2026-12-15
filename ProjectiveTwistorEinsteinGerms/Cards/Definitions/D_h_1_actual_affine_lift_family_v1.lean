module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- The joint domain of the original chart label, pulled back by the actual sky family. -/
def h1ActualAffineSkyWindowV1 {E ι : Type}
    (P : Set E) (C : E → CalibratedAffineTuple ι) (site : E → MPt)
    (a b : Bool) (i : ι) : Set (E × (ℂ × ℂ)) :=
  {p | p.1 ∈ P ∧ AtlasInChart (C p.1).O ((C p.1).Q (site p.1) a b p.2) i}

/-- Local input for the relative D.7 construction on the given varying contact atlas.
The transition coefficients and polarization are read in the original charts. -/
structure H1ActualAffineSkyInputV1 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Set E) (C : E → CalibratedAffineTuple ι) (site : E → MPt)
    (μ : Bool → Bool → ι → E × (ℂ × ℂ) → ℂ) : Prop where
  open_base : IsOpen P
  atlas : ∀ s ∈ P, IsHoloAtlas 5 (C s).U (C s).O (C s).phi
  compatible : ∀ s ∈ P, IsSkyChartCompatible (C s).O (C s).phi ((C s).Q (site s))
  torsor : ∀ s ∈ P, IsCalibratedAffineTorsor (C s).U (C s).O (C s).phi (C s).c (C s).a
  open_window : ∀ a b i, IsOpen (h1ActualAffineSkyWindowV1 P C site a b i)
  shift_an : ∀ a b i j, DifferentiableOn ℂ
    (fun p : E × (ℂ × ℂ) =>
      (C p.1).a i j (atlasCoord (C p.1).phi ((C p.1).Q (site p.1) a b p.2) i))
    (h1ActualAffineSkyWindowV1 P C site a b i ∩ h1ActualAffineSkyWindowV1 P C site a b j)
  polar_an : ∀ a b i, DifferentiableOn ℂ (μ a b i) (h1ActualAffineSkyWindowV1 P C site a b i)
  polar : ∀ s ∈ P, IsSkyLineSection (C s).O (C s).phi (C s).c ((C s).Q (site s)) (-1) (-1)
    (fun a b z i => μ a b i (s,z))
  polar_nonzero : ∀ s ∈ P, SkyNowhereZero (C s).O ((C s).Q (site s))
    (fun a b z i => μ a b i (s,z))

/-- Affine lift equations in the actual visible frame of one entire sky. -/
structure H1ActualAffineSkyLiftAtV1 {ι : Type} (C : CalibratedAffineTuple ι) (x : MPt)
    (τ : Bool → Bool → (ℂ × ℂ) → ι → ℂ) : Prop where
  holo : ∀ a b i, DifferentiableOn ℂ (fun z => τ a b z i)
    {z | AtlasInChart C.O (C.Q x a b z) i}
  first : ∀ b z i, z.1 ≠ 0 → AtlasInChart C.O (C.Q x false b z) i →
    τ false b z i = τ true b (z.1⁻¹,z.2) i
  second : ∀ a z i, z.2 ≠ 0 → AtlasInChart C.O (C.Q x a false z) i →
    τ a false z i = τ a true (z.1,z.2⁻¹) i
  overlap : ∀ a b z i j, AtlasInChart C.O (C.Q x a b z) i →
    AtlasInChart C.O (C.Q x a b z) j →
    let y := atlasCoord C.phi (C.Q x a b z) i
    τ a b z j = (C.c i j y)⁻¹ * τ a b z i + C.a i j y

end ProjectiveTwistorEinsteinGerms.Cards

end
