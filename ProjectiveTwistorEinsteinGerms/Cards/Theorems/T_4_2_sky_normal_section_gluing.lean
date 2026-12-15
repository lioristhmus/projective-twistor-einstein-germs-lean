module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_on
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- Compatible holomorphic sections of the actual normal quotients on any open cover
of a sky patch glue there to exactly one section, including for the empty cover. -/
def T_4_2_sky_normal_section_gluing : Prop :=
  ∀ (ι κ : Type) (O : ι → ι → Set (Fin 5 → ℂ)) φ σ (W : SkyOpenPatch) (U : κ → SkyOpenPatch),
    (∀ a b z, z ∈ W.domain a b ↔ ∃ i, z ∈ (U i).domain a b) →
    ∀ (s : κ → ∀ a b z A, (Fin 5 → ℂ) ⧸ skyTangentRange φ σ a b z A),
      (∀ i, IsSkyNormalOn O φ σ (U i) (s i)) →
      (∀ i j a b z, z ∈ (U i).domain a b → z ∈ (U j).domain a b →
        ∀ A, s i a b z A = s j a b z A) →
      ∃! t, IsSkyNormalOn O φ σ W t ∧
        ∀ i a b z, z ∈ (U i).domain a b → ∀ A, t a b z A = s i a b z A
end ProjectiveTwistorEinsteinGerms.Cards
