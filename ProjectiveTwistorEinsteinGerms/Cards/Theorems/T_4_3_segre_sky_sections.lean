module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- Multiplication by any of the four standard Segre monomials turns
a section of the contact line twisted by (-1,-1) on these very sky
charts into a section of the untwisted line. -/
def T_4_3_segre_sky_sections : Prop :=
  ∀ (ι : Type) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (s : Bool → Bool → ℂ × ℂ → ι → ℂ),
    IsSkyLineSection O φ c Q (-1) (-1) s → ∀ p : Index,
      IsSkyLineSection O φ c Q 0 0 (fun a b z j => s a b z j * nullDir (a,b) z p)

end ProjectiveTwistorEinsteinGerms.Cards
