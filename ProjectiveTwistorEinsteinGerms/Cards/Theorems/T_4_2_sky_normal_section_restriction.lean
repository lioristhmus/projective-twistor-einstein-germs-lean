module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_on
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open scoped Classical

/-- Restriction of actual normal sections has the identity and composition laws.
On the whole sky these are exactly the global normal sections when evaluated at visible indices. -/
def T_4_2_sky_normal_section_restriction : Prop :=
  ∀ (ι : Type) (O : ι → ι → Set (Fin 5 → ℂ)) φ σ,
    let G := ∀ a b z A, (Fin 5 → ℂ) ⧸ skyTangentRange φ σ a b z A
    let full : SkyOpenPatch := ⟨fun _ _ => univ,fun _ _ => isOpen_univ,fun _ => Iff.rfl⟩
    let cut (W : SkyOpenPatch) (s : G) := fun a b z A =>
      if z ∈ W.domain a b ∧ AtlasInChart O (σ a b z) A then s a b z A else 0
    (∀ (W V : SkyOpenPatch) (s : G), (∀ a b, V.domain a b ⊆ W.domain a b) →
      IsSkyNormalOn O φ σ W s → IsSkyNormalOn O φ σ V (cut V s)) ∧
    (∀ (W : SkyOpenPatch) (s : G), IsSkyNormalOn O φ σ W s → cut W s = s) ∧
    (∀ (V U : SkyOpenPatch) (s : G), (∀ a b, U.domain a b ⊆ V.domain a b) →
      cut U (cut V s) = cut U s) ∧
    (∀ s : G, IsSkyNormalSection O φ σ s ↔ IsSkyNormalOn O φ σ full (cut full s))
end ProjectiveTwistorEinsteinGerms.Cards
