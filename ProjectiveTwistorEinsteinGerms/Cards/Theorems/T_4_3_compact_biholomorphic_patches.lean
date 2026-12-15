module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

/-- Shrink a finite collection of compact sky patches simultaneously,
retain exactly their open images, and obtain on them biconditional
compatibility and mutually inverse holomorphic coordinate maps. -/
def T_4_3_compact_biholomorphic_patches : Prop :=
  ∀ (ι κ A : Type) [Fintype A] (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (U' : κ → Set (Fin 5 → ℂ))
    (O' : κ → κ → Set (Fin 5 → ℂ)) (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (i : A → ι) (j : A → κ) (K D : A → Set (Fin 5 → ℂ))
    (f k : A → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    (∀ a, IsCompact (K a) ∧ IsOpen (D a) ∧ K a ⊆ D a ∧ D a ⊆ U (i a) ∧
      DifferentiableOn ℂ (f a) (D a) ∧ ∀ x ∈ D a, f a x ∈ U' (j a) ∧ k a (f a x) = x ∧
        DifferentiableAt ℂ (k a) (f a x) ∧ ∀ᶠ z in 𝓝 (f a x), f a (k a z) = z) →
    (∀ a b, ∀ x ∈ K a, ∀ y ∈ K b, ∀ᶠ u in 𝓝 (x,y),
      AtlasSame O φ (i a,u.1) (i b,u.2) ↔ AtlasSame O' φ' (j a,f a u.1) (j b,f b u.2)) →
    ∃ W W' : A → Set (Fin 5 → ℂ),
      (∀ a, K a ⊆ W a ∧ W a ⊆ D a ∧ W' a = f a '' W a) ∧
      (∀ a, IsOpen (W a) ∧ W a ⊆ U (i a) ∧ DifferentiableOn ℂ (f a) (W a) ∧
        IsOpen (W' a) ∧ W' a ⊆ U' (j a) ∧ DifferentiableOn ℂ (k a) (W' a)) ∧
      (∀ a x, x ∈ W a → f a x ∈ W' a ∧ k a (f a x) = x) ∧
      (∀ a z, z ∈ W' a → k a z ∈ W a ∧ f a (k a z) = z) ∧
      ∀ a b x y, x ∈ W a → y ∈ W b →
        (AtlasSame O φ (i a,x) (i b,y) ↔ AtlasSame O' φ' (j a,f a x) (j b,f b y))

end ProjectiveTwistorEinsteinGerms.Cards
