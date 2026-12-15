module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_bundle_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A rank-six fiber map preserving the form, selected section and affine line.
The arguments before the primes are the source fiber data. -/
def IsRayFiberMap (B H H' : Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T I' Y' T' : Fin 6 → ℂ) : Prop :=
  B.transpose * H' * B = H ∧ B.det ≠ 0 ∧ B.mulVec I = I' ∧
    (∃ s : ℂ, s ≠ 0 ∧ B.mulVec T = s • T') ∧
    ∃ t : ℂ, B.mulVec Y = Y' + t • T'

/-- The bundle clauses of the fixed-mark comparison on a chartwise neighborhood. -/
def IsRayBundleComparisonOn {ι κ : Type}
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (O' : κ → κ → Set (Fin 5 → ℂ)) (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (G' : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H' : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I' Y' T' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V : ι → Set (Fin 5 → ℂ)) (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (B : ι → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) : Prop :=
  (∀ i j a b, DifferentiableOn ℂ (fun y => B i j y a b)
    {y | y ∈ V i ∧ AtlasInChart O' (f (i,y)) j}) ∧
  (∀ i i₂ j j₂ y y₂, y ∈ V i → y₂ ∈ V i₂ →
    AtlasSame O φ (i,y) (i₂,y₂) → AtlasInChart O' (f (i,y)) j →
    AtlasInChart O' (f (i₂,y₂)) j₂ →
    B i₂ j₂ y₂ * G i i₂ y = G' j j₂ (atlasCoord φ' (f (i,y)) j) * B i j y) ∧
  ∀ i j y, y ∈ V i → AtlasInChart O' (f (i,y)) j →
    let y' := atlasCoord φ' (f (i,y)) j
    IsRayFiberMap (B i j y) (H i y) (H' j y') (I i y) (Y i y) (T i y)
      (I' j y') (Y' j y') (T' j y')

/-- A point belongs to a patch domain when its coordinates in that patch's
source chart belong to the given open set. -/
def AtlasPatchContains {ι A : Type} {n : ℕ}
    (O : ι → ι → Set (Fin n → ℂ)) (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (i : A → ι) (D : A → Set (Fin n → ℂ)) (a : A) (p : ι × (Fin n → ℂ)) : Prop :=
  AtlasInChart O p (i a) ∧ atlasCoord φ p (i a) ∈ D a

end ProjectiveTwistorEinsteinGerms.Cards
