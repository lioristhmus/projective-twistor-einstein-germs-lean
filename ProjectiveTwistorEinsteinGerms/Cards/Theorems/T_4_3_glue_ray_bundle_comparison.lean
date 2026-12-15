module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_ray_bundle_map
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Compatible rank-six identifications on open cuts produce one bundle
map over the given atlas map. It is expressed in the original atlas
pair, through any cut containing the source point. -/
def T_4_3_glue_ray_bundle_comparison : Prop :=
  ∀ (ι κ A : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (G' : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H' : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I' Y' T' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
    (V : ι → Set (Fin 5 → ℂ)) (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ))
    (i : A → ι) (j : A → κ) (D : A → Set (Fin 5 → ℂ)) (w : A → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (C : A → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ),
    IsHoloAtlas 5 U O φ → IsHoloAtlas 5 U' O' φ' →
    IsHoloBundle U O φ 6 G → IsHoloBundle U' O' φ' 6 G' →
    IsBundleQuadForm U O φ G H → IsBundleQuadForm U' O' φ' G' H' →
    IsBundleSectionOn O φ G U I → IsBundleSectionOn O' φ' G' U' I' →
    IsAffineLineSubbundle U O φ G Y T → IsAffineLineSubbundle U' O' φ' G' Y' T' →
    (∀ k, IsOpen (V k)) → IsAtlasMapOn O φ O' φ' V f → (∀ a, IsOpen (D a)) →
    (∀ a y, y ∈ D a → DifferentiableAt ℂ (w a) y ∧
      AtlasMapsTo O φ O' φ' V f (i a,y) (j a,w a y) ∧
      (∀ l k, DifferentiableAt ℂ (fun u => C a u l k) y) ∧
      IsRayFiberMap (C a y) (H' (j a) (w a y)) (H (i a) y)
        (I' (j a) (w a y)) (Y' (j a) (w a y)) (T' (j a) (w a y))
        (I (i a) y) (Y (i a) y) (T (i a) y)) →
    (∀ a b y y', y ∈ D a → y' ∈ D b → AtlasSame O φ (i a,y) (i b,y') →
      AtlasSame O' φ' (j a,w a y) (j b,w b y') ∧
      C b y' * G' (j a) (j b) (w a y) = G (i a) (i b) y * C a y) →
    (∀ k y, y ∈ V k → ∃ a, AtlasPatchContains O φ i D a (k,y)) →
    ∃ B, IsRayBundleComparisonOn O φ O' φ' G H I Y T G' H' I' Y' T' V f B ∧
      ∀ k l y a, y ∈ V k → AtlasInChart O' (f (k,y)) l → AtlasPatchContains O φ i D a (k,y) →
        let u := φ k (i a) y
        B k l y = G' (j a) l (w a u) * (C a u)⁻¹ * G k (i a) y

end ProjectiveTwistorEinsteinGerms.Cards
