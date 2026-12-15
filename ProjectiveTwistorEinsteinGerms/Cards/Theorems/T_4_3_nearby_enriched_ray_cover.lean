module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- A nearby-sky contact comparison with its rank-six isomorphism given
on finitely many actual cuts covering all the skies over one common
base neighborhood. All cut maps read
the same contact map, and satisfy the actual source and target
transition laws, preserving the quadratic form, selected section and
affine line. -/
def T_4_3_nearby_enriched_ray_cover : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T →
    ∀ g, RayRecovers O φ Q G H I Y T g →
    ∀ (κ : Type) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c' : κ → κ → (Fin 5 → ℂ) → ℂ) (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (G' : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H' : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I' Y' T' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T' →
      IsCanonicalRayOf Λ g (U',O',φ',α',c',Q',G',H',I',Y',T') →
      ∃ (V : ι → Set (Fin 5 → ℂ)) (W : κ → Set (Fin 5 → ℂ))
        (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (bk : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)),
        IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} ∧
        IsAtlasNbhd U' O' φ' W {q | ∃ a b z, q = Q' 0 a b z} ∧
        IsAtlasMapOn O φ O' φ' V f ∧ IsAtlasMapOn O' φ' O φ W bk ∧
        (∀ p q, AtlasMapsTo O φ O' φ' V f p q ↔ AtlasMapsTo O' φ' O φ W bk q p) ∧
        (∀ i y j, y ∈ V i → AtlasInChart O' (f (i,y)) j →
          ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, α' j (atlasCoord φ' (f (i,y)) j)
            (fderiv ℂ (fun u => atlasCoord φ' (f (i,u)) j) y v) = μ * α i y v) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
          let S := fun (a b : Bool) (z : ℂ × ℂ) =>
            Q' x (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2,(r₂ b z.2).2)
          (∀ a b z,
            AtlasMapsTo O φ O' φ' V f (Q x a b z) (S a b z) ∧
            AtlasMapsTo O' φ' O φ W bk (S a b z) (Q x a b z)) ∧
          ∀ (d : Bool × Bool) (w : ℂ × ℂ), ∃ (a b : Bool) (z : ℂ × ℂ),
            P1P1Same (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2,(r₂ b z.2).2) d.1 d.2 w ∧
            AtlasMapsTo O φ O' φ' V f (Q x a b z) (Q' x d.1 d.2 w) ∧
            AtlasMapsTo O' φ' O φ W bk (Q' x d.1 d.2 w) (Q x a b z)) ∧
        ∃ (A₀ : Type) (_ : Fintype A₀) (P : A₀ → RayIncidencePatch ι κ)
          (D : A₀ → Set (Fin 5 → ℂ))
          (C : A₀ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ),
          let i := fun a => (P a).sourceChart
          let j := fun a => (P a).targetChart
          let w := fun a => (P a).forward
          (∀ a, IsOpen (D a) ∧ D a ⊆ U (i a) ∧ ∀ y ∈ D a,
            w a y ∈ U' (j a) ∧ DifferentiableAt ℂ (w a) y ∧
            AtlasMapsTo O φ O' φ' V f (i a,y) (j a,w a y) ∧
            (∀ l k, DifferentiableAt ℂ (fun u => C a u l k) y) ∧
            (C a y).transpose * H (i a) y * C a y = H' (j a) (w a y) ∧
            (C a y).det ≠ 0 ∧ (C a y).mulVec (I' (j a) (w a y)) = I (i a) y ∧
            (∃ s : ℂ, s ≠ 0 ∧ (C a y).mulVec (T' (j a) (w a y)) = s • T (i a) y) ∧
            ∃ t : ℂ, (C a y).mulVec (Y' (j a) (w a y)) = Y (i a) y + t • T (i a) y) ∧
          (∀ a b y y', y ∈ D a → y' ∈ D b → AtlasSame O φ (i a,y) (i b,y') →
            AtlasSame O' φ' (j a,w a y) (j b,w b y') ∧
            C b y' * G' (j a) (j b) (w a y) = G (i a) (i b) y * C a y) ∧
          ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ), ∃ k y,
            y ∈ D k ∧ AtlasSame O φ (Q x a b z) (i k,y)

end ProjectiveTwistorEinsteinGerms.Cards
