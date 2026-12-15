module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

/-- On a product neighbourhood in the original correspondence, a
specified comparison patch supplies honest open chart domains, its
contact pullback and the same inverse near every image. -/
def T_4_3_incidence_patch_domains : Prop :=
  ∀ (ι κ : Type) (g : MetricField) (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (F : Point → Matrix Index Index ℂ) (lab : κ → Bool × Bool)
    (P : RayIncidencePatch ι κ) (z : ℂ × ℂ),
    IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z →
    let i := P.sourceChart
    let j := P.targetChart
    let s := P.sourceSpin
    let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 s.1 s.2 u.2) i
    let f := P.forward
    let k := P.backward
    ∃ (D : Set (Fin 5 → ℂ)) (N : Set (MPt × (ℂ × ℂ))),
      IsOpen D ∧ D ⊆ U i ∧ DifferentiableOn ℂ f D ∧
      (∀ x ∈ D, f x ∈ U' j ∧ k (f x) = x ∧ DifferentiableAt ℂ k (f x) ∧
        (∀ᶠ w in 𝓝 (f x), f (k w) = w) ∧
        ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, α' j (f x) (fderiv ℂ f x v) = μ * α i x v) ∧
      IsOpen N ∧ ((0 : MPt),z) ∈ N ∧ ContinuousOn q N ∧
      ∀ u ∈ N, q u ∈ D ∧ AtlasSame O φ (Q u.1 s.1 s.2 u.2) (i,q u) ∧
        IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P u.2

end ProjectiveTwistorEinsteinGerms.Cards
