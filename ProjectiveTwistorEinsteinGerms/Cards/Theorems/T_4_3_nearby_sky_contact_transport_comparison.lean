module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_canonical_ray_tractor_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The comparison of nearby complete ordered skies, constructed by the
same phase cuts as the nearby-sky contact proof. It retains their common
geodesic and tractor transport and records the restriction of that same
forward contact map to every actual source cut. -/
def T_4_3_nearby_sky_contact_transport_comparison : Prop :=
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
      ∃ (lab : κ ≃ Bool × Bool) (F : Point → Matrix Index Index ℂ)
        (γ : Point → Point → ℂ → Point)
        (transport : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ r r₁ K Tm : ℝ),
        0 < r₁ ∧ 5 * r₁ ≤ r ∧ 3 * r ≤ Tm ∧ r < ρ ∧ 0 < K ∧
        IsRadialFrameOn g r F ∧ IsGeodesicFlowOn g r K Tm γ ∧
        (∀ x : Point, ‖x‖ < ρ → (∀ i j, AnalyticAt ℂ (fun y => g y i j) x) ∧
          (∀ i j, g x i j = g x j i) ∧ (g x).det ≠ 0) ∧
        (∀ d x z, ‖x‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
          ‖(F x).mulVec (nullDir d z)‖ < K) ∧
        (∀ j, U' j = canonChart r (lab j)) ∧
        (∀ i j w w', w ∈ U' i → w' ∈ U' j →
          (AtlasSame O' φ' (i,w) (j,w') ↔ ∃ b τ, canonHitAt F γ Tm
            (hitBase (lab i) w) (canonDir F (lab i) w) (lab j) w' b τ)) ∧
        IsCanonicalRayTractorAtlas Λ g lab F γ transport r K Tm U' O' φ' c' G' H' I' Y' T' ∧
        (∀ (s : Bool × Bool) (z : ℂ × ℂ), ∃ P : RayIncidencePatch ι κ, P.sourceSpin = s ∧
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z) ∧
        (∀ (P P' : RayIncidencePatch ι κ) (z z' : ℂ × ℂ),
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z →
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P' z' →
          let q := Q 0 P.sourceSpin.1 P.sourceSpin.2 z
          let q' := Q 0 P'.sourceSpin.1 P'.sourceSpin.2 z'
          let y := atlasCoord φ q P.sourceChart
          let y' := atlasCoord φ q' P'.sourceChart
          ∀ᶠ u in 𝓝 (y,y'), AtlasSame O φ (P.sourceChart,u.1) (P'.sourceChart,u.2) ↔
            AtlasSame O' φ' (P.targetChart,P.forward u.1) (P'.targetChart,P'.forward u.2)) ∧
        ∃ (V : ι → Set (Fin 5 → ℂ)) (W : κ → Set (Fin 5 → ℂ))
          (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (bk : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)),
          IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} ∧
          IsAtlasNbhd U' O' φ' W {q | ∃ a b z, q = Q' 0 a b z} ∧
          IsAtlasMapOn O φ O' φ' V f ∧ IsAtlasMapOn O' φ' O φ W bk ∧
          (∀ p q, AtlasMapsTo O φ O' φ' V f p q ↔ AtlasMapsTo O' φ' O φ W bk q p) ∧
          (∀ i y j, y ∈ V i → AtlasInChart O' (f (i,y)) j →
            ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, α' j (atlasCoord φ' (f (i,y)) j)
              (fderiv ℂ (fun u => atlasCoord φ' (f (i,u)) j) y v) = μ * α i y v) ∧
          (∀ (P : RayIncidencePatch ι κ) (z : ℂ × ℂ),
            IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z →
            let y₀ := atlasCoord φ (Q 0 P.sourceSpin.1 P.sourceSpin.2 z) P.sourceChart
            ∀ᶠ y in 𝓝 y₀, AtlasMapsTo O φ O' φ' V f (P.sourceChart,y)
              (P.targetChart,P.forward y)) ∧
          ∀ᶠ x in 𝓝 (0 : MPt), ∃ r₁ r₂ : Bool → ℂ → Bool × ℂ,
            let S := fun (a b : Bool) (z : ℂ × ℂ) =>
              Q' x (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2,(r₂ b z.2).2)
            (∀ a b z,
              AtlasMapsTo O φ O' φ' V f (Q x a b z) (S a b z) ∧
              AtlasMapsTo O' φ' O φ W bk (S a b z) (Q x a b z)) ∧
            ∀ (d : Bool × Bool) (w : ℂ × ℂ), ∃ (a b : Bool) (z : ℂ × ℂ),
              P1P1Same (r₁ a z.1).1 (r₂ b z.2).1 ((r₁ a z.1).2,(r₂ b z.2).2) d.1 d.2 w ∧
              AtlasMapsTo O φ O' φ' V f (Q x a b z) (Q' x d.1 d.2 w) ∧
              AtlasMapsTo O' φ' O φ W bk (Q' x d.1 d.2 w) (Q x a b z)

end ProjectiveTwistorEinsteinGerms.Cards
