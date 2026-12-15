module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_incidence_comparison_patch
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The same comparison on both entire central skies is locally the
specified map of each genuine comparison cut, including its moving
incidence points. This retains the relation with the extra phase
data of any of the cuts constructed with the fixed radial frame. -/
def T_4_3_fixed_phase_contact_glue : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayObject Λ U O φ α c Q G H I Y T → ∀ g,
    ∀ (κ : Type) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c' : κ → κ → (Fin 5 → ℂ) → ℂ) (Q' : MPt → Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ))
    (G' : κ → κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H' : κ → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I' Y' T' : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
      IsRayObject Λ U' O' φ' α' c' Q' G' H' I' Y' T' →
      ∀ (F : Point → Matrix Index Index ℂ) (lab : κ → Bool × Bool)
        (B : MPt ≃ₗ[ℂ] MPt), F 0 = 1 →
        let Rel := fun (s : Bool × Bool) (z : ℂ × ℂ) (d : Bool × Bool) (w : ℂ × ℂ) =>
          ∃ t : ℂ, t ≠ 0 ∧ B (nullDir s z) = t • nullDir d w
        (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 a b z) i →
          ∀ (d : Bool × Bool) (w : ℂ × ℂ) (v : MPt),
            (∃ ν : ℂ, ν ≠ 0 ∧ ∀ u, metricPair (g 0) v u = ν * skyKod φ α Q 0 u a b z i) →
            (∃ t : ℂ, t ≠ 0 ∧ v = t • nullDir d w) → Rel (a,b) z d w) →
        (∀ d w, ∃ s z, Rel s z d w) →
        (∀ s z d w s' z' d' w', Rel s z d w → Rel s' z' d' w' →
          (P1P1Same s.1 s.2 z s'.1 s'.2 z' ↔ P1P1Same d.1 d.2 w d'.1 d'.2 w')) →
        (∀ (s : Bool × Bool) (z : ℂ × ℂ), ∃ P : RayIncidencePatch ι κ, P.sourceSpin = s ∧
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z) →
        (∀ (P P' : RayIncidencePatch ι κ) (z z' : ℂ × ℂ),
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P z →
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab P' z' →
          let q := Q 0 P.sourceSpin.1 P.sourceSpin.2 z
          let q' := Q 0 P'.sourceSpin.1 P'.sourceSpin.2 z'
          let y := atlasCoord φ q P.sourceChart
          let y' := atlasCoord φ q' P'.sourceChart
          ∀ᶠ u in 𝓝 (y,y'), AtlasSame O φ (P.sourceChart,u.1) (P'.sourceChart,u.2) ↔
            AtlasSame O' φ' (P.targetChart,P.forward u.1) (P'.targetChart,P'.forward u.2)) →
      ∃ (V : ι → Set (Fin 5 → ℂ)) (W : κ → Set (Fin 5 → ℂ))
        (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (bk : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)),
        IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} ∧
        IsAtlasNbhd U' O' φ' W {q | ∃ a b z, q = Q' 0 a b z} ∧
        IsAtlasMapOn O φ O' φ' V f ∧ IsAtlasMapOn O' φ' O φ W bk ∧
        (∀ p q, AtlasMapsTo O φ O' φ' V f p q ↔ AtlasMapsTo O' φ' O φ W bk q p) ∧
        (∀ i y j, y ∈ V i → AtlasInChart O' (f (i,y)) j →
          ∃ μ : ℂ, μ ≠ 0 ∧ ∀ v, α' j (atlasCoord φ' (f (i,y)) j)
            (fderiv ℂ (fun u => atlasCoord φ' (f (i,u)) j) y v) = μ * α i y v) ∧
        (∀ (s : Bool × Bool) (z : ℂ × ℂ), ∃ (d : Bool × Bool) (w : ℂ × ℂ) (t : ℂ), t ≠ 0 ∧
          B (nullDir s z) = t • nullDir d w ∧
          AtlasMapsTo O φ O' φ' V f (Q 0 s.1 s.2 z) (Q' 0 d.1 d.2 w)) ∧
        (∀ (d : Bool × Bool) (w : ℂ × ℂ), ∃ (s : Bool × Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 ∧
          B (nullDir s z) = t • nullDir d w ∧
          AtlasMapsTo O' φ' O φ W bk (Q' 0 d.1 d.2 w) (Q 0 s.1 s.2 z)) ∧
        ∀ (p : RayIncidencePatch ι κ) (z : ℂ × ℂ),
          IsRayIncidencePatchAt g U O φ α Q U' O' φ' α' Q' F lab p z →
          ∀ᶠ u in 𝓝 ((0 : MPt),z), let q := Q u.1 p.sourceSpin.1 p.sourceSpin.2 u.2
            AtlasMapsTo O φ O' φ' V f q (p.targetChart,p.forward (atlasCoord φ q p.sourceChart))

end ProjectiveTwistorEinsteinGerms.Cards
