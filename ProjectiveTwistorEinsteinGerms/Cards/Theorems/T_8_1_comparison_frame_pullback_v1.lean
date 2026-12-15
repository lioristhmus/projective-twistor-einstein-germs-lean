module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_1_prop81_interfaces_v1

/-!
# Frame Independence and Comparison Frame Pullback (`T_8_1_comparison_frame_pullback_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving:
1. For any ray data `IsRayData` and any two reconstruction frames near `0`, both the canonical
   position section `X = ∑ ξ_k E_k` and the soldering image `e_θ(v) = ∑ rayTheta_k(v) E_k` are
   strictly independent of the choice of frame.
2. For any comparison `IsRayComparisonT S₁ S₂ h` between ray objects and any reconstruction
   frames of `S₁` and `S₂`, the bundle map `B i j y` intertwines `X₁` with `X₂` and `e_θ¹(v)`
   with `e_θ²(Dψ_x v)`, while the contact Kodaira covectors satisfy
   `skyKod₂(ψ x, Dψ_x v) = d i j y * skyKod₁(x, v)` with the unique holomorphic contact
   multiplier `d i j` on `{y ∈ V i | AtlasInChart O₂ (f (i, y)) j}`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Frame independence of `X` and `e_θ`, together with bundle-map intertwining of `X`, `e_θ`,
and the exact contact-multiplier Kodaira chain under any `IsRayComparisonT S₁ S₂ h`. -/
def T_8_1_comparison_frame_pullback_v1 : Prop :=
  -- (1) Frame independence of `X = ∑ ξ E` and `e_θ(v) = ∑ rayTheta E`
  (∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
      (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
      (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
      (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
      (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayData Λ U O φ α c Q G H I Y T →
    ∀ (E E' : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
      (A A' : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
      (ιI ξ ιI' ξ' : MPt → (Fin 6 → ℂ)) (Hm Hm' : MPt → Matrix (Fin 6) (Fin 6) ℂ),
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x) →
      (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O φ Q G H I Y T E' A' ιI' ξ' Hm' x) →
      ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
        AtlasInChart O (Q x a b z) i →
        (∑ k, ξ' x k • E' x k a b z i) = (∑ k, ξ x k • E x k a b z i) ∧
        ∀ v : MPt,
          (∑ k, rayTheta A' ξ' x v k • E' x k a b z i) =
            (∑ k, rayTheta A ξ x v k • E x k a b z i)) ∧
  -- (2) Comparison intertwining of `X`, `e_θ`, and exact `d i j` Kodaira chain
  (∀ (Λ : ℂ) (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ) (h : RayHom ι κ),
    IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ → IsRayComparisonT S₁ S₂ h →
    match S₁, S₂, h with
    | (_, O₁, φ₁, α₁, _, Q₁, G₁, H₁, I₁, Y₁, T₁),
      (_, O₂, φ₂, α₂, _, Q₂, G₂, H₂, I₂, Y₂, T₂),
      (ψ, V, _, f, _, B) =>
      ∀ (E₁ : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
        (A₁ : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
        (ιI₁ ξ₁ : MPt → (Fin 6 → ℂ)) (Hm₁ : MPt → Matrix (Fin 6) (Fin 6) ℂ)
        (E₂ : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → κ → (Fin 6 → ℂ))
        (A₂ : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
        (ιI₂ ξ₂ : MPt → (Fin 6 → ℂ)) (Hm₂ : MPt → Matrix (Fin 6) (Fin 6) ℂ),
        (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₁ φ₁ Q₁ G₁ H₁ I₁ Y₁ T₁ E₁ A₁ ιI₁ ξ₁ Hm₁ x) →
        (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O₂ φ₂ Q₂ G₂ H₂ I₂ Y₂ T₂ E₂ A₂ ιI₂ ξ₂ Hm₂ x) →
        ∀ (i : ι) (j : κ) (d : (Fin 5 → ℂ) → ℂ),
          (∀ y, y ∈ V i → AtlasInChart O₂ (f (i, y)) j →
            let K := fun w => atlasCoord φ₂ (f (i, w)) j
            d y ≠ 0 ∧ ∀ w, α₂ j (K y) (fderiv ℂ K y w) = d y * α₁ i y w) →
          ∀ᶠ x in 𝓝 (0 : MPt), ∀ (a b : Bool) (z : ℂ × ℂ),
            AtlasInChart O₁ (Q₁ x a b z) i →
            let y := atlasCoord φ₁ (Q₁ x a b z) i
            y ∈ V i → AtlasInChart O₂ (f (i, y)) j →
            ∃ (a' b' : Bool) (z' : ℂ × ℂ),
              AtlasSame O₂ φ₂ (f (i, y)) (Q₂ (ψ x) a' b' z') ∧
              AtlasInChart O₂ (Q₂ (ψ x) a' b' z') j ∧
              (B i j y).mulVec (∑ k, ξ₁ x k • E₁ x k a b z i) =
                (∑ k, ξ₂ (ψ x) k • E₂ (ψ x) k a' b' z' j) ∧
              (∀ v : MPt,
                (B i j y).mulVec (∑ k, rayTheta A₁ ξ₁ x v k • E₁ x k a b z i) =
                  (∑ k, rayTheta A₂ ξ₂ (ψ x) (fderiv ℂ ψ x v) k • E₂ (ψ x) k a' b' z' j)) ∧
              ∀ v : MPt,
                skyKod φ₂ α₂ Q₂ (ψ x) (fderiv ℂ ψ x v) a' b' z' j =
                  d y * skyKod φ₁ α₁ Q₁ x v a b z i)

end ProjectiveTwistorEinsteinGerms.Cards

end
