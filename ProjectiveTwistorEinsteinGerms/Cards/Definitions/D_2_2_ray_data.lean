module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

/-!
# Definition 2.2, first paragraph: the data of an affine ray object (manuscript 176)

On the contact fivefold `Z` of a sky incidence: a rank-six holomorphic bundle `𝒱` with
transitions `G`, a nondegenerate quadratic form `H`, a holomorphic section `I` with
`H(I, I) = -Λ/3`, and an affine line subbundle `𝒜` (chartwise `{Y + t T}`). Conditions:
* `𝒱` is trivial on the central sky `Q_0` (six sections along `Q_0`, independent at
  every point);
* the translation line of `𝒜` restricts to `𝒪(-1,-1)` on the skies near the mark: the
  translation line twisted by `𝒪(1,1)` has a nowhere vanishing section along `Q_x`;
* every `Y ∈ 𝒜` has `H(Y, Y) = 0` and `H(I, Y) = 1`; for `Y + tT` and all `t` this is
  `H(Y,Y) = H(Y,T) = H(T,T) = 0`, `H(I,Y) = 1`, `H(I,T) = 0`.
The initial full spin lift is the marked coordinate frame of `M` (as for `𝔈_Λ`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- The data `(incidence, 𝒱, H, I, 𝒜)` satisfy the conditions of the first paragraph of
Definition 2.2 at the numerical `Λ`. -/
def IsRayData {ι : Type} (Λ : ℂ) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)) : Prop :=
  IsSkyIncidence U O φ α c Q ∧ IsHoloBundle U O φ 6 G ∧ IsBundleQuadForm U O φ G H ∧
  IsBundleSectionOn O φ G U I ∧ IsAffineLineSubbundle U O φ G Y T ∧
  (∀ i, ∀ y ∈ U i, bundleForm (H i y) (I i y) (I i y) = -Λ / 3) ∧
  (∀ i, ∀ y ∈ U i,
    bundleForm (H i y) (Y i y) (Y i y) = 0 ∧ bundleForm (H i y) (Y i y) (T i y) = 0 ∧
    bundleForm (H i y) (T i y) (T i y) = 0 ∧ bundleForm (H i y) (I i y) (Y i y) = 1 ∧
    bundleForm (H i y) (I i y) (T i y) = 0) ∧
  (∃ E : Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ),
    (∀ k, IsSkyVecSection O φ G (Q 0) 0 0 (E k)) ∧
    ∀ a b z i, AtlasInChart O (Q 0 a b z) i → LinearIndependent ℂ (fun k => E k a b z i)) ∧
  (∀ᶠ x in 𝓝 (0 : MPt), ∃ t : Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ),
    IsSkyVecSection O φ G (Q x) 1 1 t ∧ SkyNowhereZero O (Q x) t ∧
    ∀ a b z i, AtlasInChart O (Q x a b z) i →
      ∃ u : ℂ, t a b z i = u • T i (atlasCoord φ (Q x a b z) i))

end ProjectiveTwistorEinsteinGerms.Cards
