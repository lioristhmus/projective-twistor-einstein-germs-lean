module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

/-- Internal auxiliary card (separation in a holomorphic atlas): let `Q : E × L → ι × ℂⁿ` be
chart-holomorphic near every `(x, w)` with `w` in a compact set `K`, and suppose no `Q (x, w)`
with `w ∈ K` is atlas-equal to the valid chart point `(i, z)`. Then on a neighborhood of
`(x, z)`, no `Q (p.1, w)` with `w ∈ K` is atlas-equal to `(i, p.2)`. -/
def T_4_2_compact_labels_avoid_atlas_point : Prop :=
  ∀ {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)},
    IsHoloAtlas n U O φ →
    ∀ {E L : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [NormedAddCommGroup L] [NormedSpace ℂ L]
      (Q : E × L → ι × (Fin n → ℂ)) (K : Set L), IsCompact K →
    ∀ (x : E) (i : ι) (z : Fin n → ℂ), z ∈ U i →
    (∀ w ∈ K, ∃ j, IsAtlasHolAt O φ Q (x,w) j) →
    (∀ w ∈ K, ¬ AtlasSame O φ (Q (x,w)) (i,z)) →
    ∀ᶠ p in 𝓝 (x,z), ∀ w ∈ K, ¬ AtlasSame O φ (Q (p.1,w)) (i,p.2)

end ProjectiveTwistorEinsteinGerms.Cards
