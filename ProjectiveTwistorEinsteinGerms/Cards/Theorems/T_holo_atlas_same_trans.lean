module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (Definition 2.2, holomorphic atlas): for a holomorphic atlas
`IsHoloAtlas n U O φ`, the chart-point relation `AtlasSame O φ` is transitive. -/
def T_holo_atlas_same_trans : Prop :=
  ∀ {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)},
    IsHoloAtlas n U O φ →
    ∀ {x y z : ι × (Fin n → ℂ)}, AtlasSame O φ x y → AtlasSame O φ y z → AtlasSame O φ x z

end ProjectiveTwistorEinsteinGerms.Cards
