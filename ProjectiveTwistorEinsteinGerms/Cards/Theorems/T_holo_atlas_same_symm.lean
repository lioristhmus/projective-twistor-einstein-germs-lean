module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Internal auxiliary card (Definition 2.2, holomorphic atlas): for a holomorphic atlas
`IsHoloAtlas n U O φ`, the chart-point relation `AtlasSame O φ` is symmetric. -/
def T_holo_atlas_same_symm : Prop :=
  ∀ {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)},
    IsHoloAtlas n U O φ →
    ∀ {x y : ι × (Fin n → ℂ)}, AtlasSame O φ x y → AtlasSame O φ y x

end ProjectiveTwistorEinsteinGerms.Cards
