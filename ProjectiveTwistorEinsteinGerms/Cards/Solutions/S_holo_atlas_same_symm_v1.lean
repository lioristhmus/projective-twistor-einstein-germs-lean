module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import Mathlib.Topology.Sequences

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

theorem S_holo_atlas_same_symm_v1.main {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (atlas : IsHoloAtlas n U O φ)
    {x y : ι × (Fin n → ℂ)} (same : AtlasSame O φ x y) : AtlasSame O φ y x := by
  obtain ⟨inside,eq⟩ := same
  refine ⟨?_,?_⟩
  · rw [← eq]
    exact atlas.2.2.2.2.1 x.1 y.1 inside
  · rw [← eq]
    exact atlas.2.2.2.2.2.1 x.1 y.1 x.2 inside

theorem S_holo_atlas_same_symm_v1 : T_holo_atlas_same_symm := by
  unfold T_holo_atlas_same_symm
  exact @S_holo_atlas_same_symm_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
