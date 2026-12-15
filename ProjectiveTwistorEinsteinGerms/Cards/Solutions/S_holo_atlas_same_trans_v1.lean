module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import Mathlib.Topology.Sequences

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter
open scoped Topology

theorem S_holo_atlas_same_trans_v1.main {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (atlas : IsHoloAtlas n U O φ)
    {x y z : ι × (Fin n → ℂ)} (xy : AtlasSame O φ x y) (yz : AtlasSame O φ y z) :
    AtlasSame O φ x z := by
  obtain ⟨hx,ex⟩ := xy
  obtain ⟨hy,ey⟩ := yz
  obtain ⟨inside,eq⟩ := atlas.2.2.2.2.2.2.1 x.1 y.1 z.1 x.2 hx (by rwa [ex])
  exact ⟨inside,eq.symm.trans (by rwa [ex])⟩

theorem S_holo_atlas_same_trans_v1 : T_holo_atlas_same_trans := by
  unfold T_holo_atlas_same_trans
  exact @S_holo_atlas_same_trans_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
