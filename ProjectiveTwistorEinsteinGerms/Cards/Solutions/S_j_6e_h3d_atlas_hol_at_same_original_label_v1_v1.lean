module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_atlas_hol_at_same_original_label_v1

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

theorem S_j_6e_h3d_atlas_hol_at_same_original_label_v1_v1 :
    T_j_6e_h3d_atlas_hol_at_same_original_label_v1 := by
  intro E ι _ _ n U O φ f y i j hAtlas hHol hJ
  let g := fun z => atlasCoord φ (f z) i
  have hI : AtlasInChart O (f y) i := hHol.1.self_of_nhds
  have hgi : g y ∈ O i (f y).1 := hAtlas.2.2.2.2.1 (f y).1 i hI
  have hBack : φ i (f y).1 (g y) = (f y).2 :=
    hAtlas.2.2.2.2.2.1 (f y).1 i (f y).2 hI
  have hgj : g y ∈ O i j :=
    (hAtlas.2.2.2.2.2.2.1 i (f y).1 j (g y) hgi (by rw [hBack]; exact hJ)).1
  have hDiffG : DifferentiableAt ℂ g y := hHol.2
  have hEvG : ∀ᶠ z in 𝓝 y, g z ∈ O i j :=
    hDiffG.continuousAt.preimage_mem_nhds ((hAtlas.2.1 i j).1.mem_nhds hgj)
  have hEv : ∀ᶠ z in 𝓝 y, AtlasSame O φ (f z) (j,φ i j (g z)) := by
    filter_upwards [hHol.1,hEvG] with z hz hgz
    have hTri := hAtlas.2.2.2.2.2.2.1 (f z).1 i j (f z).2 hz hgz
    exact ⟨hTri.1,hTri.2.symm⟩
  refine ⟨hEv.mono (fun _ h => h.1), ?_⟩
  have hd : DifferentiableAt ℂ (φ i j) (g y) :=
    (hAtlas.2.2.2.1 i j).differentiableAt ((hAtlas.2.1 i j).1.mem_nhds hgj)
  have he : (φ i j ∘ g) =ᶠ[𝓝 y] (fun z => atlasCoord φ (f z) j) :=
    hEv.mono (fun _ h => h.2.symm)
  exact (hd.comp y hDiffG).congr_of_eventuallyEq he.symm

end ProjectiveTwistorEinsteinGerms.Cards
end
