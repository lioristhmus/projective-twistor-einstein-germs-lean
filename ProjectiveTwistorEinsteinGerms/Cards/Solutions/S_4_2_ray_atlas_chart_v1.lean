module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Near `y` the point stays in the chart `j` and its chart-`j` coordinates stay in the open
overlap `O j i` (they are there at `y` by the inverse and cocycle laws); the cocycle law then puts
`f y'` in the chart `i` with coordinates `φ j i` of the chart-`j` ones, which are differentiable. -/
theorem S_4_2_ray_atlas_chart_v1 : T_4_2_ray_atlas_chart := by
  unfold T_4_2_ray_atlas_chart
  intro E _ _ ι n U O φ f y i j hA hj hi
  obtain ⟨-, hOpen, -, hdiff, hmaps, hinv, hcoc, -⟩ := hA
  obtain ⟨hev, hd⟩ := hj
  have hyj : (f y).2 ∈ O (f y).1 j := hev.self_of_nhds
  have hmem : atlasCoord φ (f y) j ∈ O j i := by
    have h1 : φ (f y).1 j (f y).2 ∈ O j (f y).1 := hmaps (f y).1 j hyj
    have h2 := hcoc j (f y).1 i (φ (f y).1 j (f y).2) h1
      (by rw [hinv (f y).1 j (f y).2 hyj]; exact hi)
    exact h2.1
  have hev2 : ∀ᶠ y' in 𝓝 y, atlasCoord φ (f y') j ∈ O j i :=
    hd.continuousAt.preimage_mem_nhds ((hOpen j i).1.mem_nhds hmem)
  have hev3 : ∀ᶠ y' in 𝓝 y, AtlasInChart O (f y') i ∧
      atlasCoord φ (f y') i = φ j i (atlasCoord φ (f y') j) := by
    filter_upwards [hev, hev2] with y' h1 h2
    have h3 := hcoc (f y').1 j i (f y').2 h1 h2
    exact ⟨h3.1, h3.2.symm⟩
  have hφd : DifferentiableAt ℂ (φ j i) (atlasCoord φ (f y) j) :=
    (hdiff j i).differentiableAt ((hOpen j i).1.mem_nhds hmem)
  have hcomp : DifferentiableAt ℂ (fun y' => φ j i (atlasCoord φ (f y') j)) y :=
    DifferentiableAt.comp (g := φ j i) (f := fun y' => atlasCoord φ (f y') j) y hφd hd
  exact ⟨⟨hev3.mono fun _ h => h.1, hcomp.congr_of_eventuallyEq (hev3.mono fun _ h => h.2)⟩,
    hev3.mono fun _ h => h.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
