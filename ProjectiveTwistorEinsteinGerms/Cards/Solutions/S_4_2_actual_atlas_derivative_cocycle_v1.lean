module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_atlas_derivative_cocycle
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

theorem S_4_2_actual_atlas_derivative_cocycle_v1 : T_4_2_actual_atlas_derivative_cocycle := by
  intro ι U O φ atlas
  constructor
  · intro i p hp v
    have eq : φ i i =ᶠ[𝓝 p] id := by
      filter_upwards [(atlas.1 i).mem_nhds hp] with t ht
      exact (atlas.2.2.1 i).2 t ht
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) eq, fderiv_id]
    rfl
  · intro i j k p h1 h2 v
    have df := (atlas.2.2.2.1 i j).differentiableAt ((atlas.2.1 i j).1.mem_nhds h1)
    have dg := (atlas.2.2.2.1 j k).differentiableAt ((atlas.2.1 j k).1.mem_nhds h2)
    have eq : φ i k =ᶠ[𝓝 p] (φ j k ∘ φ i j) := by
      filter_upwards [(atlas.2.1 i j).1.mem_nhds h1, df.continuousAt ((atlas.2.1 j k).1.mem_nhds h2)]
        with y hy hy'
      exact (atlas.2.2.2.2.2.2.1 i j k y hy hy').2.symm
    rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) eq,fderiv_comp p dg df]
    rfl
end ProjectiveTwistorEinsteinGerms.Cards
