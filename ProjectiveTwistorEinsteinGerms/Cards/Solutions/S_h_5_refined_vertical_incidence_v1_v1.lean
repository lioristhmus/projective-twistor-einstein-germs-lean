module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_refined_vertical_incidence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields Matrix Set Filter
open scoped Topology

theorem S_h_5_refined_vertical_incidence_v1_v1
    (hSym : T_holo_atlas_same_symm) (hChart : T_4_2_ray_atlas_chart) :
    T_h_5_refined_vertical_incidence_v1 := by
  intro ι κ _ C C' ref g hSky hSky' hRef
  obtain ⟨W,hW,hHol⟩ := hSky'.2.2.1
  have hNear := hRef.2.2.2.2.1
  have hWindow : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W := hW
  filter_upwards [hNear.eventually_nhds,hWindow] with x hx hxW
  intro a b q i hi
  let P' := h5IncidencePoint C' a b i
  let P := h5IncidencePoint C a b (ref i)
  have hData (z : MPt × (ℂ × ℂ))
      (hz : AtlasSame C.O C.phi (ref i, P' z) (C.Q z.1 a b z.2) ∧
        C'.tau z.1 a b z.2 i = C.tau z.1 a b z.2 (ref i)) :
      AtlasInChart C.O (C.Q z.1 a b z.2) (ref i) ∧ P' z = P z ∧
        h5IncidenceClock C' a b i z = h5IncidenceClock C a b (ref i) z := by
    have hm := hSym hSky.1 hz.1
    exact ⟨hm.1,hm.2.symm,hz.2⟩
  obtain ⟨j,hj⟩ := hHol a b (x,q) ⟨hxW,mem_univ q⟩
  have hI' := (hChart (MPt × (ℂ × ℂ)) κ 5 C'.U C'.O C'.phi _ (x,q) i j
    hSky'.1 hj hi).1.1
  have hπ : Tendsto (fun p : MPt × (ℂ × ℂ) => p.1) (𝓝 (x,q)) (𝓝 x) :=
    continuousAt_fst.tendsto
  have hBoth : ∀ᶠ z in 𝓝 (x,q), P' z = P z ∧
      h5IncidenceClock C' a b i z = h5IncidenceClock C a b (ref i) z := by
    filter_upwards [hπ.eventually hx,hI'] with z hz hz'
    exact (hData z ((hz a b z.2).2 i hz')).2
  have hP : P' =ᶠ[𝓝 (x,q)] P := hBoth.mono fun _ h => h.1
  have hx₁ := mem_of_mem_nhds hx
  have hm := hData (x,q) ((hx₁ a b q).2 i hi)
  refine ⟨hm.1,hP,hBoth.mono (fun _ h => h.2),?_⟩
  have hSource : P' (x,q) ∈ C'.U i :=
    (hSky'.1.2.1 i (C'.Q x a b q).1).2
      (hSky'.1.2.2.2.2.1 (C'.Q x a b q).1 i hi)
  have hForm : C'.alpha i (P' (x,q)) = C.alpha (ref i) (P (x,q)) :=
    (hRef.2.2.2.1 i _ hSource).trans (congrArg _ hm.2.1)
  have hκ : Tendsto (fun y : MPt => (y,q)) (𝓝 x) (𝓝 (x,q)) :=
    continuousAt_id.tendsto.prodMk_nhds tendsto_const_nhds
  have hPx : (fun y => P' (y,q)) =ᶠ[𝓝 x] fun y => P (y,q) := hκ.eventually hP
  have hD := hPx.fderiv_eq (𝕜 := ℂ)
  unfold h5VerticalDensityEval skyKod
  change (g x).transpose⁻¹ *ᵥ (fun k => C'.alpha i (P' (x,q))
          (fderiv ℂ (fun y => P' (y,q)) x (Pi.single k 1))) =
        (g x).transpose⁻¹ *ᵥ (fun k => C.alpha (ref i) (P (x,q))
          (fderiv ℂ (fun y => P (y,q)) x (Pi.single k 1)))
  rw [hForm,hD]

end ProjectiveTwistorEinsteinGerms.Cards
end
