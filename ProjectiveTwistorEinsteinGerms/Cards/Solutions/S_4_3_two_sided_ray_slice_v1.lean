module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_two_sided_ray_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_hit_slice_coordinates
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter Metric
open scoped Topology

theorem S_4_3_two_sided_ray_slice_v1 (hcoord : T_4_3_hit_slice_coordinates) :
    T_4_3_two_sided_ray_slice := by
  intro c z₀ r e h
  dsimp only
  intro hr he₀ hh₀ htime hbase den dei dhn dhi h₁ h₂
  let u₀ := ((0 : MPt),z₀)
  let y₀ := (e u₀).1
  let S := fun y : Fin 5 → ℂ => e.symm (y,0)
  let U := fun w : Fin 5 → ℂ => (hitBase c w,hitDir w)
  obtain ⟨P,hP,hU,huP,hPu⟩ := hcoord c
  let f := fun y => P (h (S y))
  let b := fun w => (e (h.symm (U w))).1
  have htime₀ : e u₀ = (y₀,0) := Prod.ext rfl (htime u₀)
  have hm₀ : (y₀,(0:ℂ)) ∈ e.target := htime₀ ▸ e.map_source he₀
  have hS₀ : S y₀ = u₀ := by
    change e.symm (y₀,0) = u₀
    rw [← htime₀,e.left_inv he₀]
  have hs : Tendsto (fun y : Fin 5 → ℂ => (y,(0:ℂ))) (𝓝 y₀) (𝓝 (e u₀)) :=
    htime₀ ▸ (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hS : Tendsto S (𝓝 y₀) (𝓝 u₀) := by
    have ht : Tendsto S (𝓝 y₀) (𝓝 (e.symm (e u₀))) := dei.continuousAt.tendsto.comp hs
    rwa [e.left_inv he₀] at ht
  have hhS : Tendsto (fun y => h (S y)) (𝓝 y₀) (𝓝 (h u₀)) := dhn.continuousAt.tendsto.comp hS
  have hw₀ : U (f y₀) = h u₀ := by
    dsimp only [f]
    rw [hS₀]
    apply hPu
    rw [hbase]
    rfl
  have hwc : f y₀ ∈ canonChart r c := by
    have hx := congrArg Prod.fst hw₀
    have hz := congrArg Prod.snd hw₀
    change hitBase c (f y₀) = (h u₀).1 at hx
    change hitDir (f y₀) = (h u₀).2 at hz
    refine ⟨?_,?_,?_⟩
    · rw [hx,hbase]
      simpa [u₀] using hr
    · change ‖(hitDir (f y₀)).1‖ < 2
      rw [hz]
      exact lt_of_le_of_lt h₁ (by norm_num)
    · change ‖(hitDir (f y₀)).2‖ < 2
      rw [hz]
      exact lt_of_le_of_lt h₂ (by norm_num)
  have hcopen : IsOpen (canonChart r c) := by
    exact (isOpen_lt (hU.continuous.fst.norm) continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))
  have hf : Tendsto f (𝓝 y₀) (𝓝 (f y₀)) := by
    have ht := (hP (h u₀)).continuousAt.tendsto.comp hhS
    simpa only [f,hS₀,Function.comp_def] using ht
  have hback : Tendsto U (𝓝 (f y₀)) (𝓝 (h u₀)) := hw₀ ▸ (hU (f y₀)).continuousAt.tendsto
  have hz : Tendsto (fun w => h.symm (U w)) (𝓝 (f y₀)) (𝓝 u₀) := by
    have ht : Tendsto (fun w => h.symm (U w)) (𝓝 (f y₀)) (𝓝 (h.symm (h u₀))) :=
      dhi.continuousAt.tendsto.comp hback
    rwa [h.left_inv hh₀] at ht
  refine ⟨f,b,?_,?_⟩
  · filter_upwards [hs.eventually (e.open_target.mem_nhds (e.map_source he₀)),
        hS.eventually (h.open_source.mem_nhds hh₀),hs.eventually (dei.eventually (by decide)),
        hS.eventually (dhn.eventually (by decide)),hf.eventually (hcopen.mem_nhds hwc)]
      with y htar hsrc hde hdh hchart
    have heq : e (S y) = (y,0) := e.right_inv htar
    have hcut : (h (S y)).1 (p1Hat c.1,p1Hat c.2) = 0 := by
      rw [hbase,← htime (S y),heq]
    have hw : U (f y) = h (S y) := hPu _ hcut
    have hh : h.symm (U (f y)) = S y := (congrArg h.symm hw).trans (h.left_inv hsrc)
    have hline : DifferentiableAt ℂ (fun w : Fin 5 → ℂ => (w,(0:ℂ))) y :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have he' := (hde.differentiableAt (by decide)).comp y hline
    have hh' := (hdh.differentiableAt (by decide)).comp y he'
    have df := (hP (h (S y))).comp y hh'
    refine ⟨df,?_,hchart,hw⟩
    change (e (h.symm (U (f y)))).1 = y
    rw [hh,heq]
  · filter_upwards [hback.eventually (h.open_target.mem_nhds (h.map_source hh₀)),
        hz.eventually (e.open_source.mem_nhds he₀),hback.eventually (dhi.eventually (by decide)),
        hz.eventually (den.eventually (by decide)),hcopen.mem_nhds hwc]
      with w htar hsrc hdh hde hchart
    have hsw := h.right_inv htar
    have hcut : (h.symm (U w)).1 (p1Hat c.1,p1Hat c.2) = 0 := by
      rw [← hbase (h.symm (U w)),hsw]
      exact (huP w).2
    have heq : e (h.symm (U w)) = (b w,0) := Prod.ext rfl ((htime _).trans hcut)
    have hrw : e.symm (b w,0) = h.symm (U w) := heq ▸ e.left_inv hsrc
    have hdz := (hdh.differentiableAt (by decide)).comp w (hU w)
    have hdb := (hde.differentiableAt (by decide)).comp w hdz
    refine ⟨hdb.fst,?_,hchart,hrw⟩
    change P (h (e.symm (b w,0))) = w
    rw [hrw,hsw]
    exact (huP w).1

end ProjectiveTwistorEinsteinGerms.Cards
