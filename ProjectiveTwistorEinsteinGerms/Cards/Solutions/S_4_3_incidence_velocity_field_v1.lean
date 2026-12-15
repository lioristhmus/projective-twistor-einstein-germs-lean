module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_velocity_field
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_maximal_transverse_coordinate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_transverse_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_box_normalized_velocity
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter FixedTangent
open scoped Topology

theorem S_4_3_incidence_velocity_field_v1 (hmax : T_4_3_maximal_transverse_coordinate)
    (hts : T_4_3_incidence_transverse_chart) (hbox : T_4_3_box_normalized_velocity) :
    T_4_3_incidence_velocity_field := by
  intro ι U O φ α c Q hinc
  filter_upwards [hts ι U O φ α c Q hinc] with x hx
  intro a b z₀
  obtain ⟨i, hin, hexi, hts'⟩ := hx a b z₀
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 a b u.2) i
  obtain ⟨p,hp,hm⟩ := hmax (fderiv ℂ q (x,z₀)) hexi
  obtain ⟨e,hs,he,hCd,hCi⟩ := hts' p hp
  let E := fun u : MPt × (ℂ × ℂ) => (q u,u.1 p)
  let X := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).1
  let Z := fun (y : Fin 5 → ℂ) (t : ℂ) => (e.symm (y,t)).2
  let V := fun u : MPt × (ℂ × ℂ) => deriv (X (q u)) (u.1 p)
  let W := fun u : MPt × (ℂ × ℂ) => deriv (Z (q u)) (u.1 p)
  have eqE (u : MPt × (ℂ × ℂ)) : e u = E u := he u
  have ht : E (x,z₀) ∈ e.target := by
    rw [← eqE]
    exact e.map_source hs
  have H := hbox q p e _ _ ht he hCi
  have hC : ContDiffAt ℂ 2 E (x,z₀) := hCd
  have hsrc : ∀ᶠ u in 𝓝 (x,z₀), u ∈ e.source := e.open_source.mem_nhds hs
  have hdata : ∀ᶠ u in 𝓝 (x,z₀), AtlasInChart O (Q u.1 a b u.2) i ∧
      ContDiffAt ℂ 2 q u ∧ DifferentiableAt ℂ V u ∧ V u p = 1 ∧
      fderiv ℂ q u (V u,W u) = 0 ∧ (X (q u) (u.1 p),Z (q u) (u.1 p)) = u ∧
      AnalyticAt ℂ (X (q u)) (u.1 p) ∧ AnalyticAt ℂ (Z (q u)) (u.1 p) ∧
      ∀ᶠ t in 𝓝 (u.1 p), q (X (q u) t,Z (q u) t) = q u := by
    filter_upwards [hsrc,hin,hC.eventually (by decide),hC.continuousAt.tendsto.eventually H]
      with u hu hmem hd h
    have hback : e.symm (E u) = u := by
      rw [← eqE]
      exact e.left_inv hu
    have hbase : (X (q u) (u.1 p), Z (q u) (u.1 p)) = u := hback
    have hder := h.1.comp u (hd.differentiableAt (by decide))
    refine ⟨hmem,hd.fst,hder,h.2.1,?_,hbase,h.2.2.1,h.2.2.2.1,h.2.2.2.2.mono fun _ z => z.1⟩
    have hcurve := h.2.2.1.differentiableAt.hasDerivAt.prodMk h.2.2.2.1.differentiableAt.hasDerivAt
    have hq := (hd.fst.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq (u.1 p) hcurve hbase.symm
    have heq : (fun t : ℂ => q (X (q u) t,Z (q u) t)) =ᶠ[𝓝 (u.1 p)] fun _ => q u :=
      h.2.2.2.2.mono fun _ h' => h'.1
    exact hq.deriv.symm.trans (heq.deriv_eq.trans (deriv_const _ _))
  refine ⟨i,p,e,hs,he,hCi,?_,hdata⟩
  intro j
  have h := hm (V (x,z₀),W (x,z₀)) hdata.self_of_nhds.2.2.2.2.1 j
  simpa only [hdata.self_of_nhds.2.2.2.1,norm_one] using h

end ProjectiveTwistorEinsteinGerms.Cards
