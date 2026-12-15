module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_recenter_incidence_patch

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology

theorem S_4_3_recenter_incidence_patch_v1 : T_4_3_recenter_incidence_patch := by
  intro ι κ g U O φ α Q U' O' φ' α' Q' F lab P
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hs,he,hD,hI,hi,hf,hk⟩ := hz
  let e := P.box
  let q := fun u : MPt × (ℂ × ℂ) => atlasCoord φ (Q u.1 P.sourceSpin.1 P.sourceSpin.2 u.2) P.sourceChart
  let f := P.forward
  let C := fun w : ℂ × ℂ => q (0,w)
  have et (w : ℂ × ℂ) : e (0,w) = (C w,0) := he _
  have line : Tendsto (fun w : ℂ × ℂ => ((0 : MPt),w)) (𝓝 z) (𝓝 ((0 : MPt),z)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have etend : Tendsto (fun w => e (0,w)) (𝓝 z) (𝓝 (e (0,z))) := hD.continuousAt.tendsto.comp line
  have ct : Tendsto C (𝓝 z) (𝓝 (C z)) := by
    have eq := (continuous_fst.continuousAt (x := e (0,z))).tendsto.comp etend
    simpa only [Function.comp_def,et] using eq
  have atT : Tendsto (fun w => (C w,(0 : ℂ))) (𝓝 z) (𝓝 (C z,0)) := ct.prodMk_nhds tendsto_const_nhds
  have ft : Tendsto (fun w => f (C w)) (𝓝 z) (𝓝 (f (C z))) :=
    hf.self_of_nhds.2.2.1.continuousAt.tendsto.comp ct
  filter_upwards [line.eventually (e.open_source.mem_nhds hs),line.eventually (hD.eventually (by decide)),
    atT.eventually (hI.eventually (by decide)),line.eventually hi.eventually_nhds,
    ct.eventually hf.eventually_nhds,ft.eventually hk.eventually_nhds] with w hw hD' hI' hi' hf' hk'
  exact ⟨hw,he,hD',hI',hi',hf',hk'⟩

end ProjectiveTwistorEinsteinGerms.Cards
