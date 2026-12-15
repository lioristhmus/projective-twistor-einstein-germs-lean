module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_near_sky_chart_union
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_transverse_chart

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

theorem S_4_3_near_sky_chart_union_v1 (hTrans : T_4_3_incidence_transverse_chart) :
    T_4_3_near_sky_chart_union := by
  intro ι U O φ α c Q hi
  let hAtlas := hi.1
  filter_upwards [hTrans ι U O φ α c Q hi] with x hT a b z i y hy N hN
  obtain ⟨j,hj,⟨p,hp⟩,hInv⟩ := hT a b z
  obtain ⟨e,hxe,he,_,_⟩ := hInv p hp
  let q := fun s : MPt × (ℂ × ℂ) => atlasCoord φ (Q s.1 a b s.2) j
  let r := fun v : Fin 5 → ℂ => (φ i j v,x p)
  let s := fun v : Fin 5 → ℂ => e.symm (r v)
  let a₀ := (Q x a b z).1
  let z₀ := (Q x a b z).2
  have hyCoord : φ a₀ i z₀ = y := hy.2
  have hback := hAtlas.2.2.2.2.2.1 a₀ i z₀ hy.1
  rw [hyCoord] at hback
  have hIy : y ∈ O i a₀ := by
    rw [← hyCoord]
    exact hAtlas.2.2.2.2.1 a₀ i hy.1
  obtain ⟨hij,hφ⟩ := hAtlas.2.2.2.2.2.2.1 i a₀ j y hIy
    (by rw [hback]; exact hj.self_of_nhds)
  have hry : r y = e (x,z) := by
    rw [he]
    refine Prod.ext ?_ rfl
    change φ i j y = φ a₀ j z₀
    simpa only [hback] using hφ.symm
  have hO : ∀ᶠ u in 𝓝 y, u ∈ O i j := (hAtlas.2.1 i j).1.mem_nhds hij
  have hΦ : ContinuousAt (φ i j) y :=
    ((hAtlas.2.2.2.1 i j _ hij).differentiableAt hO).continuousAt
  have hr : Tendsto r (𝓝 y) (𝓝 (e (x,z))) := by
    rw [← hry]
    exact (hΦ.prodMk continuousAt_const).tendsto
  have hTar : ∀ᶠ u in 𝓝 (e (x,z)), u ∈ e.target := e.open_target.mem_nhds (e.map_source hxe)
  have hs : Tendsto s (𝓝 y) (𝓝 (x,z)) := by
    have hE := (e.symm.continuousAt (e.map_source hxe)).tendsto.comp hr
    simpa only [s, Function.comp_def, e.left_inv hxe] using hE
  have hNB : ∀ᶠ v : MPt × (ℂ × ℂ) in 𝓝 (x,z), v.1 ∈ N :=
    continuous_fst.continuousAt.tendsto.eventually (show ∀ᶠ t in 𝓝 x, t ∈ N from hN)
  filter_upwards [hO,hr.eventually hTar,hs.eventually hj,hs.eventually hNB] with u hu ht huIn huN
  refine ⟨(s u).1,huN,(s u).2,?_⟩
  have hq : q (s u) = φ i j u := by
    have h := congrArg Prod.fst (e.right_inv ht)
    rwa [he (s u)] at h
  have hj_i : φ i j u ∈ O j i := hAtlas.2.2.2.2.1 i j hu
  have hRet := hAtlas.2.2.2.2.2.1 i j u hu
  obtain ⟨hMem,hCoord⟩ := hAtlas.2.2.2.2.2.2.1 _ j i _ huIn (by
    change q (s u) ∈ O j i
    rw [hq]
    exact hj_i)
  refine ⟨hMem,?_⟩
  rw [← hCoord]
  change φ j i (q (s u)) = u
  rw [hq,hRet]

end ProjectiveTwistorEinsteinGerms.Cards
