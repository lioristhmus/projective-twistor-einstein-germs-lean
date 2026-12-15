module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_patch_center

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_incidence_patch_center_v1 : T_4_3_incidence_patch_center := by
  intro ι κ g U O φ α Q U' O' φ' α' Q' F lab P z hF H c i j d y w
  obtain ⟨hs,he,_,_,hi,hnear,_⟩ := H
  let e := P.box
  let X := fun (v : Fin 5 → ℂ) (t : ℂ) => (e.symm (v,t)).1
  let Z := fun (v : Fin 5 → ℂ) (t : ℂ) => (e.symm (v,t)).2
  have ee : e (0,z) = (y,0) := he (0,z)
  have eback : e.symm (y,0) = (0,z) := by rw [← ee,e.left_inv hs]
  have hx : X y 0 = 0 := congrArg Prod.fst eback
  have hz : Z y 0 = z := congrArg Prod.snd eback
  obtain ⟨_,_,_,_,_,hpos,hQ,⟨t,ht,hv⟩,_,hpol⟩ := hnear.self_of_nhds
  have hbase : hitBase d w = 0 := hpos.trans hx
  refine ⟨⟨hi.self_of_nhds,rfl⟩,?_,deriv (X y) 0,?_,t,ht,?_⟩
  · change AtlasSame O' φ' (j,w) (Q' (X y 0) d.1 d.2 (hitDir w)) at hQ
    simpa only [hx] using hQ
  · change ∃ ν : ℂ, ν ≠ 0 ∧ ∀ t, metricPair (g (X y 0)) (deriv (X y) 0) t =
      ν * skyKod φ α Q (X y 0) t c.1 c.2 (Z y 0) i at hpol
    simpa only [hx,hz] using hpol
  · change deriv (X y) 0 = t • canonDir F d w at hv
    simpa only [canonDir,hbase,hF,Matrix.one_mulVec] using hv

end ProjectiveTwistorEinsteinGerms.Cards
