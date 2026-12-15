module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_retained_return_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_to_return_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_return_vertex_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_joint_reindex_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_pull_relative_sky_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false


private theorem atlasSame_trans_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨h2.1, ?_⟩
  rw [← h2.2, hpq.2]
  exact hqr.2


theorem S_h_4_retained_return_v6_v1
    (ret : T_h_4_native_to_return_v6)
    (vertex : T_h_4_return_vertex_v6)
    (reindex : T_h_4_joint_reindex_v6)
    (coords : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1)
    (pull : T_h_4_pull_relative_sky_v6) : T_h_4_retained_return_v6 := by
  intro k κ V E U C₀ α β _ _ _ _ _ _ _ a Tin R D L Y sites H B _ _ _
    ι σ τ M O Rs G K r η t u F h L₀ Ω P X b Z p s C T A
    valid rel hp hb au af core patch ev l v hv i a₀ φ
  obtain ⟨P',_,sub,_,co,_⟩ := coords a Tin R D L Y sites H
  have mP := sub core
  have mem : u b ∈ H.param := (co.parent mP).1
  obtain ⟨W,subW,oW,wb⟩ := _root_.mem_nhds_iff.mp
    (au.eventually_analyticAt.and (au.continuousAt.eventually (H.param_open.eventually_mem mem)))
  have co' := pull u T oW (fun _ h => (subW h).2) (fun _ h => (subW h).1)
    (fun _ _ => rfl) co
  have comp := ev.self_of_nhds.2.2.1
  have zero := comp.2.1
  have fp : F p = 0 := ev.self_of_nhds.2.2.2.self_of_nhds.symm.trans zero
  obtain ⟨r₁,r₂,ang⟩ := comp.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
  let d := r₁ φ.1 (v 0)
  let e := r₂ φ.2 (v 1)
  have m : AtlasMapsTo (C b).O (C b).phi (T b).O (T b).phi (h b).Vsrc (h b).f
      ((C b).Q 0 φ.1 φ.2 (v 0,v 1)) ((T b).Q 0 d.1 e.1 (d.2,e.2)) := by
    rw [← show (T b).Q ((h b).base 0) = (T b).Q 0 from congrArg (T b).Q zero]
    exact (ang φ.1 φ.2 (v 0,v 1)).1
  obtain ⟨j,w,same,hw⟩ := H.base.whole_sky s core d.1 e.1 (d.2,e.2)
  obtain ⟨c,rfl,hc⟩ := H.base.rootCore_covers j _ hw
  have mapped : AtlasMapsTo (C b).O (C b).phi (T b).O (T b).phi (h b).Vsrc (h b).f
      ((C b).Q 0 φ.1 φ.2 (v 0,v 1))
      ((T b).Q 0 ((Z b).modPatch (A.index c)).1 ((Z b).modPatch (A.index c)).2 (w 0,w 1)) := by
    obtain ⟨y,h₁,h₂,h₃⟩ := m
    exact ⟨y,h₁,h₂,atlasSame_trans_o3 (co.atlas s mP) h₃ ((co.sky s mP).1 _ _ _ _ _ _ same)⟩
  obtain ⟨n,hn,pn,vn,sn,inN,cn⟩ := vertex H u c b w au hc
  obtain ⟨I,subI,oi,pi⟩ := _root_.mem_nhds_iff.mp af.eventually_analyticAt
  obtain ⟨m',eqm,hm',_⟩ := reindex Z (A.index c) n I F hn oi (fun _ h => subI h)
  have pm : p ∈ m'.W := by
    rw [eqm]
    exact ⟨pi,show (b,F p) ∈ n.W from fp.symm ▸ pn⟩
  have vm : w ∈ m'.V := by rw [eqm]; exact vn
  refine ⟨c,w,m',hc,mapped,?_,?_,?_⟩
  · rw [eqm]; exact sn
  · rw [eqm]
    exact fun _ h => inN h.2
  have hs := valid.2.2.2.2.1 (M.slot l)
  have hu := (valid.2.2.2.2.2.1 l).2 _ hv |>.1
  have hh := hs.2.2.2.2 _ hu
  have ct := (hs.2.2.2.1 _ hu).comp_of_eq
    (show AnalyticAt ℂ (fun y : B × MPt => (y,v)) p from analyticAt_id.prod analyticAt_const) rfl
  have ac : ((u p.1,F p),w) ∈ A.X c ×ˢ A.V c := by
    rw [fp]
    exact (H.base.rootCore_actual c hc).2
  have cs := ((A.line c).frame.line_analytic _ ac).comp_of_eq
    (show AnalyticAt ℂ (fun y : B × MPt => ((u y.1,F y),w)) p from
      ((au.comp_of_eq analyticAt_fst rfl).prod af).prod analyticAt_const) rfl
  obtain ⟨lo,hi,lt,_,margin⟩ := H.base.root_margins
  have nz : (A.line c).frame.line ((u p.1,F p),w) 1 ≠ 0 := by
    rw [fp]
    exact norm_pos_iff.mp (lt.trans_le (margin c _ hc).1)
  refine ret O Z F h i (A.index c) a₀ m' b v w _ _ rel co' hp ⟨wb,mP⟩ af ?_ ?_
    hs.1 hm' hh.2.1 pm hh.2.2.1 vm ct cs hh.2.2.2.1 nz mapped
  · filter_upwards [ev,oW.eventually_mem wb] with q qev hq
    have t := H.base.fibre (u q) (H.param_subset (subW hq).2)
    exact ⟨qev.2.2.1,qev.2.2.2,qev.1.1,t.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
      qev.1.2.2.2.2.1,qev.2.1.2.2.2.1,t.2.2.2.1⟩
  · have nh : ∀ᶠ q in 𝓝 b, (q,(0 : MPt)) ∈ n.W :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hn.pair.base.eventually_mem pn)
    filter_upwards [patch i,nh] with q hq h using ⟨hq,cn _ h⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
