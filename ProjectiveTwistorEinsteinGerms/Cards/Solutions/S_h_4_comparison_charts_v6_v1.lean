module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_comparison_charts_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_graph_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_inverse_chart_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_contact_germ_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_angular_root_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_affine_slice_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_segre_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
set_option backward.isDefEq.respectTransparency false

private abbrev sq6 (v : H3ModQ) := (v 0,v 1)
private abbrev unsq6 (v : ℂ × ℂ) : H3ModQ := ![v.1,v.2]
private theorem us6 (v : H3ModQ) : unsq6 (sq6 v) = v := by
  funext i
  fin_cases i <;> rfl
private theorem ans6 (v : H3ModQ) : AnalyticAt ℂ sq6 v :=
  (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := v)) (0 : Fin 2)).prod
    (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := v)) (1 : Fin 2))
private theorem anu6 (v : ℂ × ℂ) : AnalyticAt ℂ unsq6 v := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_fst
  · exact analyticAt_snd

theorem S_h_4_comparison_charts_v6_v1
    (graph : T_h_4_relative_graph_v6)
    (trans : T_h_4_relative_inverse_chart_v6)
    (lift : T_h_4_contact_germ_v6)
    (root : T_h_4_angular_root_v6)
    (slice : T_9_12_affine_slice_transport_v1)
    (frame : T_h_4_relative_segre_v6) : T_h_4_comparison_charts_v6 := by
  intro E ι κ _ _ _ U V P Q S T X Y hS hT p hp hq f h hf hh a b z i hi c d w j hj hm o y u
  have hf0 : f o = 0 := hh.self_of_nhds.2.1.self_of_nhds.symm.trans hh.self_of_nhds.1.2.1
  obtain ⟨F,Φ,hF,hF₀,hys,_,_,hc,hΦ,mp,gr⟩ :=
    graph hS hT p hp hq f h hf (hh.mono fun q v =>
      ⟨v.1,v.2.1,slice.1 _ _ _ v.2.2.1 v.2.2.2.2.1 v.2.2.2.1 v.1⟩)
      a b (sq6 z) i hi c d (sq6 w) j hj hm
  obtain ⟨Ψ,α,hΨ,hα,nα,contact,left,right⟩ :=
    lift S T i j p h Φ (fun q => y ((q,0),z)) hc hΦ (by
      filter_upwards [hh,mp] with q v m
      exact ⟨v.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.2.1,v.2.2.2.2.2.2,m⟩)
  obtain ⟨l,K,_,hK,_,hs,_,_⟩ := trans U P S X hS o hp a b (sq6 z) i hi
  let M := (E × MPt) × H3ModQ
  let fwd := fun r : M => (r.1,sq6 r.2)
  let χ := fun (s : E × MPt) (v : H3ModQ) => unsq6 (F (s,sq6 v))
  have af : AnalyticAt ℂ fwd (o,z) :=
    analyticAt_fst.prod ((ans6 z).comp_of_eq analyticAt_snd rfl)
  have eq : χ o z = w := (congrArg unsq6 hF₀).trans (us6 w)
  have aq : AnalyticAt ℂ (fun r : M => χ r.1 r.2) (o,z) :=
    (anu6 _).comp (hF.comp_of_eq af rfl)
  have ay : AnalyticAt ℂ y (o,z) := hys.comp_of_eq af rfl
  let ty := fun r : M =>
    atlasCoord (T r.1.1).phi ((T r.1.1).Q (f r.1) c d (sq6 r.2)) j
  have egr : ∀ᶠ r : M in 𝓝 (o,z), Φ r.1.1 (y r) = ty (r.1,χ r.1 r.2) :=
    af.continuousAt.eventually gr
  have cent : ty (o,w) = Φ p u := by
    rw [← eq]
    exact egr.self_of_nhds.symm
  let base := fun r : M => ((r.1.1,f r.1),sq6 r.2)
  have hbase : AnalyticAt ℂ base (o,w) :=
    ((analyticAt_fst.comp analyticAt_fst).prod (hf.comp_of_eq analyticAt_fst rfl)).prod
      ((ans6 w).comp_of_eq analyticAt_snd rfl)
  have aty : AnalyticAt ℂ ty (o,w) :=
    ((frame _ _ _ _ hT _ hq).1 c d (sq6 w) j ⟨hq,hj⟩).2.1.comp_of_eq hbase
      (by unfold base; simp only [hf0]; rfl)
  let inv := fun r : M => Ψ r.1.1 (ty r)
  let ψ := fun μ q => unsq6 (K (μ.1,inv (μ,q),μ.2 l)).2
  have ai : AnalyticAt ℂ inv (o,w) :=
    hΨ.comp_of_eq (f := fun r : M => (r.1.1,ty r)) (x := (o,w))
      ((analyticAt_fst.comp analyticAt_fst).prod aty) (by show (p,ty (o,w)) = _; rw [cent])
  have cen : inv (o,w) = u := by
    unfold inv
    rw [cent]
    exact left.self_of_nhds
  have aψ : AnalyticAt ℂ (fun r : M => ψ r.1 r.2) (o,w) := by
    have ai' : AnalyticAt ℂ (fun r : M => (r.1.1,inv r,r.1.2 l)) (o,w) :=
      (analyticAt_fst.comp analyticAt_fst).prod (ai.prod (analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) l))
    exact (anu6 _).comp (analyticAt_snd.comp (hK.comp_of_eq ai' (by rw [cen])))
  have back : ∀ᶠ r : M in 𝓝 (o,z), ψ r.1 (χ r.1 r.2) = r.2 := by
    have L : Tendsto (fun r : M => (r.1.1,y r)) (𝓝 (o,z)) (𝓝 (p,u)) :=
      continuousAt_fst.fst.prodMk ay.continuousAt
    have B : Tendsto (fun r : M => (r.1.1,r.1.2,sq6 r.2)) (𝓝 (o,z)) (𝓝 (p,0,sq6 z)) :=
      continuousAt_fst.fst.prodMk (continuousAt_fst.snd.prodMk
        ((ans6 z).continuousAt.tendsto.comp continuousAt_snd))
    filter_upwards [egr,L.eventually left,B.eventually hs] with r e el er
    have ec : inv (r.1,χ r.1 r.2) = y r := by
      unfold inv
      rw [← e]
      exact el
    unfold ψ
    rw [ec]
    exact (congrArg (fun x => unsq6 x.2) er).trans (us6 r.2)
  have invAn : AnalyticAt ℂ (fun r : M => ψ r.1 r.2) (o,χ o z) := eq.symm ▸ aψ
  obtain ⟨J,aj,js,_⟩ := (root o z χ ψ aq invAn back).2
  refine ⟨Φ,Ψ,α,χ,ψ,J,hΦ,hΨ,hα,nα,contact,left,right,mp,eq,aq,aψ,aj,?_⟩
  filter_upwards [back,js,egr] with r b s g
  exact ⟨b,s.1,s.2,g⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
