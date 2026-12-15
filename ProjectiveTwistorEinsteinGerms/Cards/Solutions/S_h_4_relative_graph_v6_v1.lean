module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_graph_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mapped_angle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_inverse_chart_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 1800000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency false

private theorem atlasSame_symm_o3 {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hA.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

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


variable {ι κ : Type}

private theorem g6unique {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt} {p q q'}
    (s : IsHoloAtlas 5 C.U C.O C.phi) (t : IsHoloAtlas 5 D.U D.O D.phi)
    (m : IsAtlasMapOn C.O C.phi D.O D.phi V f)
    (h : AtlasMapsTo C.O C.phi D.O D.phi V f p q)
    (k : AtlasMapsTo C.O C.phi D.O D.phi V f p q') :
    AtlasSame D.O D.phi q q' := by
  obtain ⟨r,r₁,r₂,r₃⟩ := h
  obtain ⟨w,w₁,w₂,w₃⟩ := k
  exact atlasSame_trans_o3 t (atlasSame_symm_o3 t r₃)
    (atlasSame_trans_o3 t (m.1 r w r₂ w₂
      (atlasSame_trans_o3 s (atlasSame_symm_o3 s r₁) w₁)) w₃)

private theorem v5cov_same {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {p : B} {z : (ℂ × ℂ)}
    (f g : (B × MPt) × (ℂ × ℂ) → P9Pt)
    (hf : AnalyticAt ℂ f ((p,0),z)) (hg : AnalyticAt ℂ g ((p,0),z))
    (he : ∀ᶠ q in 𝓝 p, ∀ᶠ v : MPt × (ℂ × ℂ) in 𝓝 (0,z), f ((q,v.1),v.2) = g ((q,v.1),v.2)) :
    ∀ᶠ v in 𝓝 ((p,0),z), f v = g v := by
  have E : ∀ᶠ v : B × (MPt × (ℂ × ℂ)) in 𝓝 (p, (0,z)),
      AnalyticAt ℂ f ((v.1,v.2.1),v.2.2) ∧ AnalyticAt ℂ g ((v.1,v.2.1),v.2.2) :=
    (show Tendsto (fun v : B × (MPt × (ℂ × ℂ)) =>
        ((v.1,v.2.1),v.2.2)) (𝓝 (p,(0,z))) (𝓝 ((p,0),z)) from
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd).continuousAt).eventually
        (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp E
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hV
  have C : ContinuousAt (fun v : (B × MPt) × (ℂ × ℂ) => (v.1.2,v.2)) ((p,0),z) :=
    (continuous_fst.snd.prodMk continuous_snd).continuousAt
  have A : ContinuousAt (fun v : (B × MPt) × (ℂ × ℂ) => v.1.1) ((p,0),z) :=
    continuous_fst.fst.continuousAt
  filter_upwards [A.preimage_mem_nhds hU,A.preimage_mem_nhds he,
    C.preimage_mem_nhds (ball_mem_nhds (0,z) hr)] with v hv heq hp
  let m : MPt × (ℂ × ℂ) → (B × MPt) × (ℂ × ℂ) := fun u => ((v.1.1,u.1),u.2)
  have hm (u : MPt × (ℂ × ℂ)) : AnalyticAt ℂ m u :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have a : AnalyticOnNhd ℂ (f ∘ m) (ball (0,z) r) :=
    fun u hu => (h (show (v.1.1,u) ∈ U ×ˢ V from ⟨hv,hrV hu⟩)).1.comp_of_eq (hm u) rfl
  have b : AnalyticOnNhd ℂ (g ∘ m) (ball (0,z) r) :=
    fun u hu => (h (show (v.1.1,u) ∈ U ×ˢ V from ⟨hv,hrV hu⟩)).2.comp_of_eq (hm u) rfl
  have he' : f ∘ m =ᶠ[𝓝 (0,z)] g ∘ m := heq
  exact a.eqOn_of_preconnected_of_eventuallyEq b (convex_ball _ _).isPreconnected
    (mem_ball_self hr) he' hp

theorem S_h_4_relative_graph_v6_v1
    (ang : T_h_4_mapped_angle_v6)
    (trans : T_h_4_relative_inverse_chart_v6) : T_h_4_relative_graph_v6 := by
  intro E ι κ _ _ _ U V P Q S T X Y hS hT p hp hq f h hf hh a b z i hi c d w j hj hm y
  obtain ⟨F,hF,hF0,hy,hy',see,mp⟩ := ang hS hT p hp hq f h hf hh a b z i hi c d w j hj hm
  obtain ⟨l,J,_,hJ,hJ₀,hL,hR,_⟩ := trans U P S X hS (p,0) hp a b z i hi
  let M := (E × MPt) × (ℂ × ℂ)
  let r₀ : M := ((p,0),z)
  let centre := fun q => y ((q,0),z)
  let y' := fun r : M => atlasCoord (T r.1.1).phi ((T r.1.1).Q (f r.1) c d (F r)) j
  let ψ := fun u : E × P9Pt => J (u.1,u.2,0)
  let B := fun u : E × P9Pt => ((u.1,(ψ u).1),(ψ u).2)
  let Φ := fun q x => y' (B (q,x))
  let o := (p,centre p)
  have start : ψ o = ((0 : MPt),z) := hJ₀
  have hψ : AnalyticAt ℂ ψ o :=
    hJ.comp_of_eq (f := fun u : E × P9Pt => (u.1,u.2,0)) (x := o)
      (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)) rfl
  have hB : AnalyticAt ℂ B o := (analyticAt_fst.prod (analyticAt_fst.comp hψ)).prod (analyticAt_snd.comp hψ)
  have h0 : B o = r₀ := by unfold B; rw [start]
  have hΦ : AnalyticAt ℂ (fun u : E × P9Pt => Φ u.1 u.2) o := hy'.comp_of_eq hB h0
  have hc : AnalyticAt ℂ centre p := hy.comp_of_eq
    (f := fun q : E => ((q,(0 : MPt)),z)) (x := p)
      ((analyticAt_id.prod analyticAt_const).prod analyticAt_const) rfl
  refine ⟨F,Φ,hF,hF0,hy,hy',see,hc,hΦ,?_⟩
  have eb : ∀ᶠ q in 𝓝 p, ψ (q,centre q) = ((0 : MPt),z) := by
    have td : Tendsto (fun q : E => (q,(0 : MPt),z)) (𝓝 p) (𝓝 (p,(0 : MPt),z)) :=
      continuousAt_id.prodMk continuousAt_const
    exact td.eventually hL
  have rgt : ∀ᶠ u in 𝓝 o, y (B u) = u.2 := by
    have tg : Tendsto (fun u : E × P9Pt => (u.1,u.2,(0 : ℂ))) (𝓝 o)
        (𝓝 (p,centre p,0)) := continuousAt_id.fst.prodMk (continuousAt_snd.prodMk continuousAt_const)
    exact (tg.eventually hR).mono fun _ eq => eq.1
  have tdc : Tendsto (fun q => (q,centre q)) (𝓝 p) (𝓝 o) :=
    continuousAt_id.prodMk hc.continuousAt
  have eqΦ : ∀ᶠ q in 𝓝 p, ∀ᶠ x in 𝓝 (centre q),
      AtlasMapsTo (S q).O (S q).phi (T q).O (T q).phi (h q).Vsrc (h q).f
          (i,x) (j,Φ q x) := by
    filter_upwards [mp,eb,tdc.eventually hψ.eventually_analyticAt,
      tdc.eventually rgt.eventually_nhds] with q m e tq rq
    have tq' : Tendsto (fun x => (q,x)) (𝓝 (centre q)) (𝓝 (q,centre q)) :=
      continuousAt_const.prodMk continuousAt_id
    have tv : Tendsto (fun x => ψ (q,x)) (𝓝 (centre q)) (𝓝 ((0 : MPt),z)) := by
      rw [← e]
      exact tq.continuousAt.tendsto.comp tq'
    filter_upwards [tv.eventually m,tq'.eventually rq] with x hx ex
    have hr : AtlasMapsTo (S q).O (S q).phi (T q).O (T q).phi (h q).Vsrc (h q).f
        (i,y (B (q,x))) (j,Φ q x) := hx.1
    rw [ex] at hr
    exact hr
  refine ⟨eqΦ,v5cov_same (fun r : M => Φ r.1.1 (y r)) y' ?_ hy' ?_⟩
  · exact hΦ.comp_of_eq (f := fun r : M => (r.1.1,y r)) (x := r₀)
      ((analyticAt_fst.comp analyticAt_fst).prod hy) rfl
  have tp : Tendsto (fun q : E => (q,(0 : MPt))) (𝓝 p) (𝓝 (p,0)) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [mp,eqΦ,hh,tp.eventually (hS.open_base.mem_nhds hp),
      tp.eventually (hT.open_base.mem_nhds hq),
      (tp.prodMk_nhds (tendsto_const_nhds (x := z))).eventually hy.eventually_analyticAt]
    with q m qφ hcomp qs qt cy
  have gy : Tendsto (fun t : MPt × (ℂ × ℂ) => y ((q,t.1),t.2)) (𝓝 (0,z)) (𝓝 (centre q)) :=
    cy.continuousAt.tendsto.comp
      ((continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd)
  filter_upwards [m,gy.eventually qφ] with t mt eφ
  have same := g6unique (hS.atlas _ qs) (hT.atlas _ qt) hcomp.1.2.2.2.2.2.1 eφ mt.1
  have he : (T q).phi j j (Φ q (y ((q,t.1),t.2))) = y' ((q,t.1),t.2) := same.2
  have hU : Φ q (y ((q,t.1),t.2)) ∈ (T q).U j := by
    have hv : Φ q (y ((q,t.1),t.2)) ∈ (T q).O j j := same.1
    rwa [((hT.atlas _ qt).2.2.1 j).1] at hv
  exact (((hT.atlas _ qt).2.2.1 j).2 _ hU).symm.trans he

end ProjectiveTwistorEinsteinGerms.Cards

end
