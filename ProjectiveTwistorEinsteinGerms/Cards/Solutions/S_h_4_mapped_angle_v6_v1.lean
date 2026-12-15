module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mapped_angle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_angle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_relative_segre_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_segre_frame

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

private theorem spin {a c z w} (h : P1Same a z c w) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ m, p1Spinor a z m = k * p1Spinor c w m := by
  rcases h with ⟨rfl,rfl⟩ | ⟨ne,nz,rfl⟩
  · exact ⟨1,one_ne_zero,fun _ => (one_mul _).symm⟩
  refine ⟨z,nz,?_⟩
  intro m
  cases a <;> cases c <;> fin_cases m <;> simp_all [p1Spinor,p1Hat]

private theorem scale (seg : T_4_3_sky_segre_frame) (D : CalibratedAffineTuple κ)
    (sk : IsSkyAt D.O D.phi D.alpha D.c D.Q 0) {c d w c' d' w' i j}
    (hi : AtlasInChart D.O (D.Q 0 c d w) i) (hj : AtlasInChart D.O (D.Q 0 c' d' w') j)
    (e : AtlasSame D.O D.phi (D.Q 0 c d w) (D.Q 0 c' d' w')) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ u, skyKod D.phi D.alpha D.Q 0 u c d w i =
      t * skyKod D.phi D.alpha D.Q 0 u c' d' w' j := by
  obtain ⟨x,y⟩ := sk.2.1.1 _ _ _ _ _ _ e
  obtain ⟨l,nl,hl⟩ := spin x
  obtain ⟨m,nm,hm⟩ := spin y
  obtain ⟨L,r,_,nr,eq⟩ := seg _ _ _ _ _ _ _ sk
  have n := nr _ _ _ _ hj
  refine ⟨r c d w i * (l*m) / r c' d' w' j, div_ne_zero
    (mul_ne_zero (nr _ _ _ _ hi) (mul_ne_zero nl nm)) n,?_⟩
  intro u
  obtain ⟨v,rfl⟩ := L.surjective u
  rw [eq v _ _ _ _ hi,eq v _ _ _ _ hj,← mul_assoc,div_mul_cancel₀ _ n,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [nullDir,hl,hm]
  ring

private theorem central (seg : T_4_3_sky_segre_frame) (S : CalibratedAffineTuple ι)
    (T : CalibratedAffineTuple κ) (h : CalibratedAffineHom ι κ)
    (hs : IsHoloAtlas 5 S.U S.O S.phi) (ht : IsHoloAtlas 5 T.U T.O T.phi)
    (sk : IsSkyAt T.O T.phi T.alpha T.c T.Q 0) (hh : IsCalibratedAffineComparison S T h)
    (htp : Thm912SliceTransportV1 S T h) {a b z i c d w j}
    (hi : AtlasInChart S.O (S.Q 0 a b z) i) (hj : AtlasInChart T.O (T.Q 0 c d w) j)
    (mp : AtlasMapsTo S.O S.phi T.O T.phi h.Vsrc h.f (S.Q 0 a b z) (T.Q 0 c d w)) :
    ∃ m : ℂ, m ≠ 0 ∧ ∀ u, skyKod T.phi T.alpha T.Q 0 u c d w j =
        m * skyKod S.phi S.alpha S.Q 0 u a b z i := by
  obtain ⟨l,j',hw⟩ := htp a b z i hi
  obtain ⟨_,_,_,_,_,hn,c',d',w',_,hv,hf,_,_,hk,_⟩ := hw.self_of_nhds
  have hv' : AtlasInChart T.O (T.Q 0 c' d' w') j' := hh.2.1 ▸ hv
  have hf' : AtlasMapsTo S.O S.phi T.O T.phi h.Vsrc h.f (S.Q 0 a b z) (T.Q 0 c' d' w') :=
    by
      dsimp only at hf
      rw [hh.2.1] at hf
      exact hf
  obtain ⟨u,nu,hu⟩ := scale seg T sk hj hv'
    (g6unique hs ht hh.2.2.2.2.2.1 mp hf')
  refine ⟨u * _,mul_ne_zero nu hn,fun v => (hu v).trans ?_⟩
  rw [mul_assoc]
  have e := hk v
  dsimp only at e
  rw [hh.2.1,hh.2.2.1.fderiv] at e
  exact congrArg (u * ·) e

private theorem move {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    (s : IsHoloAtlas 5 C.U C.O C.phi) (t : IsHoloAtlas 5 D.U D.O D.phi)
    {V f p q p' q'} (h : AtlasMapsTo C.O C.phi D.O D.phi V f p q)
    (hp : AtlasSame C.O C.phi p p') (hq : AtlasSame D.O D.phi q q') :
    AtlasMapsTo C.O C.phi D.O D.phi V f p' q' := by
  obtain ⟨u,h₁,h₂,h₃⟩ := h
  exact ⟨u,atlasSame_trans_o3 s (atlasSame_symm_o3 s hp) h₁,h₂,atlasSame_trans_o3 t h₃ hq⟩

theorem S_h_4_mapped_angle_v6_v1
    (angle : T_h_4_relative_angle_v6) (frame : T_h_4_relative_segre_v6)
    (seg : T_4_3_sky_segre_frame) : T_h_4_mapped_angle_v6 := by
  intro E ι κ _ _ _ U V P Q S T X Y hS hT p hp hq f h hf hh a b z i hi c d w j hj hm y
  obtain ⟨hh0,he0,htp⟩ := hh.self_of_nhds
  have hf0 : f (p,0) = 0 := he0.self_of_nhds.symm.trans hh0.2.1
  have df := hh0.2.2.1.congr_of_eventuallyEq he0.symm
  have prop := central seg (S p) (T p) (h p) (hS.atlas _ hp) (hT.atlas _ hq)
    (hT.sky _ hq) hh0 htp hi hj hm
  obtain ⟨F,hF,hF0,hy',hun⟩ := angle hS hT _ hp hq _ hf hf0 df _ _ _ _ hi _ _ _ _ hj prop
  have read := (frame _ _ _ _ hS _ hp).1 a b z i ⟨hp,hi⟩
  refine ⟨F,hF,hF0,read.2.1,hy',?_,?_⟩
  · filter_upwards [read.1,hun] with _ h₁ h₂ using ⟨h₁.2,h₂.1⟩
  have tp : Tendsto (fun q : E => (q,(0 : MPt))) (𝓝 p) (𝓝 (p,0)) :=
    continuousAt_id.prodMk continuousAt_const
  have tg : Tendsto (fun y : E × (MPt × (ℂ × ℂ)) => ((y.1,y.2.1),y.2.2))
      (𝓝 (p,(0,z))) (𝓝 ((p,0),z)) :=
    (continuousAt_fst.prodMk continuousAt_snd.fst).prodMk continuousAt_snd.snd
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp (tg.eventually hun)
  filter_upwards [hh,tp.eventually (hS.open_base.mem_nhds hp),
    tp.eventually (hT.open_base.mem_nhds hq),hU,
    (show Tendsto (fun q => ((q,(0 : MPt)),z)) (𝓝 p) (𝓝 ((p,0),z)) from
      tp.prodMk_nhds tendsto_const_nhds).eventually read.1] with q hq' qs qt qu qi
  obtain ⟨comp,eq,trans⟩ := hq'
  obtain ⟨l,j',hs⟩ := trans a b z i qi.2
  have toX : Tendsto Prod.fst (𝓝 ((0 : MPt),z)) (𝓝 0) := continuousAt_fst
  filter_upwards [hV,hs,toX.eventually eq.eventually_nhds,
    toX.eventually (comp.1.continuousAt.preimage_mem_nhds
      (show {x | (q,x) ∈ Q} ∈ 𝓝 ((h q).base 0) by
        rw [comp.2.1]
        exact (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
          (hT.open_base.mem_nhds qt)))] with t vt ht ev valid
  obtain ⟨hi',_,_,_,_,hn,c',d',w',_,hv,mp,mr,_,hk,_⟩ := ht
  change (h q).base =ᶠ[𝓝 t.1] (fun x => f (q,x)) at ev
  have sky := hT.sky (q,(h q).base t.1) valid
  have hvF : AtlasInChart (T q).O ((T q).Q (f (q,t.1)) c' d' w') j' :=
    by rw [← show (h q).base t.1 = f (q,t.1) from ev.self_of_nhds]; exact hv
  obtain ⟨hj',uniq⟩ := sub (show (q,t) ∈ U ×ˢ V from ⟨qu,vt⟩)
  dsimp only at uniq hj'
  have ex : (h q).base t.1 = f (q,t.1) := ev.self_of_nhds
  have uw := uniq c' d' w' j' hvF _ hn (by
    intro u
    rw [← ev.fderiv_eq, ← ex]
    exact hk u)
  have tg' := sky.1 _ _ _ _ _ _ uw
  let new := (T q).Q (f (q,t.1)) c d (F ((q,t.1),t.2))
  have join : AtlasSame (T q).O (T q).phi ((T q).Q ((h q).base t.1) c' d' w')
      (j,atlasCoord (T q).phi new j) := by
    have jt : AtlasSame (T q).O (T q).phi new (j,atlasCoord (T q).phi new j) := ⟨hj',rfl⟩
    refine atlasSame_trans_o3 (hT.atlas _ qt) ?_ jt
    unfold new
    rw [← ex]
    exact atlasSame_symm_o3 (hT.atlas _ qt) tg'
  have src : AtlasSame (S q).O (S q).phi ((S q).Q t.1 a b t.2) (i,y ((q,t.1),t.2)) :=
    ⟨hi',rfl⟩
  exact ⟨move (hS.atlas _ qs) (hT.atlas _ qt) mp src join,
    move (hT.atlas _ qt) (hS.atlas _ qs) mr join src⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
