module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_atlas_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_recovery_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_analytic_physical_family_v5
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Data.Fintype.Sigma

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7900000
set_option maxRecDepth 10000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

private lemma shiftSimple {ι : Type} {s t : RawCentralContactSeed ι} (e : s = t)
    (A : H3InitialSimpleV4 s) (h : A.Valid) : (e ▸ A : H3InitialSimpleV4 t).Valid := by
  subst t
  exact h

private lemma simpleFrame {ι : Type} {s : RawCentralContactSeed ι}
    (A : H3InitialSimpleV4 s) (h : A.Valid) : A.coneFrame ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,nz⟩ := h
  exact nz

private lemma monoTube {V W : Set H3ModQ} {r t r' t' : ℝ}
    (hV : V ⊆ W) (hr : r ≤ r') (ht : t ≤ t') : h3Tube V r t ⊆ h3Tube W r' t' :=
  fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hr,hp.2.2.2.1.trans_le ht,hp.2.2.2.2.trans_le ht⟩

private lemma frameUnits {α : Type} {c w : ℂ} (hc : c ≠ 0) (hw : w ≠ 0)
    {o : α} {b f : α → ℂ} (ef : f o * c = w)
    (ratio : ∀ i, f i = (f o / (w / c)) * b i) : f = b := by
  have hfo : f o = w / c := (eq_div_iff hc).mpr ef
  funext i
  rw [ratio i,hfo,div_self (div_ne_zero hw hc),one_mul]

/-- Use the single H.3 support and its simultaneous finite selection.
Restrict the actual algebra charts on each smaller tube, retain the
existing triple windows, then normalize the two maps at the marked
fibre with one common scalar in the calibrated chart. -/
theorem S_h_3_origin_atlas_v6_v1
    (transport : T_h_3_origin_action_v6)
    (recover : T_h_3_origin_recovery_v6)
    (supply : T_h_3_analytic_physical_family_v5) :
    T_h_3_origin_atlas_v6 := by
  classical
  intro pres src pick unit ret D ι _ _ _ seed S A init hA
  have old := @supply pres src (@unit) ret
  obtain ⟨Q,geom,cl,_,data,_⟩ := old.2.2.1 seed _ (shiftSimple init _ hA)
  refine ⟨Q,geom,cl,?_⟩
  intro Ω L τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang back hback
  have first := (old.2.2.2 seed Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal).1
  obtain ⟨old₀,_,follow⟩ :=
    data Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang
  obtain ⟨G,W,V₀,oG,zG,gp,sky,ow,zw,wp,oV₀,zV₀,γ,lab,N,real,H⟩ := follow back hback
  have eq (p : D × MPt) (m : p ∈ G) : O p.1 = O₀ p.1 := (old₀ p (gp m)).2.1
  have frame (p : D × MPt) (m : p ∈ G) : (O p.1).coneFrame p.2 = (A p.1).coneFrame := by
    rw [eq p m]
    rfl
  have nz (p : D × MPt) (m : p ∈ G) : (O p.1).coneFrame p.2 ≠ 0 :=
    (frame p m).symm ▸ simpleFrame _ (ha _ (subP _ (gp m)).1).1
  refine ⟨fun b mb => ⟨(first b mb).1,(first b mb).2.1,(first b mb).2.2.1⟩,
    G,W,V₀,oG,zG,gp,?_,?_,ow,zw,wp,oV₀,zV₀,?_⟩
  · intro p m
    exact ⟨sky p m,eq p m,(old₀ p (gp m)).2.2,by rw [eq p m]; rfl,frame p m,nz p m⟩
  · intro analytic p m
    have h : AnalyticAt ℂ (fun p : D × MPt => (A p.1).coneFrame) p :=
      (analytic _ (subP _ (gp m)).1).comp analyticAt_fst
    exact h.congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨G,oG.mem_nhds m,fun y hy => (frame y hy).symm⟩)
  intro B cb hb
  obtain ⟨n,slot,_,_,r,hr,_,_,_,_,_,_,_,_,S₁,Z,V,g,hnext⟩ := H B cb hb
  obtain ⟨local₀,_,hg,rule,_,M,index,angle,core,η,hη,hC,hh,_,fnext⟩ := hnext
  let β := Σ a, ↥(S₁ a)
  let U := fun a : β => Z a ×ˢ V a
  let N' := fun a : β => N (slot a.1)
  let ref := fun a : β => lab (slot a.1)
  have vr (a : β) : H3VertexRealizesV5 O (ref a) (N' a) := real (slot a.1)
  obtain ⟨I,i,k,E,Vs,Vt,zs,ts,zt,tt,_,base,h,ch,tnext⟩ := fnext
  obtain ⟨J₁,fJ,l,L',t,keep,atlas,ht,_,good,cover,_,joint,physical,_,coincide,shaft,_⟩ := tnext
  let _ : Fintype J₁ := fJ
  let Λ := Σ e, ↥(keep e)
  let T : Λ → H3OriginTileV6 D := fun u =>
    let z := atlas u.1 u.2.val
    ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,
      z.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2.2.2⟩
  let H₀ : H3OriginAtlasV6 D ι β Λ :=
    ⟨ref,N',U,g,M,index,angle,core,fun u => i (l u.1),fun u => k (l u.1),T⟩
  refine ⟨β,Λ,inferInstance,inferInstance,H₀,r,η,t,hr,hη,ht,shaft,?_,hC,hh,?_,?_,?_,?_,?_⟩
  · intro a
    obtain ⟨u,v,_,_,s⟩ := local₀ a
    refine ⟨vr a,(transport O _ _ (vr a)).1,u.prod v,(hg a).1,?_⟩
    intro y hy
    have m := (s hy).2
    exact ⟨m.2.1,m.1.1,m.1.2,(hg a).2 y hy⟩
  · intro a b y hy v hv same
    obtain ⟨e,he,ke,_,x,hx,w⟩ := cover a b y ⟨hy,v,hv,same⟩
    exact ⟨⟨e,x,hx⟩,he,ke,w⟩
  · rintro ⟨e,x,hx⟩
    obtain ⟨ow',_,sub,ot,_,_,st,os,_,_,ss,pz,lz,pt,lt,pu,lu,pv,lv,
      ox,_,_,sx,pr,rz,rt,dat,small,send,rev,_⟩ := good e x hx
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ac,_,_,su,mv,ov,_⟩ := h (l e)
    have rule' := rule (i (l e)) (k (l e)) _ su mv ov ac
    have inc := Set.prod_mono sub st
    refine ⟨ow',sub.trans (base _),ot,os,ox,sx,pz,pt,pu,pv,pr,rz,rt,
      inc.trans su,fun _ m => mv (inc m),rule'.1.mono inc,?_,send,rev,?_⟩
    · intro p mp
      have es := ch (l e)
      obtain ⟨pa,pb,hit⟩ := es.2.2 p (sub mp)
      obtain ⟨_,_,_,_,maps,phase,symbol,left,right,semi,_⟩ := dat p mp
      refine ⟨pa,pb,fun q mq => rule'.2 (p,q) (inc ⟨mp,mq⟩),symbol,maps,phase,left,right,?_⟩
      intro V' L z t' u v ov' sv ol sl pz' lz' pt' lt' pu' lu' pv' lv' mχ mΦ
      have sem := semi L V' u v z t' ol (sl.trans ss) ov' sv pu' (lu'.trans lu)
        pv' (lv'.trans lv) pz' lz' pt' lt' mχ mΦ
      have ia := vr (i (l e))
      have jb := vr (k (l e))
      have ia' := monoTube (sv.trans st) (lz'.trans lz) (lt'.trans lt)
      have jb' := (monoTube (sl.trans ss) (lu'.trans lu) (lv'.trans lv)).trans es.2.1
      have sheaf := (old₀ p (gp (base (l e) (sub mp)))).1.2.1 (ref (i (l e))) (ref (k (l e)))
      refine ⟨(transport O _ _ ia).2 O _ _ jb p pa p pb V' L z t' u v _ _ _ _ _
        ov' pz' pt' (ia'.trans es.1) ol pu' pv' jb'
        (fun z hz => (hit z (ia' hz)).1)
        (fun _ hz => jb.subset p pb (jb.maps p pb (jb' hz))) ?_ sheaf sem,sem⟩
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨_,mΦ hz,(hit z (ia' hz)).2.symm⟩
    · intro C oc sc V' L z t' u v ov' sv ol sl pz' lz' pt' lt' pu' lu' pv' lv'
      exact (small C oc sc L V' u v z t' ol sl ov' sv pu' (lu'.trans lu)
        pv' (lv'.trans lv) pz' lz' pt' lt').1
  · intro e f' g' h₁ h₂ h₃ Z' F' L' i' j' k' p p₁ p₂ p₃ q q₁ q₂ y w q₃
    obtain ⟨xy,N₀,r₀,r₁,r₂,_,r₃,on',mn,sn,pr,lr,pr₁,pr₂,_,_,pr₃,vi,vf,vj,_,vk,
      _,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,win⟩ :=
      joint e.1 f'.1 g'.1 e.2.val f'.2.val g'.2.val e.2.property f'.2.property g'.2.property
        h₁ h₂ h₃ p p₁ p₂ p₃ q q₁ q₂ q₃
    refine ⟨xy,N₀,r₀,r₁,r₂,r₃,on',mn,sn,pr,lr,pr₁,pr₂,pr₃,vi,vf,vj,vk,?_⟩
    intro μ hμ
    obtain ⟨ij,jk,ik,_,_,_,_,_,_,_,unitary,principal,act⟩ := win μ hμ
    exact ⟨ij,jk,ik,unitary,principal,act⟩
  · intro e f'
    exact coincide e.1 f'.1 e.2.val e.2.property f'.2.val f'.2.property
  intro s ms
  let p : D × MPt := (s,0)
  have mg := (hb s ms).1.2
  have std : OpIsLocallyStandardModuleAtV2 (O s) 0 := by
    rw [show O s = O₀ s from eq p mg]
    exact (first s (subP p (gp mg)).1).2.1
  have nc : (O s).coneFrame 0 ≠ 0 := nz p mg
  obtain ⟨edges,_,α,fα,ix,F,Z',fits,all,move,_,_,_,rat,normalize⟩ := physical s ms
  have mark : f1CalibratedConePt ∈ f1SkyConeSet :=
    ⟨fun h => one_ne_zero (congrArg Prod.fst h),by simp [f1CalibratedConePt]⟩
  obtain ⟨o,mo⟩ := all _ mark
  refine ⟨α,fα,ix,F,Z',o,mo,fits,all,move,rat,?_⟩
  intro target ht'
  obtain ⟨b,bo,bn,sol,unique,square⟩ := normalize o _ (div_ne_zero ht' nc)
  have recov (a : α) := recover O p std _ _ _ _ (fits a).1 (bn a)
  refine ⟨b,(eq_div_iff nc).mp bo,bn,sol,fun f' hf' he => frameUnits nc ht' he (unique f' hf'),
    fun a => (recov a).1,?_⟩
  intro a d z mz e ea ed mp mq X₀ V₀ ox mx ov mv
  have edge := edges (ix a) (ix d) _ ((T e).send p)
    ⟨e.1,e.2.val,e.2.property,ea,ed,mp,mq,rfl⟩
  have me := move a d z mz
  obtain ⟨X,L'',ox',mx',sx,ol',ml',sl,hij,hji,anQ,eqQ⟩ :=
    square a d z mz _ edge X₀ V₀ ox mx ov (me.symm ▸ mv)
  exact ⟨X,L'',ox',mx',sx,ol',me ▸ ml',sl,hij,hji,
    (recov a).2 _ _ _ _ (fits d).1 (bn d) _ X L'' ox' (sx.trans inter_subset_right)
      ol' (sl.trans inter_subset_right) hij anQ eqQ⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
