module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_paired_origin_square_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_origin_hom_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_change_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical


set_option maxRecDepth 8000
set_option maxHeartbeats 4800000

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩
private lemma eqJets (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {l : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z)
    (hv : h4JointModuleFamilyV1 Δ Z l v)
    (he : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    ∀ (a : ℤ) (n : ℕ) (z : E × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
      h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2) := by
  have ho : IsOpen (Δ ×ˢ h3ConeDom Z) := hΔ.prod (hZ.prod isOpen_ne)
  intro a n z hz
  refine (jets (E × H3ModPt) ℂ ℂ).2.1 n z _ _ ?_
    (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
      he _ hx.1 a _ (conePt hx.2.1 hx.2.2))
  by_cases ha : l < a
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
        ((hv.1 _ hx.1).1 a ha _ (conePt hx.2.1 hx.2.2)).symm)
  · have e : a = l - ((l - a).toNat : ℤ) := by omega
    rw [e]
    exact hv.2.1 (l - a).toNat z hz

private lemma actJoint {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {i : H3JointVertexV5 (D × MPt)} {V : Set H3ModQ} {r : ℝ}
    {W : Set F1PhasePt} {Ω : Set D} {N : Set (D × MPt)}
    (h : H3OriginActionLawsV6 i) (oj : IsOpen i.old) (cj : f1IsConic i.old)
    (oN : IsOpen N) (proj : ∀ p ∈ N, p.1 ∈ Ω)
    (hi : N ⊆ i.W) (ov : IsOpen V) (pr : 0 < r)
    (sv : h3Tube V r r ⊆ h3Tube i.V i.z i.θ)
    (m : ∀ p ∈ N, MapsTo (i.f p) (h3Tube V r r) W)
    (inc : ∀ p ∈ N, MapsTo (i.f p) (h3Tube V r r) i.old)
    {P : D → F1ZSym} (hp : f4FamilyIsAnalytic 0 Ω W P)
    {d : ℤ} {v : D × MPt → OpModSec} (hv : h4JointModuleFamilyV1 N V d v) :
    h4JointModuleFamilyV1 N V d (fun p => h3OriginActionV6 i p (P p.1) (v p)) := by
  have ox : IsOpen (W ∩ i.old) := hp.1.2.1.inter oj
  have cx : f1IsConic (W ∩ i.old) :=
    fun x hx c hc => ⟨hp.1.2.2.1 x hx.1 c hc,cj x hx.2 c hc⟩
  have hP : h2FamilyIsAnalytic 0 N (W ∩ i.old) (fun p => P p.1) := by
    refine ⟨⟨oN,ox,cx,fun p hpn n hn q hq => hp.1.2.2.2.1 p.1 (proj p hpn) n hn q hq.1,
      fun l => ⟨?_,fun p hpn q hq => (hp.1.2.2.2.2 l).2 _ (proj p hpn) _ hq.1⟩⟩,?_⟩
    · intro x hx
      let J := fun x : (D × MPt) × F1PhasePt => (x.1.1,x.2)
      have hj : AnalyticAt ℂ J x := (analyticAt_fst.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
      exact ((hp.1.2.2.2.2 l).1 (J x) ⟨proj _ hx.1,hx.2.1⟩).comp hj
    intro K M ck sk cm sm
    obtain ⟨c,a,pc,pa,bd⟩ := hp.2 (Prod.fst '' K) M (ck.image continuous_fst)
      (by rintro _ ⟨p,hp,rfl⟩; exact proj p (sk hp)) cm (sm.trans inter_subset_left)
    exact ⟨c,a,pc,pa,fun p q => bd _ ⟨p,q,rfl⟩⟩
  have maps (p : D × MPt) (q : p ∈ N) : MapsTo (i.f p) (h3Tube V r r) (W ∩ i.old) :=
    fun _ x => ⟨m p q x,inc p q x⟩
  simpa only [zero_add] using
    ((h V r r (W ∩ i.old) ov pr pr sv ox cx inter_subset_right).2
      N oN hi maps 0 d _ _ hP hv).2.1


private lemma inv (v : OpModSec) : opModSecConj (opModSecConj v) = v := by
  funext d q t
  simp [opModSecConj, conjAngular]

private lemma part {V X : Set H3ModQ} {l : ℤ} {v : OpModSec} (ov : IsOpen V) (s : V ⊆ X)
    (hv : opModIsAnalytic l (h1SymbolCone X) v) : opModIsAnalytic l (h1SymbolCone V) v := by
  have sub : h1SymbolCone V ⊆ h1SymbolCone X := fun _ h => ⟨s h.1,h.2⟩
  have sub' : opModToH3Set (h1SymbolCone V) ⊆ opModToH3Set (h1SymbolCone X) :=
    fun _ h => sub h
  refine ⟨fun m e x h => hv.1 m e x (sub h),?_,?_,fun _ h => h.2,
    fun n => ⟨fun _ h => (hv.2.2.2.2.1 n).1 _ (sub' h),
      fun _ h => (hv.2.2.2.2.1 n).2 _ (sub' h)⟩,fun K c r => hv.2.2.2.2.2 K c (r.trans sub')⟩
  · have eqv : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
      ext x
      simp only [opModToH3Set, h1SymbolCone, h3ConeDom, mem_ofPred_eq, vec_eta]
    rw [eqv]
    exact ov.prod isOpen_ne
  · exact fun _ h _ e => ⟨h.1,mul_ne_zero e h.2⟩

private lemma partJ {V X : Set H3ModQ} {C : Set E} {l : ℤ} {v : E → OpModSec}
    (ov : IsOpen V) (s : V ⊆ X) (hv : h4JointModuleFamilyV1 C X l v) :
    h4JointModuleFamilyV1 C V l v := by
  have i : h3ConeDom V ⊆ h3ConeDom X := fun _ h => ⟨s h.1,h.2⟩
  exact ⟨fun _ h => part ov s (hv.1 _ h),fun n x h => hv.2.1 n x ⟨h.1,i h.2⟩,
    fun K W a b c d => hv.2.2 K W a b c (d.trans i)⟩

private lemma tm {V W : Set H3ModQ} {z θ Z Θ : ℝ}
    (s : V ⊆ W) (r : z ≤ Z) (t : θ ≤ Θ) : h3Tube V z θ ⊆ h3Tube W Z Θ :=
  fun _ h => ⟨h.1,s h.2.1,h.2.2.1.trans_le r,h.2.2.2.1.trans_le t,h.2.2.2.2.trans_le t⟩

theorem S_h_4_paired_origin_square_v6_v1
    (hom : T_h_4_mixed_origin_hom_v6)
    (actions : T_h_3_origin_action_v6)
    (chg : T_h_4_origin_change_v6)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (jets : T_h_5_finite_analytic_jets_v1) : T_h_4_paired_origin_square_v6 := by
  intro D ι κ _ _ _ O O' i j a b Δ A B g s k back p v χ ψ J ct cs L M
    ax w Φ Ψ K H lam gain read std av bv pair pa pb pd va wb ga gb ch ph jh
    atp asp nt ns lp mp root
  obtain ⟨Ω,St,R,Ss,z,t,r,F,G,o,m,ot,pt,vt,orr,pr,os,ws,lμ,lq,pz,pt',pr',tu,ts,
    af,ag,ac,ac',al,aj,ar,fr,gr,rel,fib⟩ :=
    hom O O' i j a b Δ A B g s k back p v χ ψ J ct cs L M av bv pair pa pb pd va wb
      ga gb ch ph jh atp asp nt ns lp mp root
  refine ⟨Ω,St,R,Ss,z,t,r,F,G,o,m,ot,pt,vt,orr,pr,os,ws,lμ,lq,pz,pt',pr',tu,ts,
    af,ag,ac,ac',al,aj,ar,fr,gr,rel,?_,fib⟩
  have aa := (actions O i a av).1
  have ba := (actions O' j b bv).1
  intro μ hμ q hq
  have image (ν) (hν : ν ∈ Ω) : χ ν '' St ⊆ R := (fib ν hν).2.2.2.2.2.2.2.2.2.1
  have localAt (X) (hx : IsOpen X) (h : χ μ q ∈ X) (s : X ⊆ R) :=
    (fib μ hμ).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q hq X St hx h s ot hq (Subset.refl _)
  obtain ⟨C,N₀,P,u₀,d,oc,mc,sc,_,_,_,op',qp,rp,_,_,_,hd,dr,first⟩ :=
    localAt R orr (image μ hμ (mem_image_of_mem _ hq)) (Subset.refl R)
  obtain ⟨C',N,P',u,d',oc',mc',sc',on',qn,nt',_,_,_,hu,uz,ut,_,_,second⟩ :=
    localAt P op' qp rp
  let Δ' := C ∩ C'
  have oo : IsOpen Δ' := oc.inter oc'
  have sub : Δ' ⊆ Ω := inter_subset_left.trans sc
  have inc : h3Tube P r r ⊆ h3Tube b.V b.z b.θ :=
    (tm rp le_rfl le_rfl).trans ts
  have inc' : h3Tube N u u ⊆ h3Tube a.V a.z a.θ :=
    (tm nt' uz ut).trans tu
  have fwd (ν) (m : ν ∈ Δ') := (second ν m.2).2.2.2.2.2.1
  have rev (ν) (m : ν ∈ Δ') := (first ν m.1).2.2.2.2.2.2
  have f (ν) (m : ν ∈ Δ') := (second ν m.2).2.1
  have h (ν) (m : ν ∈ Δ') := (first ν m.1).2.2.1
  refine ⟨Δ',N,P,u,d,oo,⟨mc,mc'⟩,sub,on',qn,nt',op',qp,rp,hu,uz,ut,hd,dr,
    fun ν m => ⟨f ν m,h ν m,fwd ν m,rev ν m⟩,?_⟩
  intro Za Zb hza hzb unit ra rb Jf Jr
  let I := fun ν => χ ν '' St
  let X := fun ν => a.f ν '' h3Tube N u u
  let Y := fun ν => b.f ν '' h3Tube P r r
  have am (ν) (hν : ν ∈ Δ') := (fib ν (sub hν)).1
  have bm (ν) (hν : ν ∈ Δ') := (fib ν (sub hν)).2.1
  have dm (ν) (hν : ν ∈ Δ') := (fib ν (sub hν)).2.2.1
  have axx (ν) (hν : ν ∈ Δ') : MapsTo (a.f ν) (h3Tube N u u) A :=
    fun _ h => ((fib ν (sub hν)).2.2.2.2.2.2.2.2.2.2.2.1 _ (tm nt' uz ut h)).1
  have byy (ν) (hν : ν ∈ Δ') : MapsTo (b.f ν) (h3Tube P r r) B :=
    fun _ h => ((fib ν (sub hν)).2.2.2.2.2.2.2.2.2.2.2.2.1 _ (tm rp le_rfl le_rfl h)).1
  have ao (ν) (hν : ν ∈ Δ') : MapsTo (a.f ν) (h3Tube N u u) a.old :=
    fun z h => (fwd ν hν).2.2.1 ⟨z,h,rfl⟩
  have bo (ν) (hν : ν ∈ Δ') : MapsTo (b.f ν) (h3Tube P r r) b.old :=
    fun z h => (fwd ν hν).2.2.2.2.2.1 ⟨z,h,rfl⟩
  have ua (ν) (m : ν ∈ Δ') := tools.1.1 A (X ν) (Za ν.1)
    (fwd ν m).1 (fwd ν m).2.1 (image_subset_iff.mpr (axx ν m)) (unit _ (dm ν m)).1
  have ub (ν) (m : ν ∈ Δ') := tools.1.1 B (Y ν) (Zb ν.1)
    (fwd ν m).2.2.2.1 (fwd ν m).2.2.2.2.1 (image_subset_iff.mpr (byy ν m))
      (unit _ (dm ν m)).2.1
  have mula (ν) (m : ν ∈ Δ') := (aa N u u (X ν) on' hu hu inc'
    (fwd ν m).1 (fwd ν m).2.1 (fwd ν m).2.2.1).1 ν (am ν m) (fun z h => ⟨z,h,rfl⟩)
  have mulb (ν) (m : ν ∈ Δ') := (ba P r r (Y ν) op' pr' pr' inc
    (fwd ν m).2.2.2.1 (fwd ν m).2.2.2.2.1 (fwd ν m).2.2.2.2.2.1).1 ν (bm ν m)
      (fun z h => ⟨z,h,rfl⟩)
  have eq1 (ν) (m : ν ∈ Δ') (l : ℤ) v (hv : opModIsAnalytic l (h1SymbolCone St) v) :
      opModEqOn (h1SymbolCone N) (Jf ν (Jr ν v)) (ra ν v) := by
    have rg := (rev ν m).2.2.2.2.2.2.2.2
    have gt := rg.2.2.2.1 l _ hv
    have af := (fwd ν m).2.2.2.2.2.2.2.2
    have ff := af.2.2.2.1 l _ gt
    have eq := (fib ν (sub m)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l v hv
    have unitEq : f1ZEqOn (X ν) (k ν.1 (Zb ν.1)) (Za ν.1) :=
      fun n x hx => (unit _ (dm ν m)).2.2 x ((image_subset_iff.mpr (axx ν m)) hx)
        ((image_subset_iff.mpr (byy ν m)) ((fwd ν m).2.2.2.2.2.2.1 hx)) n
    have azb := ((fwd ν m).2.2.2.2.2.2.2.1.2.2.2.2.1 0 _ (ub ν m).1).1
    have cc := (mula ν m).1 0 l _ _ _ _ azb (ua ν m).1 ff (part on' nt' hv) unitEq
      (fun n x h => eq n x ⟨nt' h.1,h.2⟩)
    have st := af.2.2.2.2 0 l _ _ (ub ν m).1 gt
    change opModEqOn _ (F ν (opModSecConj (opModSecConj (rb ν (G ν v))))) _
    rw [inv]
    exact fun l x h => (st l x h).trans (cc l x h)
  have eq2 (ν) (m : ν ∈ Δ') (l : ℤ) v (hv : opModIsAnalytic l (h1SymbolCone R) v) :
      opModEqOn (h1SymbolCone P) (rb ν (G ν (F ν v))) (rb ν v) := by
    have frm := fib ν (sub m)
    have hI := part frm.2.2.2.2.2.1 (image ν (sub m)) hv
    have fv := frm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 l _ hI
    have gv := (rev ν m).2.2.2.2.2.2.2.2.2.2.2.1 l _ fv
    have eq := frm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l v hI
    exact (mulb ν m).1 0 l _ _ _ _ (ub ν m).1 (ub ν m).1 gv (part op' rp hv)
      (fun _ _ _ => rfl) (fun n u hu => eq n u ⟨h ν m hu.1,hu.2⟩)
  have bjoint := fun (l) (v : D × MPt → OpModSec) (hv : h4JointModuleFamilyV1 Δ' P l v) =>
    actJoint ba bv.pair.second bv.pair.cone' oo dm (fun _ m => bm _ m)
      op' pr' inc byy bo hzb hv
  have backward := (rel Δ' oo sub).1 P St op' rp ot (Subset.refl _) |>.2 h
  refine ⟨?_,?_,?_⟩
  · intro l v hv
    have ac := bjoint l _ (backward l v hv)
    have ec := fun ν m => eq1 ν m l _ (hv.1 ν m)
    have av' := actJoint aa av.pair.second av.pair.cone' oo dm (fun _ m => am _ m)
      on' hu inc' axx ao hza (partJ on' nt' hv)
    have cj : h4JointModuleFamilyV1 Δ' N l (fun ν => Jf ν (Jr ν (v ν))) := by
      simp only [Jf,Jr,inv]
      exact ((rel Δ' oo sub).1 P N op' rp on' nt').1 f l _ ac
    exact ⟨ac,cj,av',ec,eqJets jets oo on' cj ec⟩
  · intro l v hv
    have go := ((rel Δ' oo sub).1 R St orr (Subset.refl _) ot (Subset.refl _)).1
      (fun ν n _ e => image ν (sub n) (mem_image_of_mem _ e)) l v hv
    have bc := bjoint l _ (backward l _ go)
    have ec := fun ν m => eq2 ν m l _ (hv.1 ν m)
    exact ⟨bc,bjoint l _ (partJ op' rp hv),ec,eqJets jets oo op' bc ec⟩
  intro ν m
  refine ⟨eq1 ν m,?_,?_⟩
  · intro l v hv n y hy
    exact congrArg star (eq2 ν m l _ hv n (conjAngular y.1,star y.2) hy)
  intro v hv
  have side := fwd ν m
  have unit := chg b a ν P N r r u u (Y ν) (X ν) (Zb ν.1)
    ba aa (bm ν m) (am ν m) op' pr' pr' inc on' hu hu inc'
    side.2.2.2.1 side.2.2.2.2.1 side.2.2.2.2.2.1 (fun z h => ⟨z,h,rfl⟩)
    side.1 side.2.1 side.2.2.1 (fun z h => ⟨z,h,rfl⟩) (ub ν m)
  exact (unit.1 _ (ub ν m)).2 _ ((rev ν m).2.2.2.2.2.2.2.2.2.2.2.1 0 v hv)

end ProjectiveTwistorEinsteinGerms.Cards

end
