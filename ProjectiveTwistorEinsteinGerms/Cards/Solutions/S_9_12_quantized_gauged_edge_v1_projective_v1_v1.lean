module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_edge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_intersections_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compose_fixed_joint_window_transports_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma gg912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma gg912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma gg912_restrict {Ω B : Set E} {S U X Y : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 B S U Φ A)
    (hΩ : IsOpen Ω) (hb : Ω ⊆ B) (hx : IsOpen X) (hxc : f1IsConic X) (hxs : X ⊆ S)
    (hy : IsOpen Y) (hyc : f1IsConic Y) (hyu : Y ⊆ U) (hm : ∀ p ∈ Ω, MapsTo (Φ p) Y X) :
    h912ForwardEdgeV1 Ω X Y Φ A :=
  ⟨hΩ,hx,hxc,hy,hyc,h.cont.mono (Set.prod_mono hb hyu),
    fun p hp q hq => h.homog p (hb hp) q (hyu hq),hm,
    fun p hp V W hV hVc hvx hW hWc hwy =>
      h.sheaf p (hb hp) V W hV hVc (hvx.trans hxs) hW hWc (hwy.trans hyu),
    fun Δ V W hΔ hd hV hVc hvx hW hWc hwy =>
      h.transport Δ V W hΔ (hd.trans hb) hV hVc (hvx.trans hxs) hW hWc (hwy.trans hyu)⟩

-- Fibrewise locality uses a preimage. The joint transport theorem
-- chooses local rectangles and glues the Gevrey estimates on compacts.
private lemma gg912_comp
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    {Ω : Set E} {S M U : Set F1PhasePt}
    {a b : E → F1PhasePt → F1PhasePt} {A B : E → F1ZSym → F1ZSym}
    (ha : h912ForwardEdgeV1 Ω S M a A) (hb : h912ForwardEdgeV1 Ω M U b B) :
    h912ForwardEdgeV1 Ω S U (fun p q => a p (b p q)) (fun p P => B p (A p P)) := by
  refine ⟨ha.paramOpen,ha.srcOpen,ha.srcConic,hb.tgtOpen,hb.tgtConic,?_,?_,?_,?_,?_⟩
  · exact ha.cont.comp (continuousOn_fst.prodMk hb.cont)
      (fun x hx => ⟨hx.1,hb.maps x.1 hx.1 hx.2⟩)
  · intro p hp q hq c hc
    exact (congrArg (a p) (hb.homog p hp q hq c hc)).trans
      (ha.homog p hp _ (hb.maps p hp hq) c hc)
  · exact fun p hp _ hq => ha.maps p hp (hb.maps p hp hq)
  · exact fun p hp => word S M U (A p) (B p) (a p) (b p) _
      ha.tgtOpen ha.tgtConic (gg912_cont ha hp) (ha.homog p hp)
      (hb.maps p hp) (fun _ _ => rfl) (ha.sheaf p hp) (hb.sheaf p hp)
  · intro Δ X Y hΔ hΔΩ hx hxc hxs hy hyc hyu hm m P hP
    exact joint Ω S M U a b A B ha.paramOpen ha.tgtOpen ha.tgtConic ha.cont hb.cont
      ha.homog hb.homog hb.maps
      (fun D V W n Q hD hd hv hvc hv' hw hwc hw' hf =>
        ha.transport D V W hD hd hv hvc hv' hw hwc hw' hf n Q)
      (fun D V W n Q hD hd hv hvc hv' hw hwc hw' hf =>
        hb.transport D V W hD hd hv hvc hv' hw hwc hw' hf n Q)
      Δ X Y m P hΔ hΔΩ hx hxc hxs hy hyc hyu hm hP

private lemma gg912_cut (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B : Set E} {X Y : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {A : E → F1ZSym → F1ZSym} (h : h912ForwardEdgeV1 B X Y f A)
    {p : E} (hp : p ∈ B) {q : F1PhasePt} (hq : q ∈ Y)
    {I J : Set F1PhasePt} (hi : IsOpen I) (hic : f1IsConic I) (hqi : q ∈ I)
    (hj : IsOpen J) (hjc : f1IsConic J) (hqj : f p q ∈ J) :
    ∃ (Δ : Set E) (D : Set F1PhasePt), IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ B ∧
      IsOpen D ∧ f1IsConic D ∧ q ∈ D ∧ D ⊆ Y ∧ D ⊆ I ∧
      ∀ a ∈ Δ, MapsTo (f a) D J := by
  obtain ⟨Δ,D,ho,hm,hs,hDo,hDc,hDq,hDY,hMap⟩ :=
    rect B Y J f h.paramOpen h.tgtOpen h.tgtConic hj hjc h.cont h.homog p hp q hq hqj
  exact ⟨Δ,D ∩ I,ho,hm,hs,hDo.inter hi,gg912_inter hDc hic,⟨hDq,hqi⟩,
    fun _ hz => hDY hz.1,inter_subset_right,fun a ha _ hz => hMap a ha hz.1⟩

private lemma gg912_pre {Ω : Set E} {S U V : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω)
    (hv : IsOpen V) (hc : f1IsConic V) :
    IsOpen (U ∩ Φ p ⁻¹' V) ∧ f1IsConic (U ∩ Φ p ⁻¹' V) := by
  refine ⟨(gg912_cont h hp).isOpen_inter_preimage h.tgtOpen hv,?_⟩
  intro q hq c hn
  refine ⟨h.tgtConic q hq.1 c hn,?_⟩
  change Φ p (q.1,c • q.2) ∈ V
  rw [h.homog p hp q hq.1 c hn]
  exact hc _ hq.2 c hn

private theorem gg912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩

private lemma gg912_subunit {W D : Set F1PhasePt} {Q : F1ZSym}
    (hw : IsOpen W) (hc : f1IsConic W) (hs : W ⊆ D) (h : g5IsNormalizedUnitary D Q) :
    g5IsNormalizedUnitary W Q :=
  ⟨gg912_analytic_mono hw hc hs h.1, ⟨fun d hd q hq => h.2.1.1 d hd q (hs hq),
    fun q hq => h.2.1.2 q (hs hq)⟩,fun d q hq => h.2.2.1 d q (hs hq),
    fun d q hq => h.2.2.2 d q (hs hq)⟩

-- Reverse a change of chart near the actual image. The small old cone
-- becomes the return cone. The two cancellation tests exchange roles.
private lemma gg912_reverse (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B : Set E} {S U V W : Set F1PhasePt}
    {f g : E → F1PhasePt → F1PhasePt} {A R : E → F1ZSym → F1ZSym}
    (a : h912InverseEdgeV1 B S U V W f g A R)
    (right : ∀ p ∈ B, ∀ z ∈ V, f p (g p z) = z)
    {p : E} (hp : p ∈ B) {x : F1PhasePt} (hx : x ∈ W) :
    ∃ Ω I, p ∈ Ω ∧ Ω ⊆ B ∧ f p x ∈ I ∧ h912InverseEdgeV1 Ω U V W I g f R A := by
  obtain ⟨Ω,I,ho,hp',hb,hi,hc,hz,hiv,hm⟩ :=
    rect B V W g a.rev.paramOpen a.rev.tgtOpen a.rev.tgtConic a.innerOpen a.innerConic
      a.rev.cont a.rev.homog p hp _ (a.innerMaps p hp hx)
      (by rw [a.left p hp x (a.innerSub hx)]; exact hx)
  refine ⟨Ω,I,hp',hb,hz,⟨?_,?_,a.innerSub,hi,hc,hiv,hm,fun r hr => right r (hb hr),?_,?_⟩⟩
  · exact gg912_restrict a.rev ho hb a.rev.srcOpen a.rev.srcConic Subset.rfl
      a.rev.tgtOpen a.rev.tgtConic Subset.rfl (fun r hr => a.rev.maps r (hb hr))
  · exact gg912_restrict a.fwd ho hb a.rev.tgtOpen a.rev.tgtConic a.revSub
      a.innerOpen a.innerConic a.innerSub (fun r hr => a.innerMaps r (hb hr))
  · intro r hr X Y Z ox cx sx oy cy sy oz cz sz sZ
    exact a.cancelTgt r (hb hr) X Y Z ox cx sx oy cy sy oz cz sz sZ
  · intro r hr Y Z L oy cy sy oz cz sz ol cl sl sL
    exact a.cancelSrc r (hb hr) Y Z L oy cy (sy.trans a.revSub)
      oz cz (sz.trans a.innerSub) ol cl (sl.trans hiv) sL

-- Product of inverse edges around a specified phase. Only one of the
-- two right phase identities is needed. In both applications it comes
-- from the chart, so the original inverse need only have its given laws.
private lemma gg912_chain
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    {Ba Bb : Set E} {Sa Ua Va Wa Sb Ub Vb Wb : Set F1PhasePt}
    {f g h k : E → F1PhasePt → F1PhasePt} {A R B T : E → F1ZSym → F1ZSym}
    (a : h912InverseEdgeV1 Ba Sa Ua Va Wa f g A R)
    (b : h912InverseEdgeV1 Bb Sb Ub Vb Wb h k B T)
    (right : (∀ p ∈ Ba, ∀ z ∈ Va, f p (g p z) = z) ∨
      (∀ p ∈ Bb, ∀ z ∈ Vb, h p (k p z) = z))
    {p : E} (ha : p ∈ Ba) (hb : p ∈ Bb) {q : F1PhasePt}
    (hq : q ∈ Wb) (hq' : h p q ∈ Wa) :
    ∃ Ω U V I, p ∈ Ω ∧ Ω ⊆ Ba ∧ Ω ⊆ Bb ∧ q ∈ I ∧
      h912InverseEdgeV1 Ω Sa U V I (fun r z => f r (h r z)) (fun r z => k r (g r z))
        (fun r P => B r (A r P)) (fun r P => R r (T r P)) := by
  let M := Wa ∩ Vb
  have om : IsOpen M := a.innerOpen.inter b.rev.tgtOpen
  have cm := gg912_inter a.innerConic b.rev.tgtConic
  have qm : h p q ∈ M := ⟨hq',b.innerMaps p hb hq⟩
  obtain ⟨B₁,U,o₁,p₁,s₁,ou,cu,qu,uu,uw,hm⟩ :=
    gg912_cut rect b.fwd hb (b.innerSub hq) b.innerOpen b.innerConic hq om cm qm
  obtain ⟨B₂,L,o₂,p₂,_,ol,cl,ql,lv,lm,hl⟩ :=
    gg912_cut rect b.rev hb qm.2 om cm qm ou cu
      (by rw [b.left p hb q (b.innerSub hq)]; exact qu)
  obtain ⟨B₃,V,o₃,p₃,s₃,ov,cv,qv,vv,hv⟩ :=
    rect Ba Va L g a.rev.paramOpen a.rev.tgtOpen a.rev.tgtConic ol cl
      a.rev.cont a.rev.homog p ha _ (a.innerMaps p ha hq')
      (by rw [a.left p ha _ (a.innerSub hq')]; exact ql)
  let Δ := B₁ ∩ (B₂ ∩ B₃)
  have od := o₁.inter (o₂.inter o₃)
  have pd : p ∈ Δ := ⟨p₁,p₂,p₃⟩
  have da : Δ ⊆ Ba := fun _ hr => s₃ hr.2.2
  have db : Δ ⊆ Bb := fun _ hr => s₁ hr.1
  have mu : M ⊆ Ua := fun _ hz => a.innerSub hz.1
  have ms : M ⊆ Sb := fun _ hz => b.revSub hz.2
  have af := gg912_restrict a.fwd od da a.fwd.srcOpen a.fwd.srcConic Subset.rfl om cm mu
    (fun r hr _ hz => a.fwd.maps r (da hr) (mu hz))
  have bf := gg912_restrict b.fwd od db om cm ms ou cu uu (fun r hr => hm r hr.1)
  have ar := gg912_restrict a.rev od da ol cl (lm.trans mu) ov cv vv
    (fun r hr => hv r hr.2.2)
  have br := gg912_restrict b.rev od db ou cu uu ol cl lv (fun r hr => hl r hr.2.1)
  have forward := gg912_comp word joint af bf
  have back := gg912_comp word joint br ar
  obtain ⟨Ω,I,oΩ,pΩ,sΩ,oi,ci,qi,iu,mi⟩ :=
    rect Δ U V (fun r z => f r (h r z)) od ou cu ov cv forward.cont forward.homog p pd q qu qv
  refine ⟨Ω,U,V,I,pΩ,sΩ.trans da,sΩ.trans db,qi,⟨?_,?_,vv.trans a.revSub,oi,ci,iu,mi,?_,?_,?_⟩⟩
  · exact gg912_restrict forward oΩ sΩ forward.srcOpen forward.srcConic Subset.rfl
      ou cu Subset.rfl (fun r hr => forward.maps r (sΩ hr))
  · exact gg912_restrict back oΩ sΩ ou cu Subset.rfl
      ov cv Subset.rfl (fun r hr => back.maps r (sΩ hr))
  · intro r hr z hz
    exact (congrArg (k r) (a.left r (da (sΩ hr)) _ (mu (bf.maps r (sΩ hr) hz)))).trans
      (b.left r (db (sΩ hr)) z (uu hz))
  · intro r hr X Y Z ox cx xs oy cy yu oz cz zv zx fy gz m P hP
    have hd := sΩ hr
    let D := M ∩ f r ⁻¹' X
    let J := (L ∩ k r ⁻¹' Y) ∩ D
    obtain ⟨oD,cD⟩ := gg912_pre af hd ox cx
    obtain ⟨oK,cK⟩ := gg912_pre br hd oy cy
    have oJ : IsOpen J := oK.inter oD
    have cJ := gg912_inter cK cD
    have hY : MapsTo (h r) Y D := fun _ hz => ⟨bf.maps r hd (yu hz),fy hz⟩
    have gZ : MapsTo (g r) Z J := by
      intro z hz
      have hl' := ar.maps r hd (zv hz)
      refine ⟨⟨hl',gz hz⟩,lm hl',?_⟩
      change f r (g r z) ∈ X
      rcases right with e | e
      · rw [e r (da hd) z (vv (zv hz))]
        exact zx hz
      · have hxy : f r (h r (k r (g r z))) ∈ X := fy (gz hz)
        rw [e r (db hd) _ (lv hl')] at hxy
        exact hxy
    have hA := (af.sheaf r hd X D ox cx xs oD cD inter_subset_left
      (fun _ hz => hz.2)).2.2.2.2.1 m P hP
    have canB := b.cancelSrc r (db hd) D Y J oD cD (fun _ hz => ms hz.1)
      oy cy (yu.trans uu) oJ cJ (fun _ hz => lv hz.1.1) inter_subset_right hY
      (fun _ hz => hz.1.2) m _ hA.1
    have eq := (ar.sheaf r hd J Z oJ cJ (fun _ hz => hz.1.1) oz cz zv gZ).1 _ _ canB
    have canA := a.cancelSrc r (da hd) X D Z ox cx xs oD cD (fun _ hz => mu hz.1)
      oz cz (zv.trans vv) zx (fun _ hz => hz.2) (fun _ hz => (gZ hz).2) m P hP
    exact fun d z hz => (eq d z hz).trans (canA d z hz)
  · intro r hr Y Z H oy cy yu oz cz zv oh ch hi hy gz fh m P hP
    have hd := sΩ hr
    let D := L ∩ k r ⁻¹' Y
    let J := (M ∩ f r ⁻¹' Z) ∩ D
    obtain ⟨oD,cD⟩ := gg912_pre br hd oy cy
    obtain ⟨oF,cF⟩ := gg912_pre af hd oz cz
    have oJ : IsOpen J := oF.inter oD
    have cJ := gg912_inter cF cD
    have gZ : MapsTo (g r) Z D := fun _ hz => ⟨ar.maps r hd (zv hz),gz hz⟩
    have hH : MapsTo (h r) H J := by
      intro z hz
      have hM := bf.maps r hd (yu (hy hz))
      refine ⟨⟨hM,fh hz⟩,?_⟩
      have hD : g r (f r (h r z)) ∈ D := gZ (fh hz)
      rw [a.left r (da hd) _ (mu hM)] at hD
      exact hD
    have hT := (br.sheaf r hd Y D oy cy yu oD cD inter_subset_left
      (fun _ hz => hz.2)).2.2.2.2.1 m P hP
    have canA := a.cancelTgt r (da hd) D Z J oD cD (fun _ hz => mu (lm hz.1))
      oz cz (zv.trans vv) oJ cJ (fun _ hz => hz.1.1.1) inter_subset_right gZ
      (fun _ hz => hz.1.2) m _ hT.1
    have eq := (bf.sheaf r hd J H oJ cJ (fun _ hz => hz.1.1)
      oh ch (hi.trans iu) hH).1 _ _ canA
    have canB := b.cancelTgt r (db hd) Y J H oy cy (yu.trans uu)
      oJ cJ (fun _ hz => lv hz.2.1) oh ch ((hi.trans iu).trans uw) hy
      (fun _ hz => hz.2.2) hH m P hP
    exact fun d z hz => (eq d z hz).trans (canB d z hz)

set_option maxHeartbeats 1600000 in
/-- Apply the gauge comparison to the specified rechart. The old
equation also identifies a second gauge by restriction of its input
section. For existence use the actual original inverse between the
two chart changes, reversing the first chart through the marked ray. -/
theorem S_9_12_quantized_gauged_edge_v1_projective_v1_v1
    (intersections : T_9_12_quantized_intersections_v1_projective_v1)
    (gauge : T_9_12_gauged_edge_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1) :
    T_9_12_quantized_gauged_edge_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F n W cover
    c u d v P π Q i j w wj Φ φ G Ψ χ K edge
  have hi := cover.valid c u
  have hj := cover.valid d v
  constructor
  · intro B X J M Z N h sj jj zi nj Bt St Ut Vt Wt f g A R' b p₀ hp ht z₀ hz hzt H ho hH he
    have hs : z₀ ∈ f1ConicSector := (hi.tubes.2.2.2.2.1 (hi.edge.revSub (zi hz))).1
    have comp := gauge h b
    obtain ⟨Ω,Y,oΩ,pΩ,sB,sT,oY,cY,zY,yZ,yW,yS,eq⟩ :=
      comp.1 p₀ hp ht z₀ hz hzt hs H ho hH he
    obtain ⟨U',hg,hm,old,transfer⟩ := comp.2 Ω Y oΩ sB sT oY cY yZ yW yS eq
    have jt : J ⊆ wj.tgt := jj.trans hj.edge.innerSub
    have jO (p : P) (hp : p ∈ Ω) : J ⊆ (Q p).UOp j := by
      intro z hz
      have hh := (hj.projection p (sj (sB hp)) z (jt hz)).2.2.1
      rw [hj.label] at hh
      exact hh
    refine ⟨Ω,Y,U',oΩ,pΩ,sB,sT,oY,cY,zY,yZ,yW,yS,eq,hg,hm,jO,?_,?_,?_,transfer⟩
    · exact fun p hΩ => hg.oldUnique p hΩ hj.edge (sj (sB hΩ)) jt nj
    · intro B' X' J' M' Z' N' Ω' S' D' U₂ h' hg' p hp hp' hΩ' W' ow cw wy wz wd
      apply hg.oldUnique p hp hj.edge (sj (sB hp)) jt nj W' ow cw wy (U₂ p)
        (gg912_subunit ow cw wd (hg'.normalized p hΩ'))
      intro V ov cv _ hV P' hP
      have oX := ov.inter h'.left.srcOpen
      have cX := gg912_inter cv h'.left.srcConic
      exact hg'.comparison.sections p hΩ' (V ∩ X') W' oX cX inter_subset_right ow cw wd
        (fun _ hz => ⟨hV hz,h'.left.maps p hp' (wz hz)⟩) 0 P'
        (gg912_analytic_mono oX cX inter_subset_left hP)
    · intro p hp κ I h' k' T ht' a' b' hi' hj' he'
      exact old p hp hj.edge (sj (sB hp)) jt nj (Q p) I h' k' T ht'
        i j a' b' hi' hj' rfl he' (jO p hp)
  · intro s q r p₀ A σ τ y hc hu hd hv same t ht x xj z₀ zj
    obtain ⟨_,hQ,_,_,hy,ai,_,_,_,_,pair⟩ := intersections cover s c u q hc hu
    obtain ⟨_,_,_,_,atScale⟩ := pair d v r ⟨hd,hv,same⟩
    obtain ⟨hx,hxj,base,_⟩ := atScale t ht
    obtain ⟨B,hB,hE,B',D',J,M,Z,N,X,ob,pb,_,si,sj,od,cd,xd,dm,mi,jj,zi,nj,hm,he⟩ := base
    obtain ⟨hz,_,hzj,eq⟩ := hm p₀ pb x xd
    refine ⟨hQ,hy,hx,hxj,eq,⟨B',D',X,J,M,Z,N,ob,pb,si,sj,od,cd,xd,dm,mi,jj,zi,nj,hz,hzj,hm,he⟩,?_⟩
    obtain ⟨_,S,T,V',I,R',xi,_,_,inv⟩ := hE
    have original := inv B hB.1 Subset.rfl
    obtain ⟨B₁,U₁,V₁,I₁,p₁,s₁j,s₁b,x₁,mid⟩ :=
      gg912_chain rect word joint hj.edge original (.inl hj.phaseRight)
        (sj pb) hB.2.1 xi hxj
    obtain ⟨B₂,I₂,p₂,s₂i,z₂,rev⟩ := gg912_reverse rect hi.edge hi.phaseRight ai.inner hx
    have hzi : Ψ w p₀ z₀ = x := hi.edge.left p₀ ai.inner x (hi.edge.innerSub hx)
    have hz₁ : Ψ w p₀ z₀ ∈ I₁ := by rw [hzi]; exact x₁
    obtain ⟨Ω,U',V'',I',pΩ,s₁,s₂,zI,hK⟩ :=
      gg912_chain rect word joint mid rev
        (.inr (fun p hp z hz => hi.edge.left p (s₂i hp) z (hi.edge.innerSub hz)))
        p₁ p₂ z₂ hz₁
    have step : χ p₀ z₀ ∈ V'' := hK.innerMaps p₀ pΩ zI
    exact ⟨Ω,wj.src,U',V'',I',R',pΩ,s₂.trans s₂i,s₁.trans s₁j,
      (s₁.trans s₁b).trans hB.2.2.1,zI,(show χ p₀ z₀ = zj from eq) ▸ step,hK⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
