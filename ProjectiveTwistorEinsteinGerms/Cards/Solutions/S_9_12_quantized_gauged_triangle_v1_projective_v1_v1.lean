module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_triangle_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_module_triangle_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantized_gauged_edge_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_triangle_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology

private lemma qgt912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma qgt912_rect (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {A B : Set P} {S U D I : Set F1PhasePt}
    {f : P → F1PhasePt → F1PhasePt} {a : P → F1ZSym → F1ZSym}
    (edge : h912ForwardEdgeV1 A S U f a)
    (ob : IsOpen B) (ba : B ⊆ A) (od : IsOpen D) (cd : f1IsConic D) (du : D ⊆ U)
    (oi : IsOpen I) (ci : f1IsConic I) {p : P} (hp : p ∈ B)
    {z : F1PhasePt} (hz : z ∈ D) (hi : f p z ∈ I) :
    ∃ (Γ : Set P) (Y : Set F1PhasePt),
      IsOpen Γ ∧ p ∈ Γ ∧ Γ ⊆ B ∧ IsOpen Y ∧ f1IsConic Y ∧ z ∈ Y ∧ Y ⊆ D ∧
      ∀ μ ∈ Γ, MapsTo (f μ) Y I :=
  rect B D I f ob od cd oi ci (edge.cont.mono (Set.prod_mono ba du))
    (fun μ hμ y hy => edge.homog μ (ba hμ) y (du hy)) p hp z hz hi

set_option maxHeartbeats 3200000 in
/-- Rechart the two remaining transitions on their actual old domains.
Form three gauges first. Intersect the parents at the three designated
images, pull the middle cone back, and use normalized triangle descent.
A last inverse image keeps the initial old phase on the same product. -/
theorem S_9_12_quantized_gauged_triangle_v1_projective_v1_v1
    (cone : T_9_12_quantized_module_triangle_v1_projective_v1)
    (rechart : T_9_12_recharted_edge_v1)
    (gauge : T_9_12_quantized_gauged_edge_v1_projective_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (triangle : T_9_12_gauged_triangle_v1) :
    T_9_12_quantized_gauged_triangle_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites Can β F n W cover
    s c u q P π Q p₀ A idx i w σ y Φ φ G Ψ root hc hu
    d v r hd j wj t ht x xj parent e v' r' he l wl xl a₀ b₀ g₀ ξ χ η z₀ zj zl Cs
  obtain ⟨hp,hQ,eqy,hx,hxj,hxl,_,_,_,Ω,Dold,M,J,X,K,Z,N,T,_,pΩ,_,si,sj,sl,
    oDold,cDold,xD,dM,_,mi,jj,_,zi,nj,_,hm,ab,bc,ac,_,_,hg,_,_,oldComp,newComp,
    htri,original,_⟩ := cone cover s c u q hc hu d v r hd t ht parent e v' r' he
  have hi := (cover.valid c u).edge
  have hj := (cover.valid d v).edge
  have hl := (cover.valid e v').edge
  have center := hm p₀ pΩ x xD
  have zZ : z₀ ∈ Z := center.1
  have xjX : xj ∈ X := ab.sub center.2.1
  have jN : zj ∈ N := center.2.2.1
  have lT : zl ∈ T := center.2.2.2.2.1
  have χ₀ : χ p₀ z₀ = zj := center.2.2.2.2.2.1
  have ξ₀ : ξ p₀ z₀ = zl := center.2.2.2.2.2.2
  have η₀ : η p₀ zj = zl :=
    (congrArg (η p₀) χ₀.symm).trans ((newComp p₀ pΩ z₀ zZ).trans ξ₀)
  have jl₀ : Φ j l p₀ xj = xl := oldComp p₀ pΩ x (dM xD)
  -- The old j phase belongs to J, hence to X, the actual output
  -- domain of the old jl operator. Its image is the old l phase.
  have image : Φ j l p₀ xj ∈ wl.inv := by rw [jl₀]; exact hxl
  obtain ⟨Ω₂,D₂',J₂,M₂,Z₂,N₂,_,p₂,_,_,s₂,_,_,x₂,_,_,_,j₂,z₂,n₂,hm₂,bc'⟩ :=
    rechart bc hj hl p₀ pΩ (sj pΩ) (sl pΩ) xj xjX hxj image
  obtain ⟨Ω₃,D₃',J₃,M₃,Z₃,N₃,_,p₃,_,_,s₃,_,_,x₃,_,_,_,j₃,z₃,n₃,hm₃,ac'⟩ :=
    rechart ac hi hl p₀ pΩ (si pΩ) (sl pΩ) x (dM xD) hx hxl
  refine ⟨hp,hQ,eqy,hx,hxj,hxl,jl₀,χ₀,η₀,ξ₀,Ω,Ω₂,Ω₃,X,J,M,Z,N,T,
    K ∩ wl.tgt,J₂,M₂,Z₂,N₂,K ∩ wl.tgt,J₃,M₃,Z₃,N₃,original,htri,ab,bc',ac',?_⟩
  intro A₁ A₂ A₃ S₁ D₁ V₁ W₁ S₂ D₂ V₂ W₂ S₃ D₃ V₃ W₃
    f h m f' h' m' a' b' g' R₁ R₂ R₃ t₁ t₂ t₃ pa₁ pa₂ pa₃ zw₁ zw₂ zw₃ ef eh em
  obtain ⟨H₁,sub₁,oh₁,mem₁⟩ := mem_nhds_iff.mp ef
  obtain ⟨H₂,sub₂,oh₂,mem₂⟩ := mem_nhds_iff.mp eh
  obtain ⟨H₃,sub₃,oh₃,mem₃⟩ := mem_nhds_iff.mp em
  obtain ⟨B₁,G₁,Uij,ob₁,pb₁,b₁,ba₁,og₁,cg₁,zg₁,gz₁,gw₁,_,eq₁,ij,map₁,_⟩ :=
    (gauge cover c u d v).1 ab sj jj zi nj t₁ p₀ pΩ pa₁ z₀ zZ zw₁
      H₁ oh₁ mem₁ (fun _ hy => sub₁ hy)
  obtain ⟨B₂,G₂,Ujl,ob₂,pb₂,b₂,ba₂,og₂,cg₂,zg₂,gz₂,gw₂,_,eq₂,jl,map₂,_⟩ :=
    (gauge cover d v e v').1 bc' s₂ j₂ z₂ n₂ t₂ p₀ p₂ pa₂ zj (hm₂ p₀ p₂ xj x₂).1 zw₂
      H₂ oh₂ mem₂ (fun _ hy => sub₂ hy)
  obtain ⟨B₃,G₃,Uil,ob₃,pb₃,b₃,ba₃,og₃,cg₃,zg₃,gz₃,gw₃,_,eq₃,il,map₃,_⟩ :=
    (gauge cover c u e v').1 ac' s₃ j₃ z₃ n₃ t₃ p₀ p₃ pa₃ z₀ (hm₃ p₀ p₃ x x₃).1 zw₃
      H₃ oh₃ mem₃ (fun _ hy => sub₃ hy)
  refine ⟨B₁,B₂,B₃,G₁,G₂,G₃,Uij,Ujl,Uil,ij,jl,il,pb₁,pb₂,pb₃,zg₁,zg₂,zg₃,
    b₁,b₂,b₃,gz₁,gz₂,gz₃,?_⟩
  have fj : f p₀ z₀ = zj := (eq₁ p₀ pb₁ zg₁).symm.trans χ₀
  have hl' : h p₀ zj = zl := (eq₂ p₀ pb₂ zg₂).symm.trans η₀
  have ml : m p₀ z₀ = zl := (eq₃ p₀ pb₃ zg₃).symm.trans ξ₀
  have jS : zj ∈ S₁ := fj ▸ (map₁ p₀ pb₁ z₀ zg₁).2.2.2.1
  have l₂ : zl ∈ N₂ ∩ S₂ := by
    have r₂ := (map₂ p₀ pb₂ zj zg₂).2.2
    exact hl' ▸ (show h p₀ zj ∈ N₂ ∩ S₂ from ⟨r₂.1.1,r₂.2.1⟩)
  have l₃ : zl ∈ N₃ ∩ S₃ := by
    have r₃ := (map₃ p₀ pb₃ z₀ zg₃).2.2
    exact ml ▸ (show m p₀ z₀ ∈ N₃ ∩ S₃ from ⟨r₃.1.1,r₃.2.1⟩)
  intro B₀ D₀ L₀ Ct ob₀ pb₀ od₀ cd₀ zd₀ ol₀ cl₀ zl₀ unit law
  -- At i we need both output gauges, at j both the first source
  -- and the second output, at l all three actual symbol sources.
  let B' := ((B₀ ∩ B₁) ∩ B₂) ∩ B₃
  let D' := (D₀ ∩ G₁) ∩ G₃
  let I := (N ∩ S₁) ∩ G₂
  let J' := ((L₀ ∩ T) ∩ (N₂ ∩ S₂)) ∩ (N₃ ∩ S₃)
  have ob' : IsOpen B' := ((ob₀.inter ob₁).inter ob₂).inter ob₃
  have pb' : p₀ ∈ B' := ⟨⟨⟨pb₀,pb₁⟩,pb₂⟩,pb₃⟩
  have od' : IsOpen D' := (od₀.inter og₁).inter og₃
  have cd' : f1IsConic D' := qgt912_inter (qgt912_inter cd₀ cg₁) cg₃
  have zd' : z₀ ∈ D' := ⟨⟨zd₀,zg₁⟩,zg₃⟩
  have oi : IsOpen I := (ab.transition.srcOpen.inter t₁.fwd.srcOpen).inter og₂
  have ci : f1IsConic I :=
    qgt912_inter (qgt912_inter ab.transition.srcConic t₁.fwd.srcConic) cg₂
  have ji : zj ∈ I := ⟨⟨jN,jS⟩,zg₂⟩
  have ol : IsOpen J' :=
    ((ol₀.inter hg.srcOpen).inter (bc'.transition.srcOpen.inter t₂.fwd.srcOpen)).inter
      (ac'.transition.srcOpen.inter t₃.fwd.srcOpen)
  have cl : f1IsConic J' :=
    qgt912_inter (qgt912_inter (qgt912_inter cl₀ hg.srcConic)
      (qgt912_inter bc'.transition.srcConic t₂.fwd.srcConic))
      (qgt912_inter ac'.transition.srcConic t₃.fwd.srcConic)
  have ll : zl ∈ J' := ⟨⟨⟨zl₀,lT⟩,l₂⟩,l₃⟩
  have ba : B' ⊆ A₁ := fun _ hp' => ba₁ hp'.1.1.2
  have da : D' ⊆ D₁ := fun _ hz => t₁.innerSub (gw₁ hz.1.2)
  -- The independent middle phase agrees with the transported one
  -- only on its own gauge cone. Force the first image into that cone.
  obtain ⟨B₄,D₄,ob₄,pb₄,bb,od₄,cd₄,zd₄,dd,fI⟩ :=
    qgt912_rect rect t₁.fwd ob' ba od' cd' da oi ci pb' zd' (fj.symm ▸ ji)
  have b₄₀ : B₄ ⊆ B₀ := fun _ hμ => (bb hμ).1.1.1
  have b₄₁ : B₄ ⊆ B₁ := fun _ hμ => (bb hμ).1.1.2
  have b₄₂ : B₄ ⊆ B₂ := fun _ hμ => (bb hμ).1.2
  have b₄₃ : B₄ ⊆ B₃ := fun _ hμ => (bb hμ).2
  have d₄₀ : D₄ ⊆ D₀ := fun _ hz => (dd hz).1.1
  have d₄₁ : D₄ ⊆ G₁ := fun _ hz => (dd hz).1.2
  have d₄₃ : D₄ ⊆ G₃ := fun _ hz => (dd hz).2
  have d₄a := dd.trans da
  have d₄c := d₄₃.trans (gw₃.trans t₃.innerSub)
  have ib : I ⊆ D₂ := fun _ hz => t₂.innerSub (gw₂ hz.2)
  have phase : ∀ p ∈ B₄, ∀ z ∈ D₄,
      h p (f p z) = m p z ∧ ξ p z = m p z := by
    intro p hμ z hz
    have ea : χ p z = f p z := eq₁ p (b₄₁ hμ) (d₄₁ hz)
    have eb : η p (f p z) = h p (f p z) := eq₂ p (b₄₂ hμ) (fI p hμ hz).2
    have ec : ξ p z = m p z := eq₃ p (b₄₃ hμ) (d₄₃ hz)
    exact ⟨eb.symm.trans ((congrArg (η p) ea.symm).trans
      ((newComp p (b₁ (b₄₁ hμ)) z (gz₁ (d₄₁ hz))).trans ec)),ec⟩
  have compare := triangle (Ct := Ct) htri ij jl il t₁.fwd t₂.fwd t₃.fwd
    B₄ D₄ I J' ob₄ od₄ cd₄ oi ci ol cl (b₄₁.trans b₁) b₄₁ b₄₂ b₄₃
    (b₄₁.trans ba₁) (b₄₂.trans ba₂) (b₄₃.trans ba₃)
    (d₄₁.trans gz₁) d₄₁ d₄₃ d₄a d₄c
    (fun _ hq => hq.1) (fun _ hq => hq.2) (fun _ hq => hq.1.2) ib
    (fun _ hq => hq.1.1.2) (fun _ hq => hq.1.2) (fun _ hq => hq.2)
    (fun _ hq => hq.1.2.2) (fun _ hq => hq.2.2) phase
    (fun p hμ => tools.1.1 D₀ D₄ (Ct p) od₄ cd₄ d₄₀ (unit p (b₄₀ hμ)))
    (fun p hμ V' Y ov cv vl oy cy yd =>
      law p (b₄₀ hμ) V' Y ov cv (fun _ hv => (vl hv).1.1.1) oy cy (yd.trans d₄₀))
    p₀ pb₄ z₀ zd₄ (fj.symm ▸ ji) (ml.symm ▸ ll)
  obtain ⟨⟨Δ,H,R',pΔ,zH,fR,oΔ,db,oh,ch,hd₄,or',cr,ri,maps⟩,all⟩ := compare
  -- Recover an old neighbourhood through x, with all three images
  -- in these very same windows. This last step shrinks only the base
  -- of the new triangle, so all of its open restrictions still apply.
  have dΩ := db.trans (b₄₁.trans b₁)
  obtain ⟨B,Y,ob,pB,bd,oy,cy,xy,yd,gy⟩ :=
    qgt912_rect rect hi.fwd oΔ (dΩ.trans si) oDold cDold
      (dM.trans (mi.trans hi.innerSub)) oh ch pΔ xD zH
  have sb := bd.trans db
  have sb₁ := sb.trans b₄₁
  have sb₂ := sb.trans b₄₂
  have sb₃ := sb.trans b₄₃
  have sg₁ := hd₄.trans d₄₁
  have sg₃ := hd₄.trans d₄₃
  have sr₂ : R' ⊆ G₂ := fun _ hr => (ri hr).2
  have jR : zj ∈ R' := fj ▸ fR
  refine ⟨B,H,R',J',Y,ob,pB,sb.trans b₄₀,sb₁,sb₂,sb₃,
    sb₁.trans ba₁,sb₂.trans ba₂,sb₃.trans ba₃,oh,ch,zH,hd₄.trans d₄₀,sg₁,sg₃,
    hd₄.trans d₄a,hd₄.trans d₄c,or',cr,jR,fun _ hr => (ri hr).1,sr₂,ri.trans ib,
    ol,cl,ll,fun _ hr => hr.1.1.1,fun _ hr => hr.1.1.2,fun _ hr => hr.1.2,fun _ hr => hr.2,
    ?_,oy,cy,xy,yd.trans dM,?_,?_⟩
  · intro p hμ
    obtain ⟨mf,mh,mm⟩ := maps p (bd hμ)
    exact ⟨mf,mh,mm,(eq₁ p (sb₁ hμ)).mono sg₁,(eq₂ p (sb₂ hμ)).mono sr₂,
      (eq₃ p (sb₃ hμ)).mono sg₃,fun z hz => (phase p (sb hμ) z (hd₄ hz)).1⟩
  · intro p hμ z hz
    have hΩ := dΩ (bd hμ)
    have hH := gy p hμ hz
    have hz' := (hm p hΩ z (yd hz)).2.2.2.2.2
    have ef' : f p (G w p z) = G wj p (Φ i j p z) :=
      (eq₁ p (sb₁ hμ) (sg₁ hH)).symm.trans hz'.1
    have em' : m p (G w p z) = G wl p (Φ i l p z) :=
      (eq₃ p (sb₃ hμ) (sg₃ hH)).symm.trans hz'.2
    have fwd := maps p (bd hμ)
    have hj' : G wj p (Φ i j p z) ∈ R' := by rw [← ef']; exact fwd.1 hH
    have hl'' : G wl p (Φ i l p z) ∈ J' := by rw [← em']; exact fwd.2.2 hH
    exact ⟨hH,hj',hl'',ef',em',oldComp p hΩ z (dM (yd hz))⟩
  intro _ _ _ R₀ X₀ oR rb ox cx xh
  exact all R₀ X₀ R' ⟨oR,rb.trans sb,ox,cx,xh.trans hd₄,or',cr,ri,fun p hμ => by
    obtain ⟨mf,mh,mm⟩ := maps p (bd (rb hμ))
    exact ⟨fun _ hx' => mf (xh hx'),mh,fun _ hx' => mm (xh hx')⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
