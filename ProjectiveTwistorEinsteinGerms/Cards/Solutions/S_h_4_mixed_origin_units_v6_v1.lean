module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_origin_units_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_position_transport_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_algebroid_atlas_analytic_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compose_fixed_joint_window_transports_v1
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

-- As for joint axis comparison, the identity vertices test the actual
-- operator between them. Their phase identity holds on the sector.
private lemma mixed6Constant {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private lemma mixed6Local (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    f1IsSheafLocalOpMap f1ConicSector f1ConicSector id id := by
  intro U V _ _ _ ov cv _ sub
  exact ⟨fun _ _ h d z hz => h d z (sub hz), fun _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun m P hP => ⟨base.2.2.2.2.2.2.2.2.2.2.1 m U V P ov cv sub hP, fun _ _ => rfl⟩,
    fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

private lemma mixed6Lift (z : F1PhasePt) (hz : z ∈ f1ConicSector) :
    f1ContactSymplect id (fun _ => 1) z = z := by
  change z.2 0 ≠ 0 at hz
  exact Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;>
      simp [f1ContactSymplect, f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hz])

private lemma mixed6Identity {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) (t : D) (w : F1PhasePt) (hw : w ∈ f1ConicSector) :
    H3LocalOperatorGermV5 t w w (fun _ => id) := by
  have o : IsOpen f1ConicSector :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have c : f1IsConic f1ConicSector := fun _ h _ ht => mul_ne_zero ht h
  have loc := mixed6Local base
  have germ (p : D) (z : F1PhasePt) (hz : z ∈ f1ConicSector) :
      H3LocalOperatorGermV5 p z z (fun _ => id) := by
    refine ⟨univ,f1ConicSector,f1ConicSector,fun _ => id,fun _ => id,fun _ _ => 1,
      isOpen_univ,mem_univ _,o,c,Subset.rfl,o,c,Subset.rfl,hz,mixed6Lift z hz,
      ?_,?_,?_,?_⟩
    · intro _ _ x hx
      change f1ContactSymplect id (fun _ => 1) x ∈ f1ConicSector
      rwa [mixed6Lift x hx]
    · intro _ _ U V ou cu su ov cv sv h
      have map : MapsTo id V U := fun x hx => mixed6Lift x (sv hx) ▸ h hx
      obtain ⟨eq,one,add,smul,an,prod,adj⟩ := loc U V ou cu su ov cv sv map
      refine ⟨eq,one,add,smul,?_,prod,adj⟩
      intro m P hp
      refine ⟨(an m P hp).1,?_⟩
      intro x hx
      exact congrArg (f1Principal m P) (mixed6Lift x (sv hx)).symm
    · exact fun l => mixed6Constant isOpen_univ
        ((base.2.2.2.2.2.2.2.2.2.2.2.2.1 f1ConicSector o c).2.1 l)
    · intro μ _ q _
      refine ⟨univ,1,isOpen_univ,mem_univ _,Subset.rfl,one_pos,
        fun _ _ => analyticAt_snd,fun _ _ => analyticAt_snd,analyticOnNhd_const,
        one_ne_zero,?_,Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩
      intro _ _ _ _ _
      simp [fderiv_id]
  exact germ t w hw

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

private lemma mixed6Restrict {L Ω : Set D} {B G S U : Set F1PhasePt}
    {f : D → F1PhasePt → F1PhasePt} {φ : D → F1ZSym → F1ZSym}
    (a : h912ForwardEdgeV1 Ω S U f φ)
    (ol : IsOpen L) (sl : L ⊆ Ω) (ob : IsOpen B) (cb : f1IsConic B) (sb : B ⊆ S)
    (og : IsOpen G) (cg : f1IsConic G) (sg : G ⊆ U) (mg : ∀ t ∈ L, MapsTo (f t) G B) :
    h912ForwardEdgeV1 L B G f φ := by
  refine ⟨ol,ob,cb,og,cg,a.cont.mono (Set.prod_mono sl sg),
    fun t ht z hz => a.homog t (sl ht) z (sg hz),mg,?_,?_⟩
  · intro t ht X Y ox cx sx oy cy sy
    exact a.sheaf t (sl ht) X Y ox cx (sx.trans sb) oy cy (sy.trans sg)
  · intro M X Y om sm ox cx sx oy cy sy
    exact a.transport M X Y om (sm.trans sl) ox cx (sx.trans sb) oy cy (sy.trans sg)

-- A germ records three position symbols. Applying the H.3 transport
-- theorem with identities on either side turns precisely this input into
-- hereditary family estimates for the given old edge.
private lemma mixed6Old [FiniteDimensional ℂ D]
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (transport : T_h_3_position_transport_v5)
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    {L Δ : Set D} {A B G : Set F1PhasePt} {f s : D → F1PhasePt → F1PhasePt}
    {φ back : D → F1ZSym → F1ZSym} (o : H3ConicPairV5 Δ A B f s φ back)
    (ol : IsOpen L) (sl : L ⊆ Δ) (og : IsOpen G) (cg : f1IsConic G)
    (sg : G ⊆ A) (mg : ∀ t ∈ L, MapsTo (f t) G B)
    (sec : G ⊆ f1ConicSector) (sec' : ∀ t ∈ L, MapsTo (f t) G f1ConicSector) :
    h912ForwardEdgeV1 L B G f φ := by
  refine ⟨ol,o.second,o.cone',og,cg,o.analytic.continuousOn.mono (Set.prod_mono sl sg),
    fun t ht q hq => o.scales t (sl ht) q (sg hq),mg,?_,?_⟩
  · intro t ht X Y ox cx sx oy cy sy
    exact o.localize t (sl ht) X Y ox cx sx oy cy (sy.trans sg)
  · have tr := transport (id : D → D) L B G f (fun _ => id) φ (fun _ => id)
      (fun _ _ => analyticAt_id) (fun t ht z hz iz =>
        ⟨z,f t z,mixed6Identity base t z (sec hz),
          (o.regular t (sl ht) z (sg hz) iz).2.1,mixed6Identity base t _ (sec' t ht hz)⟩)
    intro M X Y om sm ox cx sx oy cy sy map m P hP
    exact chain D M X Y m P (fun _ => id) φ (fun _ => id) oy cy
      (tr M om sm X Y m ox cx sx oy cy sy map) hP

private lemma openConePull {A B : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (oA : IsOpen A) (cA : f1IsConic A) (cf : ContinuousOn f A)
    (sc : ∀ z ∈ A, ∀ c : ℂ, c ≠ 0 → f (z.1,c • z.2) = ((f z).1,c • (f z).2))
    (oB : IsOpen B) (cB : f1IsConic B) :
    IsOpen (A ∩ f ⁻¹' B) ∧ f1IsConic (A ∩ f ⁻¹' B) := by
  refine ⟨cf.isOpen_inter_preimage oA oB, ?_⟩
  intro z hz c hc
  refine ⟨cA z hz.1 c hc, ?_⟩
  change f (z.1, c • z.2) ∈ B
  rw [sc z hz.1 c hc]
  exact cB _ hz.2 c hc

variable {Ω : Set D} {A B : Set F1PhasePt}
  {f g : D → F1PhasePt → F1PhasePt} {k j : D → F1ZSym → F1ZSym}

private lemma mixed6Swap (e : H3ConicPairV5 Ω A B f g k j) :
    H3ConicPairV5 Ω B A g f j k :=
  ⟨e.base,e.second,e.first,e.cone',e.cone,e.analytic',e.analytic,e.scales',e.scales,
    e.regular',e.regular,e.localize',e.localize,fun p hp X Y ox cx sx oy cy sy m n =>
      (e.cancel p hp Y X oy cy sy ox cx sx n m).symm⟩

-- The contact germ itself supplies membership in the sector at
-- each end of the matched arrow. No assumption on unused points
-- of the outer charts is needed.
private lemma mixed6Sector {p : D} {u v : F1PhasePt} (a : H3LocalOperatorGermV5 p u v k) :
    u ∈ f1ConicSector ∧ v ∈ f1ConicSector := by
  obtain ⟨_,_,_,_,_,_,_,hp,_,_,hs,_,_,ht,hu,eq,maps,_⟩ := a
  exact ⟨ht hu, eq ▸ hs (maps p hp hu)⟩

private lemma mixed6Forward [FiniteDimensional ℂ D]
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (transport : T_h_3_position_transport_v5)
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    (e : H3ConicPairV5 Ω A B f g k j) {L : Set D} {X : Set F1PhasePt}
    (ol : IsOpen L) (sl : L ⊆ Ω) (p : D) (hp : p ∈ L)
    (ox : IsOpen X) (cx : f1IsConic X) (sx : X ⊆ A)
    (m : ∀ t ∈ L, MapsTo (f t) X B) : h912ForwardEdgeV1 L B X f k :=
  mixed6Old base transport chain e ol sl ox cx sx m
    (fun z hz => (mixed6Sector (e.regular p (sl hp) z (sx hz) (m p hp hz)).2.1).1)
    (fun t ht z hz => (mixed6Sector (e.regular t (sl ht) z (sx hz) (m t ht hz)).2.1).2)

-- Cancellation on a nested test is cancellation on the matched
-- subpair obtained by pulling the inner source back to the middle.
private lemma mixed6Cancel (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (e : H3ConicPairV5 Ω A B f g k j)
    {p : D} (hp : p ∈ Ω) {Y Z X : Set F1PhasePt}
    (oy : IsOpen Y) (cy : f1IsConic Y) (sy : Y ⊆ A)
    (oz : IsOpen Z) (cz : f1IsConic Z) (sz : Z ⊆ B)
    (zx : Z ⊆ X) (m : MapsTo (g p) Z Y) :
    ∀ n P, f1ZIsAnalytic n X P → f1ZEqOn Z (j p (k p P)) P := by
  have cont : ContinuousOn (f p) Y := e.analytic.continuousOn.comp
    (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hp,sy hx⟩)
  obtain ⟨ou,cu⟩ := openConePull oy cy cont (fun z hz => e.scales p hp z (sy hz)) oz cz
  have gm : MapsTo (g p) Z (Y ∩ f p ⁻¹' Z) := by
    intro z hz
    refine ⟨m hz,?_⟩
    change f p (g p z) ∈ Z
    rw [(e.regular' p hp z (sz hz) (sy (m hz))).1]
    exact hz
  intro n P hP
  exact (e.cancel p hp Z _ oz cz sz ou cu (inter_subset_left.trans sy)
    (fun _ h => h.2) gm).1 n P (base.2.2.2.2.2.2.2.2.2.2.1 n X Z P oz cz zx hP)

-- Three applications of the conic rectangle lemma provide room for
-- a forward step, a reverse step and a further forward step. Both
-- sheaf maps and both cancellations are for the given representatives.
private lemma mixed6Inverse [FiniteDimensional ℂ D]
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (transport : T_h_3_position_transport_v5)
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (e : H3ConicPairV5 Ω A B f g k j)
    {b : D} (hb : b ∈ Ω) {z : F1PhasePt} (hz : z ∈ A) (hm : f b z ∈ B) :
    ∃ (L : Set D) (U V W : Set F1PhasePt),
      b ∈ L ∧ L ⊆ Ω ∧ U ⊆ A ∧ z ∈ W ∧ h912InverseEdgeV1 L B U V W f g k j := by
  obtain ⟨L₁,U,o₁,h₁,s₁,ou,cu,hu,su,mu⟩ :=
    rect Ω A B f e.base e.first e.cone e.second e.cone' e.analytic.continuousOn
      e.scales b hb z hz hm
  obtain ⟨L₂,V,o₂,h₂,s₂,ov,cv,hv,sv,mv⟩ :=
    rect L₁ B U g o₁ e.second e.cone' ou cu
      (e.analytic'.continuousOn.mono (Set.prod_mono s₁ Subset.rfl))
      (fun p hp => e.scales' p (s₁ hp)) b h₁ _ hm
      (by rw [(e.regular b hb z hz hm).1]; exact hu)
  have s₂' := s₂.trans s₁
  obtain ⟨L,W,ol,hl,sl,ow,cw,hw,sw,mw⟩ :=
    rect L₂ U V f o₂ ou cu ov cv (e.analytic.continuousOn.mono (Set.prod_mono s₂' su))
      (fun p hp q hq => e.scales p (s₂' hp) q (su hq)) b h₂ z hu hv
  have sub := sl.trans s₂'
  have fw := mixed6Forward base transport chain e ol sub b hl ou cu su
    (fun p hp => mu p (s₂ (sl hp)))
  have rv := mixed6Forward base transport chain (mixed6Swap e) ol sub b hl ov cv sv
    (fun p hp => (mv p (sl hp)).mono_right su)
  refine ⟨L,U,V,W,hl,sub,su,hw,fw,
    mixed6Restrict rv ol Subset.rfl ou cu su ov cv Subset.rfl (fun p hp => mv p (sl hp)),
    sv,ow,cw,sw,mw,fun p hp q hq => (e.regular p (sub hp) q (su hq) (fw.maps p hp hq)).1,?_,?_⟩
  · intro p hp X Y Z _ _ _ oy cy sy oz cz sz zx _ gm
    exact mixed6Cancel base e (sub hp) oy cy (sy.trans su) oz cz (sz.trans sv) zx gm
  · intro p hp Y Z I _ _ _ oz cz sz oi ci si iy _ fm
    exact mixed6Cancel base (mixed6Swap e) (sub hp) oz cz (sz.trans sv)
      oi ci ((si.trans sw).trans su) iy fm

-- The second word uses the first word's common phase. Sheaf locality
-- and analytic transport on arbitrary tests use the two actual edges.
private lemma mixed6Compose
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    {M : Set F1PhasePt} {h : D → F1PhasePt → F1PhasePt} {l : D → F1ZSym → F1ZSym}
    (a : h912ForwardEdgeV1 Ω B M f k) (b : h912ForwardEdgeV1 Ω M A g j)
    (c : h912ForwardEdgeV1 Ω B A h l)
    (eq : ∀ p ∈ Ω, ∀ q ∈ A, h p q = f p (g p q)) :
    h912ForwardEdgeV1 Ω B A h (fun p P => j p (k p P)) := by
  refine ⟨c.paramOpen,c.srcOpen,c.srcConic,c.tgtOpen,c.tgtConic,c.cont,c.homog,c.maps,?_,?_⟩
  · intro p hp
    have co : ContinuousOn (f p) M :=
      a.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)
    exact word B M A (k p) (j p) (f p) (g p) (h p)
      a.tgtOpen a.tgtConic co (a.homog p hp) (b.maps p hp)
      (fun q hq => (eq p hp q hq).symm) (a.sheaf p hp) (b.sheaf p hp)
  · intro L X Y ol sl ox cx sx oy cy sy m n P hP
    have comp : ∀ p ∈ L, MapsTo (fun q => f p (g p q)) Y X := by
      intro p hp q hq
      change f p (g p q) ∈ X
      rw [← eq p (sl hp) q (sy hq)]
      exact m p hp hq
    exact joint Ω B M A f g k j a.paramOpen a.tgtOpen a.tgtConic a.cont b.cont
      a.homog b.homog b.maps
      (fun D V W n Q od sd ov cv sv ow cw sw m => a.transport D V W od sd ov cv sv ow cw sw m n Q)
      (fun D V W n Q od sd ov cv sv ow cw sw m => b.transport D V W od sd ov cv sv ow cw sw m n Q)
      L X Y n P ol sl ox cx sx oy cy sy comp hP

/-- Reverse the two vertical pairs on nested windows, rechart the Z
transition and use its normalized comparison with the O transition.
Cancelling the actual inverse at j transfers the comparison and its
local uniqueness to the two original words. -/
theorem S_h_4_mixed_origin_units_v6_v1
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (transport : T_h_3_position_transport_v5)
    (chain : T_h_3_algebroid_atlas_analytic_v5)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (rechart : T_9_12_recharted_edge_v1)
    (gauge : T_9_12_gauged_edge_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1) :
    T_h_4_mixed_origin_units_v6 := by
  intro D _ _ _ Δi Δj Δo Δz Ai Bi Aj Bj Ao Bo Az Bz gi si gj sj fo ro fz
    ki li kj lj φo ψo φz ei ej eo top b bi bj bo bz z zi zo hi hz hj ho hjf commute
  have atI := (ei.regular b bi z zi hi).1
  have atJ := (ej.regular b bj (fo b z) hj hjf).1
  have square : fz b (gi b z) = gj b (fo b z) := commute.self_of_nhds
  obtain ⟨Li,Ui,Vi,Wi,pi,di,ui,wi,i⟩ :=
    mixed6Inverse base transport chain rect (mixed6Swap ei) bi hi (by rw [atI]; exact zi)
  obtain ⟨Lj,Uj,Vj,Wj,pj,dj,uj,wj,j⟩ :=
    mixed6Inverse base transport chain rect (mixed6Swap ej) bj hjf (by rw [atJ]; exact hj)
  obtain ⟨Lo,Uo,Vo,Wo,po,do',uo,wo,o⟩ :=
    mixed6Inverse base transport chain rect eo bo zo ho
  obtain ⟨L,_,J,M,W,N,ol,pl,lz,li',lj',_,_,ht,_,mu,mw,jw,wv,nv,inc,chart⟩ :=
    rechart top i j b bz pi pj _ hz wi (square.symm ▸ wj)
  have zw : z ∈ W := atI ▸ (inc b pl _ ht).1
  have sec := (mixed6Sector (ei.regular b bi z zi hi).2.1).1
  have agree : ∀ᶠ x : D × F1PhasePt in 𝓝 (b,z),
      h912RechartPhaseV1 gi fz sj x.1 x.2 = fo x.1 x.2 := by
    have cont : ContinuousAt (fun x : D × F1PhasePt => fo x.1 x.2) (b,z) :=
      eo.analytic.continuousOn.continuousAt ((eo.base.prod eo.first).mem_nhds ⟨bo,zo⟩)
    have ow : ∀ᶠ x : D × F1PhasePt in 𝓝 (b,z), fo x.1 x.2 ∈ Aj :=
      cont (ej.first.mem_nhds hj)
    have nw : ∀ᶠ x : D × F1PhasePt in 𝓝 (b,z), x ∈ L ×ˢ W :=
      (ol.prod chart.left.tgtOpen).mem_nhds ⟨pl,zw⟩
    filter_upwards [commute, ow, nw] with x hx hy hxy
    have inB : gj x.1 (fo x.1 x.2) ∈ Bj := by
      rw [← hx]
      exact uj (chart.left.maps x.1 hxy.1 hxy.2).2
    change sj x.1 (fz x.1 (gi x.1 x.2)) = _
    rw [hx,(ej.regular x.1 (dj (lj' hxy.1)) _ hy inB).1]
  obtain ⟨H,he,oh,bh⟩ := _root_.mem_nhds_iff.mp agree
  obtain ⟨Δ,A,od,pd,dl,do'',oa,ca,za,aw,awo,sa,eq⟩ :=
    (gauge chart o).1 b pl po z zw wo sec H oh bh (fun x hx => he hx)
  obtain ⟨T,g,keep,_,jets⟩ := (gauge chart o).2 Δ A od dl do'' oa ca aw awo sa eq
  let S := Bz ∩ Uj
  let R := N ∩ Bo
  have on' : IsOpen R := chart.outJ.tgtOpen.inter eo.second
  have cn : f1IsConic R :=
    fun q hq c hc => ⟨chart.outJ.tgtConic q hq.1 c hc,eo.cone' q hq.2 c hc⟩
  have iam := mixed6Restrict chart.outI od dl chart.outI.srcOpen chart.outI.srcConic
    Subset.rfl oa ca aw (fun p hp _ hq => (keep p hp _ hq).1)
  have zms := mixed6Restrict top od (dl.trans lz) chart.left.srcOpen chart.left.srcConic
    inter_subset_left chart.old.tgtOpen chart.old.tgtConic mu
    (fun p hp _ hq => chart.sub (chart.old.maps p (dl hp) hq))
  have oan := mixed6Restrict o.fwd od do'' on' cn inter_subset_right oa ca (awo.trans o.innerSub)
    (fun p hp _ hq => ⟨(keep p hp _ hq).2.2.1.1,(keep p hp _ hq).2.2.2.1⟩)
  have jns := mixed6Restrict chart.outJ od dl chart.outJ.srcOpen chart.outJ.srcConic
    Subset.rfl on' cn inter_subset_left (fun p hp _ hq => chart.outJ.maps p (dl hp) hq.1)
  have left := mixed6Restrict chart.left od dl chart.left.srcOpen chart.left.srcConic
    Subset.rfl oa ca aw (fun p hp _ hq => chart.left.maps p (dl hp) (aw hq))
  have sq : ∀ p ∈ Δ, ∀ q ∈ A, fz p (gi p q) = gj p (fo p q) :=
    fun p hp q hq => (keep p hp q hq).2.2.2.2.1.symm
  have right := mixed6Compose word joint jns oan left sq
  refine ⟨Δ,A,M,R,S,T,pd,(dl.trans li').trans di,(dl.trans lj').trans dj,do''.trans do',
    dl.trans lz,za,?_,?_,?_,?_,iam,zms,oan,jns,sq,
    ⟨left,right,g.normalized,g.symbol,g.adjoint,g.comparison,?_⟩,g.left,g.right,jets⟩
  · exact fun _ hq => ⟨i.revSub (wv (aw hq)),uo (o.innerSub (awo hq))⟩
  · exact fun _ hq => ⟨ui (i.innerSub (mw hq)),mu hq⟩
  · exact fun _ hq => ⟨j.revSub (nv hq.1),hq.2⟩
  · exact fun _ hq => ⟨uj hq.2,hq.1⟩
  · intro p hp Y oy cy sy Q hQ test
    exact g.oldUnique p hp j (lj' (dl hp)) (jw.trans j.innerSub) nv Y oy cy sy Q hQ
      (fun X ox cx sx => test X ox cx (sx.trans chart.sub))

end ProjectiveTwistorEinsteinGerms.Cards
end
