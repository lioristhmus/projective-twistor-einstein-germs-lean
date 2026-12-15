module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_rechart_cancel_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma rcConic {X Y : Set F1PhasePt} (hx : f1IsConic X) (hy : f1IsConic Y) :
    f1IsConic (X ∩ Y) :=
  fun x h c hc => ⟨hx x h.1 c hc,hy x h.2 c hc⟩

private lemma rcRestrict {m : ℤ} {Ω : Set E} {X Y : Set F1PhasePt} {P : E → F1ZSym}
    (h : f4FamilyIsAnalytic m Ω X P) (o : IsOpen Y) (c : f1IsConic Y) (s : Y ⊆ X) :
    f4FamilyIsAnalytic m Ω Y P :=
  ⟨⟨h.1.1,o,c,fun a ha d hd q hq => h.1.2.2.2.1 a ha d hd q (s hq),
    fun r => ⟨fun x hx => (h.1.2.2.2.2 r).1 x ⟨hx.1,s hx.2⟩,
      fun a ha q hq => (h.1.2.2.2.2 r).2 a ha q (s hq)⟩⟩,
    fun K T hk sk ht st => h.2 K T hk sk ht (st.trans s)⟩

private lemma rcFibre {m : ℤ} {Ω : Set E} {X : Set F1PhasePt} {P : E → F1ZSym}
    (h : f4FamilyIsAnalytic m Ω X P) {a : E} (ha : a ∈ Ω) :
    f1ZIsAnalytic m X (P a) := by
  refine ⟨h.1.2.2.2.1 a ha,h.1.2.1,h.1.2.2.1,fun r =>
    ⟨fun q hq => ?_,(h.1.2.2.2.2 r).2 a ha⟩,fun K hk sk => ?_⟩
  · exact ((h.1.2.2.2.2 r).1 (a,q) ⟨ha,hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M,A,hm,hA,hb⟩ := h.2 {a} K isCompact_singleton (singleton_subset_iff.mpr ha) hk sk
    exact ⟨M,A,hm,hA,(hb a rfl).2.2⟩

-- A word is the identity as a germ, uniformly for all test families.
-- Keeping the analytic transport in the induction makes the next
-- application of a local operator independent of any global extension.
private def rcGerm (p : E) (x : F1PhasePt) (L : E → F1ZSym → F1ZSym) : Prop :=
  ∀ X : Set F1PhasePt, IsOpen X → f1IsConic X → x ∈ X →
    ∃ (Ω : Set E) (Z : Set F1PhasePt),
      IsOpen Ω ∧ p ∈ Ω ∧ IsOpen Z ∧ f1IsConic Z ∧ x ∈ Z ∧ Z ⊆ X ∧
      ∀ Δ : Set E, IsOpen Δ → Δ ⊆ Ω → ∀ m P, f4FamilyIsAnalytic m Δ X P →
        f4FamilyIsAnalytic m Δ Z (fun a => L a (P a)) ∧
        ∀ a ∈ Δ, f1ZEqOn Z (L a (P a)) (P a)

private lemma rcEmpty (p : E) (x : F1PhasePt) : rcGerm p x (fun _ => id) := by
  intro X o c hx
  exact ⟨univ,X,isOpen_univ,mem_univ _,o,c,hx,Subset.rfl,
    fun _ _ _ _ _ h => ⟨h,fun _ _ _ _ _ => rfl⟩⟩

-- For a word K L A, pull the test domain back through f, run L on
-- that domain, then pull its smaller output back through g. Neither
-- of the two rectangles is required to map onto the other.
private lemma rcWrap (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B : Set E} {S U T V W : Set F1PhasePt}
    {f g : E → F1PhasePt → F1PhasePt} {A K L : E → F1ZSym → F1ZSym}
    (ha : h912ForwardEdgeV1 B S U f A) (hk : h912ForwardEdgeV1 B T V g K)
    (hut : U ⊆ T) (ow : IsOpen W) (cw : f1IsConic W) (sw : W ⊆ V)
    (cancel : ∀ a ∈ B, ∀ X Y Z : Set F1PhasePt,
      IsOpen X → f1IsConic X → X ⊆ S →
      IsOpen Y → f1IsConic Y → Y ⊆ U →
      IsOpen Z → f1IsConic Z → Z ⊆ W → Z ⊆ X →
      MapsTo (f a) Y X → MapsTo (g a) Z Y →
      ∀ m P, f1ZIsAnalytic m X P → f1ZEqOn Z (K a (A a P)) P)
    {p : E} (hp : p ∈ B) {x y : F1PhasePt}
    (hx : x ∈ W) (hy : y ∈ U) (hf : f p y = x) (hg : g p x = y)
    (hL : rcGerm p y L) :
    rcGerm p x (fun a P => K a (L a (A a P))) := by
  intro X ox cx hxX
  have ox' := ox.inter ha.srcOpen
  have cx' := rcConic cx ha.srcConic
  have hx' : x ∈ X ∩ S := ⟨hxX,hf ▸ ha.maps p hp hy⟩
  obtain ⟨B₁,Y,o₁,h₁,s₁,oy,cy,hy',sy,mf⟩ :=
    rect B U (X ∩ S) f ha.paramOpen ha.tgtOpen ha.tgtConic ox' cx'
      ha.cont ha.homog p hp y hy (hf.symm ▸ hx')
  obtain ⟨B₂,Y',o₂,h₂,oy',cy',hy'',sy',run⟩ := hL Y oy cy hy'
  obtain ⟨B₃,Z,o₃,h₃,_,oz,cz,hz,_,mg⟩ :=
    rect B V Y' g hk.paramOpen hk.tgtOpen hk.tgtConic oy' cy'
      hk.cont hk.homog p hp x (sw hx) (hg.symm ▸ hy'')
  let Z' := Z ∩ (W ∩ (X ∩ S))
  have oz' : IsOpen Z' := oz.inter (ow.inter ox')
  have cz' : f1IsConic Z' := rcConic cz (rcConic cw cx')
  have zw : Z' ⊆ W := fun _ h => h.2.1
  have zx : Z' ⊆ X ∩ S := fun _ h => h.2.2
  refine ⟨B₁ ∩ (B₂ ∩ B₃),Z',o₁.inter (o₂.inter o₃),⟨h₁,h₂,h₃⟩,oz',cz',⟨hz,hx,hx'⟩,
    zx.trans inter_subset_left,?_⟩
  intro Δ od sd m P hP
  have db : Δ ⊆ B := fun _ h => s₁ (sd h).1
  have hP' := rcRestrict hP ox' cx' inter_subset_left
  have af : ∀ a ∈ Δ, MapsTo (f a) Y (X ∩ S) := fun a h => mf a (sd h).1
  have kg : ∀ a ∈ Δ, MapsTo (g a) Z' Y' := fun a h _ hq => mg a (sd h).2.2 hq.1
  have hA := ha.transport Δ (X ∩ S) Y od db ox' cx' inter_subset_right oy cy sy af m P hP'
  obtain ⟨hT,hEq⟩ := run Δ od (fun _ h => (sd h).2.1) m _ hA
  have yu := sy'.trans sy
  refine ⟨hk.transport Δ Y' Z' od db oy' cy' (yu.trans hut) oz' cz' (zw.trans sw) kg m _ hT,?_⟩
  intro a h
  have loc := hk.sheaf a (db h) Y' Z' oy' cy' (yu.trans hut) oz' cz' (zw.trans sw) (kg a h)
  have e₁ := loc.1 _ _ (hEq a h)
  have e₂ := cancel a (db h) (X ∩ S) Y' Z' ox' cx' inter_subset_right oy' cy' yu
    oz' cz' zw zx (fun _ hq => af a h (sy' hq)) (kg a h) m (P a) (rcFibre hP' h)
  exact fun d q hq => (e₁ d q hq).trans (e₂ d q hq)

-- An old point in W and its image in V are a matched pair. Only
-- the given left inverse is used to identify the intermediate point.
private lemma rcPair (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B : Set E} {S U V W : Set F1PhasePt}
    {f g : E → F1PhasePt → F1PhasePt} {A K : E → F1ZSym → F1ZSym}
    (e : h912InverseEdgeV1 B S U V W f g A K)
    {p : E} (hp : p ∈ B) {x : F1PhasePt} (hx : x ∈ W) :
    (∀ {L}, rcGerm p x L → rcGerm p (f p x) (fun a P => K a (L a (A a P)))) ∧
    (∀ {L}, rcGerm p (f p x) L → rcGerm p x (fun a P => A a (L a (K a P)))) := by
  have h := e.innerSub hx
  have k := e.innerMaps p hp hx
  have eq := e.left p hp x h
  constructor
  · intro L hL
    exact rcWrap rect e.fwd e.rev Subset.rfl e.rev.tgtOpen e.rev.tgtConic Subset.rfl
      e.cancelSrc hp k h rfl eq hL
  · intro L hL
    exact rcWrap rect e.rev e.fwd e.revSub e.innerOpen e.innerConic e.innerSub
      e.cancelTgt hp hx k eq rfl hL

private lemma rcPiece {m : ℤ} {Ω : Set E} {X : Set F1PhasePt} {P : E → F1ZSym}
    (h : f4FamilyIsFormalAnalytic m Ω X P) (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 d x.2.1 x.2.2) (Ω ×ˢ X) := by
  by_cases hd : m < d
  · intro x hx
    exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem ((h.1.prod h.2.1).mem_nhds hx) fun y hy =>
        (h.2.2.2.1 y.1 hy.1 d hd y.2 hy.2).symm)
  · have he : d = m - ((m - d).toNat : ℤ) := by omega
    rw [he]
    exact (h.2.2.2.2 (m - d).toNat).1

private lemma rcWindow (jets : T_h_5_finite_analytic_jets_v1)
    {p : E} {x : F1PhasePt} {L : E → F1ZSym → F1ZSym} (h : rcGerm p x L)
    {X V : Set F1PhasePt} (ox : IsOpen X) (cx : f1IsConic X) (hx : x ∈ X)
    (ov : IsOpen V) (cv : f1IsConic V) (hv : x ∈ V) :
    ∃ (Ω : Set E) (Z : Set F1PhasePt),
      IsOpen Ω ∧ p ∈ Ω ∧ IsOpen Z ∧ f1IsConic Z ∧ x ∈ Z ∧ Z ⊆ X ∧ Z ⊆ V ∧
      ∀ Δ : Set E, IsOpen Δ → Δ ⊆ Ω → ∀ m P, f4FamilyIsAnalytic m Δ X P →
        h912SymbolEquationV1 m Δ Z (fun a => L a (P a)) P := by
  have o := ox.inter ov
  have c := rcConic cx cv
  obtain ⟨Ω,Z,ho,hp,oz,cz,hz,sub,run⟩ := h (X ∩ V) o c ⟨hx,hv⟩
  have sx := sub.trans inter_subset_left
  refine ⟨Ω,Z,ho,hp,oz,cz,hz,sx,sub.trans inter_subset_right,?_⟩
  intro Δ od sd m P hP
  obtain ⟨hL,e⟩ := run Δ od sd m P (rcRestrict hP o c inter_subset_left)
  refine ⟨e,hL,rcRestrict hP oz cz sx,?_⟩
  intro d n z hz'
  exact (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _ (rcPiece hL.1 d z hz')
    (Filter.eventually_of_mem ((od.prod oz).mem_nhds hz') fun w hw =>
      e w.1 hw.1 d w.2 hw.2)

/-- Cancel the middle chart change first, then the old edge and
finally the outer chart change. Intersect the parameter windows only
after constructing the two words at the matched marked phases. -/
theorem S_9_12_rechart_cancel_v1_v1
    (rect : T_h_4c2d_joint_conic_rectangle_v1) (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_rechart_cancel_v1 := by
  intro E _ _ B Bi Bj S U V W Si Ui Vi Wi Sj Uj Vj Wj Φ Ψ Gi Hi Gj Hj φ ψ Ai Ki Aj Kj
    e ei ej p hp pi' pj' q hq qi qj xi xj F R Ω₀ Xi Xj o₀ h₀ oi ci hi oj cj hj
  have old := rcPair rect e hp hq
  have i := rcPair rect ei pi' qi
  have j := rcPair rect ej pj' qj
  have left : rcGerm p xi (fun a P => F a (R a P)) :=
    i.1 (old.2 (j.2 (rcEmpty p xj)))
  have right : rcGerm p xj (fun a Q => R a (F a Q)) :=
    j.1 (old.1 (i.2 (rcEmpty p xi)))
  obtain ⟨Ωi,Zi,oi',hi',ozi,czi,hzi,szi,vzi,li⟩ :=
    rcWindow jets left oi ci hi ei.rev.tgtOpen ei.rev.tgtConic (ei.innerMaps p pi' qi)
  obtain ⟨Ωj,Zj,oj',hj',ozj,czj,hzj,szj,vzj,lj⟩ :=
    rcWindow jets right oj cj hj ej.rev.tgtOpen ej.rev.tgtConic (ej.innerMaps p pj' qj)
  let Ω := (Ω₀ ∩ B) ∩ ((Bi ∩ Bj) ∩ (Ωi ∩ Ωj))
  have o : IsOpen Ω := (o₀.inter e.fwd.paramOpen).inter
    ((ei.fwd.paramOpen.inter ej.fwd.paramOpen).inter (oi'.inter oj'))
  refine ⟨Ω,Zi,Zj,o,⟨⟨h₀,hp⟩,⟨pi',pj'⟩,hi',hj'⟩,fun _ h => h.1.1,fun _ h => h.1.2,
    fun _ h => h.2.1.1,fun _ h => h.2.1.2,ozi,czi,hzi,szi,vzi,ozj,czj,hzj,szj,vzj,?_⟩
  intro Δ od sd m
  exact ⟨li Δ od (fun _ h => (sd h).2.2.1) m,lj Δ od (fun _ h => (sd h).2.2.2) m⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
