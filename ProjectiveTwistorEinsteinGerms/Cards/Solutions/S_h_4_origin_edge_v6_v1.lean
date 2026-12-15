module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_edge_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_contact_chart_pair_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_original_edge_gauge_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

variable {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

-- For the geometric pair we restrict the parameter. For the old pair we
-- intersect its second chart with the new inner source, retaining both
-- local inverse identities on every smaller matched subpair.
private lemma oe6Pair {T Δ : Set D} {A B C : Set F1PhasePt}
    {f g : D → F1PhasePt → F1PhasePt} {k l : D → F1ZSym → F1ZSym}
    (h : H3ConicPairV5 T A B f g k l) (op : IsOpen Δ) (sub : Δ ⊆ T)
    (oc : IsOpen C) (cc : f1IsConic C) (sc : C ⊆ B) :
    H3ConicPairV5 Δ A C f g k l := by
  refine ⟨op,h.first,oc,h.cone,cc,h.analytic.mono (Set.prod_mono sub Subset.rfl),
    h.analytic'.mono (Set.prod_mono sub sc), fun p hp => h.scales p (sub hp),
    fun p hp z hz => h.scales' p (sub hp) z (sc hz),
    fun p hp z hz hf => h.regular p (sub hp) z hz (sc hf),
    fun p hp z hz => h.regular' p (sub hp) z (sc hz),?_,?_,?_⟩
  · intro p hp X Y ox cx sx
    exact h.localize p (sub hp) X Y ox cx (sx.trans sc)
  · intro p hp X Y ox cx sx oy cy sy
    exact h.localize' p (sub hp) X Y ox cx sx oy cy (sy.trans sc)
  · intro p hp X Y ox cx sx
    exact h.cancel p (sub hp) X Y ox cx (sx.trans sc)

-- Equality of the geometric fields is only needed on the parameter
-- window used here. In particular no extension of the old data is fixed.
private lemma oe6Forward {T Δ : Set D} {S N : Set F1PhasePt}
    {f F : D → F1PhasePt → F1PhasePt} {k : D → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 T S N f k) (op : IsOpen Δ) (sub : Δ ⊆ T)
    (eq : ∀ p ∈ Δ, F p = f p) : h912ForwardEdgeV1 Δ S N F k := by
  refine ⟨op,h.srcOpen,h.srcConic,h.tgtOpen,h.tgtConic,?_,?_,?_,?_,?_⟩
  · exact (h.cont.mono (Set.prod_mono sub Subset.rfl)).congr
      (fun x hx => congrFun (eq x.1 hx.1) x.2)
  · intro p hp
    rw [eq p hp]
    exact h.homog p (sub hp)
  · intro p hp
    rw [eq p hp]
    exact h.maps p (sub hp)
  · intro p hp
    rw [eq p hp]
    exact h.sheaf p (sub hp)
  · intro M X Y om sm ox cx sx oy cy sy maps
    apply h.transport M X Y om (sm.trans sub) ox cx sx oy cy sy
    intro p hp
    rw [← eq p (sm hp)]
    exact maps p hp

private lemma oe6Inverse {T Δ : Set D} {S N V W : Set F1PhasePt}
    {f F g : D → F1PhasePt → F1PhasePt} {k l : D → F1ZSym → F1ZSym}
    (h : h912InverseEdgeV1 T S N V W f g k l) (op : IsOpen Δ) (sub : Δ ⊆ T)
    (eq : ∀ p ∈ Δ, F p = f p) : h912InverseEdgeV1 Δ S N V W F g k l := by
  refine ⟨oe6Forward h.fwd op sub eq,oe6Forward h.rev op sub (fun _ _ => rfl),
    h.revSub,h.innerOpen,h.innerConic,h.innerSub,?_,?_,?_,?_⟩
  · intro p hp
    rw [eq p hp]
    exact h.innerMaps p (sub hp)
  · intro p hp
    rw [eq p hp]
    exact h.left p (sub hp)
  · intro p hp
    rw [eq p hp]
    exact h.cancelSrc p (sub hp)
  · intro p hp
    rw [eq p hp]
    exact h.cancelTgt p (sub hp)

-- On the total open contact overlap, the opposite transition is an
-- actual inverse and the line cocycle forces a nonzero multiplier.
private lemma oe6Geometry [FiniteDimensional ℂ D] (quant : T_h_4_contact_chart_pair_v6)
    (s : RelativeContactSeed D ι) (Ω : Set D) (op : IsOpen Ω) (sub : Ω ⊆ s.V)
    (std : ∀ p ∈ Ω, ∀ i, ∀ y ∈ s.U p i, ∀ v, s.alpha p i y v = p81ContactForm y v)
    (b : D) (hb : b ∈ Ω) (i j : ι) (z : F1PhasePt) (hz : z ∈ f1ConicSector)
    (hy : f1PhaseToContact z ∈ s.O b i j) :
    let f := fun p => f1ContactSymplect (s.phi p i j) (s.c p i j)
    let g := fun p => f1ContactSymplect (s.phi p j i) (fun w => (s.c p i j (s.phi p j i w))⁻¹)
    ∃ (T : Set D) (S N V W : Set F1PhasePt) (k l : D → F1ZSym → F1ZSym),
      b ∈ T ∧ T ⊆ Ω ∧ z ∈ W ∧ f b z ∈ V ∧ S ⊆ f1ConicSector ∧ N ⊆ f1ConicSector ∧
      h912InverseEdgeV1 T S N V W f g k l ∧ H3ConicPairV5 T W V f g k l ∧
      ∀ p ∈ T, ∀ q ∈ V, f p (g p q) = q := by
  intro f g
  let y := f1PhaseToContact z
  have hv := sub hb
  have a := s.atlas b hv
  have hji : s.phi b i j y ∈ s.O b j i := a.2.2.2.2.1 i j hy
  have hc := (s.contact b hv).1
  have hn : s.c b i j y ≠ 0 := by
    have hr := (hc.2.2 i j i y hy hji).trans (hc.2.1 i y ((a.2.1 i j).2 hy))
    intro he
    rw [he,mul_zero] at hr
    exact zero_ne_one hr
  have left : ∀ᶠ x : D × P9Pt in 𝓝 (b,y), x.1 ∈ s.V ∧ x.2 ∈ s.O x.1 i j :=
    (s.overlap i j).mem_nhds (show (b,y) ∈ _ from ⟨hv,hy⟩)
  have right : ∀ᶠ x : D × P9Pt in 𝓝 (b,s.phi b i j y), x.1 ∈ s.V ∧ x.2 ∈ s.O x.1 j i :=
    (s.overlap j i).mem_nhds (show (b,s.phi b i j y) ∈ _ from ⟨hv,hji⟩)
  have ho : ∀ᶠ x : D × P9Pt in 𝓝 (b,y), x.1 ∈ Ω :=
    continuousAt_fst.eventually (op.eventually_mem hb)
  have form : ∀ᶠ x : D × P9Pt in 𝓝 (b,y), ∀ v,
      p81ContactForm (s.phi x.1 i j x.2) (fderiv ℂ (s.phi x.1 i j) x.2 v) =
        s.c x.1 i j x.2 * p81ContactForm x.2 v := by
    filter_upwards [left,ho] with x hx hΩ
    intro v
    have ax := s.atlas x.1 hx.1
    have hi := (ax.2.1 i j).2 hx.2
    have hj := (ax.2.1 j i).2 (ax.2.2.2.2.1 i j hx.2)
    rw [← std x.1 hΩ i _ hi, ← std x.1 hΩ j _ hj]
    exact (s.contact x.1 hx.1).2.2.2.2 i j x.2 hx.2 v
  obtain ⟨R,S,N,V,W,k,l,br,zw,fv,ss,sn,inv,pair,fg⟩ :=
    quant b z (fun p => s.phi p i j) (fun p => s.phi p j i) (fun p => s.c p i j)
      hz (s.transition i j (b,y) ⟨hv,hy⟩) (s.transition j i (b,s.phi b i j y) ⟨hv,hji⟩)
      (s.multiplier i j (b,y) ⟨hv,hy⟩) hn form
      (left.mono (fun x hx => (s.atlas x.1 hx.1).2.2.2.2.2.1 i j x.2 hx.2))
      (right.mono (fun x hx => (s.atlas x.1 hx.1).2.2.2.2.2.1 j i x.2 hx.2))
  have ot := pair.base.inter op
  exact ⟨R ∩ Ω,S,N,V,W,k,l,⟨br,hb⟩,inter_subset_right,zw,fv,ss,sn,
    oe6Inverse inv ot inter_subset_left (fun _ _ => rfl),
    oe6Pair pair ot inter_subset_left pair.second pair.cone' Subset.rfl,
    fun p hp => fg p hp.1⟩

/-- First choose the two geometric maps. Only then introduce the old
algebra and restrict the two source cones together. Finally read the
needed geometric hypotheses from the algebra at the original mark. -/
theorem S_h_4_origin_edge_v6_v1
    (quant : T_h_4_contact_chart_pair_v6)
    (gauge : T_h_4_original_edge_gauge_v6) : T_h_4_origin_edge_v6 := by
  intro D ι _ _ _ s Ω op sub jets choice
  have select : (∀ p ∈ Ω, ∀ i, ∀ y ∈ s.U p i, ∀ v, s.alpha p i y v = p81ContactForm y v) →
      ∀ b ∈ Ω, ∀ i j, ∀ z ∈ f1ConicSector, f1PhaseToContact z ∈ s.O b i j →
        ∃ T S N V W k l, choice b i j z T S N V W k l := by
    intro std b hb i j z hz hy
    obtain ⟨T,S,N,V,W,k,l,bt,st,zw,fv,ss,sn,inv,pair,fg⟩ :=
      oe6Geometry quant s Ω op sub std b hb i j z hz hy
    refine ⟨T,S,N,V,W,k,l,bt,st,zw,fv,ss,sn,inv,pair,fg,?_⟩
    intro O back same edges old F
    obtain ⟨R,X,Y,br,sr,zx,fy,dom,orig⟩ := edges b hb i j z old
    have eq : ∀ p ∈ T, F p = f1ContactSymplect (s.phi p i j) (s.c p i j) := by
      intro p hp
      obtain ⟨e,c⟩ := same p (st hp)
      dsimp only [F]
      rw [e,c]
    have fv' : F b z ∈ V := by rw [eq b bt]; exact fv
    have sameInv := oe6Inverse inv pair.base Subset.rfl eq
    have cy : f1IsConic (Y ∩ V) :=
      fun q hq c hc => ⟨orig.cone' q hq.1 c hc,pair.cone' q hq.2 c hc⟩
    have oldPair := oe6Pair orig orig.base Subset.rfl (orig.second.inter pair.second)
      cy inter_subset_left
    obtain ⟨shrink,unit⟩ := gauge ss sn sameInv oldPair
    obtain ⟨Δ,A,od,bd,sd,oa,ca,za,sa,ma⟩ := shrink b ⟨bt,br⟩ z ⟨zw,zx⟩ ⟨fy,fv'⟩
    obtain ⟨hOld,hNew,U,joint,adj,norm,left,right,law,unique,jet⟩ :=
      unit Δ A od sd oa ca sa ma
    refine ⟨Δ,A,(Y ∩ V) ∩ S,U,bd,sd.trans inter_subset_left,za,sa.trans inter_subset_left,
      fun _ h => h.1.2,?_,⟨hOld,hNew,norm,joint,adj,law,unique⟩,left,right,jet⟩
    intro p hp
    have h := dom p (sd hp).2
    exact ⟨fun _ ha => h.1 (sa ha).2,fun _ hq => h.2 hq.1.1⟩
  refine ⟨select,?_⟩
  intro L O back geo alg edges b hb i j z hz f
  have std : ∀ p ∈ Ω, ∀ i, ∀ y ∈ s.U p i, ∀ v, s.alpha p i y v = p81ContactForm y v := by
    intro p hp
    obtain ⟨u,_,_,a,_⟩ := geo p hp
    rw [← u,← a]
    exact (alg p hp).2.2.2.1
  have h := alg b hb
  have hs := (h.2.2.2.2.1 i).1 ((h.1.2.1 i j).2.2 hz)
  have hy : f1PhaseToContact z ∈ s.O b i j := by
    rw [← (geo b hb).2.1]
    exact (h.2.2.2.2.2.1 i j).1 hz
  obtain ⟨T,S,N,V,W,k,l,chosen⟩ := select std b hb i j z hs hy
  have same : ∀ p ∈ Ω, (O p).phiY = s.phi p ∧ (O p).cY = s.c p :=
    fun p hp => ⟨(geo p hp).2.2.1,(geo p hp).2.2.2.2⟩
  have keep := chosen
  obtain ⟨_,st,_,_,_,_,_,_,_,applyOld⟩ := chosen
  obtain ⟨Δ,A,B,U,bd,sd,za,sa,sb,dom,compare,jet⟩ := applyOld O back same edges hz
  exact ⟨Δ,A,B,k,U,bd,sd.trans st,za,dom,compare,⟨T,S,N,V,W,l,keep,sd,sa,sb⟩,jet⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
