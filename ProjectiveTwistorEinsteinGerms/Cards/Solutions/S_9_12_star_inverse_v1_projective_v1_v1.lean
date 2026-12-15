module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_star_inverse_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_rechart_cancel_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_overlaps_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_module_pair_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter Topology
open scoped Matrix

-- A standard spin patch is open even at points missing from another patch.
private theorem openSpin (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) : IsOpenMap (skySpinChart a b) := by
  intro U hU c d
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨w,hw,he⟩
  obtain ⟨hconv,hcont,hev⟩ := conv ((charts.1 _ _ _ _ _ _).mp he.symm)
  have hm := hcont.tendsto.eventually (hU.mem_nhds (show tr3Conv c d a b z ∈ U by rw [hconv]; exact hw))
  filter_upwards [hm,hev] with t ht ht'
  exact ⟨_,ht,((charts.1 _ _ _ _ _ _).mpr ht').symm⟩

private theorem unpack (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext j
  fin_cases j <;> rfl

private theorem openRead (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (a b : Bool) (V : Set H3ModQ) (ho : IsOpen V) :
    IsOpen ((fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V) := by
  let f := fun p : ℂ × ℂ => (![p.1,p.2] : H3ModQ)
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_fst
    · exact continuous_snd
  have eq : (fun q : H3ModQ => skySpinChart a b (q 0,q 1)) '' V =
      skySpinChart a b '' (f ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(q 0,q 1),show (![q 0,q 1] : H3ModQ) ∈ V by rw [unpack]; exact hq,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨f p,hp,rfl⟩
  rw [eq]
  exact openSpin charts conv a b _ (ho.preimage hf)

-- Scale calculation of the original standard module chart. In particular
-- the specified momentum need not be one on any of the three charts.
private lemma allScales {A : Set F1PhasePt} (hc : f1IsConic A)
    {y : P9Pt} {t : ℂ} (ht : t ≠ 0) (ha : f1ContactToPhase y t ∈ A)
    (u : ℂ) (hu : u ≠ 0) : f1ContactToPhase y u ∈ A := by
  have he : ((f1ContactToPhase y t).1, (u / t) • (f1ContactToPhase y t).2) =
      f1ContactToPhase y u := by
    refine Prod.ext rfl (funext ?_)
    intro l
    fin_cases l
    · change (u / t) * t = u
      exact div_mul_cancel₀ u ht
    · change (u / t) * (t * y 2) = u * y 2
      rw [← mul_assoc, div_mul_cancel₀ u ht]
    · change (u / t) * (t * y 3) = u * y 3
      rw [← mul_assoc, div_mul_cancel₀ u ht]
  rw [← he]
  exact hc _ ha _ (div_ne_zero hu ht)

-- The parameter and sky vary together. An actual diagonal overlap supplies
-- the open patch, its locally constant index and the analytic old lift.
private lemma localRead (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) (actual : T_9_12_actual_module_pair_v1_projective_v1)
    {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites}
    {c : α} {x : H1PassiveParameterV1 k × SkySpinPoint} {q : H3ModQ}
    (hr : ((x.1,0),q) ∈ F.base.rootCore c) :
    let P := H1PassiveParameterV1 k
    let Q := fun p : P => O p.1 p.2
    let i := F.base.rootAtlas.index c
    let old := fun p (r : H3ModQ) =>
      let σ := (Q p).modPatch i
      (p,skySpinChart σ.1 σ.2 (r 0,r 1))
    old x.1 q = x →
    (∀ (A : P → H3ModQ → Prop), (∀ᶠ z in 𝓝 (x.1,q), A z.1 z.2) →
      ∀ᶠ y in 𝓝 x, ∃ u, old y.1 u = y ∧ A y.1 u) ∧
    ContinuousAt (fun z : P × H3ModQ =>
      f1ContactToPhase (h912LegCoordV1 (Q z.1) i (z.2 0,z.2 1)) 1) (x.1,q) := by
  intro P Q i old hx
  let s : H1PassivePointV1 k := (x.1,0)
  let σ := (Q x.1).modPatch i
  have eq : h912OldAngleV1 σ σ q = q := by
    funext l
    fin_cases l <;> simp [h912OldAngleV1,p1p1Coord,p1FactorCoord]
  obtain ⟨_,Ω,W,_,H,hs,_,hq,_,_,_,_,_,_,_,_,_,an,_⟩ :=
    actual F c c s q hr (eq.symm ▸ hr) (fun h => (h rfl).elim) (fun h => (h rfl).elim)
      univ univ_mem univ univ_mem univ univ_mem
  have hc : Continuous (fun p : P => (p,(0 : MPt))) := continuous_id.prodMk continuous_const
  constructor
  · intro A hA
    obtain ⟨B,hB,Y,hY,hBY⟩ := mem_nhds_prod_iff.mp hA
    have h₁ : ∀ᶠ y in 𝓝 x, (y.1, (0 : MPt)) ∈ Ω :=
      (hc.comp continuous_fst).continuousAt.eventually (H.open_base.mem_nhds hs)
    have h₂ : ∀ᶠ y in 𝓝 x, y.1 ∈ B := continuous_fst.continuousAt.eventually hB
    let chart := fun r : H3ModQ => skySpinChart σ.1 σ.2 (r 0,r 1)
    have h₃ : ∀ᶠ y in 𝓝 x, y.2 ∈ chart '' interior Y :=
      continuous_snd.continuousAt.eventually ((openRead charts conv _ _ _ isOpen_interior).mem_nhds
        ⟨q,mem_interior_iff_mem_nhds.mpr hY,congrArg Prod.snd hx⟩)
    filter_upwards [h₁,h₂,h₃] with y hy hb hv
    obtain ⟨u,hu,he⟩ := hv
    refine ⟨u,?_,hBY (show (y.1,u) ∈ B ×ˢ Y from ⟨hb,interior_subset hu⟩)⟩
    have hp : (Q y.1).modPatch i = σ := H.patch_i _ hy
    unfold old
    rw [hp]
    exact Prod.ext rfl he
  have hlift : Continuous (fun y : P9Pt => f1ContactToPhase y 1) := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro j
      fin_cases j <;> exact continuous_apply _
    · apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_const
      · exact continuous_const.mul (continuous_apply _)
      · exact continuous_const.mul (continuous_apply _)
  have ct : Continuous (fun z : P × H3ModQ => ((z.1,(0 : MPt)),z.2)) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  have ht := (an (s,q) ⟨hs,hq⟩).continuousAt.comp
    (f := fun z : P × H3ModQ => ((z.1,(0 : MPt)),z.2)) (x := (x.1,q)) ct.continuousAt
  exact hlift.continuousAt.comp ht

private lemma shrink {X : Type} [TopologicalSpace X] {x : X} {A : X → Prop}
    (h : ∀ᶠ y in 𝓝 x, A y) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, A y :=
  ⟨interior {y | A y},isOpen_interior,mem_interior_iff_mem_nhds.mpr h,fun _ hy => interior_subset hy⟩

private lemma gather {X I : Type} [TopologicalSpace X] [Finite I] (x : X)
    (A : I → Set X → Prop) (h : ∀ i, ∃ U, IsOpen U ∧ x ∈ U ∧ A i U) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ i, ∃ U, IsOpen U ∧ V ⊆ U ∧ A i U := by
  choose U ho hx ha using h
  exact ⟨⋂ i, U i,isOpen_iInter_of_finite ho,mem_iInter.mpr hx,
    fun i => ⟨U i,ho i,iInter_subset U i,ha i⟩⟩
private lemma samePatch {a b : Bool} {q w : H3ModQ}
    (h : P1P1Same a b (q 0,q 1) a b (w 0,w 1)) : q = w := by
  have eq {a : Bool} {x y : ℂ} (h : P1Same a x a y) : x = y := by
    rcases h with ⟨_,rfl⟩ | ⟨hn,_⟩
    · rfl
    · exact (hn rfl).elim
  have h₀ : q 0 = w 0 := eq h.1
  have h₁ : q 1 = w 1 := eq h.2
  exact (unpack q).symm.trans (by rw [h₀,h₁,unpack])


private lemma conicInter {X Y : Set F1PhasePt} (hx : f1IsConic X) (hy : f1IsConic Y) :
    f1IsConic (X ∩ Y) :=
  fun x h c hc => ⟨hx x h.1 c hc,hy x h.2 c hc⟩

-- Every old inverse, arm and test is fixed by the key before refinement.
-- First open the two cancellation windows. Pull both of them back through
-- their own chart changes and pull the second back through the old phase too.
theorem S_9_12_star_inverse_v1_projective_v1_v1
    (cancel : T_9_12_rechart_cancel_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (mixed : T_9_12_mixed_overlaps_v1_projective_v1)
    (actual : T_9_12_actual_module_pair_v1_projective_v1)
    (charts : T_4_2_sky_open_presentation)
    (conv : T_6_3_tr3_p1p1_same_conv) : T_9_12_star_inverse_v1_projective_v1 := by
  classical
  intro k ι V E U C α γ Tag _ _ _ _ _ _ _ _ a Tin R D L O sites F
    P Q z X Sky label core parent read Δ D₀ D₁ D₂ D₃ G H A K idx old ray active edge reads stars
    Φ φ op cone arm Key U B B₁ B₂ V W L M D D' Z₁ N₁ Z₂ N₂ ψ hU pairs hit both
  have localPair (x : ↥Sky) (it jt : active x) :
      ∃ R : Set X, IsOpen R ∧ x.val ∈ R ∧ R ⊆ U x ∧ both ⟨x,it,jt⟩ R := by
    let a : Key := ⟨x,it,jt⟩
    let p := x.val.1
    let i := it.val
    let j := jt.val
    obtain ⟨qi,hri,oi,pi,ei⟩ := reads x i it.property
    obtain ⟨qj,hrj,oj,pj,ej⟩ := reads x j jt.property
    obtain ⟨e,⟨_,_,_,oD,cD,_,hm,hf⟩,⟨_,_,_,oD',cD',_,hm',hr⟩,hw⟩ := pairs a
    obtain ⟨pb,p₁,p₂,⟨r,er,cr⟩,⟨s,es,cs⟩⟩ := hw x.val (mem_of_mem_nhds (hU x))
    have ri : r = qi := samePatch ((charts.1 _ _ _ _ _ _).mp (congrArg Prod.snd (er.trans oi.symm)))
    have sj : s = qj := samePatch ((charts.1 _ _ _ _ _ _).mp (congrArg Prod.snd (es.trans oj.symm)))
    subst r
    subst s
    let u := ray i p qi 1
    let v := Φ i j p u
    have hu : u ∈ D a ∩ M a := cr 1 one_ne_zero
    have rel := (mixed F p (label i) qi hri).2 (edge i) pi ei (label j) qj ⟨hrj,oi.trans oj.symm⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,scale⟩ := rel.2.2.2.1
    obtain ⟨ht,et,_,_⟩ := scale 1 one_ne_zero
    have hv : v ∈ D' a ∩ L a := by
      unfold v u
      rw [show Φ i j p (ray i p qi 1) = ray j p qj _ from et]
      exact cs _ ht
    have hj : v ∈ D₃ j := (rel.2.2.2.2 (edge j) pj ej 1 one_ne_zero).2.1
    have back : Φ j i p v = u := e.left p pb u (e.innerSub hu.2)
    have fwd := hm p p₁ u hu.1
    have rev := hm' p p₂ v hv.1
    have hN : G i p u ∈ N₂ a := by
      rw [← back]
      exact rev.2.2.1
    have ox := hf.transition.tgtOpen.inter hr.transition.srcOpen
    have cx := conicInter hf.transition.tgtConic hr.transition.srcConic
    have oy := hf.transition.srcOpen.inter hr.transition.tgtOpen
    have cy := conicInter hf.transition.srcConic hr.transition.tgtConic
    obtain ⟨Ω,Zi,Zj,oΩ,pΩ,s₁₂,sb,si,sj,ozi,czi,xi,zi,zi',ozj,czj,xj,zj,zj',law⟩ :=
      cancel e (edge i) (edge j) p pb pi pj u hu.2 ei hj
        (B₁ a ∩ B₂ a) (Z₁ a ∩ N₂ a) (N₁ a ∩ Z₂ a)
        (hf.transition.paramOpen.inter hr.transition.paramOpen) ⟨p₁,p₂⟩
        ox cx ⟨fwd.1,hN⟩ oy cy ⟨fwd.2.2.1,rev.1⟩
    have pull {b : Tag} {w : F1PhasePt} {Z : Set F1PhasePt}
        (hp : p ∈ Δ b) (hw : w ∈ D₃ b) (oZ : IsOpen Z) (cZ : f1IsConic Z) (hz : G b p w ∈ Z) :=
      let g := (edge b).fwd
      rect (Δ b) (D₁ b) Z (G b) g.paramOpen g.tgtOpen g.tgtConic oZ cZ
        g.cont g.homog p hp w ((edge b).innerSub hw) hz
    obtain ⟨Bi,Wi,obi,hbi,_,owi,cwi,wi,_,mi⟩ := pull (b := i) (w := u) pi ei ozi czi xi
    obtain ⟨Bj,Wj,obj,hbj,_,owj,cwj,wj,_,mj⟩ := pull (b := j) (w := v) pj hj ozj czj xj
    have oL := oD'.inter e.rev.tgtOpen
    have cL := conicInter cD' e.rev.tgtConic
    obtain ⟨Bo,Wo,obo,hbo,_,owo,cwo,wo,_,mo⟩ :=
      rect (B a) (W a) (Wj ∩ (D' a ∩ L a)) (Φ i j)
        e.fwd.paramOpen e.fwd.tgtOpen e.fwd.tgtConic (owj.inter oL) (conicInter cwj cL)
        e.fwd.cont e.fwd.homog p pb u (e.innerSub hu.2) ⟨wj,hv⟩
    have cones (b : Tag) (q : H3ModQ) (hb : (z p,q) ∈ F.base.rootCore (label b))
        (he : old b p q = x.val) (T : Set F1PhasePt) (o : IsOpen T) (c : f1IsConic T)
        (hd : ray b p q 1 ∈ T) : ∀ᶠ y in 𝓝 x.val, cone b T y := by
      have test := localRead charts conv actual (F := F) (c := label b) (x := x.val) (q := q) hb he
      have h := test.1 (fun b' v => ray b b' v 1 ∈ T) (test.2.eventually (o.mem_nhds hd))
      filter_upwards [h] with y hy
      obtain ⟨u,e,hu⟩ := hy
      exact ⟨u,e,allScales c one_ne_zero hu⟩
    have keepI := cones i qi hri oi (Wi ∩ Wo ∩ (D a ∩ M a))
      ((owi.inter owo).inter (oD.inter e.innerOpen))
      (conicInter (conicInter cwi cwo) (conicInter cD e.innerConic)) ⟨⟨wi,wo⟩,hu⟩
    have keepJ := cones j qj hrj oj Wj owj cwj (allScales cwj ht (et ▸ wj) 1 one_ne_zero)
    have base (B : Set P) (ho : IsOpen B) (hp : p ∈ B) :
        ∀ᶠ y in 𝓝 x.val, y.1 ∈ B := continuous_fst.continuousAt.eventually (ho.mem_nhds hp)
    obtain ⟨R,oR,xR,hR⟩ := shrink ((show ∀ᶠ y in 𝓝 x.val, y ∈ U x from hU x).and
      ((base Ω oΩ pΩ).and ((base Bi obi hbi).and ((base Bj obj hbj).and
        ((base Bo obo hbo).and (keepI.and keepJ))))))
    refine ⟨R,oR,xR,fun y hy => (hR y hy).1,Ω,Zi,Zj,oΩ,s₁₂,sb,si,sj,
      ox,cx,oy,cy,ozi,czi,zi,zi',ozj,czj,zj,zj',?_,law⟩
    intro y hy
    obtain ⟨_,b,bi,bj,bo,⟨q,eq,hq⟩,⟨r,er,hr⟩⟩ := hR y hy
    refine ⟨b,⟨q,eq,fun t ht => mi _ bi (hq t ht).1.1⟩,
      ⟨r,er,fun t ht => mj _ bj (hr t ht)⟩,q,eq,?_⟩
    intro t ht
    have h := hq t ht
    have hv := mo _ bo h.1.2
    exact ⟨h.2,hv.2,e.left _ (sb b) _ (e.innerSub h.2.2),mi _ bi h.1.1,mj _ bj hv.1⟩
  have small (x : ↥Sky) :
      ∃ U' : Set X, IsOpen U' ∧ x.val ∈ U' ∧ U' ⊆ U x ∧
        ∀ i j : active x, ∃ R, IsOpen R ∧ U' ⊆ R ∧ R ⊆ U x ∧ both ⟨x,i,j⟩ R := by
    obtain ⟨V,ov,hv,tests⟩ := gather x.val
      (fun t : active x × active x => fun R => R ⊆ U x ∧ both ⟨x,t.1,t.2⟩ R)
      (fun t => localPair x t.1 t.2)
    refine ⟨V ∩ interior (U x),ov.inter isOpen_interior,
      ⟨hv,mem_interior_iff_mem_nhds.mpr (hU x)⟩,fun _ h => interior_subset h.2,?_⟩
    intro i j
    obtain ⟨R,o,s,h⟩ := tests (i,j)
    exact ⟨R,o,inter_subset_left.trans s,h⟩
  choose U' h using small
  obtain ⟨l,W₀,tag,pt,center,hc,hw⟩ :=
    stars (fun x _ _ => U' x) (fun x _ _ _ => (h x).1.mem_nhds (h x).2.1)
  refine ⟨U',h,l,W₀,tag,pt,center,hc,?_⟩
  intro b
  obtain ⟨ho,hpt,hs,ht,hd,hp,h⟩ := hw b
  exact ⟨ho,hpt,hs,ht,hd,hp,h 0 Fin.elim0 (fun j => Fin.elim0 j)⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
