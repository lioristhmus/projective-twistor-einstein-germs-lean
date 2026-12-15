module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_triangle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_associator_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Restriction and mixed-jet arguments from the proof of the gauged edge.
private theorem gt912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩
private lemma gt912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩
private lemma gt912_narrow {B Ω : Set E} {V U : Set F1PhasePt}
    {m : ℤ} {C : E → F1ZSym} (h : f4FamilyIsAnalytic m B U C)
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U) :
    f4FamilyIsAnalytic m Ω V C :=
  ⟨⟨ho,hv,hc,fun p hp d hd q hq => h.1.2.2.2.1 p (hb hp) d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono hb hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p (hb hp) q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc (hS.trans hb) hKc (hK.trans hs)⟩
private lemma gt912_point (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B A₁ A₂ : Set E} {D N L L₁ D₁ L₂ D₂ : Set F1PhasePt}
    {χ η ξ : E → F1PhasePt → F1PhasePt} {a b : E → F1ZSym → F1ZSym}
    (ha : h912ForwardEdgeV1 A₁ L₁ D₁ χ a) (hb : h912ForwardEdgeV1 A₂ L₂ D₂ η b)
    (ob : IsOpen B) (od : IsOpen D) (cd : f1IsConic D) (on' : IsOpen N) (cn : f1IsConic N)
    (ol : IsOpen L) (cl : f1IsConic L) (ba : B ⊆ A₁) (bb : B ⊆ A₂)
    (da : D ⊆ D₁) (nb : N ⊆ D₂)
    (e : ∀ p ∈ B, ∀ z ∈ D, η p (χ p z) = ξ p z)
    {p₀ : E} {z₀ : F1PhasePt} (hp : p₀ ∈ B) (hz : z₀ ∈ D)
    (hj : χ p₀ z₀ ∈ N) (hl : ξ p₀ z₀ ∈ L) :
    ∃ Δ W I, p₀ ∈ Δ ∧ z₀ ∈ W ∧ χ p₀ z₀ ∈ I ∧
      IsOpen Δ ∧ Δ ⊆ B ∧ IsOpen W ∧ f1IsConic W ∧ W ⊆ D ∧
      IsOpen I ∧ f1IsConic I ∧ I ⊆ N ∧
      ∀ p ∈ Δ, MapsTo (χ p) W I ∧ MapsTo (η p) I L ∧ MapsTo (ξ p) W L := by
  obtain ⟨H,I,oh,ph,hb',oi,ci,ij,ni,im⟩ := rect B N L η ob on' cn ol cl
    (hb.cont.mono (Set.prod_mono bb nb)) (fun p hp' q hq => hb.homog p (bb hp') q (nb hq))
    p₀ hp _ hj (by rw [e p₀ hp _ hz]; exact hl)
  obtain ⟨Δ,W,oΔ,pΔ,hΔ,ow,cw,zw,wd,wm⟩ := rect H D I χ oh od cd oi ci
    (ha.cont.mono (Set.prod_mono (hb'.trans ba) da))
    (fun p hp' q hq => ha.homog p (ba (hb' hp')) q (da hq)) p₀ ph z₀ hz ij
  refine ⟨Δ,W,I,pΔ,zw,ij,oΔ,hΔ.trans hb',ow,cw,wd,oi,ci,ni,fun p h =>
    ⟨wm p h,im p (hΔ h),?_⟩⟩
  intro z hzw
  rw [← e p (hb' (hΔ h)) z (wd hzw)]
  exact im p (hΔ h) (wm p h hzw)
private theorem tw912_project (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]
private theorem tw912_classical {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (h : H3OriginAlgebraV4 Λ O) (i j l : ι) (q : F1PhasePt)
    (hq : q ∈ O.O3Op i j l) :
    f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
      f1ContactSymplect (O.phiY i l) (O.cY i l) q := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  let y := f1PhaseToContact q
  let t := (O.cY i j y)⁻¹ * q.2 0
  have hy : y ∈ O.OY i j := (h.2.2.2.2.2.1 i j).1 ((h.1.2.2.1 i j l).2.2.1 hq)
  have hq' := h.2.2.2.2.2.2.1 i j l hq
  have ht : t ≠ 0 := (h.2.2.2.2.1 j).1 ((h.1.2.1 j l).2.2 hq')
  have hz : O.phiY i j y ∈ O.OY j l := by
    have hz' : f1PhaseToContact (f1ContactToPhase (O.phiY i j y) t) ∈ O.OY j l :=
      (h.2.2.2.2.2.1 j l).1 hq'
    rwa [tw912_project _ ht] at hz'
  have hMul := hC.1.2.2 i j l y hy hz
  have hCo := (hA.2.2.2.2.2.2.1 i j l y hy hz).2
  change f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactToPhase (O.phiY i j y) t) =
    f1ContactToPhase (O.phiY i l y) ((O.cY i l y)⁻¹ * q.2 0)
  have hslot : (f1ContactToPhase (O.phiY i j y) t).2 0 = t := rfl
  rw [f1ContactSymplect,tw912_project _ ht,hCo,hslot,← hMul]
  dsimp only [t]
  rw [mul_inv, mul_assoc]

private lemma edgeNarrow
    {Ω Δ : Set E} {I W I' W' : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {a : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω I W f a)
    (op : IsOpen Δ) (sp : Δ ⊆ Ω) (oi : IsOpen I') (ci : f1IsConic I') (si : I' ⊆ I)
    (ow : IsOpen W') (cw : f1IsConic W') (sw : W' ⊆ W)
    (m : ∀ p ∈ Δ, MapsTo (f p) W' I') : h912ForwardEdgeV1 Δ I' W' f a :=
  ⟨op,oi,ci,ow,cw,h.cont.mono (prod_mono sp sw),
   fun p hp z hz => h.homog p (sp hp) z (sw hz),m,
   fun p hp X Y ox cx sx oy cy sy => h.sheaf p (sp hp) X Y ox cx (sx.trans si)
     oy cy (sy.trans sw),
   fun B X Y ob sb ox cx sx oy cy sy => h.transport B X Y ob (sb.trans sp) ox cx
     (sx.trans si) oy cy (sy.trans sw)⟩

private lemma gaugeNarrow (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    {Ω Δ : Set E} {I W I' W' : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {A a : E → F1ZSym → F1ZSym} {U : E → F1ZSym}
    (h : H4OriginGaugeV6 Ω I W f A a U)
    (op : IsOpen Δ) (sp : Δ ⊆ Ω) (oi : IsOpen I') (ci : f1IsConic I') (si : I' ⊆ I)
    (ow : IsOpen W') (cw : f1IsConic W') (sw : W' ⊆ W)
    (m : ∀ p ∈ Δ, MapsTo (f p) W' I') : H4OriginGaugeV6 Δ I' W' f A a U := by
  refine ⟨edgeNarrow h.old op sp oi ci si ow cw sw m,
    edgeNarrow h.new op sp oi ci si ow cw sw m,
    fun p hp => tools.1.1 _ _ _ ow cw sw (h.unit p (sp hp)),
    gt912_narrow h.joint op sp ow cw sw,gt912_narrow h.adjoint op sp ow cw sw,⟨?_,?_⟩,?_⟩
  · intro p hp X Y ox cx sx oy cy sy
    exact h.gauge.sections p (sp hp) X Y ox cx (sx.trans si) oy cy (sy.trans sw)
  · intro B X Y ob sb ox cx sx oy cy sy
    exact h.gauge.families B X Y ob (sb.trans sp) ox cx (sx.trans si) oy cy (sy.trans sw)
  intro p hp Y oy cy sy Q hQ e
  apply h.unique p (sp hp) Y oy cy (sy.trans sw) Q hQ
  intro X ox cx _ fx Z hZ
  exact e (X ∩ I') (ox.inter oi) (gt912_inter cx ci) inter_subset_right
    (fun _ hy => ⟨fx hy,m p hp (sy hy)⟩) Z
    (gt912_analytic_mono (ox.inter oi) (gt912_inter cx ci) inter_subset_left hZ)


set_option maxHeartbeats 2700000 in
theorem S_h_4_origin_triangle_v6_v1
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (assoc : T_h_4_origin_associator_v6) : T_h_4_origin_triangle_v6 := by
  intro D ι _ _ _ O Λ Ω i j k B₁ B₂ B₃ W₁ S₁ W₂ S₂ W₃ S₃ a b c U V R
    f g h ha t u v target B P bo sp Pjoint p hp p₁ p₂ p₃ z hz z₁ z₃ z₂
  let N := B ∩ B₁ ∩ B₂ ∩ B₃
  let M := P ∩ W₁ ∩ W₃
  let J := S₁ ∩ W₂
  let L := S₂ ∩ S₃
  have oN : IsOpen N := ((Pjoint.1.1.inter t.new.paramOpen).inter u.new.paramOpen).inter
    v.new.paramOpen
  have oM : IsOpen M := (Pjoint.1.2.1.inter t.new.tgtOpen).inter v.new.tgtOpen
  have cM : f1IsConic M := gt912_inter (gt912_inter Pjoint.1.2.2.1 t.new.tgtConic)
    v.new.tgtConic
  have oJ : IsOpen J := t.new.srcOpen.inter u.new.tgtOpen
  have cJ : f1IsConic J := gt912_inter t.new.srcConic u.new.tgtConic
  have oL : IsOpen L := u.new.srcOpen.inter v.new.srcOpen
  have cL : f1IsConic L := gt912_inter u.new.srcConic v.new.srcConic
  have nat (q : D) (hq : q ∈ N) (x : F1PhasePt) (hx : x ∈ M) :
      g q (f q x) = h q x :=
    tw912_classical (ha q (bo hq.1.1.1)) i j k x (sp q hq.1.1.1 hx.1.1)
  have pn : p ∈ N := ⟨⟨⟨hp,p₁⟩,p₂⟩,p₃⟩
  have zm : z ∈ M := ⟨⟨hz,z₁⟩,z₃⟩
  have zl : h p z ∈ L := ⟨nat p pn z zm ▸ u.new.maps p p₂ z₂,v.new.maps p p₃ z₃⟩
  obtain ⟨Δ,W,I,pΔ,zw,zi,od,sd,ow,cw,sw,oi,ci,si,maps⟩ :=
    gt912_point rect t.new u.new oN oM cM oJ cJ oL cL
      (fun _ m => m.1.1.2) (fun _ m => m.1.2) (fun _ m => m.1.2)
      inter_subset_right nat pn zm ⟨t.new.maps p p₁ z₁,z₂⟩ zl
  have t' := gaugeNarrow tools t od (fun _ m => (sd m).1.1.2)
    oi ci (si.trans inter_subset_left) ow cw (fun _ m => (sw m).1.2)
    (fun q m => (maps q m).1)
  have u' := gaugeNarrow tools u od (fun _ m => (sd m).1.2)
    oL cL inter_subset_left oi ci (si.trans inter_subset_right) (fun q m => (maps q m).2.1)
  have v' := gaugeNarrow tools v od (fun _ m => (sd m).2)
    oL cL inter_subset_right ow cw (sw.trans inter_subset_right) (fun q m => (maps q m).2.2)
  have hΩ : Δ ⊆ Ω := fun _ m => bo (sd m).1.1.1
  have old (q : D) (m : q ∈ Δ) : W ⊆ (O q).O3Op i j k ∧ L ⊆ (O q).UOp k :=
    ⟨fun _ y => sp q (sd m).1.1.1 (sw y).1.1,fun _ y =>
      ((ha q (hΩ m)).1.2.1 k i).2.2 (target q (sd m).2 y.2)⟩
  have hK := gt912_narrow Pjoint od (fun _ m => (sd m).1.1.1)
    ow cw (fun _ y => (sw y).1.1)
  have units (q : D) (m : q ∈ Δ) : g5IsNormalizedUnitary W ((O q).COp i j k) :=
    tools.1.1 _ _ _ ow cw (old q m).1 ((ha _ (hΩ m)).1.2.2.2.2.2.2.2.1 i j k)
  have law (q : D) (m : q ∈ Δ) (Z F : Set F1PhasePt) (oz : IsOpen Z)
      (cz : f1IsConic Z) (sz : Z ⊆ L) (oF : IsOpen F) (cF : f1IsConic F)
      (sF : F ⊆ W) (mF : MapsTo (h q) F Z) :=
    (ha _ (hΩ m)).2.2.1 i j k Z F oz cz (sz.trans (old q m).2)
      oF cF (sF.trans (old q m).1) mF
  have as := assoc t'.new u'.new v'.new (fun q m x y => nat q (sd m) x (sw y))
    _ _ _ U V R (fun q => (O q).COp i j k) t'.gauge u'.gauge v'.gauge
    t'.joint u'.joint v'.joint hK
    (fun q m => ⟨t'.unit _ m,u'.unit _ m,v'.unit _ m,units _ m,law _ m⟩)
  let C := fun q => f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 (U q) (a q (V q))))
    (f1ZProd 0 0 ((O q).COp i j k) (R q))
  refine ⟨Δ,W,I,L,C,pΔ,zw,zi,zl,
    fun _ m => ⟨⟨⟨hΩ m,(sd m).1.1.2⟩,(sd m).1.2⟩,(sd m).2⟩,
    fun _ y => ⟨(sw y).1.2,(sw y).2⟩,si,Subset.rfl,
    t',u',v',old,hK,as.2.1,as.2.2.1,?_,as.2.2.2.1,as.2.2.2.2.1,?_⟩
  · intro q m
    exact ⟨units q m,(as.1 q m).2.1,tools.1.2.2.2.1 _ _ I W _ _ _
      (t'.new.sheaf q m) oi ci Subset.rfl ow cw Subset.rfl (t'.new.maps q m)
      (u'.unit q m)⟩
  intro q m
  exact ⟨law q m,(as.1 q m).2.2.2.2,fun X hX lX =>
    (as.2.2.2.2.2 q m (v'.unique q m W ow cw Subset.rfl) X hX lX).2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
