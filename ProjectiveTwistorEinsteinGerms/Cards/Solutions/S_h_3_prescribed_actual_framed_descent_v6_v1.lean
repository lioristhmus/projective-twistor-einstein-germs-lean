module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_actual_framed_descent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_incident_framed_descent_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_prescribed_native_chart_selection_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_sky_edge_coverage_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_original_chart_triangle_v5
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

private theorem h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private theorem h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩


private lemma h3_axis {V : Set H3ModQ} {z t : ℝ} {v : H3ModQ}
    (hv : v ∈ V) (hz : 0 < z) (ht : 0 < t) :
    ((![0,v 0,v 1], ![1,0,0]) : F1PhasePt) ∈ h3Tube V z t := by
  have he : (![v 0,v 1] : H3ModQ) = v := by funext i; fin_cases i <;> rfl
  refine ⟨one_ne_zero,?_,by simpa using hz,by simpa using ht,by simpa using ht⟩
  change (![v 0,v 1] : H3ModQ) ∈ V
  rwa [he]

theorem S_h_3_prescribed_actual_framed_descent_v6_v1
    (supply : T_h_3_prescribed_incident_framed_descent_v6)
    (chart : T_h_3_prescribed_native_chart_selection_v6)
    (edges : T_h_3_sky_edge_coverage_v5)
    (triangle : T_h_3_original_chart_triangle_v5) :
    T_h_3_prescribed_actual_framed_descent_v6 := by
  classical
  intro pres src pick unit ret Extension Descent Original
  have old := @supply pres src (@unit) ret
  refine ⟨old.1, @old.2.1, ?_, @old.2.2.2⟩
  intro D ι _ _ _ seed init admissible Q geom
  obtain ⟨d,data,orig⟩ := old.2.2.1 seed init admissible Q geom
  refine ⟨d,?_,orig⟩
  intro Ω L S A τ c lift hΩ h₀ hsub hs ha hu J O₀ hcal O
    P R op hp subP loc sq inChart f an units coc ang Old
  obtain ⟨old₀,central,W,ow,zw,wp,refineW⟩ :=
    data Ω L S A τ c lift hΩ h₀ hsub hs ha hu hcal P R op hp subP loc sq an units coc ang
  refine ⟨old₀,central,?_⟩
  intro back hback
  obtain ⟨G,hG,oG,zG⟩ := _root_.mem_nhds_iff.mp (Filter.Eventually.and
    (op.eventually_mem hp) geom.2.2.1)
  have gp : G ⊆ P := fun _ h => (hG h).1
  have same (b : D) (hb : b ∈ Ω) : O b = O₀ b := by
    change O₀ (Ω.indicator id b) = _
    rw [Set.indicator_of_mem hb]
    rfl
  have sky (μ : D × MPt) (m : μ ∈ G) : IsSkyChartCompatible (O μ.1).OY
      (O μ.1).phiY ((O μ.1).Q μ.2) := by
    have hb := (subP μ (gp m)).1
    rw [same _ hb]
    change IsSkyChartCompatible (S μ.1).O (S μ.1).phi (Q μ)
    rw [(hs _ hb).2.1,(hs _ hb).2.2.1]
    exact (hG m).2.2.1.1
  obtain ⟨V₀,oV₀,zV₀,γ,lab,N,real,hits⟩ :=
    chart seed Q geom Ω L S A τ c lift hΩ h₀ hsub hs ha P op hp (fun x m => (subP x m).1)
      loc (fun b m => (central b m).2.1)
  refine ⟨G,W,V₀,oG,zG,gp,sky,ow,zw,wp,oV₀,zV₀,γ,lab,N,?_⟩
  intro dom
  refine ⟨fun j => (real j).1,?_⟩
  intro B cb hb X₀
  have od (a : γ) : IsOpen (dom a) :=
    (((real a).1.pair.base).prod (real a).1.angles).inter (oG.prod isOpen_univ)
  have hit : ∀ b ∈ B, ∀ i, ∀ u : H3ModQ, ((b,0),u) ∈ X₀ i →
      ∃ j, lab j = i ∧ ((b,0),u) ∈ dom j := by
    intro b m i u q
    obtain ⟨j,r,h⟩ := hits b (hb _ m).2 i u q.2
    exact ⟨j,r,h,(hb _ m).1.2,mem_univ _⟩
  obtain ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields,δ,pos,S₁,Z,V,g,
    local₀,full,hg,rule,change,M,index,angle,core,η,hη,hC,hh,cp,fin⟩ :=
    refineW B cb (fun b m => (hb b m).1.1) lab dom od hit
  let β := Σ a, ↥(S₁ a)
  let N' := fun j : β => N (slot j.1)
  let ref := fun j : β => lab (slot j.1)
  let U := fun j : β => Z j ×ˢ V j
  have site (j : β) : H3VertexRealizesV5 O (ref j) (N' j) ∧ IsOpen (U j) ∧
      ∀ y ∈ U j, y.1 ∈ G ∧ y.1 ∈ (N' j).W ∧ y.2 ∈ (N' j).V ∧
        ((y.2 0,y.2 1), (1 : ℂ)) ∈ (O y.1.1).modDom y.1.2 (ref j) := by
    refine ⟨(real _).1, (local₀ j).1.prod (local₀ j).2.1,?_⟩
    intro y my
    have h := (local₀ j).2.2.2.2 my
    exact ⟨h.2.2.1,h.2.1.1,h.2.1.2,h.1.2⟩
  have foot : ∀ i j, ∀ μ ∈ G, let X := O μ.1
      μ.1 ∈ Ω ∧ IsHoloAtlas 5 X.UY X.OY X.phiY ∧
      IsHoloContact X.UY X.OY X.phiY X.alphaY X.cY ∧
      IsSkyChartCompatible X.OY X.phiY (X.Q μ.2) ∧
      ∀ d : ι × P9Pt, ∀ t : ℂ, t ≠ 0 → AtlasInChart X.OY d i →
        AtlasInChart X.OY d j → f1ContactToPhase (atlasCoord X.phiY d i) t ∈ X.OOp i j := by
    intro i j μ m X
    have hb := (subP μ (gp m)).1
    have hc := (hcal μ.1 hb).1
    rw [← same _ hb] at hc
    refine ⟨hb,hc.1,hc.2.1,sky _ m,?_⟩
    dsimp only [X]
    rw [same _ hb]
    exact fun d t ht => ((ha _ hb).1.2.2.2.2.2.2.2.2.1 d t ht).2.1 i j
  obtain ⟨I,i,k,E,Vs,Vt,zs,ts,zt,tt,hits',base,h,ch⟩ :=
    edges O back Ω G N' ref U M index angle core hback loc foot site (fun l => (hC l).2)
  refine ⟨n,slot,σ,K,r,hr,hK,cover,compact,all,parents,fields,δ,pos,S₁,Z,V,g,
    local₀,full,hg,rule,change,M,index,angle,core,η,hη,hC,hh,cp,I,i,k,E,Vs,Vt,zs,ts,zt,tt,?_⟩
  intro ref' send rev move Φ ΦInv χInv scale value Tile Good
  refine ⟨hits',base,h,ch,?_⟩
  obtain ⟨J₁,fJ,l,L',t,keep,atlas,ht,compactL,good,cover',triple,joint,framed,last⟩ :=
    fin I (fun a => (N' a).up) (fun a => (N' a).down) back i k E Vs Vt zs ts zt tt
      Φ ΦInv χInv scale hits' (fun e => (base e).trans gp) h
  refine ⟨J₁,fJ,l,L',t,keep,atlas,ht,compactL,good,cover',triple,?_,@framed,@last⟩
  intro e e₁ e₂ a b c ka kb kc hi hj hk z z₁ z₂ j τik τij τjk μ₀ m m₁ m₂ q₀ q q₁
    qj qk q₂
  have ht0 := joint e e₁ e₂ a b c ka kb kc hi hj hk μ₀ m m₁ m₂ q₀ q q₁ q₂
  refine ⟨ht0.1,?_⟩
  intro Di Dj Dk
  let ax := fun q : H3ModQ => ((![0,q 0,q 1], ![1,0,0]) : F1PhasePt)
  let T := fun e => h3Tube (Vt e) (zt e) (tt e)
  have opT (u) : IsOpen (T u) := h4c2_isOpen_h3Tube (h u).2.2.2.1 _ _
  have coT (u) : f1IsConic (T u) := h4c2_isConic_h3Tube _ _ _
  have enter (y : J₁) (v : ↥(L' y)) (hv : v ∈ keep y) (w : H3ModQ)
      (h₀ : w ∈ (atlas y v).2.2.2.1) : w ∈ Vt (l y) := by
    obtain ⟨_,_,_,_,_,_,st,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sb,_⟩ := good y v hv
    exact st (sb h₀)
  have qa : ax q₀ ∈ Di :=
    ⟨h3_axis (enter e a ka _ q) (h (l e)).2.2.2.2.2.2.2.1 (h (l e)).2.2.2.2.2.2.2.2.1,
      h3_axis (enter e₁ b kb _ q₁) (h (l e₁)).2.2.2.2.2.2.2.1 (h (l e₁)).2.2.2.2.2.2.2.2.1⟩
  have qb : ax qj ∈ Dj := h3_axis (enter e₂ c kc _ q₂)
    (h (l e₂)).2.2.2.2.2.2.2.1 (h (l e₂)).2.2.2.2.2.2.2.2.1
  obtain ⟨_,oVs,_,_,_,ps,pt,_,_,_,_,_,_,_,_,_,_,ok,_⟩ := h (l e)
  have hqk := (ok μ₀ ((good e a ka).2.2.1 m) q₀ (enter e a ka _ q)).1
  have qc : ax qk ∈ Dk := h3_axis hqk ps pt
  have odd : IsOpen Di := (opT _).inter (opT _)
  have cdd : f1IsConic Di := fun u hu d hd => ⟨coT _ u hu.1 d hd,coT _ u hu.2 d hd⟩
  obtain ⟨N₀,ri₀,ri,rj,rk₀,rk,oN,inN,subN,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,C17,C18,C19,C20,C21,C22,C23,C24,C25,C26,C27,C28,C29,C30,C31,run⟩ :=
    ht0.2 Di Dj Dk odd cdd qa (opT _) (coT _) qb (h4c2_isOpen_h3Tube oVs _ _)
      (h4c2_isConic_h3Tube _ _ _) qc
  refine ⟨N₀,ri₀,ri,rj,rk₀,rk,oN,inN,subN,C1,C2,C3,C4,C5,C6,C7,C8,C9,C10,C11,C12,C13,C14,C15,C16,C17,C18,C19,C20,C21,C22,C23,C24,C25,C26,C27,C28,C29,C30,C31,?_⟩
  intro μ hμ Y ia jb ik C
  obtain ⟨δ1,δ2,δ3,δ4,δ5,δ6,δ7,δ8,δ9,δ10,compare⟩ := run μ hμ
  refine ⟨δ1,δ2,δ3,δ4,δ5,δ6,δ7,δ8,δ9,δ10,?_⟩
  have ke := subN hμ
  have me := (good e a ka).2.2.1 ke.1.1
  have me₁ := (good e₁ b kb).2.2.1 ke.1.2
  have me₂ := (good e₂ c kc).2.2.1 ke.2
  have fi := (ch (l e)).2.2 μ me
  have fj := (ch (l e₁)).2.2 μ me₁
  have fk := (ch (l e₂)).2.2 μ me₂
  have eb : i (l e₁) = i (l e) := hi
  have ec : i (l e₂) = j := hj
  have ed : k (l e₂) = k (l e) := hk
  have hhj := (ch (l e₂)).1
  have fj' := fj.2.2
  have fk' := fk.2.2
  rw [eb] at fj'
  rw [ec,ed] at fk'
  rw [ec] at hhj
  have hg₀ := (base _ me)
  have a₀ := (foot ia jb μ hg₀).2.1
  have p₀ := (subP μ (gp hg₀)).1
  have v₀ := (ha μ.1 p₀).1
  have sub₀ : ∀ i j, Y.OOp i j ⊆ Y.UOp i := by
    dsimp only [Y]
    rw [same _ p₀]
    exact fun i j => (v₀.1.2.1 i j).2.2
  have top₀ : ∀ i, Y.UOp i ⊆ f1ConicSector := by
    dsimp only [Y]
    rw [same _ p₀]
    exact fun i => (v₀.2.2.2.2.1 i).1
  have pr₀ : ∀ i j, MapsTo f1PhaseToContact (Y.OOp i j) (Y.OY i j) := by
    dsimp only [Y]
    rw [same _ p₀]
    exact fun i j => (v₀.2.2.2.2.2.1 i j).1
  have cv₀ : ∀ y : ι × P9Pt, ∀ t : ℂ, t ≠ 0 → AtlasInChart Y.OY y ia →
      AtlasInChart Y.OY y jb → AtlasInChart Y.OY y ik →
      f1ContactToPhase (atlasCoord Y.phiY y ia) t ∈ Y.O3Op ia jb ik := by
    dsimp only [Y]
    rw [same _ p₀]
    exact fun y t hn => (v₀.2.2.2.2.2.2.2.2.1 y t hn).2.2.1 ia jb ik
  obtain ⟨pa,pb,pc,ca,cb,cc,fij,fjk,fik,oa,ob,ob',oc,cancel⟩ :=
    triangle O μ ia jb ik (N' (i (l e))) (N' j) (N' (k (l e))) Di Dj Dk
      (ax q₀) (ax qj) (ax qk) (Φ (l e₁) μ) (Φ (l e₂) μ) (Φ (l e) μ)
      sub₀ top₀ pr₀ a₀ cv₀ (site _).1 (site _).1 (site _).1 fi.1 fj.2.1 fi.2.1
      qa qb qc (fun _ hz => (ch _).1 hz.1) hhj (ch _).2.1
      (fun x hx => fj' x hx.2) fk' (fun x hx => fi.2.2 x hx.1)
  exact compare pa pb pc ca cb cc fij fjk fik oa ob ob' oc cancel

end ProjectiveTwistorEinsteinGerms.Cards
end
