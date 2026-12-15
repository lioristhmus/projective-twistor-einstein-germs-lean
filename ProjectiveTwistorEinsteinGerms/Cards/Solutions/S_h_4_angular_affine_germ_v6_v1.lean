module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_angular_affine_germ_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_affine_continuation_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma h4c2_continuousOn_f1PhaseToContact_triplePhase :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

variable {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

private def nlSky (O : IndependentOperatorTuple ι) (i : ι) (q : H3ModQ) (x : MPt) :=
  O.Q x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)

private def nlAxis (l : H4NativeLinkV6 D ι κ) (t : D) :=
  l.a.f (t,0) (h1ChosenStraighteningAxisV1 l.v 1)

private theorem nlProject (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
private lemma projAt {z : F1PhasePt} {x : P9Pt} {r : ℂ} (h : z = f1ContactToPhase x r)
    (n : r ≠ 0) : ContinuousAt f1PhaseToContact z := by
  have o : IsOpen f1ConicSector :=
    isOpen_ne_fun ((continuous_apply 0).comp continuous_snd) continuous_const
  have s : z ∈ f1ConicSector := h.symm ▸ (show f1ContactToPhase x r ∈ f1ConicSector from n)
  exact (h4c2_continuousOn_f1PhaseToContact_triplePhase _ s).continuousAt (o.mem_nhds s)

private lemma axisAt : Continuous (fun q : H3ModQ => h1ChosenStraighteningAxisV1 q 1) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
  fin_cases i
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1

private lemma coordAt {O : D → IndependentOperatorTuple ι}
    {i : ι} {a : H3JointVertexV5 (D × MPt)} (va : H3VertexRealizesV5 O i a)
    {p : D} (pa : (p,(0 : MPt)) ∈ a.W) {q : H3ModQ} (qv : q ∈ a.V) :
    ContinuousAt (fun u : D × H3ModQ => atlasCoord (O u.1).phiY
      (nlSky (O u.1) i u.2 0) i) (p,q) := by
  let g := fun u : D × H3ModQ => ((u.1,(0 : MPt)),h1ChosenStraighteningAxisV1 u.2 1)
  have cg : Continuous g :=
    (continuous_fst.prodMk continuous_const).prodMk (axisAt.comp continuous_snd)
  have sub : ∀ᶠ u : D × H3ModQ in 𝓝 (p,q), (u.1,(0 : MPt)) ∈ a.W ∧ u.2 ∈ a.V :=
    (((continuous_fst.prodMk continuous_const).continuousAt).eventually (va.pair.base.mem_nhds pa)).and
      (continuous_snd.continuousAt.eventually (va.angles.mem_nhds qv))
  obtain ⟨r,hr,er⟩ := (va.axis _ pa _ qv 1 one_ne_zero).2
  have hh := (va.pair.analytic (g (p,q))
    ⟨pa,(chosen_axis_mem qv va.pos va.slope one_ne_zero).1⟩).continuousAt.comp cg.continuousAt
  refine ((projAt er hr).comp (f := fun u : D × H3ModQ => a.f (g u).1 (g u).2) hh).congr ?_
  filter_upwards [sub] with u hu
  obtain ⟨s,hs,es⟩ := (va.axis _ hu.1 _ hu.2 1 one_ne_zero).2
  exact (congrArg f1PhaseToContact es).trans (nlProject _ hs)


theorem S_h_4_angular_affine_germ_v6_v1
    (propagate : T_h_4_affine_continuation_v6)
    (tr : T_holo_atlas_same_trans)
    (sym : T_holo_atlas_same_symm) :
    T_h_4_angular_affine_germ_v6 := by
  intro D ι κ _ _ _ O Z f h p l S T good hl hn
  obtain ⟨ha,hb,pa,pb,hv,hu,_,_,_,_,hc,an,_,ac,nc,df,_,_,gov,hit,
    pd,qm,qm',_,_,_,pair,_,_,oΩ,pΩ,oSt,_,vSt,_,_,_,_,lz,lt,lr,lU,lS,_,_,ach,_,_,_,_,_,_,_,lvalid⟩ := hl
  change l.χ (p,0) l.v = l.u at hc
  let y := fun t q => atlasCoord (O t).phiY (nlSky (O t) l.i q 0) l.i
  let w := fun (t : D) (q : H3ModQ) => nlSky (Z t) l.j (l.χ (t,0) q) (f (t,0))
  let r := fun (t : D) (q : H3ModQ) => l.a.f (t,0) (h1ChosenStraighteningAxisV1 q 1)
  have ch : ContinuousAt (l.χ (p,0)) l.v :=
    (ach ((p,0),l.v) ⟨pΩ,vSt⟩).continuousAt.comp
      (f := fun q : H3ModQ => ((p,(0 : MPt)),q)) (continuousAt_const.prodMk continuousAt_id)
  refine ⟨ch,hc,?_⟩
  change AnalyticAt ℂ (fun u : D × P9Pt => l.Φ u.1 u.2) (p,y p l.v) at an
  change AnalyticAt ℂ (fun u : D × P9Pt => l.c u.1 u.2) (p,y p l.v) at ac
  change l.c p (y p l.v) ≠ 0 at nc
  let reg := fun t x => AnalyticAt ℂ (l.Φ t) x ∧ l.c t x ≠ 0 ∧
    ∀ v, p81ContactForm (l.Φ t x) (fderiv ℂ (l.Φ t) x v) = l.c t x * p81ContactForm x v
  have re : ∀ᶠ u : D × P9Pt in 𝓝 (p,y p l.v), reg u.1 u.2 := by
    filter_upwards [an.eventually_analyticAt,ac.continuousAt.eventually_ne nc,df] with u ha hb hd
    exact ⟨ha.comp_of_eq (f := fun x : P9Pt => (u.1,x))
      (analyticAt_const.prod analyticAt_id) rfl,hb,hd⟩
  obtain ⟨U,mU,V,mV,hreg⟩ := mem_nhds_prod_iff.mp re
  obtain ⟨V₁,vV,ov,mv⟩ := _root_.mem_nhds_iff.mp mV
  let g := fun u : D × H3ModQ => ((u.1,(0 : MPt)),u.2)
  have cg : Continuous g := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have co : ContinuousAt (fun u : D × H3ModQ => y u.1 u.2) (p,l.v) := coordAt ha pa hv
  have nei : ∀ᶠ u : D × H3ModQ in 𝓝 (p,l.v),
      y u.1 u.2 ∈ V₁ ∧ l.χ (u.1,0) u.2 ∈ l.b.V ∧
      l.Φ u.1 (y u.1 u.2) = atlasCoord (Z u.1).phiY (w u.1 u.2) l.j := by
    have hh : l.χ (p,0) l.v ∈ l.b.V := hc.symm ▸ hu
    have ec : ContinuousAt (fun u : D × H3ModQ => l.χ (u.1,0) u.2) (p,l.v) :=
      ContinuousAt.comp (f := g) (g := fun t : (D × MPt) × H3ModQ => l.χ t.1 t.2)
        (x := (p,l.v)) (ach ((p,0),l.v) ⟨pΩ,vSt⟩).continuousAt (cg.continuousAt (x := (p,l.v)))
    filter_upwards [co.eventually (ov.eventually_mem mv),ec.eventually (hb.angles.eventually_mem hh),
        (cg.continuousAt (x := (p,l.v))).eventually hit] with a ha hb hc
    exact ⟨ha,hb,hc⟩
  obtain ⟨D₁,mD,V₂,mV₂,aux⟩ := mem_nhds_prod_iff.mp nei
  obtain ⟨ε,ep,be⟩ := Metric.mem_nhds_iff.mp
    (inter_mem mV₂ (inter_mem (ha.angles.mem_nhds hv) (oSt.mem_nhds vSt)))
  let E := Metric.ball l.v ε
  have cen : l.v ∈ E := Metric.mem_ball_self ep
  have loc : ∀ᶠ t in 𝓝 p, (t,(0 : MPt)) ∈ l.a.W ∧
      (∀ a ∈ E, ∀ᶠ x in 𝓝 (y t a),
        AtlasMapsTo (O t).OY (O t).phiY (Z t).OY (Z t).phiY (h t).Vsrc (h t).f
          (l.i,x) (l.j,l.Φ t x) ∧ l.c t x ≠ 0 ∧
        ∀ v, p81ContactForm (l.Φ t x) (fderiv ℂ (l.Φ t) x v) = l.c t x * p81ContactForm x v) := by
    have pp : ContinuousAt (fun t : D => (t,(0 : MPt))) p := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hn, gov, mU, mD, pp.eventually (ha.pair.base.mem_nhds pa),
      pp.eventually (hb.pair.base.mem_nhds pb)] with t nh graph tu td ta tb
    obtain ⟨cn,so,zo⟩ := nh
    have atV : ∀ a ∈ E, y t a ∈ V₁ ∧ y t a ∈ (O t).UY l.i ∧
        l.Φ t (y t a) ∈ (Z t).UY l.j := by
      intro a ea
      obtain ⟨m,s,e⟩ := aux (show (t,a) ∈ D₁ ×ˢ V₂ from ⟨td,(be ea).1⟩)
      exact ⟨m,(so.2.1 _ _).2 (so.2.2.2.2.1 _ _ (ha.axis _ ta _ (be ea).2.1 _ one_ne_zero).1),
        e.symm ▸ (zo.2.1 _ _).2 (zo.2.2.2.2.1 _ _ (hb.axis _ tb _ s _ one_ne_zero).1)⟩
    let VV := (V₁ ∩ (O t).UY l.i) ∩ (l.Φ t) ⁻¹' (Z t).UY l.j
    have sub : y t '' E ⊆ VV := by
      rintro _ ⟨a,ea,rfl⟩
      obtain ⟨x,y',z⟩ := atV a ea
      exact ⟨⟨x,y'⟩,z⟩
    have vis : ∀ x ∈ y t '' E, AtlasIn (O t).OY (O t).phiY (h t).Vsrc (l.i,x) := by
      rintro _ ⟨a,ea,rfl⟩
      obtain ⟨q,hq,qv⟩ := cn.2.2.2.1.2 (nlSky (O t) l.i a 0)
        ⟨_,_,_,rfl⟩
      have sm : AtlasSame (O t).OY (O t).phiY (nlSky (O t) l.i a 0) (l.i,y t a) :=
        ⟨(ha.axis _ ta _ (be ea).2.1 _ one_ne_zero).1,rfl⟩
      exact ⟨q,tr so (sym so sm) hq,qv⟩
    have cov : ContinuousOn (y t) E := by
      intro a ea
      exact ((coordAt ha ta (be ea).2.1).comp (f := fun q : H3ModQ => (t,q))
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    have av : AnalyticOnNhd ℂ (l.Φ t) (V₁ ∩ (O t).UY l.i) :=
      fun x hx => (hreg (show (t,x) ∈ U ×ˢ V from ⟨tu,vV hx.1⟩)).1
    have op : IsOpen VV := av.continuousOn.isOpen_inter_preimage
      (ov.inter (so.1 _)) (zo.1 _)
    have conn : IsPreconnected (y t '' E) := (convex_ball l.v ε).isPreconnected.image _ cov
    have gr := propagate (S t) (T t) (h t) l.i l.j (l.Φ t) VV (y t '' E) cn so zo op
      (fun _ hx => hx.1.2) (av.mono inter_subset_left) (fun _ hx => hx.2) sub conn vis
      ⟨_,⟨l.v,cen,rfl⟩,graph⟩
    refine ⟨ta,fun a ea => ?_⟩
    filter_upwards [gr _ ⟨a,ea,rfl⟩,ov.mem_nhds (atV a ea).1] with x hx vx
    exact ⟨hx,(hreg (show (t,x) ∈ U ×ˢ V from ⟨tu,vV vx⟩)).2⟩
  have cr : ContinuousAt (r p) l.v :=
    (ha.pair.analytic ((p,0),h1ChosenStraighteningAxisV1 l.v 1)
      ⟨pa,(chosen_axis_mem hv ha.pos ha.slope one_ne_zero).1⟩).continuousAt.comp
        (f := fun q => ((p,(0 : MPt)),h1ChosenStraighteningAxisV1 q 1))
        (continuousAt_const.prodMk axisAt.continuousAt)
  have cg' : ContinuousAt (fun q => l.g p (r p q)) l.v :=
    (pair.analytic (p,r p l.v) ⟨pd,qm⟩).continuousAt.comp (f := fun q => (p,r p q))
      (continuousAt_const.prodMk cr)
  filter_upwards [Metric.ball_mem_nhds l.v ep,cr.eventually (pair.first.mem_nhds qm),
    cg'.eventually (pair.second.mem_nhds qm')] with a ea ma mb
  have av := (be ea).2.1
  have ax := (chosen_axis_mem av ha.pos ha.slope one_ne_zero).1
  have ct : ContinuousAt (fun t => r t a) p :=
    (ha.pair.analytic ((p,0),h1ChosenStraighteningAxisV1 a 1) ⟨pa,ax⟩).continuousAt.comp
      (f := fun t : D => ((t,(0 : MPt)),h1ChosenStraighteningAxisV1 a 1))
        ((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const)
  obtain ⟨_,s,e⟩ := aux (show (p,a) ∈ D₁ ×ˢ V₂ from ⟨mem_of_mem_nhds mD,(be ea).1⟩)
  have raw := (loc.self_of_nhds.2 _ ea).self_of_nhds.2.1
  refine ⟨(be ea).2.2,pair,pd,ma,mb,ct,?_,(hb.axis _ pb _ s _ one_ne_zero).1,e,?_⟩
  · obtain ⟨t,nt,et⟩ := (ha.axis _ pa _ av _ one_ne_zero).2
    change r p a = f1ContactToPhase (y p a) t at et
    refine ⟨(l.c p (y p a))⁻¹ * t,mul_ne_zero (inv_ne_zero raw) nt,?_⟩
    change l.g p (r p a) = f1ContactToPhase (atlasCoord (Z p).phiY (w p a) l.j) _
    unfold H4NativeLinkV6.g f1ContactSymplect
    rw [et,nlProject _ nt,e]
    rfl
  · filter_upwards [loc] with t ht
    exact ⟨(ha.axis _ ht.1 _ av 1 one_ne_zero).1,
      (ha.axis _ ht.1 _ av 1 one_ne_zero).2,ht.2 _ ea⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
