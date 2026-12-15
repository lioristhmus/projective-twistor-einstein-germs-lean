module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_native_semi_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_transport_semilinear_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma tubeOpen {V : Set H3ModQ} (hV : IsOpen V) (z t : ℝ) :
    IsOpen (h3Tube V z t) := by
  have h1 : IsOpen {p : F1PhasePt | p.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {p : F1PhasePt | h3BaseQ p ∈ V} :=
    hV.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {p : F1PhasePt | ‖p.1 0‖ < z} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have hr (a : Fin 3) : IsOpen {p : F1PhasePt | p.2 0 ≠ 0 ∧ ‖p.2 a / p.2 0‖ < t} :=
    ((((continuous_apply a).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V z t = ({p | p.2 0 ≠ 0} ∩ {p | h3BaseQ p ∈ V}) ∩
      ({p | ‖p.1 0‖ < z} ∩ ({p | p.2 0 ≠ 0 ∧ ‖p.2 1 / p.2 0‖ < t} ∩
        {p | p.2 0 ≠ 0 ∧ ‖p.2 2 / p.2 0‖ < t})) := by
    ext p; simp [h3Tube]; tauto
  rw [hEq]
  exact (h1.inter h2).inter (h3.inter ((hr 1).inter (hr 2)))

private lemma tubeConic (V : Set H3ModQ) (z t : ℝ) : f1IsConic (h3Tube V z t) :=
  fun _ hp c hc =>
    ⟨mul_ne_zero hc hp.1, hp.2.1, hp.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.1,
      by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hp.2.2.2.2⟩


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

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma coneLift {V : Set H3ModQ} {z t : ℝ} (hz : 0 < z) (ht : 0 < t) :
    ∀ p ∈ h1SymbolCone V, ((![0, p.1.1, p.1.2], ![p.2, 0, 0]) : F1PhasePt) ∈ h3Tube V z t := by
  intro p hp
  refine ⟨hp.2, hp.1, ?_, ?_, ?_⟩ <;> simp [hz, ht]


private lemma stdSemi (base : T_h_4b2a_linear_and_sheaf_mod_v1) {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {O : D → IndependentOperatorTuple ι} {j : ι} {d : H3JointVertexV5 (D × MPt)}
    (hd : H3VertexRealizesV5 O j d) (a : H3JointVertexV5 (D × MPt))
    (μ : D × MPt) (pd : μ ∈ d.W)
    (A R : Set H3ModQ) (x y : ℝ)
    (π : F1ZSym → F1ZSym) (Q : OpModSec → OpModSec)
    (oR : IsOpen R) (hx : 0 < x) (hy : 0 < y) (sub : h3Tube R x y ⊆ h3Tube d.V d.z d.θ)
    (ow : IsOpen (d.f μ '' h3Tube R x y)) (cw : f1IsConic (d.f μ '' h3Tube R x y))
    (sw : d.f μ '' h3Tube R x y ⊆ d.old)
    (semi : h4IsOpModSemiOn (d.f μ '' h3Tube R x y) (h1SymbolCone R) (h1SymbolCone A)
      (h3OriginActionV6 d μ) (h3OriginActionV6 a μ) π Q) :
    h4IsOpModSemiOn (h3Tube R x y) (h1SymbolCone R) (h1SymbolCone A)
      h4GermStdModAct h4GermStdModAct (fun T => a.up μ (π (d.down μ T))) Q := by
  refine ⟨semi.1,semi.2.1,semi.2.2.1,semi.2.2.2.1,?_⟩
  intro m e T z hT hz
  let W := d.f μ '' h3Tube R x y
  have rev : MapsTo (d.r μ) W (h3Tube R x y) := by
    rintro _ ⟨b,hb,rfl⟩
    rw [(hd.pair.regular μ pd _ (sub hb) (hd.maps μ pd (sub hb))).1]
    exact hb
  have ot := tubeOpen oR x y
  have ct := tubeConic R x y
  have src := hd.pair.localize' μ pd _ W ot ct sub ow cw sw rev
  have can := (hd.pair.cancel μ pd W _ ow cw sw ot ct sub (mapsTo_image _ _) rev).2 m T hT
  have pu := (src.2.2.2.2.1 m _ hT).1
  have res := semi.2.2.2.2 m e _ z pu hz
  have std := (hd.pair.localize μ pd W _ ow cw sw ot ct sub (mapsTo_image _ _)).2.2.2.2.1 m _ pu
  obtain ⟨cong,an,_⟩ := base.2.2.1 (h3Tube R x y) (h1SymbolCone R) ot ct
    (coneOpen oR) (coneStable R) (coneLift hx hy)
  have eq := cong m e _ _ _ _ std.1 hT hz hz can (fun _ _ _ => rfl)
  have ha := an m e _ z std.1 hz
  have hb := an m e _ z hT hz
  exact fun l q hq => ((semi.1 (m+e) _ _ ha hb eq) l q hq).symm.trans (res l q hq)

theorem S_h_4_mixed_native_semi_v6_v1
    (transport : T_h_4_mixed_transport_semilinear_v6)
    (origin : T_h_3_origin_action_v6)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_h_4_mixed_native_semi_v6 := by
  intro D ι κ _ _ _ O Z f h p l m Δ P M N S U hl hm sq μ A B C R r s t u v w x y L
    Y X W act Q Ξ Ψ π hp pa pb pc pd oa ob oc oR hr hs ht hu hv hw hx hy sa sb sc sd
    ga gb gc xP yM wS
  obtain ⟨va,vb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,inverse,_,right,_⟩ := hl
  obtain ⟨vc,vd,_⟩ := hm
  obtain ⟨sub,pA,mB,_,_,_,ki,zedge,_,_,square,gauge,_⟩ := sq
  have py := (sub hp).1
  have mx : MapsTo (fun u => Ψ (l.g μ.1 u)) X W := by
    intro z hz
    change Ψ (l.g μ.1 z) ∈ W
    rw [show Ψ (l.g μ.1 z) = m.g μ.1 (Ξ z) from square _ hp z (xP hz)]
    exact gc.2.2.2.2.2.2.1 (gb.2.2.2.2.2.2.1 hz)
  have my : MapsTo Ψ Y W := by
    intro z hz
    have ee : l.g μ.1 (l.s μ.1 z) = z := right _ py z (mB (yM hz))
    have ee' : Ψ (l.g μ.1 (l.s μ.1 z)) ∈ W := mx (ga.2.2.2.2.2.2.1 hz)
    rwa [ee] at ee'
  have cc : ContinuousOn Ψ M :=
    zedge.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz => ⟨hp,hz⟩)
  have ow := gc.2.2.2.1
  have cw := gc.2.2.2.2.1
  have ox := gb.1
  have cx := gb.2.1
  have oy := ga.1
  have cy := ga.2.1
  let V := M ∩ Ψ ⁻¹' W
  obtain ⟨oV,cV⟩ := openConePull zedge.tgtOpen zedge.tgtConic cc (zedge.homog μ.1 hp) ow cw
  have vM : V ⊆ M := inter_subset_left
  have kx : MapsTo (l.g μ.1) X V := fun _ hz => ⟨ki.maps _ hp (xP hz),mx hz⟩
  have yV : Y ⊆ V := fun _ hz => ⟨yM hz,my hz⟩
  have a1 := (origin _ _ _ vb).1
  have a2 := (origin _ _ _ va).1
  have a3 := (origin _ _ _ vc).1
  have a4 := (origin _ _ _ vd).1
  have hU := tools.1.1 _ _ _ ox cx xP (gauge.unit _ hp)
  obtain ⟨semi,rest⟩ := transport μ l.b l.a m.a m.b A B C R r s t u v w x y
    (l.s μ.1) Ξ (m.g μ.1) (l.back μ.1) ((O μ.1).phiOp l.i m.i) (m.k μ.1)
    π (l.k μ.1) (l.G μ) L (m.F μ) (U μ.1)
    a1 a2 a3 a4 pa pb pc pd oa ob oc oR hr hs ht hu hv hw hx hy sa sb sc sd ga gb gc hU
    (by
      intro n T hT
      have b := (zedge.sheaf _ hp W V ow cw wS oV cV vM (fun _ hv' => hv'.2)).2.2.2.2.1 n T hT
      have yg := (zedge.sheaf _ hp W Y ow cw wS oy cy yM my).2.2.2.2.1 n T hT
      have xg := (ki.sheaf _ hp V X oV cV vM ox cx xP kx).2.2.2.2.1 n _ b.1
      refine ⟨yg.1,xg.1,gauge.gauge.sections _ hp W X ow cw wS ox cx xP mx n T hT,?_⟩
      exact inverse.cancelSrc μ.1 py V X Y oV cV (vM.trans (mB.trans inverse.revSub))
        ox cx (xP.trans (pA.trans inverse.innerSub)) oy cy (yM.trans mB) yV
        kx ga.2.2.2.2.2.2.1 n _ b.1)
  exact ⟨my,semi,stdSemi base vd l.b μ pd A R x y π Q oR hx hy sd ow cw gc.2.2.2.2.2.1 semi,rest⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
