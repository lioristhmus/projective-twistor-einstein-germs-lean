module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_vector_readout_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_action_principal_v6
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem monoTube {V W : Set H3ModQ} {r t r' t' : ℝ}
    (hV : V ⊆ W) (hr : r ≤ r') (ht : t ≤ t') : h3Tube V r t ⊆ h3Tube W r' t' :=
  fun _ hp => ⟨hp.1,hV hp.2.1,hp.2.2.1.trans_le hr,hp.2.2.2.1.trans_le ht,hp.2.2.2.2.trans_le ht⟩


private lemma vecEta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl

private lemma coneCoord {q : H3ModQ} {A : Set H3ModQ} {u : ℂ} (hq : q ∈ A) (hu : u ≠ 0) :
    ((q 0,q 1),u) ∈ h1SymbolCone A :=
  ⟨show (![q 0,q 1] : H3ModQ) ∈ A from (vecEta q).symm ▸ hq,hu⟩

private lemma exactCone {κ : Type} {W : IndependentOperatorTuple κ} {x : MPt}
    (std : OpIsLocallyStandardModuleAtV2 W x) (i : κ) {X : Set H3ModQ}
    (dom : ∀ q : H3ModQ, q ∈ X → ∀ t : ℂ, t ≠ 0 → ((q 0,q 1),t) ∈ W.modDom x i) :
    {pt ∈ W.modDom x i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ X} = h1SymbolCone X := by
  ext pt
  exact ⟨fun h => ⟨h.2,((std.1 i).2 _ h.1).1⟩,
    fun h => ⟨dom _ h.1 _ h.2,h.1⟩⟩


theorem S_h_4_native_vector_readout_v6_v1
    (princ : T_h_4_action_principal_v6) :
    T_h_4_native_vector_readout_v6 := by
  intro D ι κ _ _ O Z f h p l μ q Y std hl pl ql
  obtain ⟨la,lb,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ledge,_,_,
    _,_,lOpen,_,_,lR,_,_,_,lz,lt,lr,lU,lS,_,_,_,_,_,_,ag,_,_,_,lvalid⟩ := hl
  obtain ⟨lA,lB,lΔ,_,_,lI,_,_,_,lsub,_,
    lreg,lrev,_,_,_,_,_,_,_,_,_,laxis,ltests,hsmall⟩ := lvalid μ pl
  obtain ⟨_,_,_,_,dg,_,zz⟩ := laxis q ql
  have alg : AnalyticAt ℂ (fun ν : D × MPt => (ν,q)) μ := analyticAt_id.prod analyticAt_const
  refine ⟨(ag (μ,q) ⟨pl,ql⟩).comp (f := fun ν : D × MPt => (ν,q)) alg,dg,lsub ⟨q,ql,rfl⟩,?_⟩
  intro I g w fit ng principal X ox qx sx sR v hv
  have ok := fit.2.2.2.2.2
  have act := ok.2.2.2.2.2.2.2.2.2.2.2.2 X ox sx
  dsimp only at act
  rw [exactCone std l.j (X := X) (fun z hz => ok.2.2.2.2.2.1 z (sx hz))] at act
  have iv := (act.2.2.2.1 0 _ hv).1
  obtain ⟨C,N,P,u,d,_,memC,_,onN,qN,sN,_,_,_,hu,uz,ut,_,_,steps⟩ :=
    hsmall q ql X l.St ox qx sR lOpen ql Subset.rfl
  have step := steps μ memC
  have a1 : ∀ x ∈ N, ∃ c : ℂ, l.b.r μ (l.g μ.1 (l.a.f μ (h1ChosenStraighteningAxisV1 x 1))) =
      h1ChosenStraighteningAxisV1 (l.χ μ x) c :=
    fun x hx => ⟨_,((laxis x (sN hx)).2.2.2.2.2.2 1 one_ne_zero).1⟩
  have z1 : opModPrincipal 0 (l.F μ (I.read v)) (q 0,q 1) 1 =
      opModPrincipal 0 (I.read v) (l.χ μ q 0,l.χ μ q 1) 1 *
        opModPrincipal 0 (l.F μ opModGen0) (q 0,q 1) 1 :=
    princ O Y μ l.i l.j l.a l.b N X u u l.r l.r _ _ _ (l.χ μ) la lb lA lB onN ox hu hu lr lr
      ((monoTube sN uz ut).trans lU) ((monoTube sR le_rfl le_rfl).trans lS)
      step.2.2.2.2.2.1 step.2.1 a1 _ iv q qN 1 one_ne_zero
  change w / g * opModPrincipal 0 (l.F μ (I.read v)) (q 0,q 1) 1 = _
  have z2 : opModPrincipal 0 (l.F μ opModGen0) (q 0,q 1) 1 = l.gain μ q :=
    (zz 1 one_ne_zero).2.2.1
  have z3 : opModPrincipal 0 (I.read v) (l.χ μ q 0,l.χ μ q 1) 1 =
      g * opModPrincipal 0 v (l.χ μ q 0,l.χ μ q 1) 1 :=
    principal _ ox sx v hv _ (coneCoord qx one_ne_zero)
  rw [z1,z2,z3,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ ng]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
end
