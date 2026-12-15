module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_module_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_module_pair_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_standard_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix BigOperators

private lemma tube_mono {V1 V2 : Set H3ModQ} {rZ1 rZ2 rTh1 rTh2 : ℝ}
    (hV : V1 ⊆ V2) (hZ : rZ1 ≤ rZ2) (hTh : rTh1 ≤ rTh2) :
    h3Tube V1 rZ1 rTh1 ⊆ h3Tube V2 rZ2 rTh2 :=
  fun _ h => ⟨h.1, hV h.2.1, h.2.2.1.trans_le hZ, h.2.2.2.1.trans_le hTh, h.2.2.2.2.trans_le hTh⟩

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext q
  change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
  rw [vec_eta]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩

-- Fibrewise equality on an open cone transfers all parts of the
-- definition, including analyticity of the new representative itself.
private lemma fibre_congr {V : Set H3ModQ} {d : ℤ} {v w : OpModSec}
    (hv : opModIsAnalytic d (h1SymbolCone V) v)
    (he : opModEqOn (h1SymbolCone V) w v) :
    opModIsAnalytic d (h1SymbolCone V) w := by
  have h := hv.2
  rw [cone_eq] at h
  have eq (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      h3ModPiece (opModToH3Form d w) r p = h3ModPiece (opModToH3Form d v) r p :=
    he _ _ (conePt hp.1 hp.2)
  refine ⟨fun a ha p hp => (he a p hp).trans (hv.1 a ha p hp),?_⟩
  rw [cone_eq]
  refine ⟨h.1,h.2.1,h.2.2.1,fun r => ⟨?_,?_⟩,?_⟩
  · intro p hp
    exact ((h.2.2.2.1 r).1 p hp).congr
      (Filter.eventually_of_mem (h.1.mem_nhds hp) fun x hx => (eq r x hx).symm)
  · intro p hp c hc
    rw [eq r _ (h.2.1 p hp c hc),eq r _ hp]
    exact (h.2.2.2.1 r).2 p hp c hc
  · intro K hK hs
    obtain ⟨M,A,hM,hA,hf⟩ := h.2.2.2.2 K hK hs
    refine ⟨M,A,hM,hA,fun r p hp => ?_⟩
    change ‖h3ModPiece (opModToH3Form d w) r p‖ ≤ _
    rw [eq r p (hs hp)]
    exact hf r p hp

-- Equality on the full punctured cone preserves the compact estimates.
private lemma joint_congr {Ω : Set E} {V : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V)
    (hv : h4JointModuleFamilyV1 Ω V d v)
    (he : ∀ μ ∈ Ω, opModEqOn (h1SymbolCone V) (w μ) (v μ)) :
    h4JointModuleFamilyV1 Ω V d w := by
  have eq (μ : E) (hμ : μ ∈ Ω) (r : ℕ) (p : H3ModPt) (hp : p ∈ h3ConeDom V) :
      opModToH3Form d (w μ) r p.1 p.2 = opModToH3Form d (v μ) r p.1 p.2 :=
    he μ hμ _ ((p.1 0,p.1 1),p.2) ⟨by simpa only [vec_eta] using hp.1,hp.2⟩
  refine ⟨fun p hp => fibre_congr (hv.1 p hp) (he p hp),?_,?_⟩
  · intro r x hx
    refine (hv.2.1 r x hx).congr ?_
    filter_upwards [(hΩ.prod (show IsOpen (h3ConeDom V) from hV.prod isOpen_ne)).mem_nhds hx] with y hy
    exact (eq _ hy.1 r _ hy.2).symm
  · intro K W hK hk hW hsub
    obtain ⟨M,A,hM,hA,hf⟩ := hv.2.2 K W hK hk hW hsub
    refine ⟨M,A,hM,hA,fun μ hμ => ⟨hM,hA,?_⟩⟩
    intro r p hp
    change ‖opModToH3Form d (w μ) r p.1 p.2‖ ≤ M * A ^ r * (r.factorial : ℝ)
    rw [eq μ (hk hμ) r p (hsub hp)]
    exact (hf μ hμ).2.2 r p hp

private lemma eqJets (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {l : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z)
    (hv : h4JointModuleFamilyV1 Δ Z l v)
    (he : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    ∀ (a : ℤ) (n : ℕ) (z : E × H3ModPt), z ∈ Δ ×ˢ h3ConeDom Z →
      h5JetEq n z (fun x => v x.1 a (x.2.1 0,x.2.1 1) x.2.2)
        (fun x => w x.1 a (x.2.1 0,x.2.1 1) x.2.2) := by
  have ho : IsOpen (Δ ×ˢ h3ConeDom Z) := hΔ.prod (hZ.prod isOpen_ne)
  intro a n z hz
  refine (jets (E × H3ModPt) ℂ ℂ).2.1 n z _ _ ?_
    (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
      he _ hx.1 a _ (conePt hx.2.1 hx.2.2))
  by_cases ha : l < a
  · exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem (ho.mem_nhds hz) fun x hx =>
        ((hv.1 _ hx.1).1 a ha _ (conePt hx.2.1 hx.2.2)).symm)
  · have e : a = l - ((l - a).toNat : ℤ) := by omega
    rw [e]
    exact hv.2.1 (l - a).toNat z hz

end

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
/-- First read the nonzero mark using the actual frames. Construct the
family with that constant mark. Shrink again for the *same* local inverse
and use the one-sided tube test to compare every analytic section. -/
theorem S_9_12_generated_module_intertwiner_v1_v1
    (pair : T_9_12_generated_module_pair_v1)
    (pointed : T_9_12_pointed_standard_intertwiner_v1)
    (jet : T_h_5_finite_analytic_jets_v1) :
    T_9_12_generated_module_intertwiner_v1 := by
  intro ι Λ O i j w z Vi Vj ai bi aj bj φi φj Ai Aj Fi Gi Fj Gj Ki Kj J hi hj
    E _ _ _ Ω μ₀ Vs Vt zs hs zt ht Φ ΦInv ψ ψInv
    σ τ q₀ χ f η lam root B m mark jets coeff obj same ci cj gi gj principal
    ho hp os cs ot ct qt hzs hhs hzt hht ga ha aχ aη alam aJ hdet hg
    sh shInv cancel fwd rev hop hphase
  obtain ⟨angle,Rv,windows⟩ :=
    pair O i j w z Vi Vj ai bi aj bj φi φj Ai Aj Fi Gi Fj Gj Ki Kj J hi hj
      obj same ci cj gi gj principal
  have hm : mark ≠ 0 := by
    obtain ⟨Y,_,_,_,_,qy,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hmark,_⟩ :=
      windows univ univ_mem univ univ_mem
    exact (hmark q₀ qy).1
  obtain ⟨Δ,St,Ss,a,b,F,G,oΔ,pΔ,dΩ,oSt,cSt,qSt,st,oSs,cSs,qSs,ss,
      imageSt,back,pa,la,pb,lb,fmark,fgen,ggen,regular,semi,unique⟩ :=
    pointed E Ω μ₀ Vs Vt q₀ zs hs zt ht Φ ΦInv χ η lam root ψ ψInv (fun _ => mark)
      ho hp os cs ot ct qt hzs hhs hzt hht ga ha aχ aη alam aJ hdet hg
      sh shInv cancel fwd rev (fun _ _ => analyticAt_const) (fun _ _ => hm)
  refine ⟨angle,hm,Δ,St,Ss,a,b,F,G,oΔ,pΔ,dΩ,oSt,cSt,qSt,st,oSs,cSs,qSs,ss,
    imageSt,back,pa,la,pb,lb,fmark,fgen,ggen,regular,semi,?_,?_,unique⟩
  · intro U X Y ou ud ox xs oy yt xy yx
    have move := regular U X Y ou ud ox xs oy yt
    have both (p : E) (h : p ∈ U) := (semi p (ud h) X Y ox xs oy yt).2.2 xy yx
    constructor
    · intro d v hv
      have fv := move.1 xy d v hv
      refine ⟨eqJets jet ou ox (move.2 yx d _ fv) (fun p h => (both p h).1 d _ (hv.1 p h)),?_⟩
      intro v' eq
      have hv' := joint_congr ou oy fv eq
      exact ⟨hv',eqJets jet ou oy hv' eq⟩
    · intro d v hv
      have gv := move.2 yx d v hv
      refine ⟨eqJets jet ou oy (move.1 xy d _ gv) (fun p h => (both p h).2 d _ (hv.1 p h)),?_⟩
      intro v' eq
      have hv' := joint_congr ou ox gv eq
      exact ⟨hv',eqJets jet ou ox hv' eq⟩
  refine ⟨Rv,?_⟩
  intro BInv Y₀ ny X₀ nx
  obtain ⟨Y,u,v,oy,cy,qy,subY,yi,ox,cx,qx,subX,xj,ij,ji,pu,lu,pv,lv,into,into',hmark,
      right,left,tubes⟩ :=
    windows (Y₀ ∩ St) (inter_mem ny (oSt.mem_nhds qSt))
      (X₀ ∩ Ss) (inter_mem nx (oSs.mem_nhds qSs))
  let X := χ '' Y
  have yt : Y ⊆ St := fun _ h => (subY h).2
  have xs : X ⊆ Ss := fun _ h => (subX h).2
  have eq : EqOn (Φ μ₀) (fun x => Kj.inv (f (φi x))) (h3Tube Y u v) :=
    fun _ h => hphase _ (into h)
  have useAt := unique μ₀ pΔ Y oy yt cy qy
  obtain ⟨_,_,_,_,yx,test⟩ := useAt
  let s := min aj zs
  let r := min bj hs
  have ps : 0 < s := lt_min cj.2.2.2.1 hzs
  have pr : 0 < r := lt_min cj.2.2.2.2.1 hhs
  have localTest := (tubes s r ps (min_le_left _ _) pr (min_le_left _ _)).2
  have comp := test B s r ps (min_le_right _ _) pr (min_le_right _ _)
    ((hmark q₀ qy).2 1 one_ne_zero) (Or.inr (by
      refine ⟨u,v,pu,pv,?_⟩
      intro Z c d oz zy pc lc pd ld maps
      have maps' : MapsTo (fun x => Kj.inv (f (φi x))) (h3Tube Z c d) (h3Tube X s r) := by
        intro x hx
        rw [← eq (tube_mono zy lc ld hx)]
        exact maps hx
      rw [show ψ μ₀ = (fun P => Ai (O.phiOp i j (J.inv P))) from funext hop]
      exact (localTest Z c d oz zy pc lc pd ld maps').1))
  refine ⟨Y,u,v,?_⟩
  intro X' WY WX
  refine ⟨oy,cy,qy,fun _ h => (subY h).1,yi,yt,ox,cx,qx,fun _ h => (subX h).1,
    xj,xs,yx,ij,ji,pu,lu,pv,lv,Ki.into_U.mono_left (tube_mono yi lu lv),
    into,into',eq,hmark,?_,?_⟩
  · intro d v' hv
    obtain ⟨hR,hτ,hinv,hr⟩ := right d v' hv
    exact ⟨hR,hτ,hinv,hr,comp.2 BInv d v' hv hinv hr⟩
  · intro d v' hv
    exact ⟨(left d v' hv).1,(left d v' hv).2,comp.1 d v' hv⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
