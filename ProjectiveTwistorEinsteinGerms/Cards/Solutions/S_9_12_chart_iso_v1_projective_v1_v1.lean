module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_chart_iso_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joint_standard_action_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix
set_option maxHeartbeats 1200000

-- Local restriction and Gevrey estimates from the joined chart calculus.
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

private theorem jsRestrict {X Y : Set H3ModQ} (ho : IsOpen X) (hs : X ⊆ Y)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone Y) v) :
    opModIsAnalytic d (h1SymbolCone X) v := by
  have h := hv.2
  rw [cone_eq] at h
  have hm : h3ConeDom X ⊆ h3ConeDom Y := fun _ hx => ⟨hs hx.1,hx.2⟩
  refine ⟨fun k hk p hp => hv.1 k hk p ⟨hs hp.1,hp.2⟩,?_⟩
  rw [cone_eq]
  exact ⟨ho.prod isOpen_ne, fun _ hp _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun r => ⟨(h.2.2.2.1 r).1.mono hm,fun p hp => (h.2.2.2.1 r).2 p (hm hp)⟩,
    fun K hk hK => h.2.2.2.2 K hk (hK.trans hm)⟩

private theorem jsJointRestrict {X Y : Set H3ModQ} (ho : IsOpen X) (hs : X ⊆ Y)
    {Δ : Set E} {d : ℤ} {v : E → OpModSec} (hv : h4JointModuleFamilyV1 Δ Y d v) :
    h4JointModuleFamilyV1 Δ X d v := by
  have hm : h3ConeDom X ⊆ h3ConeDom Y := fun _ hx => ⟨hs hx.1,hx.2⟩
  exact ⟨fun p hp => jsRestrict ho hs (hv.1 p hp),
    fun r x hx => hv.2.1 r x ⟨hx.1,hm hx.2⟩,
    fun K W hk sk hw sw => hv.2.2 K W hk sk hw (sw.trans hm)⟩

private theorem jsEq (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z) (hv : h4JointModuleFamilyV1 Δ Z d v)
    (h : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    h912JoinedEquationV1 Δ Z d v w :=
  ⟨h,hv,joint_congr hΔ hZ hv (fun p hp a x hx => (h p hp a x hx).symm),eqJets jets hΔ hZ hv h⟩

private theorem jsOpen {Ω Ωi : Set E} {Ti Si X : Set H3ModQ} {χi : E → H3ModQ → H3ModQ}
    {Bi Ci : E → OpModSec → OpModSec} (hi : h912JoinedChartV1 Ωi Ti Si χi Bi Ci)
    (o : IsOpen Ω) (si : Ω ⊆ Ωi) (ox : IsOpen X) (sx : X ⊆ Si) :
    h912JoinedOpenV1 Ω Ti χi X := by
  have co := hi.cont.mono (show Ω ×ˢ Ti ⊆ Ωi ×ˢ Ti from fun _ h => ⟨si h.1,h.2⟩)
  have op := co.isOpen_inter_preimage (o.prod hi.target) ox
  let Y := h912JoinedDomainV1 Ti χi X
  have h : IsOpen {z : E × H3ModQ | z.1 ∈ Ω ∧ z.2 ∈ Y z.1} := by
    convert op using 1
    ext z
    exact and_assoc.symm
  refine ⟨h,?_⟩
  intro p hp
  have cp : ContinuousOn (χi p) Ti :=
    hi.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨si hp,hx⟩)
  refine ⟨cp.isOpen_inter_preimage hi.target ox,Subset.antisymm ?_ ?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact hq.2
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := hi.covers p (si hp) (sx hr)
    exact ⟨q,⟨hq,hr⟩,rfl⟩
  · intro q hq
    obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (h.mem_nhds (x := (p,q)) ⟨hp,hq⟩)
    have pq (s : E) (hs : s ∈ Metric.ball p δ) (r : H3ModQ) (hr : r ∈ Metric.ball q δ) :
        s ∈ Ω ∧ r ∈ Y s := sub (show (s,r) ∈ Metric.ball (p,q) δ by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨Metric.mem_ball.mp hs, Metric.mem_ball.mp hr⟩)
    exact ⟨Metric.ball p δ,Metric.ball q δ,Metric.isOpen_ball,Metric.mem_ball_self hδ,
      fun _ hs => (pq _ hs q (Metric.mem_ball_self hδ)).1,
      Metric.isOpen_ball,Metric.mem_ball_self hδ,fun s hs _ hr => (pq s hs _ hr).2⟩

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

private theorem symEq (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {X : Set F1PhasePt} {m : ℤ} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Δ X P) (hQ : f4FamilyIsAnalytic m Δ X Q)
    (e : ∀ p ∈ Δ, f1ZEqOn X (P p) (Q p)) : h912SymbolEquationV1 m Δ X P Q :=
  ⟨e,hP,hQ,fun d n z hz =>
    (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _ (rcPiece hP.1 d z hz)
      (Filter.eventually_of_mem ((hP.1.1.prod hP.1.2.1).mem_nhds hz) fun w hw =>
        e w.1 hw.1 d w.2 hw.2)⟩

-- On the standard tube there are no free choices of operator lifts.
-- Apply the three sheaf maps only after their sources have been matched.
private theorem symbols (jets : T_h_5_finite_analytic_jets_v1)
    {Bi Bj Δ Ω Γ : Set E} {Ni T₀ Li Wi Uj S₀ Lj Wj Out Tgt V W X Y M N S T : Set F1PhasePt}
    {i i' j j' Φ Ψ : E → F1PhasePt → F1PhasePt}
    {ki ki' kj kj' K A : E → F1ZSym → F1ZSym}
    (ei : h912InverseEdgeV1 Bi Ni T₀ Li Wi i i' ki ki')
    (ej : h912InverseEdgeV1 Bj Uj S₀ Lj Wj j j' kj kj')
    (edge : h912InverseEdgeV1 Δ Out Tgt V W Φ Ψ K A)
    (tube : h912OldTubesV1 Ω T₀ S₀ T S X Y M N Li Lj W V i i' j j' Φ Ψ)
    (gs : Γ ⊆ Ω) (bi : Ω ⊆ Bi) (bj : Ω ⊆ Bj) (bd : Ω ⊆ Δ)
    (oS : IsOpen S) (cS : f1IsConic S) (oT : IsOpen T) (cT : f1IsConic T) :
    let ψ := h912RechartOpV1 ki K kj'
    (∀ p ∈ Γ, ∀ m,
      (∀ Q, f1ZIsAnalytic m V Q → f1ZIsAnalytic m X (K p Q) ∧ f1ZEqOn Y (A p (K p Q)) Q) ∧
      ∀ H, f1ZIsAnalytic m X H →
        f1ZIsAnalytic m Y (A p H) ∧ f1ZIsAnalytic m S (kj p (A p H)) ∧
        f1ZIsAnalytic m T (ki p H) ∧ f1ZIsAnalytic m T (ψ p (kj p (A p H))) ∧
        f1ZEqOn M (K p (A p H)) H ∧ f1ZEqOn T (ψ p (kj p (A p H))) (ki p H)) ∧
    ∀ Λ, IsOpen Λ → Λ ⊆ Γ → ∀ m,
      (∀ Q, f4FamilyIsAnalytic m Λ V Q →
        f4FamilyIsAnalytic m Λ X (fun p => K p (Q p)) ∧
        h912SymbolEquationV1 m Λ Y (fun p => A p (K p (Q p))) Q) ∧
      ∀ H, f4FamilyIsAnalytic m Λ X H →
        f4FamilyIsAnalytic m Λ Y (fun p => A p (H p)) ∧
        h912SymbolEquationV1 m Λ M (fun p => K p (A p (H p))) H ∧
        h912SymbolEquationV1 m Λ T (fun p => ψ p (kj p (A p (H p)))) (fun p => ki p (H p)) ∧
        f4FamilyIsAnalytic m Λ T (fun p => ki p (H p)) := by
  intro ψ
  have ox := tube.openX
  have cx := tube.conicX
  have oy := tube.openY
  have cy := tube.conicY
  have om := tube.openM
  have cm := tube.conicM
  have on' := tube.openN
  have cn := tube.conicN
  have ov := edge.rev.tgtOpen
  have cv := edge.rev.tgtConic
  have xw := tube.subX.trans inter_subset_right
  have xt := xw.trans edge.innerSub
  have xn := (tube.subX.trans inter_subset_left).trans ei.revSub
  have yv := tube.subY.trans inter_subset_right
  have yo := yv.trans edge.revSub
  have yj := tube.subY.trans inter_subset_left
  have yu := yj.trans ej.revSub
  have mn := tube.subM.trans xn
  have nv := tube.subN.trans yv
  have no' := tube.subN.trans yo
  have nj := tube.subN.trans yj
  have mx (p) (hp : p ∈ Ω) : MapsTo (i p) T X :=
    fun _ h => tube.subM (tube.toM p hp h)
  have ny (p) (hp : p ∈ Ω) : MapsTo (Ψ p) N X :=
    fun _ h => tube.toX p hp (tube.subN h)
  have xv (p) (hp : p ∈ Ω) : MapsTo (Φ p) X V :=
    fun _ h => edge.innerMaps p (bd hp) (xw h)
  constructor
  · intro p hp m
    have h := gs hp
    have kQ := edge.fwd.sheaf p (bd h) V X ov cv edge.revSub ox cx xt (xv p h)
    have aH := edge.rev.sheaf p (bd h) X Y ox cx xt oy cy yv (tube.toX p h)
    have jA := ej.fwd.sheaf p (bj h) Y S oy cy yu oS cS tube.subS (tube.toY p h)
    have jr := ej.rev.sheaf p (bj h) S N oS cS tube.subS on' cn nj (tube.toS p h)
    have kN := edge.fwd.sheaf p (bd h) N M on' cn no' om cm (tube.subM.trans xt) (tube.toN p h)
    have iM := ei.fwd.sheaf p (bi h) M T om cm mn oT cT tube.subT (tube.toM p h)
    have iX := ei.fwd.sheaf p (bi h) X T ox cx xn oT cT tube.subT (mx p h)
    refine ⟨fun Q hQ => ⟨(kQ.2.2.2.2.1 m Q hQ).1,
      edge.cancelSrc p (bd h) V X Y ov cv edge.revSub ox cx xt oy cy yv yv
        (xv p h) (tube.toX p h) m Q hQ⟩,?_⟩
    intro H hH
    have a := (aH.2.2.2.2.1 m _ hH).1
    have b := (jA.2.2.2.2.1 m _ a).1
    have d := (jr.2.2.2.2.1 m _ b).1
    have r := (kN.2.2.2.2.1 m _ d).1
    have one := ej.cancelSrc p (bj h) Y S N oy cy yu oS cS tube.subS on' cn nj tube.subN
      (tube.toY p h) (tube.toS p h) m _ a
    have two := edge.cancelTgt p (bd h) X N M ox cx xt on' cn nv om cm (tube.subM.trans xw)
      tube.subM (ny p h) (tube.toN p h) m _ hH
    have eq := kN.1 _ _ one
    exact ⟨a,b,(iX.2.2.2.2.1 m _ hH).1,(iM.2.2.2.2.1 m _ r).1,two,
      iM.1 _ _ (fun l q hq => (eq l q hq).trans (two l q hq))⟩
  · intro Λ ol sl m
    have l := sl.trans gs
    have lk := edge.fwd.transport Λ V X ol (l.trans bd) ov cv edge.revSub ox cx xt
      (fun p h => xv p (l h))
    have la := edge.rev.transport Λ X Y ol (l.trans bd) ox cx xt oy cy yv
      (fun p h => tube.toX p (l h))
    constructor
    · intro Q hQ
      have u := lk m Q hQ
      exact ⟨u,symEq jets (la m _ u) (rcRestrict hQ oy cy yv)
        (fun p hp => edge.cancelSrc p (bd (l hp)) V X Y ov cv edge.revSub ox cx xt oy cy yv yv
          (xv p (l hp)) (tube.toX p (l hp)) m _ (rcFibre hQ hp))⟩
    intro H hH
    have a := la m H hH
    have nk := edge.fwd.transport Λ N M ol (l.trans bd) on' cn no' om cm (tube.subM.trans xt)
      (fun p h => tube.toN p (l h))
    have b := ej.fwd.transport Λ Y S ol (l.trans bj) oy cy yu oS cS tube.subS
      (fun p h => tube.toY p (l h)) m _ a
    have d := ej.rev.transport Λ S N ol (l.trans bj) oS cS tube.subS on' cn nj
      (fun p h => tube.toS p (l h)) m _ b
    have v := ei.fwd.transport Λ M T ol (l.trans bi) om cm mn oT cT tube.subT
      (fun p h => tube.toM p (l h)) m _ (nk m _ d)
    have u := ei.fwd.transport Λ X T ol (l.trans bi) ox cx xn oT cT tube.subT
      (fun p h => mx p (l h)) m H hH
    have two (p) (hp : p ∈ Λ) := edge.cancelTgt p (bd (l hp)) X N M ox cx xt on' cn nv om cm
      (tube.subM.trans xw) tube.subM (ny p (l hp)) (tube.toN p (l hp)) m _ (rcFibre hH hp)
    refine ⟨a,symEq jets (nk m _ (rcRestrict a on' cn tube.subN)) (rcRestrict hH om cm tube.subM) two,
      symEq jets v u ?_,u⟩
    intro p hp
    have h := l hp
    have one := ej.cancelSrc p (bj h) Y S N oy cy yu oS cS tube.subS on' cn nj tube.subN
      (tube.toY p h) (tube.toS p h) m _ (rcFibre a hp)
    have kN := edge.fwd.sheaf p (bd h) N M on' cn no' om cm (tube.subM.trans xt) (tube.toN p h)
    have iM := ei.fwd.sheaf p (bi h) M T om cm mn oT cT tube.subT (tube.toM p h)
    have eq := kN.1 _ _ one
    exact iM.1 _ _ (fun l q hq => (eq l q hq).trans (two p hp l q hq))

end

-- Fibrewise analytic closure as in the old standard module charts.
private lemma opModAdd_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, h1.1 k hk pt hpt, h2.1 k hk pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((h1.2.2.2.2.1 r).1 qt hqt).add ((h2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change h3ModPiece (opModToH3Form d m1) r (qt.1, c * qt.2) +
          h3ModPiece (opModToH3Form d m2) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (h3ModPiece (opModToH3Form d m1) r qt + h3ModPiece (opModToH3Form d m2) r qt)
        rw [(h1.2.2.2.2.1 r).2 qt hqt c hc, (h2.2.2.2.2.1 r).2 qt hqt c hc, mul_add]⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2.2 K hKc hK
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2.2 K hKc hK
  refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
    fun r qt hqt => ?_⟩
  calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
      ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * r.factorial + M2 * A2 ^ r * r.factorial := add_le_add (hG1 r qt hqt) (hG2 r qt hqt)
    _ ≤ M1 * (max A1 A2) ^ r * r.factorial + M2 * (max A1 A2) ^ r * r.factorial :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))
    _ = (M1 + M2) * (max A1 A2) ^ r * r.factorial := by ring

private lemma opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (a0 : ℂ) {u : OpModSec}
    (hu : opModIsAnalytic d W u) :
    opModIsAnalytic d W (opModSmul a0 u) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hu.1 k hk pt hpt], hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hu.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change a0 * h3ModPiece (opModToH3Form d u) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (a0 * h3ModPiece (opModToH3Form d u) r qt)
        rw [(hu.2.2.2.2.1 r).2 qt hqt c hc]; ring⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hKc hK
  refine ⟨‖a0‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
  change ‖a0 * opModToH3Form d u r qt.1 qt.2‖ ≤ ‖a0‖ * M * A ^ r * r.factorial
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hG r qt hqt) (norm_nonneg _)

-- The old phase above the standard axis may have a different nonzero scale.
private lemma contactToPhase_scale (y : P9Pt) (t' t : ℂ) (ht' : t' ≠ 0) :
    ((f1ContactToPhase y t').1, (t / t') • (f1ContactToPhase y t').2) =
      f1ContactToPhase y t :=
  Prod.ext rfl (funext fun l => by
    fin_cases l
    · change (t / t') * t' = t
      exact div_mul_cancel₀ t ht'
    · change (t / t') * (t' * y 2) = t * y 2
      rw [← mul_assoc, div_mul_cancel₀ t ht']
    · change (t / t') * (t' * y 3) = t * y 3
      rw [← mul_assoc, div_mul_cancel₀ t ht'])

private lemma h1SymbolCone_open {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen (h1SymbolCone V) := by
  have h1 : Continuous (fun pt : (ℂ × ℂ) × ℂ => (![pt.1.1, pt.1.2] : H3ModQ)) :=
    continuous_pi fun i => by
      fin_cases i <;> [exact continuous_fst.comp continuous_fst; exact continuous_snd.comp continuous_fst]
  exact (hVo.preimage h1).inter (isOpen_ne (x := (0 : ℂ)).preimage continuous_snd)

private lemma h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by
      fin_cases j <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst]
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  convert ((hVo.preimage hBase).inter (isOpen_Iio (a := rZ) |>.preimage (continuous_norm.comp hy0))).inter
    ((hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))).inter
      (hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh)))) using 1
  ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma h3Tube_lam0_mem {V : Set H3ModQ} {rZ rTh : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨by simpa using ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hB : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q :=
    funext fun j => by fin_cases j <;> rfl
  simpa [hB] using hq

private theorem tubeMono {X Y : Set H3ModQ} {z h z' h' : ℝ} (hv : X ⊆ Y)
    (hz : z ≤ z') (hh : h ≤ h') : h3Tube X z h ⊆ h3Tube Y z' h' :=
  fun _ hp => ⟨hp.1,hv hp.2.1,hp.2.2.1.trans_le hz,hp.2.2.2.1.trans_le hh,hp.2.2.2.2.trans_le hh⟩

section
variable {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    {F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin R D L O sites}
    {c : α} {s : H1PassivePointV1 k} {q : H3ModQ}
    {Bi : Set (H1PassivePointV1 k)} {Ui : Set F1PhasePt}
    (I : Thm912MovingModuleChartV1Projective F c s q Bi Ui) {p : H1PassivePointV1 k}
    {V1 : Set H3ModQ}

private theorem chartLift (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV)
    {A : Set F1PhasePt} (ha : IsOpen A) (hc : f1IsConic A) (hu : A ⊆ I.U_rev)
    (hm : ∀ z ∈ V1, I.phi p (h1ChosenStraighteningAxisV1 z 1) ∈ A) :
    OpModDomLiftsInto (O p.1.1 p.1.2) p.2 (F.base.rootAtlas.index c) A (h1SymbolCone V1) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have h := I.chosen p hp
  have hd : h1SymbolCone V1 ⊆ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) :=
    fun pt hpt => by simpa using h.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hpt.1) pt.2 hpt.2
  refine ⟨ha,hc,hu.trans (I.rev_op p hp),h1SymbolCone_open ho,h1SymbolCone_conic,hd,?_⟩
  intro pt hpt
  have hmem : h1ChosenStraighteningAxisV1 ![pt.1.1,pt.1.2] 1 ∈
      h3Tube (Metric.ball q I.rV) I.rZ I.rTh ∩ h3Lambda0Set :=
    ⟨h3Tube_lam0_mem (hs hpt.1) I.pos_Z I.pos_Th one_ne_zero,rfl,rfl,rfl,one_ne_zero⟩
  obtain ⟨t,ht,he⟩ := h.2.2.2.2.2.2.2.2.2.2.1 _ hmem
  have hmem' := hm _ hpt.1
  rw [he] at hmem'
  have hs' := hc _ hmem' (pt.2 / t) (div_ne_zero hpt.2 ht)
  rw [contactToPhase_scale _ _ _ ht] at hs'
  exact ⟨((hstd.2.1 _ _ _).mp (hd hpt)).2,hs'⟩

end

private abbrev Cone := Set ((ℂ × ℂ) × ℂ)
private abbrev Arrow := OpModSec → OpModSec

-- The analytic guards must survive composition, including on sums.
private structure LinMap (X Y : Cone) (f : Arrow) : Prop where
  congr : ∀ d u v, opModIsAnalytic d X u → opModIsAnalytic d X v →
    opModEqOn X u v → opModEqOn Y (f u) (f v)
  add : ∀ d u v, opModIsAnalytic d X u → opModIsAnalytic d X v →
    opModEqOn Y (f (opModAdd u v)) (opModAdd (f u) (f v))
  smul : ∀ d (a : ℂ) v, opModIsAnalytic d X v →
    opModEqOn Y (f (opModSmul a v)) (opModSmul a (f v))
  fil : ∀ d v, opModIsAnalytic d X v → opModIsAnalytic d Y (f v)

private theorem chain {X : Cone} {u v w : OpModSec}
    (a : opModEqOn X u v) (b : opModEqOn X v w) : opModEqOn X u w :=
  fun k q h => (a k q h).trans (b k q h)

private theorem revEq {X : Cone} {u v : OpModSec}
    (a : opModEqOn X u v) : opModEqOn X v u :=
  fun k q h => (a k q h).symm

private theorem compose {X Y Z : Cone} {f g : Arrow} (a : LinMap Y Z g) (b : LinMap X Y f) :
    LinMap X Z (g ∘ f) where
  congr d u v hu hv eq := a.congr d _ _ (b.fil d u hu) (b.fil d v hv) (b.congr d u v hu hv eq)
  add d u v hu hv := chain
    (a.congr d _ _ (b.fil d _ (opModAdd_analytic hu hv))
      (opModAdd_analytic (b.fil d _ hu) (b.fil d _ hv)) (b.add d u v hu hv))
    (a.add d _ _ (b.fil d u hu) (b.fil d v hv))
  smul d c v hv := chain
    (a.congr d _ _ (b.fil d _ (opModSmul_analytic c hv))
      (opModSmul_analytic c (b.fil d v hv)) (b.smul d c v hv))
    (a.smul d c _ (b.fil d v hv))
  fil d v hv := a.fil d _ (b.fil d v hv)

-- A calculation on the actual old and new sections. The new action
-- uses ki alone, without defining the answer by conjugation.
private theorem fibre (alg : T_h_4b2a_linear_and_sheaf_mod_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {l : ι}
    {r : ℂ × ℂ} {Vo U Z Vs Vt : Set H3ModQ}
    {z₀ h₀ zs hs zt ht z t : ℝ} {j : F1PhasePt → F1PhasePt}
    {e e' B C : Arrow} {kj ki ψ ψ' K A : F1ZSym → F1ZSym}
    {X Y V : Set F1PhasePt}
    (hO : OpIsLocallyStandardModuleAtV2 O 0)
    (ch : H1ChosenStraighteningV1 O 0 l r Vo z₀ h₀ j kj e e')
    (ou : IsOpen U) (uv : U ⊆ Vs) (sv : Vs ⊆ Vo) (oz : IsOpen Z) (zv : Z ⊆ Vt)
    (ot : IsOpen Vt)
    (pz : 0 < zs) (sz : zs ≤ z₀) (ph : 0 < hs) (sh : hs ≤ h₀) (pt : 0 < zt) (pu : 0 < ht)
    (lift : OpModDomLiftsInto O 0 l Y (h1SymbolCone U)) (yv : Y ⊆ V)
    (maps : MapsTo j (h3Tube Vs zs hs) Y)
    (b : h4IsOpModSemiOn (h3Tube U zs hs) (h1SymbolCone U) (h1SymbolCone Z)
        h4GermStdModAct h4GermStdModAct ψ B)
    (cc : h4IsOpModSemiOn (h3Tube Z z t) (h1SymbolCone Z) (h1SymbolCone U)
        h4GermStdModAct h4GermStdModAct ψ' C)
    (cb : h912JoinedInverseV1 U B C) (bc : h912JoinedInverseV1 Z C B)
    (out : ∀ m Q, f1ZIsAnalytic m V Q → f1ZIsAnalytic m X (K Q) ∧ f1ZEqOn Y (A (K Q)) Q)
    (back : ∀ m H, f1ZIsAnalytic m X H →
      f1ZIsAnalytic m Y (A H) ∧ f1ZIsAnalytic m (h3Tube Vs zs hs) (kj (A H)) ∧
      f1ZIsAnalytic m (h3Tube Vt zt ht) (ki H) ∧
      f1ZIsAnalytic m (h3Tube Vt zt ht) (ψ (kj (A H))) ∧
      f1ZEqOn (h3Tube Vt zt ht) (ψ (kj (A H))) (ki H)) :
    let f := B ∘ e
    let g := e' ∘ C
    let old := O.modAct 0 l
    let newAct := fun H => h4GermStdModAct (ki H)
    let Xs := h1SymbolCone U
    let Ys := h1SymbolCone Z
    LinMap Xs Xs e ∧
    h4IsOpModSemiOn V Xs Ys old newAct K f ∧
    h4IsOpModSemiOn X Ys Xs newAct old A g ∧
    h912JoinedInverseV1 U f g ∧ h912JoinedInverseV1 Z g f ∧
    (∀ d w, opModIsAnalytic d Ys w → opModEqOn Xs (e (g w)) (C w)) ∧
    ∀ m d H w, f1ZIsAnalytic m X H → opModIsAnalytic d Ys w →
      opModEqOn Ys (f (old (A H) (g w))) (newAct H w) := by
  intro f g old newAct Xs Ys
  have hl := ch.2.2.2.2.2.2.2.2.2.2.2.2 U ou (uv.trans sv)
  have hw : {u ∈ O.modDom 0 l | (![u.1.1,u.1.2] : H3ModQ) ∈ U} = h1SymbolCone U := by
    ext u
    exact ⟨fun h => ⟨h.2,((hO.1 l).2 u h.1).1⟩,fun h => ⟨lift.2.2.2.2.2.1 h,h.1⟩⟩
  rw [hw] at hl
  have he : LinMap Xs Xs e :=
    ⟨fun d u v hu hv eq => (hl.1 d u v hu hv eq).1,
     fun d u v hu hv => (hl.2.1 d u v hu hv).1,
     fun d a v hv => (hl.2.2.1 d a v hv).1,fun d v hv => (hl.2.2.2.1 d v hv).1⟩
  have hr : LinMap Xs Xs e' :=
    ⟨fun d u v hu hv eq => (hl.1 d u v hu hv eq).2,
     fun d u v hu hv => (hl.2.1 d u v hu hv).2,
     fun d a v hv => (hl.2.2.1 d a v hv).2,fun d v hv => (hl.2.2.2.1 d v hv).2⟩
  have hb : LinMap Xs Ys B := ⟨b.1,b.2.1,b.2.2.1,b.2.2.2.1⟩
  have hc : LinMap Ys Xs C := ⟨cc.1,cc.2.1,cc.2.2.1,cc.2.2.2.1⟩
  have hf := compose hb he
  have hg := compose hr hc
  have eg (d w) (hw : opModIsAnalytic d Ys w) : opModEqOn Xs (e (g w)) (C w) :=
    (hl.2.2.2.2.1 d _ (hc.fil d _ hw)).2
  have gf : h912JoinedInverseV1 U f g := fun d v hv => chain
    (hr.congr d _ _ (hc.fil d _ (hf.fil d _ hv)) (he.fil d _ hv) (cb d _ (he.fil d _ hv)))
    (hl.2.2.2.2.1 d _ hv).1
  have fg : h912JoinedInverseV1 Z g f := fun d w hw => chain
    (hb.congr d _ _ (he.fil d _ (hg.fil d _ hw)) (hc.fil d _ hw) (eg d w hw)) (bc d _ hw)
  have sub : h3Tube U zs hs ⊆ h3Tube Vs zs hs := tubeMono uv le_rfl le_rfl
  have hact := hl.2.2.2.2.2 Y zs hs pz sz ph sh lift.1 lift.2.1 lift.2.2.1
    (fun _ h => maps (sub h))
  have tgt := alg.2.2.1 (h3Tube Vt zt ht) Ys (h3Tube_open ot _ _) (h3Tube_conic _ _ _)
    (h1SymbolCone_open oz) h1SymbolCone_conic
    (fun q hq => h3Tube_lam0_mem (zv hq.1) pt pu hq.2)
  have fil := hO.2.2.2.2.2.1 l Y Xs
  have intw (m d H v) (hH : f1ZIsAnalytic m X H) (hv : opModIsAnalytic d Xs v) :
      opModEqOn Ys (f (old (A H) v)) (newAct H (f v)) := by
    obtain ⟨a,s,i,r,h⟩ := back m H hH
    have st := alg.2.2.2.2.2.2.2.2.2.2.1 m _ _ _ (h3Tube_open ou _ _)
      (h3Tube_conic _ _ _) sub s
    have ev := he.fil d _ hv
    have eq := alg.1.2.2 U zs hs Xs m d _ _ ou pz ph (h1SymbolCone_open ou)
      (fun _ h => ⟨h.2,h.1⟩) st ev
    have ee := chain (hact m d _ _ a hv) (revEq eq)
    have lhs := he.fil (m+d) _ (fil m d _ _ lift a hv)
    have mid := hb.congr (m+d) _ _ lhs (fibre_congr lhs (revEq ee)) ee
    have fv := hf.fil d _ hv
    exact chain mid (chain (b.2.2.2.2 m d _ _ st ev)
      (tgt.1 m d _ _ _ _ r i fv fv h (fun _ _ _ => rfl)))
  have tr (m d H w) (hH : f1ZIsAnalytic m X H) (hw : opModIsAnalytic d Ys w) :
      opModEqOn Ys (f (old (A H) (g w))) (newAct H w) := by
    have a := (back m H hH).2.2.1
    have gw := hg.fil d _ hw
    exact chain (intw m d H _ hH gw)
      (tgt.1 m d _ _ _ _ a a (hf.fil d _ gw) hw (fun _ _ _ => rfl) (fg d w hw))
  refine ⟨he,⟨hf.congr,hf.add,hf.smul,hf.fil,?_⟩,⟨hg.congr,hg.add,hg.smul,hg.fil,?_⟩,gf,fg,eg,tr⟩
  · intro m d Q v hQ hv
    obtain ⟨q,eq⟩ := out m Q hQ
    have a := (back m _ q).1
    have y := alg.2.2.2.2.2.2.2.2.2.2.1 m _ _ _ lift.1 lift.2.1 yv hQ
    have cmp := hO.2.2.2.2.1 l Y Xs m d _ _ _ _ lift a y hv hv eq (fun _ _ _ => rfl)
    exact chain (hf.congr (m+d) _ _ (fil m d _ _ lift y hv) (fil m d _ _ lift a hv) (revEq cmp))
      (intw m d _ v q hv)
  · intro m d H w hH hw
    have a := (back m H hH).1
    have i := (back m H hH).2.2.1
    have ev := fil m d _ _ lift a (hg.fil d w hw)
    exact chain (hg.congr (m+d) _ _ (tgt.2.1 m d _ _ i hw) (hf.fil _ _ ev)
      (revEq (tr m d H w hH hw))) (gf (m+d) _ ev)

private theorem jsEqRight (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Δ : Set E} {Z : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z) (hw : h4JointModuleFamilyV1 Δ Z d w)
    (h : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    h912JoinedEquationV1 Δ Z d v w :=
  jsEq jets hΔ hZ (joint_congr hΔ hZ hw h) h

/-- Cancel both chart changes before using the ordinary action on
the target tube. Use equality on the open tests for all jet statements. -/
theorem S_9_12_chart_iso_v1_projective_v1_v1 (jets : T_h_5_finite_analytic_jets_v1)
    (alg : T_h_4b2a_linear_and_sheaf_mod_v1) (joint : T_9_12_joint_standard_action_v1) :
    T_9_12_chart_iso_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F c s r B₀ U₀ I
    P site j j' kj kj' e e' std old S₀ Bi Bj Δ Ω Γ Ni T₀ Li Wi Lj Wj Out Tgt V' W X Y M N
    i i' Φ Ψ ki ki' K A Vs Vt St Ss zs hs zt ht z t χ B C' S T ψ ψ' newAct f g
    ei ej edge tube gs bi bj bd inside os sv ot st ss pz sz ph sh pt pu pz' pt' chart semi
  have sy := symbols jets ei ej edge tube gs bi bj bd
    (h3Tube_open os zs hs) (h3Tube_conic _ _ _) (h3Tube_open ot zt ht) (h3Tube_conic _ _ _)
  constructor
  · intro Λ oΛ sΛ m
    have h := sy.2 Λ oΛ sΛ m
    exact ⟨h.1,fun H hH => ⟨(h.2 H hH).1,(h.2 H hH).2.1,(h.2 H hH).2.2.1⟩⟩
  intro U' ou su Dm Xs Ys
  have op := jsOpen chart chart.base Subset.rfl ou su
  have source := su.trans ss
  have oldSub := source.trans sv
  have hsI (p : P) (hp : p ∈ Γ) : site p ∈ I.Ω := inside (bj (gs hp))
  have dm (p : P) : Dm p ⊆ St := fun _ h => h.1
  have laws (p : P) (hp : p ∈ Γ) :
      LinMap Xs Xs (e p) ∧
      h4IsOpModSemiOn V' Xs (Ys p) (old p) (newAct p) (K p) (f p) ∧
      h4IsOpModSemiOn X (Ys p) Xs (newAct p) (old p) (A p) (g p) ∧
      h912JoinedInverseV1 U' (f p) (g p) ∧ h912JoinedInverseV1 (Dm p) (g p) (f p) ∧
      (∀ d w, opModIsAnalytic d (Ys p) w → opModEqOn Xs (e p (g p w)) (C' p w)) ∧
      ∀ m d H w, f1ZIsAnalytic m X H → opModIsAnalytic d (Ys p) w →
        opModEqOn (Ys p) (f p (old p (A p H) (g p w))) (newAct p H w) := by
    obtain ⟨od,im,_⟩ := op.2 p hp
    have law := F.base.locally_standard (site p) (F.base.rootParent_inside c (I.root (hsI p hp)))
    have hu := (tube.subY.trans inter_subset_left).trans ej.revSub
    have lift := chartLift I (p := site p) (hsI p hp) ou oldSub tube.openY tube.conicY hu
      (fun _ h => tube.toY p (gs hp) (h3Tube_lam0_mem (source h) pz ph one_ne_zero))
    obtain ⟨hb,hc⟩ := semi p hp U' (Dm p) ou su od (dm p) im
    obtain ⟨_,_,cb,bc⟩ := chart.fibre p hp U' (Dm p) ou su od (dm p) im
    exact fibre alg law (I.chosen (site p) (hsI p hp)) ou source sv od ((dm p).trans st) ot
      pz sz ph sh pt pu lift (tube.subY.trans inter_subset_right) (tube.toY p (gs hp))
      hb hc cb bc (fun m => (sy.1 p hp m).1) (fun m H hH => by
        obtain ⟨a,b,c,d,_,u⟩ := (sy.1 p hp m).2 H hH
        exact ⟨a,b,c,d,u⟩)
  refine ⟨op,?_,?_⟩
  · intro p hp
    obtain ⟨_,ff,gg,gf,fg,eg,tr⟩ := laws p hp
    obtain ⟨od,im,_⟩ := op.2 p hp
    have hc := (chart.fibre p hp U' (Dm p) ou su od (dm p) im).2.1
    exact ⟨ff,gg,gf,fg,eg,tr,I.gr_forward (site p) (hsI p hp) U' ou oldSub,
      fun w hw => I.gr_backward (site p) (hsI p hp) U' ou oldSub _ (hc.1 0 w hw)⟩
  intro Λ ol sl
  have target (Z) (oz : IsOpen Z) (zs' : Z ⊆ St) (m d) (H : P → F1ZSym) (w : P → OpModSec)
      (hH : f4FamilyIsAnalytic m Λ X H) (hw : h4JointModuleFamilyV1 Λ Z d w) :
      h4JointModuleFamilyV1 Λ Z (m+d) (fun p => newAct p (H p) (w p)) := by
    have an := ((sy.2 Λ ol sl m).2 H hH).2.2.2
    have sub := tubeMono (zs'.trans st) (le_refl zt) (le_refl ht)
    have res := rcRestrict an (h3Tube_open oz zt ht) (h3Tube_conic _ _ _) sub
    exact (joint Λ Z zt ht m d _ w oz pt pu res hw).2.2.1.1
  constructor
  · intro d v hv he
    constructor
    · refine jsEqRight jets ol ou he ?_
      intro p hp
      obtain ⟨ee,ff,gg,gf,_⟩ := laws p (sl hp)
      exact ee.congr d _ _ (gg.2.2.2.1 d _ (ff.2.2.2.1 d _ (hv p hp))) (hv p hp) (gf d _ (hv p hp))
    intro Z oz zd zst
    have hj := chart.joint Λ U' Z ol sl ou su oz zst
    have an : h4JointModuleFamilyV1 Λ Z d (fun p => f p (v p)) :=
      hj.1 (fun p hp _ h => (zd p hp h).2) d _ he
    refine ⟨an,?_⟩
    intro m Q hQ
    have kq := ((sy.2 Λ ol sl m).1 Q hQ).1
    refine jsEqRight jets ol oz (target Z oz zst m d _ _ kq an) ?_
    intro p hp l q hq
    have ff := (laws p (sl hp)).2.1
    exact ff.2.2.2.2 m d _ _ (rcFibre hQ hp) (hv p hp) l q ⟨zd p hp hq.1,hq.2⟩
  intro Z oz dz zst
  have hj := chart.joint Λ U' Z ol sl ou su oz zst
  have maps (p) (hp : p ∈ Λ) : U' ⊆ χ p '' Z := by
    have im := (op.2 p (sl hp)).2.1
    exact im ▸ image_mono (f := χ p) (dz p hp)
  have reverse (d) (w : P → OpModSec) (hw : h4JointModuleFamilyV1 Λ Z d w) :
      h912JoinedEquationV1 Λ U' d (fun p => e p (g p (w p))) (fun p => C' p (w p)) := by
    refine jsEqRight jets ol ou (hj.2 maps d _ hw) ?_
    intro p hp
    have hw' := jsRestrict (op.2 p (sl hp)).1 (dz p hp) (hw.1 p hp)
    exact (laws p (sl hp)).2.2.2.2.2.1 d _ hw'
  intro d w hw
  refine ⟨reverse d w hw,?_,?_⟩
  · intro W' ow wz wd
    refine jsEqRight jets ol ow (jsJointRestrict ow wz hw) ?_
    intro p hp l q hq
    have hw' := jsRestrict (op.2 p (sl hp)).1 (dz p hp) (hw.1 p hp)
    exact (laws p (sl hp)).2.2.2.2.1 d _ hw' l q ⟨wd p hp hq.1,hq.2⟩
  intro m H hH
  have an := target Z oz zst m d H w hH hw
  refine jsEq jets ol ou (reverse (m+d) _ an).2.1 ?_
  intro p hp
  obtain ⟨ee,_,gg,_⟩ := laws p (sl hp)
  have hw' := jsRestrict (op.2 p (sl hp)).1 (dz p hp) (hw.1 p hp)
  have hw'' := jsRestrict (op.2 p (sl hp)).1 (dz p hp) (an.1 p hp)
  have eq := gg.2.2.2.2 m d _ _ (rcFibre hH hp) hw'
  have lhs := gg.2.2.2.1 (m+d) _ hw''
  exact ee.congr (m+d) _ _ lhs (fibre_congr lhs (revEq eq)) eq

end ProjectiveTwistorEinsteinGerms.Cards
end
