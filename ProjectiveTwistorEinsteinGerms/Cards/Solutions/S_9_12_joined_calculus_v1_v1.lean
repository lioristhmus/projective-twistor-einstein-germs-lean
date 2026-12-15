module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_joined_calculus_v1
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

private theorem jsComp {X Y Z : Set H3ModQ} {A B : OpModSec → OpModSec}
    (a : h912JoinedMapV1 X Y A) (b : h912JoinedMapV1 Y Z B) :
    h912JoinedMapV1 X Z (A ∘ B) :=
  ⟨fun d v h => a.1 d _ (b.1 d v h),
    fun d v w hv hw e => a.2 d _ _ (b.1 _ v hv) (b.1 _ w hw) (b.2 _ v w hv hw e)⟩

private theorem jsEmpty {Δ : Set E} (h : ¬ Δ.Nonempty)
    {Z : Set H3ModQ} {d : ℤ} {v : E → OpModSec} : h4JointModuleFamilyV1 Δ Z d v :=
  ⟨fun p hp => False.elim (h ⟨p,hp⟩),fun _ z hz => False.elim (h ⟨z.1,hz.1⟩),
    fun _ _ _ hk _ _ => ⟨1,1,zero_le_one,zero_lt_one,fun p hp => False.elim (h ⟨p,hk hp⟩)⟩⟩

set_option maxHeartbeats 1600000 in
/-- Restrict in the new variables only after returning to fixed old
cones. The two middle arrows cancel there, even if their images in
the new variables depend on the parameter. -/
theorem S_9_12_joined_calculus_v1_v1 (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_joined_calculus_v1 := by
  intro E _ _
  constructor
  · intro Ω T R S χ B C K L zs hs z t o hne ot os cont cov inside pz ph pz' pt joint fib
    obtain ⟨p,hp⟩ := hne
    have sr := (cov p hp).trans (inside p hp)
    refine ⟨o,ot,os,cont,cov,?_,fun Δ X Y hΔ sub ox xs => joint Δ X Y hΔ sub ox (xs.trans sr)⟩
    intro p hp X Y ox xs oy yt e
    obtain ⟨f,g,u⟩ := fib p hp X Y ox (xs.trans sr) oy yt
    have b := f (fun q hq => e.subset ⟨q,hq,rfl⟩) zs hs pz le_rfl ph le_rfl
    have c := g e.symm.subset z t pz' le_rfl pt le_rfl
    exact ⟨⟨b.2.2.2.1,b.1⟩,⟨c.2.2.2.1,c.1⟩,u e⟩
  intro Ω Ωi Ωj Ti Si Tj Sj X Y χi χj Bi Ci Bj Cj A Yi Yj F hi hj o si sj ox sx oy sy a
  have oi := jsOpen hi o si ox sx
  have oj := jsOpen hj o sj oy sy
  have fi (p) (hp : p ∈ Ω) :=
    hi.fibre p (si hp) X (Yi p) ox sx (oi.2 p hp).1 inter_subset_left (oi.2 p hp).2.1
  have fj (p) (hp : p ∈ Ω) :=
    hj.fibre p (sj hp) Y (Yj p) oy sy (oj.2 p hp).1 inter_subset_left (oj.2 p hp).2.1
  have eq (p) (hp : p ∈ Ω) (d v) (hv : opModIsAnalytic d (h1SymbolCone Y) v) :
      opModEqOn (h1SymbolCone (Yi p)) (F p (Bj p v)) (Bi p (A p v)) :=
    let j := fj p hp
    let h := j.2.1.1 d _ (j.1.1 d _ hv)
    (fi p hp).1.2 d _ _ ((a.1 p hp).1 d _ h) ((a.1 p hp).1 d _ hv)
      ((a.1 p hp).2 d _ _ h hv (j.2.2.1 d _ hv))
  have push {Δ Z} (oΔ : IsOpen Δ) (sΔ : Δ ⊆ Ω) (oz : IsOpen Z) (sz : ∀ p ∈ Δ, Z ⊆ Yi p)
      (d v) (hv : h4JointModuleFamilyV1 Δ Y d v) :
      h4JointModuleFamilyV1 Δ Z d (fun p => Bi p (A p (v p))) :=
    by
      by_cases ne : Δ.Nonempty
      · obtain ⟨p,hp⟩ := ne
        exact (hi.joint Δ X Z oΔ (sΔ.trans si) ox sx oz ((sz p hp).trans inter_subset_left)).1
          (fun p hp _ hq => (sz p hp hq).2) d _ (a.2 Δ oΔ sΔ d v hv)
      · exact jsEmpty ne
  refine ⟨oi,oj,⟨a,?_,?_⟩,?_,?_⟩
  · intro p hp
    exact ⟨jsComp (fi p hp).1 (jsComp (a.1 p hp) (fj p hp).2.1),eq p hp⟩
  · intro Δ Z od sd oz sz
    constructor
    · intro d v hv
      have h := push od sd oz sz d v hv
      have he (p) (hp : p ∈ Δ) :
          opModEqOn (h1SymbolCone Z) (F p (Bj p (v p))) (Bi p (A p (v p))) :=
        fun l x hx => eq p (sd hp) d _ (hv.1 p hp) l x ⟨sz p hp hx.1,hx.2⟩
      exact jsEq jets od oz (joint_congr od oz h he) he
    · intro W ow sw cov d w hw
      exact push od sd oz sz d _ ((hj.joint Δ Y W od (sd.trans sj) oy sy ow sw).2 cov d w hw)
  · intro R r inv
    have cancel (p) (hp : p ∈ Ω) (d v) (hv : opModIsAnalytic d (h1SymbolCone (Yj p)) v) :
        opModEqOn (h1SymbolCone (Yj p)) (Bj p (R p (Ci p (F p v)))) v := by
      have h := (fj p hp).2.1.1 d v hv
      have t := (a.1 p hp).1 d _ h
      have u := (fi p hp).2.1.1 d _ ((fi p hp).1.1 _ _ t)
      have e := (r.1 p hp).2 d _ _ u t ((fi p hp).2.2.1 d _ t)
      have f := (fj p hp).1.2 d _ _ ((r.1 p hp).1 d _ u) h
        (fun l x hx => (e l x hx).trans (inv p hp d _ h l x hx))
      exact fun l x hx => (f l x hx).trans ((fj p hp).2.2.2 d _ hv l x hx)
    refine ⟨cancel,?_⟩
    intro Δ Z W od sd oz sz _ sw d v hv
    have he (p) (hp : p ∈ Δ) :
        opModEqOn (h1SymbolCone Z) (Bj p (R p (Ci p (F p (v p))))) (v p) :=
      fun l x hx => cancel p (sd hp) d _ (jsRestrict (oj.2 p (sd hp)).1 (sw p hp) (hv.1 _ hp))
        l x ⟨sz p hp hx.1,hx.2⟩
    have hz : h4JointModuleFamilyV1 Δ Z d v := by
      by_cases ne : Δ.Nonempty
      · obtain ⟨p,hp⟩ := ne
        exact jsJointRestrict oz ((sz p hp).trans (sw p hp)) hv
      · exact jsEmpty ne
    exact jsEq jets od oz (joint_congr od oz hz he) he
  · intro Ωl Tl Sl Z χl Bl Cl D Yl G hl sl oz sz b H law
    have ol := jsOpen hl o sl oz sz
    have cancel (p) (hp : p ∈ Ω) (d v) (hv : opModIsAnalytic d (h1SymbolCone Z) v) :
        opModEqOn (h1SymbolCone (Yi p)) (F p (Bj p (D p v))) (Bi p (H p v)) := by
      have h := (b.1 p hp).1 d _ hv
      have t := (a.1 p hp).1 d _ h
      have e := law p hp d _ hv
      have u := fibre_congr t (w := H p v) (fun l x hx => (e l x hx).symm)
      have f := (fi p hp).1.2 d _ _ t u e
      exact fun l x hx => (eq p hp d _ h l x hx).trans (f l x hx)
    constructor
    · intro p hp d v hv
      have fl := hl.fibre p (sl hp) Z (Yl p) oz sz (ol.2 p hp).1 inter_subset_left (ol.2 p hp).2.1
      exact cancel p hp d _ (fl.2.1.1 _ _ hv)
    · intro Δ U W od sd ou su ow sw d v hv
      have ww := jsJointRestrict (ow.inter hl.target) inter_subset_left hv
      have cov : ∀ p ∈ Δ, Z ⊆ χl p '' (W ∩ Tl) := by
        intro p hp
        exact (ol.2 p (sd hp)).2.1.symm.subset.trans
          (image_mono (subset_inter (sw p hp) inter_subset_left))
      have cv := (hl.joint Δ Z (W ∩ Tl) od (sd.trans sl) oz sz (ow.inter hl.target)
        inter_subset_right).2 cov d v ww
      have x := b.2 Δ od sd d _ cv
      have j := push od sd ou su d _ x
      have lhs : h4JointModuleFamilyV1 Δ U d (fun p => F p (G p (v p))) :=
        joint_congr od ou j (fun p hp l u hu => eq p (sd hp) d _ (x.1 p hp) l u ⟨su p hp hu.1,hu.2⟩)
      exact jsEq jets od ou lhs (fun p hp l u hu =>
        cancel p (sd hp) d _ (cv.1 p hp) l u ⟨su p hp hu.1,hu.2⟩)
end
end ProjectiveTwistorEinsteinGerms.Cards
end
