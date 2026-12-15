module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_family_readout_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_tagged_leg_descent_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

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


-- On small incoming cones we can test either a section in the moving
-- coordinates or the image of an old section. The latter only needs the
-- old test domain, which need not be a subset of the chart core.
private def eligibleInput (new old : Set H3ModQ) (forward : OpModSec → OpModSec)
    (v : OpModSec) : Prop :=
  (∃ d, opModIsAnalytic d (h1SymbolCone new) v) ∨
  ∃ d u, opModIsAnalytic d (h1SymbolCone old) u ∧ v = forward u

private theorem smallInput {Ω : Set E} {T S X Y : Set H3ModQ}
    {χ : E → H3ModQ → H3ModQ} {B C : E → OpModSec → OpModSec}
    (chart : h912JoinedChartV1 Ω T S χ B C) {p : E} (hp : p ∈ Ω)
    (ox : IsOpen X) (sub : X ⊆ Y ∩ S)
    (o : IsOpen (h912JoinedDomainV1 T χ X p)) (onto : χ p '' h912JoinedDomainV1 T χ X p = X)
    {v : OpModSec} (hv : eligibleInput (h912JoinedDomainV1 T χ Y p) Y (B p) v) :
    ∃ d, opModIsAnalytic d (h1SymbolCone (h912JoinedDomainV1 T χ X p)) v := by
  rcases hv with ⟨d,hv⟩ | ⟨d,u,hu,rfl⟩
  · exact ⟨d,jsRestrict (Y := h912JoinedDomainV1 T χ Y p) o
      (fun _ h => ⟨h.1,(sub h.2).1⟩) hv⟩
  · have hb := (chart.fibre p hp X _ ox (sub.trans inter_subset_right)
      o inter_subset_left onto).1.1
    exact ⟨d,hb d u (jsRestrict ox (sub.trans inter_subset_left) hu)⟩

-- A local representative is chosen once per point, before choosing an
-- input, degree or height. It suffices to have a neighbourhood in the
-- fibre. The product estimates come from the very same tagged edge.
private theorem glueReadings (jets : T_h_5_finite_analytic_jets_v1)
    {Ω₀ Δ' : Set E} {Tj X₀ Y₀ Z' : Set H3ModQ}
    {Yi : E → Set H3ModQ} {χj : E → H3ModQ → H3ModQ}
    {Bi Bj Cj std : E → OpModSec → OpModSec}
    (ot : IsOpen Tj) (opened : h912JoinedOpenV1 Ω₀ Tj χj Y₀)
    (edge : h912JoinedEdgeV1 Ω₀ X₀ Y₀ Tj Yi (h912JoinedDomainV1 Tj χj Y₀) χj Bi Bj Cj std)
    (od : IsOpen Δ') (sd : Δ' ⊆ Ω₀) (oz : IsOpen Z') (sz : ∀ p ∈ Δ', Z' ⊆ Yi p)
    (record : ∀ p : E, p ∈ Δ' → H3ModQ → (OpModSec → OpModSec) → Prop) :
    let P := E
    let Yj := h912JoinedDomainV1 Tj χj Y₀
    let word := h912JoinedWordV1 Bi std Cj
    (∀ p, ∀ hp : p ∈ Δ', ∀ w ∈ Z', ∃ m, record p hp w m ∧
      ∃ V : Set H3ModQ, IsOpen V ∧ w ∈ V ∧
        ∀ v, eligibleInput (Yj p) Y₀ (Bj p) v →
          opModEqOn (h1SymbolCone V) (m v) (word p v)) →
    ∃ localRead : P → H3ModQ → OpModSec → OpModSec,
      let read := fun p v (a : ℤ) (x : ℂ × ℂ) (t : ℂ) =>
        localRead p ![x.1,x.2] v a x t
      (∀ p, ∀ hp : p ∈ Δ', ∀ w ∈ Z', record p hp w (localRead p w)) ∧
      (∀ p ∈ Δ', ∀ w ∈ Z', ∀ v a t, t ≠ 0 →
        read p v a (w 0,w 1) t = localRead p w v a (w 0,w 1) t) ∧
      (∀ p ∈ Δ', ∀ w ∈ Z', ∃ V, IsOpen V ∧ w ∈ V ∧ V ⊆ Z' ∧
        (∀ d v, opModIsAnalytic d (h1SymbolCone (Yj p)) v →
          opModEqOn (h1SymbolCone V) (read p v) (localRead p w v)) ∧
        ∀ d v, opModIsAnalytic d (h1SymbolCone Y₀) v →
          opModEqOn (h1SymbolCone V) (read p (Bj p v)) (localRead p w (Bj p v))) ∧
      (∀ p ∈ Δ', h912JoinedMapV1 Z' (Yj p) (read p) ∧
        ∀ d v, opModIsAnalytic d (h1SymbolCone (Yj p)) v →
          opModEqOn (h1SymbolCone Z') (read p v) (word p v)) ∧
      (∀ d v, h4JointModuleFamilyV1 Δ' Y₀ d v →
        let input := fun p => Bj p (v p)
        let action := fun p => read p (input p)
        h912JoinedEquationV1 Δ' Z' d action (fun p => word p (input p)) ∧
        h912JoinedEquationV1 Δ' Z' d action (fun p => Bi p (std p (v p)))) ∧
      ∀ W, IsOpen W → (∀ p ∈ Δ', Yj p ⊆ W) →
        ∀ d v, h4JointModuleFamilyV1 Δ' W d v →
          h912JoinedEquationV1 Δ' Z' d (fun p => read p (v p)) (fun p => word p (v p)) := by
  classical
  intro P Yj word existsAt
  let localRead := fun p w =>
    if h : p ∈ Δ' ∧ w ∈ Z' then (existsAt p h.1 w h.2).choose else id
  have atPoint (p) (hp : p ∈ Δ') (w) (hw : w ∈ Z') :
      record p hp w (localRead p w) ∧ ∃ V : Set H3ModQ, IsOpen V ∧ w ∈ V ∧
        ∀ v, eligibleInput (Yj p) Y₀ (Bj p) v →
          opModEqOn (h1SymbolCone V) (localRead p w v) (word p v) := by
    dsimp only [localRead]
    rw [dite_eq_left (And.intro hp hw)]
    exact (existsAt p hp w hw).choose_spec
  refine ⟨localRead,?_⟩
  intro read
  have globalEq (p) (hp : p ∈ Δ') (v) (hv : eligibleInput (Yj p) Y₀ (Bj p) v) :
      opModEqOn (h1SymbolCone Z') (read p v) (word p v) := by
    intro a x hx
    obtain ⟨V,_,mem,he⟩ := (atPoint p hp _ hx.1).2
    exact he v hv a x ⟨mem,hx.2⟩
  have newEq (p) (hp : p ∈ Δ') (d v) (hv : opModIsAnalytic d (h1SymbolCone (Yj p)) v) :=
    globalEq p hp v (Or.inl ⟨d,hv⟩)
  have families := edge.2.2 Δ' Z' od sd oz sz
  refine ⟨fun p hp w hw => (atPoint p hp w hw).1,?_,?_,?_,?_,?_⟩
  · intro p _ w _ v a t _
    dsimp only [read]
    rw [vec_eta]
  · intro p hp w hw
    obtain ⟨V,ov,mem,e⟩ := (atPoint p hp w hw).2
    have agree (v) (hv : eligibleInput (Yj p) Y₀ (Bj p) v) :
        opModEqOn (h1SymbolCone (Z' ∩ V)) (read p v) (localRead p w v) :=
      fun a x hx => (globalEq p hp v hv a x ⟨hx.1.1,hx.2⟩).trans
        (e v hv a x ⟨hx.1.2,hx.2⟩).symm
    exact ⟨Z' ∩ V,oz.inter ov,⟨hw,mem⟩,inter_subset_left,
      fun d v hv => agree v (Or.inl ⟨d,hv⟩),
      fun d v hv => agree _ (Or.inr ⟨d,v,hv,rfl⟩)⟩
  · intro p hp
    have map := (edge.2.1 p (sd hp)).1
    refine ⟨⟨fun d v hv => fibre_congr (jsRestrict oz (sz p hp) (map.1 d v hv))
      (newEq p hp d v hv),?_⟩,newEq p hp⟩
    intro d v u hv hu e a x hx
    exact (newEq p hp d v hv a x hx).trans
      ((map.2 d v u hv hu e a x ⟨sz p hp hx.1,hx.2⟩).trans (newEq p hp d u hu a x hx).symm)
  · intro d v hv input action
    have rep := families.1 d v hv
    have eq (p) (hp : p ∈ Δ') :
        opModEqOn (h1SymbolCone Z') (action p) (word p (input p)) :=
      globalEq p hp _ (Or.inr ⟨d,v p,hv.1 p hp,rfl⟩)
    have ha := joint_congr od oz rep.2.1 eq
    exact ⟨jsEq jets od oz ha eq,jsEq jets od oz ha
      (fun p hp a x hx => (eq p hp a x hx).trans (rep.1 p hp a x hx))⟩
  · intro W ow sw d v hv
    have cover (p) (hp : p ∈ Δ') : Y₀ ⊆ χj p '' (W ∩ Tj) :=
      (opened.2 p (sd hp)).2.1.symm.subset.trans
        (image_mono (subset_inter (sw p hp) inter_subset_left))
    have joint := families.2 (W ∩ Tj) (ow.inter ot) inter_subset_right cover d v
      (jsJointRestrict (ow.inter ot) inter_subset_left hv)
    have eq (p) (hp : p ∈ Δ') :=
      newEq p hp d (v p) (jsRestrict (opened.2 p (sd hp)).1 (sw p hp) (hv.1 p hp))
    exact jsEq jets od oz (joint_congr od oz joint eq) eq

end

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 8000 in
/-- Specialize the tagged descent to the given leg at each parameter
and the specified angle. Read the corrected target action through the
resulting inverse on the fibre, then glue its coefficients over the
fixed product, without differentiating either choice. -/
theorem S_9_12_family_readout_v1_projective_v1_v1 (tagged : T_9_12_tagged_leg_descent_v1_projective_v1)
    (jets : T_h_5_finite_analytic_jets_v1) : T_9_12_family_readout_v1_projective_v1 := by
  intro k ι V E U C α γ _ _ _ _ _ _ _ a₁ Tin Rrad D₀' Λ O sites F B₀ P Q z Lam
    δ β _ Out h g₀ root R₀ leg legs Tag label s r B M ch Ω Tg Sg χ f g Δ D₀ D₁ D₂ D₃ G H₀ A K₀'
    idx old ray valid joined edges tr std word dom i j k' Ω₀ X₀ Y₀ ox oy opened edge
    Δ' Z' od sub oz sz angles record
  refine glueReadings jets (joined j).target opened edge od (sub.trans inter_subset_right)
    oz sz record ?_
  intro p hp w hw
  let b₀ : ↥B₀ := ⟨p,(sub hp).1⟩
  let q := χ i p w
  let θ := old p i q
  obtain ⟨hq,r',hr',hr,u,hu⟩ := angles p hp w hw
  have l := legs b₀
  have data := tagged F p (h := h b₀) (g₀ := g₀ b₀) (root := root b₀) (R₀ := R₀ b₀)
    (leg b₀) l.1 l.2.1 l.2.2.1 l.2.2.2
  obtain ⟨ht,hf,n,R,S,outer,mid,W,Z,P₁,P₂,UR,US,TR,TS,roundtrip⟩ := data
  have norms := roundtrip.2.2.2.2.2
  obtain ⟨a₀,c₀,x,y,sky⟩ := norms.2.2 θ
  have reps := sky.2.2.2.2
  have tags := reps.2.2 label ch Ω Tg Sg χ f g Δ D₀ D₁ D₂ D₃ G H₀ A K₀' joined edges
  have input := inter_mem (oy.mem_nhds hr') ((joined j).source.mem_nhds hr.2.2.2.2.1)
  obtain ⟨T,N,X,X',H,K,Xi,Ki,Rv,out⟩ :=
    tags.2 i j k' q r' u hq hr hu X₀ (ox.mem_nhds (sz p hp hw).2)
      _ input univ univ_mem univ univ_mem
  let L := (leg b₀).symm
  let a := outer a₀
  let c := mid c₀
  let I := L.tgtObj
  let b := L.cTo.affHom.base 0
  let A₀ := L.srcRef a
  let D := f1ZProd 0 0 (L.cTo.kOp a c (f1ZProd 0 0 ((Q p).COp A₀ (idx i) (idx j))
    (f1ZAdjoint 0 ((Q p).COp A₀ A₀ (idx j))))) (L.cTo.TOp a a c c)
  let Fm := L.cTo.FMod a c ∘ (Q p).tauMod 0 A₀ (idx j)
  let fromStd := Fm ∘ (ch j).isoInv (z p) ∘ g j p
  let actual := fun v => I.modAct b c D (I.tauMod b c c (fromStd v))
  let toStd := f i p ∘ (ch i).iso (z p) ∘ Rv
  obtain ⟨oX,sX,oX',sX',oH,_,oK,_,oXi,sXi,oKi,sKi,qXi,rX',xH,yKi,oYi,ontoI,oYj,ontoJ⟩ := out.1
  have mem : w ∈ dom i Xi p := ⟨(sz p hp hw).1,qXi⟩
  have units := out.2.2.2
  have ops := units.2.2.2.2
  have maps := ops.2.2.2.2.2
  have eq := maps.2.2.2.2.2.1
  refine ⟨toStd ∘ actual,?_,dom i Xi p,oYi,mem,?_⟩
  · refine ⟨r',hr',u,hq,hr,hu,ht,hf,n,R,S,outer,mid,W,Z,P₁,P₂,UR,US,TR,TS,?_⟩
    intro cR cS
    refine ⟨roundtrip.1,roundtrip.2.1,roundtrip.2.2.1,roundtrip.2.2.2.1,
      roundtrip.2.2.2.2.1,norms.1,norms.2.1,a₀,c₀,x,y,?_⟩
    intro a' l' J I' A' C₀ b'
    refine ⟨sky.1,sky.2.1,sky.2.2.1,sky.2.2.2.1,reps.1,reps.2.1,?_⟩
    intro reading correction KOp Fm' fromStd'
    refine ⟨tags.1 i q hq,tags.1 j r' hr,tags.1 k' u hu,?_⟩
    intro φ' C' act
    refine ⟨T,N,X,X',H,K,Xi,Ki,Rv,?_⟩
    intro Yi Yj toStd' actual'
    exact ⟨mem,rfl,⟨oX,sX,oX',sX',oH,oK,oXi,sXi,oKi,sKi,qXi,rX',xH,yKi,oYi,ontoI,oYj,ontoJ⟩,
      out.2.1,out.2.2.1,units.1,units.2.1,units.2.2.1,units.2.2.2.1,
      ops.1,ops.2.1,ops.2.2.1,ops.2.2.2.1,ops.2.2.2.2.1,
      maps.1,maps.2.1,maps.2.2.1,maps.2.2.2.1,maps.2.2.2.2.1,eq⟩
  · intro v hv
    obtain ⟨d,hd⟩ := smallInput (joined j) hr.2.2.2.1 oX' sX' oYj ontoJ hv
    exact (eq d v hd).2.2

end ProjectiveTwistorEinsteinGerms.Cards
end
