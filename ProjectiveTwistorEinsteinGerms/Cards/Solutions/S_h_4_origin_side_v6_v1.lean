module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_side_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_change_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma conePt {V : Set H3ModQ} {q : H3ModQ} {t : ℂ} (hq : q ∈ V) (ht : t ≠ 0) :
    ((q 0,q 1),t) ∈ h1SymbolCone V := ⟨by simpa only [vec_eta] using hq,ht⟩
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

private lemma actJoint {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {i : H3JointVertexV5 (D × MPt)} {V : Set H3ModQ} {r : ℝ}
    {W : Set F1PhasePt} {Ω : Set D} {N : Set (D × MPt)}
    (h : H3OriginActionLawsV6 i) (oj : IsOpen i.old) (cj : f1IsConic i.old)
    (oN : IsOpen N) (proj : ∀ p ∈ N, p.1 ∈ Ω)
    (hi : N ⊆ i.W) (ov : IsOpen V) (pr : 0 < r)
    (sv : h3Tube V r r ⊆ h3Tube i.V i.z i.θ)
    (m : ∀ p ∈ N, MapsTo (i.f p) (h3Tube V r r) W)
    (inc : ∀ p ∈ N, MapsTo (i.f p) (h3Tube V r r) i.old)
    {P : D → F1ZSym} (hp : f4FamilyIsAnalytic 0 Ω W P)
    {d : ℤ} {v : D × MPt → OpModSec} (hv : h4JointModuleFamilyV1 N V d v) :
    h4JointModuleFamilyV1 N V d (fun p => h3OriginActionV6 i p (P p.1) (v p)) := by
  have ox : IsOpen (W ∩ i.old) := hp.1.2.1.inter oj
  have cx : f1IsConic (W ∩ i.old) :=
    fun x hx c hc => ⟨hp.1.2.2.1 x hx.1 c hc,cj x hx.2 c hc⟩
  have hP : h2FamilyIsAnalytic 0 N (W ∩ i.old) (fun p => P p.1) := by
    refine ⟨⟨oN,ox,cx,fun p hpn n hn q hq => hp.1.2.2.2.1 p.1 (proj p hpn) n hn q hq.1,
      fun l => ⟨?_,fun p hpn q hq => (hp.1.2.2.2.2 l).2 _ (proj p hpn) _ hq.1⟩⟩,?_⟩
    · intro x hx
      let J := fun x : (D × MPt) × F1PhasePt => (x.1.1,x.2)
      have hj : AnalyticAt ℂ J x := (analyticAt_fst.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
      exact ((hp.1.2.2.2.2 l).1 (J x) ⟨proj _ hx.1,hx.2.1⟩).comp hj
    intro K M ck sk cm sm
    obtain ⟨c,a,pc,pa,bd⟩ := hp.2 (Prod.fst '' K) M (ck.image continuous_fst)
      (by rintro _ ⟨p,hp,rfl⟩; exact proj p (sk hp)) cm (sm.trans inter_subset_left)
    exact ⟨c,a,pc,pa,fun p q => bd _ ⟨p,q,rfl⟩⟩
  have maps (p : D × MPt) (q : p ∈ N) : MapsTo (i.f p) (h3Tube V r r) (W ∩ i.old) :=
    fun _ x => ⟨m p q x,inc p q x⟩
  simpa only [zero_add] using
    ((h V r r (W ∩ i.old) ov pr pr sv ox cx inter_subset_right).2
      N oN hi maps 0 d _ _ hP hv).2.1

theorem S_h_4_origin_side_v6_v1
    (change_ : T_h_4_origin_change_v6)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_4_origin_side_v6 := by
  intro D _ _ i j N V L r t Ω W I f A a U T ia jb g oi ci oj cj oN proj si sj ov pr tv ol pt tl mi mj old move
  let Z := fun p => i.f p '' h3Tube V r r
  let S := fun p => j.f p '' h3Tube L t t
  have ziW (p) (hp : p ∈ N) : Z p ⊆ W := image_subset_iff.mpr (mi p hp)
  have siI (p) (hp : p ∈ N) : S p ⊆ I := image_subset_iff.mpr (mj p hp)
  have iaX : ∀ p ∈ N, MapsTo (i.f p) (h3Tube V r r) i.old :=
    fun p hp x hx => (old p hp).2.2.1 ⟨x,hx,rfl⟩
  have jbX : ∀ p ∈ N, MapsTo (j.f p) (h3Tube L t t) j.old :=
    fun p hp x hx => (old p hp).2.2.2.2.2.1 ⟨x,hx,rfl⟩
  let cv := fun p (hp : p ∈ N) => change_ i j p V L r r t t (Z p) (S p) (U p.1)
    ia jb (si hp) (sj hp) ov pr pr tv ol pt pt tl
    (old p hp).1 (old p hp).2.1 (old p hp).2.2.1 (fun x hx => ⟨x,hx,rfl⟩)
    (old p hp).2.2.2.1 (old p hp).2.2.2.2.1 (old p hp).2.2.2.2.2.1 (fun x hx => ⟨x,hx,rfl⟩)
    (tools.1.1 _ _ _ (old p hp).1 (old p hp).2.1 (ziW p hp) (g.unit p.1 (proj _ hp)))
  have bmap (p) (hp : p ∈ N) := g.new.sheaf p.1 (proj p hp) (S p) (Z p)
    (old p hp).2.2.2.1 (old p hp).2.2.2.2.1 (siI p hp) (old p hp).1 (old p hp).2.1
    (ziW p hp) (old p hp).2.2.2.2.2.2.1
  have result (p) (hp : p ∈ N) := (cv p hp).2 (A p.1) (a p.1) (T p)
    (fun m B hB => ⟨((bmap p hp).2.2.2.2.1 m B hB).1,
      ((old p hp).2.2.2.2.2.2.2.1.2.2.2.2.1 m B hB).1,
      g.gauge.sections p.1 (proj p hp) (S p) (Z p) (old p hp).2.2.2.1
        (old p hp).2.2.2.2.1 (siI p hp) (old p hp).1 (old p hp).2.1 (ziW p hp)
        (old p hp).2.2.2.2.2.2.1 m B hB⟩)
    (old p hp).2.2.2.2.2.2.2.2
  have ajT (d : ℤ) (v : D × MPt → OpModSec) (hv : h4JointModuleFamilyV1 N L d v) :=
    actJoint ia oi ci oN proj si ov pr tv mi iaX g.adjoint (move d v hv)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p m
    have z := old p m
    exact ⟨z,⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,
      z.2.2.2.2.2.2.1,bmap p m,(result p m).1⟩,(cv p m).1,(result p m).2.1,
      (result p m).2.2.1⟩
  · intro d v hv
    have eq := fun p (hp : p ∈ N) => ((result p hp).2.1 d (v p) (hv.1 p hp)).1
    exact ⟨ajT d v hv,move d v hv,actJoint ia oi ci oN proj si ov pr tv mi iaX g.joint
      (ajT d v hv),eq,eqJets jets oN ov (move d v hv) eq⟩
  intro V₂ R K C mul adj act actJ τ H hc
  have tri (p) (m : p ∈ N) (d : ℤ) (v w : OpModSec)
      (hv : opModIsAnalytic d (h1SymbolCone L) v)
      (hw : opModIsAnalytic d (h1SymbolCone V) w)
      (oc : opModEqOn (h1SymbolCone V) (T p v) (act p (K p.1) w)) :
      opModEqOn (h1SymbolCone V) (τ p (actJ p (adj (V₂ p.1)) v))
        (act p (C p.1) (act p (adj (R p.1)) w)) := by
    obtain ⟨hV,hR,hK,hC,hA,he⟩ := H p.1 (proj _ m)
    have vz := tools.1.1 _ _ _ (old p m).2.2.2.1 (old p m).2.2.2.2.1 (siI p m) hV
    have res := fun x (hx : g5IsNormalizedUnitary W x) =>
      tools.1.1 _ _ _ (old p m).1 (old p m).2.1 (ziW p m) hx
    have rz := res _ hR
    exact ((result p m).2.2.2 (V₂ p.1) (V₂ p.1) (R p.1) (R p.1) (K p.1) (C p.1)
      vz vz (fun _ _ _ => rfl) rz rz (fun _ _ _ => rfl) (res _ hK).1 (res _ hC) (res _ hA)
      (fun l x hx => he l x (ziW p m hx)) d v w hv hw oc).2.2.2.2.2.2.2
  refine ⟨tri,?_⟩
  intro d v w hv hw oc hV hR
  have left := ajT _ _ (actJoint jb oj cj oN proj sj ol pt tl mj jbX hV hv)
  have right := actJoint ia oi ci oN proj si ov pr tv mi iaX hc
    (actJoint ia oi ci oN proj si ov pr tv mi iaX hR hw)
  have eq := fun p (m : p ∈ N) => tri p m d (v p) (w p) (hv.1 p m) (hw.1 p m) (oc p m)
  exact ⟨left,right,eq,eqJets jets oN ov left eq⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
