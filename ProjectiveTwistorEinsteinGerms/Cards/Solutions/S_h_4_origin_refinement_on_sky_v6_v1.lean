module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_refinement_on_sky_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_refinement_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 3500
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma h3tr_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun pt hpt c hc => by
  refine ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hpt.2.2.2.2

private lemma h3tr_tube_mono {V W : Set H3ModQ} {z θ Z Θ : ℝ}
    (hV : V ⊆ W) (hz : z ≤ Z) (hθ : θ ≤ Θ) : h3Tube V z θ ⊆ h3Tube W Z Θ :=
  fun _ hp => ⟨hp.1, hV hp.2.1, hp.2.2.1.trans_le hz, hp.2.2.2.1.trans_le hθ,
    hp.2.2.2.2.trans_le hθ⟩

private lemma h3tr_axis_mem {V : Set H3ModQ} {q : H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) ∈ h3Tube V z θ :=
  ⟨ht, by simpa [h3BaseQ, show (![q 0,q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, by simpa using hz, by simpa using hθ, by simpa using hθ⟩

private lemma h3tr_step {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ} {μ0 : E} {q0 : H3ModQ}
    (Q : E → H3ModQ → Prop) (P : E → F1PhasePt → Prop)
    (hOΩ : IsOpen Ω) (hOV : IsOpen V) (hμ0 : μ0 ∈ Ω) (hq0 : q0 ∈ V)
    (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hQ : ∀ᶠ x : E × H3ModQ in 𝓝 (μ0,q0), Q x.1 x.2)
    (hP : ∀ᶠ x : E × F1PhasePt in 𝓝 (μ0, (![0,q0 0,q0 1], ![1,0,0])), P x.1 x.2)
    (hc : ∀ μ ∈ Ω, ∀ x ∈ h3Tube V rZ rTh, P μ x → ∀ c : ℂ, c ≠ 0 → P μ (x.1,c • x.2)) :
    ∃ (Ω' : Set E) (ρ : ℝ), IsOpen Ω' ∧ μ0 ∈ Ω' ∧ Ω' ⊆ Ω ∧ 0 < ρ ∧ ρ ≤ rZ ∧ ρ ≤ rTh ∧
      ball q0 ρ ⊆ V ∧ ∀ μ ∈ Ω',
        (∀ q ∈ ball q0 ρ, Q μ q) ∧ (∀ x ∈ h3Tube (ball q0 ρ) ρ ρ, P μ x) := by
  set pt0 : F1PhasePt := (![0, q0 0, q0 1], ![1, 0, 0])
  obtain ⟨δ, hδ_p, hδ_sub⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨ρV, hρV_p, hρV_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((hOΩ.prod hOV).mem_nhds (show (μ0,q0) ∈ Ω ×ˢ V from ⟨hμ0,hq0⟩)) hQ)
  let ρ : ℝ := min (min δ ρV) (min rZ rTh)
  have hρ_p : 0 < ρ := lt_min (lt_min hδ_p hρV_p) (lt_min hrZ hrTh)
  have hρ_δ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_V : ρ ≤ ρV := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_Z : ρ ≤ rZ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ_Th : ρ ≤ rTh := (min_le_right _ _).trans (min_le_right _ _)
  have hmem (μ) (hμ : μ ∈ ball μ0 ρ) (q) (hq : q ∈ ball q0 ρ) :
      (μ,q) ∈ Ω ×ˢ V ∧ Q μ q := by
    apply hρV_sub
    rw [mem_ball, Prod.dist_eq]
    exact (max_lt (mem_ball.mp hμ) (mem_ball.mp hq)).trans_le hρ_V
  have hv : ball q0 ρ ⊆ V := fun q hq => (hmem μ0 (mem_ball_self hρ_p) q hq).1.2
  have hb : ball μ0 ρ ⊆ Ω := fun μ hμ => (hmem μ hμ q0 (mem_ball_self hρ_p)).1.1
  refine ⟨ball μ0 ρ, ρ, isOpen_ball, mem_ball_self hρ_p, hb, hρ_p, hρ_Z, hρ_Th, hv,
    fun μ hμ => ⟨fun q hq => (hmem μ hμ q hq).2, fun pt hpt => ?_⟩⟩
  set pt' : F1PhasePt := (pt.1, (pt.2 0)⁻¹ • pt.2)
  have hpt'_dist : dist pt' pt0 < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simpa [pt', pt0] using hpt.2.2.1.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (0 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
      · have hq := (pi_norm_lt_iff hρ_p).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hpt.2.1) (1 : Fin 2)
        simpa [pt', pt0, h3BaseQ] using hq.trans_le hρ_δ
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_p]
      intro i; fin_cases i
      · simp [pt', pt0, inv_mul_cancel₀ hpt.1, hδ_p]
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.1.trans_le hρ_δ
      · simpa [pt', pt0, div_eq_inv_mul] using hpt.2.2.2.2.trans_le hρ_δ
  have hFpt' : P μ pt' := by
    refine hδ_sub (show (μ, pt') ∈ ball (μ0,pt0) δ from ?_)
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.mp hμ).trans_le hρ_δ) hpt'_dist
  have hpt'_mem : pt' ∈ h3Tube V rZ rTh :=
    h3tr_isConic_h3Tube V rZ rTh pt
      (h3tr_tube_mono hv hρ_Z hρ_Th hpt) (pt.2 0)⁻¹ (inv_ne_zero hpt.1)
  have hpt_eq : pt = (pt'.1, pt.2 0 • pt'.2) :=
    Prod.ext rfl (by simp [pt', smul_smul, mul_inv_cancel₀ hpt.1])
  rw [hpt_eq]
  exact hc μ (hb hμ) pt' hpt'_mem hFpt' (pt.2 0) hpt.1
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

variable {D ι β Λ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  {O : D → IndependentOperatorTuple ι} {H : H3OriginAtlasV6 D ι β Λ}
  {R : ∀ b, H3GeometricRootV4 (O b)} {G : Set (D × MPt)}

private lemma smallWindow {a : H3JointVertexV5 (D × MPt)} {i : ι}
    (h : H3VertexRealizesV5 O i a) {p : D × MPt} {x : H3ModQ}
    (mp : p ∈ a.W) (mx : x ∈ a.V) {W : Set F1PhasePt}
    (ow : IsOpen W) (cw : f1IsConic W)
    (hw : a.f p (![0,x 0,x 1],![1,0,0]) ∈ W) :
    ∃ N ρ, IsOpen N ∧ p ∈ N ∧ N ⊆ a.W ∧ 0 < ρ ∧
      ∀ r, r ≤ ρ → h3Tube (ball x r) r r ⊆ h3Tube a.V a.z a.θ ∧
        ∀ μ ∈ N, MapsTo (a.f μ) (h3Tube (ball x r) r r) W := by
  obtain ⟨N,ρ,onN,m,s,pos,l,t,xs,win⟩ :=
    h3tr_step (fun _ _ => True) (fun b z => a.f b z ∈ W)
      h.pair.base h.angles mp mx h.pos h.slope (Eventually.of_forall fun _ => trivial)
      ((h.pair.analytic _ ⟨mp,h3tr_axis_mem mx h.pos h.slope one_ne_zero⟩).continuousAt.eventually
        (ow.eventually_mem hw))
      (by
        intro b mb y my hy c hc
        rw [h.pair.scales b mb y my c hc]
        exact cw _ hy c hc)
  refine ⟨N,ρ,onN,m,s,pos,?_⟩
  intro r le
  have sub := h3tr_tube_mono (ball_subset_ball le : ball x r ⊆ ball x ρ) le le
  exact ⟨sub.trans (h3tr_tube_mono xs l t),fun b mb y my => (win b mb).2 y (sub my)⟩

private lemma onRestriction {i j : β} {e : Λ} (ei : H.left e = i) (ej : H.right e = j)
    (he : H.edge O R G e) (N : Set (D × MPt)) (V L : Set H3ModQ) (r t : ℝ)
    (onN : IsOpen N) (sub : N ⊆ (H.tile e).W)
    (ov : IsOpen V) (sv : V ⊆ (H.tile e).T)
    (ol : IsOpen L) (sl : L ⊆ (H.tile e).S)
    (pr : 0 < r) (rz : r ≤ (H.tile e).z) (rt : r ≤ (H.tile e).t)
    (pt : 0 < t) (tu : t ≤ (H.tile e).u) (tv : t ≤ (H.tile e).v)
    (mq : ∀ p ∈ N, MapsTo (h3FibreMoveV5 (O p.1) (H.lab i) (H.lab j)) V L)
    (mh : ∀ p ∈ N, MapsTo (fun z => (H.N j).r p
      (f1ContactSymplect ((O p.1).phiY (H.lab i) (H.lab j))
        ((O p.1).cY (H.lab i) (H.lab j)) ((H.N i).f p z))) (h3Tube V r r) (h3Tube L t t)) :
    (∀ p ∈ N, H3OriginSemilinearV6 (H.N i) p (H.N j) p V L r r t t
      (f1ContactSymplect ((O p.1).phiY (H.lab i) (H.lab j)) ((O p.1).cY (H.lab i) (H.lab j)))
      ((O p.1).phiOp (H.lab i) (H.lab j)) ((H.tile e).send p)) ∧
    ∀ d v, h4JointModuleFamilyV1 N L d v →
      h4JointModuleFamilyV1 N V d (fun p => (H.tile e).send p (v p)) := by
  subst i j
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,per,_,_,joint⟩ := he
  refine ⟨?_,joint N onN sub V L r r t t ov sv ol sl pr rz pr rt pt tu pt tv mq mh⟩
  intro p m
  obtain ⟨_,_,_,_,_,_,_,_,pass⟩ := per p (sub m)
  exact (pass V L r r t t ov sv ol sl pr rz pr rt pt tu pt tv (mq p m) (mh p m)).1


theorem S_h_4_origin_refinement_on_sky_v6_v1
    (agree : T_h_4_origin_refinement_v6)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_4_origin_refinement_on_sky_v6 := by
  intro D ι β E _ _ O rt G H B r η t ok live e f g fi fj gj gk i j F A M
    Ω Δ S W S' W' a b U V u v L X Y ol sl ox cx sx oy cy sy mp mul adj R
  have comp := agree u v L X Y ol sl ox cx sx oy cy sy mp
  refine ⟨comp.1,comp.2.1,comp.2.2.1,comp.2.2.2.1,?_⟩
  intro p pe pg pl q qe qY y gy N₀ C₀ J₀ on₀ pn₀ oc₀ qc₀ oj₀ yj₀
  have vv := ok.2.2.2.2.1 i
  have edges := ok.2.2.2.2.2.2.2.2.1
  have coincide := ok.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨K,Z,J,ok',pk,sk,oz,qz,sz,zx,oj,yj,sj,js,law⟩ :=
    coincide e f fi.symm fj.symm p pe q qe C₀ J₀ oc₀ qc₀ oj₀ yj₀
  have H₁ := edges e
  have H₂ := edges f
  have m := (vv.2.2.2.2 (p,q)
    (H₁.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨pe.1,H₁.2.2.2.2.2.1 qe.1⟩))
  obtain ⟨Ni,ri,oi,pi,si,pri,wi⟩ := smallWindow vv.1 m.2.1 m.2.2.1 oy cy qY
  obtain ⟨ρ,pρ,ij⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds yj)
  obtain ⟨σ,pσ,iz⟩ := Metric.mem_nhds_iff.mp (oz.mem_nhds qz)
  let w := min (min (H.tile e).u (H.tile e).v) (min (H.tile f).u (H.tile f).v)
  have pw : 0 < w := lt_min
    (lt_min H₁.2.2.2.2.2.2.2.2.1 H₁.2.2.2.2.2.2.2.2.2.1)
    (lt_min H₂.2.2.2.2.2.2.2.2.1 H₂.2.2.2.2.2.2.2.2.2.1)
  have gy' : h3FibreMoveV5 (O p.1) (H.lab i) (H.lab (H.right f)) q ∈ (H.tile g).X := by
    rw [fj]; exact gy
  obtain ⟨N',r',s,b',h,on',pn',sn',_,_,ps,_,_,ve,vf,_,_,_,_,ds,_,dh,
    seZ,seT,sfZ,sfT,_,_,_,_,_,_,_,_,frame⟩ :=
    (live e f g fi gj gk p pe.1 pe.2 pg q qe.1 qe.2 gy').2
      (min (min ri σ) (min ρ w)) (lt_min (lt_min pri pσ) (lt_min pρ pw))
  let C := ball q s
  let N := N' ∩ Ni ∩ K ∩ N₀ ∩ (Prod.fst ⁻¹' L)
  have onN : IsOpen N := (((on'.inter oi).inter ok').inter on₀).inter
    (ol.preimage continuous_fst)
  have sn : N ⊆ N' := fun _ h => h.1.1.1.1
  have ni : N ⊆ Ni := fun _ h => h.1.1.1.2
  have nk : N ⊆ K := fun _ h => h.1.1.2
  have pr : ∀ μ ∈ N, μ.1 ∈ L := fun _ m => m.2
  have il := wi s (le_min_iff.mp (le_min_iff.mp ds).1).1
  have cZ : C ⊆ Z := (ball_subset_ball (le_min_iff.mp (le_min_iff.mp ds).1).2).trans iz
  have cj : ball y h ⊆ J :=
    (ball_subset_ball (le_min_iff.mp (le_min_iff.mp dh).2).1).trans ij
  have hmw : h ≤ w := (le_min_iff.mp (le_min_iff.mp dh).2).2
  have ins := h3tr_tube_mono cj hmw hmw
  have mov (μ) (m : μ ∈ N) : MapsTo (M μ) C J :=
    fun _ l => cj ((frame μ (sn m)).2.2.1 l)
  have ph (μ) (m : μ ∈ N) : MapsTo (fun z => (H.N j).r μ (F μ.1 ((H.N i).f μ z)))
      (h3Tube C s s) (h3Tube J w w) :=
    fun _ l => ins ((frame μ (sn m)).2.2.2.2.2.1 l)
  have wu : w ≤ (H.tile e).u := (min_le_left _ _).trans (min_le_left _ _)
  have wv : w ≤ (H.tile e).v := (min_le_left _ _).trans (min_le_right _ _)
  have wu' : w ≤ (H.tile f).u := (min_le_right _ _).trans (min_le_left _ _)
  have wv' : w ≤ (H.tile f).v := (min_le_right _ _).trans (min_le_right _ _)
  have sb := nk.trans sk
  obtain ⟨oe,te⟩ := onRestriction (H := H) (e := e) rfl rfl H₁ N C J s w onN
    (sb.trans inter_subset_left) isOpen_ball ve oj (js.trans inter_subset_left)
    ps seZ seT pw wu wv mov ph
  obtain ⟨of',tf⟩ := onRestriction (H := H) (e := f) fi fj H₂ N C J s w onN
    (sb.trans inter_subset_right) isOpen_ball vf oj (js.trans inter_subset_right)
    ps sfZ sfT pw wu' wv' mov ph
  have eq (μ) (m : μ ∈ N) d v (hv : opModIsAnalytic d (h1SymbolCone J) v) :
      opModEqOn (h1SymbolCone C) ((H.tile e).send μ v) ((H.tile f).send μ v) :=
    fun l z hz => (law μ (nk m)).2 d v hv l z ⟨cZ hz.1,hz.2⟩
  have my := fun μ (m : μ ∈ N) => il.2 μ (ni m)
  refine ⟨N,s,J,w,onN,⟨⟨⟨⟨pn',pi⟩,pk⟩,pn₀⟩,pl⟩,fun _ m => m.1.2,
    sb,ps,cZ.trans sz,cZ.trans zx,oj,yj,sj,js,pw,
    fun μ m => ⟨pr μ m,mov μ m,my μ m,oe μ m,of' μ m,eq μ m⟩,?_⟩
  intro d ψ hψ
  have ht := te d ψ hψ
  have hu := tf d ψ hψ
  have eqq := fun μ m => eq μ m d (ψ μ) (hψ.1 μ m)
  have pair := vv.1.pair
  have oi' := pair.second
  have ci' := pair.cone'
  have no := ni.trans si
  have inOld : ∀ μ ∈ N, MapsTo ((H.N i).f μ) (h3Tube C s s) (H.N i).old :=
    fun μ m _ h => (oe μ m).2.2.1 ⟨_,h,rfl⟩
  have maps (μ) (m : μ ∈ N) : MapsTo ((H.N i).f μ) (h3Tube C s s) (Y ∩ (H.N i).old) :=
    fun _ h => ⟨my μ m h,inOld μ m h⟩
  have Rv := comp.2.2.2.2 (H.N i) N C s (H.tile f).send vv.2.1 oi' ci' onN pr no
    isOpen_ball ps il.1 maps d ψ hu
  have prΩ : ∀ m ∈ N, m.1 ∈ Ω := fun _ m => (sl (pr _ m)).1
  have left := actJoint vv.2.1 oi' ci' onN prΩ no isOpen_ball ps il.1
    (fun m mm _ h => (sy (my m mm h)).1) inOld u.adjoint ht
  refine ⟨⟨ht,hu,eqq,eqJets jets onN isOpen_ball ht eqq⟩,?_⟩
  suffices fin : ∀ m ∈ N,
      opModEqOn (h1SymbolCone C) (h4OriginTwistV6 (H.N i) U (H.tile e).send m (ψ m))
        (h3OriginActionV6 (H.N i) m (R m.1)
          (h4OriginTwistV6 (H.N i) V (H.tile f).send m (ψ m))) from
    ⟨left,Rv.2.1,fin,eqJets jets onN isOpen_ball left fin⟩
  intro m hm
  have oy' := oy.inter oi'
  have cy' : f1IsConic (Y ∩ (H.N i).old) := fun x h l e => ⟨cy x h.1 l e,ci' x h.2 l e⟩
  have hu' := tools.1.1 _ _ _ oy' cy'
    (inter_subset_left.trans (sy.trans inter_subset_left))
    (tools.1.2.1 _ _ (u.unit _ (prΩ m hm)))
  have eq' := ((vv.2.1 C s s _ isOpen_ball ps ps il.1 oy' cy' inter_subset_right).1
    m (no hm) (maps m hm)).1 0 d _ _ _ _ hu'.1 hu'.1 (ht.1 m hm) (hu.1 m hm)
      (fun _ _ _ => rfl) (eqq m hm)
  exact fun l x hx => (eq' l x hx).trans (Rv.2.2.1 m hm l x hx)

end ProjectiveTwistorEinsteinGerms.Cards

end
