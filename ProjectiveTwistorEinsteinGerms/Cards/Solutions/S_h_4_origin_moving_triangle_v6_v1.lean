module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_moving_triangle_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_side_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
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

/-- Recover the axis with height one in the second chart, although
the marked point of the transition may have any nonzero height. -/
private lemma axisB {i j : β} {e : Λ} (ei : H.left e = i) (ej : H.right e = j)
    (vv : ∀ d, H3VertexRealizesV5 O (H.lab d) (H.N d) ∧ H3OriginActionLawsV6 (H.N d))
    (he : H.edge O R G e) (hl : H.liveEdge O e)
    {p : D × MPt} (mp : p ∈ (H.tile e).W)
    {q : H3ModQ} (mq : q ∈ (H.tile e).X) {I : Set F1PhasePt} (ci : f1IsConic I)
    (mi : f1ContactSymplect ((O p.1).phiY (H.lab i) (H.lab j))
      ((O p.1).cY (H.lab i) (H.lab j)) ((H.N i).f p (![0,q 0,q 1],![1,0,0])) ∈ I) :
    let y := h3FibreMoveV5 (O p.1) (H.lab i) (H.lab j) q
    p ∈ (H.N i).W ∧ q ∈ (H.N i).V ∧
    p ∈ (H.N j).W ∧ y ∈ (H.N j).V ∧
    (H.N j).f p (![0,y 0,y 1],![1,0,0]) ∈ I := by
  subst i j
  intro y
  obtain ⟨_,_,_,_,_,st,pz,pt,pu,pv,_,_,_,_,_,_,onE,_⟩ := he
  obtain ⟨pa,pb,_,_,ms,_⟩ := onE p mp
  have aa := h3tr_axis_mem (st mq) pz pt one_ne_zero
  have ab := hl.2.1 (h3tr_axis_mem (ms mq) pu pv one_ne_zero)
  have my : y ∈ (H.N (H.right e)).V := by
    simpa [h3BaseQ,vec_eta,y] using ab.2.1
  have mx : q ∈ (H.N (H.left e)).V := by
    simpa [h3BaseQ,vec_eta] using (hl.1 aa).2.1
  refine ⟨pa,mx,pb,my,?_⟩
  obtain ⟨eq,ht⟩ := hl.2.2 p mp
  obtain ⟨l,nl,hit⟩ := ht q (st mq)
  have heq := (eq _ aa).2.trans (congrArg ((H.N (H.right e)).f p) (hit 1 one_ne_zero))
  rw [mul_one] at heq
  have mi' : (H.N (H.right e)).f p (![0,y 0,y 1],![l,0,0]) ∈ I :=
    mem_of_eq_of_mem heq.symm mi
  have ht₁ := (vv (H.right e)).1.pair.scales p pb _ ab l nl
  have hl₁ : l • (![1,0,0] : Fin 3 → ℂ) = ![l,0,0] :=
    funext fun a => by fin_cases a <;> simp
  dsimp only at ht₁
  rw [hl₁] at ht₁
  rw [ht₁] at mi'
  have ans := ci _ mi' _ (inv_ne_zero nl)
  simpa only [inv_smul_smul₀ nl, Prod.mk.eta] using ans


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

theorem S_h_4_origin_moving_triangle_v6_v1
    (side : T_h_4_origin_side_v6)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_4_origin_moving_triangle_v6 := by
  intro D ι β E _ _ O R G H vv ed le live e f g fi gj gk i j k M F A
    p pe pf pg q qe qf y w z yg Ω W I L a b c U V R' Ct po zw zi zl tr
  have ax := axisB fi rfl vv (ed f) (le f) pf qf tr.ij.old.srcConic zi
  have az := axisB rfl rfl vv (ed e) (le e) pe qe tr.ik.old.srcConic zl
  obtain ⟨Ni,ri,oi,pi,si,pri,wi⟩ :=
    smallWindow (vv i).1 ax.1 ax.2.1 tr.ij.old.tgtOpen tr.ij.old.tgtConic zw
  obtain ⟨Nj,rj,oj,pj,sj,prj,wj⟩ :=
    smallWindow (vv j).1 ax.2.2.1 ax.2.2.2.1 tr.ij.old.srcOpen tr.ij.old.srcConic ax.2.2.2.2
  obtain ⟨Nk,rk,ok,pk,sk,prk,wk⟩ :=
    smallWindow (vv k).1 az.2.2.1 az.2.2.2.1 tr.ik.old.srcOpen tr.ik.old.srcConic az.2.2.2.2
  have tri := live e f g fi gj gk p pe pf pg q qe qf yg
  refine ⟨tri.1,?_⟩
  intro δ pd
  obtain ⟨N₀,r,s,t,u,on₀,pn₀,sn₀,pr,rs,ps,pt,pu,ve,vf,tg,ue,tf,ug,ds,dt,du,
    seZ,seT,sfZ,sfT,tgZ,tgT,tfU,tfV,ueU,ueV,ugU,ugV,frame⟩ :=
    tri.2 (min (min ri rj) (min rk δ)) (lt_min (lt_min pri prj) (lt_min prk pd))
  let N := N₀ ∩ Ni ∩ Nj ∩ Nk ∩ (Prod.fst ⁻¹' Ω)
  have oN : IsOpen N :=
    (((on₀.inter oi).inter oj).inter ok).inter (tr.ij.old.paramOpen.preimage continuous_fst)
  have pn : p ∈ N := ⟨⟨⟨⟨pn₀,pi⟩,pj⟩,pk⟩,po⟩
  have sn : N ⊆ N₀ := fun _ m => m.1.1.1.1
  have ni : N ⊆ Ni := fun _ m => m.1.1.1.2
  have nj : N ⊆ Nj := fun _ m => m.1.1.2
  have nk : N ⊆ Nk := fun _ m => m.1.2
  have proj : ∀ m ∈ N, m.1 ∈ Ω := fun _ m => m.2
  let X := ball q r
  let Y := ball y t
  let Z := ball w u
  have il := wi r (rs.trans (le_min_iff.mp (le_min_iff.mp ds).1).1)
  have jl := wj t (le_min_iff.mp (le_min_iff.mp dt).1).2
  have kl := wk u (le_min_iff.mp (le_min_iff.mp du).2).1
  have mi := fun m (mm : m ∈ N) => il.2 m (ni mm)
  have mj := fun m (mm : m ∈ N) => jl.2 m (nj mm)
  have mk' := fun m (mm : m ∈ N) => kl.2 m (nk mm)
  have ff := fun m (mm : m ∈ N) => frame m (sn mm)
  have rv : X ⊆ ball q s := ball_subset_ball rs
  have rr := h3tr_tube_mono rv rs rs
  have mapsA : ∀ m ∈ N, MapsTo (M i j m) X Y := fun m mm _ h => (ff m mm).1 (rv h)
  have mapsB : ∀ m ∈ N, MapsTo (M j k m) Y Z := fun m mm => (ff m mm).2.1
  have mapsC : ∀ m ∈ N, MapsTo (M i k m) X Z := fun m mm _ h => (ff m mm).2.2.1 (rv h)

  obtain ⟨oldA,famA⟩ := onRestriction fi rfl (ed f) N X Y r t oN
    (fun _ h => (sn₀ (sn h)).1.2) isOpen_ball (rv.trans vf) isOpen_ball tf
    pr (rs.trans sfZ) (rs.trans sfT) pt tfU tfV mapsA
    (fun m mm _ h => (ff m mm).2.2.2.1 (rr h))
  obtain ⟨oldB,famB⟩ := onRestriction gj gk (ed g) N Y Z t u oN
    (fun _ h => (sn₀ (sn h)).2) isOpen_ball tg isOpen_ball ug
    pt tgZ tgT pu ugU ugV mapsB (fun m mm => (ff m mm).2.2.2.2.1)
  obtain ⟨oldC,famC⟩ := onRestriction rfl rfl (ed e) N X Z r u oN
    (fun _ h => (sn₀ (sn h)).1.1) isOpen_ball (rv.trans ve) isOpen_ball ue
    pr (rs.trans seZ) (rs.trans seT) pu ueU ueV mapsC
    (fun m mm _ h => (ff m mm).2.2.2.2.2.1 (rr h))
  have ip := (vv i).1.pair
  have jp := (vv j).1.pair
  have kp := (vv k).1.pair
  have sij := side (H.N i) (H.N j) N X Y r t Ω W I (F i j) (A i j) a U
    (H.tile f).send (vv i).2 (vv j).2 tr.ij ip.second ip.cone' jp.second jp.cone'
    oN proj (ni.trans si) (nj.trans sj) isOpen_ball pr il.1 isOpen_ball pt jl.1 mi mj oldA famA
  have sjk := side (H.N j) (H.N k) N Y Z t u Ω I L (F j k) (A j k) b V
    (H.tile g).send (vv j).2 (vv k).2 tr.jk jp.second jp.cone' kp.second kp.cone'
    oN proj (nj.trans sj) (nk.trans sk) isOpen_ball pt jl.1 isOpen_ball pu kl.1 mj mk' oldB famB
  have sik := side (H.N i) (H.N k) N X Z r u Ω W L (F i k) (A i k) c R'
    (H.tile e).send (vv i).2 (vv k).2 tr.ik ip.second ip.cone' kp.second kp.cone'
    oN proj (ni.trans si) (nk.trans sk) isOpen_ball pr il.1 isOpen_ball pu kl.1 mi mk' oldC famC
  let K := fun m => (O m).COp (H.lab i) (H.lab j) (H.lab k)
  have compare := sij.2 V R' K Ct (fun m h => ⟨tr.jk.unit m h,tr.ik.unit m h,
    (tr.units m h).1,(tr.units m h).2.1,(tr.units m h).2.2,tr.descent.1 m h⟩) tr.new
  refine ⟨N,r,t,u,oN,pn,sn.trans sn₀,pr,pt,pu,
    rs.trans (le_min_iff.mp (le_min_iff.mp ds).2).2,
    (le_min_iff.mp (le_min_iff.mp dt).2).2,(le_min_iff.mp (le_min_iff.mp du).2).2,
    fun m h => ⟨proj m h,mi m h,mj m h,mk' m h,mapsA m h,mapsB m h,mapsC m h⟩,
    sij.1,sjk.1,sik.1,?_,?_⟩
  · intro m mm d v hv
    have eq := (ff m mm).2.2.2.2.2.2.2.2 d v hv
    have hb := (oldB m mm).2.2.2.2.2.2.2.2
    have hc := (oldC m mm).2.2.2.2.2.2.2.2
    exact ⟨eq,compare.1 m mm d _ _ (hb.2.2.2.1 d v hv) (hc.2.2.2.1 d v hv) eq⟩
  intro d v hv
  have eq := fun m (mm : m ∈ N) => (ff m mm).2.2.2.2.2.2.2.2 d (v m) (hv.1 m mm)
  have hb := famB d v hv
  have hc := famC d v hv
  have iaX : ∀ m ∈ N, MapsTo ((H.N i).f m) (h3Tube X r r) (H.N i).old :=
    fun m mm x hx => (vv i).1.maps m (si (ni mm)) (il.1 hx)
  exact ⟨⟨famA d _ hb,actJoint (vv i).2 ip.second ip.cone' oN proj (ni.trans si)
    isOpen_ball pr il.1 mi iaX tr.old hc,eq,eqJets jets oN isOpen_ball (famA d _ hb) eq⟩,
    compare.2 d _ _ hb hc eq tr.jk.adjoint tr.ik.adjoint⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
