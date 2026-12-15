module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_joint_mixed_transition_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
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

private lemma restrictJoint {Δ : Set E} {L V : Set H3ModQ} {d : ℤ}
    {u : E → OpModSec} (h : h4JointModuleFamilyV1 Δ V d u)
    (ol : IsOpen L) (sl : L ⊆ V) : h4JointModuleFamilyV1 Δ L d u := by
  have sub : h3ConeDom L ⊆ h3ConeDom V := fun _ h => ⟨sl h.1,h.2⟩
  refine ⟨?_,fun r => (h.2.1 r).mono (Set.prod_mono Subset.rfl sub),
    fun K W cK sK cW sW => h.2.2 K W cK sK cW (sW.trans sub)⟩
  intro a ma
  have u := h.1 a ma
  have c : h1SymbolCone L ⊆ h1SymbolCone V := fun _ h => ⟨sl h.1,h.2⟩
  have t : opModToH3Set (h1SymbolCone L) ⊆ opModToH3Set (h1SymbolCone V) := fun _ h => c h
  have eq : opModToH3Set (h1SymbolCone L) = h3ConeDom L := by
    ext z
    change ((![z.1 0,z.1 1] : H3ModQ) ∈ L ∧ z.2 ≠ 0) ↔ (z.1 ∈ L ∧ z.2 ≠ 0)
    rw [vec_eta]
  have ho : IsOpen (opModToH3Set (h1SymbolCone L)) := by
    rw [eq]
    exact (ol.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  exact ⟨fun k hk pt hp => u.1 k hk pt (c hp),ho,
    fun qt hqt b hb => ⟨hqt.1,mul_ne_zero hb hqt.2⟩,fun qt hqt => hqt.2,
    fun r => ⟨(u.2.2.2.2.1 r).1.mono t,fun qt hqt b hb => (u.2.2.2.2.1 r).2 qt (t hqt) b hb⟩,
    fun K hK sk => u.2.2.2.2.2 K hK (sk.trans t)⟩

private lemma openAngularImage {g u : H3ModQ → H3ModQ} {R V U : Set H3ModQ}
    (a : ContinuousOn u R) (b : IsOpen (g '' U)) (c : g '' U ⊆ R)
    (d : ∀ q ∈ U, u (g q) = q) (e : IsOpen V) (f : V ⊆ U) : IsOpen (g '' V) := by
  have eq : g '' V = (g '' U) ∩ u ⁻¹' V := by
    ext z
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨mem_image_of_mem g (f hq),show u (g q) ∈ V by rwa [d q (f hq)]⟩
    · rintro ⟨⟨q,hq,rfl⟩,mg⟩
      exact mem_image_of_mem g (show q ∈ V from d q hq ▸ (show u (g q) ∈ V from mg))
  rw [eq]
  exact (a.mono c).isOpen_inter_preimage b e

theorem S_h_4_joint_mixed_transition_v6_v1
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_h_4_joint_mixed_transition_v6 := by
  intro D ι κ β E _ _ _ O Z f h p l m Δ P M N S U hl hm sq A R G B s η t
    val live j e il im al am aj μ mμ dμ pe q ql y qe ym yj pq X K Y xO xm sx kO kl yO yq
  let i := A.left e
  let a := A.right e
  have my : y = h3FibreMoveV5 (O μ.1) (A.lab i) (A.lab a) q := by
    dsimp only [y,i,a]
    rw [il,im]
  obtain ⟨_,_,tp,_,vv,_,_,together,ed,_⟩ := val
  obtain ⟨g,bg,eg,ng⟩ := together j j _ yj y yj
    ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have yg := ng (Metric.mem_closedBall_self tp.le)
  have yge := yg.2
  rw [my] at yge
  have tri := (live e e g rfl (bg.trans aj.symm) (eg.trans aj.symm)
    μ pe pe yg.1 q qe qe yge).2
  obtain ⟨_,_,_,_,_,_,gi,_,_,_,_,gu,_⟩ := sq
  obtain ⟨la,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,lo,_,_,lr,_,_,_,lz,lt,_,lsub,_,_,_,_,linv,_,_,_,_,_,lj,lv⟩ := hl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,mo,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mj,mv⟩ := hm
  obtain ⟨laW,_,_,_,_,_,_,_,_,ls,_,_,_,_,_,_,_,_,_,_,_,_,_,_,lc⟩ := lv μ mμ.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,mc⟩ := mv μ mμ.2
  have qV := (lsub (h3tr_axis_mem ql lz lt one_ne_zero)).2.1
  change (![q 0,q 1] : H3ModQ) ∈ l.a.V at qV
  rw [vec_eta] at qV
  obtain ⟨N₀,ρ,on₀,pn₀,sn₀,pρ,win⟩ :=
    smallWindow la laW qV gi.tgtOpen gi.tgtConic pq
  obtain ⟨M₀,J,_,_,_,om₀,pm₀,sm₀,oj,yj',jm,_,_,_,_,_,_,_,_,mr⟩ :=
    mc y ym X m.St xO xm sx mo ym Subset.rfl
  obtain ⟨ε,hε,sε⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds yj')
  obtain ⟨δ,hδ,sδ⟩ := Metric.mem_nhds_iff.mp ((yO.inter lo).mem_nhds (show q ∈ Y ∩ l.St from ⟨yq,ql⟩))
  obtain ⟨N₁,r,u,v,w,on₁,pn₁,sn₁,_,_,pu,_,pw,ue,_,_,we,_,_,us,_,ws,
    uz,ut,_,_,_,_,_,_,wu,wv,_,_,trans⟩ :=
    tri (min (min ε δ) ρ) (lt_min (lt_min hε hδ) pρ)
  let V₀ := ball q u
  let V₁ := ball (h3FibreMoveV5 (O μ.1) (A.lab i) (A.lab a) q) w
  have sy : V₀ ⊆ Y ∩ l.St :=
    (ball_subset_ball (us.trans ((min_le_left _ _).trans (min_le_right _ _)))).trans sδ
  have vl := sy.trans inter_subset_right
  have sj : V₁ ⊆ J := by
    rw [my] at sε
    exact (ball_subset_ball (ws.trans ((min_le_left _ _).trans (min_le_left _ _)))).trans sε
  have vm := sj.trans jm
  have hwi := win u (us.trans (min_le_right _ _))
  have ir : l.χ μ q ∈ l.R := ls (mem_image_of_mem _ ql)
  obtain ⟨N₂,_,L,_,_,on₂,pn₂,sn₂,_,_,_,ol,pl,sl,_,_,_,_,_,wd⟩ :=
    lc q ql (K ∩ l.R) V₀ (kO.inter lr) ⟨kl,ir⟩ inter_subset_right
      isOpen_ball (Metric.mem_ball_self pu) vl
  have slr := sl.trans inter_subset_right
  obtain ⟨N₃,V,_,_,_,on₃,pn₃,_,ov,pv,sv,_,_,_,_,_,_,_,_,wn⟩ :=
    lc q ql L V₀ ol pl slr isOpen_ball (Metric.mem_ball_self pu) vl
  let W := (((N₀ ∩ N₁) ∩ (N₂ ∩ N₃)) ∩ M₀) ∩ Prod.fst ⁻¹' Δ
  have inside : ∀ ν ∈ W, ν ∈ l.Ω ∩ m.Ω ∩ (A.tile e).W :=
    fun _ b => ⟨⟨sn₂ b.1.1.2.1,sm₀ b.1.2⟩,(sn₁ b.1.1.1.2).1.1⟩
  refine ⟨W,L,V,(((on₀.inter on₁).inter (on₂.inter on₃)).inter om₀).inter
    (gi.paramOpen.preimage continuous_fst),⟨⟨⟨⟨pn₀,pn₁⟩,pn₂,pn₃⟩,pm₀⟩,dμ⟩,
    fun {_} b => inside _ b,ol,pl,sl,ov,pv,sv.trans sy,?_,?_⟩
  · intro ν aν
    refine ⟨aν.2,(wn ν aν.1.1.2.2).2.1,?_⟩
    intro z hz
    dsimp only
    rw [il,im]
    exact (mr ν aν.1.2).2.1 (sj ((trans ν aν.1.1.1.2).2.2.1 (sv hz)))
  intro C oc sc d b hb
  have lc' : C ⊆ l.Ω := fun {_} h => (inside _ (sc h)).1.1
  have mc' : C ⊆ m.Ω := fun {_} h => (inside _ (sc h)).1.2
  have fj := ((mj C oc mc').1 X V₁ xO sx isOpen_ball vm).1
    (fun ν h _ a => (mr ν (sc h).1.2).2.1 (sj a)) d b hb
  have orig := (onRestriction rfl rfl (ed e) C V₀ V₁ u w oc
    (fun {_} h => (inside _ (sc h)).2) isOpen_ball ue isOpen_ball we pu uz ut pw wu wv
    (fun ν h => (trans ν (sc h).1.1.1.2).2.2.1)
    (fun ν h => (trans ν (sc h).1.1.1.2).2.2.2.2.2.1)).2 d _ fj
  have ha : H3OriginActionLawsV6 l.a := by rw [al]; exact (vv i).2.1
  have ajoint := actJoint ha la.pair.second la.pair.cone' oc (fun _ h => (sc h).2)
    (fun {_} h => sn₀ (sc h).1.1.1.1) isOpen_ball pu hwi.1
    (fun ν h => hwi.2 ν (sc h).1.1.1.1)
    (fun ν h _ a => la.maps ν (sn₀ (sc h).1.1.1.1) (hwi.1 a)) gu.joint orig
  have gh := ((lj C oc lc').1 L V₀ ol slr isOpen_ball vl).2
    (fun ν h => (wd ν (sc h).1.1.2.1).2.2.1) d _ ajoint
  have fh := ((lj C oc lc').1 L V ol slr ov (sv.trans vl)).1
    (fun ν h => (wn ν (sc h).1.1.2.2).2.1) d _ gh
  refine ⟨gh,fh,restrictJoint ajoint ov sv,?_⟩
  suffices ∀ ν ∈ C, opModEqOn (h1SymbolCone V)
      (l.F ν (l.G ν (h3OriginActionV6 l.a ν (U ν.1) ((A.tile e).send ν (m.F ν (b ν))))))
      (h3OriginActionV6 l.a ν (U ν.1) ((A.tile e).send ν (m.F ν (b ν)))) from
    ⟨this,eqJets jets oc ov fh this⟩
  intro ν hν
  obtain ⟨_,_,_,_,_,oi,_,_,_,si,_,_,_,_,_,_,_,_,_,_,_,_,ax,tests,_⟩ := lv ν (lc' hν)
  have cinv : ContinuousOn (l.χInv ν) l.R :=
    linv.continuousOn.comp (f := fun z : H3ModQ => (ν,z)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ b => ⟨lc' hν,b⟩)
  have op := openAngularImage cinv oi si (fun z h => (ax z h).2.1) isOpen_ball vl
  have eq := ((tests _ _ op ((image_mono vl).trans si) isOpen_ball vl).1 rfl).2 d _ (ajoint.1 ν hν)
  exact fun k t ht => eq k t ⟨sv ht.1,ht.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
