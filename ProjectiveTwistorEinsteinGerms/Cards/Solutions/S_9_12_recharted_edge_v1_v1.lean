module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compose_fixed_joint_window_transports_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Restriction to a fibre and extraction of individual coefficients,
-- as in the proof for the original triple overlap.
private lemma rc912_fibre {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma rc912_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsFormalAnalytic m Ω U P) (d : ℤ) :
    AnalyticOnNhd ℂ (fun x : E × F1PhasePt => P x.1 d x.2.1 x.2.2) (Ω ×ˢ U) := by
  by_cases hd : m < d
  · intro x hx
    exact (analyticAt_const (v := (0 : ℂ))).congr
      (Filter.eventually_of_mem ((hP.1.prod hP.2.1).mem_nhds hx) fun y hy =>
        (hP.2.2.2.1 y.1 hy.1 d hd y.2 hy.2).symm)
  · have hdeq : d = m - ((m - d).toNat : ℤ) := by omega
    rw [hdeq]; exact (hP.2.2.2.2 (m - d).toNat).1

private lemma rc912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (rc912_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

-- The six coordinate tests recover joint analyticity of the phase
-- from the hereditary transport, including the momentum coordinates.
private theorem rc912_test {Ω : Set E} {S : Set F1PhasePt}
    (hΩ : IsOpen Ω) (ho : IsOpen S) (hc : f1IsConic S)
    (m : ℤ) (f : F1PhasePt →L[ℂ] ℂ) (hf : f1IsHomog m S f)
    (hn : ∀ q, ‖f q‖ ≤ ‖q‖) :
    f4FamilyIsAnalytic m Ω S (fun _ d y p => if d = m then f (y,p) else 0) := by
  refine ⟨⟨hΩ,ho,hc,fun _ _ d hd _ _ => ite_eq_right (ne_of_gt hd),?_⟩,?_⟩
  · intro r
    cases r with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, ↓reduceIte]
      refine ⟨fun x _ => (f.comp (ContinuousLinearMap.snd ℂ E F1PhasePt)).analyticAt x, ?_⟩
      intro _ _ q hq c hc'
      simp only [f1ZPiece, ↓reduceIte]
      exact hf q hq c hc'
    | succ r =>
      have hne : m - ((r+1 : ℕ) : ℤ) ≠ m := by omega
      refine ⟨?_,?_⟩
      · simp only [hne, ↓reduceIte]
        exact fun _ _ => analyticAt_const
      · intro _ _ _ _ _ _
        simp only [f1ZPiece, hne, ↓reduceIte, mul_zero]
  · intro K T _ _ ht _
    obtain ⟨M,hM⟩ := ht.isBounded.subset_closedBall (0 : F1PhasePt)
    refine ⟨max M 0,1,le_max_right _ _,zero_lt_one,fun _ _ =>
      ⟨le_max_right _ _,zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      have hqM : ‖q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hq
      simpa only [f1ToDrop, Nat.cast_zero, sub_zero, ↓reduceIte, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one] using (hn q).trans (hqM.trans (le_max_left M 0))
    | succ r =>
      have hne : m - ((r+1 : ℕ) : ℤ) ≠ m := by omega
      simp only [f1ToDrop, hne, ↓reduceIte, norm_zero]
      positivity

private lemma rc912_phase {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) :
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => Φ u.1 u.2) (Ω ×ˢ U) := by
  have coords (m : ℤ) (f : F1PhasePt →L[ℂ] ℂ) (hf : f1IsHomog m S f)
      (hn : ∀ q, ‖f q‖ ≤ ‖q‖) :
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => f (Φ u.1 u.2)) (Ω ×ˢ U) := by
    let P : F1ZSym := fun d y p => if d = m then f (y,p) else 0
    have hP : f4FamilyIsAnalytic m Ω S (fun _ => P) :=
      rc912_test h.paramOpen h.srcOpen h.srcConic m f hf hn
    have hT := h.transport Ω S U h.paramOpen Subset.rfl h.srcOpen h.srcConic Subset.rfl
      h.tgtOpen h.tgtConic Subset.rfl h.maps m _ hP
    intro u hu
    refine (rc912_piece hT.1 m u hu).congr
      (Filter.eventually_of_mem ((h.paramOpen.prod h.tgtOpen).mem_nhds hu) ?_)
    intro z hz
    have hL := h.sheaf z.1 hz.1 S U h.srcOpen h.srcConic Subset.rfl h.tgtOpen h.tgtConic
      Subset.rfl (h.maps z.1 hz.1)
    have he := (hL.2.2.2.2.1 m P (rc912_fibre hP hz.1)).2 z.2 hz.2
    exact he.trans (ite_eq_left rfl)
  intro u hu
  refine (AnalyticAt.pi fun i => ?_).prod (AnalyticAt.pi fun i => ?_)
  · exact coords 0 ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord))
      (fun q _ c _ => by change q.1 i = c ^ (0 : ℤ) * q.1 i; simp)
      (fun q => (norm_le_pi_norm q.1 i).trans (le_max_left ‖q.1‖ ‖q.2‖)) u hu
  · exact coords 1 ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
      (fun q _ c _ => by change c * q.2 i = c ^ (1 : ℤ) * q.2 i; simp)
      (fun q => (norm_le_pi_norm q.2 i).trans (le_max_right ‖q.1‖ ‖q.2‖)) u hu

private lemma rc912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma rc912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma rc912_restrict {Ω B : Set E} {S U X Y : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 B S U Φ A)
    (hΩ : IsOpen Ω) (hb : Ω ⊆ B) (hx : IsOpen X) (hxc : f1IsConic X) (hxs : X ⊆ S)
    (hy : IsOpen Y) (hyc : f1IsConic Y) (hyu : Y ⊆ U) (hm : ∀ p ∈ Ω, MapsTo (Φ p) Y X) :
    h912ForwardEdgeV1 Ω X Y Φ A :=
  ⟨hΩ,hx,hxc,hy,hyc,h.cont.mono (Set.prod_mono hb hyu),
    fun p hp q hq => h.homog p (hb hp) q (hyu hq),hm,
    fun p hp V W hV hVc hvx hW hWc hwy =>
      h.sheaf p (hb hp) V W hV hVc (hvx.trans hxs) hW hWc (hwy.trans hyu),
    fun Δ V W hΔ hd hV hVc hvx hW hWc hwy =>
      h.transport Δ V W hΔ (hd.trans hb) hV hVc (hvx.trans hxs) hW hWc (hwy.trans hyu)⟩

-- Fibrewise locality uses a preimage. The joint transport theorem
-- chooses local rectangles and glues the Gevrey estimates on compacts.
private lemma rc912_comp
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    {Ω : Set E} {S M U : Set F1PhasePt}
    {a b : E → F1PhasePt → F1PhasePt} {A B : E → F1ZSym → F1ZSym}
    (ha : h912ForwardEdgeV1 Ω S M a A) (hb : h912ForwardEdgeV1 Ω M U b B) :
    h912ForwardEdgeV1 Ω S U (fun p q => a p (b p q)) (fun p P => B p (A p P)) := by
  refine ⟨ha.paramOpen,ha.srcOpen,ha.srcConic,hb.tgtOpen,hb.tgtConic,?_,?_,?_,?_,?_⟩
  · exact ha.cont.comp (continuousOn_fst.prodMk hb.cont)
      (fun x hx => ⟨hx.1,hb.maps x.1 hx.1 hx.2⟩)
  · intro p hp q hq c hc
    exact (congrArg (a p) (hb.homog p hp q hq c hc)).trans
      (ha.homog p hp _ (hb.maps p hp hq) c hc)
  · exact fun p hp _ hq => ha.maps p hp (hb.maps p hp hq)
  · exact fun p hp => word S M U (A p) (B p) (a p) (b p) _
      ha.tgtOpen ha.tgtConic (rc912_cont ha hp) (ha.homog p hp)
      (hb.maps p hp) (fun _ _ => rfl) (ha.sheaf p hp) (hb.sheaf p hp)
  · intro Δ X Y hΔ hΔΩ hx hxc hxs hy hyc hyu hm m P hP
    exact joint Ω S M U a b A B ha.paramOpen ha.tgtOpen ha.tgtConic ha.cont hb.cont
      ha.homog hb.homog hb.maps
      (fun D V W n Q hD hd hv hvc hv' hw hwc hw' hf =>
        ha.transport D V W hD hd hv hvc hv' hw hwc hw' hf n Q)
      (fun D V W n Q hD hd hv hvc hv' hw hwc hw' hf =>
        hb.transport D V W hD hd hv hvc hv' hw hwc hw' hf n Q)
      Δ X Y m P hΔ hΔΩ hx hxc hxs hy hyc hyu hm hP

-- A local section may have a much smaller domain than X. Pull that
-- domain back through the inverse j phase before using cancellation.
private lemma rc912_cancel
    {Ω Bj : Set E} {X J Z N Sj Uj Vj Wj : Set F1PhasePt}
    {χ Gj Ψj : E → F1PhasePt → F1PhasePt} {L Aj kj : E → F1ZSym → F1ZSym}
    (hj : h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Ψj Aj kj)
    (hL : h912ForwardEdgeV1 Ω J Z χ L) (hb : Ω ⊆ Bj)
    (hX : X ⊆ Uj) (hJ : J ⊆ Wj) (hN : N ⊆ Vj)
    (hout : h912ForwardEdgeV1 Ω X N Ψj kj)
    (hback : h912ForwardEdgeV1 Ω N J Gj Aj)
    (p : E) (hp : p ∈ Ω)
    (S U : Set F1PhasePt) (hs : IsOpen S) (hsc : f1IsConic S) (hsx : S ⊆ X)
    (hu : IsOpen U) (huc : f1IsConic U) (huz : U ⊆ Z) (hm : MapsTo (χ p) U S)
    (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m S P) :
    f1ZEqOn U (L p P) (L p (Aj p (kj p P))) := by
  let V := N ∩ Ψj p ⁻¹' S
  have hvo : IsOpen V := (rc912_cont hout hp).isOpen_inter_preimage hout.tgtOpen hs
  have hvc : f1IsConic V := by
    intro q hq c hc
    refine ⟨hout.tgtConic q hq.1 c hc, ?_⟩
    change Ψj p (q.1,c • q.2) ∈ S
    rw [hout.homog p hp q hq.1 c hc]
    exact hsc _ hq.2 c hc
  have hg : MapsTo (Gj p) (J ∩ S) V := by
    intro q hq
    refine ⟨hback.maps p hp hq.1,?_⟩
    change Ψj p (Gj p q) ∈ S
    rw [hj.left p (hb hp) q (hX (hsx hq.2))]
    exact hq.2
  have ho := hL.srcOpen.inter hs
  have hc := rc912_inter hL.srcConic hsc
  have hA := hj.cancelTgt p (hb hp) S V (J ∩ S) hs hsc (hsx.trans hX)
    hvo hvc (fun _ hz => hN hz.1) ho hc (fun _ hz => hJ hz.1) inter_subset_right
    (fun _ hz => hz.2) hg m P hP
  have he := (hL.sheaf p hp (J ∩ S) U ho hc inter_subset_left hu huc huz
    (fun _ hq => ⟨hL.maps p hp (huz hq),hm hq⟩)).1 _ _ hA
  exact fun d q hq => (he d q hq).symm

private lemma rc912_square
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    (jets : T_h_5_finite_analytic_jets_v1)
    {B Bi Bj Ω : Set E} {S U Si Ui Vi Wi Sj Uj Vj Wj J M Z N : Set F1PhasePt}
    {Φ Gi Ψi Gj Ψj : E → F1PhasePt → F1PhasePt}
    {φ Ai ki Aj kj : E → F1ZSym → F1ZSym}
    (hs : h912ForwardEdgeV1 B S U Φ φ)
    (hi : h912InverseEdgeV1 Bi Si Ui Vi Wi Gi Ψi Ai ki)
    (hj : h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Ψj Aj kj)
    (hΩ : IsOpen Ω) (hb : Ω ⊆ B) (hbi : Ω ⊆ Bi) (hbj : Ω ⊆ Bj)
    (hjo : IsOpen J) (hjc : f1IsConic J) (hjw : J ⊆ Wj) (hjs : J ⊆ S)
    (hmo : IsOpen M) (hmc : f1IsConic M) (hmu : M ⊆ U) (hmw : M ⊆ Wi)
    (hzo : IsOpen Z) (hzc : f1IsConic Z) (hzv : Z ⊆ Vi)
    (hno : IsOpen N) (hnc : f1IsConic N) (hnv : N ⊆ Vj)
    (hiMap : ∀ p ∈ Ω, MapsTo (Ψi p) Z M)
    (hMap : ∀ p ∈ Ω, MapsTo (Φ p) M J)
    (hgMap : ∀ p ∈ Ω, MapsTo (Gj p) J N)
    (hjMap : ∀ p ∈ Ω, MapsTo (Ψj p) N (S ∩ Uj)) :
    h912RechartedEdgeV1 Ω (S ∩ Uj) J M Z N Ψi Φ Gj Ψj ki φ Aj kj := by
  have hxo := hs.srcOpen.inter hj.fwd.tgtOpen
  have hxc := rc912_inter hs.srcConic hj.fwd.tgtConic
  have hjx : J ⊆ S ∩ Uj := fun _ hz => ⟨hjs hz,hj.innerSub (hjw hz)⟩
  have old := rc912_restrict hs hΩ hb hjo hjc hjs hmo hmc hmu hMap
  have outI := rc912_restrict hi.rev hΩ hbi hmo hmc (hmw.trans hi.innerSub) hzo hzc hzv hiMap
  have backJ := rc912_restrict hj.fwd hΩ hbj hno hnc (hnv.trans hj.revSub) hjo hjc
    (hjw.trans hj.innerSub) hgMap
  have outJ := rc912_restrict hj.rev hΩ hbj hxo hxc inter_subset_right hno hnc hnv hjMap
  have mid := rc912_comp word joint old outI
  have edge := rc912_comp word joint backJ mid
  have left := rc912_comp word joint
    (rc912_restrict hs hΩ hb hxo hxc inter_subset_left hmo hmc hmu
      (fun p hp _ hq => hjx (hMap p hp hq))) outI
  have right := rc912_comp word joint outJ edge
  have phaseEq (p : E) (hp : p ∈ Ω) (q : F1PhasePt) (hq : q ∈ Z) :
      Ψj p (Gj p (Φ p (Ψi p q))) = Φ p (Ψi p q) :=
    hj.left p (hbj hp) _ (hjx (mid.maps p hp hq)).2
  have sections := rc912_cancel hj mid hbj (X := S ∩ Uj) inter_subset_right hjw hnv outJ backJ
  refine ⟨hjx,old,outI,backJ,outJ,edge,rc912_phase edge,phaseEq,left,right,sections,?_⟩
  intro Δ X Y hd hsub hx hxc' hxs hy hyc hyz hm m P hP
  have hl := left.transport Δ X Y hd hsub hx hxc' hxs hy hyc hyz hm m P hP
  have hr := right.transport Δ X Y hd hsub hx hxc' hxs hy hyc hyz
    (fun p hp q hq => by
      change Ψj p (Gj p (Φ p (Ψi p q))) ∈ X
      rw [phaseEq p (hsub hp) q (hyz hq)]
      exact hm p hp hq) m P hP
  exact rc912_eq jets hl hr (fun p hp => sections p (hsub hp) X Y hx hxc' hxs hy hyc hyz
    (hm p hp) m (P p) (rc912_fibre hP hp))

-- At each step we shrink inside a second required conic window. All
-- five parameter cuts will be intersected only once.
private lemma rc912_cut (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B : Set E} {X Y : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {A : E → F1ZSym → F1ZSym} (h : h912ForwardEdgeV1 B X Y f A)
    {p : E} (hp : p ∈ B) {q : F1PhasePt} (hq : q ∈ Y)
    {I J : Set F1PhasePt} (hi : IsOpen I) (hic : f1IsConic I) (hqi : q ∈ I)
    (hj : IsOpen J) (hjc : f1IsConic J) (hqj : f p q ∈ J) :
    ∃ (Δ : Set E) (D : Set F1PhasePt), IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ B ∧
      IsOpen D ∧ f1IsConic D ∧ q ∈ D ∧ D ⊆ Y ∧ D ⊆ I ∧
      ∀ a ∈ Δ, MapsTo (f a) D J := by
  obtain ⟨Δ,D,ho,hm,hs,hDo,hDc,hDq,hDY,hMap⟩ :=
    rect B Y J f h.paramOpen h.tgtOpen h.tgtConic hj hjc h.cont h.homog p hp q hq hqj
  exact ⟨Δ,D ∩ I,ho,hm,hs,hDo.inter hi,rc912_inter hDc hic,⟨hDq,hqi⟩,
    fun _ hz => hDY hz.1,inter_subset_right,fun a ha _ hz => hMap a ha hz.1⟩

/-- Choose windows backwards along Ψj, Gj, Φ, Ψi, Gi, starting with
the actual common old source. The final cut keeps the moving image of
every old point of D inside the domain of the new transition. -/
theorem S_9_12_recharted_edge_v1_v1
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    (joint : T_h_4c2d_compose_fixed_joint_window_transports_v1)
    (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_recharted_edge_v1 := by
  intro E _ _ B Bi Bj S U Si Ui Vi Wi Sj Uj Vj Wj Φ Gi Ψi Gj Ψj φ Ai ki Aj kj
    hs hi hj p₀ hp hpi hpj q₀ hq hqi hqj
  have hXo := hs.srcOpen.inter hj.fwd.tgtOpen
  have hXc := rc912_inter hs.srcConic hj.fwd.tgtConic
  have hqX : Φ p₀ q₀ ∈ S ∩ Uj := ⟨hs.maps p₀ hp hq,hj.innerSub hqj⟩
  obtain ⟨B₁,N,h₁,hp₁,h₁j,hno,hnc,hqn,hnv,_,hm₁⟩ :=
    rc912_cut rect hj.rev hpj (hj.innerMaps p₀ hpj hqj) hj.rev.tgtOpen hj.rev.tgtConic
      (hj.innerMaps p₀ hpj hqj) hXo hXc (by rw [hj.left p₀ hpj _ hqX.2]; exact hqX)
  obtain ⟨B₂,J,h₂,hp₂,_,hjo,hjc,hqJ,_,hjw,hm₂⟩ :=
    rc912_cut rect hj.fwd hpj hqX.2 (hj.innerOpen.inter hs.srcOpen)
      (rc912_inter hj.innerConic hs.srcConic) ⟨hqj,hqX.1⟩ hno hnc hqn
  obtain ⟨B₃,M,h₃,hp₃,h₃b,hmo,hmc,hqM,hmu,hmw,hm₃⟩ :=
    rc912_cut rect hs hp hq hi.innerOpen hi.innerConic hqi hjo hjc hqJ
  obtain ⟨B₄,Z,h₄,hp₄,h₄i,hzo,hzc,hqZ,hzv,_,hm₄⟩ :=
    rc912_cut rect hi.rev hpi (hi.innerMaps p₀ hpi hqi) hi.rev.tgtOpen hi.rev.tgtConic
      (hi.innerMaps p₀ hpi hqi) hmo hmc (by rw [hi.left p₀ hpi _ (hi.innerSub hqi)]; exact hqM)
  obtain ⟨B₅,D,h₅,hp₅,_,hdo,hdc,hqD,_,hdm,hm₅⟩ :=
    rc912_cut rect hi.fwd hpi (hi.innerSub hqi) hmo hmc hqM hzo hzc hqZ
  let Ω := B₁ ∩ (B₂ ∩ (B₃ ∩ (B₄ ∩ B₅)))
  have hΩ : IsOpen Ω := h₁.inter (h₂.inter (h₃.inter (h₄.inter h₅)))
  have hb : Ω ⊆ B := fun _ hx => h₃b hx.2.2.1
  have hbi : Ω ⊆ Bi := fun _ hx => h₄i hx.2.2.2.1
  have hbj : Ω ⊆ Bj := fun _ hx => h₁j hx.1
  have hjw' : J ⊆ Wj := fun _ hz => (hjw hz).1
  refine ⟨Ω,D,J,M,Z,N,hΩ,⟨hp₁,hp₂,hp₃,hp₄,hp₅⟩,hb,hbi,hbj,hdo,hdc,hqD,hdm,
    hmu,hmw,hjw',hzv,hnv,?_,?_⟩
  · intro p hz q hx
    have hφ := hm₃ p hz.2.2.1 (hdm hx)
    exact ⟨hm₅ p hz.2.2.2.2 hx,hφ,hm₂ p hz.2.1 hφ,
      congrArg (fun r => Gj p (Φ p r)) (hi.left p (hbi hz) q (hi.innerSub (hmw (hdm hx))))⟩
  · exact rc912_square word joint jets hs hi hj hΩ hb hbi hbj hjo hjc hjw'
      (fun _ hx => (hjw hx).2) hmo hmc hmu hmw hzo hzc hzv hno hnc hnv
      (fun p hz => hm₄ p hz.2.2.2.1) (fun p hz => hm₃ p hz.2.2.1)
      (fun p hz => hm₂ p hz.2.1) (fun p hz => hm₁ p hz.1)

end ProjectiveTwistorEinsteinGerms.Cards
end
