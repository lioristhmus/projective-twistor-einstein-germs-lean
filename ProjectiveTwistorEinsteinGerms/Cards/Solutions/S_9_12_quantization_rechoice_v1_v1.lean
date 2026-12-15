module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_quantization_rechoice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_gauged_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_return_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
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
private lemma rq912_fibre {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma rq912_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma rq912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (rq912_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

-- The six coordinate tests recover joint analyticity of the phase
-- from the hereditary transport, including the momentum coordinates.
private theorem rq912_test {Ω : Set E} {S : Set F1PhasePt}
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

private lemma rq912_phase {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) :
    AnalyticOnNhd ℂ (fun u : E × F1PhasePt => Φ u.1 u.2) (Ω ×ˢ U) := by
  have coords (m : ℤ) (f : F1PhasePt →L[ℂ] ℂ) (hf : f1IsHomog m S f)
      (hn : ∀ q, ‖f q‖ ≤ ‖q‖) :
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => f (Φ u.1 u.2)) (Ω ×ˢ U) := by
    let P : F1ZSym := fun d y p => if d = m then f (y,p) else 0
    have hP : f4FamilyIsAnalytic m Ω S (fun _ => P) :=
      rq912_test h.paramOpen h.srcOpen h.srcConic m f hf hn
    have hT := h.transport Ω S U h.paramOpen Subset.rfl h.srcOpen h.srcConic Subset.rfl
      h.tgtOpen h.tgtConic Subset.rfl h.maps m _ hP
    intro u hu
    refine (rq912_piece hT.1 m u hu).congr
      (Filter.eventually_of_mem ((h.paramOpen.prod h.tgtOpen).mem_nhds hu) ?_)
    intro z hz
    have hL := h.sheaf z.1 hz.1 S U h.srcOpen h.srcConic Subset.rfl h.tgtOpen h.tgtConic
      Subset.rfl (h.maps z.1 hz.1)
    have he := (hL.2.2.2.2.1 m P (rq912_fibre hP hz.1)).2 z.2 hz.2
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

private lemma rq912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma rq912_restrict {Ω B : Set E} {S U X Y : Set F1PhasePt}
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
private theorem rq912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩

private lemma rq912_subunit {W D : Set F1PhasePt} {Q : F1ZSym}
    (hw : IsOpen W) (hc : f1IsConic W) (hs : W ⊆ D) (h : g5IsNormalizedUnitary D Q) :
    g5IsNormalizedUnitary W Q :=
  ⟨rq912_analytic_mono hw hc hs h.1, ⟨fun d hd q hq => h.2.1.1 d hd q (hs hq),
    fun q hq => h.2.1.2 q (hs hq)⟩,fun d q hq => h.2.2.1 d q (hs hq),
    fun d q hq => h.2.2.2 d q (hs hq)⟩

-- The right phase identity is already forced by cancellation on the
-- six principal symbols. No two-sided inverse phase is an extra input.
private lemma rq912_right {B : Set E} {S U V W : Set F1PhasePt}
    {Φ Ψ : E → F1PhasePt → F1PhasePt} {A k : E → F1ZSym → F1ZSym}
    (a : h912InverseEdgeV1 B S U V W Φ Ψ A k) (p : E) (hp : p ∈ B)
    (z : F1PhasePt) (hz : z ∈ V) : Φ p (Ψ p z) = z := by
  have coords (m : ℤ) (f : F1PhasePt →L[ℂ] ℂ) (hf : f1IsHomog m S f)
      (hn : ∀ q, ‖f q‖ ≤ ‖q‖) : f (Φ p (Ψ p z)) = f z := by
    let P : F1ZSym := fun d y r => if d = m then f (y,r) else 0
    have hP : f1ZIsAnalytic m S P :=
      rq912_fibre (rq912_test a.fwd.paramOpen a.fwd.srcOpen a.fwd.srcConic m f hf hn) hp
    have hA := (a.fwd.sheaf p hp S U a.fwd.srcOpen a.fwd.srcConic Subset.rfl
      a.fwd.tgtOpen a.fwd.tgtConic Subset.rfl (a.fwd.maps p hp)).2.2.2.2.1 m P hP
    have hk := (a.rev.sheaf p hp U V a.rev.srcOpen a.rev.srcConic Subset.rfl
      a.rev.tgtOpen a.rev.tgtConic Subset.rfl (a.rev.maps p hp)).2.2.2.2.1 m (A p P) hA.1
    have hcan := a.cancelSrc p hp S U V a.fwd.srcOpen a.fwd.srcConic Subset.rfl
      a.fwd.tgtOpen a.fwd.tgtConic Subset.rfl a.rev.tgtOpen a.rev.tgtConic Subset.rfl
      a.revSub (a.fwd.maps p hp) (a.rev.maps p hp) m P hP
    calc
      f (Φ p (Ψ p z)) = f1Principal m P (Φ p (Ψ p z)) := (ite_eq_left rfl).symm
      _ = f1Principal m (A p P) (Ψ p z) := (hA.2 _ (a.rev.maps p hp hz)).symm
      _ = f1Principal m (k p (A p P)) z := (hk.2 z hz).symm
      _ = f1Principal m P z := hcan m z hz
      _ = f z := ite_eq_left rfl
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact coords 0 ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord))
      (fun q _ c _ => by change q.1 i = c ^ (0 : ℤ) * q.1 i; simp)
      (fun q => (norm_le_pi_norm q.1 i).trans (le_max_left ‖q.1‖ ‖q.2‖))
  · exact coords 1 ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
      (fun q _ c _ => by change c * q.2 i = c ^ (1 : ℤ) * q.2 i; simp)
      (fun q => (norm_le_pi_norm q.2 i).trans (le_max_right ‖q.1‖ ‖q.2‖))

-- Exchange the two cancellation domains as in the quantized double
-- chart argument. W stays on the old side, G on the new side.
private lemma rq912_reverse {B Ω : Set E} {S U V W G : Set F1PhasePt}
    {Φ Ψ : E → F1PhasePt → F1PhasePt} {A k : E → F1ZSym → F1ZSym}
    (a : h912InverseEdgeV1 B S U V W Φ Ψ A k)
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hi : IsOpen G) (hc : f1IsConic G)
    (hiv : G ⊆ V) (hm : ∀ p ∈ Ω, MapsTo (Ψ p) G W) :
    h912InverseEdgeV1 Ω U V W G Ψ Φ k A := by
  refine ⟨?_,?_,a.innerSub,hi,hc,hiv,hm,fun p hp => rq912_right a p (hb hp),?_,?_⟩
  · exact rq912_restrict a.rev ho hb a.rev.srcOpen a.rev.srcConic Subset.rfl
      a.rev.tgtOpen a.rev.tgtConic Subset.rfl (fun r hr => a.rev.maps r (hb hr))
  · exact rq912_restrict a.fwd ho hb a.rev.tgtOpen a.rev.tgtConic a.revSub
      a.innerOpen a.innerConic a.innerSub (fun r hr => a.innerMaps r (hb hr))
  · intro r hr X Y Z ox cx sx oy cy sy oz cz sz sZ
    exact a.cancelTgt r (hb hr) X Y Z ox cx sx oy cy sy oz cz sz sZ
  · intro r hr Y Z L oy cy sy oz cz sz ol cl sl sL
    exact a.cancelSrc r (hb hr) Y Z L oy cy (sy.trans a.revSub)
      oz cz (sz.trans a.innerSub) ol cl (sl.trans hiv) sL

-- Put the second quantizer in the old middle slot, with the other
-- two slots literally identities. Its full symbol source is unchanged.
private lemma rq912_chart (pointed : T_9_12_pointed_return_windows_v1)
    (jets : T_h_5_finite_analytic_jets_v1)
    {B : Set E} {U V : Set F1PhasePt} {Ψ : E → F1PhasePt → F1PhasePt}
    {k : E → F1ZSym → F1ZSym} (b : h912ForwardEdgeV1 B U V Ψ k) :
    h912RechartedEdgeV1 B U U V V U (fun _ => id) Ψ (fun _ => id) (fun _ => id)
      (fun _ => id) k (fun _ => id) (fun _ => id) := by
  have i := (pointed.1 B V b.paramOpen b.tgtOpen b.tgtConic).fwd
  have j := (pointed.1 B U b.paramOpen b.srcOpen b.srcConic).fwd
  refine ⟨Subset.rfl,b,i,j,j,b,rq912_phase b,fun _ _ _ _ => rfl,b,b,?_,?_⟩
  · exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  · intro Δ X Y hd hs hx hxc hxu hy hyc hyv hm m R hR
    have ht := b.transport Δ X Y hd hs hx hxc hxu hy hyc hyv hm m R hR
    exact rq912_eq jets ht ht (fun _ _ _ _ _ => rfl)

-- The common domain of a competing operator formula may be smaller
-- than either symbol source. Intersect every test with that domain.
private lemma rq912_unique {p : E} {Ω : Set E} {U V S Y : Set F1PhasePt}
    {Ψ Ψ' : E → F1PhasePt → F1PhasePt} {k k' : E → F1ZSym → F1ZSym}
    {P : E → F1ZSym}
    (hg : h912GaugedEdgeV1 Ω U U S V U (fun _ => id) Ψ' (fun _ => id) (fun _ => id)
      Ψ (fun _ => id) k' (fun _ => id) (fun _ => id) k P)
    (hp : p ∈ Ω) (hy : IsOpen Y) (cy : f1IsConic Y) (sy : Y ⊆ V)
    (Q : F1ZSym) (hq : g5IsNormalizedUnitary Y Q)
    (D : Set F1PhasePt) (hd : IsOpen D) (cd : f1IsConic D) (md : MapsTo (Ψ p) Y D)
    (test : ∀ X, IsOpen X → f1IsConic X → X ⊆ D → X ⊆ S → MapsTo (Ψ p) Y X →
      ∀ R, f1ZIsAnalytic 0 X R → f1ZEqOn Y (k' p R) (g5Ad Q 0 (k p R))) :
    f1ZEqOn Y Q (P p) := by
  apply hg.unique p hp Y hy cy sy Q hq
  intro X hx cx sx mx R hR
  have o := hx.inter hd
  have c := rq912_inter cx cd
  exact test (X ∩ D) o c inter_subset_right (inter_subset_left.trans sx)
    (fun _ hz => ⟨mx hz,md hz⟩) R (rq912_analytic_mono o c inter_subset_left hR)

/-- Reverse the reference window near the prescribed point and apply
the independent-edge comparison with two identity slots. Local
uniqueness identifies the resulting unit with each actual fibre
isomorphism on its own domain before passing to mixed jets. -/
theorem S_9_12_quantization_rechoice_v1_v1
    (gauge : T_9_12_gauged_edge_v1)
    (pointed : T_9_12_pointed_return_windows_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (jets : T_h_5_finite_analytic_jets_v1) : T_9_12_quantization_rechoice_v1 := by
  intro E _ _ _ B B' S U V W S' U' V' W' Φ Ψ Φ' Ψ' A k A' k' a b p₀ hp hp' z₀ hz hz' hs hw H ho hh he
  obtain ⟨Δ,L,od,pd,db,ol,cl,zl,lv,ml⟩ :=
    rect B V W Ψ a.rev.paramOpen a.rev.tgtOpen a.rev.tgtConic a.innerOpen a.innerConic
      a.rev.cont a.rev.homog p₀ hp z₀ hz hw
  have rev := rq912_reverse a od db ol cl lv ml
  have comp := gauge (rq912_chart pointed jets b.rev) rev
  obtain ⟨Ω,G,oΩ,pΩ,sb',sd,og,cg,zg,gv',gl,gs,eq⟩ :=
    comp.1 p₀ hp' pd z₀ hz' zl hs H ho hh he
  obtain ⟨P,hg,_,_,transfer⟩ := comp.2 Ω G oΩ sb' sd og cg gv' gl gs eq
  have sb := sd.trans db
  have gv := gl.trans lv
  have mg : ∀ p ∈ Ω, MapsTo (Ψ p) G W := fun p h _ hz => ml p (sd h) (gl hz)
  refine ⟨Ω,G,P,oΩ,pΩ,sb,sb',og,cg,zg,gv,gv',gs,eq,?_,rq912_reverse a oΩ sb og cg gv mg,
    hg.symbol,hg.adjoint,hg.normalized,hg.left,hg.right,hg.inner,?_,?_,transfer⟩
  · intro p h z hZ
    have e : Ψ' p z = Ψ p z := eq p h hZ
    refine ⟨⟨?_,mg p h hZ⟩,rq912_right a p (sb h) z (gv hZ),?_⟩
    · rw [← e]
      exact b.rev.maps p (sb' h) (gv' hZ)
    · rw [← e]
      exact rq912_right b p (sb' h) z (gv' hZ)
  · exact fun _ hp _ hy cy sy => rq912_unique hg hp hy cy sy
  · intro p h ι κ O I c c' Q iso
    obtain ⟨D,dom,sky,action,_⟩ := iso.2
    refine ⟨D,?_,sky,?_⟩
    · intro i j
      obtain ⟨o,cD,s,e⟩ := dom i j
      exact ⟨o,cD,s,fun _ hx => e _ hx⟩
    · intro i j ek ek' Y oy cy sy yd e X ox cx sx mx
      obtain ⟨ha,hf,hl,hr,act,_⟩ := action i j
      apply rq912_unique hg h oy cy sy (Q i j) (rq912_subunit oy cy yd ⟨ha,hf,hl,hr⟩)
        X ox cx mx
      intro R oR cR rx _ mr T hT
      rw [ek',ek]
      apply act R Y oR cR (rx.trans sx) oy cy yd _ _ 0 T hT
      · intro z hz
        rw [e hz]
        exact mr hz
      · intro z hz
        rw [← (dom i j).2.2.2 z (yd hz),e hz]
        exact mr hz

end ProjectiveTwistorEinsteinGerms.Cards
end
