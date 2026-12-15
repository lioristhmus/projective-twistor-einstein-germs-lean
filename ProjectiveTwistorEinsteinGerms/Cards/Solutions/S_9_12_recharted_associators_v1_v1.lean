module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_recharted_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_schwarz_and_prod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- The literal phase cocycle and restrictions, as in the proofs for
-- the original triangle and the single recharted edge.
private theorem rt912_project (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem rt912_classical {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (h : IsIndependentOperatorObjectV2 Λ O) (i j l : ι) (q : F1PhasePt)
    (hq : q ∈ O.O3Op i j l) :
    f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactSymplect (O.phiY i j) (O.cY i j) q) =
      f1ContactSymplect (O.phiY i l) (O.cY i l) q := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  let y := f1PhaseToContact q
  let t := (O.cY i j y)⁻¹ * q.2 0
  have hy : y ∈ O.OY i j := (h.2.2.2.2.2.1 i j).1 ((h.1.2.2.1 i j l).2.2.1 hq)
  have hq' := h.2.2.2.2.2.2.1 i j l hq
  have ht : t ≠ 0 := (h.2.2.2.2.1 j).1 ((h.1.2.1 j l).2.2 hq')
  have hz : O.phiY i j y ∈ O.OY j l := by
    have hz' : f1PhaseToContact (f1ContactToPhase (O.phiY i j y) t) ∈ O.OY j l :=
      (h.2.2.2.2.2.1 j l).1 hq'
    rwa [rt912_project _ ht] at hz'
  have hMul := hC.1.2.2 i j l y hy hz
  have hCo := (hA.2.2.2.2.2.2.1 i j l y hy hz).2
  change f1ContactSymplect (O.phiY j l) (O.cY j l) (f1ContactToPhase (O.phiY i j y) t) =
    f1ContactToPhase (O.phiY i l y) ((O.cY i l y)⁻¹ * q.2 0)
  have hslot : (f1ContactToPhase (O.phiY i j y) t).2 0 = t := rfl
  rw [f1ContactSymplect,rt912_project _ ht,hCo,hslot,← hMul]
  dsimp only [t]
  rw [mul_inv, mul_assoc]

private lemma rt912_family_congr
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ s ∈ Ω, f1ZEqOn U (P s) (Q s)) :
    f4FamilyIsAnalytic m Ω U Q := by
  rcases hP with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩


private lemma rt912_fibre {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma rt912_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma rt912_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (rt912_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

private lemma rt912_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma rt912_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma rt912_restrict {Ω B : Set E} {S U X Y : Set F1PhasePt}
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

private lemma rt912_cut (rect : T_h_4c2d_joint_conic_rectangle_v1)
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
  exact ⟨Δ,D ∩ I,ho,hm,hs,hDo.inter hi,rt912_inter hDc hic,⟨hDq,hqi⟩,
    fun _ hz => hDY hz.1,inter_subset_right,fun a ha _ hz => hMap a ha hz.1⟩

private lemma rt912_local {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) :
    f1IsLocalOpMap S U (A p) (fun f q => f (Φ p q)) :=
  h.sheaf p hp S U h.srcOpen h.srcConic Subset.rfl h.tgtOpen h.tgtConic Subset.rfl (h.maps p hp)

private lemma rt912_joint {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) : H4JointAnalyticOpTransportV1 Ω S U A :=
  h.transport Ω S U h.paramOpen Subset.rfl h.srcOpen h.srcConic Subset.rfl
    h.tgtOpen h.tgtConic Subset.rfl h.maps

private lemma rt912_narrow {B Ω : Set E} {V U : Set F1PhasePt}
    {m : ℤ} {C : E → F1ZSym} (h : f4FamilyIsAnalytic m B U C)
    (ho : IsOpen Ω) (hb : Ω ⊆ B) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ U) :
    f4FamilyIsAnalytic m Ω V C :=
  ⟨⟨ho,hv,hc,fun p hp d hd q hq => h.1.2.2.2.1 p (hb hp) d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono hb hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p (hb hp) q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc (hS.trans hb) hKc (hK.trans hs)⟩

-- Restrict all six arrows of a comparison square to mutually compatible
-- sources. In particular P is the outer and J the inner old j source.
private lemma rt912_square
    {B Ω : Set E} {X J₀ M₀ Z₀ N₀ P J M Z N : Set F1PhasePt}
    {Ψi Φ Gj Ψj : E → F1PhasePt → F1PhasePt} {ki φ Aj kj : E → F1ZSym → F1ZSym}
    (h : h912RechartedEdgeV1 B X J₀ M₀ Z₀ N₀ Ψi Φ Gj Ψj ki φ Aj kj)
    (ho : IsOpen Ω) (hb : Ω ⊆ B)
    (hp : IsOpen P) (hpc : f1IsConic P) (hpx : P ⊆ X)
    (hj : IsOpen J) (hjc : f1IsConic J) (hjs : J ⊆ J₀) (hjp : J ⊆ P)
    (hm : IsOpen M) (hmc : f1IsConic M) (hms : M ⊆ M₀)
    (hz : IsOpen Z) (hzc : f1IsConic Z) (hzs : Z ⊆ Z₀)
    (hn : IsOpen N) (hnc : f1IsConic N) (hns : N ⊆ N₀)
    (fi : ∀ p ∈ Ω, MapsTo (Ψi p) Z M) (f : ∀ p ∈ Ω, MapsTo (Φ p) M J)
    (g : ∀ p ∈ Ω, MapsTo (Gj p) J N) (fj : ∀ p ∈ Ω, MapsTo (Ψj p) N P) :
    h912RechartedEdgeV1 Ω P J M Z N Ψi Φ Gj Ψj ki φ Aj kj := by
  have ft (p : E) (hx : p ∈ Ω) : MapsTo (h912RechartPhaseV1 Ψi Φ Gj p) Z N :=
    fun _ hq => g p hx (f p hx (fi p hx hq))
  refine ⟨hjp,rt912_restrict h.old ho hb hj hjc hjs hm hmc hms f,
    rt912_restrict h.outI ho hb hm hmc hms hz hzc hzs fi,
    rt912_restrict h.backJ ho hb hn hnc hns hj hjc hjs g,
    rt912_restrict h.outJ ho hb hp hpc hpx hn hnc hns fj,
    rt912_restrict h.transition ho hb hn hnc hns hz hzc hzs ft,
    h.phaseAnalytic.mono (Set.prod_mono hb hzs),
    fun p hx q hq => h.phaseEq p (hb hx) q (hzs hq),
    rt912_restrict h.left ho hb hp hpc hpx hz hzc hzs
      (fun p hx _ hq => hjp (f p hx (fi p hx hq))),
    rt912_restrict h.right ho hb hp hpc hpx hz hzc hzs
      (fun p hx _ hq => fj p hx (ft p hx hq)),?_,?_⟩
  · exact fun p hx S U os cs ss ou cu su =>
      h.sections p (hb hx) S U os cs (ss.trans hpx) ou cu (su.trans hzs)
  · exact fun Δ S U od sd os cs ss ou cu su =>
      h.families Δ S U od (sd.trans hb) os cs (ss.trans hpx) ou cu (su.trans hzs)

-- Cut the first edge into the domains fixed by subsequent edges.
-- Requiring G and its return to preserve a single moving rectangle
-- would in general be too strong.
private lemma rt912_trim (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B Bi A : Set E} {X J₀ M₀ Z₀ N₀ Si Ui Vi Wi W P Y R : Set F1PhasePt}
    {Gi Ψi Φ Gj Ψj : E → F1PhasePt → F1PhasePt}
    {Ai ki φ Aj kj : E → F1ZSym → F1ZSym}
    (hi : h912InverseEdgeV1 Bi Si Ui Vi Wi Gi Ψi Ai ki)
    (h : h912RechartedEdgeV1 B X J₀ M₀ Z₀ N₀ Ψi Φ Gj Ψj ki φ Aj kj)
    (hbi : B ⊆ Bi) (hmi : M₀ ⊆ Wi)
    (p₀ : E) (hp : p₀ ∈ B) (q₀ : F1PhasePt)
    (hqm : q₀ ∈ M₀) (hqz : Gi p₀ q₀ ∈ Z₀)
    (hqj : Φ p₀ q₀ ∈ J₀) (hqn : Gj p₀ (Φ p₀ q₀) ∈ N₀)
    (ha : IsOpen A) (hpa : p₀ ∈ A)
    (hw : IsOpen W) (hwc : f1IsConic W) (hqw : q₀ ∈ W)
    (hpo : IsOpen P) (hpc : f1IsConic P) (hpx : P ⊆ X) (hqp : Φ p₀ q₀ ∈ P)
    (hy : IsOpen Y) (hyc : f1IsConic Y) (hqy : Gi p₀ q₀ ∈ Y)
    (hr : IsOpen R) (hrc : f1IsConic R) (hqr : Gj p₀ (Φ p₀ q₀) ∈ R) :
    ∃ (Ω : Set E) (D M J Z N : Set F1PhasePt),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ B ∧ Ω ⊆ A ∧
      IsOpen D ∧ f1IsConic D ∧ q₀ ∈ D ∧ D ⊆ M ∧ M ⊆ M₀ ∧ M ⊆ W ∧
      J ⊆ J₀ ∧ Z ⊆ Z₀ ∧ Z ⊆ Y ∧ N ⊆ N₀ ∧ N ⊆ R ∧
      (∀ p ∈ Ω, ∀ q ∈ D, Gi p q ∈ Z ∧ Φ p q ∈ J ∧ Gj p (Φ p q) ∈ N ∧
        h912RechartPhaseV1 Ψi Φ Gj p (Gi p q) = Gj p (Φ p q)) ∧
      h912RechartedEdgeV1 Ω P J M Z N Ψi Φ Gj Ψj ki φ Aj kj := by
  have hqi := hi.innerSub (hmi hqm)
  have hiq := hi.left p₀ (hbi hp) _ hqi
  have hjq : Ψj p₀ (Gj p₀ (Φ p₀ q₀)) = Φ p₀ q₀ := by
    have e := h.phaseEq p₀ hp _ hqz
    simpa only [h912RechartPhaseV1,hiq] using e
  obtain ⟨B₁,N,o₁,p₁,s₁,no',nc,qn,ns,nr,m₁⟩ :=
    rt912_cut rect h.outJ hp hqn hr hrc hqr hpo hpc (by rw [hjq]; exact hqp)
  obtain ⟨B₂,J,o₂,p₂,_,jo,jc,qj,js,jp,m₂⟩ :=
    rt912_cut rect h.backJ hp hqj hpo hpc hqp no' nc qn
  obtain ⟨B₃,M,o₃,p₃,_,mo,mc,qm,ms,mw,m₃⟩ :=
    rt912_cut rect h.old hp hqm hw hwc hqw jo jc qj
  obtain ⟨B₄,Z,o₄,p₄,_,zo,zc,qz,zs,zy,m₄⟩ :=
    rt912_cut rect h.outI hp hqz hy hyc hqy mo mc (by rw [hiq]; exact qm)
  obtain ⟨B₅,D,o₅,p₅,_,od,dc,qd,_,dm,m₅⟩ :=
    rt912_cut rect hi.fwd (hbi hp) hqi mo mc qm zo zc qz
  let Ω := A ∩ (B₁ ∩ (B₂ ∩ (B₃ ∩ (B₄ ∩ B₅))))
  have ho : IsOpen Ω := ha.inter (o₁.inter (o₂.inter (o₃.inter (o₄.inter o₅))))
  have hb : Ω ⊆ B := fun _ hx => s₁ hx.2.1
  refine ⟨Ω,D,M,J,Z,N,ho,⟨hpa,p₁,p₂,p₃,p₄,p₅⟩,hb,inter_subset_left,
    od,dc,qd,dm,ms,mw,js,zs,zy,ns,nr,?_,?_⟩
  · intro p hx q hq
    have u := m₃ p hx.2.2.2.1 (dm hq)
    exact ⟨m₅ p hx.2.2.2.2.2 hq,u,m₂ p hx.2.2.1 u,
      congrArg (fun r => Gj p (Φ p r)) (hi.left p (hbi (hb hx)) q
        (hi.innerSub (hmi (ms (dm hq)))))⟩
  · exact rt912_square h ho hb hpo hpc hpx jo jc js jp mo mc ms zo zc zs no' nc ns
      (fun p hx => m₄ p hx.2.2.2.2.1) (fun p hx => m₃ p hx.2.2.2.1)
      (fun p hx => m₂ p hx.2.2.1) (fun p hx => m₁ p hx.2.1)

private lemma rt912_from_left (jets : T_h_5_finite_analytic_jets_v1)
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  rt912_eq jets hx (rt912_family_congr hx he) he

private lemma rt912_prod (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic 0 Ω U X) (hy : f4FamilyIsAnalytic 0 Ω U Y) :
    f4FamilyIsAnalytic 0 Ω U (fun p => f1ZProd 0 0 (X p) (Y p)) := by
  simpa only [add_zero] using mul.2.2.2.1 0 0 Ω U X Y hx hy

-- Unitary transport uses preservation of the actual product and
-- adjoint by k. No other normalized unit is chosen.
private lemma rt912_unit (alg : T_f_1_local_model_v1)
    {I Z : Set F1PhasePt} {k : F1ZSym → F1ZSym} {Ψ : F1PhasePt → F1PhasePt}
    {C : F1ZSym} (hk : f1IsLocalOpMap I Z k (fun f q => f (Ψ q)))
    (hm : MapsTo Ψ Z I) (h : g5IsNormalizedUnitary I C)
    (hd : f1ZIsAnalytic 0 I (f1ZAdjoint 0 C)) : g5IsNormalizedUnitary Z (k C) := by
  have u := hk.2.2.2.2.1 0 _ h.1
  have e := hk.2.2.2.2.2.2 0 _ h.1
  have prod := alg.2.2.2.2.2.2.2.2.2.2.2.1 Z u.1.2.1 0 0
  refine ⟨u.1,⟨u.1.1,fun q hq => (u.2 q hq).trans (h.2.1.2 _ (hm hq))⟩,?_,?_⟩
  · have ht := prod _ _ (k C) (k C) e (fun _ _ _ => rfl)
    have hu := hk.2.2.2.2.2.1 0 0 _ _ hd h.1
    have hv := hk.1 _ _ h.2.2.1
    exact fun d q hq => (ht d q hq).symm.trans ((hu d q hq).symm.trans
      ((hv d q hq).trans (hk.2.1 d q hq)))
  · have ht := prod (k C) (k C) _ _ (fun _ _ _ => rfl) e
    have hu := hk.2.2.2.2.2.1 0 0 _ _ h.1 hd
    have hv := hk.1 _ _ h.2.2.2
    exact fun d q hq => (ht d q hq).symm.trans ((hu d q hq).symm.trans
      ((hv d q hq).trans (hk.2.1 d q hq)))

private lemma rt912_associator (alg : T_f_1_local_model_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1) (jets : T_h_5_finite_analytic_jets_v1)
    {B Ω : Set E} {W M Z : Set F1PhasePt} {Λ : E → ℂ}
    {Q : E → IndependentOperatorTuple ι} {i j l : ι}
    {Ψ : E → F1PhasePt → F1PhasePt} {k : E → F1ZSym → F1ZSym}
    (obj : ∀ p ∈ B, IsIndependentOperatorObjectV2 (Λ p) (Q p))
    (C : h912OriginalAssociatorV1 B W Q i j l)
    (hb : Ω ⊆ B) (hm : M ⊆ W) (out : h912ForwardEdgeV1 Ω M Z Ψ k) :
    h912RechartedAssociatorV1 Ω Z k (fun p => (Q p).COp i j l) := by
  have a := rt912_narrow C.symbol out.paramOpen hb out.srcOpen out.srcConic hm
  have b := rt912_narrow C.adjoint out.paramOpen hb out.srcOpen out.srcConic hm
  have c := rt912_joint out 0 _ a
  have e : h912SymbolEquationV1 0 Ω Z
      (fun p => k p (f1ZAdjoint 0 ((Q p).COp i j l)))
      (fun p => f1ZAdjoint 0 (k p ((Q p).COp i j l))) :=
    rt912_from_left jets (rt912_joint out 0 _ b) (fun _ hp =>
      (rt912_local out hp).2.2.2.2.2.2 0 _ (rt912_fibre a hp))
  have u (p : E) (hp : p ∈ Ω) : g5IsNormalizedUnitary Z (k p ((Q p).COp i j l)) := by
    have orig := (obj p (hb hp)).1.2.2.2.2.2.2.2.1 i j l
    have sub := hm.trans (C.triple p (hb hp))
    exact rt912_unit alg (rt912_local out hp) (out.maps p hp)
      ⟨rt912_fibre a hp,⟨(rt912_fibre a hp).1,fun q hq => orig.2.1.2 q (sub hq)⟩,
        fun d q hq => orig.2.2.1 d q (sub hq),fun d q hq => orig.2.2.2 d q (sub hq)⟩
      (rt912_fibre b hp)
  exact ⟨c,u,e,rt912_from_left jets (rt912_prod mul e.2.2.1 c) (fun p hp => (u p hp).2.2.1),
    rt912_from_left jets (rt912_prod mul c e.2.2.1) (fun p hp => (u p hp).2.2.2)⟩

-- The two terms in J.6 still contain their literal products, even
-- though all three comparison units are the constant symbol one.
private lemma rt912_comparison (alg : T_f_1_local_model_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1) (jets : T_h_5_finite_analytic_jets_v1)
    {Ω : Set E} {N Z : Set F1PhasePt} {χ : E → F1PhasePt → F1PhasePt}
    {a k : E → F1ZSym → F1ZSym} {C : E → F1ZSym}
    (arrow : h912ForwardEdgeV1 Ω N Z χ a) (u : h912RechartedAssociatorV1 Ω Z k C) :
    h912SymbolEquationV1 0 Ω Z
      (fun p => f1ZProd 0 0 (f1ZProd 0 0 f1ZOne (a p f1ZOne)) (k p (C p)))
      (fun p => f1ZProd 0 0 (k p (C p)) f1ZOne) := by
  have one := u.left.2.2.1
  have ae : ∀ p ∈ Ω, f1ZEqOn Z f1ZOne (a p f1ZOne) :=
    fun p hp d q hq => ((rt912_local arrow hp).2.1 d q hq).symm
  have an := rt912_family_congr one ae
  refine rt912_from_left jets (rt912_prod mul (rt912_prod mul one an) u.symbol) ?_
  intro p hp
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have left := laws.2.2.2.1 Z 0
  have ac := (u.normalized p hp).1
  have e : f1ZEqOn Z (f1ZProd 0 0 f1ZOne (a p f1ZOne)) f1ZOne :=
    fun d q hq => (left _ (rt912_fibre an hp) d q hq).trans ((rt912_local arrow hp).2.1 d q hq)
  have eq := laws.1 Z arrow.tgtOpen 0 0 _ _ (k p (C p)) (k p (C p)) e (fun _ _ _ => rfl)
  exact fun d q hq => (eq d q hq).trans ((left _ ac d q hq).trans
    ((laws.2.2.2.2.1 Z 0 _ ac) d q hq).symm)

private lemma rt912_pre {Ω : Set E} {S U V : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω)
    (hv : IsOpen V) (hc : f1IsConic V) :
    IsOpen (U ∩ Φ p ⁻¹' V) ∧ f1IsConic (U ∩ Φ p ⁻¹' V) := by
  refine ⟨(rt912_cont h hp).isOpen_inter_preimage h.tgtOpen hv,?_⟩
  intro q hq c hn
  refine ⟨h.tgtConic q hq.1 c hn,?_⟩
  change Φ p (q.1,c • q.2) ∈ V
  rw [h.homog p hp q hq.1 c hn]
  exact hc _ hq.2 c hn

private lemma rt912_ad (alg : T_f_1_local_model_v1)
    {M U : Set F1PhasePt} {k : F1ZSym → F1ZSym} {Ψ : F1PhasePt → F1PhasePt}
    {m : ℤ} {C X : F1ZSym} (hk : f1IsLocalOpMap M U k (fun f q => f (Ψ q)))
    (hu : IsOpen U) (hc : f1ZIsAnalytic 0 M C) (hd : f1ZIsAnalytic 0 M (f1ZAdjoint 0 C))
    (hx : f1ZIsAnalytic m M X) :
    f1ZEqOn U (k (f1ZProd m 0 (f1ZProd 0 m C X) (f1ZAdjoint 0 C)))
      (f1ZProd m 0 (f1ZProd 0 m (k C) (k X)) (f1ZAdjoint 0 (k C))) := by
  have ht : f1ZIsAnalytic m M (f1ZProd 0 m C X) := by
    simpa only [zero_add] using alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 M 0 m C X hc hx
  have a := hk.2.2.2.2.2.1 m 0 _ _ ht hd
  have b := alg.2.2.2.2.2.2.2.2.2.2.2.1 U hu m 0 _ _ _ _
    (hk.2.2.2.2.2.1 0 m _ _ hc hx) (hk.2.2.2.2.2.2 0 _ hc)
  exact fun d q hq => (a d q hq).trans (b d q hq)

-- The original section used at l need only be defined where Gl sends
-- it into V. Intersect with the genuine chart of the old object before
-- applying its sheaf-local conjugation law.
private lemma rt912_action (alg : T_f_1_local_model_v1)
    {Ω : Set E} {M J P K Z N T : Set F1PhasePt}
    {Q : E → IndependentOperatorTuple ι} {i j l : ι} {Λ : E → ℂ}
    {Ψi Gj Ψj Gl : E → F1PhasePt → F1PhasePt}
    {ki Aj kj Al : E → F1ZSym → F1ZSym}
    (obj : ∀ p ∈ Ω, IsIndependentOperatorObjectV2 (Λ p) (Q p))
    (C : h912OriginalAssociatorV1 Ω M Q i j l)
    (ij : h912RechartedEdgeV1 Ω P J M Z N Ψi (h912OldPhaseV1 Q i j) Gj Ψj
      ki (h912OldOpV1 Q i j) Aj kj)
    (jl : h912ForwardEdgeV1 Ω K P (h912OldPhaseV1 Q j l) (h912OldOpV1 Q j l))
    (il : h912ForwardEdgeV1 Ω K M (h912OldPhaseV1 Q i l) (h912OldOpV1 Q i l))
    (back : h912ForwardEdgeV1 Ω T K Gl Al)
    (p : E) (hp : p ∈ Ω) (V U : Set F1PhasePt)
    (ov : IsOpen V) (cv : f1IsConic V) (sv : V ⊆ T)
    (ou : IsOpen U) (cu : f1IsConic U) (su : U ⊆ Z)
    (maps : MapsTo (h912RechartPhaseV1 Ψi (h912OldPhaseV1 Q i l) Gl p) U V)
    (m : ℤ) (X : F1ZSym) (hx : f1ZIsAnalytic m V X) :
    f1ZEqOn U (h912RechartOpV1 ki (h912OldOpV1 Q i j) Aj p
      (h912RechartOpV1 kj (h912OldOpV1 Q j l) Al p X))
      (f1ZProd m 0 (f1ZProd 0 m (ki p ((Q p).COp i j l))
        (h912RechartOpV1 ki (h912OldOpV1 Q i l) Al p X))
        (f1ZAdjoint 0 (ki p ((Q p).COp i j l)))) := by
  let Φ := h912OldPhaseV1 Q
  let W := (K ∩ Gl p ⁻¹' V) ∩ (Q p).UOp l
  let R := P ∩ Φ j l p ⁻¹' W
  let I := M ∩ Φ i l p ⁻¹' W
  have o := obj p hp
  obtain ⟨ow₀,cw₀⟩ := rt912_pre back hp ov cv
  have ow : IsOpen W := ow₀.inter (o.1.1 l).1
  have cw : f1IsConic W := rt912_inter cw₀ (o.1.1 l).2
  obtain ⟨or',cr⟩ := rt912_pre jl hp ow cw
  obtain ⟨oi,ci⟩ := rt912_pre il hp ow cw
  have ui : MapsTo (Ψi p) U I := by
    intro z hz
    have hm := ij.outI.maps p hp (su hz)
    have ovl := (o.1.2.2.1 i j l).2.2.2 (C.triple p hp hm)
    exact ⟨hm,⟨il.maps p hp hm,maps hz⟩,(o.1.2.1 l i).2.2 ((o.2.2.2.2.2.1 i l).2 ovl)⟩
  have ir : MapsTo (Φ i j p) I R := by
    intro q hq
    refine ⟨ij.sub (ij.old.maps p hp hq.1),?_⟩
    have e : Φ j l p (Φ i j p q) = Φ i l p q := rt912_classical o i j l q (C.triple p hp hq.1)
    change Φ j l p (Φ i j p q) ∈ W
    rw [e]
    exact hq.2
  have a := back.sheaf p hp V W ov cv sv ow cw (fun _ h => h.1.1) (fun _ h => h.1.2)
  have x := (a.2.2.2.2.1 m X hx).1
  have b := jl.sheaf p hp W R ow cw (fun _ h => h.1.1)
    or' cr inter_subset_left (fun _ h => h.2)
  have c := il.sheaf p hp W I ow cw (fun _ h => h.1.1)
    oi ci inter_subset_left (fun _ h => h.2)
  have mid := ij.sections p hp R U or' cr inter_subset_left ou cu su
    (fun _ hz => ir (ui hz)) m _ (b.2.2.2.2.1 m _ x).1
  have localK := ij.outI.sheaf p hp I U oi ci inter_subset_left ou cu su ui
  have old := o.2.2.1 i j l W I ow cw inter_subset_right oi ci
    (fun _ h => C.triple p hp h.1) (fun _ h => h.2) m _ x
  have toK := localK.1 _ _ old
  have ac := rt912_fibre (rt912_narrow C.symbol ij.old.paramOpen Subset.rfl oi ci
    inter_subset_left) hp
  have ad := rt912_fibre (rt912_narrow C.adjoint ij.old.paramOpen Subset.rfl oi ci
    inter_subset_left) hp
  have act := rt912_ad alg localK ou ac ad (c.2.2.2.2.1 m _ x).1
  exact fun d q hq => (mid d q hq).symm.trans ((toK d q hq).trans (act d q hq))

private lemma rt912_laws (alg : T_f_1_local_model_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1) (jets : T_h_5_finite_analytic_jets_v1)
    {B Ω : Set E} {W M J P K Z N T : Set F1PhasePt}
    {Q : E → IndependentOperatorTuple ι} {i j l : ι} {Λ : E → ℂ}
    {Ψi Gj Ψj Gl : E → F1PhasePt → F1PhasePt}
    {ki Aj kj Al : E → F1ZSym → F1ZSym}
    (obj : ∀ p ∈ B, IsIndependentOperatorObjectV2 (Λ p) (Q p))
    (C : h912OriginalAssociatorV1 B W Q i j l) (hb : Ω ⊆ B) (hm : M ⊆ W)
    (ij : h912RechartedEdgeV1 Ω P J M Z N Ψi (h912OldPhaseV1 Q i j) Gj Ψj
      ki (h912OldOpV1 Q i j) Aj kj)
    (jl : h912ForwardEdgeV1 Ω K P (h912OldPhaseV1 Q j l) (h912OldOpV1 Q j l))
    (il : h912ForwardEdgeV1 Ω K M (h912OldPhaseV1 Q i l) (h912OldOpV1 Q i l))
    (back : h912ForwardEdgeV1 Ω T K Gl Al)
    (direct : h912ForwardEdgeV1 Ω T Z (h912RechartPhaseV1 Ψi (h912OldPhaseV1 Q i l) Gl)
      (h912RechartOpV1 ki (h912OldOpV1 Q i l) Al)) :
    h912RechartedTriangleLawsV1 Ω T Z (h912RechartPhaseV1 Ψi (h912OldPhaseV1 Q i l) Gl)
      (h912RechartOpV1 ki (h912OldOpV1 Q i j) Aj) (h912RechartOpV1 kj (h912OldOpV1 Q j l) Al)
      (h912RechartOpV1 ki (h912OldOpV1 Q i l) Al) ki (fun p => (Q p).COp i j l) := by
  have unit := rt912_associator alg mul jets obj C hb hm ij.outI
  have orig : h912OriginalAssociatorV1 Ω M Q i j l :=
    ⟨fun p hp => hm.trans (C.triple p (hb hp)),
      rt912_narrow C.symbol il.paramOpen hb il.tgtOpen il.tgtConic hm,
      rt912_narrow C.adjoint il.paramOpen hb il.tgtOpen il.tgtConic hm⟩
  have act := rt912_action alg (Λ := Λ) (fun p hp => obj p (hb hp)) orig ij jl il back
  refine ⟨unit,rt912_comparison alg mul jets ij.transition unit,act,?_⟩
  intro Δ V U ho hd ov cv sv ou cu su maps m X hx
  have a := rt912_narrow unit.symbol ho hd ou cu su
  have d := rt912_narrow unit.adjoint.2.2.1 ho hd ou cu su
  have x := direct.transport Δ V U ho hd ov cv sv ou cu su maps m X hx
  have ax := mul.2.2.2.1 0 m Δ U _ _ a x
  rw [zero_add] at ax
  have axd := mul.2.2.2.1 m 0 Δ U _ _ ax d
  rw [add_zero] at axd
  refine rt912_eq jets (rt912_family_congr axd ?_) axd ?_
  · exact fun p hp r q hq =>
      (act p (hd hp) V U ov cv sv ou cu su (maps p hp) m _ (rt912_fibre hx hp) r q hq).symm
  · exact fun p hp => act p (hd hp) V U ov cv sv ou cu su (maps p hp) m _ (rt912_fibre hx hp)

-- On a quadruple, the only intervening transition is ij. Apply its
-- first comparison to C_jln itself and then transport the old product.
private lemma rt912_quad (alg : T_f_1_local_model_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1) (jets : T_h_5_finite_analytic_jets_v1)
    {B Ω : Set E} {W R M J P Z N : Set F1PhasePt}
    {Q : E → IndependentOperatorTuple ι} {i j l n : ι} {Λ : E → ℂ}
    {Ψi Gj Ψj : E → F1PhasePt → F1PhasePt} {ki Aj kj : E → F1ZSym → F1ZSym}
    (obj : ∀ p ∈ B, IsIndependentOperatorObjectV2 (Λ p) (Q p))
    (quad : ∀ p ∈ B, W ⊆ (Q p).O4Op i j l n)
    (C : h912OriginalAssociatorV1 B W Q i j l)
    (F : h912OriginalAssociatorV1 B W Q i l n)
    (H : h912OriginalAssociatorV1 B W Q i j n)
    (G : h912OriginalAssociatorV1 B R Q j l n)
    (hb : Ω ⊆ B) (hm : M ⊆ W) (hs : P ⊆ R)
    (e : h912RechartedEdgeV1 Ω P J M Z N Ψi (h912OldPhaseV1 Q i j) Gj Ψj
      ki (h912OldOpV1 Q i j) Aj kj) :
    let a := h912RechartOpV1 ki (h912OldOpV1 Q i j) Aj
    h912RechartedAssociatorV1 Ω Z ki (fun p => (Q p).COp i j l) ∧
    h912RechartedAssociatorV1 Ω Z ki (fun p => (Q p).COp i l n) ∧
    h912RechartedAssociatorV1 Ω Z ki (fun p => (Q p).COp i j n) ∧
    h912RechartedAssociatorV1 Ω N kj (fun p => (Q p).COp j l n) ∧
    h912SymbolEquationV1 0 Ω Z
      (fun p => ki p ((Q p).phiOp i j ((Q p).COp j l n)))
      (fun p => a p (kj p ((Q p).COp j l n))) ∧
    h912SymbolEquationV1 0 Ω Z
      (fun p => f1ZProd 0 0 (ki p ((Q p).COp i j l)) (ki p ((Q p).COp i l n)))
      (fun p => f1ZProd 0 0 (a p (kj p ((Q p).COp j l n))) (ki p ((Q p).COp i j n))) := by
  intro a
  have c := rt912_associator alg mul jets obj C hb hm e.outI
  have f := rt912_associator alg mul jets obj F hb hm e.outI
  have h := rt912_associator alg mul jets obj H hb hm e.outI
  have g := rt912_associator alg mul jets obj G hb hs e.outJ
  have op := e.outJ.srcOpen
  have cp := e.outJ.srcConic
  have oz := e.outI.tgtOpen
  have cz := e.outI.tgtConic
  have om := e.old.tgtOpen
  have cm := e.old.tgtConic
  have ho := e.old.paramOpen
  have oldG := rt912_narrow G.symbol ho hb op cp hs
  have link := e.families Ω P Z ho Subset.rfl op cp Subset.rfl oz cz Subset.rfl e.left.maps 0 _ oldG
  refine ⟨c,f,h,g,link,rt912_from_left jets (rt912_prod mul c.symbol f.symbol) ?_⟩
  intro p hp
  have hk := rt912_local e.outI hp
  have hc := rt912_fibre (rt912_narrow C.symbol ho hb om cm hm) hp
  have hf := rt912_fibre (rt912_narrow F.symbol ho hb om cm hm) hp
  have hh := rt912_fibre (rt912_narrow H.symbol ho hb om cm hm) hp
  have hφ := e.old.sheaf p hp J M e.old.srcOpen e.old.srcConic Subset.rfl
    om cm Subset.rfl (e.old.maps p hp)
  have hj := rt912_fibre (rt912_narrow oldG ho Subset.rfl e.old.srcOpen e.old.srcConic e.sub) hp
  have hφg := (hφ.2.2.2.2.1 0 _ hj).1
  have law := (obj p (hb hp)).1.2.2.2.2.2.2.2.2.2 i j l n
  have a₁ := hk.2.2.2.2.2.1 0 0 _ _ hc hf
  have a₂ := hk.1 (f1ZProd 0 0 ((Q p).COp i j l) ((Q p).COp i l n))
    (f1ZProd 0 0 ((Q p).phiOp i j ((Q p).COp j l n)) ((Q p).COp i j n))
    (fun d q hq => law d q (quad p (hb hp) (hm hq)))
  have a₃ := hk.2.2.2.2.2.1 0 0 _ _ hφg hh
  have a₄ := alg.2.2.2.2.2.2.2.2.2.2.2.1 Z oz 0 0 _ _
    (ki p ((Q p).COp i j n)) (ki p ((Q p).COp i j n)) (link.1 p hp) (fun _ _ _ => rfl)
  exact fun d q hq => (a₁ d q hq).symm.trans ((a₂ d q hq).trans
    ((a₃ d q hq).trans (a₄ d q hq)))

set_option maxHeartbeats 650000 in
/-- Meet the two l sources first. Pull the common l window through
the j edge, then trim ij into it. The old classical cocycle places
the direct edge in precisely this window. On the quadruple only
the first edge has to be trimmed into the fourth triple. -/
theorem S_9_12_recharted_associators_v1_v1
    (edge : T_9_12_recharted_edge_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (alg : T_f_1_local_model_v1)
    (mul : T_h_4c2d_lorentz_family_schwarz_and_prod_v1)
    (jets : T_h_5_finite_analytic_jets_v1) : T_9_12_recharted_associators_v1 := by
  intro E ι _ _ B Bi Bj Λ Q i j l Sij Uij Si Ui Vi Wi Sj Uj Vj Wj W
    Gi Ψi Gj Ψj Ai ki Aj kj Φ φ a χ obj old hi hj C p₀ hp hpi hpj q₀ hq hu hqi hqj
  obtain ⟨A,D₀,J₀,M₀,Z₀,N₀,oa,pa,ab,ai,aj,_,_,qd,dm,_,mi,jj,zi,nj,im,e⟩ :=
    edge old hi hj p₀ hp hpi hpj q₀ hu hqi hqj
  obtain ⟨qz,qj,qn,_⟩ := im p₀ pa q₀ qd
  have ow := C.symbol.1.2.1
  have cw := C.symbol.1.2.2.1
  constructor
  · intro Bl Sjl Ujl Sil Uil Sl Ul Vl Wl Gl Ψl Al kl oldB oldC hl hpl hjl hil hql b c η ξ
    have eq₀ : Φ j l p₀ (Φ i j p₀ q₀) = Φ i l p₀ q₀ :=
      rt912_classical (obj p₀ hp) i j l q₀ (C.triple p₀ hp hq)
    have qlb : Φ j l p₀ (Φ i j p₀ q₀) ∈ Wl := eq₀.symm ▸ hql
    obtain ⟨Ab,Db,Kb,Pb,Nb,Tb,ob,pb,_,_,_,_,_,qb,db,_,_,_,_,_,imb,eb⟩ :=
      edge oldB hj hl p₀ hp hpj hpl _ hjl hqj qlb
    obtain ⟨Ac,Dc,Kc,Mc,Zc,Tc,oc,pc,_,_,cl,_,_,qc,dc,_,_,kc,_,tc,imc,ec⟩ :=
      edge oldC hi hl p₀ hp hpi hpl _ hil hqi hql
    obtain ⟨qnb,qkb,qtb,_⟩ := imb p₀ pb _ qb
    obtain ⟨qzc,qkc,qtc,_⟩ := imc p₀ pc _ qc
    rw [eq₀] at qkb qtb
    let T := Tc ∩ Tb
    have ot : IsOpen T := ec.backJ.srcOpen.inter eb.backJ.srcOpen
    have ct : f1IsConic T := rt912_inter ec.backJ.srcConic eb.backJ.srcConic
    have qt : Gl p₀ (Φ i l p₀ q₀) ∈ T := ⟨qtc,qtb⟩
    obtain ⟨A₁,K,o₁,p₁,s₁,ok,ck,qk,skc,skb,fk⟩ :=
      rt912_cut rect ec.backJ pc qkc eb.backJ.tgtOpen eb.backJ.tgtConic qkb ot ct qt
    obtain ⟨A₂,P,o₂,p₂,s₂,op,cp,qp,spb,sp,fj⟩ :=
      rt912_cut rect eb.old pb (db qb) e.outJ.srcOpen e.outJ.srcConic (e.sub qj)
        ok ck (by rw [eq₀]; exact qk)
    obtain ⟨Ω,D,M,J,Z,N,ho,hpΩ,sa,ss,od,cd,qd',dm',sm,wm,sj,sz,szc,sn,snb,images,ij⟩ :=
      rt912_trim rect hi e ai mi p₀ pa q₀ (dm qd) qz qj qn (o₁.inter o₂) ⟨p₁,p₂⟩ (ow.inter ec.old.tgtOpen)
        (rt912_inter cw ec.old.tgtConic) ⟨hq,dc qc⟩ op cp sp qp
        ec.transition.tgtOpen ec.transition.tgtConic qzc
        eb.transition.tgtOpen eb.transition.tgtConic qnb
    have sb := sa.trans ab
    have sb' : Ω ⊆ Ab := fun _ hx => s₂ (ss hx).2
    have sc' : Ω ⊆ Ac := fun _ hx => s₁ (ss hx).1
    have mw : M ⊆ W := fun _ hx => (wm hx).1
    have fj' (p : E) (hz : p ∈ Ω) : MapsTo (Φ j l p) P K := fj p (ss hz).2
    have fk' (p : E) (hz : p ∈ Ω) : MapsTo (Gl p) K T := fk p (ss hz).1
    have eq (p : E) (hz : p ∈ Ω) (q : F1PhasePt) (hx : q ∈ M) :
        Φ j l p (Φ i j p q) = Φ i l p q :=
      rt912_classical (obj p (sb hz)) i j l q (C.triple p (sb hz) (mw hx))
    have fi' (p : E) (hz : p ∈ Ω) : MapsTo (Φ i l p) M K := by
      intro q hx
      rw [← eq p hz q hx]
      exact fj' p hz (ij.sub (ij.old.maps p hz hx))
    have jl := rt912_restrict eb.old ho sb' ok ck skb op cp spb fj'
    have il := rt912_restrict ec.old ho sc' ok ck skc ij.old.tgtOpen ij.old.tgtConic
      (fun _ hx => (wm hx).2) fi'
    have back := rt912_restrict ec.backJ ho sc' ot ct inter_subset_left ok ck skc fk'
    have b' := rt912_restrict eb.transition ho sb' ot ct inter_subset_right
      ij.outJ.tgtOpen ij.outJ.tgtConic snb
      (fun p hz _ hx => fk' p hz (fj' p hz (ij.outJ.maps p hz hx)))
    have c' := rt912_restrict ec.transition ho sc' ot ct inter_subset_left
      ij.outI.tgtOpen ij.outI.tgtConic szc
      (fun p hz _ hx => fk' p hz (fi' p hz (ij.outI.maps p hz hx)))
    refine ⟨Ω,D,M,J,P,K,Z,N,T,ho,hpΩ,sb,sa.trans ai,sa.trans aj,sc'.trans cl,
      od,cd,qd',dm',mw,sm.trans mi,sj.trans jj,skc.trans kc,sz.trans zi,sn.trans nj,
      fun _ hx => tc hx.1,?_,ij,jl,il,back,b',c',
      eb.phaseAnalytic.mono (Set.prod_mono sb' snb),ec.phaseAnalytic.mono (Set.prod_mono sc' szc),
      eq,?_,rt912_laws alg mul jets obj C sb mw ij jl il back c'⟩
    · intro p hz q hx
      obtain ⟨h₁,h₂,h₃,h₄⟩ := images p hz q hx
      have h₅ := fi' p hz (dm' hx)
      exact ⟨h₁,h₂,h₃,h₅,fk' p hz h₅,h₄,congrArg (fun r => Gl p (Φ i l p r))
        (hi.left p (ai (sa hz)) q (hi.innerSub (mi (sm (dm' hx)))))⟩
    · intro p hz z hx
      exact congrArg (Gl p) ((congrArg (Φ j l p) (ij.phaseEq p hz z hx)).trans
        (eq p hz _ (ij.outI.maps p hz hx)))
  · intro n R quad F H G qR
    let P := (Sij ∩ Uj) ∩ R
    have op : IsOpen P := e.outJ.srcOpen.inter G.symbol.1.2.1
    have cp : f1IsConic P := rt912_inter e.outJ.srcConic G.symbol.1.2.2.1
    obtain ⟨Ω,D,M,J,Z,N,ho,hpΩ,sa,_,od,cd,qd',dm',sm,mw,sj,sz,_,sn,_,images,ij⟩ :=
      rt912_trim rect hi e ai mi p₀ pa q₀ (dm qd) qz qj qn oa pa ow cw hq op cp inter_subset_left ⟨e.sub qj,qR⟩
        e.outI.tgtOpen e.outI.tgtConic qz e.outJ.tgtOpen e.outJ.tgtConic qn
    exact ⟨Ω,D,M,J,P,Z,N,ho,hpΩ,sa.trans ab,sa.trans ai,sa.trans aj,od,cd,qd',dm',mw,
      inter_subset_right,sm.trans mi,sj.trans jj,sz.trans zi,sn.trans nj,images,ij,
      rt912_quad alg mul jets obj quad C F H G (sa.trans ab) mw inter_subset_right ij⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
