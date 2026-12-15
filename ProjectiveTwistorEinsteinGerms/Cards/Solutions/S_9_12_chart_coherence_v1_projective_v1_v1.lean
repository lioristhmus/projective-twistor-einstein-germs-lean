module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_chart_coherence_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_finite_analytic_jets_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

-- Local restriction and product tests as in the gauged-edge proof.
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma coh_f4_coordY {Ω : Set E} {U : Set F1PhasePt}
    (hΩ : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (l : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY l) := by
  refine ⟨⟨hΩ, hUo, hUc, fun _ _ d hd _ _ => by simp [f1ZCoordY, f1OfDrop, hd], fun r => ⟨?_, ?_⟩⟩, ?_⟩
  · cases r with
    | zero =>
      intro x _
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          (ContinuousLinearMap.snd ℂ E F1PhasePt))).analyticAt x
    | succ r => intro _ _; exact analyticAt_const
  · intro _ _ q _ c _
    cases r with
    | zero => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    | succ r => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
  · intro S K _ _ hKc _
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall (0 : F1PhasePt)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun _ _ => ⟨le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      have hqM : ‖q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hq
      have h1 : ‖q.1 l‖ ≤ ‖q‖ := (norm_le_pi_norm q.1 l).trans (le_max_left ‖q.1‖ ‖q.2‖)
      have hle : ‖q.1 l‖ ≤ max M 0 := h1.trans (hqM.trans (le_max_left M 0))
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Nat.cast_zero, sub_zero, le_refl, ↓reduceIte,
        pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact hle
    | succ r => simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]; positivity
private theorem coh_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩
private lemma coh_family_congr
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


private lemma coh_fibre {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℤ} {Ω : Set (E)}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private lemma coh_piece {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma coh_eq (jets : T_h_5_finite_analytic_jets_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X) (hy : f4FamilyIsAnalytic m Ω U Y)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  ⟨he,hx,hy,fun d n z hz => (jets (E × F1PhasePt) ℂ ℂ).2.1 n z _ _
    (coh_piece hx.1 d z hz)
    (Filter.eventually_of_mem ((hx.1.1.prod hx.1.2.1).mem_nhds hz)
      fun x hx' => he x.1 hx'.1 d x.2 hx'.2)⟩

private lemma coh_inter {S U : Set F1PhasePt} (hS : f1IsConic S) (hU : f1IsConic U) :
    f1IsConic (S ∩ U) :=
  fun q hq c hc => ⟨hS q hq.1 c hc, hU q hq.2 c hc⟩

private lemma coh_cont {Ω : Set E} {S U : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω) : ContinuousOn (Φ p) U :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hq⟩)

private lemma coh_from_left (jets : T_h_5_finite_analytic_jets_v1)
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {X Y : E → F1ZSym}
    (hx : f4FamilyIsAnalytic m Ω U X)
    (he : ∀ p ∈ Ω, f1ZEqOn U (X p) (Y p)) : h912SymbolEquationV1 m Ω U X Y :=
  coh_eq jets hx (coh_family_congr hx he) he

private lemma coh_pre {Ω : Set E} {S U V : Set F1PhasePt}
    {Φ : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 Ω S U Φ A) {p : E} (hp : p ∈ Ω)
    (hv : IsOpen V) (hc : f1IsConic V) :
    IsOpen (U ∩ Φ p ⁻¹' V) ∧ f1IsConic (U ∩ Φ p ⁻¹' V) := by
  refine ⟨(coh_cont h hp).isOpen_inter_preimage h.tgtOpen hv,?_⟩
  intro q hq c hn
  refine ⟨h.tgtConic q hq.1 c hn,?_⟩
  change Φ p (q.1,c • q.2) ∈ V
  rw [h.homog p hp q hq.1 c hn]
  exact hc _ hq.2 c hn
private lemma coh_params {B Ω : Set E} {S Z : Set F1PhasePt}
    {s : E → F1PhasePt → F1PhasePt} {K : E → F1ZSym → F1ZSym}
    (a : h912ForwardEdgeV1 B S Z s K) (ho : IsOpen Ω) (hs : Ω ⊆ B) :
    h912ForwardEdgeV1 Ω S Z s K :=
  ⟨ho,a.srcOpen,a.srcConic,a.tgtOpen,a.tgtConic,a.cont.mono (Set.prod_mono hs Subset.rfl),
    fun p hp => a.homog p (hs hp),fun p hp => a.maps p (hs hp),fun p hp => a.sheaf p (hs hp),
    fun Δ X Y hΔ hsub => a.transport Δ X Y hΔ (hsub.trans hs)⟩

-- Equality on sections gives the family equation because the left
-- path transports arbitrary analytic families on the same subpairs.
private lemma coh_law (jets : T_h_5_finite_analytic_jets_v1)
    {Ω : Set E} {S G : Set F1PhasePt} {t : E → F1PhasePt → F1PhasePt}
    {L B : E → F1ZSym → F1ZSym} {U : E → F1ZSym}
    (tr : ∀ Δ V W, IsOpen Δ → Δ ⊆ Ω → IsOpen V → f1IsConic V → V ⊆ S →
      IsOpen W → f1IsConic W → W ⊆ G → (∀ p ∈ Δ, MapsTo (t p) W V) →
      H4JointAnalyticOpTransportV1 Δ V W L)
    (act : ∀ p ∈ Ω, ∀ V W, IsOpen V → f1IsConic V → V ⊆ S →
      IsOpen W → f1IsConic W → W ⊆ G → MapsTo (t p) W V →
      ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn W (L p P) (g5Ad (U p) m (B p P))) :
    h912GaugeLawV1 Ω S G t L B U := by
  refine ⟨act,?_⟩
  intro Δ V W hΔ hd hv hc hs hw hwc hg hm m P hP
  exact coh_from_left jets (tr Δ V W hΔ hd hv hc hs hw hwc hg hm m P hP)
    (fun p hp => act p (hd hp) V W hv hc hs hw hwc hg (hm p hp) m (P p) (coh_fibre hP hp))

private lemma coh_old_test (alg : T_f_1_local_model_v1)
    {Ω B Bj : Set E} {X J M Z N St Ut G Sj Uj Vj Wj : Set F1PhasePt}
    {Ψi Φ Gj Ψj t : E → F1PhasePt → F1PhasePt}
    {ki φ Aj kj φt : E → F1ZSym → F1ZSym}
    (a : h912RechartedEdgeV1 B X J M Z N Ψi Φ Gj Ψj ki φ Aj kj)
    (b : h912ForwardEdgeV1 Ω St Ut t φt)
    (hb : Ω ⊆ B) (hz : G ⊆ Z) (ht : G ⊆ Ut)
    (e : ∀ p ∈ Ω, EqOn (h912RechartPhaseV1 Ψi Φ Gj p) (t p) G)
    (p : E) (hp : p ∈ Ω)
    (j : h912InverseEdgeV1 Bj Sj Uj Vj Wj Gj Ψj Aj kj)
    (hpj : p ∈ Bj) (hju : J ⊆ Uj) (hnv : N ⊆ Vj)
    (W : Set F1PhasePt) (hw : IsOpen W) (hwc : f1IsConic W) (hg : W ⊆ G) (Q : F1ZSym)
    (act : ∀ V, IsOpen V → f1IsConic V → V ⊆ J → MapsTo (fun q => Φ p (Ψi p q)) W V →
      ∀ P, f1ZIsAnalytic 0 V P →
        f1ZEqOn W (ki p (φ p P)) (g5Ad Q 0 (φt p (kj p P))))
    (V : Set F1PhasePt) (hv : IsOpen V) (hc : f1IsConic V) (hs : V ⊆ N ∩ St)
    (hm : MapsTo (t p) W V) (P : F1ZSym) (hP : f1ZIsAnalytic 0 V P) :
    f1ZEqOn W (h912RechartOpV1 ki φ Aj p P) (g5Ad Q 0 (φt p P)) := by
  let Y := J ∩ Gj p ⁻¹' V
  let D := V ∩ (N ∩ Ψj p ⁻¹' Y)
  obtain ⟨hy,hyc⟩ := coh_pre a.backJ (hb hp) hv hc
  obtain ⟨hd,hdc⟩ := coh_pre a.outJ (hb hp) hy hyc
  have hdo : IsOpen D := hv.inter hd
  have hdc' := coh_inter hc hdc
  have hyMap : MapsTo (fun q => Φ p (Ψi p q)) W Y := by
    intro z hq
    refine ⟨a.old.maps p (hb hp) (a.outI.maps p (hb hp) (hz (hg hq))),?_⟩
    change h912RechartPhaseV1 Ψi Φ Gj p z ∈ V
    rw [e p hp (hg hq)]
    exact hm hq
  have htMap : MapsTo (t p) W D := by
    intro z hq
    refine ⟨hm hq,(hs (hm hq)).1,?_⟩
    change Ψj p (t p z) ∈ Y
    rw [← e p hp (hg hq),a.phaseEq p (hb hp) z (hz (hg hq))]
    exact hyMap hq
  have hY := (a.backJ.sheaf p (hb hp) V Y hv hc (hs.trans inter_subset_left)
    hy hyc inter_subset_left (fun _ hq => hq.2)).2.2.2.2.1 0 P hP
  have he := act Y hy hyc inter_subset_left hyMap (Aj p P) hY.1
  have can := j.cancelSrc p hpj V Y D hv hc
    (fun _ hq => j.revSub (hnv (hs hq).1)) hy hyc (fun _ hq => hju hq.1)
    hdo hdc' (fun _ hq => hnv hq.2.1) inter_subset_left (fun _ hq => hq.2)
    (fun _ hq => hq.2.2) 0 P hP
  have transported := (b.sheaf p hp D W hdo hdc' (fun _ hq => (hs hq.1).2)
    hw hwc (hg.trans ht) htMap).1 _ _ can
  have mult := alg.2.2.2.2.2.2.2.2.2.2.2.1 W hw
  have h1 := mult 0 0 Q Q _ _ (fun _ _ _ => rfl) transported
  have h2 := mult 0 0 _ _ (f1ZAdjoint 0 Q) (f1ZAdjoint 0 Q) h1 (fun _ _ _ => rfl)
  exact fun d z hq => (he d z hq).trans (h2 d z hq)

private lemma coh_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private lemma coh_const {m : ℤ} {W : Set F1PhasePt} {P : F1ZSym}
    {Ω : Set E} (ho : IsOpen Ω) (h : f1ZIsAnalytic m W P) :
    f4FamilyIsAnalytic m Ω W (fun _ => P) := by
  refine ⟨⟨ho,h.2.1,h.2.2.1,fun _ _ => h.1,fun r => ?_⟩,?_⟩
  · exact ⟨fun p hp => ((h.2.2.2.1 r).1 p.2 hp.2).comp analyticAt_snd,
      fun _ _ => (h.2.2.2.1 r).2⟩
  · intro S K _ _ hk hs
    obtain ⟨M,A,hm,ha,hb⟩ := h.2.2.2.2 K hk hs
    exact ⟨M,A,hm,ha,fun _ _ => ⟨hm,ha,hb⟩⟩

private lemma coh_adj (alg : T_f_1_local_model_v1) (W : Set F1PhasePt) :
    f1ZEqOn W (f1ZAdjoint 0 f1ZOne) f1ZOne := by
  intro d q _
  simp only [f1ZAdjoint, f1ZOne, coh_f1ToDrop_ofDrop, f1OfDrop]
  split_ifs
  · exact alg.2.2.2.2.2.2.2.2.2.1.2.2.2.2 (0-d).toNat q
  · rfl

private lemma coh_ad (alg : T_f_1_local_model_v1) {W : Set F1PhasePt}
    {m : ℤ} {P : F1ZSym} (h : f1ZIsAnalytic m W P) :
    f1ZEqOn W P (g5Ad f1ZOne m P) := by
  have laws := alg.2.2.2.2.2.2.2.2.2.2.2
  have e := laws.1 W h.2.1 m 0 _ _ _ _ (laws.2.2.2.1 W m P h) (coh_adj alg W)
  exact fun d q hq => ((e d q hq).trans (laws.2.2.2.2.1 W m P h d q hq)).symm

-- F.8 needs only the three position images. Multiply on the right by Q
-- to remove the adjoint; all products are taken on the test itself.
private lemma coh_rigid (alg : T_f_1_local_model_v1) (rig : T_f_8_relative_normalized_inner_v1)
    {W : Set F1PhasePt} {Q : F1ZSym} (hq : g5IsNormalizedUnitary W Q)
    (h : ∀ i : Fin 3, f1ZEqOn W (f1ZCoordY i) (g5Ad Q 0 (f1ZCoordY i))) :
    f1ZEqOn W Q f1ZOne := by
  have a := hq.1
  refine rig.2.2.2.2.1.1 W Q ⟨a.2.1,a.2.2.1,a.1,a.2.2.2.1⟩ hq.2.1 ?_
  intro i
  have y : f1ZIsAnalytic 0 W (f1ZCoordY i) :=
    coh_fibre (coh_f4_coordY (isOpen_univ : IsOpen (univ : Set ℂ)) a.2.1 a.2.2.1 i)
      (mem_univ (0 : ℂ))
  have c := alg.2.2.2.2.2.2.2.2.2.2.1
  have l := alg.2.2.2.2.2.2.2.2.2.2.2
  have xy := c.2.2.2.2.2.2.2.1 W 0 0 Q _ a y
  have aq := c.2.2.2.2.2.2.2.2.1 W 0 Q a
  have e := l.1 W a.2.1 0 0 _ _ Q Q (h i) (fun _ _ _ => rfl)
  have f := l.2.2.1 W 0 0 0 _ _ _ xy aq a
  have g := l.1 W a.2.1 0 0 (f1ZProd 0 0 Q (f1ZCoordY i)) _ _ _
    (fun _ _ _ => rfl) hq.2.2.1
  have u := l.2.2.2.2.1 W 0 _ xy
  intro d x hx
  exact sub_eq_zero.mpr ((e d x hx).trans ((f d x hx).trans ((g d x hx).trans (u d x hx)))).symm

private lemma coh_unique (alg : T_f_1_local_model_v1) (rig : T_f_8_relative_normalized_inner_v1)
    {Br : Set E} {Nr Zr N W : Set F1PhasePt} {r : E → F1PhasePt → F1PhasePt}
    {R : E → F1ZSym → F1ZSym} {t : F1PhasePt → F1PhasePt} {A : F1ZSym → F1ZSym}
    (rev : h912ForwardEdgeV1 Br Nr Zr r R) {p : E} (hp : p ∈ Br)
    (ho : IsOpen N) (hc : f1IsConic N) (hm : MapsTo t W N) (hr : MapsTo t W Zr)
    (ret : ∀ i : Fin 3, f1ZEqOn W (A (R p (f1ZCoordY i))) (f1ZCoordY i))
    {Q : F1ZSym} (hq : g5IsNormalizedUnitary W Q)
    (act : ∀ V, IsOpen V → f1IsConic V → V ⊆ N ∩ N → MapsTo t W V →
      ∀ P, f1ZIsAnalytic 0 V P → f1ZEqOn W (A P) (g5Ad Q 0 (A P))) :
    f1ZEqOn W Q f1ZOne := by
  have v := ho.inter rev.tgtOpen
  have c := coh_inter hc rev.tgtConic
  refine coh_rigid alg rig hq ?_
  intro i
  have y := coh_fibre (coh_f4_coordY rev.paramOpen rev.srcOpen rev.srcConic i) hp
  have z := (rev.sheaf p hp Nr Zr rev.srcOpen rev.srcConic Subset.rfl rev.tgtOpen
    rev.tgtConic Subset.rfl (rev.maps p hp)).2.2.2.2.1 0 _ y
  have q := act (N ∩ Zr) v c (fun _ h => ⟨h.1,h.1⟩) (fun _ h => ⟨hm h,hr h⟩)
    _ (coh_analytic_mono v c inter_subset_right z.1)
  have mult := alg.2.2.2.2.2.2.2.2.2.2.2.1 W hq.1.2.1
  have e := mult 0 0 Q Q _ _ (fun _ _ _ => rfl) (ret i)
  have f := mult 0 0 _ _ (f1ZAdjoint 0 Q) (f1ZAdjoint 0 Q) e (fun _ _ _ => rfl)
  exact fun d x hx => (ret i d x hx).symm.trans ((q d x hx).trans (f d x hx))

end

-- Transfer from the standard family using the actual chart inverses, as in the joined calculus.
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

private theorem jsEq (jets : T_h_5_finite_analytic_jets_v1)
    {Δ : Set E} {Z : Set H3ModQ} {d : ℤ} {v w : E → OpModSec}
    (hΔ : IsOpen Δ) (hZ : IsOpen Z) (hv : h4JointModuleFamilyV1 Δ Z d v)
    (h : ∀ p ∈ Δ, opModEqOn (h1SymbolCone Z) (v p) (w p)) :
    h912JoinedEquationV1 Δ Z d v w :=
  ⟨h,hv,joint_congr hΔ hZ hv (fun p hp a x hx => (h p hp a x hx).symm),eqJets jets hΔ hZ hv h⟩

end
private theorem composeMap {X Y Z : Set H3ModQ} {A B : OpModSec → OpModSec}
    (a : h912JoinedMapV1 X Y A) (b : h912JoinedMapV1 Y Z B) :
    h912JoinedMapV1 X Z (A ∘ B) :=
  ⟨fun d v h => a.1 d _ (b.1 d v h),
    fun d v w hv hw e => a.2 d _ _ (b.1 _ v hv) (b.1 _ w hw) (b.2 _ v w hv hw e)⟩

private theorem oldMap {ι : Type} {O : IndependentOperatorTuple ι} {i j : ι} {X Y : Set H3ModQ}
    (h : OpIsLocallyStandardModuleAtV2 O 0)
    (hxy : OpModOvPair O 0 i j (h1SymbolCone Y) (h1SymbolCone X)) :
    h912JoinedMapV1 X Y (O.tauMod 0 i j) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF,_⟩ := h
  have t := hF _ _ _ _ hxy
  exact ⟨t.2.2.2,t.1⟩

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

private theorem chartMap (hp : p ∈ I.Ω) (ho : IsOpen V1) (hs : V1 ⊆ Metric.ball q I.rV) :
    h912JoinedMapV1 V1 V1 (I.iso p) ∧ h912JoinedMapV1 V1 V1 (I.isoInv p) ∧
    h912JoinedInverseV1 V1 (I.iso p) (I.isoInv p) := by
  have hstd := F.base.locally_standard p (F.base.rootParent_inside c (I.root hp))
  have hc := I.chosen p hp
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 V1 ho hs
  have hw : {pt ∈ (O p.1.1 p.1.2).modDom p.2 (F.base.rootAtlas.index c) |
      (![pt.1.1,pt.1.2] : H3ModQ) ∈ V1} = h1SymbolCone V1 := by
    ext pt
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hstd.1 _).2 pt hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![pt.1.1,pt.1.2] (hs hv) pt.2 hn,hv⟩
  rw [hw] at hl
  obtain ⟨eq,_,_,an,inv,_⟩ := hl
  exact ⟨⟨fun d v hv => (an d v hv).1,fun d v w hv hw e => (eq d v w hv hw e).1⟩,
    ⟨fun d v hv => (an d v hv).2,fun d v w hv hw e => (eq d v w hv hw e).2⟩,
    fun d v hv => (inv d v hv).1⟩
end

set_option maxHeartbeats 1800000 in
/-- Use the inverse arm to test the commutant in the transported
presentation. In the module square cancel on the original source
before transferring equality and the bounds on the open product. -/
theorem S_9_12_chart_coherence_v1_projective_v1_v1
    (alg : T_f_1_local_model_v1) (rig : T_f_8_relative_normalized_inner_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1) (jets : T_h_5_finite_analytic_jets_v1) :
    T_9_12_chart_coherence_v1_projective_v1 := by
  constructor
  · intro E _ _ B Br Ω X J M Z N Nr Zr G Hi Φ Gj Hj r ki φ Aj kj R edge rev
      ho hb hr go gc gz t A ret good
    have ar := edge.transition
    constructor
    · intro p hp q hq ht
      obtain ⟨Δ,W,od,hd,ds,ow,cw,hw,ws,hm⟩ :=
        rect Ω G Zr t ho go gc rev.tgtOpen rev.tgtConic
          (ar.cont.mono (Set.prod_mono hb gz))
          (fun p h x hx => ar.homog p (hb h) x (gz hx)) p hp q hq ht
      exact ⟨Δ,W,hd,hw,od,ds,ow,cw,ws,hm⟩
    intro Δ U hgood
    obtain ⟨od,ds,ou,cu,ug,hm⟩ := hgood
    have db := ds.trans hb
    have uz := ug.trans gz
    have laws := alg.2.2.2.2.2.2.2.2.2.2.2
    have one := alg.2.2.2.2.2.2.2.2.2.2.1.2.1 U ou cu
    have oa := coh_adj alg U
    have left := laws.2.2.2.1 U 0 _ one
    have l := laws.1 U ou 0 0 _ _ f1ZOne f1ZOne oa (fun _ _ _ => rfl)
    have rr := laws.1 U ou 0 0 f1ZOne f1ZOne _ _ (fun _ _ _ => rfl) oa
    have unit : g5IsNormalizedUnitary U f1ZOne :=
      ⟨one,⟨one.1,fun _ _ => by simp [f1ZOne,f1OfDrop,f1DropOne]⟩,
        fun d x hx => (l d x hx).trans (left d x hx),
        fun d x hx => (rr d x hx).trans (left d x hx)⟩
    have an := coh_const od one
    have adj := coh_family_congr (Q := fun _ => f1ZAdjoint 0 f1ZOne) an
      (fun _ _ d x hx => (oa d x hx).symm)
    have b := coh_params ar od db
    have uniq (p : E) (hp : p ∈ Δ) (W : Set F1PhasePt) (wu : W ⊆ U)
        (Q : F1ZSym) (hq : g5IsNormalizedUnitary W Q) :=
      coh_unique (W := W) (t := t p) (A := A p) alg rig rev (hr (ds hp)) ar.srcOpen ar.srcConic
        (fun _ h => ar.maps p (db hp) (uz (wu h))) (fun _ h => hm p hp (wu h))
        (fun i d x hx => ret _ (coh_f4_coordY ho (ar.tgtOpen.inter rev.srcOpen)
          (coh_inter ar.tgtConic rev.srcConic) i) p (ds hp) d x (ug (wu hx))) hq
    refine ⟨an,adj,fun _ _ => unit,?_,?_,?_,?_,?_,?_⟩
    · exact coh_eq jets (coh_family_congr an (fun _ _ d x hx => (unit.2.2.1 d x hx).symm))
        an (fun _ _ => unit.2.2.1)
    · exact coh_eq jets (coh_family_congr an (fun _ _ d x hx => (unit.2.2.2 d x hx).symm))
        an (fun _ _ => unit.2.2.2)
    · refine coh_law jets (fun Λ V W o s v c h w k h' =>
        ar.transport Λ V W o (s.trans db) v c (h.trans inter_subset_left) w k (h'.trans uz)) ?_
      intro p hp V W v c h w k h' map m P hP
      exact coh_ad alg ((ar.sheaf p (db hp) V W v c (h.trans inter_subset_left) w k
        (h'.trans uz) map).2.2.2.2.1 m P hP).1
    · refine coh_law jets (fun Λ V W o s v c h w k h' =>
        edge.left.transport Λ V W o (s.trans db) v c h w k (h'.trans uz)) ?_
      intro p hp V W v c h w k h' map m P hP
      have e := edge.sections p (db hp) V W v c h w k (h'.trans uz) map m P hP
      have a := ((edge.left.sheaf p (db hp) V W v c h w k
        (h'.trans uz) map).2.2.2.2.1 m P hP).1
      have aa := alg.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 W m _ _ a e
      exact fun d x hx => (e d x hx).trans (coh_ad alg aa d x hx)
    · exact fun p hp W _ _ wu Q hq => uniq p hp W wu Q hq
    · intro p hp Bj Sj Uj Vj Wj j hpj hju hnv W hw hwc wu Q hq act
      exact uniq p hp W wu Q hq
        (coh_old_test alg edge b db uz uz (fun _ _ _ _ => rfl) p hp j hpj hju hnv W hw hwc wu Q act)
  · intro k ι V E U C α γ _ _ _ _ _ _ _ a Tin R D L O sites F c d si sj qi qj Bi Bj Ui Uj
      I J P z Q i j tr std Ω Ωi Ti Si Tj X Y χi χj f g f' g' Yi Yj Fi Fj word
      ci oi hi hj ox xi xs oy yj ov openi edge
    have point (p : P) (hp : p ∈ Ω) (m : ℤ) (v : OpModSec)
        (hv : opModIsAnalytic m (h1SymbolCone Y) v) :
        opModIsAnalytic m (h1SymbolCone (Yi p)) (Fi p (tr p v)) ∧
        opModEqOn (h1SymbolCone (Yi p)) (Fi p (tr p v)) (word p (Fj p v)) := by
      have hstd := F.base.locally_standard (z p) (F.base.rootParent_inside c (I.root (hi hp)))
      have tj := oldMap hstd (ov p hp)
      have ii := (chartMap I (hi hp) ox xi).1
      obtain ⟨ej,inv,cancel⟩ := chartMap J (hj hp) oy yj
      obtain ⟨wo,we,_⟩ := openi.2 p hp
      have bb := (ci.fibre p (oi hp) X (Yi p) ox xs wo inter_subset_left we).1
      have total := composeMap bb (composeMap ii tj)
      have ed := (edge.2.1 p hp).2 m _ (ej.1 m v hv)
      have eq := total.2 m _ v (inv.1 m _ (ej.1 m v hv)) hv (cancel m v hv)
      exact ⟨total.1 m _ hv,fun l x hx => ((ed l x hx).trans (eq l x hx)).symm⟩
    refine ⟨point,?_⟩
    intro Δ Z od ds oz dz m v hv input
    have test := (edge.2.2 Δ Z od ds oz dz).1 m _ input
    have eq (p : P) (hp : p ∈ Δ) :
        opModEqOn (h1SymbolCone Z) (Fi p (tr p (v p))) (word p (Fj p (v p))) :=
      fun l x hx => (point p (ds hp) m _ (hv p hp)).2 l x ⟨dz p hp hx.1,hx.2⟩
    exact jsEq jets od oz (joint_congr od oz test.2.1 eq) eq

end ProjectiveTwistorEinsteinGerms.Cards
end
