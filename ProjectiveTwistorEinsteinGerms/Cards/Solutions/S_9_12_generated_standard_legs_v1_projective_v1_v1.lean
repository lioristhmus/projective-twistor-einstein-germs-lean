module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_standard_legs_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_module_action_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology Matrix

-- The reverse operator already acts on the correct parent. Restrict
-- only its parameters and restrict the other operator on both sides.
private theorem turnEdge (rect : T_h_4c2d_joint_conic_rectangle_v1) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
        {B : Set E} {N T L W : Set F1PhasePt}
        {ψ ξ : E → F1PhasePt → F1PhasePt} {kQ kInv : E → F1ZSym → F1ZSym},
      h912InverseEdgeV1 B N T L W ψ ξ kQ kInv →
      (∀ ν ∈ B, ∀ x ∈ L, ψ ν (ξ ν x) = x) →
      ∀ μ ∈ B, ∀ q ∈ L, ξ μ q ∈ W →
      ∃ Δ D, IsOpen Δ ∧ μ ∈ Δ ∧ Δ ⊆ B ∧ IsOpen D ∧ f1IsConic D ∧
        q ∈ D ∧ D ⊆ L ∧ (∀ ν ∈ Δ, MapsTo (ξ ν) D W) ∧
        h912InverseEdgeV1 Δ T L W D ξ ψ kInv kQ := by
  intro E _ _ B N T L W ψ ξ kQ kInv h right μ hm q hq hx
  obtain ⟨Δ,D,od,md,db,oD,cD,qd,dl,into⟩ :=
    rect B L W ξ h.rev.paramOpen h.rev.tgtOpen h.rev.tgtConic h.innerOpen
      h.innerConic h.rev.cont h.rev.homog μ hm q hq hx
  refine ⟨Δ,D,od,md,db,oD,cD,qd,dl,into,?_,?_,h.innerSub,oD,cD,dl,into,
    fun ν hn => right ν (db hn),fun ν hn => h.cancelTgt ν (db hn),?_⟩
  · refine ⟨od,h.rev.srcOpen,h.rev.srcConic,h.rev.tgtOpen,h.rev.tgtConic,
      h.rev.cont.mono (prod_mono db Subset.rfl),fun ν hn => h.rev.homog ν (db hn),
      fun ν hn => h.rev.maps ν (db hn),fun ν hn => h.rev.sheaf ν (db hn),?_⟩
    exact fun Γ X Y og gs => h.rev.transport Γ X Y og (gs.trans db)
  · refine ⟨od,h.rev.tgtOpen,h.rev.tgtConic,h.innerOpen,h.innerConic,
      h.fwd.cont.mono (prod_mono db h.innerSub),
      fun ν hn z hz => h.fwd.homog ν (db hn) z (h.innerSub hz),
      fun ν hn => h.innerMaps ν (db hn),?_,?_⟩
    · intro ν hn X Y ox cx xs oy cy ys
      exact h.fwd.sheaf ν (db hn) X Y ox cx (xs.trans h.revSub) oy cy (ys.trans h.innerSub)
    · intro Γ X Y og gs ox cx xs oy cy ys
      exact h.fwd.transport Γ X Y og (gs.trans db) ox cx (xs.trans h.revSub)
        oy cy (ys.trans h.innerSub)
  · intro ν hn Y Z I oy cy ys oz cz zs oi ci isub
    exact h.cancelSrc ν (db hn) Y Z I oy cy (ys.trans h.revSub)
      oz cz (zs.trans h.innerSub) oi ci (isub.trans dl)

private lemma contactToPhase_scale (y : P9Pt) (t' t : ℂ) (ht' : t' ≠ 0) :
    ((f1ContactToPhase y t').1, (t / t') • (f1ContactToPhase y t').2) =
      f1ContactToPhase y t :=
  Prod.ext rfl (funext fun l => by
    fin_cases l
    · change (t / t') * t' = t
      exact div_mul_cancel₀ t ht'
    · change (t / t') * (t' * y 2) = t * y 2
      rw [← mul_assoc, div_mul_cancel₀ t ht']
    · change (t / t') * (t' * y 3) = t * y 3
      rw [← mul_assoc, div_mul_cancel₀ t ht'])

private lemma h1SymbolCone_conic {V : Set H3ModQ} :
    ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ h1SymbolCone V :=
  fun _ hpt => ⟨hpt.2, fun _ hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩

private lemma h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hp0 : Continuous (fun q : F1PhasePt => q.2 0) := (continuous_apply 0).comp continuous_snd
  have hy0 : Continuous (fun q : F1PhasePt => q.1 0) := (continuous_apply 0).comp continuous_fst
  have hBase : Continuous (fun q : F1PhasePt => h3BaseQ q) :=
    continuous_pi fun j => by
      fin_cases j <;> [exact (continuous_apply 1).comp continuous_fst; exact (continuous_apply 2).comp continuous_fst]
  have hOp0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne (x := (0 : ℂ)).preimage hp0
  have hTh1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 1).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  have hTh2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    (((continuous_apply 2).comp continuous_snd).continuousOn.div hp0.continuousOn (fun _ h => h)).norm
  convert ((hVo.preimage hBase).inter (isOpen_Iio (a := rZ) |>.preimage (continuous_norm.comp hy0))).inter
    ((hTh1.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh))).inter
      (hTh2.isOpen_inter_preimage hOp0 (isOpen_Iio (a := rTh)))) using 1
  ext q; simp [h3Tube, and_left_comm, and_assoc]

private lemma h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private theorem tubeMono {X Y : Set H3ModQ} {z h z' h' : ℝ} (hv : X ⊆ Y)
    (hz : z ≤ z') (hh : h ≤ h') : h3Tube X z h ⊆ h3Tube Y z' h' :=
  fun _ hp => ⟨hp.1,hv hp.2.1,hp.2.2.1.trans_le hz,hp.2.2.2.1.trans_le hh,hp.2.2.2.2.trans_le hh⟩

private theorem h4c2_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (heq : opModEqOn W v1 v2) : opModIsAnalytic d W v2 := by
  have hEqH3 : ∀ r, ∀ qt ∈ opModToH3Set W,
      h3ModPiece (opModToH3Form d v2) r qt = h3ModPiece (opModToH3Form d v1) r qt :=
    fun r qt hqt => (heq (d - r) _ hqt).symm
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hv1.1 k hk pt hpt,
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hv1.2.1.mem_nhds hqt,
          fun z hz => (hEqH3 r z hz).symm⟩),
      fun qt hqt c hc => by
        rw [hEqH3 r _ (hv1.2.2.1 qt hqt c hc), hEqH3 r qt hqt]
        exact (hv1.2.2.2.2.1 r).2 qt hqt c hc⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv1.2.2.2.2.2 K hKc hKW
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖h3ModPiece (opModToH3Form d v2) r qt‖ ≤ _
        rw [hEqH3 r qt (hKW hqt)]; exact hbd r qt hqt⟩⟩

-- A positive transverse radius is obtained at the retained axis, not
-- from an arbitrary pair of conic opens with an empty intersection.
private lemma smallTube {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set F1PhasePt}
    {q₀ : H3ModQ} (hVo : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hq₀ : q₀ ∈ V) (oW : IsOpen W) (cW : f1IsConic W)
    (hW : h1ChosenStraighteningAxisV1 q₀ 1 ∈ W) :
    ∃ (Z : Set H3ModQ) (a b : ℝ), IsOpen Z ∧ IsPreconnected Z ∧ q₀ ∈ Z ∧ Z ⊆ V ∧
      0 < a ∧ a ≤ rZ ∧ 0 < b ∧ b ≤ rTh ∧ h3Tube Z a b ⊆ W := by
  let pt₀ : F1PhasePt := (![0, q₀ 0, q₀ 1], ![1, 0, 0])
  obtain ⟨ε, hε, hBε⟩ := Metric.isOpen_iff.mp oW pt₀ hW
  obtain ⟨ρV, hρV, hBV⟩ := Metric.isOpen_iff.mp hVo q₀ hq₀
  let ρ : ℝ := min (ε / 2) ρV
  let rZ' : ℝ := min (ε / 2) rZ
  let rTh' : ℝ := min (ε / 2) rTh
  refine ⟨ball q₀ ρ, rZ', rTh', isOpen_ball, (convex_ball q₀ ρ).isPreconnected,
    mem_ball_self (lt_min (by linarith) hρV),
    (Metric.ball_subset_ball (min_le_right _ _)).trans hBV,
    lt_min (by linarith) hrZ, min_le_right _ _, lt_min (by linarith) hrTh, min_le_right _ _,
    fun pt hpt => ?_⟩
  have h1 : (pt.1, (pt.2 0)⁻¹ • pt.2) ∈ Metric.ball pt₀ ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).mpr fun j => ?_
      fin_cases j
      · simpa [pt₀] using lt_trans (lt_of_lt_of_le hpt.2.2.1 (min_le_left _ _)) (by linarith)
      · have hq : dist (h3BaseQ pt) q₀ < ρ := Metric.mem_ball.mp hpt.2.1
        rw [dist_eq_norm] at hq
        simpa [pt₀, h3BaseQ] using
          lt_trans (lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm (h3BaseQ pt - q₀) 0) hq) (min_le_left _ _)) (by linarith)
      · have hq : dist (h3BaseQ pt) q₀ < ρ := Metric.mem_ball.mp hpt.2.1
        rw [dist_eq_norm] at hq
        simpa [pt₀, h3BaseQ] using
          lt_trans (lt_of_lt_of_le (lt_of_le_of_lt (norm_le_pi_norm (h3BaseQ pt - q₀) 1) hq) (min_le_left _ _)) (by linarith)
    · rw [dist_eq_norm]
      refine (pi_norm_lt_iff hε).mpr fun j => ?_
      fin_cases j
      · simpa [pt₀, inv_mul_cancel₀ hpt.1] using hε
      · simpa [pt₀, inv_mul_eq_div] using lt_trans (lt_of_lt_of_le hpt.2.2.2.1 (min_le_left _ _)) (by linarith)
      · simpa [pt₀, inv_mul_eq_div] using lt_trans (lt_of_lt_of_le hpt.2.2.2.2 (min_le_left _ _)) (by linarith)
  have h2 := cW _ (hBε h1) (pt.2 0) hpt.1
  have hEq : pt.2 0 • (pt.2 0)⁻¹ • pt.2 = pt.2 := funext fun j => by
    simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hpt.1]
  change (pt.1,pt.2 0 • (pt.2 0)⁻¹ • pt.2) ∈ W at h2
  simpa only [hEq] using h2

private lemma h4c2c_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq),
    hVo, hVc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
    fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hVU)⟩

private theorem aaPin {out : SameRootedGeneratedOperator}
    (root : H4OriginalRootAtEndpointV1 (α := Fin out.n) out.tuple 0)
    (hPin : ∃ hk : root.keep = sameSourceKeep out.tuple, hk ▸ root.atlas = out.root)
    (hX : ∀ i, out.root.index i = i ∧ out.root.X i = univ ∧
      out.root.V i = {q | sameSourceKeep out.tuple 0 i q}) :
    ∀ i, root.atlas.index i = i ∧ root.atlas.X i = univ ∧
      root.atlas.V i = {q | sameSourceKeep out.tuple 0 i q} := by
  obtain ⟨hk,ha⟩ := hPin
  cases root with
  | mk keep A _ _ _ _ _ _ =>
    change keep = sameSourceKeep out.tuple at hk
    subst keep
    change A = out.root at ha
    subst A
    exact hX

-- The new inner domain is obtained at height one on the old side.
-- The old point of height t has standard height c*t, with no sign choice.
private theorem markedTurn (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B : Set E} {N L W : Set F1PhasePt} {V : Set H3ModQ} {a b : ℝ}
    {ψ ξ : E → F1PhasePt → F1PhasePt} {kQ kInv : E → F1ZSym → F1ZSym}
    (edge : h912InverseEdgeV1 B N (h3Tube V a b) L W ψ ξ kQ kInv)
    (right : ∀ ν ∈ B, ∀ x ∈ N, ψ ν (ξ ν x) = x)
    {μ : E} (hm : μ ∈ B) {q : H3ModQ} (ov : IsOpen V) (mq : q ∈ V)
    (ha : 0 < a) (hb : 0 < b) {y : P9Pt} {c : ℂ} (hc : c ≠ 0)
    (centers : ∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q t ∈ W ∧
      f1ContactToPhase y t ∈ L)
    (axis : ∀ t : ℂ, t ≠ 0 →
      ψ μ (h1ChosenStraighteningAxisV1 q t) = f1ContactToPhase y (c⁻¹ * t)) :
    ∃ (Δ : Set E) (D : Set F1PhasePt) (Z : Set H3ModQ) (s t : ℝ),
      IsOpen Δ ∧ μ ∈ Δ ∧ Δ ⊆ B ∧ IsOpen D ∧ f1IsConic D ∧ D ⊆ L ∧
      h912InverseEdgeV1 Δ (h3Tube V a b) L W D ξ ψ kInv kQ ∧
      (∀ r : ℂ, r ≠ 0 →
        let x := f1ContactToPhase y r
        x ∈ D ∧ ξ μ x ∈ W ∧ ξ μ x = h1ChosenStraighteningAxisV1 q (c * r)) ∧
      IsOpen Z ∧ q ∈ Z ∧ Z ⊆ V ∧ 0 < s ∧ s ≤ a ∧ 0 < t ∧ t ≤ b ∧
      h3Tube Z s t ⊆ W ∧ MapsTo (ψ μ) (h3Tube Z s t) D := by
  have back (r : ℂ) (hr : r ≠ 0) :
      ξ μ (f1ContactToPhase y r) = h1ChosenStraighteningAxisV1 q (c * r) := by
    have ee := edge.left μ hm _ (edge.innerSub (centers _ (mul_ne_zero hc hr)).1)
    rwa [axis _ (mul_ne_zero hc hr), inv_mul_cancel_left₀ hc] at ee
  have hx : ξ μ (f1ContactToPhase y 1) ∈ W := by
    rw [back 1 one_ne_zero]
    exact (centers _ (mul_ne_zero hc one_ne_zero)).1
  obtain ⟨Δ,D,od,md,db,oD,cD,qd,dl,into,reversed⟩ :=
    turnEdge rect edge (fun ν hn x hx => right ν hn x (edge.revSub hx))
      μ hm _ (centers _ one_ne_zero).2 hx
  have all (r : ℂ) (hr : r ≠ 0) : f1ContactToPhase y r ∈ D := by
    have h := cD _ qd (r / 1) (div_ne_zero hr one_ne_zero)
    rw [contactToPhase_scale y 1 r one_ne_zero] at h
    exact h
  let U := W ∩ ψ μ ⁻¹' D
  have cont : ContinuousOn (ψ μ) W :=
    reversed.rev.cont.comp (f := fun x : F1PhasePt => (μ, x))
      (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨md,hx⟩)
  have ou : IsOpen U := cont.isOpen_inter_preimage edge.innerOpen oD
  have cu : f1IsConic U := by
    intro x hx r hr
    refine ⟨edge.innerConic x hx.1 r hr,?_⟩
    change ψ μ (x.1,r • x.2) ∈ D
    rw [reversed.rev.homog μ md x hx.1 r hr]
    exact cD _ hx.2 _ hr
  have hu : h1ChosenStraighteningAxisV1 q 1 ∈ U := by
    refine ⟨(centers 1 one_ne_zero).1,?_⟩
    change ψ μ (h1ChosenStraighteningAxisV1 q 1) ∈ D
    rw [axis 1 one_ne_zero]
    exact all _ (mul_ne_zero (inv_ne_zero hc) one_ne_zero)
  obtain ⟨Z,s,t,oz,_,mz,zv,hs,ls,ht,lt,sub⟩ := smallTube ov ha hb mq ou cu hu
  exact ⟨Δ,D,Z,s,t,od,md,db,oD,cD,dl,reversed,
    fun r hr => ⟨all r hr,into μ md (all r hr),back r hr⟩,
    oz,mz,zv,hs,ls,ht,lt,fun _ h => (sub h).1,fun _ h => (sub h).2⟩

-- Work on the actual common module cone X from the comparison.
-- Cancellation is needed on a subtube over X, not on all of Ws.
private theorem transferFrame (alg : T_h_4b2a_linear_and_sheaf_mod_v1)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {O : IndependentOperatorTuple ι} {i : ι} {w : ℂ × ℂ}
    {Δ : Set E} {μ : E} {L Ws D Y C : Set F1PhasePt}
    {V X : Set H3ModQ} {a b s t : ℝ}
    {ψ ξ : E → F1PhasePt → F1PhasePt} {kQ kInv : E → F1ZSym → F1ZSym}
    {F' G' : OpModSec → OpModSec}
    (ch : H1ChosenStraighteningV1 O 0 i w V a b (ψ μ) (kQ μ) F' G')
    (edge : h912InverseEdgeV1 Δ (h3Tube V a b) L Ws D ξ ψ kInv kQ) (hm : μ ∈ Δ)
    (nonzero : ∀ j, ∀ pt ∈ O.modDom 0 j, pt.2 ≠ 0) (sub : D ⊆ O.UOp i)
    (oX : IsOpen X) (xv : X ⊆ V) (hs : 0 < s) (ls : s ≤ a) (ht : 0 < t) (lt : t ≤ b)
    (sw : h3Tube X s t ⊆ Ws) (maps : MapsTo (ψ μ) (h3Tube X s t) D)
    (cs : C ⊆ Ws) (act : h912RechartedModuleV1 O 0 i (kInv μ) Y C (h1SymbolCone X))
    {Xt : Set ((ℂ × ℂ) × ℂ)} {cmp Rv : OpModSec → OpModSec}
    {target : F1ZSym → OpModSec → OpModSec} {KOp : F1ZSym → F1ZSym}
    (congrCmp : ∀ d f g, opModIsAnalytic d (h1SymbolCone X) f →
      opModIsAnalytic d (h1SymbolCone X) g → opModEqOn (h1SymbolCone X) f g →
      opModEqOn Xt (cmp f) (cmp g))
    (hf : ∀ d f, opModIsAnalytic d (h1SymbolCone X) f →
      opModIsAnalytic d Xt (cmp f) ∧ opModEqOn (h1SymbolCone X) (Rv (cmp f)) f ∧
      ∀ m B, f1ZIsAnalytic m C B →
        opModEqOn Xt (cmp (h912RechartActV1 O 0 i (kInv μ) B f)) (target (KOp B) (cmp f)))
    (hr : ∀ d f, opModIsAnalytic d Xt f →
      opModIsAnalytic d (h1SymbolCone X) (Rv f) ∧ opModEqOn Xt (cmp (Rv f)) f ∧
      ∀ m B, f1ZIsAnalytic m C B →
        opModEqOn (h1SymbolCone X) (Rv (target (KOp B) f))
          (h912RechartActV1 O 0 i (kInv μ) B (Rv f))) :
    let Xi := h1SymbolCone X
    let fwd := cmp ∘ G'
    let back := F' ∘ Rv
    (∀ d f, opModIsAnalytic d Xi f →
      opModIsAnalytic d Xt (fwd f) ∧ opModEqOn Xi (back (fwd f)) f ∧
      ∀ m B, f1ZIsAnalytic m Ws B →
        opModEqOn Xt (fwd (opStdModAct m d B f)) (target (KOp B) (fwd f))) ∧
    ∀ d f, opModIsAnalytic d Xt f →
      opModIsAnalytic d Xi (back f) ∧ opModEqOn Xt (fwd (back f)) f ∧
      ∀ m B, f1ZIsAnalytic m Ws B →
        opModEqOn Xi (back (target (KOp B) f)) (opStdModAct m d B (back f)) := by
  intro Xi fwd back
  let U := h3Tube X s t
  let A := h912RechartActV1 O 0 i (kInv μ)
  have ou : IsOpen U := h3Tube_open oX _ _
  have cu : f1IsConic U := h3Tube_conic _ _ _
  have oi : IsOpen Xi := act.lift.2.2.2.1
  have cw := edge.rev.tgtConic
  have ow := edge.rev.tgtOpen
  have od := edge.innerOpen
  have cd := edge.innerConic
  have sd := edge.innerSub
  have wd := edge.innerMaps μ hm
  have now := ch.2.2.2.2.2.2.2.2.2.2.2.2 X oX xv
  have cone : {pt ∈ O.modDom 0 i | (![pt.1.1,pt.1.2] : H3ModQ) ∈ X} = Xi := by
    ext pt
    constructor
    · rintro ⟨hx,hx'⟩
      exact ⟨hx',nonzero i pt hx⟩
    · exact fun h => ⟨act.lift.2.2.2.2.2.1 h,h.1⟩
  rw [cone] at now
  have reg := now.2.2.2.1
  have inv := now.2.2.2.2.1
  have useAct := now.2.2.2.2.2 D s t hs ls ht lt od cd sub maps
  have law := alg.2.2.1 U Xi ou cu oi h1SymbolCone_conic
    (fun _ hx => ⟨hx.2,hx.1,by simpa using hs,by simpa using ht,by simpa using ht⟩)
  have rest {m : ℤ} {B : F1ZSym} (h : f1ZIsAnalytic m Ws B) :
      f1ZIsAnalytic m C B := h4c2c_f1ZIsAnalytic_mono act.newOpen act.newConic cs h
  have key (m d : ℤ) (B : F1ZSym) (f g : OpModSec) (hb : f1ZIsAnalytic m Ws B)
      (hf : opModIsAnalytic d Xi f) (hg : opModIsAnalytic d Xi g)
      (he : opModEqOn Xi (F' f) g) :
      opModEqOn Xi (F' (A B f)) (opStdModAct m d B g) := by
    have old := edge.fwd.sheaf μ hm Ws D ow cw edge.revSub od cd sd wd
    have std := edge.rev.sheaf μ hm D U od cd sd ou cu sw maps
    have ha := (old.2.2.2.2.1 m B hb).1
    have hq := (std.2.2.2.2.1 m _ ha).1
    have hu := h4c2c_f1ZIsAnalytic_mono ou cu sw hb
    have cancel := edge.cancelSrc μ hm Ws D U ow cw edge.revSub od cd sd
      ou cu sw sw wd maps m B hb
    have hfg := (reg d f hf).1
    have ge := law.1 m d _ _ _ _ hq hu hfg hg cancel he
    have eg := alg.1.2.2 X s t Xi m d _ _ oX hs ht oi (fun _ h => ⟨h.2,h.1⟩) hq hfg
    have ef := alg.1.2.2 X s t Xi m d B g oX hs ht oi (fun _ h => ⟨h.2,h.1⟩) hu hg
    exact fun n q hq => (useAct m d _ f ha hf n q hq).trans
      ((eg n q hq).symm.trans ((ge n q hq).trans (ef n q hq)))
  constructor
  · intro d f h
    have hg := (reg d f h).2
    obtain ⟨fo,io,semi⟩ := hf d _ hg
    have ie := (now.1 d _ _ (hr d _ fo).1 hg io).1
    refine ⟨fo,fun n q hq => (ie n q hq).trans ((inv d f h).2 n q hq),?_⟩
    intro m B hb
    have ho := act.filtered m d B _ (rest hb) hg
    have e := key m d B (G' f) f hb hg h (inv d f h).2
    have hao := (reg _ _ ho).1
    have hstd := h4c2_opModIsAnalytic_congr hao e
    have e1 := (now.1 _ _ _ hao hstd e).2
    have e2 : opModEqOn Xi (G' (opStdModAct m d B f)) (A B (G' f)) :=
      fun n q hq => (e1 n q hq).symm.trans ((inv _ _ ho).1 n q hq)
    have e3 := congrCmp _ _ _ (reg _ _ hstd).2 ho e2
    exact fun n q hq => (e3 n q hq).trans (semi m B (rest hb) n q hq)
  · intro d f h
    obtain ⟨hrv,io,semi⟩ := hr d f h
    have hb := (reg d _ hrv).1
    have ie := congrCmp d _ _ (reg d _ hb).2 hrv (inv d _ hrv).1
    refine ⟨hb,fun n q hq => (ie n q hq).trans (io n q hq),?_⟩
    intro m B hB
    have ho := act.filtered m d B _ (rest hB) hrv
    have e := key m d B (Rv f) (F' (Rv f)) hB hrv hb (fun _ _ _ => rfl)
    have e1 := semi m B (rest hB)
    have hrv' := h4c2_opModIsAnalytic_congr ho (v2 := Rv (target (KOp B) f))
      (fun n q hq => (e1 n q hq).symm)
    have e2 := (now.1 _ _ _ hrv' ho e1).1
    exact fun n q hq => (e2 n q hq).trans (e n q hq)

-- The old root is fixed before choosing a comparison leg. The
-- auxiliary refinements are those of its actual directed reading.
private theorem readTube (alg : T_h_4b2a_linear_and_sheaf_mod_v1)
    {N d : ℕ} {Λ : ℂ} {O : IndependentOperatorTuple (Fin N)}
    {I : IndependentOperatorTuple (Fin d)} {L : J6eFixedMarkLegData Λ O I}
    {h : CalibratedAffineHom (Fin N) (Fin d)} {g : CalibratedAffineHom (Fin d) (Fin N)}
    {root : H4OriginalRootAtEndpointV1 (α := Fin N) O 0}
    {other : H4OriginalRootAtEndpointV1 (α := Fin d) I 0}
    (op : Fin N → Fin N → F1ZSym → F1ZSym) (hOp : ∀ i j, O.phiOp i j = op i j)
    (hX : ∀ i, root.atlas.index i = i ∧ root.atlas.X i = univ ∧
      root.atlas.V i = {q | sameSourceKeep O 0 i q})
    (nonzero : ∀ j, ∀ pt ∈ O.modDom 0 j, pt.2 ≠ 0)
    {i : Fin N} {w : ℂ × ℂ} (hw : (w,(1 : ℂ)) ∈ O.modDom 0 i)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Δ : Set E} {μ : E} {L₀ Ws D₀ : Set F1PhasePt}
    {V V₀ : Set H3ModQ} {a b s t : ℝ}
    {ψ ξ : E → F1PhasePt → F1PhasePt} {kQ kInv : E → F1ZSym → F1ZSym}
    {F' G' : OpModSec → OpModSec}
    (ch : H1ChosenStraighteningV1 O 0 i w V a b (ψ μ) (kQ μ) F' G')
    (edge : h912InverseEdgeV1 Δ (h3Tube V a b) L₀ Ws D₀ ξ ψ kInv kQ) (hm : μ ∈ Δ)
    (sub : D₀ ⊆ O.UOp i) (md : f1ContactToPhase (h912LegCoordV1 O i w) 1 ∈ D₀)
    (ov : IsOpen V₀) (mv : (![w.1,w.2] : H3ModQ) ∈ V₀) (vv : V₀ ⊆ V)
    (hs : 0 < s) (ls : s ≤ a) (ht : 0 < t) (lt : t ≤ b)
    (sw : h3Tube V₀ s t ⊆ Ws) (maps : MapsTo (ψ μ) (h3Tube V₀ s t) D₀)
    (hLeg : Thm912RealizedLegAtV1 Λ O I h g root other L) :
    let ξ₀ := ξ μ
    let ψ₀ := ψ μ
    let A₀ := kInv μ
    let k₀ := kQ μ
    ∃ (hTo0 : L.cTo.affHom.base 0 = 0),
    ∃ (p : ℕ) (R S : IndependentOperatorTuple (Fin p))
      (outer : Fin p → Fin L.m) (mid : Fin p → Fin L.n)
      (W : Fin L.m → Set P9Pt) (Z : Fin L.n → Set P9Pt)
      (P Q : Fin L.m → Fin L.n → F1ZSym) (UR US : Fin p → Fin p → F1ZSym)
      (TR TS : Fin p → Fin p → Fin p → Fin p → F1ZSym),
      let cR : OpPhysicalComparison (Fin p) (Fin p) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine R), 1,
          fun a b q => L.cFrom.kOp (mid b) (outer b) (L.cTo.kOp (outer a) (mid b) q), TR,
          fun a b v => L.cFrom.FMod (mid b) (outer b) (L.cTo.FMod (outer a) (mid b) v)⟩
      let cS : OpPhysicalComparison (Fin p) (Fin p) :=
        ⟨idCalibratedAffineHom (opToCalibratedAffine S), 1,
          fun a b q => L.cTo.kOp (outer b) (mid b) (L.cFrom.kOp (mid a) (outer b) q), TS,
          fun a b v => L.cTo.FMod (outer b) (mid b) (L.cFrom.FMod (mid a) (outer b) v)⟩
      IsOpFiniteRefinementV2 L.srcObj R outer ∧ IsOpFiniteRefinementV2 L.tgtObj S mid ∧
      OpNormalizedCompIsoV2 R R (h4IdOpComparison R 1) cR UR ∧
      OpNormalizedCompIsoV2 S S (h4IdOpComparison S 1) cS US ∧
      ∃ (a b : Fin p) (u v : ℂ × ℂ),
        let j := outer a
        let k := mid b
        let l := L.srcRef j
        let cmp := L.cTo.FMod j k ∘ O.tauMod 0 l i
        let KOp := L.cTo.kOp j k ∘ op l i ∘ A₀
        let fwd := cmp ∘ G'
        let read := h912LegReadingV1 O L.srcObj L.tgtObj L.srcRef L.cTo L.cFrom
          L.N1 (hTo0.symm ▸ L.N2) W Z i j k w u v R S cR cS UR US a b (P j k) (Q j k)
        P1P1Same (O.modPatch i).1 (O.modPatch i).2 w
          (L.srcObj.modPatch j).1 (L.srcObj.modPatch j).2 u ∧
        h912ActualPhasePairV1 L.srcObj L.tgtObj L.cTo L.cFrom W Z j k u v ∧
        h912ActualIdentityV1 R cR UR a u ∧ h912ActualIdentityV1 S cS US b v ∧
        h912ActualLabelV1 O L.srcObj L.srcRef i j w u ∧
        read (O.OOp i l) (O.OOp i l) id id id id ∧
        read Ws D₀ ξ₀ ψ₀ A₀ k₀ ∧
        ∀ X₀ ∈ 𝓝 (![w.1,w.2] : H3ModQ), ∀ Z₀ ∈ 𝓝 (![u.1,u.2] : H3ModQ),
        ∀ K₀ ∈ 𝓝 (![v.1,v.2] : H3ModQ),
        ∃ (Y C M T : Set F1PhasePt) (X Z' K : Set H3ModQ) (Rv : OpModSec → OpModSec),
          let Xi := h1SymbolCone X
          let Xl := h1SymbolCone Z'
          let Xt := h1SymbolCone K
          let back := F' ∘ Rv
          (![w.1,w.2] : H3ModQ) ∈ X ∧ (![u.1,u.2] : H3ModQ) ∈ Z' ∧
          (![v.1,v.2] : H3ModQ) ∈ K ∧ IsOpen X ∧ IsOpen Z' ∧ IsOpen K ∧
          X ⊆ X₀ ∧ Z' ⊆ Z₀ ∧ K ⊆ K₀ ∧ X ⊆ V₀ ∧
          (∀ t : ℂ, t ≠ 0 →
            let q := f1ContactToPhase (h912LegCoordV1 O i w) t
            q ∈ Y ∧ ξ₀ q ∈ C ∧ f1ContactToPhase (h912LegCoordV1 L.srcObj j u) t ∈ M ∧
            f1ContactToPhase (h912LegCoordV1 L.tgtObj k v) t ∈ T) ∧
          Y ⊆ D₀ ∧ Y ⊆ O.OOp i l ∧ IsOpen C ∧ f1IsConic C ∧ C ⊆ Ws ∧
          MapsTo ξ₀ Y C ∧ MapsTo ψ₀ C Y ∧
          OpModDomLiftsInto O 0 i Y Xi ∧ OpModDomLiftsInto O 0 l M Xl ∧
          OpModDomLiftsInto L.srcObj 0 j M Xl ∧ OpModDomLiftsInto L.tgtObj 0 k T Xt ∧
          OpModOvPair O 0 l i Xi Xl ∧ OpModOvPair O 0 i l Xl Xi ∧
          OpCompModBiPair L.srcObj L.tgtObj L.cTo.affHom j k Xl Xt ∧
          h912RechartedModuleV1 O 0 i A₀ Y C Xi ∧
          (∀ m B, f1ZIsAnalytic m C B → f1ZIsAnalytic m T (KOp B)) ∧
          (∀ d f, opModIsAnalytic d Xi f →
            opModIsAnalytic d Xt (cmp f) ∧ opModEqOn Xi (Rv (cmp f)) f) ∧
          (∀ d f, opModIsAnalytic d Xt f →
            opModIsAnalytic d Xi (Rv f) ∧ opModEqOn Xt (cmp (Rv f)) f) ∧
          (∀ d f, opModIsAnalytic d Xi f →
            opModIsAnalytic d Xt (fwd f) ∧ opModEqOn Xi (back (fwd f)) f ∧
            ∀ m B, f1ZIsAnalytic m Ws B →
              opModEqOn Xt (fwd (opStdModAct m d B f)) (L.tgtObj.modAct 0 k (KOp B) (fwd f))) ∧
          ∀ d f, opModIsAnalytic d Xt f →
            opModIsAnalytic d Xi (back f) ∧ opModEqOn Xt (fwd (back f)) f ∧
            ∀ m B, f1ZIsAnalytic m Ws B →
              opModEqOn Xi (back (L.tgtObj.modAct 0 k (KOp B) f)) (opStdModAct m d B (back f)) := by
  intro ξ₀ ψ₀ A₀ k₀
  obtain ⟨hTo0,_,oriented⟩ := hLeg.1.2.2.2.2
  obtain ⟨p,R,S,outer,mid,W,Z,P,Q,UR,US,TR,TS,windows⟩ := oriented.2.2.2.2
  have normalized := windows.2.2.2.2.2.2.2
  have angles := normalized.2.2.2.2.2.2
  obtain ⟨a₁,b₁,u,v,point⟩ := angles (O.modPatch i).1 (O.modPatch i).2 w
  have marks := point.2.2.2.2.2.2
  have allSrc := marks.2.2.2.1
  obtain ⟨hi,hbase,hangle⟩ := hX i
  have h0 : (0 : MPt) ∈ root.atlas.X i := hbase.symm ▸ mem_univ _
  have hq : (![w.1,w.2] : H3ModQ) ∈ root.atlas.V i := by
    rw [hangle]
    exact hw
  have hs' : P1P1Same (O.modPatch i).1 (O.modPatch i).2 w
      (O.modPatch (root.atlas.index i)).1 (O.modPatch (root.atlas.index i)).2 w := by
    rw [hi]
    exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have hrr := allSrc i ![w.1,w.2] h0 hq hs'
  rw [hi] at hrr
  obtain ⟨label,_,identity,useEdge⟩ := hrr
  have reading := useEdge edge μ hm md
  refine ⟨hTo0,p,R,S,outer,mid,W,Z,P,Q,UR,US,TR,TS,windows.1,windows.2.1,
    normalized.1,normalized.2.1,a₁,b₁,u,v,point.1,point.2.2.2.1,
    marks.1,marks.2.1,label,identity,reading,?_⟩
  intro X₀ hx₀ Z₀ hu₀ K₀ hv₀
  obtain ⟨Y,C,M,T,X,Z',K,_,atPoint⟩ :=
    reading (X₀ ∩ V₀) (inter_mem hx₀ (ov.mem_nhds mv)) Z₀ hu₀ K₀ hv₀
  have into := atPoint.2.2.2.2.2.2
  have phases := into.2.2
  have roundtrip := phases.2.2.2.2.2
  have coord := roundtrip.2.2.2.2.2
  have small := coord.2.2.2.2.2.2
  have lifts := small.2.2.2
  have pairs := lifts.2.2.2.2
  have labels := pairs.2.2.2
  have parent := labels.2.2.2.2.2.2
  have operators := parent.2.2.2
  have units := operators.2.2.2.2
  have actions := units.2.2.2.2
  have hop := actions.1
  have act := actions.2.1
  have oX := coord.2.2.2.1
  have sC := atPoint.2.2.2.2.2.1
  obtain ⟨Fv,Tv,iso⟩ := actions.2.2.2.2.2.2
  have hfwd := iso.2.2.2.1
  have hback := iso.2.2.2.2.1
  have xv : X ⊆ V₀ := small.1.trans inter_subset_right
  have laws := iso.2.2.2.2.2 _ _ _ pairs.1 pairs.2.1 pairs.2.2.1
  have congrCmp := laws.1
  refine ⟨Y,C,M,T,X,Z',K,Tv ∘ Fv,coord.1,coord.2.1,coord.2.2.1,oX,
    coord.2.2.2.2.1,coord.2.2.2.2.2.1,small.1.trans inter_subset_left,small.2.1,small.2.2.1,xv,
    atPoint.1,atPoint.2.1,atPoint.2.2.1,atPoint.2.2.2.1,atPoint.2.2.2.2.1,sC,
    into.1,into.2.1,lifts.1,lifts.2.1,lifts.2.2.1,lifts.2.2.2.1,
    pairs.1,pairs.2.1,pairs.2.2.1,act,?_,laws.2.2.1,laws.2.2.2,?_⟩
  · rw [← hOp (L.srcRef (outer a₁)) i]
    exact fun m B hb => (hop m B hb).2.1
  · rw [← hOp (L.srcRef (outer a₁)) i]
    have uu := tubeMono xv (le_refl s) (le_refl t)
    refine transferFrame alg ch edge hm nonzero sub oX (xv.trans vv) hs ls ht lt
      (uu.trans sw) (fun _ h => maps (uu h)) sC act congrCmp ?_ hback
    intro d f h
    obtain ⟨_,ha,_,he,_,_,_,sem⟩ := hfwd d f h
    exact ⟨ha,he,fun m B hb => (sem m B hb).2⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
/-- Turn the stored quantization at the same old angle and read the
actual comparisons in its fixed pair of module frames. -/
theorem S_9_12_generated_standard_legs_v1_projective_v1_v1
    (source : T_9_12_generated_module_action_v1_projective_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (alg : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_9_12_generated_standard_legs_v1_projective_v1 := by
  refine ⟨turnEdge rect,?_⟩
  intro P src Can β hOld hShared k a ha u v pick B D Ω E M sector U A Φ Ψ H b φ G C f
  obtain ⟨hΩ,hKept,hμ,hTriple,hAt⟩ := source src Can β hOld hShared a ha u v
  refine ⟨hΩ,hKept,hμ,hTriple,?_⟩
  intro p hp out O R S Y μ Λ E' μ₀ y Z₀ J L d lift laws
  obtain ⟨metric,C₀,n,C₁,ref,ref',patch,frame,data⟩ := hAt p hp
  refine ⟨metric,C₀,n,C₁,ref,ref',patch,frame,?_⟩
  intro r op pair leg onTube
  have da1 := data.2.2.2.2.2
  have da2 := da1.2.2.2.2.2
  have da3 := da2.2.2.2.2.2
  have da4 := da3.2.2.2.2.2
  have da5 := da4.2.2.2.2.2
  have hIXV := da1.1
  have hOp := da3.2.2.1
  have hPoint := da4.2.2.2.2.1
  refine ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1,data.2.2.2.2.1,
    da1.1,da1.2.1,da1.2.2.1,da1.2.2.2.1,da1.2.2.2.2.1,
    da2.1,da2.2.1,da2.2.2.1,da2.2.2.2.1,da2.2.2.2.2.1,
    da3.1,da3.2.1,da3.2.2.1,da3.2.2.2.1,da3.2.2.2.2.1,
    da4.1,da4.2.1,da4.2.2.1,da4.2.2.2.1,da5.1,
    da5.2.1,?_⟩
  obtain ⟨hInd,root,pinned⟩ := da5.2.2
  have hPin := pinned.1
  have hRho := pinned.2.2.2.2.1
  have relative := pinned.2.2.2.2.2
  obtain ⟨s,paths⟩ := relative.2.2
  have hBeta := paths.2.1
  refine ⟨hInd,root,hPin,pinned.2.1,pinned.2.2.1,pinned.2.2.2.1,hRho,
    relative.1,relative.2.1,s,paths.1,hBeta,paths.2.2.1,paths.2.2.2,?_⟩
  intro Can0 i w hw σ
  have hX := aaPin (out := out) root hPin hIXV
  have nonzero : ∀ j, ∀ pt ∈ O.modDom 0 j, pt.2 ≠ 0 := by
    obtain ⟨_,hN,_,hM,_⟩ := hInd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hO : OpIsLocallyStandardModuleAtV2 O 0 := hM _ (mem_of_mem_nhds hN)
    exact fun j pt ht => ((hO.1 j).2 pt ht).1
  obtain ⟨V,a₁,b₁,φ₁,A₁,F₁,G₁,K,initial⟩ := hPoint i w hw
  refine ⟨V,a₁,b₁,φ₁,A₁,F₁,G₁,K,?_⟩
  intro g h
  have in1 := initial.2.2.2.2
  have in2 := in1.2.2.2.2
  refine ⟨initial.1,initial.2.1,initial.2.2.1,initial.2.2.2.1,in1.1,
    in1.2.1,in1.2.2.1,in1.2.2.2.1,in2.1,in2.2.1,
    in2.2.2.1,in2.2.2.2.1,?_⟩
  intro q₀ valid
  have chart := in2.2.2.2.2.2
  refine ⟨in2.2.2.2.2.1,?_⟩
  intro I z hz τ K₀ Φ₀ Φ₁ c ψ ξ
  obtain ⟨angle,axis,atW,B',ρ,a',b',N,L',W,kQ,kInv,packet⟩ := chart I z hz
  refine ⟨angle,axis,atW,B',ρ,a',b',N,L',W,kQ,kInv,?_⟩
  intro V' T
  have pa1 := packet.2.2.2.2
  have pa2 := pa1.2.2.2.2
  have pa3 := pa2.2.2.2.2
  have pa4 := pa3.2.2.2.2
  have mB' := packet.2.1
  have vo := pa1.1
  have vq := pa1.2.2.1
  have ha' := pa2.1
  have hb' := pa2.2.1
  have ns := pa2.2.2.1
  have edge := pa2.2.2.2.1
  have rr := pa3.2.2.1
  have centres := pa4.1
  have fibre := pa4.2.2.1
  obtain ⟨F',G',frames⟩ := pa4.2.2.2
  have ch' := frames.1
  refine ⟨packet.1,packet.2.1,packet.2.2.1,packet.2.2.2.1,pa1.1,
    pa1.2.1,pa1.2.2.1,pa1.2.2.2.1,pa2.1,pa2.2.1,
    pa2.2.2.1,pa2.2.2.2.1,pa3.1,pa3.2.1,pa3.2.2.1,
    pa3.2.2.2.1,pa4.1,pa4.2.1,pa4.2.2.1,F',G',ch',frames.2.1,frames.2.2,?_⟩
  obtain ⟨hc,haxis⟩ := (fibre μ₀ mB').1 q₀ vq
  rw [atW] at haxis
  obtain ⟨Δ,D₀,V₀,s₀,t₀,pointed⟩ :=
    markedTurn rect edge rr mB' vo vq ha' hb' hc centres haxis
  have po1 := pointed.2.2.2.2
  have po2 := po1.2.2.2.2
  have po3 := po2.2.2.2.2
  refine ⟨Δ,D₀,V₀,s₀,t₀,pointed.1,pointed.2.1,pointed.2.2.1,pointed.2.2.2.1,po1.1,
    po1.2.1,po1.2.2.1,po1.2.2.2.1,po2.1,po2.2.1,
    po2.2.2.1,po2.2.2.2.1,po3.1,po3.2.1,po3.2.2.1,
    po3.2.2.2.1,po3.2.2.2.2,?_⟩
  intro useLeg
  have sub := po1.2.1.trans (edge.revSub.trans ns)
  have allLegs : ∀ (d' : ℕ) (I' : IndependentOperatorTuple (Fin d'))
      (h : CalibratedAffineHom (Fin out.n) (Fin d'))
      (g : CalibratedAffineHom (Fin d') (Fin out.n))
      (old : H4OriginalRootAtEndpointV1 (α := Fin d') I' 0)
      (L' : J6eFixedMarkLegData Λ O I'),
      Thm912RealizedLegAtV1 Λ O I' h g root old L' → useLeg d' I' L' := by
    intro d' I' h' g' old L₁ hLeg
    exact readTube alg op hOp hX nonzero hw ch' po1.2.2.1 pointed.2.1 sub
      (po1.2.2.2.1 1 one_ne_zero).1 po2.1 po2.2.1 po2.2.2.1 po2.2.2.2.1 po3.1 po3.2.1 po3.2.2.1
      po3.2.2.2.1 po3.2.2.2.2 hLeg
  exact ⟨allLegs _ _ _ _ _ _ hRho,allLegs _ _ _ _ _ _ hBeta,allLegs⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
