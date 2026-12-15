module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticSquareRoot
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix H.4 Block C2b1 (`S_h_4c2b1_faithfulness_and_biholo_v1_v1`)

Constructive, complete proof of `T_h_4c2b1_faithfulness_and_biholo_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-! ### 1. Lightweight Local Helpers -/

private lemma h4c2_analyticAt_prodMk {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {x : E}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => (f y, g y)) x := by
  have h : (fun y => (f y, g y)) =
      (fun y => (ContinuousLinearMap.inl ℂ F G (f y)) + (ContinuousLinearMap.inr ℂ F G (g y))) := by
    funext y; ext <;> simp
  rw [h]
  exact (((ContinuousLinearMap.inl ℂ F G).analyticAt _).comp hf).add
    (((ContinuousLinearMap.inr ℂ F G).analyticAt _).comp hg)

private lemma h4c2_analyticAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun u => (![f u, g u] : H3ModQ)) x :=
  AnalyticAt.pi (f := fun (k : Fin 2) (u : E) => (![f u, g u] : H3ModQ) k) fun k => by
    fin_cases k
    · exact hf
    · exact hg


private lemma h4c2_f1ZEqOn_refl (U : Set F1PhasePt) (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private lemma h4c2_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private lemma h4c2_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4c2_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hsub hq)

private lemma h4c2_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private lemma h4c2_f1OfDrop_toDrop {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hF : f1InFiltration m U P) : f1ZEqOn U (f1OfDrop m (f1ToDrop m P)) P := by
  intro d q hq
  simp only [f1OfDrop, f1ToDrop]
  split_ifs with hd
  · have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hF d (not_le.mp hd) q hq).symm

private lemma h4c2_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)

private lemma h4c2_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (heq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  have hU : IsOpen U := hP.2.1
  refine ⟨fun d hd q hq => by rw [← heq d q hq]; exact hP.1 d hd q hq,
    hU, hP.2.2.1, ?_, ?_⟩
  · intro r
    refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
    · refine (hP.2.2.2.1 r).1 q hq |>.congr ?_
      filter_upwards [hU.mem_nhds hq] with z hz
      exact heq (m - r) z hz
    · change Q (m - r) q.1 (c • q.2) = c ^ (m - r) * Q (m - r) q.1 q.2
      rw [← heq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← heq (m - r) q hq]
      exact (hP.2.2.2.1 r).2 q hq c hc
  · intro K hKc hKU
    obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 K hKc hKU
    refine ⟨M, A, hM, hA, fun r q hq => ?_⟩
    change ‖Q (m - r) q.1 q.2‖ ≤ _
    rw [← heq (m - r) q (hKU hq)]
    exact hbd r q hq

private lemma h4c2_f1ZIsAnalytic_local {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hU : IsOpen U) (hUc : f1IsConic U)
    (hloc : ∀ q ∈ U, ∃ V : Set F1PhasePt, IsOpen V ∧ f1IsConic V ∧ q ∈ V ∧ V ⊆ U ∧
      f1ZIsAnalytic m V P) :
    f1ZIsAnalytic m U P := by
  have hProp : ProperSpace F1PhasePt := FiniteDimensional.proper_rclike ℂ F1PhasePt
  refine ⟨fun d hd q hq => ?_, hU, hUc, ?_, ?_⟩
  · obtain ⟨V, _, _, hqV, _, hPV⟩ := hloc q hq
    exact hPV.1 d hd q hqV
  · intro r
    refine ⟨fun q hq => ?_, fun q hq c hc => ?_⟩
    · obtain ⟨V, _, _, hqV, _, hPV⟩ := hloc q hq
      exact (hPV.2.2.2.1 r).1 q hqV
    · obtain ⟨V, _, _, hqV, _, hPV⟩ := hloc q hq
      exact (hPV.2.2.2.1 r).2 q hqV c hc
  · intro K hKc hKU
    have hball : ∀ q : K, ∃ (V : Set F1PhasePt) (r : ℝ) (M A : ℝ),
        0 < r ∧ Metric.closedBall q.1 r ⊆ V ∧ f1DropHasGevrey (Metric.closedBall q.1 r) (f1ToDrop m P) M A := by
      intro q
      obtain ⟨V, hVo, _, hqV, _, hPV⟩ := hloc q.1 (hKU q.2)
      obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo q.1 hqV
      have hcb : Metric.closedBall q.1 (ε / 2) ⊆ V :=
        (Metric.closedBall_subset_ball (by linarith)).trans hεV
      obtain ⟨M, A, hG⟩ := hPV.2.2.2.2 (Metric.closedBall q.1 (ε / 2))
        (isCompact_closedBall q.1 (ε / 2)) hcb
      exact ⟨V, ε / 2, M, A, half_pos hε, hcb, hG⟩
    choose V rad Mf Af hrad hcb hG using hball
    have hcov : K ⊆ ⋃ q : K, Metric.ball q.1 (rad q) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad ⟨x, hx⟩)⟩
    obtain ⟨s, hs⟩ := hKc.elim_finite_subcover (fun q : K => Metric.ball q.1 (rad q))
      (fun _ => Metric.isOpen_ball) hcov
    let M : ℝ := ∑ q ∈ s, Mf q
    let A : ℝ := 1 + ∑ q ∈ s, Af q
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun q _ => (hG q).1
    have hA0 : 0 < A := by
      have : 0 ≤ ∑ q ∈ s, Af q := Finset.sum_nonneg fun q _ => (hG q).2.1.le
      linarith
    refine ⟨M, A, hM0, hA0, fun r x hx => ?_⟩
    obtain ⟨q, hqs, hxq⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hMle : Mf q ≤ M := Finset.single_le_sum (fun j _ => (hG j).1) hqs
    have hAle : Af q ≤ A := by
      have := Finset.single_le_sum (fun j _ => (hG j).2.1.le) hqs
      dsimp only [A]; linarith
    calc ‖f1ToDrop m P r x.1 x.2‖
        ≤ Mf q * Af q ^ r * (r.factorial : ℝ) := (hG q).2.2 r x (Metric.ball_subset_closedBall hxq)
      _ ≤ M * A ^ r * (r.factorial : ℝ) := by
          have h1 : Mf q * Af q ^ r ≤ M * A ^ r :=
            mul_le_mul hMle (pow_le_pow_left₀ (hG q).2.1.le hAle r)
              (pow_nonneg (hG q).2.1.le r) hM0
          exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

private lemma h4c2_f1ZIsAnalytic_to_formal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨hP.2.1, hP.2.2.1, hP.1, hP.2.2.2.1⟩

private lemma h4c2_h2FamilyIsAnalytic_const {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : h2FamilyIsAnalytic m (Set.univ : Set ℂ) U (fun _ => P) := by
  refine ⟨⟨isOpen_univ, hP.2.1, hP.2.2.1, fun _ _ => hP.1, fun r => ?_⟩, ?_⟩
  · refine ⟨fun p hp => (hP.2.2.2.1 r).1 p.2 hp.2 |>.comp analyticAt_snd,
      fun _ _ => (hP.2.2.2.1 r).2⟩
  · intro S K _ _ hKc hKU
    obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 K hKc hKU
    exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hbd⟩⟩

private lemma h4c2_f1ZOne_analytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by simp [f1ZOne, f1OfDrop, not_le.mpr hd], hU, hUc, ?_, ?_⟩
  · intro r
    have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then (1 : ℂ) else 0 := by
      funext q; simp [f1Piece, f1ZOne, h4c2_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    refine ⟨analyticOnNhd_const, fun q _ c hc => ?_⟩
    by_cases hr : r = 0
    · subst hr; simp
    · simp [hr]
  · intro K _ _
    refine ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩
    have hEq : f1ToDrop 0 f1ZOne r q.1 q.2 = if r = 0 then (1 : ℂ) else 0 := by
      simp [f1ZOne, h4c2_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    split_ifs with hr
    · subst hr; simp
    · rw [norm_zero]; positivity


private lemma h4c2_f1DY_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DY i f q = f1DY i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DY, hev.fderiv_eq]

private lemma h4c2_f1DP_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DP i f q = f1DP i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DP, hev.fderiv_eq]

private lemma h4c2_iter_congr {U : Set F1PhasePt} (op : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (hop : ∀ f g, (∀ q ∈ U, f q = g q) → ∀ q ∈ U, op f q = op g q)
    (n : ℕ) {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, op^[n] f q = op^[n] g q := by
  induction n with
  | zero => exact hfg
  | succ k ih =>
    intro q hq
    simp only [Function.iterate_succ_apply']
    exact hop _ _ ih q hq

private lemma h4c2_f1IterY_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
  refine h4c2_iter_congr (f1DY 2) (fun _ _ h => h4c2_f1DY_congr hU 2 h) (α 2) ?_
  refine h4c2_iter_congr (f1DY 1) (fun _ _ h => h4c2_f1DY_congr hU 1 h) (α 1) ?_
  exact h4c2_iter_congr (f1DY 0) (fun _ _ h => h4c2_f1DY_congr hU 0 h) (α 0) hfg

private lemma h4c2_f1IterP_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
  refine h4c2_iter_congr (f1DP 2) (fun _ _ h => h4c2_f1DP_congr hU 2 h) (α 2) ?_
  refine h4c2_iter_congr (f1DP 1) (fun _ _ h => h4c2_f1DP_congr hU 1 h) (α 1) ?_
  exact h4c2_iter_congr (f1DP 0) (fun _ _ h => h4c2_f1DP_congr hU 0 h) (α 0) hfg

private lemma h4c2_f1ZProd_congr {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have h1 := h4c2_f1IterP_congr hU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop m P1) r) (g := f1Piece (f1ToDrop m P2) r)
      (fun z hz => hP (m - r) z hz) q hq
    have h2 := h4c2_f1IterY_congr hU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop n Q1) s) (g := f1Piece (f1ToDrop n Q2) s)
      (fun z hz => hQ (n - s) z hz) q hq
    exact congrArg₂ (fun x y => ((f1MultiFact _ : ℂ))⁻¹ * x * y) h1 h2
  · rfl

private lemma h4c2_f1ZAdjoint_congr {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZAdjoint m P1) (f1ZAdjoint m P2) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hneg : ∀ z ∈ U, f1NegMom (f1Piece (f1ToDrop m P1) r) z =
        f1NegMom (f1Piece (f1ToDrop m P2) r) z := fun z hz => by
      have hz' : (z.1, -z.2) ∈ U := by
        simpa using hUc z hz (-1) (by norm_num)
      exact hP (m - r) (z.1, -z.2) hz'
    rw [h4c2_f1IterP_congr hU _ (h4c2_f1IterY_congr hU _ hneg) q hq]
  · rfl

private lemma h4c2_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZProd, h4c2_f1ToDrop_ofDrop]
  exact (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne)
    hP.2 hQ.2 (h4c2_f1ZOne_analytic hP.2.1 hP.2.2.1).2).2.2.2

private lemma h4c2_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  have h1 := h4c2_f1ZOne_analytic hP.2.1 hP.2.2.1
  have hL := (hF1.1 U m 0 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne)
    hP.2 h1.2 h1.2).1
  intro d q hq
  simp only [f1ZProd, zero_add, f1OfDrop]
  split_ifs with hd
  · have hEq : f1ToDrop 0 f1ZOne = f1DropOne := h4c2_f1ToDrop_ofDrop 0 f1DropOne
    rw [hEq, hL (m - d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4c2_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  have h1 := h4c2_f1ZOne_analytic hP.2.1 hP.2.2.1
  have hR := (hF1.1 U m 0 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne)
    hP.2 h1.2 h1.2).2.1
  intro d q hq
  simp only [f1ZProd, add_zero, f1OfDrop]
  split_ifs with hd
  · have hEq : f1ToDrop 0 f1ZOne = f1DropOne := h4c2_f1ToDrop_ofDrop 0 f1DropOne
    rw [hEq, hR (m - d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4c2_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have hA := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R)
    hP.2 hQ.2 hR.2).2.2.1
  intro d q hq
  simp only [f1ZProd, h4c2_f1ToDrop_ofDrop, f1OfDrop, add_assoc]
  split_ifs with hd
  · exact hA (m + (n + l) - d).toNat q hq
  · rfl

private lemma h4c2_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd q _ => by simp [f1ZAdjoint, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZAdjoint, h4c2_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private lemma h4c2_f1ZAdjoint_one (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
  have h1 := h4c2_f1ZOne_analytic hU hUc
  have hA := (hF1.2.2.1 U 0 0 (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne) h1.2 h1.2).2.1
  intro d q hq
  simp only [f1ZAdjoint, f1ZOne, h4c2_f1ToDrop_ofDrop, f1OfDrop]
  split_ifs with hd
  · exact hA (0 - d).toNat q hq
  · rfl

private lemma h4c2_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  have hI := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).2.2.1
  intro d q hq
  simp only [f1ZAdjoint, h4c2_f1ToDrop_ofDrop, f1OfDrop]
  split_ifs with hd
  · rw [hI (m - d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4c2_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have hR := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  intro d q hq
  simp only [f1ZAdjoint, f1ZProd, h4c2_f1ToDrop_ofDrop, f1OfDrop, add_comm n m]
  split_ifs with hd
  · exact hR (m + n - d).toNat q hq
  · rfl

private lemma h4c2_f1ZAdjoint_firstUnit (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic 0 U P) (hU1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  have hS := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.2 hP.2).2.2.2.2.1
  refine ⟨(h4c2_f1ZAdjoint_analytic hF1 hP).1, fun q hq => ?_⟩
  simp only [f1ZAdjoint, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero]
  rw [hS q hq, zpow_zero, one_mul]
  simpa [f1ToDrop] using hU1.2 q hq

private lemma h4c2_f1ZProd_firstUnit {U : Set F1PhasePt} {P Q : F1ZSym}
    (hU1 : f1FirstUnitClass U P) (hU2 : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  refine ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], fun q hq => ?_⟩
  simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop,
    hU1.2 q hq, hU2.2 q hq]

private lemma h4c2_f1FirstUnitClass_congr {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1FirstUnitClass U P) (heq : f1ZEqOn U P Q) : f1FirstUnitClass U Q :=
  ⟨fun d hd q hq => by rw [← heq d q hq]; exact hP.1 d hd q hq,
   fun q hq => by rw [← heq 0 q hq]; exact hP.2 q hq⟩

private lemma h4c2_f1FirstUnitClass_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hsub : V ⊆ U) (hP : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), fun q hq => hP.2 q (hsub hq)⟩

private lemma h4c2_f1FirstUnitClass_localOp {D_src D_tgt : Set F1PhasePt}
    {psi : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hpsi : f1IsLocalOpMap D_src D_tgt psi (fun f q => f (Φ q)))
    (hmaps : Set.MapsTo Φ D_tgt D_src) {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 D_src P) (hU1 : f1FirstUnitClass D_src P) :
    f1FirstUnitClass D_tgt (psi P) := by
  have hpsiP := hpsi.2.2.2.2.1 0 P hP
  refine ⟨hpsiP.1.1, fun q hq => ?_⟩
  change f1Principal 0 (psi P) q = 1
  rw [hpsiP.2 q hq]
  exact hU1.2 (Φ q) (hmaps hq)

private lemma h4c2_f1IsLocalOpMap_comp {D1 D2 D3 : Set F1PhasePt}
    {psi1 psi2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (h1 : f1IsLocalOpMap D1 D2 psi1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap D2 D3 psi2 (fun f q => f (Φ2 q)))
    (hm2 : Set.MapsTo Φ2 D3 D2) :
    f1IsLocalOpMap D1 D3 (fun P => psi2 (psi1 P)) (fun f q => f (Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    h4c2_f1ZEqOn_trans (h2.1 _ _ h1.2.1) h2.2.1,
    fun P Q => h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.1 P Q)) (h2.2.2.1 _ _),
    fun c P => h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.1 c P)) (h2.2.2.2.1 c _),
    fun m P hP => ?_,
    fun m n P Q hP hQ => ?_,
    fun m P hP => ?_⟩
  · have h1P := h1.2.2.2.2.1 m P hP
    have h2P := h2.2.2.2.2.1 m (psi1 P) h1P.1
    exact ⟨h2P.1, fun q hq => by
      rw [h2P.2 q hq]; dsimp only; exact h1P.2 (Φ2 q) (hm2 hq)⟩
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    have h1Q := (h1.2.2.2.2.1 n Q hQ).1
    exact h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ))
      (h2.2.2.2.2.2.1 m n (psi1 P) (psi1 Q) h1P h1Q)
  · have h1P := (h1.2.2.2.2.1 m P hP).1
    exact h4c2_f1ZEqOn_trans (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP))
      (h2.2.2.2.2.2.2 m (psi1 P) h1P)


private lemma h4c2_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma h4c2_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private lemma h4c2_p9ToH2_linear :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := h4c2_h2ToP9_p9ToH2
      right_inv := h4c2_p9ToH2_h2ToP9
      map_add' := fun u v => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun c u => by
        refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv, fun _ => rfl, fun _ => rfl⟩

private lemma h4c2_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  grind

private lemma h4c2_h2Alpha_eq_p81 (y v : P9Pt) :
    h2Alpha (p9ToH2Pt y) (p9ToH2Pt v) = p81ContactForm y v := by
  simp [h2Alpha, p9ToH2Pt, p81ContactForm]

private lemma h4c2_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4c2_f1ContactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul]
  congr 1; ring

private lemma h4c2_continuousOn_f1PhaseToContact :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private lemma h4c2_continuous_f1ContactToPhase :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4c2_an_fst (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_snd (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private lemma h4c2_an_p9 (k : Fin 5) (y : P9Pt) : AnalyticAt ℂ (fun x : P9Pt => x k) y :=
  (ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).analyticAt y

private lemma h4c2_an_q2 (k : Fin 2) (y : H3ModQ) : AnalyticAt ℂ (fun x : H3ModQ => x k) y :=
  (ContinuousLinearMap.proj (R := ℂ) k : H3ModQ →L[ℂ] ℂ).analyticAt y

private lemma h4c2_an_pair_fst (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private lemma h4c2_an_pair_snd (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private lemma h4c2_analyticAt_f1PhaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  refine AnalyticAt.pi (f := fun (i : Fin 5) (x : F1PhasePt) => f1PhaseToContact x i) (fun j => ?_)
  fin_cases j
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 0) q; exact h4c2_an_fst 0 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 1) q; exact h4c2_an_fst 1 q
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact (h4c2_an_snd 1 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact (h4c2_an_snd 2 q).fun_div (h4c2_an_snd 0 q) hq
  · change AnalyticAt ℂ (fun x : F1PhasePt => x.1 2) q; exact h4c2_an_fst 2 q

private lemma h4c2_analyticAt_c2p (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) p := by
  change AnalyticAt ℂ (fun x : P9Pt × ℂ =>
    ((![x.1 0, x.1 1, x.1 4] : F1Coord), (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord))) p
  refine h4c2_analyticAt_prodMk ?_ ?_
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.1 0, x.1 1, x.1 4] : F1Coord) i) (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 0) p; exact h4c2_an_pair_fst 0 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 1) p; exact h4c2_an_pair_fst 1 p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 4) p; exact h4c2_an_pair_fst 4 p
  · refine AnalyticAt.pi
      (f := fun (i : Fin 3) (x : P9Pt × ℂ) => (![x.2, x.2 * x.1 2, x.2 * x.1 3] : F1Coord) i)
      (fun j => ?_)
    fin_cases j
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p; exact h4c2_an_pair_snd p
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 2) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 2 p)
    · change AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2 * x.1 3) p
      exact (h4c2_an_pair_snd p).fun_mul (h4c2_an_pair_fst 3 p)

private lemma h4c2_analyticAt_emb1 (y : P9Pt) :
    AnalyticAt ℂ (fun u : P9Pt => f1ContactToPhase u 1) y :=
  (h4c2_analyticAt_c2p (y, 1)).comp (f := fun u : P9Pt => (u, (1 : ℂ)))
    (h4c2_analyticAt_prodMk analyticAt_id analyticAt_const)

private lemma h4c2_fderiv_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {Φ : E → Fin n → ℂ} {x : E} (hΦ : DifferentiableAt ℂ Φ x) (k : Fin n) (v : E) :
    fderiv ℂ Φ x v k = fderiv ℂ (fun y => Φ y k) x v := by
  rw [fderiv_apply hΦ k]; rfl

private lemma h4c2_fderiv_p2c_coord {q : F1PhasePt} (hq : q.2 0 ≠ 0) (v : F1PhasePt) :
    fderiv ℂ f1PhaseToContact q v 0 = v.1 0 ∧ fderiv ℂ f1PhaseToContact q v 1 = v.1 1 ∧
      fderiv ℂ f1PhaseToContact q v 4 = v.1 2 := by
  have hD := (h4c2_analyticAt_f1PhaseToContact hq).differentiableAt
  have key : ∀ (k : Fin 5) (a : Fin 3),
      (fun x : F1PhasePt => f1PhaseToContact x k) = (fun x : F1PhasePt => x.1 a) →
      fderiv ℂ f1PhaseToContact q v k = v.1 a := by
    intro k a hka
    rw [h4c2_fderiv_coord hD k v, hka]
    have h2 : HasFDerivAt (fun x : F1PhasePt => x.1 a)
        ((ContinuousLinearMap.proj (R := ℂ) a : F1Coord →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
      ((ContinuousLinearMap.proj (R := ℂ) a : F1Coord →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    rw [h2.fderiv]; rfl
  exact ⟨key 0 0 rfl, key 1 1 rfl, key 4 2 rfl⟩

private lemma h4c2_fderiv_fst_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : E → F1PhasePt} {x : E} (hΦ : DifferentiableAt ℂ Φ x) (a : Fin 3) (v : E) :
    (fderiv ℂ Φ x v).1 a = fderiv ℂ (fun y => (Φ y).1 a) x v := by
  have h2 : HasFDerivAt (fun y => (Φ y).1 a)
      (((ContinuousLinearMap.proj (R := ℂ) a : F1Coord →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).comp (fderiv ℂ Φ x)) x :=
    ((ContinuousLinearMap.proj (R := ℂ) a : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp x hΦ.hasFDerivAt
  rw [h2.fderiv]; rfl

private lemma h4c2_isOpen_f1ConicSector : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)

private lemma h4c2_isOpen_h2ConicTube (a0 : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a0 r) := by
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  have hc : ContinuousOn (fun q : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact q) - a0‖)
      f1ConicSector := by
    have h1 : ContinuousOn (fun q : F1PhasePt => L (f1PhaseToContact q) - a0) f1ConicSector :=
      (L.continuous.continuousOn.comp h4c2_continuousOn_f1PhaseToContact (fun _ _ => Set.mem_univ _)).sub
        continuousOn_const
    simpa only [hL] using h1.norm
  exact hc.isOpen_inter_preimage h4c2_isOpen_f1ConicSector isOpen_Iio

private lemma h4c2_isConic_h2ConicTube (a0 : H2ContactPt) (r : ℝ) :
    f1IsConic (h2ConicTube a0 r) := by
  intro q ⟨hq0, hqr⟩ c hc
  refine ⟨mul_ne_zero hc hq0, ?_⟩
  simpa only [h4c2_f1PhaseToContact_smul _ hc] using hqr


private lemma h4c2_f1IsSheafLocalOpMap_comp' {D1 D2 D3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hD2 : IsOpen D2) (hD2c : f1IsConic D2)
    (hΦ1_cont : ContinuousOn Φ1 D2)
    (hΦ1_hom : ∀ q ∈ D2, ∀ c : ℂ, c ≠ 0 → Φ1 (q.1, c • q.2) = ((Φ1 q).1, c • (Φ1 q).2))
    (hΦ2_maps : Set.MapsTo Φ2 D3 D2)
    (h1 : f1IsSheafLocalOpMap D1 D2 φ1 Φ1)
    (h2 : f1IsSheafLocalOpMap D2 D3 φ2 Φ2) :
    f1IsSheafLocalOpMap D1 D3 (fun P => φ2 (φ1 P)) (fun q => Φ1 (Φ2 q)) := by
  intro V1 V3 hV1o hV1c hV1s hV3o hV3c hV3s hmaps
  let V2 : Set F1PhasePt := D2 ∩ Φ1 ⁻¹' V1
  have hV2o : IsOpen V2 := hΦ1_cont.isOpen_inter_preimage hD2 hV1o
  have hV2c : f1IsConic V2 := fun q ⟨hq2, hq1⟩ c hc =>
    ⟨hD2c q hq2 c hc, by change Φ1 (q.1, c • q.2) ∈ V1; rw [hΦ1_hom q hq2 c hc]; exact hV1c _ hq1 c hc⟩
  have hV2s : V2 ⊆ D2 := Set.inter_subset_left
  have hm1 : Set.MapsTo Φ1 V2 V1 := fun _ h => h.2
  have hm2 : Set.MapsTo Φ2 V3 V2 := fun q hq => ⟨hΦ2_maps (hV3s hq), hmaps hq⟩
  exact h4c2_f1IsLocalOpMap_comp (h1 V1 V2 hV1o hV1c hV1s hV2o hV2c hV2s hm1)
    (h2 V2 V3 hV2o hV2c hV2s hV3o hV3c hV3s hm2) hm2


private lemma h4c2_opModEqOn_refl (W : Set ((ℂ × ℂ) × ℂ)) (m : OpModSec) :
    opModEqOn W m m := fun _ _ _ => rfl

private lemma h4c2_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h : opModEqOn W m1 m2) : opModEqOn W m2 m1 :=
  fun d pt hpt => (h d pt hpt).symm

private lemma h4c2_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 m3 : OpModSec}
    (h12 : opModEqOn W m1 m2) (h23 : opModEqOn W m2 m3) : opModEqOn W m1 m3 :=
  fun d pt hpt => (h12 d pt hpt).trans (h23 d pt hpt)

private lemma h4c2_opModEqOn_mono {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (hsub : W1 ⊆ W2) (h : opModEqOn W2 m1 m2) : opModEqOn W1 m1 m2 :=
  fun d pt hpt => h d pt (hsub hpt)

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private lemma h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private lemma h4c2_h3ToOpPt_symm_apply (pt : (ℂ × ℂ) × ℂ) :
    h4c2_h3ToOpPt.symm pt = (![pt.1.1, pt.1.2], pt.2) := by
  change (![pt.1.1, pt.1.2], pt.2) = _; rfl

private lemma h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private lemma h4c2_opMod_conic_eq_cone {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    let V : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W}
    IsOpen V ∧ W = {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} ∧
      opModToH3Set W = h3ConeDom V := by
  intro V
  have hVo : IsOpen V :=
    hWo.preimage (h4c2_h3ToOpPt.continuous.comp (continuous_id.prodMk continuous_const))
  have hWeq : W = {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} := by
    ext ⟨q, t⟩
    constructor
    · intro hmem
      have ht : t ≠ 0 := (hWc (q, t) hmem).1
      have h1 : (q, t⁻¹ * t) ∈ W := (hWc (q, t) hmem).2 t⁻¹ (inv_ne_zero ht)
      rw [inv_mul_cancel₀ ht] at h1
      exact ⟨h1, ht⟩
    · rintro ⟨h1, ht⟩
      have h2 := (hWc (q, 1) h1).2 t ht
      simpa only [mul_one] using h2
  have hH3 : opModToH3Set W = h3ConeDom V := by
    ext ⟨q, t⟩
    rw [h4c2_opModToH3Set_eq, Set.mem_preimage, h4c2_h3ToOpPt_apply, hWeq]
    have hq : (![q 0, q 1] : H3ModQ) = q := funext fun i => by fin_cases i <;> rfl
    simp [h3ConeDom, hq]
  exact ⟨hVo, hWeq, hH3⟩

private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private lemma h4c2_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]

private lemma h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [h4c2_opModToH3Set_eq]; exact hWo.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c hc => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity

private lemma h4c2_opModIsAnalytic_mono {d : ℤ} {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen W1)
    (h1c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1)
    (hsub : W1 ⊆ W2) (hv : opModIsAnalytic d W2 v) : opModIsAnalytic d W1 v := by
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => (h1c _ hqt).2 c hc,
    fun qt hqt => (h1c _ hqt).1,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

private lemma h4c2_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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

private lemma h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4c2_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
    (hv1 : opModIsAnalytic d W v1) (hv2 : opModIsAnalytic d W v2) :
    opModIsAnalytic d W (opModAdd v1 v2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hv1.1 k hk pt hpt, hv2.1 k hk pt hpt],
    hv1.2.1, hv1.2.2.1, hv1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hv1.2.2.2.2.1 r).1 qt hqt).add ((hv2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change h3ModPiece (opModToH3Form d v1) r (qt.1, s * qt.2) +
          h3ModPiece (opModToH3Form d v2) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (h3ModPiece (opModToH3Form d v1) r qt +
            h3ModPiece (opModToH3Form d v2) r qt)
        rw [(hv1.2.2.2.2.1 r).2 qt hqt s hs, (hv2.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hv1.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hv2.2.2.2.2.2 K hKc hKW
      let A := max A1 A2
      refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      change ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖ ≤ _
      have h1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
      have h2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
      calc ‖opModToH3Form d v1 r qt.1 qt.2 + opModToH3Form d v2 r qt.1 qt.2‖
          ≤ ‖opModToH3Form d v1 r qt.1 qt.2‖ + ‖opModToH3Form d v2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hbd1 r qt hqt) (hbd2 r qt hqt)
        _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4c2_opModIsAnalytic_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hloc : ∀ pt ∈ W, ∃ V : Set ((ℂ × ℂ) × ℂ), IsOpen V ∧
      (∀ z ∈ V, z.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (z.1, c * z.2) ∈ V) ∧
      pt ∈ V ∧ V ⊆ W ∧ opModIsAnalytic d V v) :
    opModIsAnalytic d W v := by
  refine ⟨fun k hk pt hpt => by
      obtain ⟨V, _, _, hptV, _, hv⟩ := hloc pt hpt; exact hv.1 k hk pt hptV,
    by rw [h4c2_opModToH3Set_eq]; exact hWo.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ⟨fun qt hqt => by
        obtain ⟨V, _, _, hptV, _, hv⟩ := hloc _ hqt; exact (hv.2.2.2.2.1 r).1 qt hptV,
      fun qt hqt c hc => by
        obtain ⟨V, _, _, hptV, _, hv⟩ := hloc _ hqt; exact (hv.2.2.2.2.1 r).2 qt hptV c hc⟩,
    fun K hKc hKW => ?_⟩
  have hcov : ∀ qt ∈ K, ∃ (ε : ℝ) (M A : ℝ), 0 < ε ∧ 0 ≤ M ∧ 0 < A ∧
      Metric.closedBall qt ε ⊆ opModToH3Set W ∧
      h3ModHasGevrey (Metric.closedBall qt ε) (opModToH3Form d v) M A := by
    intro qt hqt
    obtain ⟨V, hVo, _, hptV, hVW, hv⟩ := hloc _ (hKW hqt)
    have hV'o : IsOpen (opModToH3Set V) := by
      rw [h4c2_opModToH3Set_eq]; exact hVo.preimage h4c2_h3ToOpPt.continuous
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hV'o qt hptV
    have hcb : Metric.closedBall qt (r / 2) ⊆ opModToH3Set V :=
      (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrsub
    obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 _ (isCompact_closedBall qt (r / 2)) hcb
    exact ⟨r / 2, M, A, half_pos hr, hM, hA, hcb.trans (fun _ h => hVW h), hM, hA, hbd⟩
  choose ε Mf Af hε hMf hAf _ hbd using hcov
  obtain ⟨S, hSK, hSfin, hSsub⟩ := hKc.elim_finite_subcover_image
    (c := fun qt => if hqt : qt ∈ K then Metric.ball qt (ε qt hqt) else ∅)
    (fun qt hqt => by simp [hqt])
    (fun qt hqt => Set.mem_biUnion hqt (by
      simp only [hqt, ↓reduceDIte]
      exact Metric.mem_ball_self (hε qt hqt)))
  by_cases hKe : K = ∅
  · subst hKe
    exact ⟨0, 1, le_rfl, by norm_num, fun _ _ h => h.elim⟩
  · obtain ⟨q_init, hq_init⟩ := Set.nonempty_iff_ne_empty.mpr hKe
    obtain ⟨qS0, hqS0, _⟩ := Set.mem_iUnion₂.mp (hSsub hq_init)
    let Sf : Finset H3ModPt := hSfin.toFinset
    have hqS0f : qS0 ∈ Sf := hSfin.mem_toFinset.mpr hqS0
    have hSKf : ∀ x ∈ Sf, x ∈ K := fun x hx => hSK (hSfin.mem_toFinset.mp hx)
    have hSne : Sf.Nonempty := ⟨qS0, hqS0f⟩
    let M0 : ℝ := Sf.attach.sup' hSne.attach (fun x => Mf x.1 (hSKf x.1 x.2))
    let A0 : ℝ := Sf.attach.sup' hSne.attach (fun x => Af x.1 (hSKf x.1 x.2))
    have hM0 : 0 ≤ M0 := (hMf qS0 (hSKf qS0 hqS0f)).trans
      (Finset.le_sup' (f := fun x : Sf => Mf x.1 (hSKf x.1 x.2)) (Finset.mem_attach Sf ⟨qS0, hqS0f⟩))
    have hA0 : 0 < A0 := lt_of_lt_of_le (hAf qS0 (hSKf qS0 hqS0f))
      (Finset.le_sup' (f := fun x : Sf => Af x.1 (hSKf x.1 x.2)) (Finset.mem_attach Sf ⟨qS0, hqS0f⟩))
    refine ⟨M0, A0, hM0, hA0, fun r qt hqt => ?_⟩
    obtain ⟨x, hxS, hqx⟩ := Set.mem_iUnion₂.mp (hSsub hqt)
    have hxSf : x ∈ Sf := hSfin.mem_toFinset.mpr hxS
    have hxK : x ∈ K := hSKf x hxSf
    simp only [hxK, ↓reduceDIte] at hqx
    have h1 := (hbd x hxK).2.2 r qt (Metric.ball_subset_closedBall hqx)
    have hMx : Mf x hxK ≤ M0 :=
      Finset.le_sup' (f := fun y : Sf => Mf y.1 (hSKf y.1 y.2)) (Finset.mem_attach Sf ⟨x, hxSf⟩)
    have hAx : Af x hxK ≤ A0 :=
      Finset.le_sup' (f := fun y : Sf => Af y.1 (hSKf y.1 y.2)) (Finset.mem_attach Sf ⟨x, hxSf⟩)
    calc ‖opModToH3Form d v r qt.1 qt.2‖
        ≤ Mf x hxK * Af x hxK ^ r * (r.factorial : ℝ) := h1
      _ ≤ M0 * A0 ^ r * (r.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hMx (pow_le_pow_left₀ (hAf x hxK).le hAx r)
              (pow_nonneg (hAf x hxK).le r) hM0)
            (Nat.cast_nonneg _)


/-- Invert a local straightening of `OpIsLocallyStandardModuleAtV2 O x` around `(q0, 1) ∈ O.modDom x i`,
producing bijective conic tubes `h3Tube V' rZ' rTh' ↔ U_s` and two-sided sheaf-local inverse
quantizations `straight ↔ straightInv`. -/
private lemma h4c2_invert_straight
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hUOp : ∀ i, O.UOp i ⊆ f1ConicSector)
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (i : ι) (q0 : ℂ × ℂ) (hq0 : (q0, (1 : ℂ)) ∈ O.modDom x i) :
    ∃ (V' : Set H3ModQ) (rZ' rTh' : ℝ) (U_s : Set F1PhasePt)
      (phi_st phiInv_st : F1PhasePt → F1PhasePt)
      (straight straightInv : F1ZSym → F1ZSym)
      (iso isoInv : OpModSec → OpModSec),
      IsOpen V' ∧ IsPreconnected V' ∧ (![q0.1, q0.2] : H3ModQ) ∈ V' ∧
      0 < rZ' ∧ 0 < rTh' ∧
      (∀ q ∈ V', ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) ∧
      IsOpen U_s ∧ f1IsConic U_s ∧ U_s ⊆ O.UOp i ∧
      OpModDomLiftsInto O x i U_s {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V' ∧ pt.2 ≠ 0} ∧
      AnalyticOnNhd ℂ phi_st (h3Tube V' rZ' rTh') ∧
      AnalyticOnNhd ℂ phiInv_st U_s ∧
      Set.MapsTo phi_st (h3Tube V' rZ' rTh') U_s ∧
      Set.MapsTo phiInv_st U_s (h3Tube V' rZ' rTh') ∧
      (∀ q ∈ h3Tube V' rZ' rTh', phiInv_st (phi_st q) = q) ∧
      (∀ z ∈ U_s, phi_st (phiInv_st z) = z) ∧
      (∀ q ∈ h3Tube V' rZ' rTh', ∀ c : ℂ, c ≠ 0 →
        phi_st (q.1, c • q.2) = ((phi_st q).1, c • (phi_st q).2)) ∧
      (∀ z ∈ U_s, ∀ c : ℂ, c ≠ 0 →
        phiInv_st (z.1, c • z.2) = ((phiInv_st z).1, c • (phiInv_st z).2)) ∧
      (∀ q ∈ h3Tube V' rZ' rTh', ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi_st q).2 a * (fderiv ℂ phi_st q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a) ∧
      (∀ q ∈ h3Tube V' rZ' rTh' ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        ∃ t' : ℂ, t' ≠ 0 ∧
          phi_st q = f1ContactToPhase
            (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i) t') ∧
      f1IsSheafLocalOpMap U_s (h3Tube V' rZ' rTh') straight phi_st ∧
      f1IsSheafLocalOpMap (h3Tube V' rZ' rTh') U_s straightInv phiInv_st ∧
      (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_s →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv (straight P)) P) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V' rZ' rTh' →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (straightInv Q)) Q) ∧
      (∀ V'' : Set H3ModQ, IsOpen V'' → V'' ⊆ V' →
        let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
        (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
          opModEqOn W'' m1 m2 →
          opModEqOn W'' (iso m1) (iso m2) ∧ opModEqOn W'' (isoInv m1) (isoInv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
          opModEqOn W'' (iso (opModAdd m1 m2)) (opModAdd (iso m1) (iso m2)) ∧
          opModEqOn W'' (isoInv (opModAdd m1 m2)) (opModAdd (isoInv m1) (isoInv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
          opModEqOn W'' (iso (opModSmul c v)) (opModSmul c (iso v)) ∧
          opModEqOn W'' (isoInv (opModSmul c v)) (opModSmul c (isoInv v))) ∧
        (∀ d v, opModIsAnalytic d W'' v →
          opModIsAnalytic d W'' (iso v) ∧ opModIsAnalytic d W'' (isoInv v)) ∧
        (∀ d v, opModIsAnalytic d W'' v →
          opModEqOn W'' (isoInv (iso v)) v ∧ opModEqOn W'' (iso (isoInv v)) v) ∧
        (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ),
          0 < rZ'' → rZ'' ≤ rZ' → 0 < rTh'' → rTh'' ≤ rTh' →
          IsOpen U'' → f1IsConic U'' → U'' ⊆ U_s →
          Set.MapsTo phi_st (h3Tube V'' rZ'' rTh'') U'' →
          ∀ (m d : ℤ) P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
            opModEqOn W'' (iso (O.modAct x i P v))
              (opStdModAct m d (straight P) (iso v)))) := by
  obtain ⟨V, rZ, rTh, phi_st, straight, iso, isoInv,
    hVo, _, hq0V, hrZ, hrTh, hV_dom, hphi_an, hphi_maps, hphi_hom, hphi_1form,
    hphi_lam, hst_sheaf, hiso⟩ := hStd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i (q0, 1) hq0
  let q0v : H3ModQ := ![q0.1, q0.2]
  let y0 : P9Pt := ![0, q0.1, 0, 0, q0.2]
  let a0 : H2ContactPt := p9ToH2Pt y0
  obtain ⟨rV, hrV, hrV_sub⟩ := Metric.isOpen_iff.mp hVo q0v hq0V
  let r_init : ℝ := min rV (min rZ rTh)
  have hr_init : 0 < r_init := by positivity
  -- On Metric.ball y0 r_init, f1ContactToPhase y 1 ∈ h3Tube V rZ rTh
  have hy_in_tube : ∀ y ∈ Metric.ball y0 r_init, f1ContactToPhase y 1 ∈ h3Tube V rZ rTh := by
    intro y hy
    have hnorm : ∀ k : Fin 5, ‖y k - y0 k‖ < r_init := fun k =>
      (norm_le_pi_norm (y - y0) k).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    refine ⟨one_ne_zero, hrV_sub ?_, ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hrV]
      intro j; fin_cases j
      · simpa [h3BaseQ, f1ContactToPhase, q0v, y0] using (hnorm 1).trans_le (min_le_left _ _)
      · simpa [h3BaseQ, f1ContactToPhase, q0v, y0] using (hnorm 4).trans_le (min_le_left _ _)
    · simpa [f1ContactToPhase, y0] using (hnorm 0).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · simpa [f1ContactToPhase, y0] using (hnorm 2).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    · simpa [f1ContactToPhase, y0] using (hnorm 3).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- Contact map Φ_st and multiplier c_st extracted from phi_st
  let emb1 : P9Pt → F1PhasePt := fun y => f1ContactToPhase y 1
  have hemb1_an : ∀ y : P9Pt, AnalyticAt ℂ emb1 y := fun y => h4c2_analyticAt_emb1 y
  have hemb1_fd : ∀ (y w : P9Pt),
      fderiv ℂ emb1 y w = (![w 0, w 1, w 4], ![0, w 2, w 3]) := fun y w => by
    let A : P9Pt →L[ℂ] F1PhasePt :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u => (![u 0, u 1, u 4], ![0, u 2, u 3])
          map_add' := fun u v => Prod.ext (funext fun j => by fin_cases j <;> simp)
            (funext fun j => by fin_cases j <;> simp)
          map_smul' := fun s u => Prod.ext (funext fun j => by fin_cases j <;> simp)
            (funext fun j => by fin_cases j <;> simp) }
    have hEq : emb1 = fun u => (0, ![(1 : ℂ), 0, 0]) + A u := by
      funext u; refine Prod.ext (funext fun j => by fin_cases j <;> simp [emb1, f1ContactToPhase, A])
        (funext fun j => by fin_cases j <;> simp [emb1, f1ContactToPhase, A])
    rw [hEq]
    have hd : HasFDerivAt (fun u => ((0 : F1Coord), (![(1 : ℂ), 0, 0] : F1Coord)) + A u) (0 + A) y :=
      (hasFDerivAt_const ((0 : F1Coord), (![(1 : ℂ), 0, 0] : F1Coord)) y).add (A.hasFDerivAt (x := y))
    rw [zero_add] at hd
    rw [hd.fderiv]; rfl
  let Φ_st : P9Pt → P9Pt := fun y => f1PhaseToContact (phi_st (emb1 y))
  let c_st : P9Pt → ℂ := fun y => ((phi_st (emb1 y)).2 0)⁻¹
  have hp0_ne : ∀ y ∈ Metric.ball y0 r_init, (phi_st (emb1 y)).2 0 ≠ 0 :=
    fun y hy => hUOp i (hphi_maps (hy_in_tube y hy))
  have hc_st_ne : ∀ y ∈ Metric.ball y0 r_init, c_st y ≠ 0 :=
    fun y hy => inv_ne_zero (hp0_ne y hy)
  have hΦ_st_an : AnalyticOnNhd ℂ Φ_st (Metric.ball y0 r_init) := by
    intro y hy
    have h1 : AnalyticAt ℂ (phi_st ∘ emb1) y :=
      (hphi_an _ (hy_in_tube y hy)).comp (f := emb1) (hemb1_an y)
    have h2 : AnalyticAt ℂ f1PhaseToContact (phi_st (emb1 y)) :=
      h4c2_analyticAt_f1PhaseToContact (hp0_ne y hy)
    exact h2.comp (f := phi_st ∘ emb1) h1
  have hc_st_an : AnalyticOnNhd ℂ c_st (Metric.ball y0 r_init) := fun y hy =>
    ((h4c2_an_snd 0 _).comp (f := phi_st ∘ emb1)
      ((hphi_an _ (hy_in_tube y hy)).comp (f := emb1) (hemb1_an y))).inv (hp0_ne y hy)
  have hphi_eq_symp : ∀ q ∈ h3Tube V rZ rTh, f1PhaseToContact q ∈ Metric.ball y0 r_init →
      phi_st q = f1ContactSymplect Φ_st c_st q := fun q hq hqb => by
    have hq0' : q.2 0 ≠ 0 := hq.1
    have h1 := hphi_hom (emb1 (f1PhaseToContact q)) (hy_in_tube _ hqb) (q.2 0) hq0'
    have hemb : ((emb1 (f1PhaseToContact q)).1, q.2 0 • (emb1 (f1PhaseToContact q)).2) = q := by
      have := h4c2_f1ContactToPhase_smul (f1PhaseToContact q) 1 (q.2 0)
      rw [mul_one, h4c2_f1ContactToPhase_phaseToContact hq0'] at this
      exact this
    rw [hemb] at h1
    rw [h1]
    have hp := hp0_ne _ hqb
    have hr := h4c2_f1ContactToPhase_phaseToContact hp
    have hsm := h4c2_f1ContactToPhase_smul (f1PhaseToContact (phi_st (emb1 (f1PhaseToContact q))))
      ((phi_st (emb1 (f1PhaseToContact q))).2 0) (q.2 0)
    rw [hr] at hsm
    rw [hsm]
    simp only [f1ContactSymplect, Φ_st, c_st, inv_inv, mul_comm]
  have hΦ_cont : ∀ y ∈ Metric.ball y0 r_init, ∀ w : P9Pt,
      p81ContactForm (Φ_st y) (fderiv ℂ Φ_st y w) = c_st y * p81ContactForm y w := fun y hy w => by
    have hq := hy_in_tube y hy
    have hp0 := hp0_ne y hy
    have h1 := hphi_1form (emb1 y) hq (fderiv ℂ emb1 y w)
    rw [hemb1_fd y w] at h1
    have hrhs : ∑ a : Fin 3, (emb1 y).2 a * (![w 0, w 1, w 4] : F1Coord) a = p81ContactForm y w := by
      rw [Fin.sum_univ_three]
      change 1 * w 0 + (1 * y 2) * w 1 + (1 * y 3) * w 4 = w 0 + y 2 * w 1 + y 3 * w 4
      ring
    have hcomp_fderiv : fderiv ℂ (phi_st ∘ emb1) y w = fderiv ℂ phi_st (emb1 y) (fderiv ℂ emb1 y w) := by
      have hfd := ((hphi_an _ hq).differentiableAt.hasFDerivAt).comp y
        (hemb1_an y).differentiableAt.hasFDerivAt
      rw [hfd.fderiv]; rfl
    have hsum : ∑ a : Fin 3, (phi_st (emb1 y)).2 a * (fderiv ℂ (phi_st ∘ emb1) y w).1 a =
        p81ContactForm y w := by
      rw [← hrhs, hcomp_fderiv, hemb1_fd y w]; exact h1
    have hfdΦ : HasFDerivAt Φ_st
        ((fderiv ℂ f1PhaseToContact (phi_st (emb1 y))).comp (fderiv ℂ (phi_st ∘ emb1) y)) y := by
      change HasFDerivAt (f1PhaseToContact ∘ (phi_st ∘ emb1)) _ y
      exact (h4c2_analyticAt_f1PhaseToContact hp0).differentiableAt.hasFDerivAt.comp y
        ((hphi_an _ hq).comp (f := emb1) (hemb1_an y)).differentiableAt.hasFDerivAt
    obtain ⟨h0, h1', h4⟩ := h4c2_fderiv_p2c_coord hp0 (fderiv ℂ (phi_st ∘ emb1) y w)
    rw [hfdΦ.fderiv, ContinuousLinearMap.comp_apply, ← hsum, Fin.sum_univ_three]
    change fderiv ℂ f1PhaseToContact (phi_st (emb1 y)) (fderiv ℂ (phi_st ∘ emb1) y w) 0 +
        (phi_st (emb1 y)).2 1 / (phi_st (emb1 y)).2 0 *
          fderiv ℂ f1PhaseToContact (phi_st (emb1 y)) (fderiv ℂ (phi_st ∘ emb1) y w) 1 +
        (phi_st (emb1 y)).2 2 / (phi_st (emb1 y)).2 0 *
          fderiv ℂ f1PhaseToContact (phi_st (emb1 y)) (fderiv ℂ (phi_st ∘ emb1) y w) 4 =
      ((phi_st (emb1 y)).2 0)⁻¹ *
        ((phi_st (emb1 y)).2 0 * (fderiv ℂ (phi_st ∘ emb1) y w).1 0 +
          (phi_st (emb1 y)).2 1 * (fderiv ℂ (phi_st ∘ emb1) y w).1 1 +
          (phi_st (emb1 y)).2 2 * (fderiv ℂ (phi_st ∘ emb1) y w).1 2)
    rw [h0, h1', h4]
    field_simp
  -- Invert Φ_st locally at y0
  obtain ⟨r_inv, ΦInv_st, hr_inv, hr_inv_sub, hΦInv_an, hl_inv, hr_inv_eq⟩ :=
    hC2a.2.2.1 _ _ _ _ Metric.isOpen_ball (Metric.mem_ball_self hr_init)
      hΦ_st_an hc_st_an (hc_st_ne y0 (Metric.mem_ball_self hr_init)) hΦ_cont
  -- Quantize (Φ_st, ΦInv_st, c_st) locally at y0
  obtain ⟨r_tgt, r_src_in, U_sq, kq, kqInv, hr_tgt, hr_tgt_le, _, _,
    hUsqo, hUsqc, hUsqs, _, hUsq_sub, hΦ_cont_q, hΦInv_cont_q, hΦ_maps_q, hΦInv_maps_q,
    hΦ_lq, hΦ_rq, hkq, hkqInv, hkkInv_q, hkInvk_q⟩ :=
    hC2a.2.2.2.1 y0 r_inv Φ_st ΦInv_st c_st hr_inv
      (hΦ_st_an.mono hr_inv_sub) hΦInv_an (hc_st_an.mono hr_inv_sub)
      (hc_st_ne y0 (Metric.mem_ball_self hr_init))
      (fun y hy => hΦ_cont y (hr_inv_sub hy)) hl_inv hr_inv_eq
  let Φ_sym := f1ContactSymplect Φ_st c_st
  let ΦInv_sym := f1ContactSymplect ΦInv_st (fun z => (c_st (ΦInv_st z))⁻¹)
  let U_tq := h2ConicTube a0 r_tgt
  have hUtq_o : IsOpen U_tq := h4c2_isOpen_h2ConicTube a0 r_tgt
  have hUtq_c : f1IsConic U_tq := h4c2_isConic_h2ConicTube a0 r_tgt
  -- Every q ∈ U_tq has f1PhaseToContact q ∈ Metric.ball y0 r_tgt ⊆ Metric.ball y0 r_init
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  have hUtq_ball : ∀ q ∈ U_tq, f1PhaseToContact q ∈ Metric.ball y0 r_tgt := fun q hq => by
    have hsub : p9ToH2Pt (f1PhaseToContact q - y0) = p9ToH2Pt (f1PhaseToContact q) - a0 := by
      rw [← hL, map_sub, hL, hL]
    rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hq.2
  have hUtq_tube : U_tq ⊆ h3Tube V rZ rTh := fun q hq => by
    have hb : f1PhaseToContact q ∈ Metric.ball y0 r_init :=
      hr_inv_sub (Metric.ball_subset_ball hr_tgt_le (hUtq_ball q hq))
    have ht := hy_in_tube _ hb
    have h1 := h4c2_f1ContactToPhase_smul (f1PhaseToContact q) 1 (q.2 0)
    rw [mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at h1
    have hbase : h3BaseQ q = h3BaseQ (emb1 (f1PhaseToContact q)) := by
      rw [← h1]; rfl
    have hz : q.1 0 = (emb1 (f1PhaseToContact q)).1 0 := by rw [← h1]; rfl
    have hp1 : q.2 1 / q.2 0 = (emb1 (f1PhaseToContact q)).2 1 / (emb1 (f1PhaseToContact q)).2 0 := by
      simp [emb1, f1ContactToPhase, f1PhaseToContact]
    have hp2 : q.2 2 / q.2 0 = (emb1 (f1PhaseToContact q)).2 2 / (emb1 (f1PhaseToContact q)).2 0 := by
      simp [emb1, f1ContactToPhase, f1PhaseToContact]
    exact ⟨hq.1, by rw [hbase]; exact ht.2.1, by rw [hz]; exact ht.2.2.1,
      by rw [hp1]; exact ht.2.2.2.1, by rw [hp2]; exact ht.2.2.2.2⟩
  have hphi_eq_Utq : ∀ q ∈ U_tq, phi_st q = Φ_sym q := fun q hq =>
    hphi_eq_symp q (hUtq_tube hq) (hr_inv_sub (Metric.ball_subset_ball hr_tgt_le (hUtq_ball q hq)))
  have hUsq_UOp : U_sq ⊆ O.UOp i := fun z hz => by
    have hq : ΦInv_sym z ∈ U_tq := hΦInv_maps_q hz
    have h1 : Φ_sym (ΦInv_sym z) = z := hΦ_rq z hz
    rw [← hphi_eq_Utq _ hq] at h1
    rw [← h1]; exact hphi_maps (hUtq_tube hq)
  -- Compare kq and straight via T_h_4a_sheaf Part 2 to get unitary U on U_tq with straight = Ad(U) ∘ kq
  have hst_loc : f1IsSheafLocalOpMap U_sq U_tq straight Φ_sym := by
    intro V1 V2 h1o h1c h1s h2o h2c h2s hm
    have hm' : Set.MapsTo phi_st V2 V1 := fun q hq => by rw [hphi_eq_Utq q (h2s hq)]; exact hm hq
    have hL1 := hst_sheaf V1 V2 h1o h1c (h1s.trans hUsq_UOp) h2o h2c (h2s.trans hUtq_tube) hm'
    refine ⟨hL1.1, hL1.2.1, hL1.2.2.1, hL1.2.2.2.1, fun m P hP => ⟨(hL1.2.2.2.2.1 m P hP).1,
      fun q hq => by
        rw [(hL1.2.2.2.2.1 m P hP).2 q hq]; dsimp only; rw [hphi_eq_Utq q (h2s hq)]⟩,
      hL1.2.2.2.2.2.1, hL1.2.2.2.2.2.2⟩
  have hLoc_sym : ∀ q1 ∈ U_tq,
      let y1 := f1PhaseToContact q1
      ∃ (r1 : ℝ) (Φ1 Φ1Inv : P9Pt → P9Pt) (c1 : P9Pt → ℂ),
        0 < r1 ∧
        AnalyticOnNhd ℂ Φ1 (Metric.ball y1 r1) ∧
        AnalyticOnNhd ℂ Φ1Inv (Metric.ball (Φ1 y1) r1) ∧
        AnalyticOnNhd ℂ c1 (Metric.ball y1 r1) ∧
        c1 y1 ≠ 0 ∧
        (∀ y ∈ Metric.ball y1 r1, ∀ v : P9Pt,
          p81ContactForm (Φ1 y) (fderiv ℂ Φ1 y v) = c1 y * p81ContactForm y v) ∧
        (∀ᶠ y in 𝓝 y1, Φ1Inv (Φ1 y) = y) ∧
        (∀ᶠ z in 𝓝 (Φ1 y1), Φ1 (Φ1Inv z) = z) ∧
        h2ConicTube (p9ToH2Pt y1) r1 ⊆ U_tq ∧
        h2ConicTube (p9ToH2Pt (Φ1 y1)) r1 ⊆ U_sq ∧
        ∀ q ∈ h2ConicTube (p9ToH2Pt y1) r1, Φ_sym q = f1ContactSymplect Φ1 c1 q := by
    intro q1 hq1
    have hy1_b : f1PhaseToContact q1 ∈ Metric.ball y0 r_tgt := hUtq_ball q1 hq1
    have hq1_s : Φ_sym q1 ∈ U_sq := hΦ_maps_q hq1
    have hΦy1_eq : f1PhaseToContact (Φ_sym q1) = Φ_st (f1PhaseToContact q1) := by
      have hne : (c_st (f1PhaseToContact q1))⁻¹ * q1.2 0 ≠ 0 :=
        mul_ne_zero (inv_ne_zero (hc_st_ne _ (hr_inv_sub (Metric.ball_subset_ball hr_tgt_le hy1_b)))) hq1.1
      exact h4c2_f1PhaseToContact_contactToPhase _ hne
    have hΦy1_b : Φ_st (f1PhaseToContact q1) ∈ Metric.ball (Φ_st y0) r_inv := by
      have h1 := hUsq_sub hq1_s
      have hsub : p9ToH2Pt (f1PhaseToContact (Φ_sym q1) - Φ_st y0) =
          p9ToH2Pt (f1PhaseToContact (Φ_sym q1)) - p9ToH2Pt (Φ_st y0) := by
        rw [← hL, map_sub, hL, hL]
      rw [← hΦy1_eq, Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact h1.2
    obtain ⟨ra, hra, hra_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball _ hy1_b
    obtain ⟨rb, hrb, hrb_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball _ hΦy1_b
    obtain ⟨rc, hrc, hrc_sub⟩ := Metric.isOpen_iff.mp
      (hUsqo.preimage (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
      (Φ_st (f1PhaseToContact q1)) (by
        have hsc := hUsqc _ hq1_s ((Φ_sym q1).2 0)⁻¹ (inv_ne_zero (hUsqs hq1_s))
        have h1 := h4c2_f1ContactToPhase_smul (f1PhaseToContact (Φ_sym q1)) ((Φ_sym q1).2 0) ((Φ_sym q1).2 0)⁻¹
        rw [h4c2_f1ContactToPhase_phaseToContact (hUsqs hq1_s), inv_mul_cancel₀ (hUsqs hq1_s)] at h1
        rw [h1, hΦy1_eq] at hsc; exact hsc)
    let r1 : ℝ := min ra (min rb rc)
    have hr1 : 0 < r1 := by positivity
    have hsub_t : Metric.ball (f1PhaseToContact q1) r1 ⊆ Metric.ball y0 r_tgt :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hra_sub
    have hsub_s : Metric.ball (Φ_st (f1PhaseToContact q1)) r1 ⊆ Metric.ball (Φ_st y0) r_inv :=
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hrb_sub
    refine ⟨r1, Φ_st, ΦInv_st, c_st, hr1,
      hΦ_st_an.mono (hsub_t.trans ((Metric.ball_subset_ball hr_tgt_le).trans hr_inv_sub)),
      hΦInv_an.mono hsub_s,
      hc_st_an.mono (hsub_t.trans ((Metric.ball_subset_ball hr_tgt_le).trans hr_inv_sub)),
      hc_st_ne _ (hr_inv_sub (Metric.ball_subset_ball hr_tgt_le hy1_b)),
      fun y hy => hΦ_cont y (hr_inv_sub (Metric.ball_subset_ball hr_tgt_le (hsub_t hy))),
      ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr1)] with y hy
      have hqt : f1ContactToPhase y 1 ∈ U_tq := by
        refine ⟨one_ne_zero, ?_⟩
        rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]
        have hsub : p9ToH2Pt y - a0 = p9ToH2Pt (y - y0) := by
          dsimp only [a0]; rw [← hL y, ← hL y0, ← map_sub, hL]
        rw [hsub, h4c2_norm_p9ToH2]
        simpa only [Metric.mem_ball, dist_eq_norm] using hsub_t hy
      have hlr := congrArg f1PhaseToContact (hΦ_lq _ hqt)
      have hcne : (c_st y)⁻¹ * 1 ≠ 0 := by
        simpa using inv_ne_zero (hc_st_ne y (hr_inv_sub (Metric.ball_subset_ball hr_tgt_le (hsub_t hy))))
      have h1 : f1PhaseToContact (Φ_sym (f1ContactToPhase y 1)) = Φ_st y := by
        change f1PhaseToContact (f1ContactToPhase (Φ_st (f1PhaseToContact (f1ContactToPhase y 1)))
          ((c_st (f1PhaseToContact (f1ContactToPhase y 1)))⁻¹ * 1)) = Φ_st y
        rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero,
          h4c2_f1PhaseToContact_contactToPhase _ hcne]
      have h2' : (Φ_sym (f1ContactToPhase y 1)).2 0 = (c_st y)⁻¹ * 1 := by
        change (c_st (f1PhaseToContact (f1ContactToPhase y 1)))⁻¹ * 1 = (c_st y)⁻¹ * 1
        rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]
      have hcne2 : ((c_st (ΦInv_st (Φ_st y)))⁻¹)⁻¹ * ((c_st y)⁻¹ * 1) ≠ 0 := by
        intro h0
        have h4 : (ΦInv_sym (Φ_sym (f1ContactToPhase y 1))).2 0 = 1 := by
          dsimp only [Φ_sym, ΦInv_sym]; rw [hΦ_lq _ hqt]; rfl
        have h5 : (ΦInv_sym (Φ_sym (f1ContactToPhase y 1))).2 0 =
            ((c_st (ΦInv_st (Φ_st y)))⁻¹)⁻¹ * ((c_st y)⁻¹ * 1) := by
          change ((c_st (ΦInv_st (f1PhaseToContact (Φ_sym (f1ContactToPhase y 1)))))⁻¹)⁻¹ *
            (Φ_sym (f1ContactToPhase y 1)).2 0 = _
          rw [h1, h2']
        rw [h5] at h4; exact one_ne_zero (h4.symm.trans h0)
      change f1PhaseToContact (f1ContactToPhase (ΦInv_st (f1PhaseToContact (Φ_sym (f1ContactToPhase y 1))))
        (((c_st (ΦInv_st (f1PhaseToContact (Φ_sym (f1ContactToPhase y 1)))))⁻¹)⁻¹ *
          (Φ_sym (f1ContactToPhase y 1)).2 0)) = _ at hlr
      rw [h1, h2', h4c2_f1PhaseToContact_contactToPhase _ hcne2,
        h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] at hlr
      exact hlr
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr1)] with z hz
      have hqs : f1ContactToPhase z 1 ∈ U_sq :=
        hrc_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
      have hrr := congrArg f1PhaseToContact (hΦ_rq _ hqs)
      have h3 : ΦInv_sym (f1ContactToPhase z 1) ∈ U_tq := hΦInv_maps_q hqs
      have h4 : (ΦInv_sym (f1ContactToPhase z 1)).2 0 ≠ 0 := h3.1
      have h1 : f1PhaseToContact (ΦInv_sym (f1ContactToPhase z 1)) = ΦInv_st z := by
        have h0 : f1PhaseToContact (f1ContactToPhase z 1) = z := h4c2_f1PhaseToContact_contactToPhase z one_ne_zero
        have h4' : (((fun w => (c_st (ΦInv_st w))⁻¹) (f1PhaseToContact (f1ContactToPhase z 1)))⁻¹ *
            (f1ContactToPhase z 1).2 0) ≠ 0 := h4
        change f1PhaseToContact (f1ContactToPhase (ΦInv_st (f1PhaseToContact (f1ContactToPhase z 1))) _) = _
        rw [h4c2_f1PhaseToContact_contactToPhase _ h4', h0]
      have h5 : (Φ_sym (ΦInv_sym (f1ContactToPhase z 1))).2 0 = 1 := by
        dsimp only [Φ_sym, ΦInv_sym]; rw [hΦ_rq _ hqs]; rfl
      change f1PhaseToContact (f1ContactToPhase (Φ_st (f1PhaseToContact (ΦInv_sym (f1ContactToPhase z 1))))
        ((c_st (f1PhaseToContact (ΦInv_sym (f1ContactToPhase z 1))))⁻¹ *
          (ΦInv_sym (f1ContactToPhase z 1)).2 0)) = _ at hrr
      have h6 : (c_st (f1PhaseToContact (ΦInv_sym (f1ContactToPhase z 1))))⁻¹ *
          (ΦInv_sym (f1ContactToPhase z 1)).2 0 ≠ 0 := by
        intro h0; exact one_ne_zero (h5.symm.trans h0)
      rw [h4c2_f1PhaseToContact_contactToPhase _ h6, h1,
        h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] at hrr
      exact hrr
    · intro q hq
      refine ⟨hq.1, ?_⟩
      have hsub1 : p9ToH2Pt (f1PhaseToContact q - f1PhaseToContact q1) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q1) := by rw [← hL, map_sub, hL, hL]
      have hqb : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q1) r1 := by
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub1]; exact hq.2
      have hsub2 : p9ToH2Pt (f1PhaseToContact q) - a0 = p9ToH2Pt (f1PhaseToContact q - y0) := by
        dsimp only [a0]; rw [← hL (f1PhaseToContact q), ← hL y0, ← map_sub, hL]
      rw [hsub2, h4c2_norm_p9ToH2]
      simpa only [Metric.mem_ball, dist_eq_norm] using hsub_t hqb
    · intro q hq
      have hsub1 : p9ToH2Pt (f1PhaseToContact q - Φ_st (f1PhaseToContact q1)) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_st (f1PhaseToContact q1)) := by
        rw [← hL, map_sub, hL, hL]
      have hqb : f1PhaseToContact q ∈ Metric.ball (Φ_st (f1PhaseToContact q1)) r1 := by
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub1]; exact hq.2
      have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ U_sq :=
        hrc_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqb)
      have hsc := hUsqc _ h1 (q.2 0) hq.1
      rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at hsc
      exact hsc
  obtain ⟨U, hUa, hU1, hUL, hUR, hUad⟩ := hC2a.2.2.2.2.2 U_sq U_tq Φ_sym kq straight
    hUsqo hUsqc hUsqs hUtq_o hUtq_c (fun _ h => h.1) hLoc_sym hkq hst_loc
  have hU_adja : f1ZIsAnalytic 0 U_tq (f1ZAdjoint 0 U) := h4c2_f1ZAdjoint_analytic hF1 hUa
  have hU_adj1 : f1FirstUnitClass U_tq (f1ZAdjoint 0 U) := h4c2_f1ZAdjoint_firstUnit hF1 hUa hU1
  have hAd_adj := hH4a.2.2.1 U_tq (f1ZAdjoint 0 U) hUtq_o hUtq_c (fun _ h => h.1)
    hU_adja hU_adj1
    (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUtq_o 0 0 (h4c2_f1ZAdjoint_invol hF1 hUa)
      (h4c2_f1ZEqOn_refl _ _)) hUR)
    (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hUtq_o 0 0 (h4c2_f1ZEqOn_refl _ _)
      (h4c2_f1ZAdjoint_invol hF1 hUa)) hUL)
  let straightInv : F1ZSym → F1ZSym := fun Q => kqInv (h4AdUnit U_tq (f1ZAdjoint 0 U) Q)
  have hstInv_sheaf_q : f1IsSheafLocalOpMap U_tq U_sq straightInv ΦInv_sym := by
    have hcomp := h4c2_f1IsSheafLocalOpMap_comp' hUtq_o hUtq_c
      continuousOn_id (fun _ _ _ _ => rfl) hΦInv_maps_q hAd_adj.1 hkqInv
    exact hcomp
  -- Shrink to a metric ball V' around q0v with h3Tube V' r' r' ⊆ U_tq
  let r' : ℝ := min (r_tgt / 2) (min rV (min rZ rTh))
  have hr' : 0 < r' := by positivity
  have hr'_le_V : r' ≤ rV := (min_le_right _ _).trans (min_le_left _ _)
  have hr'_le_Z : r' ≤ rZ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr'_le_Th : r' ≤ rTh := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr'_lt_tgt : r' < r_tgt := (min_le_left _ _).trans_lt (half_lt_self hr_tgt)
  let V' : Set H3ModQ := Metric.ball q0v r'
  have hV'o : IsOpen V' := Metric.isOpen_ball
  have hV'c : IsPreconnected V' := (convex_ball q0v r').isPreconnected
  have hq0V' : q0v ∈ V' := Metric.mem_ball_self hr'
  have hV'_sub : V' ⊆ V := (Metric.ball_subset_ball hr'_le_V).trans hrV_sub
  have hT'_sub_Utq : h3Tube V' r' r' ⊆ U_tq := fun q hq => by
    refine ⟨hq.1, ?_⟩
    have hsub : p9ToH2Pt (f1PhaseToContact q) - a0 = p9ToH2Pt (f1PhaseToContact q - y0) := by
      dsimp only [a0]; rw [← hL (f1PhaseToContact q - y0), map_sub, hL, hL]
    rw [hsub, h4c2_norm_p9ToH2, pi_norm_lt_iff hr_tgt]
    have hq_ball : ∀ j : Fin 2, ‖h3BaseQ q j - q0v j‖ < r' := fun j =>
      (norm_le_pi_norm (h3BaseQ q - q0v) j).trans_lt (by simpa [V', Metric.mem_ball, dist_eq_norm] using hq.2.1)
    intro k; fin_cases k
    · exact lt_trans (by simpa [f1PhaseToContact, y0] using hq.2.2.1) hr'_lt_tgt
    · exact lt_trans (by simpa [f1PhaseToContact, h3BaseQ, q0v, y0] using hq_ball 0) hr'_lt_tgt
    · exact lt_trans (by simpa [f1PhaseToContact, y0] using hq.2.2.2.1) hr'_lt_tgt
    · exact lt_trans (by simpa [f1PhaseToContact, y0] using hq.2.2.2.2) hr'_lt_tgt
    · exact lt_trans (by simpa [f1PhaseToContact, h3BaseQ, q0v, y0] using hq_ball 1) hr'_lt_tgt
  have hT'_open : IsOpen (h3Tube V' r' r') := by
    have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
    have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V'} := by
      refine hV'o.preimage (continuous_pi fun j => ?_)
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst
    have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < r'} :=
      isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
    have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < r'} := by
      have hc1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q | q.2 0 ≠ 0} :=
        (((continuous_apply 1).comp continuous_snd).continuousOn.div
          ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm
      exact hc1.isOpen_inter_preimage h1 isOpen_Iio
    have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < r'} := by
      have hc2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q | q.2 0 ≠ 0} :=
        (((continuous_apply 2).comp continuous_snd).continuousOn.div
          ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm
      exact hc2.isOpen_inter_preimage h1 isOpen_Iio
    have hEq : h3Tube V' r' r' = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V'}) ∩
        ({q | ‖q.1 0‖ < r'} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < r'} ∩
          {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < r'})) := by
      ext q; simp [h3Tube]; tauto
    rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))
  have hT'_conic : f1IsConic (h3Tube V' r' r') := fun q hq c hc =>
    ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
      by simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1,
      by simpa only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2⟩
  let U_s : Set F1PhasePt := U_sq ∩ ΦInv_sym ⁻¹' (h3Tube V' r' r')
  have hUs_o : IsOpen U_s := hΦInv_cont_q.isOpen_inter_preimage hUsqo hT'_open
  have hUs_c : f1IsConic U_s := fun z ⟨hz1, hz2⟩ c hc =>
    ⟨hUsqc z hz1 c hc, by
      change ΦInv_sym (z.1, c • z.2) ∈ h3Tube V' r' r'
      dsimp only [ΦInv_sym]; rw [h4c2_f1ContactSymplect_smul _ _ z hc]
      exact hT'_conic _ hz2 c hc⟩
  have hUs_sub_sq : U_s ⊆ U_sq := Set.inter_subset_left
  have hUs_UOp : U_s ⊆ O.UOp i := hUs_sub_sq.trans hUsq_UOp
  have hΦ_maps' : Set.MapsTo phi_st (h3Tube V' r' r') U_s := fun q hq => by
    rw [hphi_eq_Utq q (hT'_sub_Utq hq)]
    exact ⟨hΦ_maps_q (hT'_sub_Utq hq), by
      simp only [Set.mem_preimage, Φ_sym, ΦInv_sym, hΦ_lq q (hT'_sub_Utq hq)]; exact hq⟩
  have hΦInv_maps' : Set.MapsTo ΦInv_sym U_s (h3Tube V' r' r') := fun _ hz => hz.2
  have hΦ_l' : ∀ q ∈ h3Tube V' r' r', ΦInv_sym (phi_st q) = q := fun q hq => by
    rw [hphi_eq_Utq q (hT'_sub_Utq hq)]; exact hΦ_lq q (hT'_sub_Utq hq)
  have hΦ_r' : ∀ z ∈ U_s, phi_st (ΦInv_sym z) = z := fun z hz => by
    rw [hphi_eq_Utq _ (hT'_sub_Utq hz.2)]; exact hΦ_rq z hz.1
  -- Analyticity of ΦInv_sym on U_s
  have hΦInv_an_Us : AnalyticOnNhd ℂ ΦInv_sym U_s := by
    intro z hz
    have hz_ball : f1PhaseToContact z ∈ Metric.ball (Φ_st y0) r_inv := by
      have hz_t := hUsq_sub hz.1
      have hsub : p9ToH2Pt (f1PhaseToContact z - Φ_st y0) =
          p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt (Φ_st y0) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hz_t.2
    have hfz_ball : ΦInv_st (f1PhaseToContact z) ∈ Metric.ball y0 r_init := by
      have h1 := hUtq_ball (ΦInv_sym z) (hT'_sub_Utq hz.2)
      have hz0 : z.2 0 ≠ 0 := hUsqs hz.1
      have hΦInv_z0 : (ΦInv_sym z).2 0 ≠ 0 := (hT'_sub_Utq hz.2).1
      have hfz_eq : f1PhaseToContact (ΦInv_sym z) = ΦInv_st (f1PhaseToContact z) :=
        h4c2_f1PhaseToContact_contactToPhase _ hΦInv_z0
      rw [hfz_eq] at h1
      exact hr_inv_sub (Metric.ball_subset_ball hr_tgt_le h1)
    have hp2c_an : AnalyticAt ℂ f1PhaseToContact z := h4c2_analyticAt_f1PhaseToContact (hUsqs hz.1)
    have hcomp_an : AnalyticAt ℂ (ΦInv_st ∘ f1PhaseToContact) z :=
      (hΦInv_an _ hz_ball).comp (f := f1PhaseToContact) hp2c_an
    have hc_an : AnalyticAt ℂ (fun q => c_st (ΦInv_st (f1PhaseToContact q)) * q.2 0) z :=
      ((hc_st_an _ hfz_ball).comp (f := ΦInv_st ∘ f1PhaseToContact) hcomp_an).mul
        (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt z)
    have hEq : ΦInv_sym = fun q => f1ContactToPhase (ΦInv_st (f1PhaseToContact q))
        (c_st (ΦInv_st (f1PhaseToContact q)) * q.2 0) := by
      funext q; simp [ΦInv_sym, f1ContactSymplect]
    rw [hEq]
    have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
        (ΦInv_st (f1PhaseToContact z), c_st (ΦInv_st (f1PhaseToContact z)) * z.2 0) :=
      h4c2_analyticAt_c2p _
    exact hc2p_an.comp
      (f := fun q => (ΦInv_st (f1PhaseToContact q), c_st (ΦInv_st (f1PhaseToContact q)) * q.2 0))
      (h4c2_analyticAt_prodMk hcomp_an hc_an)
  -- Two-sided inverses for straight and straightInv on conic open subsets of U_s and h3Tube V' r' r'
  have hstInv_st : ∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_s →
      ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv (straight P)) P := by
    intro V1 h1o h1c h1s m P hP
    let V2 : Set F1PhasePt := h3Tube V' r' r' ∩ Φ_sym ⁻¹' V1
    have hV2o : IsOpen V2 := (hΦ_cont_q.mono hT'_sub_Utq).isOpen_inter_preimage hT'_open h1o
    have hV2c : f1IsConic V2 := fun q ⟨h1, h2⟩ c hc =>
      ⟨hT'_conic q h1 c hc, by
        change Φ_sym (q.1, c • q.2) ∈ V1
        dsimp only [Φ_sym]; rw [h4c2_f1ContactSymplect_smul _ _ q hc]; exact h1c _ h2 c hc⟩
    have hV2s : V2 ⊆ U_tq := Set.inter_subset_left.trans hT'_sub_Utq
    have hstP_eq : f1ZEqOn V2 (straight P)
        (f1ZProd m 0 (f1ZProd 0 m U (kq P)) (f1ZAdjoint 0 U)) :=
      hUad V1 V2 h1o h1c (h1s.trans hUs_sub_sq) hV2o hV2c hV2s (fun _ h => h.2) m P hP
    have hkqP : f1ZIsAnalytic m V2 (kq P) :=
      ((hkq V1 V2 h1o h1c (h1s.trans hUs_sub_sq) hV2o hV2c hV2s (fun _ h => h.2)).2.2.2.2.1 m P hP).1
    have hstP_an : f1ZIsAnalytic m V2 (straight P) :=
      ((hst_loc V1 V2 h1o h1c (h1s.trans hUs_sub_sq) hV2o hV2c hV2s (fun _ h => h.2)).2.2.2.2.1 m P hP).1
    have hUa_v := h4c2_f1ZIsAnalytic_mono hV2o hV2c hV2s hUa
    have hUadja_v := h4c2_f1ZAdjoint_analytic hF1 hUa_v
    have hUL_v := h4c2_f1ZEqOn_mono hV2s hUL
    have hUR_v := h4c2_f1ZEqOn_mono hV2s hUR
    have hAd_un : f1ZEqOn V2 (h4AdUnit U_tq (f1ZAdjoint 0 U) (straight P)) (kq P) := by
      refine h4c2_f1ZEqOn_trans (hAd_adj.2 V2 m (straight P) hV2o hV2c hV2s hstP_an).1 ?_
      refine h4c2_f1ZEqOn_trans
        (h4c2_f1ZProd_congr hV2o m 0 (h4c2_f1ZProd_congr hV2o 0 m (h4c2_f1ZEqOn_refl _ _) hstP_eq)
          (h4c2_f1ZAdjoint_invol hF1 hUa_v)) ?_
      have hUk := h4c2_f1ZProd_analytic hF1 hUa_v hkqP
      have ha1 := h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hUadja_v hUk hUadja_v)
      have ha2 := h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hUadja_v hUa_v hkqP)
      have hleft : f1ZEqOn V2
          (f1ZProd 0 m (f1ZAdjoint 0 U) (f1ZProd m 0 (f1ZProd 0 m U (kq P)) (f1ZAdjoint 0 U)))
          (f1ZProd m 0 (kq P) (f1ZAdjoint 0 U)) := by
        refine h4c2_f1ZEqOn_trans (by simpa only [zero_add, add_zero] using ha1) ?_
        refine h4c2_f1ZProd_congr hV2o m 0 ?_ (h4c2_f1ZEqOn_refl _ _)
        exact h4c2_f1ZEqOn_trans (by simpa only [zero_add] using ha2)
          (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hV2o 0 m hUL_v (h4c2_f1ZEqOn_refl _ _))
            (h4c2_f1ZProd_one_left hF1 hkqP))
      refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hV2o m 0 hleft (h4c2_f1ZEqOn_refl _ _)) ?_
      have ha3 := h4c2_f1ZProd_assoc hF1 hkqP hUadja_v hUa_v
      exact h4c2_f1ZEqOn_trans (by simpa only [add_zero] using ha3)
        (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hV2o m 0 (h4c2_f1ZEqOn_refl _ _) hUL_v)
          (h4c2_f1ZProd_one_right hF1 hkqP))
    have hcongr := (hkqInv V2 V1 hV2o hV2c hV2s h1o h1c (h1s.trans hUs_sub_sq) fun z hz =>
      ⟨hΦInv_maps' (h1s hz), by
        change Φ_sym (ΦInv_sym z) ∈ V1
        dsimp only [Φ_sym, ΦInv_sym]; rw [hΦ_rq z (hUs_sub_sq (h1s hz))]; exact hz⟩).1 _ _ hAd_un
    exact h4c2_f1ZEqOn_trans hcongr (hkInvk_q V1 h1o h1c (h1s.trans hUs_sub_sq) m P hP)
  have hst_stInv : ∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V' r' r' →
      ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (straightInv Q)) Q := by
    intro V2 h2o h2c h2s m Q hQ
    have h2s_q : V2 ⊆ U_tq := h2s.trans hT'_sub_Utq
    let V1 : Set F1PhasePt := U_s ∩ ΦInv_sym ⁻¹' V2
    have hV1o : IsOpen V1 := (hΦInv_cont_q.mono hUs_sub_sq).isOpen_inter_preimage hUs_o h2o
    have hV1c : f1IsConic V1 := fun z ⟨h1, h2⟩ c hc =>
      ⟨hUs_c z h1 c hc, by
        change ΦInv_sym (z.1, c • z.2) ∈ V2
        dsimp only [ΦInv_sym]; rw [h4c2_f1ContactSymplect_smul _ _ z hc]; exact h2c _ h2 c hc⟩
    have hQad_an : f1ZIsAnalytic m V2 (h4AdUnit U_tq (f1ZAdjoint 0 U) Q) :=
      ((hAd_adj.1 V2 V2 h2o h2c h2s_q h2o h2c h2s_q (fun _ h => h)).2.2.2.2.1 m Q hQ).1
    have hstInv_an : f1ZIsAnalytic m V1 (straightInv Q) :=
      ((hkqInv V2 V1 h2o h2c h2s_q hV1o hV1c (Set.inter_subset_left.trans hUs_sub_sq)
        (fun _ h => h.2)).2.2.2.2.1 m _ hQad_an).1
    have h1 := hUad V1 V2 hV1o hV1c (Set.inter_subset_left.trans hUs_sub_sq) h2o h2c h2s_q
      (fun q hq => ⟨hΦ_maps' (h2s hq) |> fun h => by rw [← hphi_eq_Utq q (h2s_q hq)]; exact h, by
        change ΦInv_sym (Φ_sym q) ∈ V2
        dsimp only [Φ_sym, ΦInv_sym]; rw [hΦ_lq q (h2s_q hq)]; exact hq⟩)
      m (straightInv Q) hstInv_an
    have h2 := hkkInv_q V2 h2o h2c h2s_q m (h4AdUnit U_tq (f1ZAdjoint 0 U) Q) hQad_an
    have h3 := (hAd_adj.2 V2 m Q h2o h2c h2s_q hQ).1
    have hUa_v := h4c2_f1ZIsAnalytic_mono h2o h2c h2s_q hUa
    have hUadja_v := h4c2_f1ZAdjoint_analytic hF1 hUa_v
    have hUL_v := h4c2_f1ZEqOn_mono h2s_q hUL
    have hUR_v := h4c2_f1ZEqOn_mono h2s_q hUR
    refine h4c2_f1ZEqOn_trans h1 ?_
    refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr h2o m 0
      (h4c2_f1ZProd_congr h2o 0 m (h4c2_f1ZEqOn_refl _ _) (h4c2_f1ZEqOn_trans h2 h3))
      (h4c2_f1ZEqOn_refl _ _)) ?_
    refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr h2o m 0
      (h4c2_f1ZProd_congr h2o 0 m (h4c2_f1ZEqOn_refl _ _)
        (h4c2_f1ZProd_congr h2o m 0 (h4c2_f1ZEqOn_refl _ _) (h4c2_f1ZAdjoint_invol hF1 hUa_v)))
      (h4c2_f1ZEqOn_refl _ _)) ?_
    have hUQ := h4c2_f1ZProd_analytic hF1 hUadja_v hQ
    have ha1 := h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hUa_v hUQ hUa_v)
    have ha2 := h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hUa_v hUadja_v hQ)
    have hleft : f1ZEqOn V2
        (f1ZProd 0 m U (f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 U) Q) U))
        (f1ZProd m 0 Q U) := by
      refine h4c2_f1ZEqOn_trans (by simpa only [zero_add, add_zero] using ha1) ?_
      refine h4c2_f1ZProd_congr h2o m 0 ?_ (h4c2_f1ZEqOn_refl _ _)
      exact h4c2_f1ZEqOn_trans (by simpa only [zero_add] using ha2)
        (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr h2o 0 m hUR_v (h4c2_f1ZEqOn_refl _ _))
          (h4c2_f1ZProd_one_left hF1 hQ))
    refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr h2o m 0 hleft (h4c2_f1ZEqOn_refl _ _)) ?_
    have ha3 := h4c2_f1ZProd_assoc hF1 hQ hUa_v hUadja_v
    exact h4c2_f1ZEqOn_trans (by simpa only [add_zero] using ha3)
      (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr h2o m 0 (h4c2_f1ZEqOn_refl _ _) hUR_v)
        (h4c2_f1ZProd_one_right hF1 hQ))
  -- OpModDomLiftsInto O x i U_s W'
  let W' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V' ∧ pt.2 ≠ 0}
  have hW'_open : IsOpen W' := h4c2_isOpen_opCone hV'o
  have hW'_sub_dom : W' ⊆ O.modDom x i := fun pt ⟨hq, ht⟩ => hV_dom _ (hV'_sub hq) pt.2 ht
  have hLifts : OpModDomLiftsInto O x i U_s W' := by
    refine ⟨hUs_o, hUs_c, hUs_UOp, hW'_open, fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
      hW'_sub_dom, fun pt hpt => ?_⟩
    have hdom := hW'_sub_dom hpt
    have hIn : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 pt.1) i :=
      ((hStd.2.1 i pt.1 pt.2).mp hdom).2
    refine ⟨hIn, ?_⟩
    let q_lam : F1PhasePt := (![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0])
    have hq_lam_T' : q_lam ∈ h3Tube V' r' r' :=
      ⟨one_ne_zero, hpt.1, by simp [q_lam, hr'], by simp [q_lam, hr'], by simp [q_lam, hr']⟩
    have hq_lam_T : q_lam ∈ h3Tube V rZ rTh := hUtq_tube (hT'_sub_Utq hq_lam_T')
    have hq_lam_L : q_lam ∈ h3Lambda0Set := ⟨rfl, rfl, rfl, one_ne_zero⟩
    obtain ⟨t', ht', hpeq⟩ := hphi_lam q_lam ⟨hq_lam_T, hq_lam_L⟩
    have hmem_Us : phi_st q_lam ∈ U_s := hΦ_maps' hq_lam_T'
    rw [hpeq] at hmem_Us
    have hsc := hUs_c _ hmem_Us (pt.2 * t'⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht'))
    rw [h4c2_f1ContactToPhase_smul] at hsc
    have hmul : pt.2 * t'⁻¹ * t' = pt.2 := by field_simp [ht']
    have hq_eq : (h3BaseQ q_lam 0, h3BaseQ q_lam 1) = pt.1 := Prod.ext rfl rfl
    rw [hmul, hq_eq] at hsc; exact hsc
  have hT'_sub_T : h3Tube V' r' r' ⊆ h3Tube V rZ rTh := hT'_sub_Utq.trans hUtq_tube
  refine ⟨V', r', r', U_s, phi_st, ΦInv_sym, straight, straightInv, iso, isoInv,
    hV'o, hV'c, hq0V', hr', hr', fun q hq t ht => hV_dom q (hV'_sub hq) t ht,
    hUs_o, hUs_c, hUs_UOp, hLifts,
    hphi_an.mono hT'_sub_T, hΦInv_an_Us, hΦ_maps', hΦInv_maps', hΦ_l', hΦ_r',
    fun q hq c hc => hphi_hom q (hT'_sub_T hq) c hc,
    fun z _ c hc => h4c2_f1ContactSymplect_smul _ _ z hc,
    fun q hq v => hphi_1form q (hT'_sub_T hq) v,
    fun q ⟨hq1, hq2⟩ => hphi_lam q ⟨hT'_sub_T hq1, hq2⟩,
    fun V1 V2 h1o h1c h1s h2o h2c h2s hm =>
      hst_sheaf V1 V2 h1o h1c (h1s.trans hUs_UOp) h2o h2c (h2s.trans hT'_sub_T) hm,
    fun V1 V2 h1o h1c h1s h2o h2c h2s hm =>
      hstInv_sheaf_q V1 V2 h1o h1c (h1s.trans hT'_sub_Utq) h2o h2c (h2s.trans hUs_sub_sq) hm,
    hstInv_st, hst_stInv, fun V'' hV''o hV''sub => ?_⟩
  have hW''eq : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0} =
      {pt ∈ O.modDom x i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V''} := by
    ext pt; constructor
    · rintro ⟨hq, ht⟩; exact ⟨hV_dom _ (hV'_sub (hV''sub hq)) pt.2 ht, hq⟩
    · rintro ⟨hd, hq⟩; exact ⟨hq, (hStd.1 i).2 pt hd |>.1⟩
  have hi := hiso V'' hV''o (hV''sub.trans hV'_sub)
  rw [← hW''eq] at hi
  exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1,
    fun U'' rZ'' rTh'' hrZ'' hrZ''le hrTh'' hrTh''le hU''o hU''c hU''s hm m d P v hP hv =>
      hi.2.2.2.2.2 U'' rZ'' rTh'' hrZ'' (hrZ''le.trans hr'_le_Z) hrTh'' (hrTh''le.trans hr'_le_Th)
        hU''o hU''c (hU''s.trans hUs_UOp) hm m d P v hP hv⟩

/-- `h4GermStdModAct Q` is unconditionally `ℂ`-linear on analytic module sections for every `Q`. -/
private lemma h4c2_h4GermStdModAct_linear
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    {W : Set ((ℂ × ℂ) × ℂ)} {d : ℤ} (Q : F1ZSym)
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    (∀ v1 v2, opModIsAnalytic d W v1 → opModIsAnalytic d W v2 →
      opModEqOn W (h4GermStdModAct Q (opModAdd v1 v2))
        (opModAdd (h4GermStdModAct Q v1) (h4GermStdModAct Q v2))) ∧
    (∀ (s : ℂ) v, opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct Q (opModSmul s v))
        (opModSmul s (h4GermStdModAct Q v))) := by
  have hloc : ∀ pt ∈ W, ∀ k : ℤ,
      (∀ v1 v2, opModIsAnalytic d W v1 → opModIsAnalytic d W v2 →
        h4GermStdModAct Q (opModAdd v1 v2) k pt.1 pt.2 =
          opModAdd (h4GermStdModAct Q v1) (h4GermStdModAct Q v2) k pt.1 pt.2) ∧
      (∀ (s : ℂ) v, opModIsAnalytic d W v →
        h4GermStdModAct Q (opModSmul s v) k pt.1 pt.2 =
          opModSmul s (h4GermStdModAct Q v) k pt.1 pt.2) := by
    intro pt hpt k
    by_cases hQ : ∃ m : ℤ, ∃ (V : Set H3ModQ) (rZ rTh : ℝ),
        0 < rZ ∧ 0 < rTh ∧ IsOpen V ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧
        f1ZIsAnalytic m (h3Tube V rZ rTh) Q
    · rcases hQ with ⟨m, V, rZ, rTh, hrZ, hrTh, hVo, hptV, hQa⟩
      let V_W : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W}
      have ⟨hVWo, hWeq, _⟩ := h4c2_opMod_conic_eq_cone hWo hWc
      let V0 : Set H3ModQ := V ∩ V_W
      have hV0o : IsOpen V0 := hVo.inter hVWo
      have hptV0 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ V0 := ⟨hptV, by
        have h1 := hpt; rw [hWeq] at h1; exact h1.1⟩
      let W0 : Set ((ℂ × ℂ) × ℂ) := {z | (![z.1.1, z.1.2] : H3ModQ) ∈ V0 ∧ z.2 ≠ 0}
      have hW0o : IsOpen W0 := h4c2_isOpen_opCone hV0o
      have hW0c : ∀ z ∈ W0, z.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (z.1, c * z.2) ∈ W0 :=
        fun z hz => ⟨hz.2, fun c hc => ⟨hz.1, mul_ne_zero hc hz.2⟩⟩
      have hW0sub : W0 ⊆ W := fun z hz => by rw [hWeq]; exact ⟨hz.1.2, hz.2⟩
      have hptW0 : pt ∈ W0 := ⟨hptV0, (hWc pt hpt).1⟩
      have hT0sub : h3Tube V0 rZ rTh ⊆ h3Tube V rZ rTh := fun q hq => ⟨hq.1, hq.2.1.1, hq.2.2⟩
      have hQa0 : f1ZIsAnalytic m (h3Tube V0 rZ rTh) Q :=
        h4c2_f1ZIsAnalytic_mono (h4c2_isOpen_h3Tube hV0o rZ rTh) (h4c2_isConic_h3Tube V0 rZ rTh)
          hT0sub hQa
      have hG1act := hG1.2.2.2.1 V0 rZ rTh hV0o hrZ hrTh
      have hW0_h3 : opModToH3Set W0 = g1ConeDom V0 := by
        ext ⟨q, t⟩
        have hq : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
        simp [opModToH3Set, W0, g1ConeDom, hq]
      constructor
      · intro v1 v2 hv1 hv2
        have hv1_0 := h4c2_opModIsAnalytic_mono hW0o hW0c hW0sub hv1
        have hv2_0 := h4c2_opModIsAnalytic_mono hW0o hW0c hW0sub hv2
        have hv12_0 := h4c2_opModIsAnalytic_add hv1_0 hv2_0
        have he1 := hH4b2.1.2.2 V0 rZ rTh W0 m d Q v1 hV0o hrZ hrTh hW0o (fun z hz => ⟨hz.2, hz.1⟩) hQa0 hv1_0
        have he2 := hH4b2.1.2.2 V0 rZ rTh W0 m d Q v2 hV0o hrZ hrTh hW0o (fun z hz => ⟨hz.2, hz.1⟩) hQa0 hv2_0
        have he12 := hH4b2.1.2.2 V0 rZ rTh W0 m d Q (opModAdd v1 v2) hV0o hrZ hrTh hW0o (fun z hz => ⟨hz.2, hz.1⟩) hQa0 hv12_0
        rw [he12 k pt hptW0, opModAdd, he1 k pt hptW0, he2 k pt hptW0]
        have hf1 : g1ModIsAnalytic d (g1ConeDom V0) (opModToH3Form d v1) := by rw [← hW0_h3]; exact hv1_0.2
        have hf2 : g1ModIsAnalytic d (g1ConeDom V0) (opModToH3Form d v2) := by rw [← hW0_h3]; exact hv2_0.2
        have hact := hG1act.2.2.2.2.2.1 m d Q (opModToH3Form d v1) (opModToH3Form d v2) hQa0 hf1 hf2
        simp only [opStdModAct, opModOfH3Form, h4c2_h3Act_eq_g1Act]
        split_ifs with hk
        · have hptG : ((![pt.1.1, pt.1.2] : G1Q), pt.2) ∈ g1ConeDom V0 := ⟨hptV0, (hWc pt hpt).1⟩
          have hadd_f : opModToH3Form d (opModAdd v1 v2) = g1ModAdd (opModToH3Form d v1) (opModToH3Form d v2) := rfl
          rw [hadd_f]
          exact hact (m + d - k).toNat ((![pt.1.1, pt.1.2] : G1Q), pt.2) hptG
        · simp
      · intro s v hv
        have hv_0 := h4c2_opModIsAnalytic_mono hW0o hW0c hW0sub hv
        have hvs_0 := h4c2_opModIsAnalytic_smul s hv_0
        have he1 := hH4b2.1.2.2 V0 rZ rTh W0 m d Q v hV0o hrZ hrTh hW0o (fun z hz => ⟨hz.2, hz.1⟩) hQa0 hv_0
        have hes := hH4b2.1.2.2 V0 rZ rTh W0 m d Q (opModSmul s v) hV0o hrZ hrTh hW0o (fun z hz => ⟨hz.2, hz.1⟩) hQa0 hvs_0
        rw [hes k pt hptW0, opModSmul, he1 k pt hptW0]
        have hf : g1ModIsAnalytic d (g1ConeDom V0) (opModToH3Form d v) := by rw [← hW0_h3]; exact hv_0.2
        have hact := hG1act.2.2.2.2.2.2.1 m d s Q (opModToH3Form d v) hQa0 hf
        simp only [opStdModAct, opModOfH3Form, h4c2_h3Act_eq_g1Act]
        split_ifs with hk
        · have hptG : ((![pt.1.1, pt.1.2] : G1Q), pt.2) ∈ g1ConeDom V0 := ⟨hptV0, (hWc pt hpt).1⟩
          have hsm_f : opModToH3Form d (opModSmul s v) = g1ModSmul s (opModToH3Form d v) := rfl
          rw [hsm_f]
          exact hact (m + d - k).toNat ((![pt.1.1, pt.1.2] : G1Q), pt.2) hptG
        · simp
    · exact ⟨fun v1 v2 _ _ => by simp only [h4GermStdModAct, opModAdd, hQ, ↓reduceDIte, add_zero],
        fun s v _ => by simp only [h4GermStdModAct, opModSmul, hQ, ↓reduceDIte, mul_zero]⟩
  exact ⟨fun v1 v2 hv1 hv2 k pt hpt => (hloc pt hpt k).1 v1 v2 hv1 hv2,
    fun s v hv k pt hpt => (hloc pt hpt k).2 s v hv⟩

/-- `End(ℳ_0) = ℂ` for `h4IsOpModSemiOn` via `T_h_4b2` Part (2b): any two `psi`-semilinear maps
`F1, F2` on a preconnected open `V_s` (with `F1` invertible and nonvanishing symbol on `opModGen0`)
differ by a unique constant scalar `c ∈ ℂ`. -/
private lemma h4c2_end_mod0_const
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    {V_s V_t : Set H3ModQ} {rZ rTh : ℝ} {psi : F1ZSym → F1ZSym}
    {F1 F2 F1Inv : OpModSec → OpModSec}
    (hVso : IsOpen V_s) (hVsc : IsPreconnected V_s) (hVsne : V_s.Nonempty)
    (hVto : IsOpen V_t) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hF1 : h4IsOpModSemiOn (h3Tube V_s rZ rTh)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct psi F1)
    (hF2 : h4IsOpModSemiOn (h3Tube V_s rZ rTh)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct psi F2)
    (hInv_l : ∀ d v, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} v →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} (F1Inv (F1 v)) v)
    (hInv_r : ∀ d w, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} w →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} (F1Inv w) ∧
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} (F1 (F1Inv w)) w)
    (hInv_c : ∀ d m1 m2, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} m1 →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} m1 m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} (F1Inv m1) (F1Inv m2))
    (hInv_sm : ∀ d (c : ℂ) w, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} w →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
        (F1Inv (opModSmul c w)) (opModSmul c (F1Inv w)))
    (hpt0 : ∃ pt0 ∈ {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0},
      opModPrincipal 0 (F1 opModGen0) pt0.1 pt0.2 ≠ 0) :
    ∃ c : ℂ, ∀ d v, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} v →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} (F2 v) (opModSmul c (F1 v)) := by
  let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
  let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
  obtain ⟨pt0, hpt0_mem, hp1_ne⟩ := hpt0
  let p1 := opModPrincipal 0 (F1 opModGen0) pt0.1 pt0.2
  let p2 := opModPrincipal 0 (F2 opModGen0) pt0.1 pt0.2
  let c : ℂ := p2 / p1
  have hWto : IsOpen W_t := h4c2_isOpen_opCone hVto
  have hWtc : ∀ pt ∈ W_t, pt.2 ≠ 0 ∧ ∀ s : ℂ, s ≠ 0 → (pt.1, s * pt.2) ∈ W_t :=
    fun pt hpt => ⟨hpt.2, fun s hs => ⟨hpt.1, mul_ne_zero hs hpt.2⟩⟩
  refine ⟨c, ?_⟩
  by_cases hc : c = 0
  · let G : OpModSec → OpModSec := fun v => opModAdd (F2 v) (F1 v)
    have hG_semi : h4IsOpModSemiOn (h3Tube V_s rZ rTh) W_s W_t
        h4GermStdModAct h4GermStdModAct psi G := by
      refine ⟨fun d m1 m2 h1 h2 heq k pt hpt => by
          simp only [G, opModAdd, hF2.1 d m1 m2 h1 h2 heq k pt hpt, hF1.1 d m1 m2 h1 h2 heq k pt hpt],
        fun d m1 m2 h1 h2 k pt hpt => by
          simp only [G, opModAdd, hF2.2.1 d m1 m2 h1 h2 k pt hpt, hF1.2.1 d m1 m2 h1 h2 k pt hpt]; ring,
        fun d s v hv k pt hpt => by
          simp only [G, opModAdd, opModSmul, hF2.2.2.1 d s v hv k pt hpt, hF1.2.2.1 d s v hv k pt hpt]; ring,
        fun d v hv => h4c2_opModIsAnalytic_add (hF2.2.2.2.1 d v hv) (hF1.2.2.2.1 d v hv),
        fun m d P v hP hv k pt hpt => by
          have hlin := (h4c2_h4GermStdModAct_linear hG1 hH4b2 (psi P) hWto hWtc).1
            (F2 v) (F1 v) (hF2.2.2.2.1 d v hv) (hF1.2.2.2.1 d v hv)
          rw [hlin k pt hpt]
          simp only [G, opModAdd, hF2.2.2.2.2 m d P v hP hv k pt hpt,
            hF1.2.2.2.2 m d P v hP hv k pt hpt]⟩
    have hp2_zero : p2 = 0 := by
      have : p2 / p1 = 0 := hc
      exact (div_eq_zero_iff.mp this).resolve_right hp1_ne
    have hEqG := hH4b2.2.1.2 V_s V_t rZ rTh psi F1 G F1Inv hVso hVsc hVsne hVto hrZ hrTh
      hF1 hG_semi hInv_l hInv_r hInv_c hInv_sm
      ⟨pt0, hpt0_mem, hp1_ne, by change p2 + p1 = p1; rw [hp2_zero, zero_add]⟩
    intro d v hv k pt hpt
    have h1 := hEqG d v hv k pt hpt
    change F2 v k pt.1 pt.2 + F1 v k pt.1 pt.2 = F1 v k pt.1 pt.2 at h1
    rw [hc]; simp only [opModSmul, zero_mul]
    linear_combination h1
  · let G : OpModSec → OpModSec := fun v => opModSmul c⁻¹ (F2 v)
    have hG_semi : h4IsOpModSemiOn (h3Tube V_s rZ rTh) W_s W_t
        h4GermStdModAct h4GermStdModAct psi G := by
      refine ⟨fun d m1 m2 h1 h2 heq k pt hpt => by
          simp only [G, opModSmul, hF2.1 d m1 m2 h1 h2 heq k pt hpt],
        fun d m1 m2 h1 h2 k pt hpt => by
          simp only [G, opModSmul, opModAdd, hF2.2.1 d m1 m2 h1 h2 k pt hpt]; ring,
        fun d s v hv k pt hpt => by
          simp only [G, opModSmul, hF2.2.2.1 d s v hv k pt hpt]; ring,
        fun d v hv => h4c2_opModIsAnalytic_smul c⁻¹ (hF2.2.2.2.1 d v hv),
        fun m d P v hP hv k pt hpt => by
          have hlin := (h4c2_h4GermStdModAct_linear hG1 hH4b2 (psi P) hWto hWtc).2
            c⁻¹ (F2 v) (hF2.2.2.2.1 d v hv)
          rw [hlin k pt hpt]
          simp only [G, opModSmul, hF2.2.2.2.2 m d P v hP hv k pt hpt]⟩
    have hEqG := hH4b2.2.1.2 V_s V_t rZ rTh psi F1 G F1Inv hVso hVsc hVsne hVto hrZ hrTh
      hF1 hG_semi hInv_l hInv_r hInv_c hInv_sm
      ⟨pt0, hpt0_mem, hp1_ne, by
        have hp2_ne : p2 ≠ 0 := fun h0 => hc (by simp [c, h0])
        change c⁻¹ * p2 = p1; dsimp only [c]; field_simp [hp1_ne, hp2_ne]⟩
    intro d v hv k pt hpt
    have h1 := hEqG d v hv k pt hpt
    change c⁻¹ * F2 v k pt.1 pt.2 = F1 v k pt.1 pt.2 at h1
    change F2 v k pt.1 pt.2 = c * F1 v k pt.1 pt.2
    rw [← h1, mul_inv_cancel_left₀ hc]

/-- Universal `𝒪`-linearity of any sheaf-local semilinear module morphism between objects obeying
`h4HasOrder0SymbolLawAt`: `σ_0(F w)(q0', 1) = σ_0(w)(q0, 1) * σ_0(F u_0)(q0', 1)`. -/
private lemma h4c2_semi_principal_mul
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {x1 x2 : MPt} {i : ι} {j : κ}
    {U_s U_t : Set F1PhasePt} {W_s W_t : Set ((ℂ × ℂ) × ℂ)}
    {Φ : F1PhasePt → F1PhasePt} {psi : F1ZSym → F1ZSym} {F : OpModSec → OpModSec}
    {q0 q0' : ℂ × ℂ} {t_s : ℂ}
    (hUOp1 : ∀ a, O1.UOp a ⊆ f1ConicSector)
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 x1)
    (hLaw1 : h4HasOrder0SymbolLawAt O1 x1)
    (hLaw2 : h4HasOrder0SymbolLawAt O2 x2)
    (hLift1 : OpModDomLiftsInto O1 x1 i U_s W_s)
    (_hLift2 : OpModDomLiftsInto O2 x2 j U_t W_t)
    (hpsi : f1IsSheafLocalOpMap U_s U_t psi Φ)
    (hq0_mem : (q0, (1 : ℂ)) ∈ W_s) (_hq0'_mem : (q0', (1 : ℂ)) ∈ W_t)
    (ht_s : t_s ≠ 0)
    (hΦ_pt : Φ (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 q0') j) 1) =
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q x1 (O1.modPatch i).1 (O1.modPatch i).2 q0) i) t_s)
    (hF_loc : ∀ (U1 : Set F1PhasePt) (W1 : Set ((ℂ × ℂ) × ℂ)),
      U1 ⊆ U_s → W1 ⊆ W_s → (q0, (1 : ℂ)) ∈ W1 → OpModDomLiftsInto O1 x1 i U1 W1 →
      ∃ (U2 : Set F1PhasePt) (W2 : Set ((ℂ × ℂ) × ℂ)),
        U2 ⊆ U_t ∧ W2 ⊆ W_t ∧ (q0', (1 : ℂ)) ∈ W2 ∧
        OpModDomLiftsInto O2 x2 j U2 W2 ∧ Set.MapsTo Φ U2 U1 ∧
        (∀ m1 m2, opModIsAnalytic 0 W1 m1 → opModIsAnalytic 0 W1 m2 →
          opModEqOn W1 m1 m2 → opModEqOn W2 (F m1) (F m2)) ∧
        (∀ v, opModIsAnalytic 0 W1 v → opModIsAnalytic 0 W2 (F v)) ∧
        (∀ P v, f1ZIsAnalytic 0 U1 P → opModIsAnalytic 0 W1 v →
          opModEqOn W2 (F (O1.modAct x1 i P v)) (O2.modAct x2 j (psi P) (F v))))
    (w : OpModSec) (hw : opModIsAnalytic 0 W_s w) :
    opModPrincipal 0 (F w) q0' 1 =
      opModPrincipal 0 w q0 1 * opModPrincipal 0 (F opModGen0) q0' 1 := by
  obtain ⟨V', rZ', rTh', U_st, phi_st, phiInv_st, straight, straightInv, iso, isoInv,
    hV'o, _, hq0V', hrZ', hrTh', hV'_dom, hUsto, hUstc, _, hLifts_st,
    hphi_an, hphiInv_an, hphi_maps, hphiInv_maps, hphi_l, hphi_r, hphi_hom, hphiInv_hom, _, hphi_lam,
    hst_sheaf, hstInv_sheaf, _, hst_stInv, hiso⟩ :=
    h4c2_invert_straight hF1 hH4a hC2a hUOp1 hStd1 i q0 (hLift1.2.2.2.2.2.1 hq0_mem)
  -- Shrink V1 ⊆ V' so W1 ⊆ W_s and phi_st(h3Tube V1 rZ1 rTh1) ⊆ U_s ∩ U_st
  let V_Ws : Set H3ModQ := {q | ((q 0, q 1), (1 : ℂ)) ∈ W_s}
  have ⟨hVWs_o, hWs_eq, _⟩ := h4c2_opMod_conic_eq_cone hLift1.2.2.2.1 hLift1.2.2.2.2.1
  have hq0_VWs : (![q0.1, q0.2] : H3ModQ) ∈ V_Ws := by
    have h1 := hq0_mem; rw [hWs_eq] at h1; exact h1.1
  let p_lam0 : F1PhasePt := (![0, q0.1, q0.2], ![(1 : ℂ), 0, 0])
  have hp_lam0_T' : p_lam0 ∈ h3Tube V' rZ' rTh' :=
    ⟨one_ne_zero, hq0V', by simp [p_lam0, hrZ'], by simp [p_lam0, hrTh'], by simp [p_lam0, hrTh']⟩
  have hp_lam0_Us : phi_st p_lam0 ∈ U_s := by
    obtain ⟨t', ht', hpeq⟩ := hphi_lam p_lam0 ⟨hp_lam0_T', ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    rw [hpeq]
    have h1 := (hLift1.2.2.2.2.2.2 (q0, 1) hq0_mem).2
    have h2 := hLift1.2.1 _ h1 t' ht'
    rw [h4c2_f1ContactToPhase_smul, mul_one] at h2
    simpa [p_lam0, h3BaseQ] using h2
  have hpre_open : IsOpen (h3Tube V' rZ' rTh' ∩ phi_st ⁻¹' U_s) :=
    hphi_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h3Tube hV'o rZ' rTh') hLift1.1
  obtain ⟨r_b, hr_b, hr_b_sub⟩ := Metric.isOpen_iff.mp hpre_open p_lam0 ⟨hp_lam0_T', hp_lam0_Us⟩
  obtain ⟨r_v, hr_v, hr_v_sub⟩ := Metric.isOpen_iff.mp (hV'o.inter hVWs_o)
    (![q0.1, q0.2] : H3ModQ) ⟨hq0V', hq0_VWs⟩
  let r1 : ℝ := min (min r_b r_v) (min rZ' rTh')
  have hr1 : 0 < r1 := by positivity
  let V1 : Set H3ModQ := Metric.ball (![q0.1, q0.2] : H3ModQ) r1
  have hV1o : IsOpen V1 := Metric.isOpen_ball
  have hV1_sub_both : V1 ⊆ V' ∩ V_Ws :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_v_sub
  have hV1_sub_V' : V1 ⊆ V' := hV1_sub_both.trans Set.inter_subset_left
  let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
  have hW1o : IsOpen W1 := h4c2_isOpen_opCone hV1o
  have hW1c : ∀ pt ∈ W1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W1 :=
    fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  have hW1_sub_Ws : W1 ⊆ W_s := fun pt hpt => by
    rw [hWs_eq]; exact ⟨(hV1_sub_both hpt.1).2, hpt.2⟩
  have hq0_W1 : (q0, (1 : ℂ)) ∈ W1 := ⟨Metric.mem_ball_self hr1, one_ne_zero⟩
  have hT1_maps_Us : Set.MapsTo phi_st (h3Tube V1 r1 r1) U_s := fun q hq => by
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) p_lam0 < r_b := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_b]
        intro k; fin_cases k
        · simpa [p_lam0] using hq.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 0).trans_lt
            (by simpa [V1, Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, p_lam0] using h.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 1).trans_lt
            (by simpa [V1, Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, p_lam0] using h.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      · rw [dist_eq_norm, pi_norm_lt_iff hr_b]
        intro k; fin_cases k
        · simp [p_lam0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_b]
        · simpa [p_lam0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · simpa [p_lam0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hmem := (hr_b_sub hq1_dist).2
    have hsc := hLift1.2.1 _ hmem (q.2 0) hq.1
    have h1_mem : (q.1, (q.2 0)⁻¹ • q.2) ∈ h3Tube V' rZ' rTh' := (hr_b_sub hq1_dist).1
    have hphi_s : phi_st q = ((phi_st (q.1, (q.2 0)⁻¹ • q.2)).1, q.2 0 • (phi_st (q.1, (q.2 0)⁻¹ • q.2)).2) := by
      have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
        Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
      have hhom := hphi_hom (q.1, (q.2 0)⁻¹ • q.2) h1_mem (q.2 0) hq.1
      rw [hEq] at hhom; exact hhom
    rw [hphi_s]; exact hsc
  have hT1_T' : h3Tube V1 r1 r1 ⊆ h3Tube V' rZ' rTh' := fun z hz =>
    ⟨hz.1, hV1_sub_V' hz.2.1,
      hz.2.2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hz.2.2.2.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      hz.2.2.2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hT1o : IsOpen (h3Tube V1 r1 r1) := h4c2_isOpen_h3Tube hV1o r1 r1
  have hT1c : f1IsConic (h3Tube V1 r1 r1) := h4c2_isConic_h3Tube V1 r1 r1
  let U1 : Set F1PhasePt := (U_st ∩ U_s) ∩ phiInv_st ⁻¹' (h3Tube V1 r1 r1)
  have hU1o : IsOpen U1 :=
    (hphiInv_an.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
      (hUsto.inter hLift1.1) hT1o
  have hU1c : f1IsConic U1 := fun z ⟨⟨h1, h2⟩, h3⟩ c hc =>
    ⟨⟨hUstc z h1 c hc, hLift1.2.1 z h2 c hc⟩, by
      change phiInv_st (z.1, c • z.2) ∈ h3Tube V1 r1 r1
      rw [hphiInv_hom z h1 c hc]; exact hT1c _ h3 c hc⟩
  have hU1_Us : U1 ⊆ U_s := Set.inter_subset_left.trans Set.inter_subset_right
  have hU1_Ust : U1 ⊆ U_st := Set.inter_subset_left.trans Set.inter_subset_left
  have hphi_maps1 : Set.MapsTo phi_st (h3Tube V1 r1 r1) U1 := fun q hq =>
    ⟨⟨hphi_maps (hT1_T' hq), hT1_maps_Us hq⟩, by
      change phiInv_st (phi_st q) ∈ h3Tube V1 r1 r1; rw [hphi_l q (hT1_T' hq)]; exact hq⟩
  have hLifts1 : OpModDomLiftsInto O1 x1 i U1 W1 := by
    refine ⟨hU1o, hU1c, hU1_Us.trans hLift1.2.2.1, hW1o, hW1c,
      hW1_sub_Ws.trans hLift1.2.2.2.2.2.1, fun pt hpt => ?_⟩
    refine ⟨(hLift1.2.2.2.2.2.2 pt (hW1_sub_Ws hpt)).1, ?_⟩
    let ql : F1PhasePt := (![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0])
    have hql : ql ∈ h3Tube V1 r1 r1 :=
      ⟨one_ne_zero, hpt.1, by simp [ql, hr1], by simp [ql, hr1], by simp [ql, hr1]⟩
    obtain ⟨t', ht', hpeq⟩ := hphi_lam ql ⟨hT1_T' hql, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hmem := hphi_maps1 hql
    rw [hpeq] at hmem
    have hsc := hU1c _ hmem (pt.2 * t'⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht'))
    rw [h4c2_f1ContactToPhase_smul] at hsc
    have hmul : pt.2 * t'⁻¹ * t' = pt.2 := by field_simp [ht']
    have hq_eq : (h3BaseQ ql 0, h3BaseQ ql 1) = pt.1 := Prod.ext rfl rfl
    rw [hmul, hq_eq] at hsc; exact hsc
  obtain ⟨U2, W2, hU2_Ut, hW2_Wt, hq0'_W2, hLifts2, hΦ_maps2, hF_congr, hF_an, hF_semi⟩ :=
    hF_loc U1 W1 hU1_Us hW1_sub_Ws hq0_W1 hLifts1
  have hiso1 := hiso V1 hV1o hV1_sub_V'
  have hgen0_W1 : opModIsAnalytic 0 W1 opModGen0 := h4c2_opModGen0_analytic hW1o hW1c
  let e0 : OpModSec := isoInv opModGen0
  have he0_an : opModIsAnalytic 0 W1 e0 := (hiso1.2.2.2.1 0 opModGen0 hgen0_W1).2
  have hiso_e0 : opModEqOn W1 (iso e0) opModGen0 := (hiso1.2.2.2.2.1 0 opModGen0 hgen0_W1).2
  -- For any analytic section v on W1, construct P_v analytic of order 0 on U1 with O1.modAct P_v e0 = v on W1
  have hrep : ∀ v : OpModSec, opModIsAnalytic 0 W1 v →
      ∃ P_v : F1ZSym, f1ZIsAnalytic 0 U1 P_v ∧
        opModEqOn W1 (O1.modAct x1 i P_v e0) v := by
    intro v hv
    have hisov : opModIsAnalytic 0 W1 (iso v) := (hiso1.2.2.2.1 0 v hv).1
    have hW1_h3 : opModToH3Set W1 = g1ConeDom V1 := by
      ext ⟨q, t⟩
      have hq : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
      simp [opModToH3Set, W1, g1ConeDom, hq]
    let fv : G1ModForm := opModToH3Form 0 (iso v)
    have hfv : g1ModIsAnalytic 0 (g1ConeDom V1) fv := by rw [← hW1_h3]; exact hisov.2
    let Qv : F1ZSym := g1FormToSym 0 fv
    have hdiv := hG1.2.2.1 V1 r1 r1 0 f1ZOne hV1o hr1 hr1 (h4c2_f1ZOne_analytic hT1o hT1c)
    have hQv_an : f1ZIsAnalytic 0 (h3Tube V1 r1 r1) Qv := (hdiv.2.2.2.2.2.2.1 fv hfv).1
    have hQv_act : g1ModEqOn (g1ConeDom V1) (g1Act 0 Qv g1ModGen) fv := (hdiv.2.2.2.2.2.2.1 fv hfv).2
    let Pv : F1ZSym := straightInv Qv
    have hPv_an : f1ZIsAnalytic 0 U1 Pv :=
      ((hstInv_sheaf (h3Tube V1 r1 r1) U1 hT1o hT1c hT1_T' hU1o hU1c hU1_Ust
        (fun _ h => h.2)).2.2.2.2.1 0 Qv hQv_an).1
    have hst_Pv : f1ZEqOn (h3Tube V1 r1 r1) (straight Pv) Qv :=
      hst_stInv (h3Tube V1 r1 r1) hT1o hT1c hT1_T' 0 Qv hQv_an
    have hiso_act : opModEqOn W1 (iso (O1.modAct x1 i Pv e0)) (iso v) := by
      have h1 := hiso1.2.2.2.2.2 U1 r1 r1 hr1 ((min_le_right _ _).trans (min_le_left _ _))
        hr1 ((min_le_right _ _).trans (min_le_right _ _)) hU1o hU1c hU1_Ust hphi_maps1 0 0 Pv e0 hPv_an he0_an
      refine h4c2_opModEqOn_trans h1 ?_
      have hG1act := hG1.2.2.2.1 V1 r1 r1 hV1o hr1 hr1
      have hcongr := hG1act.2.1 0 (straight Pv) Qv (opModToH3Form 0 (iso e0)) g1ModGen hst_Pv
        (fun r qt hqt => by
          have hqt' : ((qt.1 0, qt.1 1), qt.2) ∈ W1 := by
            change qt ∈ opModToH3Set W1; rw [hW1_h3]; exact hqt
          rw [opModToH3Form, hiso_e0 (0 - r) _ hqt']
          by_cases hr : r = 0
          · subst hr; simp [opModGen0, g1ModGen]
          · simp [opModGen0, g1ModGen, hr])
      intro k pt hpt
      by_cases hk : k ≤ 0
      · have hptG : ((![pt.1.1, pt.1.2] : G1Q), pt.2) ∈ g1ConeDom V1 := ⟨hpt.1, hpt.2⟩
        have h2 : opStdModAct 0 0 (straight Pv) (iso e0) k pt.1 pt.2 =
            fv (0 - k).toNat ![pt.1.1, pt.1.2] pt.2 := by
          simp only [opStdModAct, opModOfH3Form, h4c2_h3Act_eq_g1Act, zero_add, hk, ↓reduceIte]
          exact (hcongr (0 - k).toNat ((![pt.1.1, pt.1.2] : G1Q), pt.2) hptG).trans
            (hQv_act (0 - k).toNat ((![pt.1.1, pt.1.2] : G1Q), pt.2) hptG)
        rw [h2]
        have hsub : (0 : ℤ) - ((0 - k).toNat : ℤ) = k := by omega
        change iso v ((0 : ℤ) - ((0 - k).toNat : ℤ)) ((![pt.1.1, pt.1.2] : H3ModQ) 0, (![pt.1.1, pt.1.2] : H3ModQ) 1) pt.2 = iso v k pt.1 pt.2
        rw [hsub]; rfl
      · have hlt : 0 < k := not_le.mp hk
        simp only [opStdModAct, opModOfH3Form, zero_add, hk, ↓reduceIte]
        exact (hisov.1 k hlt pt hpt).symm
    have hact_an : opModIsAnalytic 0 W1 (O1.modAct x1 i Pv e0) := by
      simpa only [zero_add] using hStd1.2.2.2.2.2.1 i U1 W1 0 0 Pv e0 hLifts1 hPv_an he0_an
    have hinv_eq := (hiso1.1 0 _ _ (hiso1.2.2.2.1 0 _ hact_an).1 hisov hiso_act).2
    exact ⟨Pv, hPv_an, h4c2_opModEqOn_trans
      (h4c2_opModEqOn_symm (hiso1.2.2.2.2.1 0 _ hact_an).1)
      (h4c2_opModEqOn_trans hinv_eq (hiso1.2.2.2.2.1 0 v hv).1)⟩
  -- Evaluate for both w and opModGen0
  have heval : ∀ v : OpModSec, opModIsAnalytic 0 W1 v →
      ∃ c_v : ℂ, opModPrincipal 0 v q0 1 = c_v * opModPrincipal 0 e0 q0 1 ∧
        opModPrincipal 0 (F v) q0' 1 = c_v * opModPrincipal 0 (F e0) q0' 1 := by
    intro v hv
    obtain ⟨Pv, hPv_an, hPv_eq⟩ := hrep v hv
    let p_src1 := f1ContactToPhase (atlasCoord O1.phiY (O1.Q x1 (O1.modPatch i).1 (O1.modPatch i).2 q0) i) 1
    let p_tgt1 := f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 q0') j) 1
    have hp_src1_U1 : p_src1 ∈ U1 := (hLifts1.2.2.2.2.2.2 (q0, 1) hq0_W1).2
    have hp_tgt1_U2 : p_tgt1 ∈ U2 := (hLifts2.2.2.2.2.2.2 (q0', 1) hq0'_W2).2
    have h1 : opModPrincipal 0 v q0 1 = f1Principal 0 Pv p_src1 * opModPrincipal 0 e0 q0 1 := by
      change v 0 q0 1 = _
      rw [← hPv_eq 0 (q0, 1) hq0_W1]
      exact hLaw1 i U1 W1 Pv e0 hLifts1 hPv_an he0_an (q0, 1) hq0_W1
    have hpsi_loc := hpsi U1 U2 hU1o hU1c hU1_Us hLifts2.1 hLifts2.2.1 hU2_Ut hΦ_maps2
    have hpsiPv_an : f1ZIsAnalytic 0 U2 (psi Pv) := (hpsi_loc.2.2.2.2.1 0 Pv hPv_an).1
    have hpsiPv_sym : f1Principal 0 (psi Pv) p_tgt1 = f1Principal 0 Pv (Φ p_tgt1) :=
      (hpsi_loc.2.2.2.2.1 0 Pv hPv_an).2 p_tgt1 hp_tgt1_U2
    have hhom0 : f1Principal 0 Pv (Φ p_tgt1) = f1Principal 0 Pv p_src1 := by
      rw [hΦ_pt]
      have hsc : f1ContactToPhase (atlasCoord O1.phiY (O1.Q x1 (O1.modPatch i).1 (O1.modPatch i).2 q0) i) t_s =
          (p_src1.1, t_s • p_src1.2) := by
        have := h4c2_f1ContactToPhase_smul
          (atlasCoord O1.phiY (O1.Q x1 (O1.modPatch i).1 (O1.modPatch i).2 q0) i) 1 t_s
        rw [mul_one] at this; exact this.symm
      rw [hsc]
      have hhom := (hPv_an.2.2.2.1 0).2 p_src1 hp_src1_U1 t_s ht_s
      simpa only [f1Principal, f1ZPiece, f1Piece, f1ToDrop, sub_zero, Nat.cast_zero, zpow_zero, one_mul] using hhom
    have hact_an : opModIsAnalytic 0 W1 (O1.modAct x1 i Pv e0) := by
      simpa only [zero_add] using hStd1.2.2.2.2.2.1 i U1 W1 0 0 Pv e0 hLifts1 hPv_an he0_an
    have hF_eq : opModEqOn W2 (F v) (O2.modAct x2 j (psi Pv) (F e0)) :=
      h4c2_opModEqOn_trans (hF_congr v _ hv hact_an (h4c2_opModEqOn_symm hPv_eq))
        (hF_semi Pv e0 hPv_an he0_an)
    have h2 : opModPrincipal 0 (F v) q0' 1 =
        f1Principal 0 Pv p_src1 * opModPrincipal 0 (F e0) q0' 1 := by
      change F v 0 q0' 1 = _
      rw [hF_eq 0 (q0', 1) hq0'_W2]
      have hlaw := hLaw2 j U2 W2 (psi Pv) (F e0) hLifts2 hpsiPv_an (hF_an e0 he0_an) (q0', 1) hq0'_W2
      change opModPrincipal 0 (O2.modAct x2 j (psi Pv) (F e0)) (q0', 1).1 (q0', 1).2 = _
      rw [hlaw, hpsiPv_sym, hhom0]
    exact ⟨f1Principal 0 Pv p_src1, h1, h2⟩
  obtain ⟨c_w, hcw1, hcw2⟩ := heval w (h4c2_opModIsAnalytic_mono hW1o hW1c hW1_sub_Ws hw)
  obtain ⟨c_1, hc11, hc12⟩ := heval opModGen0 hgen0_W1
  have h1_eq : (1 : ℂ) = c_1 * opModPrincipal 0 e0 q0 1 := by simpa [opModPrincipal, opModGen0] using hc11
  rw [hcw2, hcw1, hc12]
  have hmul : c_w * opModPrincipal 0 e0 q0 1 * (c_1 * opModPrincipal 0 (F e0) q0' 1) =
      c_w * (c_1 * opModPrincipal 0 e0 q0 1) * opModPrincipal 0 (F e0) q0' 1 := by ring
  rw [hmul, ← h1_eq, mul_one]

/-! ### 3. Atlas, Sky, `opCompPhaseMap`, and Local Sky-Biholomorphism Helpers -/

private lemma h4c2_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private lemma h4c2_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4c2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private lemma h4c2_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (hj : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private lemma h4c2_atlasSame_same_chart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y1 y2 : P9Pt} (h : AtlasSame O phi (i, y1) (i, y2)) : y1 = y2 := by
  have hy1 : y1 ∈ U i := (hAt.2.1 i i).2 h.1
  rw [← (hAt.2.2.1 i).2 y1 hy1]; exact h.2

private lemma h4c2_atlasCoord_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {i1 i2 : ι} (h1 : AtlasInChart O p i1) (h2 : AtlasInChart O p i2)
    (hsame : AtlasSame O phi p q) :
    atlasCoord phi p i1 ∈ O i1 i2 ∧ phi i1 i2 (atlasCoord phi p i1) = atlasCoord phi q i2 := by
  have h12 := h4c2_atlasInChart_of_same hAt (h4c2_atlasSame_coord h1) h2
  have hq := h4c2_atlasInChart_of_same hAt hsame h2
  exact ⟨h12.1, h12.2.trans hq.2.symm⟩

private lemma h4c2_atlasMapsTo_coord {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    {Vsrc : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    (hf : IsAtlasMapOn O1 phi1 O2 phi2 Vsrc f)
    {p : ι × P9Pt} {q : κ × P9Pt} {i : ι} {j : κ}
    (hi : AtlasInChart O1 p i) (hV : atlasCoord phi1 p i ∈ Vsrc i)
    (hj : AtlasInChart O2 q j) (hm : AtlasMapsTo O1 phi1 O2 phi2 Vsrc f p q) :
    AtlasInChart O2 (f (i, atlasCoord phi1 p i)) j ∧
      atlasCoord phi2 (f (i, atlasCoord phi1 p i)) j = atlasCoord phi2 q j := by
  rcases hm with ⟨p0, hp0s, hp0V, hfp0⟩
  have hsame1 : AtlasSame O1 phi1 (i, atlasCoord phi1 p i) p0 :=
    h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 ⟨hi, rfl⟩) hp0s
  have hsame2 : AtlasSame O2 phi2 (f (i, atlasCoord phi1 p i)) q :=
    h4c2_atlasSame_trans hAt2 (hf.1 _ _ hV hp0V hsame1) hfp0
  exact h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hsame2) hj

private lemma h4c2_isOpen_atlasInChart_hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {D : Set E} {g : E → ι × P9Pt}
    (hAt : IsHoloAtlas 5 U O phi) (hDo : IsOpen D) (hHol : IsAtlasHolOn O phi D g) (j : ι) :
    IsOpen {x ∈ D | AtlasInChart O (g x) j} ∧
      DifferentiableOn ℂ (fun x => atlasCoord phi (g x) j) {x ∈ D | AtlasInChart O (g x) j} := by
  have hloc : ∀ x ∈ D, AtlasInChart O (g x) j →
      ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ N ⊆ D ∧
        (∀ y ∈ N, AtlasInChart O (g y) j) ∧
        DifferentiableAt ℂ (fun y => atlasCoord phi (g y) j) x := by
    intro x hxD hxj
    obtain ⟨k, hk_ev, hk_diff⟩ := hHol x hxD
    have hk_x : AtlasInChart O (g x) k := hk_ev.self_of_nhds
    have hkx_in : atlasCoord phi (g x) k ∈ O k j :=
      (h4c2_atlasInChart_of_same hAt (h4c2_atlasSame_coord hk_x) hxj).1
    have hcont_k : ContinuousAt (fun y => atlasCoord phi (g y) k) x := hk_diff.continuousAt
    have hev_in : ∀ᶠ y in 𝓝 x, atlasCoord phi (g y) k ∈ O k j :=
      hcont_k.eventually ((hAt.2.1 k j).1.mem_nhds hkx_in)
    have hev_all : ∀ᶠ y in 𝓝 x, y ∈ D ∧ AtlasInChart O (g y) k ∧ atlasCoord phi (g y) k ∈ O k j :=
      (show ∀ᶠ y in 𝓝 x, y ∈ D from hDo.mem_nhds hxD).and (hk_ev.and hev_in)
    obtain ⟨N, hN_sub, hNo, hxN⟩ := mem_nhds_iff.mp hev_all
    have hN_j : ∀ y ∈ N, AtlasInChart O (g y) j ∧
        atlasCoord phi (g y) j = phi k j (atlasCoord phi (g y) k) := by
      intro y hy
      have ⟨_, hyk, hykj⟩ := hN_sub hy
      have h3 := hAt.2.2.2.2.2.2.1 (g y).1 k j (g y).2 hyk hykj
      exact ⟨h3.1, h3.2.symm⟩
    have hdiff_j : DifferentiableAt ℂ (fun y => atlasCoord phi (g y) j) x := by
      have hcomp : DifferentiableAt ℂ (fun y => phi k j (atlasCoord phi (g y) k)) x :=
        ((hAt.2.2.2.1 k j).differentiableAt ((hAt.2.1 k j).1.mem_nhds hkx_in)).comp x hk_diff
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hNo.mem_nhds hxN] with y hy
      exact (hN_j y hy).2
    exact ⟨N, hNo, hxN, fun y hy => (hN_sub hy).1, fun y hy => (hN_j y hy).1, hdiff_j⟩
  refine ⟨isOpen_iff_mem_nhds.mpr fun x ⟨hxD, hxj⟩ => ?_, fun x ⟨hxD, hxj⟩ => ?_⟩
  · obtain ⟨N, hNo, hxN, hND, hNj, _⟩ := hloc x hxD hxj
    exact Filter.mem_of_superset (hNo.mem_nhds hxN) fun y hy => ⟨hND hy, hNj y hy⟩
  · obtain ⟨_, _, _, _, _, hdiff⟩ := hloc x hxD hxj
    exact hdiff.differentiableWithinAt

private lemma h4c2_p1Same_symm {a b : Bool} {z w : ℂ} (h : P1Same a z b w) : P1Same b w a z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne.symm, inv_ne_zero hz, (inv_inv z).symm⟩

private lemma h4c2_p1Same_trans {a b c : Bool} {z1 z2 z3 : ℂ}
    (h1 : P1Same a z1 b z2) (h2 : P1Same b z2 c z3) : P1Same a z1 c z3 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨h1ne, hz1, rfl⟩
  · exact h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨h2ne, _, rfl⟩
    · exact Or.inr ⟨h1ne, hz1, rfl⟩
    · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
      exact Or.inl ⟨hac, (inv_inv z1).symm⟩

private lemma h4c2_p1p1Same_symm {a1 b1 a2 b2 : Bool} {z w : ℂ × ℂ}
    (h : P1P1Same a1 b1 z a2 b2 w) : P1P1Same a2 b2 w a1 b1 z :=
  ⟨h4c2_p1Same_symm h.1, h4c2_p1Same_symm h.2⟩

private lemma h4c2_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h1 : P1P1Same a1 b1 z1 a2 b2 z2) (h2 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 :=
  ⟨h4c2_p1Same_trans h1.1 h2.1, h4c2_p1Same_trans h1.2 h2.2⟩

private lemma h4c2_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private lemma h4c2_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 q1 a2 b2 q2) :
    (a1 ≠ a2 → q1.1 ≠ 0) ∧ (b1 ≠ b2 → q1.2 ≠ 0) ∧ p1p1Coord (a1, b1) (a2, b2) q1 = q2 := by
  refine ⟨fun hne => ?_, fun hne => ?_, Prod.ext ?_ ?_⟩
  · rcases h.1 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.2 with ⟨heq, _⟩ | ⟨_, hz, _⟩
    · exact absurd heq hne
    · exact hz
  · rcases h.1 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]
  · rcases h.2 with ⟨heq, hq⟩ | ⟨hne, _, hq⟩
    · simp [p1p1Coord, p1FactorCoord, heq, hq]
    · simp [p1p1Coord, p1FactorCoord, hne, hq]

private lemma h4c2_f1ContactSymplect_analytic (_hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hBo : IsOpen B) (hΦ : AnalyticOnNhd ℂ Φ B) (hc : AnalyticOnNhd ℂ c B)
    (hc_ne : ∀ y ∈ B, c y ≠ 0) :
    AnalyticOnNhd ℂ (f1ContactSymplect Φ c) {q ∈ f1ConicSector | f1PhaseToContact q ∈ B} := by
  intro q ⟨hq0, hqB⟩
  have hp2c_an : AnalyticAt ℂ f1PhaseToContact q := h4c2_analyticAt_f1PhaseToContact hq0
  have hΦ_an : AnalyticAt ℂ (Φ ∘ f1PhaseToContact) q :=
    (hΦ _ hqB).comp (f := f1PhaseToContact) hp2c_an
  have ht_an : AnalyticAt ℂ (fun p : F1PhasePt => (c (f1PhaseToContact p))⁻¹ * p.2 0) q :=
    (((hc _ hqB).inv (hc_ne _ hqB)).comp (f := f1PhaseToContact) hp2c_an).mul
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q)
  have hc2p_an : AnalyticAt ℂ (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2)
      (Φ (f1PhaseToContact q), (c (f1PhaseToContact q))⁻¹ * q.2 0) := h4c2_analyticAt_c2p _
  have _ := hBo
  exact hc2p_an.comp
    (f := fun p => (Φ (f1PhaseToContact p), (c (f1PhaseToContact p))⁻¹ * p.2 0))
    (h4c2_analyticAt_prodMk hΦ_an ht_an)

private lemma h4c2_f1ContactSymplect_1form
    {B : Set P9Pt} {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ}
    (hBo : IsOpen B) (hΦ : AnalyticOnNhd ℂ Φ B) (hc_ne : ∀ y ∈ B, c y ≠ 0)
    (hcont : ∀ y ∈ B, ∀ w : P9Pt, p81ContactForm (Φ y) (fderiv ℂ Φ y w) = c y * p81ContactForm y w)
    {q : F1PhasePt} (hq0 : q.2 0 ≠ 0) (hqB : f1PhaseToContact q ∈ B)
    (hSym_diff : DifferentiableAt ℂ (f1ContactSymplect Φ c) q) (v : F1PhasePt) :
    ∑ a : Fin 3, (f1ContactSymplect Φ c q).2 a * (fderiv ℂ (f1ContactSymplect Φ c) q v).1 a =
      ∑ a : Fin 3, q.2 a * v.1 a := by
  have hp2c_diff : DifferentiableAt ℂ f1PhaseToContact q :=
    (h4c2_analyticAt_f1PhaseToContact hq0).differentiableAt
  have hΦ_diff : DifferentiableAt ℂ Φ (f1PhaseToContact q) := (hΦ _ hqB).differentiableAt
  have hcomp_fd : fderiv ℂ (Φ ∘ f1PhaseToContact) q v =
      fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) := by
    rw [(hΦ_diff.hasFDerivAt.comp q hp2c_diff.hasFDerivAt).fderiv]; rfl
  have hfst_eq : ∀ a : Fin 3,
      (fderiv ℂ (f1ContactSymplect Φ c) q v).1 a =
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v) (if a = 0 then 0 else if a = 1 then 1 else 4) := by
    intro a
    let k : Fin 5 := if a = 0 then 0 else if a = 1 then 1 else 4
    have hEq : (fun x => (f1ContactSymplect Φ c x).1 a) = (fun x => (Φ ∘ f1PhaseToContact) x k) := by
      funext x; fin_cases a <;> rfl
    have hL1 : HasFDerivAt (fun x => (f1ContactSymplect Φ c x).1 a)
        (((ContinuousLinearMap.proj (R := ℂ) a : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).comp (fderiv ℂ (f1ContactSymplect Φ c) q)) q :=
      ((ContinuousLinearMap.proj (R := ℂ) a : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q hSym_diff.hasFDerivAt
    have hR1 : HasFDerivAt (fun x => (Φ ∘ f1PhaseToContact) x k)
        ((ContinuousLinearMap.proj (R := ℂ) k : (Fin 5 → ℂ) →L[ℂ] ℂ).comp
          (fderiv ℂ (Φ ∘ f1PhaseToContact) q)) q :=
      (ContinuousLinearMap.proj (R := ℂ) k : (Fin 5 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp q
        (hΦ_diff.comp q hp2c_diff).hasFDerivAt
    rw [hEq] at hL1
    exact congrFun (congrArg DFunLike.coe (hL1.unique hR1)) v
  have hp2c_v : ∀ a : Fin 3,
      fderiv ℂ f1PhaseToContact q v (if a = 0 then 0 else if a = 1 then 1 else 4) = v.1 a := by
    intro a
    let k : Fin 5 := if a = 0 then 0 else if a = 1 then 1 else 4
    have hEq : (fun x => f1PhaseToContact x k) = (fun x : F1PhasePt => x.1 a) := by
      funext x; fin_cases a <;> rfl
    have hL1 : HasFDerivAt (fun x => f1PhaseToContact x k)
        ((ContinuousLinearMap.proj (R := ℂ) k : (Fin 5 → ℂ) →L[ℂ] ℂ).comp
          (fderiv ℂ f1PhaseToContact q)) q :=
      (ContinuousLinearMap.proj (R := ℂ) k : (Fin 5 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp q
        hp2c_diff.hasFDerivAt
    have hR1 : HasFDerivAt (fun x : F1PhasePt => x.1 a)
        ((ContinuousLinearMap.proj (R := ℂ) a : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)) q :=
      ((ContinuousLinearMap.proj (R := ℂ) a : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt
    rw [hEq] at hL1
    exact congrFun (congrArg DFunLike.coe (hL1.unique hR1)) v
  have hc0 := hc_ne _ hqB
  have h1 := hcont (f1PhaseToContact q) hqB (fderiv ℂ f1PhaseToContact q v)
  rw [← hcomp_fd] at h1
  have h0 := hfst_eq 0; have h1' := hfst_eq 1; have h2 := hfst_eq 2
  have hv0 := hp2c_v 0; have hv1 := hp2c_v 1; have hv2 := hp2c_v 2
  simp only [↓reduceIte, Fin.isValue, Fin.reduceEq] at h0 h1' h2 hv0 hv1 hv2
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1', h2]
  have hform : p81ContactForm (Φ (f1PhaseToContact q)) (fderiv ℂ (Φ ∘ f1PhaseToContact) q v) =
      c (f1PhaseToContact q) *
        (v.1 0 + (q.2 1 / q.2 0) * v.1 1 + (q.2 2 / q.2 0) * v.1 2) := by
    rw [h1, p81ContactForm, hv0, hv1, hv2]; rfl
  have _ := hBo
  change (c (f1PhaseToContact q))⁻¹ * q.2 0 * (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 0) +
      ((c (f1PhaseToContact q))⁻¹ * q.2 0 * (Φ (f1PhaseToContact q) 2)) *
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 1) +
      ((c (f1PhaseToContact q))⁻¹ * q.2 0 * (Φ (f1PhaseToContact q) 3)) *
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 4) =
    q.2 0 * v.1 0 + q.2 1 * v.1 1 + q.2 2 * v.1 2
  have hfact : (c (f1PhaseToContact q))⁻¹ * q.2 0 * (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 0) +
      ((c (f1PhaseToContact q))⁻¹ * q.2 0 * (Φ (f1PhaseToContact q) 2)) *
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 1) +
      ((c (f1PhaseToContact q))⁻¹ * q.2 0 * (Φ (f1PhaseToContact q) 3)) *
        (fderiv ℂ (Φ ∘ f1PhaseToContact) q v 4) =
      (c (f1PhaseToContact q))⁻¹ * q.2 0 *
        p81ContactForm (Φ (f1PhaseToContact q)) (fderiv ℂ (Φ ∘ f1PhaseToContact) q v) := by
    rw [p81ContactForm]; ring
  rw [hfact, hform]
  field_simp [hc0, hq0]

/-- Good phase-space locus `opCompDgood ⊆ opCompDtgt` where the `h.fInv`-preimage lies in `h.Vsrc i`,
so `h.f` and `h.fInv` form a genuine local Darboux contact biholomorphism around every point. -/
private def opCompDgood {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private lemma h4c2_opComp_good_props
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1o : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i))
    (hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector)
    (hVsrc : ∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_d : ∀ i j, DifferentiableOn ℂ (h.unit i j)
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j})
    (hunit_c : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
      h.unit i j y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY j (atlasCoord O2.phiY (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (i, y')) j) y w) =
        h.unit i j y * O1.alphaY i y w)
    (i : ι) (j : κ) :
    let Φ_c : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i
    let ΦInv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j
    let c_c : P9Pt → ℂ := fun y' => (h.unit i j (Φ_c y'))⁻¹
    IsOpen (opCompDgood O1 O2 h i j) ∧
    f1IsConic (opCompDgood O1 O2 h i j) ∧
    ContinuousOn (opCompPhaseMap O1 h i j) (opCompDgood O1 O2 h i j) ∧
    (∀ q ∈ opCompDgood O1 O2 h i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap O1 h i j (q.1, c • q.2) =
        ((opCompPhaseMap O1 h i j q).1, c • (opCompPhaseMap O1 h i j q).2)) ∧
    (∀ q ∈ opCompDgood O1 O2 h i j,
      let y' := f1PhaseToContact q
      let y := Φ_c y'
      AtlasInChart O2.OY (h.f (i, y)) j ∧ ΦInv_c y = y' ∧ h.unit i j y ≠ 0) ∧
    (∀ (W : Set F1PhasePt), IsOpen W → f1IsConic W → W ⊆ opCompDgood O1 O2 h i j →
      ∀ q1 ∈ W,
        let y1 := f1PhaseToContact q1
        ∃ (r1 : ℝ), 0 < r1 ∧
          AnalyticOnNhd ℂ Φ_c (Metric.ball y1 r1) ∧
          AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y1) r1) ∧
          AnalyticOnNhd ℂ c_c (Metric.ball y1 r1) ∧
          c_c y1 ≠ 0 ∧
          (∀ y ∈ Metric.ball y1 r1, ∀ v : P9Pt,
            p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
          (∀ᶠ y in 𝓝 y1, ΦInv_c (Φ_c y) = y) ∧
          (∀ᶠ z in 𝓝 (Φ_c y1), Φ_c (ΦInv_c z) = z) ∧
          h2ConicTube (p9ToH2Pt y1) r1 ⊆ W ∧
          h2ConicTube (p9ToH2Pt (Φ_c y1)) r1 ⊆ O1.UOp i ∧
          ∀ q ∈ h2ConicTube (p9ToH2Pt y1) r1,
            opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q) := by
  intro Φ_c ΦInv_c c_c
  have hDomInv := h4c2_isOpen_atlasInChart_hol (g := fun y' => h.fInv (j, y')) hAt1 (hVtgt j).1
    (fun y' hy' => hfInv.2 (j, y') hy') i
  have hDomFwd := h4c2_isOpen_atlasInChart_hol (g := fun y => h.f (i, y)) hAt2 (hVsrc i).1
    (fun y hy => hf.2 (i, y) hy) j
  let B_t : Set P9Pt := {y' | (y' ∈ h.Vtgt j ∧ AtlasInChart O1.OY (h.fInv (j, y')) i) ∧ Φ_c y' ∈ h.Vsrc i}
  let B_s : Set P9Pt := {y | (y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j) ∧ ΦInv_c y ∈ h.Vtgt j}
  have hBto : IsOpen B_t := hDomInv.2.continuousOn.isOpen_inter_preimage hDomInv.1 (hVsrc i).1
  have hBso : IsOpen B_s := hDomFwd.2.continuousOn.isOpen_inter_preimage hDomFwd.1 (hVtgt j).1
  have hBt_fwd : ∀ y' ∈ B_t,
      AtlasInChart O2.OY (h.f (i, Φ_c y')) j ∧ ΦInv_c (Φ_c y') = y' ∧ Φ_c y' ∈ B_s := by
    intro y' ⟨⟨hy'V, hy'In⟩, hyV⟩
    have hmInv : AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv (j, y') (i, Φ_c y') :=
      ⟨(j, y'), h4c2_atlasSame_refl hAt2 ((hVtgt j).2 hy'V), hy'V, ⟨hy'In, rfl⟩⟩
    have hmFwd := (hbij (i, Φ_c y') (j, y')).mpr hmInv
    have hcoord := h4c2_atlasMapsTo_coord hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i, Φ_c y') i from by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV)
      (by simp only [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)]; exact hyV)
      (show AtlasInChart O2.OY (j, y') j from by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V)
      hmFwd
    simp only [atlasCoord, (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV),
      (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)] at hcoord
    exact ⟨hcoord.1, hcoord.2, ⟨⟨hyV, hcoord.1⟩, by dsimp only [ΦInv_c, atlasCoord]; rw [hcoord.2]; exact hy'V⟩⟩
  have hBs_inv : ∀ y ∈ B_s,
      AtlasInChart O1.OY (h.fInv (j, ΦInv_c y)) i ∧ Φ_c (ΦInv_c y) = y ∧ ΦInv_c y ∈ B_t := by
    intro y ⟨⟨hyV, hyIn⟩, hy'V⟩
    have hmFwd : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (i, y) (j, ΦInv_c y) :=
      ⟨(i, y), h4c2_atlasSame_refl hAt1 ((hVsrc i).2 hyV), hyV, ⟨hyIn, rfl⟩⟩
    have hmInv := (hbij (i, y) (j, ΦInv_c y)).mp hmFwd
    have hcoord := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv
      (show AtlasInChart O2.OY (j, ΦInv_c y) j from by rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hVtgt j).2 hy'V)
      (by simp only [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V)]; exact hy'V)
      (show AtlasInChart O1.OY (i, y) i from by rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hVsrc i).2 hyV)
      hmInv
    simp only [atlasCoord, (hAt2.2.2.1 j).2 _ ((hVtgt j).2 hy'V),
      (hAt1.2.2.1 i).2 _ ((hVsrc i).2 hyV)] at hcoord
    exact ⟨hcoord.1, hcoord.2, ⟨⟨hy'V, hcoord.1⟩, by dsimp only [Φ_c, atlasCoord]; rw [hcoord.2]; exact hyV⟩⟩
  have hΦ_an : AnalyticOnNhd ℂ Φ_c B_t :=
    hC2a.1.2.1 _ _ _ _ hBto (hDomInv.2.mono fun _ h => h.1)
  have hΦInv_an : AnalyticOnNhd ℂ ΦInv_c B_s :=
    hC2a.1.2.1 _ _ _ _ hBso (hDomFwd.2.mono fun _ h => h.1)
  have hunit_an : AnalyticOnNhd ℂ (h.unit i j) B_s :=
    hC2a.1.1 _ _ _ hBso ((hunit_d i j).mono fun _ h => h.1)
  have hc_ne : ∀ y' ∈ B_t, c_c y' ≠ 0 := fun y' hy' =>
    inv_ne_zero (hunit_c i (Φ_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hc_an : AnalyticOnNhd ℂ c_c B_t := fun y' hy' =>
    ((hunit_an _ (hBt_fwd y' hy').2.2).comp (f := Φ_c) (hΦ_an y' hy')).inv
      (hunit_c i (Φ_c y') j hy'.2 (hBt_fwd y' hy').1).1
  have hΦ_cont_eq : ∀ y' ∈ B_t, ∀ v : P9Pt,
      p81ContactForm (Φ_c y') (fderiv ℂ Φ_c y' v) = c_c y' * p81ContactForm y' v := by
    intro y' hy' v
    have ⟨hIn, hlr, hmem_s⟩ := hBt_fwd y' hy'
    have ⟨hu_ne, hu_c⟩ := hunit_c i (Φ_c y') j hy'.2 hIn
    have hcomp_id : ∀ᶠ w in 𝓝 y', ΦInv_c (Φ_c w) = w := by
      filter_upwards [hBto.mem_nhds hy'] with w hw
      exact (hBt_fwd w hw).2.1
    have hfd_comp : fderiv ℂ ΦInv_c (Φ_c y') (fderiv ℂ Φ_c y' v) = v := by
      have h1 : HasFDerivAt (ΦInv_c ∘ Φ_c)
          ((fderiv ℂ ΦInv_c (Φ_c y')).comp (fderiv ℂ Φ_c y')) y' :=
        (hΦInv_an _ hmem_s).differentiableAt.hasFDerivAt.comp y'
          (hΦ_an y' hy').differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (ΦInv_c ∘ Φ_c) (ContinuousLinearMap.id ℂ P9Pt) y' :=
        (hasFDerivAt_id y').congr_of_eventuallyEq hcomp_id
      exact congrFun (congrArg DFunLike.coe (h1.unique h2)) v
    have h2 := hu_c (fderiv ℂ Φ_c y' v)
    change O2.alphaY j (ΦInv_c (Φ_c y')) (fderiv ℂ ΦInv_c (Φ_c y') (fderiv ℂ Φ_c y' v)) =
      h.unit i j (Φ_c y') * O1.alphaY i (Φ_c y') (fderiv ℂ Φ_c y' v) at h2
    rw [hlr, hfd_comp, hDarb2 j y' ((hVtgt j).2 hy'.1.1),
      hDarb1 i (Φ_c y') ((hVsrc i).2 hy'.2)] at h2
    dsimp only [c_c]
    rw [h2]; field_simp [hu_ne]
  have hOp_eq : ∀ q : F1PhasePt, opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q := fun q => by
    simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
  have hQ_sub : {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ⊆
      {q ∈ f1ConicSector | f1PhaseToContact q ∈ B_t} := fun q hq => ⟨(hUOp2o j).2.2 hq.1, hq.2⟩
  have hOp_cont_Bt : ContinuousOn (opCompPhaseMap O1 h i j) {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} := by
    have h1 := (h4c2_f1ContactSymplect_analytic hC2a hBto hΦ_an hc_an hc_ne).continuousOn.mono hQ_sub
    exact h1.congr fun q _ => hOp_eq q
  have hPre_open : IsOpen {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} :=
    (h4c2_continuousOn_f1PhaseToContact.mono (hUOp2o j).2.2).isOpen_inter_preimage (hUOp2o j).1 hBto
  have hDgood_eq : opCompDgood O1 O2 h i j =
      {q ∈ O2.UOp j | f1PhaseToContact q ∈ B_t} ∩ (opCompPhaseMap O1 h i j) ⁻¹' (O1.UOp i) := by
    ext q; simp only [opCompDgood, opCompDtgt, B_t, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage]; tauto
  have hDgood_o : IsOpen (opCompDgood O1 O2 h i j) := by
    rw [hDgood_eq]; exact hOp_cont_Bt.isOpen_inter_preimage hPre_open (hUOp1o i).1
  have hDgood_c : f1IsConic (opCompDgood O1 O2 h i j) := fun q hq c hc => by
    refine ⟨⟨(hUOp2o j).2.1 q hq.1.1 c hc, ?_, ?_, ?_⟩, ?_⟩
    · simpa only [h4c2_f1PhaseToContact_smul _ hc] using hq.1.2.1
    · simpa only [h4c2_f1PhaseToContact_smul _ hc] using hq.1.2.2.1
    · rw [hOp_eq, h4c2_f1ContactSymplect_smul _ _ q hc, ← hOp_eq]
      exact (hUOp1o i).2 _ hq.1.2.2.2 c hc
    · simpa only [h4c2_f1PhaseToContact_smul _ hc] using hq.2
  refine ⟨hDgood_o, hDgood_c,
    hOp_cont_Bt.mono (fun q hq => by rw [hDgood_eq] at hq; exact hq.1),
    fun q _ c hc => by rw [hOp_eq, h4c2_f1ContactSymplect_smul _ _ q hc, ← hOp_eq],
    fun q hq => by
      have hbt : f1PhaseToContact q ∈ B_t := ⟨⟨hq.1.2.1, hq.1.2.2.1⟩, hq.2⟩
      exact ⟨(hBt_fwd _ hbt).1, (hBt_fwd _ hbt).2.1,
        (hunit_c i _ j hbt.2 (hBt_fwd _ hbt).1).1⟩,
    fun W hWo hWc hWs q1 hq1 => ?_⟩
  have hq1g := hWs hq1
  have hy1_bt : f1PhaseToContact q1 ∈ B_t := ⟨⟨hq1g.1.2.1, hq1g.1.2.2.1⟩, hq1g.2⟩
  have hy1_bs : Φ_c (f1PhaseToContact q1) ∈ B_s := (hBt_fwd _ hy1_bt).2.2
  obtain ⟨r_bt, hr_bt, hr_bt_sub⟩ := Metric.isOpen_iff.mp hBto _ hy1_bt
  obtain ⟨r_bs, hr_bs, hr_bs_sub⟩ := Metric.isOpen_iff.mp hBso _ hy1_bs
  have hq1_0 : q1.2 0 ≠ 0 := (hUOp2o j).2.2 hq1g.1.1
  have hW_emb : f1ContactToPhase (f1PhaseToContact q1) 1 ∈ W := by
    have hsc := hWc _ hq1 (q1.2 0)⁻¹ (inv_ne_zero hq1_0)
    have h1 := h4c2_f1ContactToPhase_smul (f1PhaseToContact q1) (q1.2 0) (q1.2 0)⁻¹
    rw [h4c2_f1ContactToPhase_phaseToContact hq1_0, inv_mul_cancel₀ hq1_0] at h1
    rw [h1] at hsc; exact hsc
  have hU1_emb : f1ContactToPhase (Φ_c (f1PhaseToContact q1)) 1 ∈ O1.UOp i := by
    have hmem := hq1g.1.2.2.2
    have hne : h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0 ≠ 0 :=
      mul_ne_zero (hunit_c i _ j hy1_bt.2 (hBt_fwd _ hy1_bt).1).1 hq1_0
    have hsc := (hUOp1o i).2 _ hmem (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)⁻¹ (inv_ne_zero hne)
    change ((f1ContactToPhase (Φ_c (f1PhaseToContact q1)) (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)).1,
      (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)⁻¹ •
        (f1ContactToPhase (Φ_c (f1PhaseToContact q1)) (h.unit i j (Φ_c (f1PhaseToContact q1)) * q1.2 0)).2) ∈
      O1.UOp i at hsc
    rw [h4c2_f1ContactToPhase_smul, inv_mul_cancel₀ hne] at hsc; exact hsc
  obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.isOpen_iff.mp
    (hWo.preimage (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
    (f1PhaseToContact q1) hW_emb
  obtain ⟨r_u, hr_u, hr_u_sub⟩ := Metric.isOpen_iff.mp
    ((hUOp1o i).1.preimage (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)))
    (Φ_c (f1PhaseToContact q1)) hU1_emb
  let r1 : ℝ := min (min r_bt r_bs) (min r_w r_u)
  have hr1 : 0 < r1 := by positivity
  have hr1_bt : Metric.ball (f1PhaseToContact q1) r1 ⊆ B_t :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hr_bt_sub
  have hr1_bs : Metric.ball (Φ_c (f1PhaseToContact q1)) r1 ⊆ B_s :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_bs_sub
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  refine ⟨r1, hr1, hΦ_an.mono hr1_bt, hΦInv_an.mono hr1_bs, hc_an.mono hr1_bt,
    hc_ne _ hy1_bt, fun y hy => hΦ_cont_eq y (hr1_bt hy), ?_, ?_, ?_, ?_, fun q _ => hOp_eq q⟩
  · filter_upwards [hBto.mem_nhds hy1_bt] with y hy; exact (hBt_fwd y hy).2.1
  · filter_upwards [hBso.mem_nhds hy1_bs] with z hz; exact (hBs_inv z hz).2.1
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (f1PhaseToContact q1) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - f1PhaseToContact q1) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (f1PhaseToContact q1) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ W :=
      hr_w_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hqb)
    have hsc := hWc _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at hsc
    exact hsc
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball (Φ_c (f1PhaseToContact q1)) r1 := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - Φ_c (f1PhaseToContact q1)) =
          p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_c (f1PhaseToContact q1)) := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]; exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ O1.UOp i :=
      hr_u_sub (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqb)
    have hsc := (hUOp1o i).2 _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at hsc
    exact hsc

private lemma h4c2_opCompPhaseMap_overlap
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hOOp2_sub : ∀ j1 j2, O2.OOp j1 j2 ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hVsrc : ∀ i, h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt}
    (hq : q ∈ opCompDov O1 O2 h i1 i2 j1 j2)
    (hg1 : atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1 ∈ h.Vsrc i1)
    (hg2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ h.Vsrc i2)
    (hu1 : h.unit i1 j1 (atlasCoord O1.phiY (h.fInv (j1, f1PhaseToContact q)) i1) ≠ 0) :
    f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 q) =
      opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) := by
  let y1' := f1PhaseToContact q
  let y2' := O2.phiY j1 j2 y1'
  let y1 := atlasCoord O1.phiY (h.fInv (j1, y1')) i1
  let y2 := atlasCoord O1.phiY (h.fInv (j2, y2')) i2
  have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hq.1
  have hy1'_oy : y1' ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hq.1
  have hcy2_ne : O2.cY j1 j2 y1' ≠ 0 := by
    have hmul := hCon2.1.2.2 j1 j2 j1 y1' hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
    rw [hCon2.1.2.1 j1 y1' ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hsame_t : AtlasSame O2.OY O2.phiY (j1, y1') (j2, y2') := ⟨hy1'_oy, rfl⟩
  have hsame_s : AtlasSame O1.OY O1.phiY (i1, y1) (i2, y2) := by
    have hfI := hfInv.1 (j1, y1') (j2, y2') hq.2.1 hq.2.2.1 hsame_t
    exact h4c2_atlasSame_trans hAt1
      (h4c2_atlasSame_symm hAt1 ⟨hq.2.2.2.1, rfl⟩)
      (h4c2_atlasSame_trans hAt1 hfI ⟨hq.2.2.2.2.1, rfl⟩)
  have hcy1_ne : O1.cY i1 i2 y1 ≠ 0 := by
    have hmul := hCon1.1.2.2 i1 i2 i1 y1 hsame_s.1 (hAt1.2.2.2.2.1 i1 i2 hsame_s.1)
    rw [hCon1.1.2.1 i1 y1 ((hAt1.2.1 i1 i2).2 hsame_s.1)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hg1' : y1 ∈ h.Vsrc i1 := hg1
  have hg2' : y2 ∈ h.Vsrc i2 := hg2
  have hy1_id : O1.phiY i1 i1 y1 = y1 := (hAt1.2.2.1 i1).2 y1 (hVsrc i1 hg1')
  have hy2_id : O1.phiY i2 i2 y2 = y2 := (hAt1.2.2.1 i2).2 y2 (hVsrc i2 hg2')
  have hy1'_id : O2.phiY j1 j1 y1' = y1' := (hAt2.2.2.1 j1).2 y1' (hVtgt j1 hq.2.1)
  have hy2'_id : O2.phiY j2 j2 y2' = y2' := (hAt2.2.2.1 j2).2 y2' (hVtgt j2 hq.2.2.1)
  have hfwd1 : AtlasInChart O2.OY (h.f (i1, y1)) j1 ∧ atlasCoord O2.phiY (h.f (i1, y1)) j1 = y1' := by
    have hm := (hbij (i1, y1) (j1, y1')).mpr
      ⟨(j1, y1'), h4c2_atlasSame_refl hAt2 (hVtgt j1 hq.2.1), hq.2.1, ⟨hq.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i1, y1) i1 from by rw [AtlasInChart, (hAt1.2.2.1 i1).1]; exact hVsrc i1 hg1')
      (by simp only [atlasCoord, hy1_id]; exact hg1')
      (show AtlasInChart O2.OY (j1, y1') j1 from by rw [AtlasInChart, (hAt2.2.2.1 j1).1]; exact hVtgt j1 hq.2.1)
      hm
    simpa only [atlasCoord, hy1_id, hy1'_id] using hc
  have hfwd2 : AtlasInChart O2.OY (h.f (i2, y2)) j2 := by
    have hm := (hbij (i2, y2) (j2, y2')).mpr
      ⟨(j2, y2'), h4c2_atlasSame_refl hAt2 (hVtgt j2 hq.2.2.1), hq.2.2.1, ⟨hq.2.2.2.2.1, rfl⟩⟩
    have hc := h4c2_atlasMapsTo_coord hAt1 hAt2 hf
      (show AtlasInChart O1.OY (i2, y2) i2 from by rw [AtlasInChart, (hAt1.2.2.1 i2).1]; exact hVsrc i2 hg2')
      (by simp only [atlasCoord, hy2_id]; exact hg2')
      (show AtlasInChart O2.OY (j2, y2') j2 from by rw [AtlasInChart, (hAt2.2.2.1 j2).1]; exact hVtgt j2 hq.2.2.1)
      hm
    simpa only [atlasCoord, hy2_id] using hc.1
  have hcoc := hunit_coc i1 i2 j1 j2 y1 y2 hg1' hg2' hsame_s hfwd1.1 hfwd2
  rw [hfwd1.2] at hcoc
  have hphi2_p2c : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) = y2' :=
    h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
  have h1_p2c : f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q) = y1 :=
    h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero hu1 hq0)
  have hscal : (O1.cY i1 i2 y1)⁻¹ * (h.unit i1 j1 y1 * q.2 0) =
      h.unit i2 j2 y2 * ((O2.cY j1 j2 y1')⁻¹ * q.2 0) := by
    field_simp [hcy1_ne, hcy2_ne]
    calc h.unit i1 j1 y1 * O2.cY j1 j2 y1'
        = O2.cY j1 j2 y1' * h.unit i1 j1 y1 := mul_comm _ _
      _ = h.unit i2 j2 y2 * O1.cY i1 i2 y1 := hcoc.symm
      _ = O1.cY i1 i2 y1 * h.unit i2 j2 y2 := mul_comm _ _
  change f1ContactToPhase (O1.phiY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))
      ((O1.cY i1 i2 (f1PhaseToContact (opCompPhaseMap O1 h i1 j1 q)))⁻¹ *
        (opCompPhaseMap O1 h i1 j1 q).2 0) =
    f1ContactToPhase
      (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2)
      (h.unit i2 j2
        (atlasCoord O1.phiY (h.fInv (j2, f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))) i2) *
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q).2 0)
  rw [h1_p2c, hphi2_p2c, hsame_s.2]
  exact congrArg (f1ContactToPhase y2) hscal

private lemma h4c2_opModIsAnalytic_drop {W : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec}
    (hm : opModIsAnalytic 0 W m) (h0 : ∀ pt ∈ W, m 0 pt.1 pt.2 = 0) :
    opModIsAnalytic (-1) W m := by
  refine ⟨fun d hd pt hpt => ?_, hm.2.1, hm.2.2.1, hm.2.2.2.1, ?_, ?_⟩
  · by_cases hd0 : d = 0
    · subst hd0; exact h0 pt hpt
    · exact hm.1 d (by omega) pt hpt
  · intro r
    have heq : h3ModPiece (opModToH3Form (-1) m) r = h3ModPiece (opModToH3Form 0 m) (r + 1) := by
      funext qt; simp only [h3ModPiece, opModToH3Form]; congr 1; omega
    have hdeg : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
    rw [heq, hdeg]
    exact hm.2.2.2.2.1 (r + 1)
  · intro K hKc hKsub
    obtain ⟨M, A, hM, hA, hG⟩ := hm.2.2.2.2.2 K hKc hKsub
    refine ⟨2 * M * A, 2 * A, by positivity, by positivity, fun r qt hqt => ?_⟩
    have heq : opModToH3Form (-1) m r qt.1 qt.2 = opModToH3Form 0 m (r + 1) qt.1 qt.2 := by
      simp only [opModToH3Form]; congr 1; omega
    rw [heq]
    have h1 := hG (r + 1) qt hqt
    have hr1 : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by
      have : r + 1 ≤ 2 ^ (r + 1) := le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast this
    calc ‖opModToH3Form 0 m (r + 1) qt.1 qt.2‖
        ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := h1
      _ = M * A ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
      _ ≤ M * A ^ (r + 1) * ((2 : ℝ) ^ (r + 1) * (r.factorial : ℝ)) := by
          gcongr
      _ = 2 * M * A * (2 * A) ^ r * (r.factorial : ℝ) := by
          rw [pow_succ, pow_succ, mul_pow]; ring

private lemma h4c2_opModIsAnalytic_of_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W)
    (hloc : ∀ q0 : ℂ × ℂ, (q0, (1 : ℂ)) ∈ W →
      ∃ (V_q : Set H3ModQ) (m_q : OpModSec),
        IsOpen V_q ∧ (![q0.1, q0.2] : H3ModQ) ∈ V_q ∧
        opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} m_q ∧
        opModEqOn ({pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W) m m_q) :
    opModIsAnalytic d W m := by
  have hq1 : ∀ pt ∈ W, (pt.1, (1 : ℂ)) ∈ W := fun pt hpt => by
    have h1 := (hWc pt hpt).2 pt.2⁻¹ (inv_ne_zero (hWc pt hpt).1)
    rwa [inv_mul_cancel₀ (hWc pt hpt).1] at h1
  have hH3o : IsOpen (opModToH3Set W) :=
    hWo.preimage (Continuous.prodMk
      (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst))
      continuous_snd)
  have hH3c : h3ModIsConic (opModToH3Set W) := fun qt hqt c hc => (hWc _ hqt).2 c hc
  have hH3ne : ∀ qt ∈ opModToH3Set W, qt.2 ≠ 0 := fun qt hqt => (hWc _ hqt).1
  refine ⟨fun k hk pt hpt => ?_, hH3o, hH3c, hH3ne, fun r => ⟨?_, ?_⟩, fun K hKc hKsub => ?_⟩
  · obtain ⟨V_q, m_q, _, hqV, hm_q, heq⟩ := hloc pt.1 (hq1 pt hpt)
    rw [heq k pt ⟨⟨hqV, (hWc pt hpt).1⟩, hpt⟩]
    exact hm_q.1 k hk pt ⟨hqV, (hWc pt hpt).1⟩
  · intro qt hqt
    obtain ⟨V_q, m_q, hVqo, hqV, hm_q, heq⟩ := hloc (qt.1 0, qt.1 1) (hq1 _ hqt)
    have hV_set : IsOpen (opModToH3Set ({pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W)) :=
      ((h4c2_isOpen_opCone hVqo).inter hWo).preimage (Continuous.prodMk
        (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_apply 1).comp continuous_fst))
        continuous_snd)
    have hqt_mem : qt ∈ opModToH3Set ({pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W) :=
      ⟨⟨hqV, hH3ne qt hqt⟩, hqt⟩
    have hmq_an : AnalyticAt ℂ (h3ModPiece (opModToH3Form d m_q) r) qt :=
      (hm_q.2.2.2.2.1 r).1 qt hqt_mem.1
    refine hmq_an.congr ?_
    filter_upwards [hV_set.mem_nhds hqt_mem] with z hz
    exact (heq (d - r) _ hz).symm
  · intro qt hqt c hc
    obtain ⟨V_q, m_q, _, hqV, hm_q, heq⟩ := hloc (qt.1 0, qt.1 1) (hq1 _ hqt)
    have hqt1 : ((qt.1 0, qt.1 1), qt.2) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W :=
      ⟨⟨hqV, hH3ne qt hqt⟩, hqt⟩
    have hqt2 : ((qt.1 0, qt.1 1), c * qt.2) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} ∩ W :=
      ⟨⟨hqV, mul_ne_zero hc (hH3ne qt hqt)⟩, (hWc _ hqt).2 c hc⟩
    change m (d - r) (qt.1 0, qt.1 1) (c * qt.2) = c ^ (d - r) * m (d - r) (qt.1 0, qt.1 1) qt.2
    rw [heq (d - r) _ hqt2, heq (d - r) _ hqt1]
    exact (hm_q.2.2.2.2.1 r).2 qt hqt1.1 c hc
  · have hcov : ∀ qt ∈ K, ∃ (r_q : ℝ) (M_q A_q : ℝ), 0 < r_q ∧ 0 ≤ M_q ∧ 0 < A_q ∧
        ∀ r : ℕ, ∀ z ∈ K, z.1 ∈ Metric.ball qt.1 r_q →
          ‖opModToH3Form d m r z.1 z.2‖ ≤ M_q * A_q ^ r * (r.factorial : ℝ) := by
      intro qt hqtK
      have hqt := hKsub hqtK
      obtain ⟨V_q, m_q, hVqo, hqV, hm_q, heq⟩ := hloc (qt.1 0, qt.1 1) (hq1 _ hqt)
      have hqv : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := funext fun j => by fin_cases j <;> rfl
      rw [hqv] at hqV
      obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hVqo qt.1 hqV
      let K_loc : Set H3ModPt := K ∩ (Metric.closedBall qt.1 (ε / 2) ×ˢ Set.univ)
      have hK_loc_c : IsCompact K_loc :=
        hKc.inter_right (Metric.isClosed_closedBall.prod isClosed_univ)
      have hK_loc_sub : K_loc ⊆ opModToH3Set {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_q ∧ pt.2 ≠ 0} := by
        intro z ⟨hzK, hzB, _⟩
        have hzv : (![z.1 0, z.1 1] : H3ModQ) = z.1 := funext fun j => by fin_cases j <;> rfl
        refine ⟨?_, hH3ne z (hKsub hzK)⟩
        rw [hzv]
        exact hε_sub (Metric.closedBall_subset_ball (half_lt_self hε) hzB)
      obtain ⟨M_q, A_q, hMq, hAq, hGq⟩ := hm_q.2.2.2.2.2 K_loc hK_loc_c hK_loc_sub
      refine ⟨ε / 2, M_q, A_q, half_pos hε, hMq, hAq, fun r z hzK hzB => ?_⟩
      have hz_loc : z ∈ K_loc := ⟨hzK, Metric.ball_subset_closedBall hzB, trivial⟩
      have heq_z := heq (d - r) ((z.1 0, z.1 1), z.2) ⟨hK_loc_sub hz_loc, hKsub hzK⟩
      change ‖m (d - r) (z.1 0, z.1 1) z.2‖ ≤ _
      rw [heq_z]
      exact hGq r z hz_loc
    choose r_q M_q A_q hr_q hM_q hA_q hG_q using hcov
    by_cases hKne : K.Nonempty
    · let U_cov : K → Set H3ModPt := fun p => Metric.ball p.1.1 (r_q p.1 p.2) ×ˢ Set.univ
      have hfin := hKc.elim_finite_subcover U_cov
        (fun p => Metric.isOpen_ball.prod isOpen_univ)
        (fun qt hqt => Set.mem_iUnion.mpr ⟨⟨qt, hqt⟩, Metric.mem_ball_self (hr_q qt hqt), trivial⟩)
      obtain ⟨t, ht⟩ := hfin
      have htne : t.Nonempty := by
        obtain ⟨qt0, hqt0⟩ := hKne
        have hmem := ht hqt0
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨p, hp, _⟩ := hmem
        exact ⟨p, hp⟩
      let M : ℝ := t.sup' htne (fun p => M_q p.1 p.2)
      let A : ℝ := t.sup' htne (fun p => A_q p.1 p.2)
      obtain ⟨p0, hp0⟩ := htne
      have hM0 : 0 ≤ M := (hM_q p0.1 p0.2).trans (Finset.le_sup' (f := fun p : K => M_q p.1 p.2) hp0)
      have hA0 : 0 < A := (hA_q p0.1 p0.2).trans_le (Finset.le_sup' (f := fun p : K => A_q p.1 p.2) hp0)
      refine ⟨M, A, hM0, hA0, fun r z hzK => ?_⟩
      have hmem := ht hzK
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨p, hp, hzB, _⟩ := hmem
      have hMp : M_q p.1 p.2 ≤ M := Finset.le_sup' (f := fun q : K => M_q q.1 q.2) hp
      have hAp : A_q p.1 p.2 ≤ A := Finset.le_sup' (f := fun q : K => A_q q.1 q.2) hp
      have hpow : (A_q p.1 p.2) ^ r ≤ A ^ r := pow_le_pow_left₀ (hA_q p.1 p.2).le hAp r
      calc ‖opModToH3Form d m r z.1 z.2‖
          ≤ M_q p.1 p.2 * (A_q p.1 p.2) ^ r * (r.factorial : ℝ) := hG_q p.1 p.2 r z hzK hzB
        _ ≤ M * A ^ r * (r.factorial : ℝ) := by
            have hAn : 0 ≤ (A_q p.1 p.2) ^ r := pow_nonneg (hA_q p.1 p.2).le r
            gcongr
    · refine ⟨0, 1, le_refl 0, zero_lt_one, fun r z hzK => absurd ⟨z, hzK⟩ hKne⟩

/-- Sequential Hausdorffness / sky-embedding neighborhood lemma: any sky point `O.Q x ab1 ab2 z`
whose chart-`i` coordinate is sufficiently close to `y0 = atlasCoord (O.Q x σ q0) i` lies in
patch `σ = O.modPatch i` with coordinate `q` within `ε` of `q0`. -/
private lemma h4c2_sky_seq_patch_near {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt) (i : ι)
    (hAt : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hCompat : IsSkyChartCompatible O.OY O.phiY (O.Q x))
    (hEmb : IsSkyEmbedding O.OY O.phiY (O.Q x))
    (hHol : ∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY Set.univ (fun z : ℂ × ℂ => O.Q x ab1 ab2 z))
    {q0 : ℂ × ℂ} (hIn0 : AtlasInChart O.OY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q0) i)
    {ε : ℝ} (hε : 0 < ε) :
    let σ := O.modPatch i
    let y0 := atlasCoord O.phiY (O.Q x σ.1 σ.2 q0) i
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (y : P9Pt),
        y ∈ Metric.ball y0 δ →
        AtlasSame O.OY O.phiY (O.Q x ab1 ab2 z) (i, y) →
        ∃ q : ℂ × ℂ, dist q q0 < ε ∧ P1P1Same ab1 ab2 z σ.1 σ.2 q := by
  intro σ y0
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ (a b : Bool) (w : ℂ × ℂ) (y : P9Pt),
      ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧
      y ∈ Metric.ball y0 (1 / ((n : ℝ) + 1)) ∧
      AtlasSame O.OY O.phiY (O.Q x a b w) (i, y) ∧
      ∀ q : ℂ × ℂ, P1P1Same a b w σ.1 σ.2 q → ε ≤ dist q q0 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨ab1, ab2, z, y, hyb, hsame, hfar⟩ := hno (1 / ((n : ℝ) + 1)) hpos
    -- Normalize (ab1, z.1) and (ab2, z.2) into closed unit discs
    have hnorm1 : ∃ (a : Bool) (w1 : ℂ), ‖w1‖ ≤ 1 ∧ P1Same ab1 z.1 a w1 := by
      by_cases h1 : ‖z.1‖ ≤ 1
      · exact ⟨ab1, z.1, h1, Or.inl ⟨rfl, rfl⟩⟩
      · have hgt : 1 < ‖z.1‖ := not_le.mp h1
        have hne : z.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        refine ⟨!ab1, z.1⁻¹, ?_, Or.inr ⟨by cases ab1 <;> decide, hne, rfl⟩⟩
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt.le
    have hnorm2 : ∃ (b : Bool) (w2 : ℂ), ‖w2‖ ≤ 1 ∧ P1Same ab2 z.2 b w2 := by
      by_cases h2 : ‖z.2‖ ≤ 1
      · exact ⟨ab2, z.2, h2, Or.inl ⟨rfl, rfl⟩⟩
      · have hgt : 1 < ‖z.2‖ := not_le.mp h2
        have hne : z.2 ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
        refine ⟨!ab2, z.2⁻¹, ?_, Or.inr ⟨by cases ab2 <;> decide, hne, rfl⟩⟩
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hgt.le
    obtain ⟨a, w1, hw1, hp1⟩ := hnorm1
    obtain ⟨b, w2, hw2, hp2⟩ := hnorm2
    have hps : P1P1Same ab1 ab2 z a b (w1, w2) := ⟨hp1, hp2⟩
    have hQs : AtlasSame O.OY O.phiY (O.Q x ab1 ab2 z) (O.Q x a b (w1, w2)) :=
      hCompat ab1 ab2 z a b (w1, w2) hps
    refine ⟨a, b, (w1, w2), y, hw1, hw2, hyb,
      h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt hQs) hsame,
      fun q hq => le_of_not_gt fun hlt => hfar q hlt (h4c2_p1p1Same_trans hps hq)⟩
  choose a b w y hw1 hw2 hyb hsame hfar using hseq
  let K_ab : Set ((Bool × Bool) × (ℂ × ℂ)) :=
    Set.univ ×ˢ (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1)
  have hK_c : IsCompact K_ab :=
    isCompact_univ.prod ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1))
  have hmemK : ∀ n : ℕ, ((a n, b n), w n) ∈ K_ab := fun n =>
    ⟨trivial, by simp [Metric.mem_closedBall, hw1 n], by simp [Metric.mem_closedBall, hw2 n]⟩
  obtain ⟨⟨⟨a0, b0⟩, w0⟩, _, sub, hsub_mono, hsub_lim⟩ := hK_c.tendsto_subseq hmemK
  have hab_ev : ∀ᶠ n in atTop, (a (sub n), b (sub n)) = (a0, b0) :=
    ((continuous_fst.tendsto _).comp hsub_lim |>.eventually
      (isOpen_discrete _ |>.mem_nhds rfl)).mono fun _ h => h.symm
  have hw_lim : Tendsto (fun n => w (sub n)) atTop (𝓝 w0) :=
    (continuous_snd.tendsto _).comp hsub_lim
  have hy_lim : Tendsto (fun n => y (sub n)) atTop (𝓝 y0) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (y (sub n)) y0 < 1 / ((sub n : ℝ) + 1) := hyb (sub n)
    have h2 : (N : ℝ) + 1 ≤ (sub n : ℝ) + 1 := by
      have : N ≤ sub n := hn.trans (hsub_mono.id_le n)
      exact_mod_cast Nat.add_le_add_right this 1
    exact h1.trans_le ((one_div_le_one_div_of_le (by positivity) h2).trans hN.le)
  obtain ⟨k, hk_ev, hk_diff⟩ := hHol a0 b0 w0 trivial
  have hk_w0 : AtlasInChart O.OY (O.Q x a0 b0 w0) k := hk_ev.self_of_nhds
  have hk_ev_n : ∀ᶠ n in atTop, AtlasInChart O.OY (O.Q x a0 b0 (w (sub n))) k :=
    hw_lim.eventually hk_ev
  have hcoord_lim : Tendsto (fun n => atlasCoord O.phiY (O.Q x a0 b0 (w (sub n))) k) atTop
      (𝓝 (atlasCoord O.phiY (O.Q x a0 b0 w0) k)) :=
    hk_diff.continuousAt.tendsto.comp hw_lim
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hab_ev.and hk_ev_n)
  have hs_n : ∀ m : ℕ,
      let n := m + N0
      atlasCoord O.phiY (O.Q x a0 b0 (w (sub n))) k ∈ O.OY k i ∧
      O.phiY k i (atlasCoord O.phiY (O.Q x a0 b0 (w (sub n))) k) = y (sub n) := by
    intro m
    have ⟨hab_m, hk_m⟩ := hN0 (m + N0) (Nat.le_add_left N0 m)
    have ha_m : a (sub (m + N0)) = a0 := congrArg Prod.fst hab_m
    have hb_m : b (sub (m + N0)) = b0 := congrArg Prod.snd hab_m
    have hsm := hsame (sub (m + N0))
    rw [ha_m, hb_m] at hsm
    exact h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt (h4c2_atlasSame_coord hk_m)) hsm
  have hy0_Ui : y0 ∈ O.UY i := (hAt.2.1 i (O.Q x σ.1 σ.2 q0).1).2
    (hAt.2.2.2.2.1 (O.Q x σ.1 σ.2 q0).1 i hIn0)
  have hw0_Uk : atlasCoord O.phiY (O.Q x a0 b0 w0) k ∈ O.UY k := (hAt.2.1 k (O.Q x a0 b0 w0).1).2
    (hAt.2.2.2.2.1 (O.Q x a0 b0 w0).1 k hk_w0)
  have hHaus := hAt.2.2.2.2.2.2.2 k i _ hw0_Uk y0 hy0_Ui
    ⟨fun m => atlasCoord O.phiY (O.Q x a0 b0 (w (sub (m + N0)))) k,
      fun m => (hs_n m).1,
      hcoord_lim.comp (tendsto_add_atTop_nat N0),
      by
        have hEq : (fun m => O.phiY k i (atlasCoord O.phiY (O.Q x a0 b0 (w (sub (m + N0)))) k)) =
            fun m => y (sub (m + N0)) := funext fun m => (hs_n m).2
        rw [hEq]; exact hy_lim.comp (tendsto_add_atTop_nat N0)⟩
  have hsame_w0 : AtlasSame O.OY O.phiY (O.Q x a0 b0 w0) (O.Q x σ.1 σ.2 q0) :=
    h4c2_atlasSame_trans hAt
      (h4c2_atlasSame_trans hAt (h4c2_atlasSame_coord hk_w0)
        (show AtlasSame O.OY O.phiY (k, atlasCoord O.phiY (O.Q x a0 b0 w0) k) (i, y0) from hHaus))
      (h4c2_atlasSame_symm hAt (h4c2_atlasSame_coord hIn0))
  have hp_w0 : P1P1Same a0 b0 w0 σ.1 σ.2 q0 := hEmb.1 a0 b0 w0 σ.1 σ.2 q0 hsame_w0
  have ⟨h1_ne, h2_ne, hq0_eq⟩ := h4c2_p1p1Coord_of_same hp_w0
  have hcont_p1p1 : ContinuousAt (p1p1Coord (a0, b0) σ) w0 := by
    refine ContinuousAt.prodMk ?_ ?_
    · change ContinuousAt (fun z : ℂ × ℂ => p1FactorCoord a0 σ.1 z.1) w0
      by_cases h1 : a0 = σ.1
      · simp only [p1FactorCoord, h1, ↓reduceIte]; exact continuousAt_fst
      · simp only [p1FactorCoord, h1, ↓reduceIte]; exact continuousAt_fst.inv₀ (h1_ne h1)
    · change ContinuousAt (fun z : ℂ × ℂ => p1FactorCoord b0 σ.2 z.2) w0
      by_cases h2 : b0 = σ.2
      · simp only [p1FactorCoord, h2, ↓reduceIte]; exact continuousAt_snd
      · simp only [p1FactorCoord, h2, ↓reduceIte]; exact continuousAt_snd.inv₀ (h2_ne h2)
  have hlim_q : Tendsto (fun n => p1p1Coord (a0, b0) σ (w (sub n))) atTop (𝓝 q0) := by
    rw [← hq0_eq]; exact hcont_p1p1.tendsto.comp hw_lim
  have hev_nz1 : ∀ᶠ n in atTop, a0 ≠ σ.1 → (w (sub n)).1 ≠ 0 := by
    by_cases h1 : a0 = σ.1
    · exact Filter.Eventually.of_forall fun _ h => absurd h1 h
    · exact ((continuous_fst.tendsto w0).comp hw_lim).eventually_ne (h1_ne h1) |>.mono fun _ hn _ => hn
  have hev_nz2 : ∀ᶠ n in atTop, b0 ≠ σ.2 → (w (sub n)).2 ≠ 0 := by
    by_cases h2 : b0 = σ.2
    · exact Filter.Eventually.of_forall fun _ h => absurd h2 h
    · exact ((continuous_snd.tendsto w0).comp hw_lim).eventually_ne (h2_ne h2) |>.mono fun _ hn _ => hn
  have hev_close : ∀ᶠ n in atTop, dist (p1p1Coord (a0, b0) σ (w (sub n))) q0 < ε :=
    hlim_q.eventually (Metric.ball_mem_nhds q0 hε)
  obtain ⟨n, hab_n, hnz1, hnz2, hcl⟩ := (hab_ev.and (hev_nz1.and (hev_nz2.and hev_close))).exists
  have ha_n : a (sub n) = a0 := congrArg Prod.fst hab_n
  have hb_n : b (sub n) = b0 := congrArg Prod.snd hab_n
  have hps_n : P1P1Same (a (sub n)) (b (sub n)) (w (sub n)) σ.1 σ.2 (p1p1Coord (a0, b0) σ (w (sub n))) := by
    rw [ha_n, hb_n]; exact h4c2_p1p1Same_p1p1Coord (σ := (a0, b0)) (τ := σ) hnz1 hnz2
  exact not_lt.mpr (hfar (sub n) _ hps_n) hcl

/-- Local analytic `Λ_0`-preserving symplectomorphism `(Φ_comp, ΦInv_comp)` and induced local
sky biholomorphism `(χ, χInv, lam, J)` between local straightenings of `(O1, 0, i)` at `q0` and
`(O2, h.base 0, j)` at `q0'`. -/
private lemma h4c2_sky_comp_local_biholo
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} {q0 q0' : ℂ × ℂ}
    {V1 V2 : Set H3ModQ} {rZ1 rTh1 rZ2 rTh2 : ℝ}
    {U1 U2 : Set F1PhasePt} {phi1 phi1Inv phi2 phi2Inv : F1PhasePt → F1PhasePt}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hHol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z))
    (hDarb1 : ∀ a, ∀ y ∈ O1.UY a, ∀ w : P9Pt, O1.alphaY a y w = p81ContactForm y w)
    (hDarb2 : ∀ b, ∀ y ∈ O2.UY b, ∀ w : P9Pt, O2.alphaY b y w = p81ContactForm y w)
    (hUOp1o : ∀ a, IsOpen (O1.UOp a) ∧ f1IsConic (O1.UOp a))
    (hUOp2o : ∀ b, IsOpen (O2.UOp b) ∧ f1IsConic (O2.UOp b) ∧ O2.UOp b ⊆ f1ConicSector)
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (hVsrc : ∀ a, IsOpen (h.Vsrc a) ∧ h.Vsrc a ⊆ O1.UY a)
    (hVtgt : ∀ b, IsOpen (h.Vtgt b) ∧ h.Vtgt b ⊆ O2.UY b)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_d : ∀ a b, DifferentiableOn ℂ (h.unit a b)
      {y | y ∈ h.Vsrc a ∧ AtlasInChart O2.OY (h.f (a, y)) b})
    (hunit_c : ∀ a y b, y ∈ h.Vsrc a → AtlasInChart O2.OY (h.f (a, y)) b →
      h.unit a b y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY b (atlasCoord O2.phiY (h.f (a, y)) b)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (a, y')) b) y w) =
        h.unit a b y * O1.alphaY a y w)
    -- Straightening 1 properties
    (hV1o : IsOpen V1) (hq0V1 : (![q0.1, q0.2] : H3ModQ) ∈ V1) (hrZ1 : 0 < rZ1) (hrTh1 : 0 < rTh1)
    (hU1o : IsOpen U1) (hU1c : f1IsConic U1) (_hU1_sub : U1 ⊆ O1.UOp i)
    (hphi1_an : AnalyticOnNhd ℂ phi1 (h3Tube V1 rZ1 rTh1))
    (hphi1Inv_an : AnalyticOnNhd ℂ phi1Inv U1)
    (hphi1_maps : Set.MapsTo phi1 (h3Tube V1 rZ1 rTh1) U1)
    (hphi1Inv_maps : Set.MapsTo phi1Inv U1 (h3Tube V1 rZ1 rTh1))
    (hphi1_l : ∀ q ∈ h3Tube V1 rZ1 rTh1, phi1Inv (phi1 q) = q)
    (hphi1_r : ∀ z ∈ U1, phi1 (phi1Inv z) = z)
    (hphi1_hom : ∀ q ∈ h3Tube V1 rZ1 rTh1, ∀ c : ℂ, c ≠ 0 →
      phi1 (q.1, c • q.2) = ((phi1 q).1, c • (phi1 q).2))
    (hphi1Inv_hom : ∀ z ∈ U1, ∀ c : ℂ, c ≠ 0 →
      phi1Inv (z.1, c • z.2) = ((phi1Inv z).1, c • (phi1Inv z).2))
    (hphi1_1f : ∀ q ∈ h3Tube V1 rZ1 rTh1, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (phi1 q).2 a * (fderiv ℂ phi1 q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    (hphi1_lam : ∀ q ∈ h3Tube V1 rZ1 rTh1 ∩ h3Lambda0Set,
      let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧
        phi1 q = f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q2) i) t')
    -- Straightening 2 properties
    (hV2o : IsOpen V2) (hq0'V2 : (![q0'.1, q0'.2] : H3ModQ) ∈ V2) (hrZ2 : 0 < rZ2) (hrTh2 : 0 < rTh2)
    (hV2_dom : ∀ q ∈ V2, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O2.modDom (h.base 0) j)
    (hU2o : IsOpen U2) (hU2c : f1IsConic U2) (hU2_sub : U2 ⊆ O2.UOp j)
    (hphi2_an : AnalyticOnNhd ℂ phi2 (h3Tube V2 rZ2 rTh2))
    (hphi2Inv_an : AnalyticOnNhd ℂ phi2Inv U2)
    (hphi2_maps : Set.MapsTo phi2 (h3Tube V2 rZ2 rTh2) U2)
    (_hphi2Inv_maps : Set.MapsTo phi2Inv U2 (h3Tube V2 rZ2 rTh2))
    (hphi2_l : ∀ q ∈ h3Tube V2 rZ2 rTh2, phi2Inv (phi2 q) = q)
    (hphi2_r : ∀ z ∈ U2, phi2 (phi2Inv z) = z)
    (hphi2_hom : ∀ q ∈ h3Tube V2 rZ2 rTh2, ∀ c : ℂ, c ≠ 0 →
      phi2 (q.1, c • q.2) = ((phi2 q).1, c • (phi2 q).2))
    (_hphi2Inv_hom : ∀ z ∈ U2, ∀ c : ℂ, c ≠ 0 →
      phi2Inv (z.1, c • z.2) = ((phi2Inv z).1, c • (phi2Inv z).2))
    (hphi2_1f : ∀ q ∈ h3Tube V2 rZ2 rTh2, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (phi2 q).2 a * (fderiv ℂ phi2 q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    (hphi2_lam : ∀ q ∈ h3Tube V2 rZ2 rTh2 ∩ h3Lambda0Set,
      let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧
        phi2 q = f1ContactToPhase
          (atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) j) t')
    -- Matched central point + local sky coverage
    (hdtgt0 : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j)
    (hdsrc0 : (q0, (1 : ℂ)) ∈ opCompModDsrc O1 O2 h i j)
    (hmaps0 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0)
      (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0'))
    (hnear : ∀ᶠ q' in 𝓝 q0', ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 ab1 ab2 z) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q')) :
    let x2 := h.base 0
    let Φ_c : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i
    let ΦInv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j
    let c_c : P9Pt → ℂ := fun y' => (h.unit i j (Φ_c y'))⁻¹
    let ΦInv_op : F1PhasePt → F1PhasePt := f1ContactSymplect ΦInv_c (fun y => (c_c (ΦInv_c y))⁻¹)
    let Φ_comp : F1PhasePt → F1PhasePt := fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))
    let ΦInv_comp : F1PhasePt → F1PhasePt := fun pt => phi2Inv (ΦInv_op (phi1 pt))
    ∃ (r_s r_t rZ_s rTh_s rZ_t rTh_t : ℝ)
      (U_s_loc U_t_loc : Set F1PhasePt)
      (χ χInv : H3ModQ → H3ModQ) (lam J : H3ModQ → ℂ),
      0 < r_s ∧ 0 < r_t ∧ 0 < rZ_s ∧ rZ_s ≤ rZ1 ∧ 0 < rTh_s ∧ rTh_s ≤ rTh1 ∧
      0 < rZ_t ∧ rZ_t ≤ rZ2 ∧ 0 < rTh_t ∧ rTh_t ≤ rTh2 ∧
      let V_s : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_s
      let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
      V_s ⊆ V1 ∧ V_t ⊆ V2 ∧
      IsOpen U_s_loc ∧ f1IsConic U_s_loc ∧ U_s_loc ⊆ U1 ∧
      IsOpen U_t_loc ∧ f1IsConic U_t_loc ∧ U_t_loc ⊆ U2 ∩ opCompDgood O1 O2 h i j ∧
      Set.MapsTo phi1 (h3Tube V_s rZ_s rTh_s) U_s_loc ∧
      Set.MapsTo phi2 (h3Tube V_t rZ_t rTh_t) U_t_loc ∧
      Set.MapsTo (opCompPhaseMap O1 h i j) U_t_loc U_s_loc ∧
      Set.MapsTo ΦInv_op U_s_loc U_t_loc ∧
      (∀ q ∈ U_t_loc, ΦInv_op (opCompPhaseMap O1 h i j q) = q) ∧
      (∀ z ∈ U_s_loc, opCompPhaseMap O1 h i j (ΦInv_op z) = z) ∧
      AnalyticOnNhd ℂ Φ_comp (h3Tube V_t rZ_t rTh_t) ∧
      AnalyticOnNhd ℂ ΦInv_comp (h3Tube V_s rZ_s rTh_s) ∧
      AnalyticOnNhd ℂ χ V_t ∧ AnalyticOnNhd ℂ χInv V_s ∧
      AnalyticOnNhd ℂ lam V_t ∧ AnalyticOnNhd ℂ J V_t ∧
      (∀ q ∈ V_t, χ q ∈ V_s ∧ χInv (χ q) = q ∧ lam q ≠ 0 ∧ J q ≠ 0 ∧
        (J q) ^ 2 =
          (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0]) ∧
        ((q 0, q 1), (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j ∧
        ((χ q 0, χ q 1), (1 : ℂ)) ∈ opCompModDsrcV2 O1 O2 h i j ∧
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
          (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1))
          (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1))) ∧
      (∀ q ∈ V_s, χInv q ∈ V2 ∧ χ (χInv q) = q) ∧
      Set.MapsTo Φ_comp (h3Tube V_t rZ_t rTh_t) (h3Tube V_s rZ_s rTh_s) ∧
      (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ΦInv_comp (Φ_comp pt) = pt) ∧
      (∀ pt ∈ h3Tube V_s rZ_s rTh_s, Φ_comp (ΦInv_comp pt) = pt) ∧
      (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
        Φ_comp (pt.1, c • pt.2) = ((Φ_comp pt).1, c • (Φ_comp pt).2)) ∧
      (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ_comp pt).2 a * (fderiv ℂ Φ_comp pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 →
        Φ_comp (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0])) := by
  intro x2 Φ_c ΦInv_c c_c ΦInv_op Φ_comp ΦInv_comp
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  let y0 : P9Pt := atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q0) i
  let y0' : P9Pt := atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q0') j
  have hIn1_0 : AtlasInChart O1.OY (O1.Q 0 σ.1 σ.2 q0) i := hdsrc0.2.1
  have hIn2_0 : AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 q0') j := hdtgt0.1.2.1
  have hy0_V : y0 ∈ h.Vsrc i := hdsrc0.2.2.1
  have hcoord_fwd0 : AtlasInChart O2.OY (h.f (i, y0)) j ∧ ΦInv_c y0 = y0' :=
    h4c2_atlasMapsTo_coord hAt1 hAt2 hf hIn1_0 hy0_V hIn2_0 hmaps0
  have hy0'_V : y0' ∈ h.Vtgt j := by
    have h1 := hdtgt0.1.2.2.2.1
    rwa [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] at h1
  have hcoord_inv0 : AtlasInChart O1.OY (h.fInv (j, y0')) i ∧ Φ_c y0' = y0 :=
    h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hIn2_0 hy0'_V hIn1_0 ((hbij _ _).mp hmaps0)
  have hcoord_inv0_raw : atlasCoord O1.phiY (h.fInv (j, y0')) i = y0 := hcoord_inv0.2
  have hgood := h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2 hUOp1o hUOp2o
    hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i j
  have hgood_o := hgood.1
  have hgood_c := hgood.2.1
  have hgood_cont := hgood.2.2.1
  have hgood_hom := hgood.2.2.2.1
  -- Central lifts in U1 and U2 ∩ opCompDgood
  let pt1_0 : F1PhasePt := (![0, q0.1, q0.2], ![1, 0, 0])
  let pt2_0 : F1PhasePt := (![0, q0'.1, q0'.2], ![1, 0, 0])
  have hpt1_0_T : pt1_0 ∈ h3Tube V1 rZ1 rTh1 :=
    ⟨one_ne_zero, hq0V1, by simp [pt1_0, hrZ1], by simp [pt1_0, hrTh1], by simp [pt1_0, hrTh1]⟩
  have hpt2_0_T : pt2_0 ∈ h3Tube V2 rZ2 rTh2 :=
    ⟨one_ne_zero, hq0'V2, by simp [pt2_0, hrZ2], by simp [pt2_0, hrTh2], by simp [pt2_0, hrTh2]⟩
  obtain ⟨t1_0, ht1_0, hphi1_0⟩ := hphi1_lam pt1_0 ⟨hpt1_0_T, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
  obtain ⟨t2_0, ht2_0, hphi2_0⟩ := hphi2_lam pt2_0 ⟨hpt2_0_T, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
  have hphi2_0_eq : phi2 pt2_0 = f1ContactToPhase y0' t2_0 := hphi2_0
  have hphi1_0_eq : phi1 pt1_0 = f1ContactToPhase y0 t1_0 := hphi1_0
  have hq0'_good : phi2 pt2_0 ∈ U2 ∩ opCompDgood O1 O2 h i j := by
    refine ⟨hphi2_maps hpt2_0_T, ?_, ?_⟩
    · rw [hphi2_0_eq]
      have hsc := hgood_c _ (show f1ContactToPhase y0' 1 ∈ opCompDgood O1 O2 h i j from
        ⟨hdtgt0.1.2.2, by rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]; exact hcoord_inv0_raw.symm ▸ hy0_V⟩)
        t2_0 ht2_0
      rw [h4c2_f1ContactToPhase_smul, mul_one] at hsc; exact hsc.1
    · rw [hphi2_0_eq, h4c2_f1PhaseToContact_contactToPhase _ ht2_0, hcoord_inv0_raw]; exact hy0_V
  obtain ⟨r_op0, hr_op0, hΦc_an, hΦInvc_an, hcc_an, hcc0, hΦc_cont, hlr_c, hrl_c,
    hTube_t_sub, hTube_s_sub, hOp_eq_tube⟩ :=
    hgood.2.2.2.2.2 (U2 ∩ opCompDgood O1 O2 h i j) (hU2o.inter hgood_o)
      (fun q hq c hc => ⟨hU2c q hq.1 c hc, hgood_c q hq.2 c hc⟩) Set.inter_subset_right
      (phi2 pt2_0) hq0'_good
  have hp2c_0 : f1PhaseToContact (phi2 pt2_0) = y0' := by
    rw [hphi2_0_eq]; exact h4c2_f1PhaseToContact_contactToPhase y0' ht2_0
  rw [hp2c_0] at hΦc_an hΦInvc_an hcc_an hcc0 hΦc_cont hlr_c hrl_c hTube_t_sub hTube_s_sub hOp_eq_tube
  dsimp only at hΦInvc_an hrl_c hTube_s_sub
  rw [hcoord_inv0_raw] at hΦInvc_an hrl_c hTube_s_sub
  -- Shrink balls around y0' and y0 where Φ_c and ΦInv_c are mutually inverse and analytic
  have hc_ne_ev : ∀ᶠ y' in 𝓝 y0', c_c y' ≠ 0 :=
    (hcc_an y0' (Metric.mem_ball_self hr_op0)).continuousAt.eventually_ne hcc0
  obtain ⟨r_a1, hr_a1, hr_a1_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0') hr_op0)) (hlr_c.and hc_ne_ev))
  obtain ⟨r_a2, hr_a2, hr_a2_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0) hr_op0)) hrl_c)
  -- Shrink r_b2 ≤ r_a2 so ΦInv_c maps ball y0 r_b2 into ball y0' r_a1
  obtain ⟨r_b2, hr_b2, hr_b2_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0) hr_a2))
      ((hΦInvc_an y0 (Metric.mem_ball_self hr_op0)).continuousAt.eventually
        (by
          change ∀ᶠ y : P9Pt in 𝓝 (ΦInv_c y0), y ∈ Metric.ball y0' r_a1
          rw [hcoord_fwd0.2]
          exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0') hr_a1))))
  -- Shrink r_b1 ≤ r_a1 so Φ_c maps ball y0' r_b1 into ball y0 r_b2
  obtain ⟨r_b1, hr_b1, hr_b1_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0') hr_a1))
      ((hΦc_an y0' (Metric.mem_ball_self hr_op0)).continuousAt.eventually
        (by
          change ∀ᶠ y : P9Pt in 𝓝 (Φ_c y0'), y ∈ Metric.ball y0 r_b2
          rw [hcoord_inv0.2]
          exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := y0) hr_b2))))
  have hΦ_op_an : AnalyticOnNhd ℂ (opCompPhaseMap O1 h i j) (h2ConicTube (p9ToH2Pt y0') r_b1) := by
    have h1 := h4c2_f1ContactSymplect_analytic hC2a Metric.isOpen_ball
      (hΦc_an.mono fun y' hy' => (hr_a1_sub (hr_b1_sub hy').1).1)
      (hcc_an.mono fun y' hy' => (hr_a1_sub (hr_b1_sub hy').1).1)
      (fun y' hy' => (hr_a1_sub (hr_b1_sub hy').1).2.2)
    obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
    have hsub : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆
        {q ∈ f1ConicSector | f1PhaseToContact q ∈ Metric.ball y0' r_b1} := fun q hq => by
      refine ⟨hq.1, ?_⟩
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
    have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun q hq =>
      ⟨hq.1, by
        have hb := (hr_a1_sub (hr_b1_sub (hsub hq).2).1).1
        have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
          rw [← hL, map_sub, hL, hL]
        rw [← h2, h4c2_norm_p9ToH2]; simpa only [Metric.mem_ball, dist_eq_norm] using hb⟩
    intro q hq
    refine (h1 q (hsub hq)).congr ?_
    filter_upwards [(h4c2_isOpen_h2ConicTube _ _).mem_nhds hq] with z hz
    exact (hOp_eq_tube z (hsub0 hz)).symm
  have hΦInv_op_an : AnalyticOnNhd ℂ ΦInv_op (h2ConicTube (p9ToH2Pt y0) r_b2) := by
    have hc_inv_an : AnalyticOnNhd ℂ (fun y => (c_c (ΦInv_c y))⁻¹) (Metric.ball y0 r_b2) := fun y hy =>
      ((hcc_an _ (hr_a1_sub (hr_b2_sub hy).2).1).comp (f := ΦInv_c)
        (hΦInvc_an y (hr_a2_sub (hr_b2_sub hy).1).1)).inv (hr_a1_sub (hr_b2_sub hy).2).2.2
    have hc_inv_ne : ∀ y ∈ Metric.ball y0 r_b2, (c_c (ΦInv_c y))⁻¹ ≠ 0 := fun y hy =>
      inv_ne_zero (hr_a1_sub (hr_b2_sub hy).2).2.2
    have h1 := h4c2_f1ContactSymplect_analytic hC2a Metric.isOpen_ball
      (hΦInvc_an.mono fun y hy => (hr_a2_sub (hr_b2_sub hy).1).1) hc_inv_an hc_inv_ne
    obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
    refine h1.mono fun q hq => ⟨hq.1, ?_⟩
    have h2 : p9ToH2Pt (f1PhaseToContact q - y0) = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0 := by
      rw [← hL, map_sub, hL, hL]
    rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
  -- Bijection identities for opCompPhaseMap and ΦInv_op on tubes
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  have hOp_maps_b : Set.MapsTo (opCompPhaseMap O1 h i j)
      (h2ConicTube (p9ToH2Pt y0') r_b1) (h2ConicTube (p9ToH2Pt y0) r_b2) := fun q hq => by
    have hqb : f1PhaseToContact q ∈ Metric.ball y0' r_b1 := by
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
    have hne : (c_c (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 :=
      mul_ne_zero (inv_ne_zero (hr_a1_sub (hr_b1_sub hqb).1).2.2) hq.1
    have hOp_q : opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q := by
      simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
    rw [hOp_q]
    refine ⟨hne, ?_⟩
    rw [f1ContactSymplect, h4c2_f1PhaseToContact_contactToPhase _ hne]
    have h2 : p9ToH2Pt (Φ_c (f1PhaseToContact q) - y0) =
        p9ToH2Pt (Φ_c (f1PhaseToContact q)) - p9ToH2Pt y0 := by rw [← hL, map_sub, hL, hL]
    rw [← h2, h4c2_norm_p9ToH2]
    have h3 : Φ_c (f1PhaseToContact q) ∈ Metric.ball y0 r_b2 := (hr_b1_sub hqb).2
    simpa only [Metric.mem_ball, dist_eq_norm] using h3
  have hOp_lr : ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r_b1,
      ΦInv_op (opCompPhaseMap O1 h i j q) = q := fun q hq => by
    have hqb : f1PhaseToContact q ∈ Metric.ball y0' r_b1 := by
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
    have hcne := (hr_a1_sub (hr_b1_sub hqb).1).2.2
    have hlr : ΦInv_c (Φ_c (f1PhaseToContact q)) = f1PhaseToContact q := (hr_a1_sub (hr_b1_sub hqb).1).2.1
    have hOp_q : opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q := by
      simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
    rw [hOp_q]
    dsimp only [ΦInv_op, f1ContactSymplect]
    rw [h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcne) hq.1), hlr]
    simp only [inv_inv]
    change f1ContactToPhase (f1PhaseToContact q)
      (c_c (f1PhaseToContact q) * ((c_c (f1PhaseToContact q))⁻¹ * q.2 0)) = q
    have hmul : c_c (f1PhaseToContact q) * ((c_c (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0 :=
      mul_inv_cancel_left₀ hcne _
    rw [hmul]
    exact h4c2_f1ContactToPhase_phaseToContact hq.1
  have hOp_rl : ∀ z ∈ h2ConicTube (p9ToH2Pt y0) r_b2,
      opCompPhaseMap O1 h i j (ΦInv_op z) = z := fun z hz => by
    have hzb : f1PhaseToContact z ∈ Metric.ball y0 r_b2 := by
      have h2 : p9ToH2Pt (f1PhaseToContact z - y0) = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0 := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
    have hcne := (hr_a1_sub (hr_b2_sub hzb).2).2.2
    have hrl : Φ_c (ΦInv_c (f1PhaseToContact z)) = f1PhaseToContact z := (hr_a2_sub (hr_b2_sub hzb).1).2
    have hOp_q : opCompPhaseMap O1 h i j (ΦInv_op z) = f1ContactSymplect Φ_c c_c (ΦInv_op z) := by
      simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
    rw [hOp_q]
    dsimp only [ΦInv_op, f1ContactSymplect]
    have hne : ((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0 ≠ 0 := by
      rw [inv_inv]; exact mul_ne_zero hcne hz.1
    rw [h4c2_f1PhaseToContact_contactToPhase _ hne, hrl]
    change f1ContactToPhase (f1PhaseToContact z)
      ((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹ * (((c_c (ΦInv_c (f1PhaseToContact z)))⁻¹)⁻¹ * z.2 0)) = z
    simp only [inv_inv]
    have hmul : (c_c (ΦInv_c (f1PhaseToContact z)))⁻¹ * (c_c (ΦInv_c (f1PhaseToContact z)) * z.2 0) = z.2 0 :=
      inv_mul_cancel_left₀ hcne _
    rw [hmul]
    exact h4c2_f1ContactToPhase_phaseToContact hz.1
  -- Pull back tubes into h3Tube V1 and h3Tube V2
  have hΦ_comp_0 : opCompPhaseMap O1 h i j (phi2 pt2_0) ∈ U1 := by
    have hu0 : h.unit i j y0 ≠ 0 := (hunit_c i y0 j hy0_V hcoord_fwd0.1).1
    have h1 : opCompPhaseMap O1 h i j (phi2 pt2_0) =
        f1ContactToPhase y0 (h.unit i j y0 * t2_0) := by
      rw [hphi2_0_eq, opCompPhaseMap, h4c2_f1PhaseToContact_contactToPhase y0' ht2_0]
      change f1ContactToPhase (Φ_c y0') (h.unit i j (Φ_c y0') * t2_0) = _
      rw [hcoord_inv0.2]
    rw [h1]
    have hsc := hU1c _ (hphi1_maps hpt1_0_T) (h.unit i j y0 * t2_0 * t1_0⁻¹)
      (mul_ne_zero (mul_ne_zero hu0 ht2_0) (inv_ne_zero ht1_0))
    rw [hphi1_0_eq, h4c2_f1ContactToPhase_smul] at hsc
    have hm : h.unit i j y0 * t2_0 * t1_0⁻¹ * t1_0 = h.unit i j y0 * t2_0 := by field_simp [ht1_0]
    rwa [hm] at hsc
  have hphi1_0_tube : phi1 pt1_0 ∈ h2ConicTube (p9ToH2Pt y0) r_b2 := by
    rw [hphi1_0_eq]
    refine ⟨ht1_0, ?_⟩
    rw [h4c2_f1PhaseToContact_contactToPhase y0 ht1_0, sub_self, norm_zero]; exact hr_b2
  have hphi2_0_tube : phi2 pt2_0 ∈ h2ConicTube (p9ToH2Pt y0') r_b1 := by
    rw [hphi2_0_eq]
    refine ⟨ht2_0, ?_⟩
    rw [h4c2_f1PhaseToContact_contactToPhase y0' ht2_0, sub_self, norm_zero]; exact hr_b1
  -- Open neighborhood of pt1_0 in h3Tube V1 mapped into U1 ∩ h2ConicTube y0 r_b2 ∩ ΦInv_op⁻¹' U2
  have hS1_open : IsOpen (h3Tube V1 rZ1 rTh1 ∩
      phi1 ⁻¹' (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2 ∩ ΦInv_op ⁻¹' U2)) := by
    have hT_open : IsOpen (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2 ∩ ΦInv_op ⁻¹' U2) := by
      have h1 : IsOpen (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2) :=
        hU1o.inter (h4c2_isOpen_h2ConicTube _ _)
      exact (hΦInv_op_an.continuousOn.mono Set.inter_subset_right).isOpen_inter_preimage h1 hU2o
    exact hphi1_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h3Tube hV1o rZ1 rTh1) hT_open
  have hpt1_0_S1 : pt1_0 ∈ h3Tube V1 rZ1 rTh1 ∩
      phi1 ⁻¹' (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2 ∩ ΦInv_op ⁻¹' U2) := by
    refine ⟨hpt1_0_T, ⟨hphi1_maps hpt1_0_T, hphi1_0_tube⟩, ?_⟩
    change ΦInv_op (phi1 pt1_0) ∈ U2
    have hu0 : h.unit i j y0 ≠ 0 := (hunit_c i y0 j hy0_V hcoord_fwd0.1).1
    have hsc : ΦInv_op (phi1 pt1_0) =
        f1ContactToPhase y0' ((h.unit i j y0)⁻¹ * t1_0) := by
      rw [hphi1_0_eq]
      dsimp only [ΦInv_op, f1ContactSymplect]
      rw [h4c2_f1PhaseToContact_contactToPhase y0 ht1_0, hcoord_fwd0.2]
      dsimp only [c_c]; rw [hcoord_inv0.2, inv_inv]; rfl
    rw [hsc]
    have h2 := hU2c _ (hphi2_maps hpt2_0_T) ((h.unit i j y0)⁻¹ * t1_0 * t2_0⁻¹)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hu0) ht1_0) (inv_ne_zero ht2_0))
    rw [hphi2_0_eq, h4c2_f1ContactToPhase_smul] at h2
    have hm : (h.unit i j y0)⁻¹ * t1_0 * t2_0⁻¹ * t2_0 = (h.unit i j y0)⁻¹ * t1_0 := by field_simp [ht2_0]
    rwa [hm] at h2
  obtain ⟨r_s0, hr_s0, hr_s0_sub⟩ := Metric.isOpen_iff.mp hS1_open pt1_0 hpt1_0_S1
  obtain ⟨r_v1, hr_v1, hr_v1_sub⟩ := Metric.isOpen_iff.mp hV1o (![q0.1, q0.2] : H3ModQ) hq0V1
  let r_sa : ℝ := min (min r_s0 r_v1) (min rZ1 rTh1)
  have hr_sa : 0 < r_sa := by positivity
  have hTsa_sub : h3Tube (Metric.ball (![q0.1, q0.2] : H3ModQ) r_sa) r_sa r_sa ⊆
      h3Tube V1 rZ1 rTh1 ∩ phi1 ⁻¹' (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2 ∩ ΦInv_op ⁻¹' U2) := by
    intro q hq
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt1_0 < r_s0 := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_s0]
        intro k; fin_cases k
        · simpa [pt1_0] using hq.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 0).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt1_0] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 1).trans_lt
            (by simpa [Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt1_0] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      · rw [dist_eq_norm, pi_norm_lt_iff hr_s0]
        intro k; fin_cases k
        · simp [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_s0]
        · simpa [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · simpa [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h1 := hr_s0_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hphi1_hom _ h1.1 (q.2 0) hq.1
    rw [hEq] at hhom
    refine ⟨⟨hq.1, hr_v1_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq.2.1),
      hq.2.2.1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hq.2.2.2.1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
      hq.2.2.2.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩, ?_⟩
    change (phi1 q ∈ U1 ∧ phi1 q ∈ h2ConicTube (p9ToH2Pt y0) r_b2) ∧ ΦInv_op (phi1 q) ∈ U2
    rw [hhom]
    refine ⟨⟨hU1c _ h1.2.1.1 (q.2 0) hq.1, h4c2_isConic_h2ConicTube _ _ _ h1.2.1.2 (q.2 0) hq.1⟩, ?_⟩
    dsimp only [ΦInv_op]
    rw [h4c2_f1ContactSymplect_smul _ _ _ hq.1]
    exact hU2c _ h1.2.2 (q.2 0) hq.1
  -- Open neighborhood of pt2_0 mapped into h2ConicTube y0' r_b1 and via Φ_comp into T_sa
  let T_sa : Set F1PhasePt := h3Tube (Metric.ball (![q0.1, q0.2] : H3ModQ) r_sa) r_sa r_sa
  have hTsa_o : IsOpen T_sa := h4c2_isOpen_h3Tube Metric.isOpen_ball r_sa r_sa
  have hTsa_c : f1IsConic T_sa := h4c2_isConic_h3Tube _ r_sa r_sa
  let U_sa : Set F1PhasePt := U1 ∩ phi1Inv ⁻¹' T_sa
  have hUsa_o : IsOpen U_sa := hphi1Inv_an.continuousOn.isOpen_inter_preimage hU1o hTsa_o
  have hUsa_c : f1IsConic U_sa := fun z ⟨h1, h2⟩ c hc =>
    ⟨hU1c z h1 c hc, by change phi1Inv (z.1, c • z.2) ∈ T_sa; rw [hphi1Inv_hom z h1 c hc]; exact hTsa_c _ h2 c hc⟩
  have hS2_open : IsOpen (h3Tube V2 rZ2 rTh2 ∩
      phi2 ⁻¹' (h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' U_sa)) := by
    have h1 : IsOpen (h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' U_sa) :=
      hΦ_op_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h2ConicTube _ _) hUsa_o
    exact hphi2_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h3Tube hV2o rZ2 rTh2) h1
  have hpt2_0_S2 : pt2_0 ∈ h3Tube V2 rZ2 rTh2 ∩
      phi2 ⁻¹' (h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' U_sa) := by
    refine ⟨hpt2_0_T, hphi2_0_tube, hΦ_comp_0, ?_⟩
    change phi1Inv (opCompPhaseMap O1 h i j (phi2 pt2_0)) ∈ T_sa
    have hu0 : h.unit i j y0 ≠ 0 := (hunit_c i y0 j hy0_V hcoord_fwd0.1).1
    have hEq : opCompPhaseMap O1 h i j (phi2 pt2_0) =
        ((phi1 pt1_0).1, (h.unit i j y0 * t2_0 * t1_0⁻¹) • (phi1 pt1_0).2) := by
      rw [hphi2_0_eq, hphi1_0_eq, opCompPhaseMap, h4c2_f1PhaseToContact_contactToPhase y0' ht2_0,
        h4c2_f1ContactToPhase_smul]
      change f1ContactToPhase (Φ_c y0') (h.unit i j (Φ_c y0') * t2_0) = _
      rw [hcoord_inv0.2]
      have hm : h.unit i j y0 * t2_0 * t1_0⁻¹ * t1_0 = h.unit i j y0 * t2_0 := by field_simp [ht1_0]
      rw [hm]
    rw [hEq, hphi1Inv_hom _ (hphi1_maps hpt1_0_T) _ (mul_ne_zero (mul_ne_zero hu0 ht2_0) (inv_ne_zero ht1_0)),
      hphi1_l _ hpt1_0_T]
    exact hTsa_c pt1_0
      ⟨one_ne_zero, Metric.mem_ball_self hr_sa, by simp [pt1_0, hr_sa], by simp [pt1_0, hr_sa], by simp [pt1_0, hr_sa]⟩
      _ (mul_ne_zero (mul_ne_zero hu0 ht2_0) (inv_ne_zero ht1_0))
  obtain ⟨r_t0, hr_t0, hr_t0_sub⟩ := Metric.isOpen_iff.mp hS2_open pt2_0 hpt2_0_S2
  obtain ⟨r_v2, hr_v2, hr_v2_sub⟩ := Metric.isOpen_iff.mp hV2o (![q0'.1, q0'.2] : H3ModQ) hq0'V2
  -- Sequential sky patch lemma to ensure Φ_comp maps Λ_0 into Λ_0 near q0'
  obtain ⟨δ_sky, hδ_sky, hδ_sky_prop⟩ := h4c2_sky_seq_patch_near O1 0 i hAt1 hSky1.1 hSky1.2.1 hHol1 hIn1_0 hr_sa
  let gQ2 : ℂ × ℂ → P9Pt := fun q' => f1PhaseToContact (phi2 (![0, q'.1, q'.2], ![1, 0, 0]))
  have hQ2_v2_ev : ∀ᶠ q' in 𝓝 q0', (![q'.1, q'.2] : H3ModQ) ∈ V2 := by
    have hc : Continuous (fun q' : ℂ × ℂ => (![q'.1, q'.2] : H3ModQ)) :=
      continuous_pi fun k => by fin_cases k <;> [exact continuous_fst; exact continuous_snd]
    exact hc.continuousAt.eventually (hV2o.mem_nhds hq0'V2)
  have hQ2_eq_ev : ∀ᶠ q' in 𝓝 q0',
      AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 q') j ∧
      atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j = gQ2 q' := by
    filter_upwards [hQ2_v2_ev] with q' hq'
    have hIn : AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 q') j :=
      ((hStd2.2.1 j q' 1).mp (hV2_dom ![q'.1, q'.2] hq' 1 one_ne_zero)).2
    have hT : ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube V2 rZ2 rTh2 ∩ h3Lambda0Set :=
      ⟨⟨one_ne_zero, by simpa [h3BaseQ] using hq', by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩,
        ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    obtain ⟨t', ht', heq⟩ := hphi2_lam ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt) hT
    refine ⟨hIn, ?_⟩
    change atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j = f1PhaseToContact (phi2 (![0, q'.1, q'.2], ![1, 0, 0]))
    have heq' : phi2 (![0, q'.1, q'.2], ![1, 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j) t' := heq
    rw [heq', h4c2_f1PhaseToContact_contactToPhase _ ht']
  have hgQ2_cont : ContinuousAt gQ2 q0' := by
    have hpt_c : Continuous (fun q' : ℂ × ℂ => ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt)) :=
      Continuous.prodMk
        (continuous_pi fun k => by fin_cases k <;> [exact continuous_const; exact continuous_fst; exact continuous_snd])
        continuous_const
    have hphi_c : ContinuousAt phi2 ((fun q' : ℂ × ℂ => ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt)) q0') :=
      (hphi2_an pt2_0 hpt2_0_T).continuousAt
    have hp2c_c : ContinuousAt f1PhaseToContact (phi2 pt2_0) :=
      h4c2_continuousOn_f1PhaseToContact.continuousAt
        (h4c2_isOpen_f1ConicSector.mem_nhds ((hUOp2o j).2.2 (hU2_sub (hphi2_maps hpt2_0_T))))
    exact ContinuousAt.comp (g := f1PhaseToContact)
      (f := phi2 ∘ fun q' : ℂ × ℂ => ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt))
      hp2c_c (ContinuousAt.comp (g := phi2)
        (f := fun q' : ℂ × ℂ => ((![0, q'.1, q'.2], ![1, 0, 0]) : F1PhasePt))
        hphi_c (hpt_c.continuousAt (x := q0')))
  have hQ2_cont_y : ContinuousAt (fun q' : ℂ × ℂ => atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j) q0' :=
    hgQ2_cont.congr (hQ2_eq_ev.mono fun _ h => h.2.symm)
  have hQ2_cont : ContinuousAt (fun q' : ℂ × ℂ => Φ_c (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j)) q0' :=
    (hΦc_an y0' (Metric.mem_ball_self hr_op0)).continuousAt.comp
      (f := fun q' : ℂ × ℂ => atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j) hQ2_cont_y
  have hnear_all : ∀ᶠ q' in 𝓝 q0',
      AtlasInChart O2.OY (O2.Q x2 τ.1 τ.2 q') j ∧
      atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j ∈ Metric.ball y0' r_b1 ∧
      Φ_c (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q') j) ∈ Metric.ball y0 δ_sky ∧
      (∃ ab1 ab2 z, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 ab1 ab2 z) (O2.Q x2 τ.1 τ.2 q')) := by
    have h1 := hQ2_eq_ev.mono fun _ h => h.1
    have h2 := hQ2_cont_y.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_b1))
    have h3 := hQ2_cont.eventually (by
      change ∀ᶠ y : P9Pt in 𝓝 (Φ_c y0'), y ∈ Metric.ball y0 δ_sky
      rw [hcoord_inv0.2]
      exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_sky))
    filter_upwards [h1, h2, h3, hnear] with q' hq1 hq2 hq3 hq4
    exact ⟨hq1, hq2, hq3, hq4⟩
  obtain ⟨r_sky, hr_sky, hr_sky_sub⟩ := Metric.mem_nhds_iff.mp hnear_all
  let r_ta : ℝ := min (min r_t0 r_v2) (min (min rZ2 rTh2) r_sky)
  have hr_ta : 0 < r_ta := by positivity
  let V_ta : Set H3ModQ := Metric.ball (![q0'.1, q0'.2] : H3ModQ) r_ta
  let T_ta : Set F1PhasePt := h3Tube V_ta r_ta r_ta
  have hTta_sub : T_ta ⊆ h3Tube V2 rZ2 rTh2 ∩
      phi2 ⁻¹' (h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' U_sa) := by
    intro q hq
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt2_0 < r_t0 := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_t0]
        intro k; fin_cases k
        · simpa [pt2_0] using hq.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 0).trans_lt
            (by simpa [V_ta, Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 1).trans_lt
            (by simpa [V_ta, Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      · rw [dist_eq_norm, pi_norm_lt_iff hr_t0]
        intro k; fin_cases k
        · simp [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_t0]
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
            hq.2.2.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have h1 := hr_t0_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hphi2_hom _ h1.1 (q.2 0) hq.1
    rw [hEq] at hhom
    refine ⟨⟨hq.1, hr_v2_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq.2.1),
      hq.2.2.1.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hq.2.2.2.1.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      hq.2.2.2.2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩, ?_⟩
    change phi2 q ∈ h2ConicTube (p9ToH2Pt y0') r_b1 ∧ opCompPhaseMap O1 h i j (phi2 q) ∈ U_sa
    rw [hhom]
    have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
      refine ⟨hz.1, ?_⟩
      have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
      rw [← h2, h4c2_norm_p9ToH2]
      simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
    refine ⟨h4c2_isConic_h2ConicTube _ _ _ h1.2.1 (q.2 0) hq.1, ?_⟩
    rw [hgood_hom _ (hTube_t_sub (hsub0 h1.2.1)).2 (q.2 0) hq.1]
    exact hUsa_c _ h1.2.2 (q.2 0) hq.1
  -- Analyticity and mutual inverse of Φ_comp, ΦInv_comp on T_ta and T_sa
  have hΦ_comp_an : AnalyticOnNhd ℂ Φ_comp T_ta := fun q hq => by
    have h1 := hTta_sub hq
    exact (hphi1Inv_an _ h1.2.2.1).comp (f := opCompPhaseMap O1 h i j ∘ phi2)
      ((hΦ_op_an _ h1.2.1).comp (f := phi2) (hphi2_an q h1.1))
  have hΦInv_comp_an : AnalyticOnNhd ℂ ΦInv_comp T_sa := fun q hq => by
    have h1 := hTsa_sub hq
    exact (hphi2Inv_an _ h1.2.2).comp (f := ΦInv_op ∘ phi1)
      ((hΦInv_op_an _ h1.2.1.2).comp (f := phi1) (hphi1_an q h1.1))
  have hΦ_comp_maps : Set.MapsTo Φ_comp T_ta T_sa := fun q hq => (hTta_sub hq).2.2.2
  have hΦ_comp_lr : ∀ q ∈ T_ta, ΦInv_comp (Φ_comp q) = q := fun q hq => by
    have h1 := hTta_sub hq
    dsimp only [ΦInv_comp, Φ_comp]
    rw [hphi1_r _ h1.2.2.1, hOp_lr _ h1.2.1, hphi2_l _ h1.1]
  have hΦ_comp_rl : ∀ z ∈ T_sa, Φ_comp (ΦInv_comp z) = z := fun z hz => by
    have h1 := hTsa_sub hz
    dsimp only [Φ_comp, ΦInv_comp]
    rw [hphi2_r _ h1.2.2, hOp_rl _ h1.2.1.2, hphi1_l _ h1.1]
  have hΦ_comp_hom : ∀ q ∈ T_ta, ∀ c : ℂ, c ≠ 0 →
      Φ_comp (q.1, c • q.2) = ((Φ_comp q).1, c • (Φ_comp q).2) := fun q hq c hc => by
    have h1 := hTta_sub hq
    have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
      refine ⟨hz.1, ?_⟩
      have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
      rw [← h2, h4c2_norm_p9ToH2]
      simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
    dsimp only [Φ_comp]
    rw [hphi2_hom q h1.1 c hc, hgood_hom _ (hTube_t_sub (hsub0 h1.2.1)).2 c hc,
      hphi1Inv_hom _ h1.2.2.1 c hc]
  -- 1-form preservation of Φ_comp on T_ta
  have hΦ_comp_1f : ∀ q ∈ T_ta, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (Φ_comp q).2 a * (fderiv ℂ Φ_comp q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a := by
    intro q hq v
    have h1 := hTta_sub hq
    have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
      refine ⟨hz.1, ?_⟩
      have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
      rw [← h2, h4c2_norm_p9ToH2]
      simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
    have hphi1Inv_1f : ∀ z ∈ U1, ∀ w : F1PhasePt,
        ∑ a : Fin 3, (phi1Inv z).2 a * (fderiv ℂ phi1Inv z w).1 a = ∑ a : Fin 3, z.2 a * w.1 a := by
      intro z hz w
      have hfd : fderiv ℂ phi1 (phi1Inv z) (fderiv ℂ phi1Inv z w) = w := by
        have hcomp : HasFDerivAt (phi1 ∘ phi1Inv)
            ((fderiv ℂ phi1 (phi1Inv z)).comp (fderiv ℂ phi1Inv z)) z :=
          (hphi1_an _ (hphi1Inv_maps hz)).differentiableAt.hasFDerivAt.comp z
            (hphi1Inv_an z hz).differentiableAt.hasFDerivAt
        have hid : HasFDerivAt (phi1 ∘ phi1Inv) (ContinuousLinearMap.id ℂ F1PhasePt) z :=
          (hasFDerivAt_id z).congr_of_eventuallyEq (by
            filter_upwards [hU1o.mem_nhds hz] with u hu; exact hphi1_r u hu)
        exact congrFun (congrArg DFunLike.coe (hcomp.unique hid)) w
      have h1f := hphi1_1f (phi1Inv z) (hphi1Inv_maps hz) (fderiv ℂ phi1Inv z w)
      rw [hphi1_r z hz, hfd] at h1f
      exact h1f.symm
    have hOp_1f : ∀ z ∈ h2ConicTube (p9ToH2Pt y0') r_b1, ∀ w : F1PhasePt,
        ∑ a : Fin 3, (opCompPhaseMap O1 h i j z).2 a * (fderiv ℂ (opCompPhaseMap O1 h i j) z w).1 a =
          ∑ a : Fin 3, z.2 a * w.1 a := by
      intro z hz w
      have hEq : opCompPhaseMap O1 h i j = f1ContactSymplect Φ_c c_c := funext fun u => by
        simp only [opCompPhaseMap, f1ContactSymplect, Φ_c, c_c, inv_inv]
      have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
        have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
          rw [← hL, map_sub, hL, hL]
        rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
      have hdiff := (hΦ_op_an z hz).differentiableAt
      rw [hEq] at hdiff ⊢
      exact h4c2_f1ContactSymplect_1form Metric.isOpen_ball
        (hΦc_an.mono fun u hu => (hr_a1_sub (hr_b1_sub hu).1).1)
        (fun u hu => (hr_a1_sub (hr_b1_sub hu).1).2.2)
        (fun u hu => hΦc_cont u (hr_a1_sub (hr_b1_sub hu).1).1) hz.1 hzb hdiff w
    have hfd_comp : fderiv ℂ Φ_comp q v =
        fderiv ℂ phi1Inv (opCompPhaseMap O1 h i j (phi2 q))
          (fderiv ℂ (opCompPhaseMap O1 h i j) (phi2 q) (fderiv ℂ phi2 q v)) := by
      have hc1 := ((hΦ_op_an _ h1.2.1).differentiableAt.hasFDerivAt).comp q
        (hphi2_an q h1.1).differentiableAt.hasFDerivAt
      have hc2 := ((hphi1Inv_an _ h1.2.2.1).differentiableAt.hasFDerivAt).comp q hc1
      have hEq : Φ_comp = phi1Inv ∘ opCompPhaseMap O1 h i j ∘ phi2 := rfl
      rw [hEq, hc2.fderiv]; rfl
    rw [hfd_comp]
    exact (hphi1Inv_1f _ h1.2.2.1 _).trans ((hOp_1f _ h1.2.1 _).trans (hphi2_1f q h1.1 v))
  -- Define χ and lam directly from Φ_comp on h3Lambda0Set
  let χ : H3ModQ → H3ModQ := fun q => h3BaseQ (Φ_comp (![0, q 0, q 1], ![1, 0, 0]))
  let lam : H3ModQ → ℂ := fun q => (Φ_comp (![0, q 0, q 1], ![1, 0, 0])).2 0
  have hinc_an : ∀ q : H3ModQ, AnalyticAt ℂ (fun w : H3ModQ => ((![0, w 0, w 1], ![1, 0, 0]) : F1PhasePt)) q := by
    intro q
    refine h4c2_analyticAt_prodMk ?_ analyticAt_const
    refine AnalyticAt.pi (f := fun (k : Fin 3) (w : H3ModQ) => (![0, w 0, w 1] : F1Coord) k) (fun k => ?_)
    fin_cases k
    · change AnalyticAt ℂ (fun _ : H3ModQ => (0 : ℂ)) q; exact analyticAt_const
    · change AnalyticAt ℂ (fun w : H3ModQ => w 0) q; exact h4c2_an_q2 0 q
    · change AnalyticAt ℂ (fun w : H3ModQ => w 1) q; exact h4c2_an_q2 1 q
  have hbase_clm : ∃ L_b : F1PhasePt →L[ℂ] H3ModQ, ∀ pt : F1PhasePt, L_b pt = h3BaseQ pt := by
    refine ⟨LinearMap.toContinuousLinearMap
      { toFun := h3BaseQ
        map_add' := fun u v => funext fun k => by fin_cases k <;> rfl
        map_smul' := fun c u => funext fun k => by fin_cases k <;> rfl }, fun _ => rfl⟩
  obtain ⟨L_b, hL_b⟩ := hbase_clm
  have hinc_Tta : ∀ q ∈ V_ta, ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ T_ta := fun q hq => by
    have hq_eq : (![q 0, q 1] : H3ModQ) = q := funext fun k => by fin_cases k <;> rfl
    exact ⟨one_ne_zero, by change (![q 0, q 1] : H3ModQ) ∈ V_ta; rwa [hq_eq],
      by simp [hr_ta], by simp [hr_ta], by simp [hr_ta]⟩
  have hχ_an : AnalyticOnNhd ℂ χ V_ta := fun q hq => by
    have hcomp_q : AnalyticAt ℂ (fun w : H3ModQ => Φ_comp (![0, w 0, w 1], ![1, 0, 0])) q :=
      AnalyticAt.comp (g := Φ_comp) (f := fun w : H3ModQ => ((![0, w 0, w 1], ![1, 0, 0]) : F1PhasePt))
        (hΦ_comp_an _ (hinc_Tta q hq)) (hinc_an q)
    have hEq : χ = fun w => L_b (Φ_comp (![0, w 0, w 1], ![1, 0, 0])) := funext fun w => (hL_b _).symm
    rw [hEq]
    exact AnalyticAt.comp (g := L_b) (f := fun w : H3ModQ => Φ_comp (![0, w 0, w 1], ![1, 0, 0]))
      (L_b.analyticAt _) hcomp_q
  have hlam_an : AnalyticOnNhd ℂ lam V_ta := fun q hq => by
    have hcomp_q : AnalyticAt ℂ (fun w : H3ModQ => Φ_comp (![0, w 0, w 1], ![1, 0, 0])) q :=
      AnalyticAt.comp (g := Φ_comp) (f := fun w : H3ModQ => ((![0, w 0, w 1], ![1, 0, 0]) : F1PhasePt))
        (hΦ_comp_an _ (hinc_Tta q hq)) (hinc_an q)
    exact AnalyticAt.comp
      (g := (ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
      (f := fun w : H3ModQ => Φ_comp (![0, w 0, w 1], ![1, 0, 0]))
      (((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _) hcomp_q
  -- Exact sky-matching and Λ_0-preservation on V_ta
  have hVta_sky : ∀ q ∈ V_ta,
      let q2' : ℂ × ℂ := (q 0, q 1)
      let q2 : ℂ × ℂ := (χ q 0, χ q 1)
      lam q ≠ 0 ∧ χ q ∈ Metric.ball (![q0.1, q0.2] : H3ModQ) r_sa ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f (O1.Q 0 σ.1 σ.2 q2) (O2.Q x2 τ.1 τ.2 q2') ∧
      (q2', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j ∧
      (q2, (1 : ℂ)) ∈ opCompModDsrcV2 O1 O2 h i j ∧
      (∀ t : ℂ, t ≠ 0 →
        Φ_comp (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0])) := by
    intro q hq
    have hq_sky : (q 0, q 1) ∈ Metric.ball q0' r_sky := by
      have h1 : ‖q - ![q0'.1, q0'.2]‖ < r_ta := by simpa [V_ta, Metric.mem_ball, dist_eq_norm] using hq
      have h2 := h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [dist_eq_norm]
      exact ⟨(norm_le_pi_norm (q - ![q0'.1, q0'.2]) 0).trans_lt h2,
        (norm_le_pi_norm (q - ![q0'.1, q0'.2]) 1).trans_lt h2⟩
    obtain ⟨hIn2_q, hy'_b1, hy_dsky, ab1, ab2, z, hm_q⟩ := hr_sky_sub hq_sky
    let y' := atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 (q 0, q 1)) j
    let y := Φ_c y'
    have hq'_tube : f1ContactToPhase y' 1 ∈ h2ConicTube (p9ToH2Pt y0') r_op0 := by
      refine ⟨one_ne_zero, ?_⟩
      rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]
      have h2 : p9ToH2Pt (y' - y0') = p9ToH2Pt y' - p9ToH2Pt y0' := by rw [← hL, map_sub, hL, hL]
      rw [← h2, h4c2_norm_p9ToH2]
      simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hy'_b1).1).1
    have hq'_good' := (hTube_t_sub hq'_tube).2
    have hy'_Vtgt : y' ∈ h.Vtgt j := by
      simpa only [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] using hq'_good'.1.2.1
    have hIn1_inv : AtlasInChart O1.OY (h.fInv (j, y')) i := by
      simpa only [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] using hq'_good'.1.2.2.1
    have hy_Vsrc : y ∈ h.Vsrc i := by
      simpa only [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] using hq'_good'.2
    have hInv_maps := (hbij _ _).mp hm_q
    have hsame_inv : AtlasSame O1.OY O1.phiY (h.fInv (j, y')) (O1.Q 0 ab1 ab2 z) := by
      rcases hInv_maps with ⟨p0, hp0s, hp0V, hfp0⟩
      have hsame2 : AtlasSame O2.OY O2.phiY (O2.Q x2 τ.1 τ.2 (q 0, q 1)) (j, y') := ⟨hIn2_q, rfl⟩
      have hs1 := h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hsame2) hp0s
      exact h4c2_atlasSame_trans hAt1 (hfInv.1 _ _ hy'_Vtgt hp0V hs1) hfp0
    have hsame_y : AtlasSame O1.OY O1.phiY (O1.Q 0 ab1 ab2 z) (i, y) :=
      h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hsame_inv) ⟨hIn1_inv, rfl⟩
    obtain ⟨q1, hq1_dist, hq1_p1p1⟩ := hδ_sky_prop ab1 ab2 z y hy_dsky hsame_y
    have hsame_q1 : AtlasSame O1.OY O1.phiY (O1.Q 0 σ.1 σ.2 q1) (i, y) :=
      h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 (hSky1.1 ab1 ab2 z σ.1 σ.2 q1 hq1_p1p1)) hsame_y
    have hIn1_q1 : AtlasInChart O1.OY (O1.Q 0 σ.1 σ.2 q1) i := hsame_q1.1
    have hy_eq_q1 : atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q1) i = y := hsame_q1.2
    have hm_q1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 σ.1 σ.2 q1) (O2.Q x2 τ.1 τ.2 (q 0, q 1)) := by
      rcases hm_q with ⟨p0, hp0s, hp0V, hfp0⟩
      exact ⟨p0, h4c2_atlasSame_trans hAt1
        (h4c2_atlasSame_symm hAt1 (hSky1.1 ab1 ab2 z σ.1 σ.2 q1 hq1_p1p1)) hp0s, hp0V, hfp0⟩
    have hq1_Vsa : (![q1.1, q1.2] : H3ModQ) ∈ Metric.ball (![q0.1, q0.2] : H3ModQ) r_sa := by
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr_sa]
      rw [Prod.dist_eq, max_lt_iff] at hq1_dist
      intro k; fin_cases k
      · change ‖q1.1 - q0.1‖ < r_sa; simpa only [dist_eq_norm] using hq1_dist.1
      · change ‖q1.2 - q0.2‖ < r_sa; simpa only [dist_eq_norm] using hq1_dist.2
    -- Compute Φ_comp (![0, q 0, q 1], ![1, 0, 0]) via hphi2_lam and hphi1_lam
    have hpt_Tta := hinc_Tta q hq
    have hpt_T2 := (hTta_sub hpt_Tta).1
    obtain ⟨t2, ht2, hphi2_q⟩ := hphi2_lam (![0, q 0, q 1], ![1, 0, 0]) ⟨hpt_T2, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hpt1_Tsa : ((![0, q1.1, q1.2], ![1, 0, 0]) : F1PhasePt) ∈ T_sa :=
      ⟨one_ne_zero, hq1_Vsa, by simp [hr_sa], by simp [hr_sa], by simp [hr_sa]⟩
    obtain ⟨t1, ht1, hphi1_q1⟩ := hphi1_lam (![0, q1.1, q1.2], ![1, 0, 0])
      ⟨(hTsa_sub hpt1_Tsa).1, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hu_ne : h.unit i j y ≠ 0 := by
      have hcc := (hr_a1_sub (hr_b1_sub hy'_b1).1).2.2
      exact fun h0 => hcc (by change (h.unit i j y)⁻¹ = 0; rw [h0, inv_zero])
    have hOp_eq_s : opCompPhaseMap O1 h i j (phi2 (![0, q 0, q 1], ![1, 0, 0])) =
        ((phi1 (![0, q1.1, q1.2], ![1, 0, 0])).1, (h.unit i j y * t2 * t1⁻¹) • (phi1 (![0, q1.1, q1.2], ![1, 0, 0])).2) := by
      rw [hphi2_q, hphi1_q1, opCompPhaseMap, h4c2_f1PhaseToContact_contactToPhase _ ht2,
        h4c2_f1ContactToPhase_smul]
      change f1ContactToPhase y (h.unit i j y * t2) =
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q1) i) (h.unit i j y * t2 * t1⁻¹ * t1)
      rw [hy_eq_q1]
      have hm : h.unit i j y * t2 * t1⁻¹ * t1 = h.unit i j y * t2 := by field_simp [ht1]
      rw [hm]
    have hΦ_val : Φ_comp (![0, q 0, q 1], ![1, 0, 0]) = (![0, q1.1, q1.2], ![h.unit i j y * t2 * t1⁻¹, 0, 0]) := by
      dsimp only [Φ_comp]
      rw [hOp_eq_s, hphi1Inv_hom _ (hphi1_maps (hTsa_sub hpt1_Tsa).1) _
        (mul_ne_zero (mul_ne_zero hu_ne ht2) (inv_ne_zero ht1)), hphi1_l _ (hTsa_sub hpt1_Tsa).1]
      refine Prod.ext rfl (funext fun k => by fin_cases k <;> simp)
    have hχ_eq : χ q = ![q1.1, q1.2] := by
      dsimp only [χ]; rw [hΦ_val]; funext k; fin_cases k <;> rfl
    have hlam_eq : lam q = h.unit i j y * t2 * t1⁻¹ := by
      dsimp only [lam]; rw [hΦ_val]; rfl
    have hq2_eq : (χ q 0, χ q 1) = q1 := by rw [hχ_eq]; rfl
    have hq'_dtgt : ((q 0, q 1), (1 : ℂ)) ∈ opCompModDtgt O1 O2 h i j := by
      refine ⟨(hStd2.2.1 j (q 0, q 1) 1).mpr ⟨one_ne_zero, hIn2_q⟩, hIn2_q, ?_⟩
      have hmem_t : phi2 (![0, q 0, q 1], ![1, 0, 0]) ∈ opCompDgood O1 O2 h i j := by
        have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
          refine ⟨hz.1, ?_⟩
          have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
            rw [← hL, map_sub, hL, hL]
          have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
            rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
          rw [← h2, h4c2_norm_p9ToH2]
          simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
        exact (hTube_t_sub (hsub0 (hTta_sub hpt_Tta).2.1)).2
      have hsc := hgood_c _ hmem_t t2⁻¹ (inv_ne_zero ht2)
      rw [hphi2_q, h4c2_f1ContactToPhase_smul, inv_mul_cancel₀ ht2] at hsc
      exact hsc.1
    have hq1_dsrc : (q1, (1 : ℂ)) ∈ opCompModDsrc O1 O2 h i j := by
      have hfwd_q := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hIn1_q1 (by rwa [hy_eq_q1]) hIn2_q hm_q1
      refine ⟨(hStd1.2.1 i q1 1).mpr ⟨one_ne_zero, hIn1_q1⟩, hIn1_q1, by rwa [hy_eq_q1], hfwd_q.1, ?_⟩
      rw [hfwd_q.2, hy_eq_q1]
      have hsc := hgood_c _ ⟨hq'_dtgt.2.2, by
        rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]; exact hy_Vsrc⟩
        (h.unit i j y)⁻¹ (inv_ne_zero hu_ne)
      rw [h4c2_f1ContactToPhase_smul] at hsc; exact hsc.1
    refine ⟨by rw [hlam_eq]; exact mul_ne_zero (mul_ne_zero hu_ne ht2) (inv_ne_zero ht1),
      by rw [hχ_eq]; exact hq1_Vsa,
      by rw [hq2_eq]; exact hm_q1,
      ⟨hq'_dtgt, q1, hq1_dsrc, hm_q1⟩,
      by rw [hq2_eq]; exact ⟨hq1_dsrc, (q 0, q 1), hq'_dtgt, hm_q1⟩,
      fun t ht => ?_⟩
    have hhom := hΦ_comp_hom (![0, q 0, q 1], ![1, 0, 0]) hpt_Tta t ht
    have hsc1 : ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt).2 = ![1, 0, 0] := rfl
    have hLhs : ((![0, q 0, q 1], t • ![1, 0, 0]) : F1PhasePt) = (![0, q 0, q 1], ![t, 0, 0]) :=
      Prod.ext rfl (funext fun k => by fin_cases k <;> simp)
    rw [hLhs, hΦ_val] at hhom
    rw [hhom, hχ_eq, hlam_eq]
    refine Prod.ext (funext fun k => by fin_cases k <;> rfl) (funext fun k => by fin_cases k <;> simp [mul_comm])
  -- Invert χ locally at q0'v using injectivity of fderiv ℂ Φ_comp pt2_0
  have hχ_0 : χ ![q0'.1, q0'.2] = ![q0.1, q0.2] := by
    have h1 := (hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).2.2.1
    have hinv1 := (hbij _ _).mp h1
    have hinv0 := (hbij _ _).mp hmaps0
    rcases hinv1 with ⟨p1, hp1s, hp1V, hfp1⟩
    rcases hinv0 with ⟨p0, hp0s, hp0V, hfp0⟩
    have hs_t : AtlasSame O2.OY O2.phiY p1 p0 :=
      h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp1s) hp0s
    have hs_s : AtlasSame O1.OY O1.phiY
        (O1.Q 0 σ.1 σ.2 (χ ![q0'.1, q0'.2] 0, χ ![q0'.1, q0'.2] 1)) (O1.Q 0 σ.1 σ.2 q0) :=
      h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp1)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p1 p0 hp1V hp0V hs_t) hfp0)
    have hp := h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hs_s)
    have hq_eq : (χ ![q0'.1, q0'.2] 0, χ ![q0'.1, q0'.2] 1) = q0 := by
      simpa [p1p1Coord, p1FactorCoord] using hp.2.2
    funext k; fin_cases k
    · exact congrArg Prod.fst hq_eq
    · exact congrArg Prod.snd hq_eq
  have hdχ_inj : Function.Injective (fderiv ℂ χ ![q0'.1, q0'.2]) := by
    let g : H3ModQ × ℂ → F1PhasePt := fun qt => (![0, qt.1 0, qt.1 1], ![qt.2, 0, 0])
    have hg_clm : ∃ Lg : H3ModQ × ℂ →L[ℂ] F1PhasePt, ∀ qt, Lg qt = g qt :=
      ⟨LinearMap.toContinuousLinearMap
        { toFun := g
          map_add' := fun u v => Prod.ext (funext fun k => by fin_cases k <;> simp [g])
            (funext fun k => by fin_cases k <;> simp [g])
          map_smul' := fun c u => Prod.ext (funext fun k => by fin_cases k <;> simp [g])
            (funext fun k => by fin_cases k <;> simp [g]) }, fun _ => rfl⟩
    obtain ⟨Lg, hLg⟩ := hg_clm
    have hpt2_Tta : pt2_0 ∈ T_ta := by
      simpa only [pt2_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
        hinc_Tta ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)
    have hΦ_inj : Function.Injective (fderiv ℂ Φ_comp pt2_0) := by
      have h1 : HasFDerivAt (ΦInv_comp ∘ Φ_comp)
          ((fderiv ℂ ΦInv_comp (Φ_comp pt2_0)).comp (fderiv ℂ Φ_comp pt2_0)) pt2_0 :=
        (hΦInv_comp_an _ (hΦ_comp_maps hpt2_Tta)).differentiableAt.hasFDerivAt.comp
          pt2_0 (hΦ_comp_an pt2_0 hpt2_Tta).differentiableAt.hasFDerivAt
      have h2 : HasFDerivAt (ΦInv_comp ∘ Φ_comp) (ContinuousLinearMap.id ℂ F1PhasePt) pt2_0 :=
        (hasFDerivAt_id pt2_0).congr_of_eventuallyEq (by
          filter_upwards [(h4c2_isOpen_h3Tube Metric.isOpen_ball r_ta r_ta).mem_nhds hpt2_Tta] with u hu
          exact hΦ_comp_lr u hu)
      have hcomp := h1.unique h2
      intro v1 v2 hv
      have h3 := congrFun (congrArg DFunLike.coe hcomp) (v1 - v2)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub, hv, sub_self] at h3
      exact sub_eq_zero.mp h3.symm
    let p0 : H3ModQ × ℂ := (![q0'.1, q0'.2], 1)
    have hlam0_ne := (hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).1
    have hRHS_diff : HasFDerivAt (fun qt : H3ModQ × ℂ => g (χ qt.1, lam qt.1 * qt.2))
        (Lg.comp (ContinuousLinearMap.prod
          ((fderiv ℂ χ p0.1).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ))
          ((1 : ℂ) • ((fderiv ℂ lam p0.1).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ)) +
            lam p0.1 • (ContinuousLinearMap.snd ℂ H3ModQ ℂ)))) p0 := by
      have hχ_d := (hχ_an p0.1 (Metric.mem_ball_self hr_ta)).differentiableAt.hasFDerivAt.comp p0
        (ContinuousLinearMap.fst ℂ H3ModQ ℂ).hasFDerivAt
      have hlam_d := (hlam_an p0.1 (Metric.mem_ball_self hr_ta)).differentiableAt.hasFDerivAt.comp p0
        (ContinuousLinearMap.fst ℂ H3ModQ ℂ).hasFDerivAt
      have hmul_d : HasFDerivAt (fun qt : H3ModQ × ℂ => lam qt.1 * qt.2)
          (lam p0.1 • ContinuousLinearMap.snd ℂ H3ModQ ℂ +
            (1 : ℂ) • ((fderiv ℂ lam p0.1).comp (ContinuousLinearMap.fst ℂ H3ModQ ℂ))) p0 :=
        hlam_d.mul (ContinuousLinearMap.snd ℂ H3ModQ ℂ).hasFDerivAt
      rw [add_comm] at hmul_d
      have hEq : (fun qt : H3ModQ × ℂ => g (χ qt.1, lam qt.1 * qt.2)) =
          fun qt => Lg (χ qt.1, lam qt.1 * qt.2) := funext fun qt => (hLg _).symm
      rw [hEq]
      exact Lg.hasFDerivAt.comp p0 (hχ_d.prodMk hmul_d)
    have hLHS_diff : HasFDerivAt (fun qt : H3ModQ × ℂ => Φ_comp (g qt))
        ((fderiv ℂ Φ_comp pt2_0).comp Lg) p0 := by
      have hEq : (fun qt : H3ModQ × ℂ => Φ_comp (g qt)) = Φ_comp ∘ Lg := funext fun qt => by simp [hLg]
      have hLg_p0 : Lg p0 = pt2_0 := by
        rw [hLg]; exact Prod.ext (funext fun k => by fin_cases k <;> rfl) rfl
      rw [hEq, ← hLg_p0]
      exact (hΦ_comp_an (Lg p0) (by rw [hLg_p0]; exact hpt2_Tta)).differentiableAt.hasFDerivAt.comp
        p0 Lg.hasFDerivAt
    have hEv : (fun qt : H3ModQ × ℂ => Φ_comp (g qt)) =ᶠ[𝓝 p0]
        fun qt => g (χ qt.1, lam qt.1 * qt.2) := by
      filter_upwards [(Metric.isOpen_ball.prod isOpen_ne).mem_nhds
        ⟨Metric.mem_ball_self hr_ta, one_ne_zero⟩] with qt ⟨hqt1, hqt2⟩
      exact (hVta_sky qt.1 hqt1).2.2.2.2.2 qt.2 hqt2
    have hDerEq := (hLHS_diff.congr_of_eventuallyEq hEv.symm).unique hRHS_diff
    intro v1 v2 hv
    have hv0 : fderiv ℂ χ p0.1 (v1 - v2) = 0 := by rw [map_sub, hv, sub_self]
    let dt : ℂ := -(lam p0.1)⁻¹ * (fderiv ℂ lam p0.1 (v1 - v2))
    have h0 := congrFun (congrArg DFunLike.coe hDerEq) (v1 - v2, dt)
    have h0' : fderiv ℂ Φ_comp pt2_0 (Lg (v1 - v2, dt)) =
        Lg (fderiv ℂ χ p0.1 (v1 - v2), (1 : ℂ) * fderiv ℂ lam p0.1 (v1 - v2) + lam p0.1 * dt) := h0
    rw [one_mul, hv0] at h0'
    have hdt0 : fderiv ℂ lam p0.1 (v1 - v2) + lam p0.1 * dt = 0 := by
      dsimp only [dt, p0]; field_simp [hlam0_ne]; ring
    rw [hdt0, show ((0 : H3ModQ), (0 : ℂ)) = 0 from rfl, map_zero] at h0'
    have hLg0 : Lg (v1 - v2, dt) = 0 := hΦ_inj (h0'.trans (map_zero _).symm)
    rw [hLg] at hLg0
    have hfst := congrArg Prod.fst hLg0
    have hv_sub : v1 - v2 = 0 := funext fun k => by
      fin_cases k
      · exact congrFun hfst 1
      · exact congrFun hfst 2
    exact sub_eq_zero.mp hv_sub
  -- Construct local analytic inverse χInv and analytic square root J of det Dχ
  let Lχ := fderiv ℂ χ ![q0'.1, q0'.2]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Lχ.toLinearMap) rfl).mp hdχ_inj
  let eχ : H3ModQ ≃L[ℂ] H3ModQ :=
    (LinearEquiv.ofBijective Lχ.toLinearMap ⟨hdχ_inj, hsurj⟩).toContinuousLinearEquiv
  have heχ_eq : (eχ : H3ModQ →L[ℂ] H3ModQ) = Lχ :=
    ContinuousLinearMap.ext fun v =>
      congrFun (LinearEquiv.coe_toContinuousLinearEquiv'
        (LinearEquiv.ofBijective Lχ.toLinearMap ⟨hdχ_inj, hsurj⟩)) v
  have hstrict : HasStrictFDerivAt χ (eχ : H3ModQ →L[ℂ] H3ModQ) ![q0'.1, q0'.2] := by
    rw [heχ_eq]; exact (hχ_an _ (Metric.mem_ball_self hr_ta)).hasStrictFDerivAt
  let chart := hstrict.toOpenPartialHomeomorph (f' := eχ) χ
  have hsrc0 : (![q0'.1, q0'.2] : H3ModQ) ∈ chart.source := hstrict.mem_toOpenPartialHomeomorph_source (f' := eχ)
  have htgt0 : (![q0.1, q0.2] : H3ModQ) ∈ chart.target := by rw [← hχ_0]; exact chart.map_source hsrc0
  have hχInv_an0 : AnalyticAt ℂ chart.symm ![q0.1, q0.2] := by
    rw [← hχ_0]; exact chart.analyticAt_symm' (i := eχ) hsrc0 (hχ_an _ (Metric.mem_ball_self hr_ta)) heχ_eq.symm
  -- Jacobian determinant det_χ
  let det_χ : H3ModQ → ℂ := fun q =>
    fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
    fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0]
  have hdet_an : AnalyticOnNhd ℂ det_χ V_ta := by
    have hχ0_an : AnalyticOnNhd ℂ (fun w => χ w 0) V_ta := fun q hq =>
      ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (f := χ) (hχ_an q hq)
    have hχ1_an : AnalyticOnNhd ℂ (fun w => χ w 1) V_ta := fun q hq =>
      ((ContinuousLinearMap.proj (R := ℂ) (1 : Fin 2) : (Fin 2 → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (f := χ) (hχ_an q hq)
    have hd_ev : ∀ (f : H3ModQ → ℂ) (v : H3ModQ), AnalyticOnNhd ℂ f V_ta →
        AnalyticOnNhd ℂ (fun q => fderiv ℂ f q v) V_ta := fun f v hf q hq =>
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (f := fderiv ℂ f) (hf.fderiv q hq)
    exact ((hd_ev _ ![1, 0] hχ0_an).mul (hd_ev _ ![0, 1] hχ1_an)).sub
      ((hd_ev _ ![0, 1] hχ0_an).mul (hd_ev _ ![1, 0] hχ1_an))
  have hdet0_ne : det_χ ![q0'.1, q0'.2] ≠ 0 := by
    have hcomp_fd : ∀ (k : Fin 2) (v : H3ModQ),
        fderiv ℂ (fun w => χ w k) ![q0'.1, q0'.2] v = Lχ v k := fun k v => by
      have h1 := ((ContinuousLinearMap.proj (R := ℂ) k : (Fin 2 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp
        ![q0'.1, q0'.2] (hχ_an _ (Metric.mem_ball_self hr_ta)).differentiableAt.hasFDerivAt).fderiv
      exact congrFun (congrArg DFunLike.coe h1) v
    let a := Lχ ![1, 0] 0; let b := Lχ ![0, 1] 0
    let c := Lχ ![1, 0] 1; let d := Lχ ![0, 1] 1
    have hdeq : det_χ ![q0'.1, q0'.2] = a * d - b * c := by
      simp only [det_χ, hcomp_fd, a, b, c, d]
    rw [hdeq]; intro h0
    have hlin : ∀ u : H3ModQ, Lχ u = u 0 • Lχ ![1, 0] + u 1 • Lχ ![0, 1] := fun u => by
      have hu : u = u 0 • (![1, 0] : H3ModQ) + u 1 • (![0, 1] : H3ModQ) :=
        funext fun k => by fin_cases k <;> simp
      conv_lhs => rw [hu]
      rw [map_add, map_smul, map_smul]
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · have hL10 : Lχ ![1, 0] = 0 := funext fun k => by fin_cases k <;> assumption
        have := hdχ_inj (hL10.trans (map_zero Lχ).symm)
        exact one_ne_zero (congrFun this 0)
      · have hLv : Lχ ![-d, c] = 0 := by
          rw [hlin ![-d, c]]; funext k; fin_cases k
          · change -d * a + c * b = 0; linear_combination -h0
          · change -d * c + c * d = 0; ring
        have := hdχ_inj (hLv.trans (map_zero Lχ).symm)
        exact hc (congrFun this 1)
    · have hLv : Lχ ![-b, a] = 0 := by
        rw [hlin ![-b, a]]; funext k; fin_cases k
        · change -b * a + a * b = 0; ring
        · change -b * c + a * d = 0; linear_combination h0
      have := hdχ_inj (hLv.trans (map_zero Lχ).symm)
      exact ha (congrFun this 1)
  let s0 : ℂ := Complex.exp (Complex.log (det_χ ![q0'.1, q0'.2]) / 2)
  have hs0_sq : s0 ^ 2 = det_χ ![q0'.1, q0'.2] := by
    dsimp only [s0]; rw [← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log (det_χ ![q0'.1, q0'.2]) / 2) = Complex.log (det_χ ![q0'.1, q0'.2]) := by
      push_cast; ring
    rw [h2, Complex.exp_log hdet0_ne]
  have hs0_ne : s0 ≠ 0 := Complex.exp_ne_zero _
  let J : H3ModQ → ℂ := fun q => s0 * AnalyticSquareRoot.branch ((det_χ ![q0'.1, q0'.2])⁻¹ * det_χ q)
  have hJ_ev : ∀ᶠ q in 𝓝 (![q0'.1, q0'.2] : H3ModQ),
      (det_χ ![q0'.1, q0'.2])⁻¹ * det_χ q ∈ AnalyticSquareRoot.domain :=
    (((hdet_an _ (Metric.mem_ball_self hr_ta)).continuousAt.const_mul _).eventually (by
      change ∀ᶠ y in 𝓝 ((det_χ ![q0'.1, q0'.2])⁻¹ * det_χ ![q0'.1, q0'.2]), y ∈ AnalyticSquareRoot.domain
      rw [inv_mul_cancel₀ hdet0_ne]
      exact AnalyticSquareRoot.isOpen_domain.mem_nhds AnalyticSquareRoot.one_mem_domain))
  -- Choose final nested radii r_s and r_t
  have hEv_s : ∀ᶠ q in 𝓝 (![q0.1, q0.2] : H3ModQ),
      q ∈ Metric.ball ![q0.1, q0.2] r_sa ∧ q ∈ chart.target ∧
      AnalyticAt ℂ chart.symm q ∧ chart.symm q ∈ Metric.ball ![q0'.1, q0'.2] r_ta :=
    (show ∀ᶠ q in 𝓝 (![q0.1, q0.2] : H3ModQ), q ∈ Metric.ball ![q0.1, q0.2] r_sa from
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_sa)).and
      ((show ∀ᶠ q in 𝓝 (![q0.1, q0.2] : H3ModQ), q ∈ chart.target from
        chart.open_target.mem_nhds htgt0).and
        (hχInv_an0.eventually_analyticAt.and
          (hχInv_an0.continuousAt.eventually (by
            have h1 : chart.symm ![q0.1, q0.2] = ![q0'.1, q0'.2] := by
              rw [← hχ_0]; exact chart.left_inv hsrc0
            rw [h1]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_ta)))))
  obtain ⟨r_s, hr_s, hr_s_sub⟩ := Metric.mem_nhds_iff.mp hEv_s
  have hEv_t : ∀ᶠ q in 𝓝 (![q0'.1, q0'.2] : H3ModQ),
      q ∈ Metric.ball ![q0'.1, q0'.2] r_ta ∧ q ∈ chart.source ∧
      (det_χ ![q0'.1, q0'.2])⁻¹ * det_χ q ∈ AnalyticSquareRoot.domain ∧
      χ q ∈ Metric.ball ![q0.1, q0.2] r_s :=
    (show ∀ᶠ q in 𝓝 (![q0'.1, q0'.2] : H3ModQ), q ∈ Metric.ball ![q0'.1, q0'.2] r_ta from
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_ta)).and
      ((show ∀ᶠ q in 𝓝 (![q0'.1, q0'.2] : H3ModQ), q ∈ chart.source from
        chart.open_source.mem_nhds hsrc0).and
        (hJ_ev.and ((hχ_an _ (Metric.mem_ball_self hr_ta)).continuousAt.eventually
          (by rw [hχ_0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_s)))))
  obtain ⟨r_t, hr_t, hr_t_sub⟩ := Metric.mem_nhds_iff.mp hEv_t
  -- Also ensure Φ_comp(h3Tube V_t rZ_t rTh_t) ⊆ h3Tube V_s r_s r_s and ΦInv_op maps U_s_loc into U_t_loc!
  let V_s : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_s
  let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
  have hVs_sub_sa : V_s ⊆ Metric.ball ![q0.1, q0.2] r_sa := fun q hq => (hr_s_sub hq).1
  have hVt_sub_ta : V_t ⊆ V_ta := fun q hq => (hr_t_sub hq).1
  have hn10 : ‖(![1, 0] : H3ModQ)‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro k; fin_cases k <;> simp
    · simpa using norm_le_pi_norm (![1, 0] : H3ModQ) 0
  have hr_s_le : r_s ≤ r_sa := by
    by_contra hlt; push Not at hlt
    have hmem : (![q0.1, q0.2] : H3ModQ) + (r_sa : ℂ) • (![1, 0] : H3ModQ) ∈ V_s := by
      simp only [V_s, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr_sa.le]
      rw [hn10, mul_one]; exact hlt
    have h2 := hVs_sub_sa hmem
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr_sa.le] at h2
    rw [hn10, mul_one] at h2; exact lt_irrefl _ h2
  have hr_t_le : r_t ≤ r_ta := by
    by_contra hlt; push Not at hlt
    have hmem : (![q0'.1, q0'.2] : H3ModQ) + (r_ta : ℂ) • (![1, 0] : H3ModQ) ∈ V_t := by
      simp only [V_t, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr_ta.le]
      rw [hn10, mul_one]; exact hlt
    have h2 := hVt_sub_ta hmem
    simp only [V_ta, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr_ta.le] at h2
    rw [hn10, mul_one] at h2; exact lt_irrefl _ h2
  -- Shrink r_t' ≤ r_t and rZ_t' so Φ_comp(h3Tube (ball q0' r_t') rZ_t' rZ_t') ⊆ h3Tube V_s r_s r_s
  let T_s_fin : Set F1PhasePt := h3Tube V_s r_s r_s
  have hTs_fin_o : IsOpen T_s_fin := h4c2_isOpen_h3Tube Metric.isOpen_ball r_s r_s
  have hTs_fin_c : f1IsConic T_s_fin := h4c2_isConic_h3Tube V_s r_s r_s
  have hPre_fin_o : IsOpen (T_ta ∩ Φ_comp ⁻¹' T_s_fin) :=
    hΦ_comp_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h3Tube Metric.isOpen_ball r_ta r_ta) hTs_fin_o
  have hpt2_fin : pt2_0 ∈ T_ta ∩ Φ_comp ⁻¹' T_s_fin := by
    have hpt2_Tta : pt2_0 ∈ T_ta := by
      simpa only [pt2_0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
        hinc_Tta ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)
    refine ⟨hpt2_Tta, ?_⟩
    change Φ_comp (![0, ![q0'.1, q0'.2] 0, ![q0'.1, q0'.2] 1], ![1, 0, 0]) ∈ T_s_fin
    have h1 := (hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).2.2.2.2.2 1 one_ne_zero
    rw [h1, hχ_0, mul_one]
    exact ⟨(hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).1, Metric.mem_ball_self hr_s,
      by simp [hr_s], by simp [hr_s], by simp [hr_s]⟩
  obtain ⟨r_fin0, hr_fin0, hr_fin0_sub⟩ := Metric.isOpen_iff.mp hPre_fin_o pt2_0 hpt2_fin
  let r_t' : ℝ := min r_t r_fin0
  have hr_t' : 0 < r_t' := lt_min hr_t hr_fin0
  let V_t' : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t'
  let T_t_fin : Set F1PhasePt := h3Tube V_t' r_t' r_t'
  have hVt'_sub_t : V_t' ⊆ V_t := Metric.ball_subset_ball (min_le_left _ _)
  have hTt_maps_Ts : Set.MapsTo Φ_comp T_t_fin T_s_fin := fun q hq => by
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt2_0 < r_fin0 := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_fin0]
        intro k; fin_cases k
        · simpa [pt2_0] using hq.2.2.1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 0).trans_lt
            (by simpa [V_t', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 1).trans_lt
            (by simpa [V_t', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le (min_le_right _ _)
      · rw [dist_eq_norm, pi_norm_lt_iff hr_fin0]
        intro k; fin_cases k
        · simp [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_fin0]
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.1.trans_le (min_le_right _ _)
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.2.trans_le (min_le_right _ _)
    have h1 := hr_fin0_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hΦ_comp_hom _ h1.1 (q.2 0) hq.1
    rw [hEq] at hhom
    rw [hhom]; exact hTs_fin_c _ h1.2 (q.2 0) hq.1
  have hTt_sub_ta : T_t_fin ⊆ T_ta := fun q hq =>
    ⟨hq.1, hVt_sub_ta (hVt'_sub_t hq.2.1),
      hq.2.2.1.trans_le ((min_le_left _ _).trans hr_t_le),
      hq.2.2.2.1.trans_le ((min_le_left _ _).trans hr_t_le),
      hq.2.2.2.2.trans_le ((min_le_left _ _).trans hr_t_le)⟩
  have hTs_sub_sa : T_s_fin ⊆ T_sa := fun q hq =>
    ⟨hq.1, hVs_sub_sa hq.2.1, hq.2.2.1.trans_le hr_s_le,
      hq.2.2.2.1.trans_le hr_s_le, hq.2.2.2.2.trans_le hr_s_le⟩
  -- Define matched open conic U_s_loc and U_t_loc
  let U_t_loc : Set F1PhasePt := h2ConicTube (p9ToH2Pt y0') r_b1 ∩ (opCompPhaseMap O1 h i j) ⁻¹' (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2)
  let U_s_loc : Set F1PhasePt := (U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2) ∩ ΦInv_op ⁻¹' U_t_loc
  have hUt_loc_o : IsOpen U_t_loc :=
    hΦ_op_an.continuousOn.isOpen_inter_preimage (h4c2_isOpen_h2ConicTube _ _) (hU1o.inter (h4c2_isOpen_h2ConicTube _ _))
  have hUs_loc_o : IsOpen U_s_loc :=
    (hΦInv_op_an.continuousOn.mono Set.inter_subset_right).isOpen_inter_preimage
      (hU1o.inter (h4c2_isOpen_h2ConicTube _ _)) hUt_loc_o
  have hsub0 : h2ConicTube (p9ToH2Pt y0') r_b1 ⊆ h2ConicTube (p9ToH2Pt y0') r_op0 := fun z hz => by
    refine ⟨hz.1, ?_⟩
    have h2 : p9ToH2Pt (f1PhaseToContact z - y0') = p9ToH2Pt (f1PhaseToContact z) - p9ToH2Pt y0' := by
      rw [← hL, map_sub, hL, hL]
    have hzb : f1PhaseToContact z ∈ Metric.ball y0' r_b1 := by
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hz.2
    rw [← h2, h4c2_norm_p9ToH2]
    simpa only [Metric.mem_ball, dist_eq_norm] using (hr_a1_sub (hr_b1_sub hzb).1).1
  have hUt_loc_c : f1IsConic U_t_loc := fun q ⟨h1, h2⟩ c hc =>
    ⟨h4c2_isConic_h2ConicTube _ _ q h1 c hc, by
      change opCompPhaseMap O1 h i j (q.1, c • q.2) ∈ U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2
      rw [hgood_hom q (hTube_t_sub (hsub0 h1)).2 c hc]
      exact ⟨hU1c _ h2.1 c hc, h4c2_isConic_h2ConicTube _ _ _ h2.2 c hc⟩⟩
  have hUs_loc_c : f1IsConic U_s_loc := fun z ⟨h1, h2⟩ c hc =>
    ⟨⟨hU1c z h1.1 c hc, h4c2_isConic_h2ConicTube _ _ z h1.2 c hc⟩, by
      change ΦInv_op (z.1, c • z.2) ∈ U_t_loc
      dsimp only [ΦInv_op]; rw [h4c2_f1ContactSymplect_smul _ _ z hc]
      exact hUt_loc_c _ h2 c hc⟩
  -- Shrink r_s further so phi1(T_s_fin) ⊆ U_s_loc (at pt1_0, ΦInv_op(phi1 pt1_0) ∈ U_t_loc)
  have hpt1_Us : pt1_0 ∈ T_s_fin ∩ phi1 ⁻¹' U_s_loc := by
    refine ⟨⟨one_ne_zero, Metric.mem_ball_self hr_s, by simp [pt1_0, hr_s], by simp [pt1_0, hr_s], by simp [pt1_0, hr_s]⟩,
      ⟨hphi1_maps hpt1_0_T, hphi1_0_tube⟩, ?_⟩
    change ΦInv_op (phi1 pt1_0) ∈ U_t_loc
    have h1 : ΦInv_op (phi1 pt1_0) = f1ContactToPhase y0' ((h.unit i j y0)⁻¹ * t1_0) := by
      rw [hphi1_0_eq]; dsimp only [ΦInv_op, f1ContactSymplect]
      rw [h4c2_f1PhaseToContact_contactToPhase y0 ht1_0]
      change f1ContactToPhase (ΦInv_c y0) (((c_c (ΦInv_c y0))⁻¹)⁻¹ * t1_0) = _
      rw [hcoord_fwd0.2, inv_inv]
      dsimp only [c_c]; rw [hcoord_inv0.2]
    have hu0 : h.unit i j y0 ≠ 0 := (hunit_c i y0 j hy0_V hcoord_fwd0.1).1
    refine ⟨?_, ?_⟩
    · rw [h1]; refine ⟨mul_ne_zero (inv_ne_zero hu0) ht1_0, ?_⟩
      rw [h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hu0) ht1_0), sub_self, norm_zero]
      exact hr_b1
    · change opCompPhaseMap O1 h i j (ΦInv_op (phi1 pt1_0)) ∈ U1 ∩ h2ConicTube (p9ToH2Pt y0) r_b2
      rw [hOp_rl _ hphi1_0_tube]; exact ⟨hphi1_maps hpt1_0_T, hphi1_0_tube⟩
  have hPre_s_o : IsOpen (T_s_fin ∩ phi1 ⁻¹' U_s_loc) :=
    (hphi1_an.continuousOn.mono (hTs_sub_sa.trans fun _ h => (hTsa_sub h).1)).isOpen_inter_preimage hTs_fin_o hUs_loc_o
  obtain ⟨r_s_u, hr_s_u, hr_s_u_sub⟩ := Metric.isOpen_iff.mp hPre_s_o pt1_0 hpt1_Us
  let rZ_s' : ℝ := min r_s r_s_u
  have hrZ_s' : 0 < rZ_s' := lt_min hr_s hr_s_u
  -- Also shrink r_t'' so χ(V_t'') ⊆ ball q0 rZ_s' and Φ_comp(h3Tube V_t'' r_t'' r_t'') ⊆ h3Tube (ball q0 rZ_s') rZ_s' rZ_s'
  let V_s' : Set H3ModQ := Metric.ball ![q0.1, q0.2] rZ_s'
  let T_s' : Set F1PhasePt := h3Tube V_s' rZ_s' rZ_s'
  have hTs'_maps_Us : Set.MapsTo phi1 T_s' U_s_loc := fun q hq => by
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt1_0 < r_s_u := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_s_u]
        intro k; fin_cases k
        · simpa [pt1_0] using hq.2.2.1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 0).trans_lt
            (by simpa [V_s', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt1_0] using h1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 1).trans_lt
            (by simpa [V_s', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt1_0] using h1.trans_le (min_le_right _ _)
      · rw [dist_eq_norm, pi_norm_lt_iff hr_s_u]
        intro k; fin_cases k
        · simp [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_s_u]
        · simpa [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.1.trans_le (min_le_right _ _)
        · simpa [pt1_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.2.trans_le (min_le_right _ _)
    have h1 := hr_s_u_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hphi1_hom _ (hTsa_sub (hTs_sub_sa h1.1)).1 (q.2 0) hq.1
    rw [hEq] at hhom; rw [hhom]; exact hUs_loc_c _ h1.2 (q.2 0) hq.1
  have hPre_t2_o : IsOpen (T_t_fin ∩ Φ_comp ⁻¹' T_s') :=
    (hΦ_comp_an.continuousOn.mono hTt_sub_ta).isOpen_inter_preimage
      (h4c2_isOpen_h3Tube Metric.isOpen_ball r_t' r_t') (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s' rZ_s')
  have hpt2_t2 : pt2_0 ∈ T_t_fin ∩ Φ_comp ⁻¹' T_s' := by
    refine ⟨⟨one_ne_zero, Metric.mem_ball_self hr_t', by simp [pt2_0, hr_t'], by simp [pt2_0, hr_t'], by simp [pt2_0, hr_t']⟩, ?_⟩
    change Φ_comp (![0, ![q0'.1, q0'.2] 0, ![q0'.1, q0'.2] 1], ![1, 0, 0]) ∈ T_s'
    have h1 := (hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).2.2.2.2.2 1 one_ne_zero
    rw [h1, hχ_0, mul_one]
    exact ⟨(hVta_sky ![q0'.1, q0'.2] (Metric.mem_ball_self hr_ta)).1, Metric.mem_ball_self hrZ_s',
      by simp [hrZ_s'], by simp [hrZ_s'], by simp [hrZ_s']⟩
  obtain ⟨r_t_u, hr_t_u, hr_t_u_sub⟩ := Metric.isOpen_iff.mp hPre_t2_o pt2_0 hpt2_t2
  let r_t'' : ℝ := min r_t' r_t_u
  have hr_t'' : 0 < r_t'' := lt_min hr_t' hr_t_u
  let V_t'' : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t''
  let T_t'' : Set F1PhasePt := h3Tube V_t'' r_t'' r_t''
  have hVt''_sub_t : V_t'' ⊆ V_t := (Metric.ball_subset_ball (min_le_left _ _)).trans hVt'_sub_t
  have hTt''_sub_ta : T_t'' ⊆ T_ta := fun q hq =>
    hTt_sub_ta ⟨hq.1, Metric.ball_subset_ball (min_le_left _ _) hq.2.1,
      hq.2.2.1.trans_le (min_le_left _ _), hq.2.2.2.1.trans_le (min_le_left _ _),
      hq.2.2.2.2.trans_le (min_le_left _ _)⟩
  have hTs'_sub_sa : T_s' ⊆ T_sa := fun q hq =>
    hTs_sub_sa ⟨hq.1, Metric.ball_subset_ball (min_le_left _ _) hq.2.1,
      hq.2.2.1.trans_le (min_le_left _ _), hq.2.2.2.1.trans_le (min_le_left _ _),
      hq.2.2.2.2.trans_le (min_le_left _ _)⟩
  have hTt''_maps_Ts' : Set.MapsTo Φ_comp T_t'' T_s' := fun q hq => by
    have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt2_0 < r_t_u := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hr_t_u]
        intro k; fin_cases k
        · simpa [pt2_0] using hq.2.2.1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 0).trans_lt
            (by simpa [V_t'', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le (min_le_right _ _)
        · have h1 := (norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 1).trans_lt
            (by simpa [V_t'', Metric.mem_ball, dist_eq_norm] using hq.2.1)
          simpa [h3BaseQ, pt2_0] using h1.trans_le (min_le_right _ _)
      · rw [dist_eq_norm, pi_norm_lt_iff hr_t_u]
        intro k; fin_cases k
        · simp [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr_t_u]
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.1.trans_le (min_le_right _ _)
        · simpa [pt2_0, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using hq.2.2.2.2.trans_le (min_le_right _ _)
    have h1 := hr_t_u_sub hq1_dist
    have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
      Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
    have hhom := hΦ_comp_hom _ (hTt_sub_ta h1.1) (q.2 0) hq.1
    rw [hEq] at hhom; rw [hhom]
    exact h4c2_isConic_h3Tube V_s' rZ_s' rZ_s' _ h1.2 (q.2 0) hq.1
  refine ⟨rZ_s', r_t'', rZ_s', rZ_s', r_t'', r_t'', U_s_loc, U_t_loc, χ, chart.symm, lam, J,
    hrZ_s', hr_t'',
    hrZ_s', ((min_le_left _ _).trans hr_s_le).trans ((min_le_right _ _).trans (min_le_left _ _)),
    hrZ_s', ((min_le_left _ _).trans hr_s_le).trans ((min_le_right _ _).trans (min_le_right _ _)),
    hr_t'', ((min_le_left _ _).trans ((min_le_left _ _).trans hr_t_le)).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
    hr_t'', ((min_le_left _ _).trans ((min_le_left _ _).trans hr_t_le)).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hVs_sub_sa.trans ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_v1_sub)),
    hVt''_sub_t.trans (hVt_sub_ta.trans ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_v2_sub)),
    hUs_loc_o, hUs_loc_c, Set.inter_subset_left.trans Set.inter_subset_left,
    hUt_loc_o, hUt_loc_c, Set.inter_subset_left.trans (hsub0.trans hTube_t_sub),
    hTs'_maps_Us,
    fun q hq => ⟨(hTta_sub (hTt''_sub_ta hq)).2.1, (hTta_sub (hTt''_sub_ta hq)).2.2.1, hOp_maps_b (hTta_sub (hTt''_sub_ta hq)).2.1⟩,
    fun q hq => ⟨hq.2, by change ΦInv_op (opCompPhaseMap O1 h i j q) ∈ U_t_loc; rw [hOp_lr q hq.1]; exact hq⟩,
    fun _ hz => hz.2,
    fun q hq => hOp_lr q hq.1,
    fun z hz => hOp_rl z hz.1.2,
    hΦ_comp_an.mono hTt''_sub_ta,
    hΦInv_comp_an.mono hTs'_sub_sa,
    hχ_an.mono (hVt''_sub_t.trans hVt_sub_ta),
    fun q hq => (hr_s_sub (Metric.ball_subset_ball (min_le_left _ _) hq)).2.2.1,
    hlam_an.mono (hVt''_sub_t.trans hVt_sub_ta),
    fun q hq =>
      analyticAt_const.mul ((AnalyticSquareRoot.analyticAt_branch (hr_t_sub (hVt''_sub_t hq)).2.2.1).comp
        (f := fun w => (det_χ ![q0'.1, q0'.2])⁻¹ * det_χ w)
        (analyticAt_const.mul (hdet_an q (hVt_sub_ta (hVt''_sub_t hq))))),
    fun q hq => ?_,
    fun q hq => ?_,
    hTt''_maps_Ts',
    fun pt hpt => hΦ_comp_lr pt (hTt''_sub_ta hpt),
    fun pt hpt => hΦ_comp_rl pt (hTs'_sub_sa hpt),
    fun pt hpt c hc => hΦ_comp_hom pt (hTt''_sub_ta hpt) c hc,
    fun pt hpt v => hΦ_comp_1f pt (hTt''_sub_ta hpt) v,
    fun q hq t ht => (hVta_sky q (hVt_sub_ta (hVt''_sub_t hq))).2.2.2.2.2 t ht⟩
  · have hsky := hVta_sky q (hVt_sub_ta (hVt''_sub_t hq))
    have hq_t := hr_t_sub (hVt''_sub_t hq)
    have hχ_mem : χ q ∈ V_s' := by
      have h1 := hTt''_maps_Ts' (show ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) ∈ T_t'' from
        ⟨one_ne_zero, by change ![q 0, q 1] ∈ V_t''; convert hq using 1; funext k; fin_cases k <;> rfl,
          by simp [hr_t''], by simp [hr_t''], by simp [hr_t'']⟩)
      have h2 := hsky.2.2.2.2.2 1 one_ne_zero
      rw [h2] at h1
      convert h1.2.1 using 1; funext k; fin_cases k <;> rfl
    have hJ_sq : (J q) ^ 2 = det_χ q := by
      dsimp only [J]
      rw [mul_pow, hs0_sq, sq, AnalyticSquareRoot.branch_mul_branch hq_t.2.2.1]
      exact mul_inv_cancel_left₀ hdet0_ne _
    exact ⟨hχ_mem, chart.left_inv hq_t.2.1, hsky.1,
      mul_ne_zero hs0_ne (AnalyticSquareRoot.branch_ne_zero hq_t.2.2.1),
      hJ_sq, hsky.2.2.2.1, hsky.2.2.2.2.1, hsky.2.2.1⟩
  · have hqs := hr_s_sub (Metric.ball_subset_ball (min_le_left _ _) hq)
    exact ⟨hr_v2_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hqs.2.2.2),
      chart.right_inv hqs.2.1⟩

/-! ### Section 4: Unconditional Unrefined Faithfulness, Exact Counit Uniqueness, and Equivalence -/

/-- Local Darboux contact atlas representation for the overlap composition
`q ↦ opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)` on any conic
open `W ⊆ O2.OOp j1 j2` whose `f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)`-image lies in
`opCompDgood O1 O2 h i2 j2`. -/
private lemma h4c2_opCompDov_local_darboux
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1o : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i))
    (hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector)
    (hOOp2_sub : ∀ j1 j2, O2.OOp j1 j2 ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hVsrc : ∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i)
    (hVtgt : ∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2.UY j)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (hunit_d : ∀ i j, DifferentiableOn ℂ (h.unit i j)
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j})
    (hunit_c : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
      h.unit i j y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY j (atlasCoord O2.phiY (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (i, y')) j) y w) =
        h.unit i j y * O1.alphaY i y w)
    {i2 : ι} {j1 j2 : κ} {W : Set F1PhasePt}
    (hWo : IsOpen W) (hWc : f1IsConic W) (hW_oop : W ⊆ O2.OOp j1 j2)
    (hW_good : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) W (opCompDgood O1 O2 h i2 j2))
    (q0 : F1PhasePt) (hq0 : q0 ∈ W) :
    let y0' := f1PhaseToContact q0
    ∃ (r0 : ℝ) (Φ_c ΦInv_c : P9Pt → P9Pt) (c_c : P9Pt → ℂ),
      0 < r0 ∧
      AnalyticOnNhd ℂ Φ_c (Metric.ball y0' r0) ∧
      AnalyticOnNhd ℂ ΦInv_c (Metric.ball (Φ_c y0') r0) ∧
      AnalyticOnNhd ℂ c_c (Metric.ball y0' r0) ∧
      c_c y0' ≠ 0 ∧
      (∀ y ∈ Metric.ball y0' r0, ∀ v : P9Pt,
        p81ContactForm (Φ_c y) (fderiv ℂ Φ_c y v) = c_c y * p81ContactForm y v) ∧
      (∀ᶠ y in 𝓝 y0', ΦInv_c (Φ_c y) = y) ∧
      (∀ᶠ z in 𝓝 (Φ_c y0'), Φ_c (ΦInv_c z) = z) ∧
      h2ConicTube (p9ToH2Pt y0') r0 ⊆ W ∧
      h2ConicTube (p9ToH2Pt (Φ_c y0')) r0 ⊆ O1.UOp i2 ∧
      ∀ q ∈ h2ConicTube (p9ToH2Pt y0') r0,
        opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
          f1ContactSymplect Φ_c c_c q := by
  intro y0'
  have hgood2 := h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2 hUOp1o hUOp2o
    hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i2 j2
  let q0'' := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q0
  have hq0'' : q0'' ∈ opCompDgood O1 O2 h i2 j2 := hW_good hq0
  have hy0'_oy : y0' ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 (hW_oop hq0)
  have hq0_ne : q0.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 (hW_oop hq0)
  have hcy0_ne : O2.cY j1 j2 y0' ≠ 0 := by
    have hmul := hCon2.1.2.2 j1 j2 j1 y0' hy0'_oy (hAt2.2.2.2.2.1 j1 j2 hy0'_oy)
    rw [hCon2.1.2.1 j1 y0' ((hAt2.2.1 j1 j2).2 hy0'_oy)] at hmul
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
  have hp2c_q0'' : f1PhaseToContact q0'' = O2.phiY j1 j2 y0' :=
    h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy0_ne) hq0_ne)
  obtain ⟨r1, hr1, hΦ2_an, hΦ2Inv_an, hc2_an, hc2_ne, hΦ2_1f, hlr2, hrl2, hTube2_t, hTube2_s, hOp2_eq⟩ :=
    hgood2.2.2.2.2.2 (opCompDgood O1 O2 h i2 j2) hgood2.1 hgood2.2.1 Subset.rfl q0'' hq0''
  rw [hp2c_q0''] at hΦ2_an hΦ2Inv_an hc2_an hc2_ne hΦ2_1f hlr2 hrl2 hTube2_t hTube2_s hOp2_eq
  let Φ2_c : P9Pt → P9Pt := fun z => atlasCoord O1.phiY (h.fInv (j2, z)) i2
  let Φ2Inv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i2, y)) j2
  let c2_c : P9Pt → ℂ := fun z => (h.unit i2 j2 (Φ2_c z))⁻¹
  let Φ_c : P9Pt → P9Pt := fun y => Φ2_c (O2.phiY j1 j2 y)
  let ΦInv_c : P9Pt → P9Pt := fun z => O2.phiY j2 j1 (Φ2Inv_c z)
  let c_c : P9Pt → ℂ := fun y => c2_c (O2.phiY j1 j2 y) * O2.cY j1 j2 y
  have hphi2_an : AnalyticOnNhd ℂ (O2.phiY j1 j2) (O2.OY j1 j2) :=
    hC2a.1.2.1 P9Pt 5 (O2.OY j1 j2) (O2.phiY j1 j2) (hAt2.2.1 j1 j2).1 (hAt2.2.2.2.1 j1 j2)
  have hphi2Inv_an : AnalyticOnNhd ℂ (O2.phiY j2 j1) (O2.OY j2 j1) :=
    hC2a.1.2.1 P9Pt 5 (O2.OY j2 j1) (O2.phiY j2 j1) (hAt2.2.1 j2 j1).1 (hAt2.2.2.2.1 j2 j1)
  have hcy2_an : AnalyticOnNhd ℂ (O2.cY j1 j2) (O2.OY j1 j2) :=
    hC2a.1.1 P9Pt (O2.OY j1 j2) (O2.cY j1 j2) (hAt2.2.1 j1 j2).1 (hCon2.1.1 j1 j2)
  have hy0''_oy : O2.phiY j1 j2 y0' ∈ O2.OY j2 j1 := hAt2.2.2.2.2.1 j1 j2 hy0'_oy
  -- Open neighborhood of y0' in O2.OY j1 j2 mapped by O2.phiY j1 j2 into ball (O2.phiY j1 j2 y0') r1
  -- and with f1ContactToPhase y 1 ∈ W
  have hW_emb : ∀ᶠ y in 𝓝 y0', f1ContactToPhase y 1 ∈ W := by
    have h1 : f1ContactToPhase y0' 1 ∈ W := by
      have hsc := hWc q0 hq0 (q0.2 0)⁻¹ (inv_ne_zero hq0_ne)
      have heq : (q0.1, (q0.2 0)⁻¹ • q0.2) = f1ContactToPhase y0' 1 := by
        have := h4c2_f1ContactToPhase_phaseToContact ((hOOp2_sub j1 j2).1 (hW_oop hq0))
        have h2 := congrArg (fun z : F1PhasePt => (z.1, (q0.2 0)⁻¹ • z.2)) this
        rw [h4c2_f1ContactToPhase_smul, inv_mul_cancel₀ hq0_ne] at h2
        exact h2.symm
      rwa [← heq]
    exact (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (hWo.mem_nhds h1)
  have h_y_ev : ∀ᶠ y in 𝓝 y0',
      y ∈ O2.OY j1 j2 ∧ O2.phiY j1 j2 y ∈ Metric.ball (O2.phiY j1 j2 y0') r1 ∧
      f1ContactToPhase y 1 ∈ W ∧ O2.cY j1 j2 y ≠ 0 ∧
      Φ2Inv_c (Φ2_c (O2.phiY j1 j2 y)) = O2.phiY j1 j2 y := by
    have h1 := (hAt2.2.1 j1 j2).1.mem_nhds hy0'_oy
    have h2 := (hphi2_an y0' hy0'_oy).continuousAt.eventually
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr1))
    have h3 := (hcy2_an y0' hy0'_oy).continuousAt.eventually_ne hcy0_ne
    have h4 := (hphi2_an y0' hy0'_oy).continuousAt.eventually hlr2
    filter_upwards [h1, h2, hW_emb, h3, h4] with y hy1 hy2 hy3 hy4 hy5
    exact ⟨hy1, hy2, hy3, hy4, hy5⟩
  have h_z_ev : ∀ᶠ z in 𝓝 (Φ_c y0'),
      z ∈ Metric.ball (Φ_c y0') r1 ∧ Φ2Inv_c z ∈ O2.OY j2 j1 ∧
      Φ2_c (Φ2Inv_c z) = z := by
    have h1 := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := Φ_c y0') hr1)
    have hinv0 : Φ2Inv_c (Φ_c y0') = O2.phiY j1 j2 y0' := hlr2.self_of_nhds
    have h2 := (hΦ2Inv_an (Φ_c y0') (Metric.mem_ball_self hr1)).continuousAt.eventually
      (by
        change ∀ᶠ y : P9Pt in 𝓝 (Φ2Inv_c (Φ_c y0')), y ∈ O2.OY j2 j1
        rw [hinv0]; exact (hAt2.2.1 j2 j1).1.mem_nhds hy0''_oy)
    filter_upwards [h1, h2, hrl2] with z hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  obtain ⟨r_y, hr_y, hr_y_sub⟩ := Metric.mem_nhds_iff.mp h_y_ev
  obtain ⟨r_z, hr_z, hr_z_sub⟩ := Metric.mem_nhds_iff.mp h_z_ev
  let r0 : ℝ := min (min r_y r_z) r1
  have hr0 : 0 < r0 := lt_min (lt_min hr_y hr_z) hr1
  have hr0_y : Metric.ball y0' r0 ⊆ Metric.ball y0' r_y :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hr0_z : Metric.ball (Φ_c y0') r0 ⊆ Metric.ball (Φ_c y0') r_z :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hr0_r1 : r0 ≤ r1 := min_le_right _ _
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  refine ⟨r0, Φ_c, ΦInv_c, c_c, hr0, ?_, ?_, ?_, mul_ne_zero hc2_ne hcy0_ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have h1 := hr_y_sub (hr0_y hy)
    exact (hΦ2_an _ h1.2.1).comp (hphi2_an y h1.1)
  · intro z hz
    have h1 := hr_z_sub (hr0_z hz)
    exact (hphi2Inv_an _ h1.2.1).comp (hΦ2Inv_an z h1.1)
  · intro y hy
    have h1 := hr_y_sub (hr0_y hy)
    exact ((hc2_an _ h1.2.1).comp (hphi2_an y h1.1)).mul (hcy2_an y h1.1)
  · intro y hy v
    have h1 := hr_y_sub (hr0_y hy)
    have hhd : HasFDerivAt Φ_c ((fderiv ℂ Φ2_c (O2.phiY j1 j2 y)).comp (fderiv ℂ (O2.phiY j1 j2) y)) y :=
      (hΦ2_an _ h1.2.1).differentiableAt.hasFDerivAt.comp y (hphi2_an y h1.1).differentiableAt.hasFDerivAt
    rw [hhd.fderiv, ContinuousLinearMap.comp_apply, hΦ2_1f _ h1.2.1]
    have hcon := hCon2.2.2.2.2 j1 j2 y h1.1 v
    rw [hDarb2 j2 _ ((hAt2.2.1 j2 j1).2 (hAt2.2.2.2.2.1 j1 j2 h1.1)),
      hDarb2 j1 _ ((hAt2.2.1 j1 j2).2 h1.1)] at hcon
    rw [hcon]; dsimp only [c_c]; ring
  · filter_upwards [h_y_ev] with y hy
    dsimp only [ΦInv_c, Φ_c]
    rw [hy.2.2.2.2, hAt2.2.2.2.2.2.1 j1 j2 y hy.1]
  · filter_upwards [h_z_ev] with z hz
    dsimp only [Φ_c, ΦInv_c]
    rw [hAt2.2.2.2.2.2.1 j2 j1 _ hz.2.1, hz.2.2]
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball y0' r0 := by
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
    have hsc := hWc _ (hr_y_sub (hr0_y hqb)).2.2.1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at hsc
    exact hsc
  · exact fun q hq => hTube2_s ⟨hq.1, hq.2.trans_le hr0_r1⟩
  · intro q hq
    have hqb : f1PhaseToContact q ∈ Metric.ball y0' r0 := by
      have h2 : p9ToH2Pt (f1PhaseToContact q - y0') = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0' := by
        rw [← hL, map_sub, hL, hL]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, h2]; exact hq.2
    have h1 := hr_y_sub (hr0_y hqb)
    let q'' := f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q
    have hq''_ne : q''.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero h1.2.2.2.1) hq.1
    have hq''_p2c : f1PhaseToContact q'' = O2.phiY j1 j2 (f1PhaseToContact q) :=
      h4c2_f1PhaseToContact_contactToPhase _ hq''_ne
    have hq''_tube : q'' ∈ h2ConicTube (p9ToH2Pt (O2.phiY j1 j2 y0')) r1 := by
      refine ⟨hq''_ne, ?_⟩
      rw [hq''_p2c]
      have h2 : p9ToH2Pt (O2.phiY j1 j2 (f1PhaseToContact q) - O2.phiY j1 j2 y0') =
          p9ToH2Pt (O2.phiY j1 j2 (f1PhaseToContact q)) - p9ToH2Pt (O2.phiY j1 j2 y0') := by
        rw [← hL, map_sub, hL, hL]
      rw [← h2, h4c2_norm_p9ToH2]; simpa only [Metric.mem_ball, dist_eq_norm] using h1.2.1
    rw [hOp2_eq q'' hq''_tube]
    dsimp only [f1ContactSymplect, Φ_c, c_c]
    rw [hq''_p2c]
    congr 1
    dsimp only [q'', f1ContactSymplect, f1ContactToPhase, Φ2_c, c2_c]
    simp only [Matrix.cons_val_zero, inv_inv, mul_inv_rev]
    ring

private lemma h4c2_f1ZProd_unitary
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {W : Set F1PhasePt} (hWo : IsOpen W)
    {A B : F1ZSym} (hAa : f1ZIsAnalytic 0 W A) (hBa : f1ZIsAnalytic 0 W B)
    (hAul : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 A) A) f1ZOne)
    (hAur : f1ZEqOn W (f1ZProd 0 0 A (f1ZAdjoint 0 A)) f1ZOne)
    (hBul : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 B) B) f1ZOne)
    (hBur : f1ZEqOn W (f1ZProd 0 0 B (f1ZAdjoint 0 B)) f1ZOne) :
    f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B)) f1ZOne ∧
    f1ZEqOn W (f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZAdjoint 0 (f1ZProd 0 0 A B))) f1ZOne := by
  have hAaa := h4c2_f1ZAdjoint_analytic hF1 hAa
  have hBaa := h4c2_f1ZAdjoint_analytic hF1 hBa
  have hAB := h4c2_f1ZProd_analytic hF1 hAa hBa
  have hBaAa := h4c2_f1ZProd_analytic hF1 hBaa hAaa
  constructor
  · refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hWo 0 0
      (h4c2_f1ZAdjoint_prod hF1 hAa hBa) (h4c2_f1ZEqOn_refl _ _)) ?_
    refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_assoc hF1 hBaa hAaa hAB) ?_
    have hmid : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 A) (f1ZProd 0 0 A B)) B :=
      h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hAaa hAa hBa))
        (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hWo 0 0 hAul (h4c2_f1ZEqOn_refl _ _))
          (h4c2_f1ZProd_one_left hF1 hBa))
    exact h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hWo 0 0 (h4c2_f1ZEqOn_refl _ _) hmid) hBul
  · refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hWo 0 0 (h4c2_f1ZEqOn_refl _ _)
      (h4c2_f1ZAdjoint_prod hF1 hAa hBa)) ?_
    refine h4c2_f1ZEqOn_trans (h4c2_f1ZProd_assoc hF1 hAa hBa hBaAa) ?_
    have hmid : f1ZEqOn W (f1ZProd 0 0 B (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A))) (f1ZAdjoint 0 A) :=
      h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hBa hBaa hAaa))
        (h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hWo 0 0 hBur (h4c2_f1ZEqOn_refl _ _))
          (h4c2_f1ZProd_one_left hF1 hAaa))
    exact h4c2_f1ZEqOn_trans (h4c2_f1ZProd_congr hWo 0 0 (h4c2_f1ZEqOn_refl _ _) hmid) hAur

private lemma h4c2_f1ZAd_comp
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Vt : Set F1PhasePt} (hVto : IsOpen Vt) {m : ℤ}
    {X Y B : F1ZSym}
    (hXa : f1ZIsAnalytic 0 Vt X) (hYa : f1ZIsAnalytic 0 Vt Y) (hBa : f1ZIsAnalytic m Vt B) :
    f1ZEqOn Vt (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 X Y) B) (f1ZAdjoint 0 (f1ZProd 0 0 X Y)))
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd m 0 (f1ZProd 0 m Y B) (f1ZAdjoint 0 Y))) (f1ZAdjoint 0 X)) := by
  have hXaa := h4c2_f1ZAdjoint_analytic hF1 hXa
  have hYaa := h4c2_f1ZAdjoint_analytic hF1 hYa
  have hYB := h4c2_f1ZProd_analytic hF1 hYa hBa
  have h0m : (0 : ℤ) + m = m := zero_add m
  have hm0 : m + (0 : ℤ) = m := add_zero m
  have h1 : f1ZEqOn Vt
      (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 X Y) B) (f1ZAdjoint 0 (f1ZProd 0 0 X Y)))
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZProd 0 0 (f1ZAdjoint 0 Y) (f1ZAdjoint 0 X))) := by
    have hass := h4c2_f1ZProd_assoc hF1 hXa hYa hBa
    rw [zero_add, zero_add] at hass
    exact h4c2_f1ZProd_congr hVto m 0 hass (h4c2_f1ZAdjoint_prod hF1 hXa hYa)
  have hXYB' : f1ZIsAnalytic m Vt (f1ZProd 0 m X (f1ZProd 0 m Y B)) := by
    have h := h4c2_f1ZProd_analytic hF1 hXa (by rwa [zero_add] at hYB)
    rwa [zero_add] at h
  have h2 : f1ZEqOn Vt
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZProd 0 0 (f1ZAdjoint 0 Y) (f1ZAdjoint 0 X)))
      (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZAdjoint 0 Y)) (f1ZAdjoint 0 X)) := by
    have h := h4c2_f1ZEqOn_symm (h4c2_f1ZProd_assoc hF1 hXYB' hYaa hXaa)
    rwa [add_zero, add_zero] at h
  have h3 := h4c2_f1ZProd_assoc hF1 hXa (by rwa [zero_add] at hYB) hYaa
  rw [h0m, hm0] at h3
  have h4 := h4c2_f1ZProd_congr hVto m 0 h3 (h4c2_f1ZEqOn_refl Vt (f1ZAdjoint 0 X))
  exact h4c2_f1ZEqOn_trans h1 (h4c2_f1ZEqOn_trans h2 h4)

/-- Part (1a) of `T_h_4c2`: unconditional unrefined faithfulness
`OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔ CalibratedAffinePhysicalArrowGermEq ... (c1.affHom, c1.spin) (c2.affHom, c2.spin)`. -/
private lemma h4c2_part1a_mod_eq
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (c1 c2 : OpPhysicalComparison ι κ)
    (hc1 : IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1)
    (hc2 : IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2)
    (hEq : CalibratedAffinePhysicalArrowGermEq
      (opToCalibratedAffine O1) (opToCalibratedAffine O2)
      (c1.affHom, c1.spin) (c2.affHom, c2.spin))
    (W_op : ι → κ → Set F1PhasePt) (P : ι → κ → F1ZSym)
    (hWop_o : ∀ i j, IsOpen (W_op i j))
    (hWop_c : ∀ i j, f1IsConic (W_op i j))
    (hWop_sub : ∀ i j, W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j)
    (hWop_coord_unit : ∀ i j, ∀ q ∈ W_op i j,
      let y' := f1PhaseToContact q
      let y1 := atlasCoord O1.phiY (c1.affHom.fInv (j, y')) i
      let y2 := atlasCoord O1.phiY (c2.affHom.fInv (j, y')) i
      y2 = y1 ∧ c2.affHom.unit i j y1 = c1.affHom.unit i j y1)
    (hWop_phase : ∀ i j, ∀ q ∈ W_op i j,
      opCompPhaseMap O1 c1.affHom i j q = opCompPhaseMap O1 c2.affHom i j q)
    (hP_an : ∀ i j, f1ZIsAnalytic 0 (W_op i j) (P i j))
    (hP_unit : ∀ i j, f1FirstUnitClass (W_op i j) (P i j))
    (hP_ul : ∀ i j, f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne)
    (hP_ur : ∀ i j, f1ZEqOn (W_op i j) (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne)
    (hP_conj : ∀ i j (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
      Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (c2.kOp i j A)
          (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j))))
    (i : ι) (j : κ)
    (W_src W_tgt : Set ((ℂ × ℂ) × ℂ))
    (hP1 : OpCompModPair O1 O2 c1.affHom i j W_src W_tgt)
    (hP2 : OpCompModPair O1 O2 c2.affHom i j W_src W_tgt)
    (hWt_sub : W_tgt ⊆ {pt' ∈ opCompModDtgtV2 O1 O2 c1.affHom i j ∩ opCompModDtgtV2 O1 O2 c2.affHom i j |
      f1ContactToPhase (atlasCoord O2.phiY
        (O2.Q (c1.affHom.base 0) (O2.modPatch j).1 (O2.modPatch j).2 pt'.1) j) pt'.2 ∈ W_op i j})
    (d : ℤ) (v : OpModSec) (hv : opModIsAnalytic d W_src v) :
    opModEqOn W_tgt (c2.FMod i j v) (O2.modAct (c1.affHom.base 0) j (P i j) (c1.FMod i j v)) := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hDarb1 := hO1.2.2.2.1
  have hDarb2 := hO2.2.2.2.1
  have hUOp1o := hO1.1.1
  have hUOp2o : ∀ b, IsOpen (O2.UOp b) ∧ f1IsConic (O2.UOp b) ∧ O2.UOp b ⊆ f1ConicSector :=
    fun b => ⟨(hO2.1.1 b).1, (hO2.1.1 b).2, (hO2.2.2.2.2.1 b).1⟩
  have hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0 :=
    hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds
  have hHol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z) := by
    obtain ⟨W, hW0, hWh⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.1
    intro ab1 ab2 z _
    obtain ⟨k, hk_ev, hk_d⟩ := hWh ab1 ab2 (0, z) ⟨mem_of_mem_nhds hW0, trivial⟩
    refine ⟨k, ?_, ?_⟩
    · exact (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually hk_ev
    · exact hk_d.comp z ((differentiableAt_const (0 : MPt)).prodMk differentiableAt_id)
  have hStd1 : OpIsLocallyStandardModuleAtV2 O1 0 := by
    obtain ⟨W, hW0, _, hStd, _⟩ := hO1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hStd 0 (mem_of_mem_nhds hW0)
  have hStd2 : OpIsLocallyStandardModuleAtV2 O2 (c1.affHom.base 0) := hc1.2.1
  have hbase0 : c1.affHom.base 0 = c2.affHom.base 0 := hEq.1.1.self_of_nhds
  obtain ⟨W, hW_nbhd, _hW_sub, hW_maps, _hW_unit⟩ := hEq.1.2
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hc1.1.2.2.2.2.2.2.2.2.1 p q, hc1.1.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hgood1 := fun a b => h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2 hUOp1o hUOp2o
    hc1.1.2.2.2.2.1.1 hc1.1.2.2.2.2.2.1.1 hc1.1.2.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.2.1 hbij1
    (fun a' b' => (hc1.1.2.2.2.2.2.2.2.2.2.2.1 a' b').1) hc1.1.2.2.2.2.2.2.2.2.2.2.2.1 a b
  intro k pt' hpt'
  let x2 := c1.affHom.base 0
  let σ := O1.modPatch i
  let τ := O2.modPatch j
  let q0' := pt'.1
  have hpt'_ne : pt'.2 ≠ 0 := (hP1.2.2.2.2.1 pt' hpt').1
  have hq0'_Wt : (q0', (1 : ℂ)) ∈ W_tgt := by
    have h1 := (hP1.2.2.2.2.1 pt' hpt').2 pt'.2⁻¹ (inv_ne_zero hpt'_ne)
    rwa [inv_mul_cancel₀ hpt'_ne] at h1
  obtain ⟨q0, hq0_Ws, hmaps0⟩ := hP1.2.2.2.2.2.2 (q0', (1 : ℂ)) hq0'_Wt
  have hq0'_dtgt : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 c1.affHom i j :=
    hP1.2.2.2.2.2.1 hq0'_Wt
  have hq0_dsrc : (q0, (1 : ℂ)) ∈ opCompModDsrc O1 O2 c1.affHom i j :=
    (hP1.2.2.1 hq0_Ws).1
  -- Invert local straightenings at (O1, 0, i, q0) and (O2, x2, j, q0')
  obtain ⟨V1, rZ1, rTh1, U1, phi1, phi1Inv, st1, st1Inv, iso1, iso1Inv,
    hV1o, _, hq0V1, hrZ1, hrTh1, hV1_dom, hU1o, hU1c, hU1_sub, _,
    hphi1_an, hphi1Inv_an, hphi1_maps, hphi1Inv_maps, hphi1_l, hphi1_r,
    hphi1_hom, hphi1Inv_hom, hphi1_1f, hphi1_lam,
    hst1_sl, hst1Inv_sl, hst1_l, hst1_r, hiso1⟩ :=
    h4c2_invert_straight hF1 hH4a hC2a (fun a => (hO1.2.2.2.2.1 a).1) hStd1 i q0 hq0_dsrc.1
  obtain ⟨V2, rZ2, rTh2, U2, phi2, phi2Inv, st2, st2Inv, iso2, iso2Inv,
    hV2o, _, hq0'V2, hrZ2, hrTh2, hV2_dom, hU2o, hU2c, hU2_sub, _,
    hphi2_an, hphi2Inv_an, hphi2_maps, hphi2Inv_maps, hphi2_l, hphi2_r,
    hphi2_hom, hphi2Inv_hom, hphi2_1f, hphi2_lam,
    hst2_sl, hst2Inv_sl, hst2_l, hst2_r, hiso2⟩ :=
    h4c2_invert_straight hF1 hH4a hC2a (fun b => (hO2.2.2.2.2.1 b).1) hStd2 j q0' hq0'_dtgt.1.1
  have hnear : ∀ᶠ q' in 𝓝 q0', ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f
        (O1.Q 0 ab1 ab2 z) (O2.Q x2 τ.1 τ.2 q') := by
    have hev : ∀ᶠ q' in 𝓝 q0', (q', (1 : ℂ)) ∈ W_tgt :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (hP1.2.2.2.1.mem_nhds hq0'_Wt)
    filter_upwards [hev] with q' hq'
    obtain ⟨q, _, hm⟩ := hP1.2.2.2.2.2.2 (q', (1 : ℂ)) hq'
    exact ⟨σ.1, σ.2, q, hm⟩
  obtain ⟨r_s, r_t, rZ_s, rTh_s, rZ_t, rTh_t, U_s_loc, U_t_loc, χ, χInv, lam, _,
    hr_s, hr_t, hrZ_s, hrZ_s_le, hrTh_s, hrTh_s_le, hrZ_t, hrZ_t_le, hrTh_t, hrTh_t_le,
    hVs_V1, hVt_V2, hUs_o, hUs_c, hUs_U1, hUt_o, hUt_c, hUt_sub,
    hphi1_Us, hphi2_Ut, hOp_Ut_Us, hOpInv_Us_Ut, hOp_lr, hOp_rl,
    hΦc_an, _, hχ_an, hχInv_an, _, _, hVt_props, hVs_props,
    hΦc_maps, _, _, hΦc_hom, _, hΦc_lam⟩ :=
    h4c2_sky_comp_local_biholo hC2a hAt1 hAt2 hSky1 hHol1 hDarb1 hDarb2 hUOp1o hUOp2o
      hStd1 hStd2 hc1.1.2.2.2.2.1.1 hc1.1.2.2.2.2.2.1.1 hc1.1.2.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.2.1 hbij1
      (fun a b => (hc1.1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hc1.1.2.2.2.2.2.2.2.2.2.2.2.1
      hV1o hq0V1 hrZ1 hrTh1 hU1o hU1c hU1_sub hphi1_an hphi1Inv_an hphi1_maps hphi1Inv_maps
      hphi1_l hphi1_r hphi1_hom hphi1Inv_hom hphi1_1f hphi1_lam
      hV2o hq0'V2 hrZ2 hrTh2 hV2_dom hU2o hU2c hU2_sub hphi2_an hphi2Inv_an hphi2_maps hphi2Inv_maps
      hphi2_l hphi2_r hphi2_hom hphi2Inv_hom hphi2_1f hphi2_lam
      hq0'_dtgt hq0_dsrc hmaps0 hnear
  -- Note χ ![q0'.1, q0'.2] = ![q0.1, q0.2] by IsSkyEmbedding
  have hχ0 : χ ![q0'.1, q0'.2] = ![q0.1, q0.2] := by
    have hm1 := (hVt_props ![q0'.1, q0'.2] (Metric.mem_ball_self hr_t)).2.2.2.2.2.2.2
    have hsame1 : AtlasSame O1.OY O1.phiY
        (O1.Q 0 σ.1 σ.2 (χ ![q0'.1, q0'.2] 0, χ ![q0'.1, q0'.2] 1)) (O1.Q 0 σ.1 σ.2 q0) := by
      obtain ⟨q1, h1, h1v, h1s⟩ := (hbij1 _ _).mp hm1
      obtain ⟨q2, h2, h2v, h2s⟩ := (hbij1 _ _).mp hmaps0
      have hq12 := h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 h1) h2
      exact h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 h1s)
        (h4c2_atlasSame_trans hAt1 (hc1.1.2.2.2.2.2.2.2.1.1 q1 q2 h1v h2v hq12) h2s)
    have hp1 := hSky1.2.1.1 σ.1 σ.2 _ σ.1 σ.2 q0 hsame1
    have hqeq := (h4c2_p1p1Coord_of_same hp1).2.2
    simp only [p1p1Coord, p1FactorCoord, ↓reduceIte] at hqeq
    ext a; fin_cases a
    · exact congrArg Prod.fst hqeq
    · exact congrArg Prod.snd hqeq
  have hχInv0 : χInv ![q0.1, q0.2] = ![q0'.1, q0'.2] := by
    rw [← hχ0]; exact (hVt_props ![q0'.1, q0'.2] (Metric.mem_ball_self hr_t)).2.1
  -- Shrink convex open ball V_s0 around q0 and matched open V_t1 = V_t0 ∩ χ ⁻¹' V_s0 around q0'
  have hWs_ev : ∀ᶠ q in 𝓝 (![q0.1, q0.2] : H3ModQ), ((q 0, q 1), (1 : ℂ)) ∈ W_src := by
    have hc : Continuous (fun q : H3ModQ => ((q 0, q 1), (1 : ℂ))) :=
      ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const
    exact hc.continuousAt.eventually (hP1.1.mem_nhds hq0_Ws)
  have hWt_ev : ∀ᶠ q' in 𝓝 (![q0'.1, q0'.2] : H3ModQ), ((q' 0, q' 1), (1 : ℂ)) ∈ W_tgt := by
    have hc : Continuous (fun q' : H3ModQ => ((q' 0, q' 1), (1 : ℂ))) :=
      ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const
    exact hc.continuousAt.eventually (hP1.2.2.2.1.mem_nhds hq0'_Wt)
  obtain ⟨r_t0, hr_t0, hr_t0_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t)) hWt_ev)
  obtain ⟨r_s0, hr_s0, hr_s0_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_s))
      (Filter.inter_mem hWs_ev ((hχInv_an ![q0.1, q0.2] (Metric.mem_ball_self hr_s)).continuousAt.eventually
        (by rw [hχInv0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_t0)))))
  let V_s0 : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_s0
  let V_t0 : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t0
  let V_t1 : Set H3ModQ := V_t0 ∩ χ ⁻¹' V_s0
  let W_s0 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s0 ∧ pt.2 ≠ 0}
  let W_t1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t1 ∧ pt.2 ≠ 0}
  have hVs0_sub : V_s0 ⊆ Metric.ball ![q0.1, q0.2] r_s := fun q hq => (hr_s0_sub hq).1
  have hVt0_sub : V_t0 ⊆ Metric.ball ![q0'.1, q0'.2] r_t := fun q hq => (hr_t0_sub hq).1
  have hVt1_o : IsOpen V_t1 :=
    (hχ_an.continuousOn.mono hVt0_sub).isOpen_inter_preimage Metric.isOpen_ball Metric.isOpen_ball
  have hVt1_sub : V_t1 ⊆ Metric.ball ![q0'.1, q0'.2] r_t := Set.inter_subset_left.trans hVt0_sub
  have hq0'_Vt1 : (![q0'.1, q0'.2] : H3ModQ) ∈ V_t1 :=
    ⟨Metric.mem_ball_self hr_t0, by change χ ![q0'.1, q0'.2] ∈ V_s0; rw [hχ0]; exact Metric.mem_ball_self hr_s0⟩
  have hWs0_sub : W_s0 ⊆ W_src := fun pt hpt => by
    have h1 := (hr_s0_sub hpt.1).2.1
    have h2 := (hP1.2.1 _ h1).2 pt.2 hpt.2
    have hpt_eq : ((![pt.1.1, pt.1.2] 0, ![pt.1.1, pt.1.2] 1), pt.2) = pt :=
      Prod.ext (Prod.ext rfl rfl) rfl
    rwa [mul_one, hpt_eq] at h2
  have hWt1_sub : W_t1 ⊆ W_tgt := fun pt hpt => by
    have h1 := (hr_t0_sub hpt.1.1).2
    have h2 := (hP1.2.2.2.2.1 _ h1).2 pt.2 hpt.2
    have hpt_eq : ((![pt.1.1, pt.1.2] 0, ![pt.1.1, pt.1.2] 1), pt.2) = pt :=
      Prod.ext (Prod.ext rfl rfl) rfl
    rwa [mul_one, hpt_eq] at h2
  have hWs0_o : IsOpen W_s0 := h4c2_isOpen_opCone Metric.isOpen_ball
  have hWt1_o : IsOpen W_t1 := h4c2_isOpen_opCone hVt1_o
  have hWs0_c : ∀ pt ∈ W_s0, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_s0 :=
    fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  have hWt1_c : ∀ pt ∈ W_t1, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_t1 :=
    fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  -- (W_s0, W_t1) is an OpCompModBiPair for c1 and an OpCompModPair for c2
  have hBi1 : OpCompModBiPair O1 O2 c1.affHom i j W_s0 W_t1 := by
    refine ⟨⟨hWs0_o, hWs0_c, hWs0_sub.trans hP1.2.2.1, hWt1_o, hWt1_c, hWt1_sub.trans hP1.2.2.2.2.2.1, ?_⟩, ?_⟩
    · intro pt hpt
      have hp := hVt_props ![pt.1.1, pt.1.2] (hVt1_sub hpt.1)
      have hχ_eq : (![χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1] : H3ModQ) = χ ![pt.1.1, pt.1.2] := by
        ext a; fin_cases a <;> rfl
      exact ⟨(χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1),
        ⟨by rw [hχ_eq]; exact hpt.1.2, hpt.2⟩, hp.2.2.2.2.2.2.2⟩
    · intro pt hpt
      let q' := χInv ![pt.1.1, pt.1.2]
      have hq'_t0 : q' ∈ V_t0 := (hr_s0_sub hpt.1).2.2
      have hχ_q' : χ q' = ![pt.1.1, pt.1.2] := (hVs_props ![pt.1.1, pt.1.2] (hVs0_sub hpt.1)).2
      have hq'_eq : (![q' 0, q' 1] : H3ModQ) = q' := by ext a; fin_cases a <;> rfl
      have hp := hVt_props q' (hVt0_sub hq'_t0)
      refine ⟨(q' 0, q' 1), ⟨⟨by rw [hq'_eq]; exact hq'_t0,
        by change χ ![q' 0, q' 1] ∈ V_s0; rw [hq'_eq, hχ_q']; exact hpt.1⟩, hpt.2⟩, ?_⟩
      have h1 := hp.2.2.2.2.2.2.2
      have heq1 : (χ q' 0, χ q' 1) = pt.1 := by rw [hχ_q']; exact Prod.ext rfl rfl
      rwa [heq1] at h1
  have hPair2 : OpCompModPair O1 O2 c2.affHom i j W_s0 W_t1 := by
    refine ⟨hWs0_o, hWs0_c, hWs0_sub.trans hP2.2.2.1, hWt1_o, hWt1_c, hWt1_sub.trans hP2.2.2.2.2.2.1, ?_⟩
    intro pt hpt
    obtain ⟨q, hq, hm1⟩ := hBi1.1.2.2.2.2.2.2 pt hpt
    refine ⟨q, hq, ?_⟩
    rw [← hbase0]
    exact (hW_maps _ _ (hW_nbhd.2 _ ⟨σ.1, σ.2, q, rfl⟩)).mp hm1
  -- Common conic open U_t_all ⊆ U_t_loc ∩ W_op i j lifting W_t1
  let U_t_all : Set F1PhasePt := U_t_loc ∩ W_op i j
  have hUt_all_o : IsOpen U_t_all := hUt_o.inter (hWop_o i j)
  have hUt_all_c : f1IsConic U_t_all := fun q hq c hc => ⟨hUt_c q hq.1 c hc, hWop_c i j q hq.2 c hc⟩
  have hLift_t_all : OpModDomLiftsInto O2 x2 j U_t_all W_t1 := by
    refine ⟨hUt_all_o, hUt_all_c, Set.inter_subset_left.trans (hUt_sub.trans (Set.inter_subset_left.trans hU2_sub)),
      hWt1_o, hWt1_c, fun pt hpt => (hP1.2.2.2.2.2.1 (hWt1_sub hpt)).1.1, fun pt hpt => ?_⟩
    have hIn := (hP1.2.2.2.2.2.1 (hWt1_sub hpt)).1.2.1
    refine ⟨hIn, ?_, (hWt_sub (hWt1_sub hpt)).2⟩
    have hT : ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ h3Tube (Metric.ball ![q0'.1, q0'.2] r_t) rZ_t rTh_t :=
      ⟨hpt.2, hVt1_sub hpt.1, by simp [hrZ_t], by simp [hrTh_t], by simp [hrTh_t]⟩
    obtain ⟨t2, ht2, hphi2_eq⟩ := hphi2_lam ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt)
      ⟨⟨hT.1, hVt_V2 hT.2.1, hT.2.2.1.trans_le hrZ_t_le,
        hT.2.2.2.1.trans_le hrTh_t_le, hT.2.2.2.2.trans_le hrTh_t_le⟩, ⟨rfl, rfl, rfl, hpt.2⟩⟩
    have hm := hphi2_Ut hT
    have hphi2_eq' : phi2 (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 pt.1) j) t2 := hphi2_eq
    rw [hphi2_eq'] at hm
    have hsc := hUt_c _ hm (pt.2 * t2⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht2))
    rw [h4c2_f1ContactToPhase_smul] at hsc
    have hmul : pt.2 * t2⁻¹ * t2 = pt.2 := by field_simp [ht2]
    rwa [hmul] at hsc
  -- Local operator maps and conjugated module morphisms G1, G2, G1Inv on (W_s0, W_t1)
  let T_s0 : Set F1PhasePt := h3Tube V_s0 rZ_s rTh_s
  let U_s0 : Set F1PhasePt := U_s_loc ∩ phi1Inv ⁻¹' T_s0
  have hUs0_o : IsOpen U_s0 :=
    (hphi1Inv_an.continuousOn.mono hUs_U1).isOpen_inter_preimage hUs_o (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
  have hUs0_c : f1IsConic U_s0 := fun q hq c hc =>
    ⟨hUs_c q hq.1 c hc, by
      change phi1Inv (q.1, c • q.2) ∈ T_s0
      rw [hphi1Inv_hom q (hUs_U1 hq.1) c hc]
      exact h4c2_isConic_h3Tube V_s0 rZ_s rTh_s _ hq.2 c hc⟩
  have hTs0_sub : T_s0 ⊆ h3Tube (Metric.ball ![q0.1, q0.2] r_s) rZ_s rTh_s :=
    fun q hq => ⟨hq.1, hVs0_sub hq.2.1, hq.2.2⟩
  have hTs0_sub1 : T_s0 ⊆ h3Tube V1 rZ1 rTh1 := fun q hq =>
    ⟨hq.1, hVs_V1 (hVs0_sub hq.2.1), hq.2.2.1.trans_le hrZ_s_le,
      hq.2.2.2.1.trans_le hrTh_s_le, hq.2.2.2.2.trans_le hrTh_s_le⟩
  have hphi1_Us0 : Set.MapsTo phi1 T_s0 U_s0 := fun q hq =>
    ⟨hphi1_Us (hTs0_sub hq), by change phi1Inv (phi1 q) ∈ T_s0; rw [hphi1_l q (hTs0_sub1 hq)]; exact hq⟩
  have hLift_s0 : OpModDomLiftsInto O1 0 i U_s0 W_s0 := by
    refine ⟨hUs0_o, hUs0_c, Set.inter_subset_left.trans (hUs_U1.trans hU1_sub),
      hWs0_o, hWs0_c, fun pt hpt => (hP1.2.2.1 (hWs0_sub hpt)).1.1, fun pt hpt => ?_⟩
    have hIn := (hP1.2.2.1 (hWs0_sub hpt)).1.2.1
    refine ⟨hIn, ?_⟩
    have hT : ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ T_s0 :=
      ⟨hpt.2, hpt.1, by simp [hrZ_s], by simp [hrTh_s], by simp [hrTh_s]⟩
    obtain ⟨t1, ht1, hphi1_eq⟩ := hphi1_lam ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt)
      ⟨hTs0_sub1 hT, ⟨rfl, rfl, rfl, hpt.2⟩⟩
    have hm := hphi1_Us0 hT
    have hphi1_eq' : phi1 (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) =
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 pt.1) i) t1 := hphi1_eq
    rw [hphi1_eq'] at hm
    have hsc := hUs0_c _ hm (pt.2 * t1⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht1))
    rw [h4c2_f1ContactToPhase_smul] at hsc
    have hmul : pt.2 * t1⁻¹ * t1 = pt.2 := by field_simp [ht1]
    rwa [hmul] at hsc
  -- Local sub-tubes around any w' ∈ V_t1 for pointwise intertwining
  have hloc_w' : ∀ w' : ℂ × ℂ, (![w'.1, w'.2] : H3ModQ) ∈ V_t1 →
      ∃ (V_w : Set H3ModQ) (r_w : ℝ) (U_w : Set F1PhasePt),
        IsOpen V_w ∧ V_w ⊆ V_t1 ∧ (![w'.1, w'.2] : H3ModQ) ∈ V_w ∧
        0 < r_w ∧ r_w ≤ rZ_t ∧ r_w ≤ rTh_t ∧
        IsOpen U_w ∧ f1IsConic U_w ∧ U_w ⊆ U_t_all ∧
        Set.MapsTo phi2 (h3Tube V_w r_w r_w) U_w ∧
        Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) U_w U_s0 ∧
        OpModDomLiftsInto O2 x2 j U_w {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_w ∧ pt.2 ≠ 0} := by
    intro w' hw'
    let pt_w : F1PhasePt := (![0, w'.1, w'.2], ![1, 0, 0])
    have hpt_w_T : pt_w ∈ h3Tube (Metric.ball ![q0'.1, q0'.2] r_t) rZ_t rTh_t :=
      ⟨one_ne_zero, hVt1_sub hw', by simp [pt_w, hrZ_t], by simp [pt_w, hrTh_t], by simp [pt_w, hrTh_t]⟩
    have hpt_w_phi2 : phi2 pt_w ∈ U_t_all := by
      obtain ⟨t2, ht2, heq⟩ := hphi2_lam pt_w ⟨⟨one_ne_zero, hVt_V2 (hVt1_sub hw'),
        by simp [pt_w, hrZ2], by simp [pt_w, hrTh2], by simp [pt_w, hrTh2]⟩, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
      have hl := (hLift_t_all.2.2.2.2.2.2 (w', (1 : ℂ)) ⟨hw', one_ne_zero⟩).2
      have hsc := hUt_all_c _ hl t2 ht2
      rw [h4c2_f1ContactToPhase_smul, mul_one] at hsc
      have heq' : phi2 pt_w = f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 w') j) t2 := heq
      rwa [← heq'] at hsc
    have hpt_w_Φ : phi1Inv (opCompPhaseMap O1 c1.affHom i j (phi2 pt_w)) ∈ T_s0 := by
      have hpt_eq : pt_w = (![0, (![w'.1, w'.2] : H3ModQ) 0, (![w'.1, w'.2] : H3ModQ) 1], ![1, 0, 0]) := rfl
      change (fun pt => phi1Inv (opCompPhaseMap O1 c1.affHom i j (phi2 pt))) pt_w ∈ T_s0
      rw [hpt_eq, hΦc_lam ![w'.1, w'.2] (hVt1_sub hw') 1 one_ne_zero, mul_one]
      have hχ_eq : (![χ ![w'.1, w'.2] 0, χ ![w'.1, w'.2] 1] : H3ModQ) = χ ![w'.1, w'.2] := by
        ext a; fin_cases a <;> rfl
      exact ⟨(hVt_props ![w'.1, w'.2] (hVt1_sub hw')).2.2.1,
        by change (![χ ![w'.1, w'.2] 0, χ ![w'.1, w'.2] 1] : H3ModQ) ∈ V_s0; rw [hχ_eq]; exact hw'.2,
        by simp [hrZ_s], by simp [hrTh_s], by simp [hrTh_s]⟩
    have hPre_o : IsOpen (h3Tube V_t1 rZ_t rTh_t ∩ phi2 ⁻¹' U_t_all ∩
        (fun pt => phi1Inv (opCompPhaseMap O1 c1.affHom i j (phi2 pt))) ⁻¹' T_s0) := by
      have hT1o : IsOpen (h3Tube V_t1 rZ_t rTh_t) := h4c2_isOpen_h3Tube hVt1_o rZ_t rTh_t
      have hsub_t : h3Tube V_t1 rZ_t rTh_t ⊆ h3Tube (Metric.ball ![q0'.1, q0'.2] r_t) rZ_t rTh_t :=
        fun q hq => ⟨hq.1, hVt1_sub hq.2.1, hq.2.2⟩
      have hsub_2 : h3Tube V_t1 rZ_t rTh_t ⊆ h3Tube V2 rZ2 rTh2 := fun q hq =>
        ⟨hq.1, hVt_V2 (hVt1_sub hq.2.1), hq.2.2.1.trans_le hrZ_t_le,
          hq.2.2.2.1.trans_le hrTh_t_le, hq.2.2.2.2.trans_le hrTh_t_le⟩
      have h1 := (hphi2_an.continuousOn.mono hsub_2).isOpen_inter_preimage hT1o hUt_all_o
      exact (hΦc_an.continuousOn.mono (Set.inter_subset_left.trans hsub_t)).isOpen_inter_preimage
        h1 (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
    have hpt_w_mem : pt_w ∈ h3Tube V_t1 rZ_t rTh_t ∩ phi2 ⁻¹' U_t_all ∩
        (fun pt => phi1Inv (opCompPhaseMap O1 c1.affHom i j (phi2 pt))) ⁻¹' T_s0 :=
      ⟨⟨⟨one_ne_zero, hw', by simp [pt_w, hrZ_t], by simp [pt_w, hrTh_t], by simp [pt_w, hrTh_t]⟩,
        hpt_w_phi2⟩, hpt_w_Φ⟩
    obtain ⟨r0, hr0, hr0_sub⟩ := Metric.isOpen_iff.mp hPre_o pt_w hpt_w_mem
    obtain ⟨r_v, hr_v, hr_v_sub⟩ := Metric.isOpen_iff.mp hVt1_o ![w'.1, w'.2] hw'
    let r_w : ℝ := min (min r0 r_v) (min rZ_t rTh_t)
    have hr_w : 0 < r_w := by positivity
    let V_w : Set H3ModQ := Metric.ball ![w'.1, w'.2] r_w
    let U_w : Set F1PhasePt := U_t_all ∩ (opCompPhaseMap O1 c1.affHom i j) ⁻¹' U_s0
    have hUw_o : IsOpen U_w :=
      ((hgood1 i j).2.2.1.mono fun _ h => (hUt_sub h.1).2).isOpen_inter_preimage hUt_all_o hUs0_o
    have hUw_c : f1IsConic U_w := fun q hq c hc =>
      ⟨hUt_all_c q hq.1 c hc, by
        change opCompPhaseMap O1 c1.affHom i j (q.1, c • q.2) ∈ U_s0
        rw [(hgood1 i j).2.2.2.1 q (hUt_sub hq.1.1).2 c hc]
        exact hUs0_c _ hq.2 c hc⟩
    have hVw_sub : V_w ⊆ V_t1 :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hr_v_sub
    have hphi2_Uw : Set.MapsTo phi2 (h3Tube V_w r_w r_w) U_w := fun q hq => by
      have hq1_dist : dist (q.1, (q.2 0)⁻¹ • q.2) pt_w < r0 := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · rw [dist_eq_norm, pi_norm_lt_iff hr0]
          intro a; fin_cases a
          · simpa [pt_w] using hq.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          · have h1 := (norm_le_pi_norm (h3BaseQ q - ![w'.1, w'.2]) 0).trans_lt
              (by simpa [V_w, Metric.mem_ball, dist_eq_norm] using hq.2.1)
            simpa [h3BaseQ, pt_w] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          · have h1 := (norm_le_pi_norm (h3BaseQ q - ![w'.1, w'.2]) 1).trans_lt
              (by simpa [V_w, Metric.mem_ball, dist_eq_norm] using hq.2.1)
            simpa [h3BaseQ, pt_w] using h1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        · rw [dist_eq_norm, pi_norm_lt_iff hr0]
          intro a; fin_cases a
          · simp [pt_w, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hq.1, hr0]
          · simpa [pt_w, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
              hq.2.2.2.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
          · simpa [pt_w, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
              hq.2.2.2.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h1 := hr0_sub hq1_dist
      have hEq : ((q.1, (q.2 0)⁻¹ • q.2).1, q.2 0 • (q.1, (q.2 0)⁻¹ • q.2).2) = q :=
        Prod.ext rfl (by rw [smul_smul, mul_inv_cancel₀ hq.1, one_smul])
      have hT1 : (q.1, (q.2 0)⁻¹ • q.2) ∈ h3Tube V2 rZ2 rTh2 :=
        ⟨h1.1.1.1, hVt_V2 (hVt1_sub h1.1.1.2.1), h1.1.1.2.2.1.trans_le hrZ_t_le,
          h1.1.1.2.2.2.1.trans_le hrTh_t_le, h1.1.1.2.2.2.2.trans_le hrTh_t_le⟩
      have hhom := hphi2_hom _ hT1 (q.2 0) hq.1
      rw [hEq] at hhom; rw [hhom]
      refine hUw_c _ ⟨h1.1.2, hOp_Ut_Us h1.1.2.1, h1.2⟩ (q.2 0) hq.1
    refine ⟨V_w, r_w, U_w, Metric.isOpen_ball, hVw_sub, Metric.mem_ball_self hr_w,
      hr_w, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
      hUw_o, hUw_c, Set.inter_subset_left, hphi2_Uw, fun _ h => h.2, ?_⟩
    refine ⟨hUw_o, hUw_c, Set.inter_subset_left.trans hLift_t_all.2.2.1,
      h4c2_isOpen_opCone Metric.isOpen_ball,
      fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩,
      fun pt hpt => hLift_t_all.2.2.2.2.2.1 ⟨hVw_sub hpt.1, hpt.2⟩, fun pt hpt => ?_⟩
    refine ⟨(hLift_t_all.2.2.2.2.2.2 pt ⟨hVw_sub hpt.1, hpt.2⟩).1, ?_⟩
    have hT : ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt) ∈ h3Tube V_w r_w r_w :=
      ⟨hpt.2, hpt.1, by simp [hr_w], by simp [hr_w], by simp [hr_w]⟩
    obtain ⟨t2, ht2, heq⟩ := hphi2_lam ((![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) : F1PhasePt)
      ⟨⟨hpt.2, hVt_V2 (hVt1_sub (hVw_sub hpt.1)),
        by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩, ⟨rfl, rfl, rfl, hpt.2⟩⟩
    have hm := hphi2_Uw hT
    have heq' : phi2 (![0, pt.1.1, pt.1.2], ![pt.2, 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 pt.1) j) t2 := heq
    rw [heq'] at hm
    have hsc := hUw_c _ hm (pt.2 * t2⁻¹) (mul_ne_zero hpt.2 (inv_ne_zero ht2))
    rw [h4c2_f1ContactToPhase_smul] at hsc
    have hmul : pt.2 * t2⁻¹ * t2 = pt.2 := by field_simp [ht2]
    rwa [hmul] at hsc
  -- Define G1, G2, G1Inv and psi_st
  rcases hStd1 with ⟨_, _, _, _, _, hStd1_an, _⟩
  rcases hStd2 with ⟨_, _, _, _, hStd2_c, hStd2_an, hStd2_one, hStd2_mul, _, _,
    hStd2_madd, hStd2_msmul, hStd2_unit, _, _, _, _, _, _, _, hStd2_sky, _⟩
  obtain ⟨inv1, hinv1⟩ := (hc1.2.2.2.2.2.2.2.1 i j).2.1
  let psi_st : F1ZSym → F1ZSym := fun Q => st2 (c2.kOp i j (st1Inv Q))
  let G1 : OpModSec → OpModSec := fun u => iso2 (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u)))
  let G2 : OpModSec → OpModSec := fun u => iso2 (c2.FMod i j (iso1Inv u))
  let G1Inv : OpModSec → OpModSec := fun w => iso1 (inv1 (O2.modAct x2 j (f1ZAdjoint 0 (P i j)) (iso2Inv w)))
  have hi1 := hiso1 V_s0 Metric.isOpen_ball (hVs0_sub.trans hVs_V1)
  have hi2 := hiso2 V_t1 hVt1_o (hVt1_sub.trans hVt_V2)
  have hP_an_all : f1ZIsAnalytic 0 U_t_all (P i j) :=
    h4c2_f1ZIsAnalytic_mono hUt_all_o hUt_all_c Set.inter_subset_right (hP_an i j)
  have hPa_an_all : f1ZIsAnalytic 0 U_t_all (f1ZAdjoint 0 (P i j)) :=
    h4c2_f1ZAdjoint_analytic hF1 hP_an_all
  have hF1_m := (hc1.2.2.2.2.2.2.2.1 i j).1 W_s0 W_t1 hBi1.1
  have hF2_m := (hc2.2.2.2.2.2.2.2.1 i j).1 W_s0 W_t1 hPair2
  have hinv1_m := hinv1 W_s0 W_t1 hBi1
  -- Helper for O2.modAct with P i j and its adjoint on W_t1
  have hG1_an : ∀ d0 u, opModIsAnalytic d0 W_s0 u → opModIsAnalytic d0 W_t1 (G1 u) := fun d0 u hu => by
    have h1 := hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 u hu).2
    have h2 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all h1
    rw [zero_add] at h2
    exact (hi2.2.2.2.1 d0 _ h2).1
  have hG2_an : ∀ d0 u, opModIsAnalytic d0 W_s0 u → opModIsAnalytic d0 W_t1 (G2 u) := fun d0 u hu =>
    (hi2.2.2.2.1 d0 _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 u hu).2)).1
  -- Prove G1 and G2 satisfy h4IsOpModSemiOn T_s0 W_s0 W_t1 h4GermStdModAct h4GermStdModAct psi_st
  have hG1_semi : h4IsOpModSemiOn T_s0 W_s0 W_t1 h4GermStdModAct h4GermStdModAct psi_st G1 := by
    refine ⟨fun d0 m1 m2 h1 h2 heq => ?_, fun d0 m1 m2 h1 h2 => ?_,
      fun d0 s u hu => ?_, hG1_an, fun m d0 Q u hQ hu => ?_⟩
    · have ha1 := hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 m1 h1).2
      have ha2 := hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 m2 h2).2
      have hb1 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all ha1
      have hb2 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all ha2
      rw [zero_add] at hb1 hb2
      exact (hi2.1 d0 _ _ hb1 hb2 (hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _
        hLift_t_all hP_an_all hP_an_all ha1 ha2 (h4c2_f1ZEqOn_refl _ _)
        (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 m1 h1).2 (hi1.2.2.2.1 d0 m2 h2).2 (hi1.1 d0 m1 m2 h1 h2 heq).2))).1
    · have ha1 := (hi1.2.2.2.1 d0 m1 h1).2
      have ha2 := (hi1.2.2.2.1 d0 m2 h2).2
      have hf1 := hF1_m.2.2.2 d0 _ ha1
      have hf2 := hF1_m.2.2.2 d0 _ ha2
      have hp1 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all hf1
      have hp2 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all hf2
      rw [zero_add] at hp1 hp2
      have hsum := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all
        (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_add h1 h2)).2)
      rw [zero_add] at hsum
      have heq1 : opModEqOn W_t1
          (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (opModAdd m1 m2))))
          (opModAdd (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv m1)))
            (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv m2)))) :=
        h4c2_opModEqOn_trans
          (hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _ hLift_t_all hP_an_all hP_an_all
            (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_add h1 h2)).2)
            (h4c2_opModIsAnalytic_add hf1 hf2) (h4c2_f1ZEqOn_refl _ _)
            (h4c2_opModEqOn_trans
              (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_add h1 h2)).2
                (h4c2_opModIsAnalytic_add ha1 ha2) (hi1.2.1 d0 m1 m2 h1 h2).2)
              (hF1_m.2.1 d0 _ _ ha1 ha2)))
          (hStd2_madd j U_t_all W_t1 0 d0 (P i j) _ _ hLift_t_all hP_an_all hf1 hf2)
      exact h4c2_opModEqOn_trans
        (hi2.1 d0 _ _ hsum (h4c2_opModIsAnalytic_add hp1 hp2) heq1).1
        (hi2.2.1 d0 _ _ hp1 hp2).1
    · have ha := (hi1.2.2.2.1 d0 u hu).2
      have hf := hF1_m.2.2.2 d0 _ ha
      have hp := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all hf
      rw [zero_add] at hp
      have hs_an := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all
        (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_smul s hu)).2)
      rw [zero_add] at hs_an
      have heq1 : opModEqOn W_t1
          (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (opModSmul s u))))
          (opModSmul s (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u)))) :=
        h4c2_opModEqOn_trans
          (hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _ hLift_t_all hP_an_all hP_an_all
            (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_smul s hu)).2)
            (h4c2_opModIsAnalytic_smul s hf) (h4c2_f1ZEqOn_refl _ _)
            (h4c2_opModEqOn_trans
              (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_smul s hu)).2
                (h4c2_opModIsAnalytic_smul s ha) (hi1.2.2.1 d0 s u hu).2)
              (hF1_m.2.2.1 d0 s _ ha)))
          (hStd2_msmul j U_t_all W_t1 0 d0 s (P i j) _ hLift_t_all hP_an_all hf)
      exact h4c2_opModEqOn_trans
        (hi2.1 d0 _ _ hs_an (h4c2_opModIsAnalytic_smul s hp) heq1).1
        (hi2.2.2.1 d0 s _ hp).1
    · -- Pointwise intertwining at any pt_a ∈ W_t1
      intro r pt_a hpt_a
      obtain ⟨V_w, r_w, U_w, hVwo, hVw_sub, hpt_Vw, hr_w, hrw_z, hrw_th,
        hUwo, hUwc, hUw_sub, hphi2_Uw, hOp_Uw, hLift_w⟩ := hloc_w' pt_a.1 hpt_a.1
      let W_w : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_w ∧ pt.2 ≠ 0}
      have hWw_sub : W_w ⊆ W_t1 := fun pt hpt => ⟨hVw_sub hpt.1, hpt.2⟩
      have hpt_Ww : pt_a ∈ W_w := ⟨hpt_Vw, hpt_a.2⟩
      have hA_an : f1ZIsAnalytic m U_s0 (st1Inv Q) :=
        ((hst1Inv_sl T_s0 U_s0 (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
          (h4c2_isConic_h3Tube V_s0 rZ_s rTh_s) hTs0_sub1 hUs0_o hUs0_c
          (Set.inter_subset_left.trans hUs_U1) (fun _ h => h.2)).2.2.2.2.1 m Q hQ).1
      have hst1A : f1ZEqOn T_s0 (st1 (st1Inv Q)) Q :=
        hst1_r T_s0 (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
          (h4c2_isConic_h3Tube V_s0 rZ_s rTh_s) hTs0_sub1 m Q hQ
      -- On W_s0: h4GermStdModAct Q u = opStdModAct m d0 Q u = iso1 (O1.modAct 0 i (st1Inv Q) (iso1Inv u))
      have hGerm_s : opModEqOn W_s0 (h4GermStdModAct Q u) (opStdModAct m d0 Q u) :=
        hH4b2.1.2.2 V_s0 rZ_s rTh_s W_s0 m d0 Q u Metric.isOpen_ball hrZ_s hrTh_s
          hWs0_o (fun pt hpt => ⟨hpt.2, hpt.1⟩) hQ hu
      have hAct_s : opModEqOn W_s0 (iso1 (O1.modAct 0 i (st1Inv Q) (iso1Inv u))) (opStdModAct m d0 Q u) := by
        have h1 := hi1.2.2.2.2.2 U_s0 rZ_s rTh_s hrZ_s hrZ_s_le hrTh_s hrTh_s_le
          hUs0_o hUs0_c (Set.inter_subset_left.trans hUs_U1) hphi1_Us0 m d0 (st1Inv Q) (iso1Inv u)
          hA_an (hi1.2.2.2.1 d0 u hu).2
        have h2 := hi1.2.2.2.2.1 d0 u hu |>.2
        intro r0 pt hpt
        rw [h1 r0 pt hpt]
        have hcongr := (hG1.2.2.2.1 V_s0 rZ_s rTh_s Metric.isOpen_ball hrZ_s hrTh_s).2.1
          m (st1 (st1Inv Q)) Q (opModToH3Form d0 (iso1 (iso1Inv u))) (opModToH3Form d0 u)
          hst1A
          (fun k0 qt hqt => by
            have h2p := h2 (d0 - k0) ((qt.1 0, qt.1 1), qt.2)
              ⟨by convert hqt.1 using 1; funext l; fin_cases l <;> rfl, hqt.2⟩
            simpa [opModToH3Form] using h2p)
        by_cases hr0 : r0 ≤ m + d0
        · simp only [opStdModAct, opModOfH3Form, hr0, ↓reduceIte, h4c2_h3Act_eq_g1Act]
          exact hcongr (m + d0 - r0).toNat (![pt.1.1, pt.1.2], pt.2) hpt
        · simp only [opStdModAct, opModOfH3Form, hr0, ↓reduceIte]
      have hGerm_an : opModIsAnalytic (m + d0) W_s0 (h4GermStdModAct Q u) :=
        h4c2_opModIsAnalytic_congr
          (hi1.2.2.2.1 (m + d0) _ (hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
            hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2)).1
          (h4c2_opModEqOn_trans hAct_s (h4c2_opModEqOn_symm hGerm_s))
      have hiso1_act : opModEqOn W_s0 (iso1Inv (h4GermStdModAct Q u)) (O1.modAct 0 i (st1Inv Q) (iso1Inv u)) :=
        h4c2_opModEqOn_trans
          (hi1.1 (m + d0) _ _ hGerm_an
            (hi1.2.2.2.1 (m + d0) _ (hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
              hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2)).1
            (h4c2_opModEqOn_trans hGerm_s (h4c2_opModEqOn_symm hAct_s))).2
          (hi1.2.2.2.2.1 (m + d0) _ (hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
            hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2)).1
      -- Now evaluate G1 (h4GermStdModAct Q u) on W_w
      have hPair1_w : OpCompModPair O1 O2 c1.affHom i j W_s0 W_w :=
        ⟨hBi1.1.1, hBi1.1.2.1, hBi1.1.2.2.1, h4c2_isOpen_opCone hVwo,
          fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
          hWw_sub.trans hBi1.1.2.2.2.2.2.1, fun p hp => hBi1.1.2.2.2.2.2.2 p (hWw_sub hp)⟩
      have hUw_sub_Wop : U_w ⊆ W_op i j := hUw_sub.trans Set.inter_subset_right
      have hUw_sec : U_w ⊆ f1ConicSector := hLift_w.2.2.1.trans fun _ h => (hO2.2.2.2.2.1 j).1 h
      have hk1A_an : f1ZIsAnalytic m U_w (c1.kOp i j (st1Inv Q)) :=
        ((hc1.2.2.2.2.1 i j U_s0 U_w hUs0_o hUs0_c (Set.inter_subset_left.trans (hUs_U1.trans hU1_sub))
          hUwo hUwc (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).1) hOp_Uw).2.2.2.2.1 m _ hA_an).1
      have hOp2_Uw : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) U_w U_s0 := fun q hq => by
        rw [← hWop_phase i j q (hUw_sub_Wop hq)]; exact hOp_Uw hq
      have hk2A_an : f1ZIsAnalytic m U_w (c2.kOp i j (st1Inv Q)) :=
        ((hc2.2.2.2.2.1 i j U_s0 U_w hUs0_o hUs0_c (Set.inter_subset_left.trans (hUs_U1.trans hU1_sub))
          hUwo hUwc (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).2) hOp2_Uw).2.2.2.2.1 m _ hA_an).1
      have hP_an_w : f1ZIsAnalytic 0 U_w (P i j) := h4c2_f1ZIsAnalytic_mono hUwo hUwc hUw_sub hP_an_all
      have hPa_an_w : f1ZIsAnalytic 0 U_w (f1ZAdjoint 0 (P i j)) := h4c2_f1ZIsAnalytic_mono hUwo hUwc hUw_sub hPa_an_all
      have hcomm_P : f1ZEqOn U_w (f1ZProd 0 m (P i j) (c1.kOp i j (st1Inv Q)))
          (f1ZProd m 0 (c2.kOp i j (st1Inv Q)) (P i j)) := by
        have hconj := hP_conj i j U_s0 U_w hUs0_o hUs0_c (Set.inter_subset_left.trans (hUs_U1.trans hU1_sub))
          hUwo hUwc hUw_sub_Wop hOp_Uw m (st1Inv Q) hA_an
        have h1 := h4c2_f1ZProd_congr hUwo m 0 hconj (h4c2_f1ZEqOn_refl U_w (P i j))
        have hPA_an : f1ZIsAnalytic m U_w (f1ZProd 0 m (P i j) (c1.kOp i j (st1Inv Q))) := by
          have h0 := h4c2_f1ZProd_analytic hF1 hP_an_w hk1A_an
          rwa [zero_add] at h0
        have h2 := h4c2_f1ZProd_assoc hF1 hPA_an hPa_an_w hP_an_w
        rw [add_zero] at h2
        have h3 := h4c2_f1ZProd_congr hUwo m 0
          (h4c2_f1ZEqOn_refl U_w (f1ZProd 0 m (P i j) (c1.kOp i j (st1Inv Q))))
          (h4c2_f1ZEqOn_mono hUw_sub_Wop (hP_ul i j))
        have h4 := h4c2_f1ZProd_one_right hF1 hPA_an
        have h5 : f1ZEqOn U_w (f1ZProd m 0 (c2.kOp i j (st1Inv Q)) (P i j))
            (f1ZProd 0 m (P i j) (c1.kOp i j (st1Inv Q))) :=
          h4c2_f1ZEqOn_trans h1 (h4c2_f1ZEqOn_trans h2 (h4c2_f1ZEqOn_trans h3 h4))
        exact h4c2_f1ZEqOn_symm h5
      -- Chain module equalities on W_w
      have hF1_mw := (hc1.2.2.2.2.2.2.2.1 i j).1 W_s0 W_w hPair1_w
      have hF1_act_w := (hc1.2.2.2.2.2.2.2.1 i j).2.2 U_s0 U_w W_s0 W_w hPair1_w hLift_s0 hLift_w
        (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).1) hOp_Uw m d0 (st1Inv Q) (iso1Inv u)
        hA_an (hi1.2.2.2.1 d0 u hu).2
      have hF1_u_w : opModIsAnalytic d0 W_w (c1.FMod i j (iso1Inv u)) :=
        h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hVwo)
          (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
          hWw_sub (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 u hu).2)
      have hP_F1_w : opModIsAnalytic d0 W_w (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u))) := by
        have h1 := hStd2_an j U_w W_w 0 d0 (P i j) _ hLift_w hP_an_w hF1_u_w
        rwa [zero_add] at h1
      have hact_eq_w : opModEqOn W_w
          (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (h4GermStdModAct Q u))))
          (O2.modAct x2 j (c2.kOp i j (st1Inv Q)) (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u)))) := by
        have hact1_an := hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
          hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2
        have h1 := hStd2_c j U_w W_w 0 (m + d0) (P i j) (P i j) _ _ hLift_w hP_an_w hP_an_w
          (hF1_mw.2.2.2 (m + d0) _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2)
          (hStd2_an j U_w W_w m d0 _ _ hLift_w hk1A_an hF1_u_w)
          (h4c2_f1ZEqOn_refl _ _)
          (h4c2_opModEqOn_trans
            (hF1_mw.1 (m + d0) _ _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2 hact1_an hiso1_act) hF1_act_w)
        have h2 := h4c2_opModEqOn_symm
          (hStd2_mul j U_w W_w 0 m d0 (P i j) (c1.kOp i j (st1Inv Q)) _ hLift_w hP_an_w hk1A_an hF1_u_w)
        have h3 := hStd2_c j U_w W_w (0 + m) d0
          (f1ZProd 0 m (P i j) (c1.kOp i j (st1Inv Q))) (f1ZProd m 0 (c2.kOp i j (st1Inv Q)) (P i j))
          _ _ hLift_w
          (h4c2_f1ZProd_analytic hF1 hP_an_w hk1A_an)
          (by rw [zero_add]; simpa only [add_zero] using h4c2_f1ZProd_analytic hF1 hk2A_an hP_an_w)
          hF1_u_w hF1_u_w hcomm_P (h4c2_opModEqOn_refl _ _)
        have h4 := hStd2_mul j U_w W_w m 0 d0 (c2.kOp i j (st1Inv Q)) (P i j) _ hLift_w hk2A_an hP_an_w hF1_u_w
        exact h4c2_opModEqOn_trans h1 (h4c2_opModEqOn_trans h2 (h4c2_opModEqOn_trans h3 h4))
      have hi2_w := hiso2 V_w hVwo (hVw_sub.trans (hVt1_sub.trans hVt_V2))
      have hst2_eq := hi2_w.2.2.2.2.2 U_w r_w r_w hr_w (hrw_z.trans hrZ_t_le) hr_w (hrw_th.trans hrTh_t_le)
        hUwo hUwc (hUw_sub.trans (Set.inter_subset_left.trans (hUt_sub.trans Set.inter_subset_left)))
        hphi2_Uw m d0 (c2.kOp i j (st1Inv Q)) _ hk2A_an hP_F1_w
      have hpsi_an_w : f1ZIsAnalytic m (h3Tube V_w r_w r_w) (psi_st Q) :=
        ((hst2_sl U_w (h3Tube V_w r_w r_w) hUwo hUwc
          (hUw_sub.trans (Set.inter_subset_left.trans (hUt_sub.trans Set.inter_subset_left)))
          (h4c2_isOpen_h3Tube hVwo r_w r_w) (h4c2_isConic_h3Tube V_w r_w r_w)
          (fun q hq => ⟨hq.1, hVt_V2 (hVt1_sub (hVw_sub hq.2.1)),
            hq.2.2.1.trans_le (hrw_z.trans hrZ_t_le),
            hq.2.2.2.1.trans_le (hrw_th.trans hrTh_t_le),
            hq.2.2.2.2.trans_le (hrw_th.trans hrTh_t_le)⟩)
          hphi2_Uw).2.2.2.2.1 m _ hk2A_an).1
      have hGerm_t := hH4b2.1.2.2 V_w r_w r_w W_w m d0 (psi_st Q) (G1 u) hVwo hr_w hr_w
        (h4c2_isOpen_opCone hVwo) (fun p hp => ⟨hp.2, hp.1⟩) hpsi_an_w
        (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hVwo)
          (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
          hWw_sub (hG1_an d0 u hu))
      have hlhs_an : opModIsAnalytic (m + d0) W_w
          (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (h4GermStdModAct Q u)))) := by
        have h1 := hStd2_an j U_w W_w 0 (m + d0) (P i j) _ hLift_w hP_an_w
          (hF1_mw.2.2.2 (m + d0) _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2)
        rwa [zero_add] at h1
      have hrhs_an : opModIsAnalytic (m + d0) W_w
          (O2.modAct x2 j (c2.kOp i j (st1Inv Q)) (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv u)))) :=
        hStd2_an j U_w W_w m d0 _ _ hLift_w hk2A_an hP_F1_w
      have hfin := h4c2_opModEqOn_trans
        (hi2_w.1 (m + d0) _ _ hlhs_an hrhs_an hact_eq_w).1
        (h4c2_opModEqOn_trans hst2_eq (h4c2_opModEqOn_symm hGerm_t))
      exact hfin r pt_a hpt_Ww
  -- Prove G2 satisfies h4IsOpModSemiOn T_s0 W_s0 W_t1 h4GermStdModAct h4GermStdModAct psi_st
  have hG2_semi : h4IsOpModSemiOn T_s0 W_s0 W_t1 h4GermStdModAct h4GermStdModAct psi_st G2 := by
    refine ⟨fun d0 m1 m2 h1 h2 heq =>
        (hi2.1 d0 _ _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 m1 h1).2) (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 m2 h2).2)
          (hF2_m.1 d0 _ _ (hi1.2.2.2.1 d0 m1 h1).2 (hi1.2.2.2.1 d0 m2 h2).2 (hi1.1 d0 m1 m2 h1 h2 heq).2)).1,
      fun d0 m1 m2 h1 h2 => by
        have ha1 := (hi1.2.2.2.1 d0 m1 h1).2
        have ha2 := (hi1.2.2.2.1 d0 m2 h2).2
        have hf1 := hF2_m.2.2.2 d0 _ ha1
        have hf2 := hF2_m.2.2.2 d0 _ ha2
        exact h4c2_opModEqOn_trans
          (hi2.1 d0 _ _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_add h1 h2)).2)
            (h4c2_opModIsAnalytic_add hf1 hf2)
            (h4c2_opModEqOn_trans
              (hF2_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_add h1 h2)).2
                (h4c2_opModIsAnalytic_add ha1 ha2) (hi1.2.1 d0 m1 m2 h1 h2).2)
              (hF2_m.2.1 d0 _ _ ha1 ha2))).1
          (hi2.2.1 d0 _ _ hf1 hf2).1,
      fun d0 s u hu => by
        have ha := (hi1.2.2.2.1 d0 u hu).2
        have hf := hF2_m.2.2.2 d0 _ ha
        exact h4c2_opModEqOn_trans
          (hi2.1 d0 _ _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_smul s hu)).2)
            (h4c2_opModIsAnalytic_smul s hf)
            (h4c2_opModEqOn_trans
              (hF2_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_smul s hu)).2
                (h4c2_opModIsAnalytic_smul s ha) (hi1.2.2.1 d0 s u hu).2)
              (hF2_m.2.2.1 d0 s _ ha))).1
          (hi2.2.2.1 d0 s _ hf).1,
      hG2_an, fun m d0 Q u hQ hu r pt_a hpt_a => ?_⟩
    obtain ⟨V_w, r_w, U_w, hVwo, hVw_sub, hpt_Vw, hr_w, hrw_z, hrw_th,
      hUwo, hUwc, hUw_sub, hphi2_Uw, hOp_Uw, hLift_w⟩ := hloc_w' pt_a.1 hpt_a.1
    let W_w : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_w ∧ pt.2 ≠ 0}
    have hWw_sub : W_w ⊆ W_t1 := fun pt hpt => ⟨hVw_sub hpt.1, hpt.2⟩
    have hpt_Ww : pt_a ∈ W_w := ⟨hpt_Vw, hpt_a.2⟩
    have hA_an : f1ZIsAnalytic m U_s0 (st1Inv Q) :=
      ((hst1Inv_sl T_s0 U_s0 (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
        (h4c2_isConic_h3Tube V_s0 rZ_s rTh_s) hTs0_sub1 hUs0_o hUs0_c
        (Set.inter_subset_left.trans hUs_U1) (fun _ h => h.2)).2.2.2.2.1 m Q hQ).1
    have hst1A : f1ZEqOn T_s0 (st1 (st1Inv Q)) Q :=
      hst1_r T_s0 (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
        (h4c2_isConic_h3Tube V_s0 rZ_s rTh_s) hTs0_sub1 m Q hQ
    have hGerm_s : opModEqOn W_s0 (h4GermStdModAct Q u) (opStdModAct m d0 Q u) :=
      hH4b2.1.2.2 V_s0 rZ_s rTh_s W_s0 m d0 Q u Metric.isOpen_ball hrZ_s hrTh_s
        hWs0_o (fun pt hpt => ⟨hpt.2, hpt.1⟩) hQ hu
    have hAct_s : opModEqOn W_s0 (iso1 (O1.modAct 0 i (st1Inv Q) (iso1Inv u))) (opStdModAct m d0 Q u) := by
      have h1 := hi1.2.2.2.2.2 U_s0 rZ_s rTh_s hrZ_s hrZ_s_le hrTh_s hrTh_s_le
        hUs0_o hUs0_c (Set.inter_subset_left.trans hUs_U1) hphi1_Us0 m d0 (st1Inv Q) (iso1Inv u)
        hA_an (hi1.2.2.2.1 d0 u hu).2
      have h2 := (hi1.2.2.2.2.1 d0 u hu).2
      intro r0 pt hpt
      rw [h1 r0 pt hpt]
      have hcongr := (hG1.2.2.2.1 V_s0 rZ_s rTh_s Metric.isOpen_ball hrZ_s hrTh_s).2.1
        m (st1 (st1Inv Q)) Q (opModToH3Form d0 (iso1 (iso1Inv u))) (opModToH3Form d0 u)
        hst1A
        (fun k0 qt hqt => by
          have h2p := h2 (d0 - k0) ((qt.1 0, qt.1 1), qt.2)
            ⟨by convert hqt.1 using 1; funext l; fin_cases l <;> rfl, hqt.2⟩
          simpa [opModToH3Form] using h2p)
      by_cases hr0 : r0 ≤ m + d0
      · simp only [opStdModAct, opModOfH3Form, hr0, ↓reduceIte, h4c2_h3Act_eq_g1Act]
        exact hcongr (m + d0 - r0).toNat (![pt.1.1, pt.1.2], pt.2) hpt
      · simp only [opStdModAct, opModOfH3Form, hr0, ↓reduceIte]
    have hact1_an := hStd1_an i U_s0 W_s0 m d0 (st1Inv Q) (iso1Inv u)
      hLift_s0 hA_an (hi1.2.2.2.1 d0 u hu).2
    have hGerm_an : opModIsAnalytic (m + d0) W_s0 (h4GermStdModAct Q u) :=
      h4c2_opModIsAnalytic_congr (hi1.2.2.2.1 (m + d0) _ hact1_an).1
        (h4c2_opModEqOn_trans hAct_s (h4c2_opModEqOn_symm hGerm_s))
    have hiso1_act : opModEqOn W_s0 (iso1Inv (h4GermStdModAct Q u)) (O1.modAct 0 i (st1Inv Q) (iso1Inv u)) :=
      h4c2_opModEqOn_trans
        (hi1.1 (m + d0) _ _ hGerm_an (hi1.2.2.2.1 (m + d0) _ hact1_an).1
          (h4c2_opModEqOn_trans hGerm_s (h4c2_opModEqOn_symm hAct_s))).2
        (hi1.2.2.2.2.1 (m + d0) _ hact1_an).1
    have hPair2_w : OpCompModPair O1 O2 c2.affHom i j W_s0 W_w :=
      ⟨hPair2.1, hPair2.2.1, hPair2.2.2.1, h4c2_isOpen_opCone hVwo,
        fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
        hWw_sub.trans hPair2.2.2.2.2.2.1, fun p hp => hPair2.2.2.2.2.2.2 p (hWw_sub hp)⟩
    have hUw_sub_Wop : U_w ⊆ W_op i j := hUw_sub.trans Set.inter_subset_right
    have hOp2_Uw : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) U_w U_s0 := fun q hq => by
      rw [← hWop_phase i j q (hUw_sub_Wop hq)]; exact hOp_Uw hq
    have hk2A_an : f1ZIsAnalytic m U_w (c2.kOp i j (st1Inv Q)) :=
      ((hc2.2.2.2.2.1 i j U_s0 U_w hUs0_o hUs0_c (Set.inter_subset_left.trans (hUs_U1.trans hU1_sub))
        hUwo hUwc (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).2) hOp2_Uw).2.2.2.2.1 m _ hA_an).1
    have hF2_mw := (hc2.2.2.2.2.2.2.2.1 i j).1 W_s0 W_w hPair2_w
    have hF2_act_w := (hc2.2.2.2.2.2.2.2.1 i j).2.2 U_s0 U_w W_s0 W_w hPair2_w hLift_s0
      (by rw [← hbase0]; exact hLift_w)
      (hUw_sub_Wop.trans fun _ h => (hWop_sub i j h).2) hOp2_Uw m d0 (st1Inv Q) (iso1Inv u)
      hA_an (hi1.2.2.2.1 d0 u hu).2
    rw [← hbase0] at hF2_act_w
    have hF2_u_w : opModIsAnalytic d0 W_w (c2.FMod i j (iso1Inv u)) :=
      h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hVwo)
        (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
        hWw_sub (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 u hu).2)
    have hact_eq_w : opModEqOn W_w
        (c2.FMod i j (iso1Inv (h4GermStdModAct Q u)))
        (O2.modAct x2 j (c2.kOp i j (st1Inv Q)) (c2.FMod i j (iso1Inv u))) :=
      h4c2_opModEqOn_trans
        (hF2_mw.1 (m + d0) _ _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2 hact1_an hiso1_act) hF2_act_w
    have hi2_w := hiso2 V_w hVwo (hVw_sub.trans (hVt1_sub.trans hVt_V2))
    have hst2_eq := hi2_w.2.2.2.2.2 U_w r_w r_w hr_w (hrw_z.trans hrZ_t_le) hr_w (hrw_th.trans hrTh_t_le)
      hUwo hUwc (hUw_sub.trans (Set.inter_subset_left.trans (hUt_sub.trans Set.inter_subset_left)))
      hphi2_Uw m d0 (c2.kOp i j (st1Inv Q)) _ hk2A_an hF2_u_w
    have hpsi_an_w : f1ZIsAnalytic m (h3Tube V_w r_w r_w) (psi_st Q) :=
      ((hst2_sl U_w (h3Tube V_w r_w r_w) hUwo hUwc
        (hUw_sub.trans (Set.inter_subset_left.trans (hUt_sub.trans Set.inter_subset_left)))
        (h4c2_isOpen_h3Tube hVwo r_w r_w) (h4c2_isConic_h3Tube V_w r_w r_w)
        (fun q hq => ⟨hq.1, hVt_V2 (hVt1_sub (hVw_sub hq.2.1)),
          hq.2.2.1.trans_le (hrw_z.trans hrZ_t_le),
          hq.2.2.2.1.trans_le (hrw_th.trans hrTh_t_le),
          hq.2.2.2.2.trans_le (hrw_th.trans hrTh_t_le)⟩)
        hphi2_Uw).2.2.2.2.1 m _ hk2A_an).1
    have hGerm_t := hH4b2.1.2.2 V_w r_w r_w W_w m d0 (psi_st Q) (G2 u) hVwo hr_w hr_w
      (h4c2_isOpen_opCone hVwo) (fun p hp => ⟨hp.2, hp.1⟩) hpsi_an_w
      (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hVwo)
        (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
        hWw_sub (hG2_an d0 u hu))
    have hfin := h4c2_opModEqOn_trans
      (hi2_w.1 (m + d0) _ _ (hF2_mw.2.2.2 (m + d0) _ (hi1.2.2.2.1 (m + d0) _ hGerm_an).2)
        (hStd2_an j U_w W_w m d0 _ _ hLift_w hk2A_an hF2_u_w) hact_eq_w).1
      (h4c2_opModEqOn_trans hst2_eq (h4c2_opModEqOn_symm hGerm_t))
    exact hfin r pt_a hpt_Ww
  -- Two-sided inverse properties of G1Inv
  have hG1Inv_an : ∀ d0 w, opModIsAnalytic d0 W_t1 w → opModIsAnalytic d0 W_s0 (G1Inv w) := fun d0 w hw => by
    have h1 := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all (hi2.2.2.2.1 d0 w hw).2
    rw [zero_add] at h1
    exact (hi1.2.2.2.1 d0 _ (hinv1_m.2.2.2.1 d0 _ h1)).1
  have hG1Inv_l : ∀ d0 u, opModIsAnalytic d0 W_s0 u → opModEqOn W_s0 (G1Inv (G1 u)) u := fun d0 u hu => by
    have ha := (hi1.2.2.2.1 d0 u hu).2
    have hf := hF1_m.2.2.2 d0 _ ha
    have hp := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all hf
    rw [zero_add] at hp
    have h2 := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all
      (hi2.2.2.2.1 d0 _ (hi2.2.2.2.1 d0 _ hp).1).2
    rw [zero_add] at h2
    have heq_pa : opModEqOn W_t1 (O2.modAct x2 j (f1ZAdjoint 0 (P i j)) (iso2Inv (G1 u))) (c1.FMod i j (iso1Inv u)) := by
      have hstep1 := hStd2_c j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) (f1ZAdjoint 0 (P i j)) _ _
        hLift_t_all hPa_an_all hPa_an_all (hi2.2.2.2.1 d0 _ (hi2.2.2.2.1 d0 _ hp).1).2 hp
        (h4c2_f1ZEqOn_refl _ _) (hi2.2.2.2.2.1 d0 _ hp).1
      have hstep2 := h4c2_opModEqOn_symm
        (hStd2_mul j U_t_all W_t1 0 0 d0 (f1ZAdjoint 0 (P i j)) (P i j) _ hLift_t_all hPa_an_all hP_an_all hf)
      have hstep3 := hStd2_c j U_t_all W_t1 0 d0 (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne _ _
        hLift_t_all
        (h4c2_f1ZProd_analytic hF1 hPa_an_all hP_an_all)
        (h4c2_f1ZOne_analytic hUt_all_o hUt_all_c) hf hf
        (h4c2_f1ZEqOn_mono Set.inter_subset_right (hP_ul i j)) (h4c2_opModEqOn_refl _ _)
      have hstep4 := hStd2_one j U_t_all W_t1 d0 _ hLift_t_all hf
      exact h4c2_opModEqOn_trans hstep1 (h4c2_opModEqOn_trans hstep2 (h4c2_opModEqOn_trans hstep3 hstep4))
    have h3 := h4c2_opModEqOn_trans (hinv1_m.1 d0 _ _ h2 hf heq_pa) (hinv1_m.2.2.2.2.1 d0 _ ha)
    exact h4c2_opModEqOn_trans (hi1.1 d0 _ _ (hinv1_m.2.2.2.1 d0 _ h2) ha h3).1 (hi1.2.2.2.2.1 d0 u hu).2
  have hG1Inv_r : ∀ d0 w, opModIsAnalytic d0 W_t1 w →
      opModIsAnalytic d0 W_s0 (G1Inv w) ∧ opModEqOn W_t1 (G1 (G1Inv w)) w := fun d0 w hw => by
    refine ⟨hG1Inv_an d0 w hw, ?_⟩
    have hb := (hi2.2.2.2.1 d0 w hw).2
    have hpa := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb
    rw [zero_add] at hpa
    have hinv_a := hinv1_m.2.2.2.1 d0 _ hpa
    have h1 := h4c2_opModEqOn_trans
      (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ (hi1.2.2.2.1 d0 _ hinv_a).1).2 hinv_a (hi1.2.2.2.2.1 d0 _ hinv_a).1)
      (hinv1_m.2.2.2.2.2 d0 _ hpa)
    have h2 := hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _ hLift_t_all hP_an_all hP_an_all
      (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (hi1.2.2.2.1 d0 _ hinv_a).1).2) hpa (h4c2_f1ZEqOn_refl _ _) h1
    have h3 := h4c2_opModEqOn_symm
      (hStd2_mul j U_t_all W_t1 0 0 d0 (P i j) (f1ZAdjoint 0 (P i j)) _ hLift_t_all hP_an_all hPa_an_all hb)
    have h4 := hStd2_c j U_t_all W_t1 0 d0 (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne _ _
      hLift_t_all
      (h4c2_f1ZProd_analytic hF1 hP_an_all hPa_an_all)
      (h4c2_f1ZOne_analytic hUt_all_o hUt_all_c) hb hb
      (h4c2_f1ZEqOn_mono Set.inter_subset_right (hP_ur i j)) (h4c2_opModEqOn_refl _ _)
    have h5 := hStd2_one j U_t_all W_t1 d0 _ hLift_t_all hb
    have hpa2 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all
      (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ (hi1.2.2.2.1 d0 _ hinv_a).1).2)
    rw [zero_add] at hpa2
    exact h4c2_opModEqOn_trans
      (hi2.1 d0 _ _ hpa2 hb (h4c2_opModEqOn_trans h2 (h4c2_opModEqOn_trans h3 (h4c2_opModEqOn_trans h4 h5)))).1
      (hi2.2.2.2.2.1 d0 w hw).2
  have hG1Inv_c : ∀ d0 m1 m2, opModIsAnalytic d0 W_t1 m1 → opModIsAnalytic d0 W_t1 m2 →
      opModEqOn W_t1 m1 m2 → opModEqOn W_s0 (G1Inv m1) (G1Inv m2) := fun d0 m1 m2 h1 h2 heq => by
    have hb1 := (hi2.2.2.2.1 d0 m1 h1).2
    have hb2 := (hi2.2.2.2.1 d0 m2 h2).2
    have hp1 := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb1
    have hp2 := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb2
    rw [zero_add] at hp1 hp2
    exact (hi1.1 d0 _ _ (hinv1_m.2.2.2.1 d0 _ hp1) (hinv1_m.2.2.2.1 d0 _ hp2)
      (hinv1_m.1 d0 _ _ hp1 hp2 (hStd2_c j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) (f1ZAdjoint 0 (P i j)) _ _
        hLift_t_all hPa_an_all hPa_an_all hb1 hb2 (h4c2_f1ZEqOn_refl _ _) (hi2.1 d0 m1 m2 h1 h2 heq).2))).1
  have hG1Inv_sm : ∀ d0 (s : ℂ) w, opModIsAnalytic d0 W_t1 w →
      opModEqOn W_s0 (G1Inv (opModSmul s w)) (opModSmul s (G1Inv w)) := fun d0 s w hw => by
    have hb := (hi2.2.2.2.1 d0 w hw).2
    have hp := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb
    rw [zero_add] at hp
    have hps := hStd2_an j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all
      (hi2.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_smul s hw)).2
    rw [zero_add] at hps
    have h1 := h4c2_opModEqOn_trans
      (hStd2_c j U_t_all W_t1 0 d0 (f1ZAdjoint 0 (P i j)) (f1ZAdjoint 0 (P i j)) _ _
        hLift_t_all hPa_an_all hPa_an_all (hi2.2.2.2.1 d0 _ (h4c2_opModIsAnalytic_smul s hw)).2
        (h4c2_opModIsAnalytic_smul s hb) (h4c2_f1ZEqOn_refl _ _) (hi2.2.2.1 d0 s w hw).2)
      (hStd2_msmul j U_t_all W_t1 0 d0 s (f1ZAdjoint 0 (P i j)) _ hLift_t_all hPa_an_all hb)
    have h2 := h4c2_opModEqOn_trans (hinv1_m.1 d0 _ _ hps (h4c2_opModIsAnalytic_smul s hp) h1)
      (hinv1_m.2.2.1 d0 s _ hp)
    exact h4c2_opModEqOn_trans
      (hi1.1 d0 _ _ (hinv1_m.2.2.2.1 d0 _ hps) (h4c2_opModIsAnalytic_smul s (hinv1_m.2.2.2.1 d0 _ hp)) h2).1
      (hi1.2.2.1 d0 s _ (hinv1_m.2.2.2.1 d0 _ hp)).1
  -- Nonvanishing principal symbol of G1 opModGen0 via h4c2_opModIsAnalytic_drop
  have hG1_ne : ∃ pt0 ∈ W_t1, opModPrincipal 0 (G1 opModGen0) pt0.1 pt0.2 ≠ 0 := by
    by_contra hno
    push Not at hno
    have hgen0 : opModIsAnalytic 0 W_s0 opModGen0 := h4c2_opModGen0_analytic hWs0_o hWs0_c
    have hdrop : opModIsAnalytic (-1) W_t1 (G1 opModGen0) :=
      h4c2_opModIsAnalytic_drop (hG1_an 0 opModGen0 hgen0) hno
    have hinv_m1 : opModIsAnalytic (-1) W_s0 (G1Inv (G1 opModGen0)) := hG1Inv_an (-1) _ hdrop
    have h0_val : G1Inv (G1 opModGen0) 0 q0 1 = 0 :=
      hinv_m1.1 0 (by omega) (q0, (1 : ℂ)) ⟨Metric.mem_ball_self hr_s0, one_ne_zero⟩
    have h1_val := hG1Inv_l 0 opModGen0 hgen0 0 (q0, (1 : ℂ)) ⟨Metric.mem_ball_self hr_s0, one_ne_zero⟩
    rw [h0_val] at h1_val
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [opModGen0] using h1_val.symm)
  -- Apply End(ℳ_0) = ℂ (h4c2_end_mod0_const)
  obtain ⟨c_sc, hc_sc⟩ := h4c2_end_mod0_const hG1 hH4b2 Metric.isOpen_ball
    (convex_ball (![q0.1, q0.2] : H3ModQ) r_s0).isPreconnected ⟨![q0.1, q0.2], Metric.mem_ball_self hr_s0⟩
    hVt1_o hrZ_s hrTh_s hG1_semi hG2_semi hG1Inv_l hG1Inv_r hG1Inv_c hG1Inv_sm hG1_ne
  -- Unconjugate to obtain c2.FMod i j w = c_sc • O2.modAct x2 j (P i j) (c1.FMod i j w) on W_t1
  have hF_prop : ∀ (d0 : ℤ) (w : OpModSec), opModIsAnalytic d0 W_s0 w →
      opModEqOn W_t1 (c2.FMod i j w) (opModSmul c_sc (O2.modAct x2 j (P i j) (c1.FMod i j w))) := by
    intro d0 w hw
    have hu := (hi1.2.2.2.1 d0 w hw).1
    have hsc := hc_sc d0 (iso1 w) hu
    have hF2w_eq : opModEqOn W_t1 (G2 (iso1 w)) (iso2 (c2.FMod i j w)) :=
      (hi2.1 d0 _ _ (hF2_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ hu).2) (hF2_m.2.2.2 d0 w hw)
        (hF2_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ hu).2 hw (hi1.2.2.2.2.1 d0 w hw).1)).1
    have hPF1_an : opModIsAnalytic d0 W_t1 (O2.modAct x2 j (P i j) (c1.FMod i j w)) := by
      have h1 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all (hF1_m.2.2.2 d0 w hw)
      rwa [zero_add] at h1
    have hPF1_iso_an : opModIsAnalytic d0 W_t1 (O2.modAct x2 j (P i j) (c1.FMod i j (iso1Inv (iso1 w)))) := by
      have h1 := hStd2_an j U_t_all W_t1 0 d0 (P i j) _ hLift_t_all hP_an_all
        (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ hu).2)
      rwa [zero_add] at h1
    have hG1w_eq : opModEqOn W_t1 (G1 (iso1 w)) (iso2 (O2.modAct x2 j (P i j) (c1.FMod i j w))) :=
      (hi2.1 d0 _ _ hPF1_iso_an hPF1_an
        (hStd2_c j U_t_all W_t1 0 d0 (P i j) (P i j) _ _ hLift_t_all hP_an_all hP_an_all
          (hF1_m.2.2.2 d0 _ (hi1.2.2.2.1 d0 _ hu).2) (hF1_m.2.2.2 d0 w hw) (h4c2_f1ZEqOn_refl _ _)
          (hF1_m.1 d0 _ _ (hi1.2.2.2.1 d0 _ hu).2 hw (hi1.2.2.2.2.1 d0 w hw).1))).1
    have hIso_eq : opModEqOn W_t1 (iso2 (c2.FMod i j w))
        (opModSmul c_sc (iso2 (O2.modAct x2 j (P i j) (c1.FMod i j w)))) :=
      h4c2_opModEqOn_trans (h4c2_opModEqOn_symm hF2w_eq)
        (h4c2_opModEqOn_trans hsc fun r pt hpt => by
          simp only [opModSmul]; rw [hG1w_eq r pt hpt])
    exact h4c2_opModEqOn_trans
      (h4c2_opModEqOn_symm (hi2.2.2.2.2.1 d0 _ (hF2_m.2.2.2 d0 w hw)).1)
      (h4c2_opModEqOn_trans
        (hi2.1 d0 _ _ (hi2.2.2.2.1 d0 _ (hF2_m.2.2.2 d0 w hw)).1
          (h4c2_opModIsAnalytic_smul c_sc (hi2.2.2.2.1 d0 _ hPF1_an).1) hIso_eq).2
        (h4c2_opModEqOn_trans
          (hi2.2.2.1 d0 c_sc _ (hi2.2.2.2.1 d0 _ hPF1_an).1).2
          fun r pt hpt => by simp only [opModSmul]; rw [(hi2.2.2.2.2.1 d0 _ hPF1_an).1 r pt hpt]))
  -- Determine c_sc = 1 from Clause (6) framing + O2 Clause (2i)
  have hc_eq_one : c_sc = 1 := by
    let v0 : OpModSec := opModSmul (O1.coneFrame 0 * O1.skyFrame 0 i q0) opModGen0
    have hv0_an : opModIsAnalytic 0 W_s0 v0 :=
      h4c2_opModIsAnalytic_smul _ (h4c2_opModGen0_analytic hWs0_o hWs0_c)
    have hEq0 := hF_prop 0 v0 hv0_an 0 (q0', (1 : ℂ)) ⟨hq0'_Vt1, one_ne_zero⟩
    have hP_strip := hStd2_unit j U_t_all W_t1 (P i j) (c1.FMod i j v0)
      hLift_t_all hP_an_all (h4c2_f1FirstUnitClass_mono Set.inter_subset_right (hP_unit i j))
      (hF1_m.2.2.2 0 v0 hv0_an)
      (q0', (1 : ℂ)) ⟨hq0'_Vt1, one_ne_zero⟩
    change opModPrincipal 0 (c2.FMod i j v0) q0' 1 =
        c_sc * opModPrincipal 0 (O2.modAct x2 j (P i j) (c1.FMod i j v0)) q0' 1 at hEq0
    rw [hP_strip] at hEq0
    obtain ⟨hF1_fr, hF1_ev, _, hF1_val⟩ := hc1.2.2.2.2.2.2.2.2.2
    obtain ⟨hF2_fr, hF2_ev, _, hF2_val⟩ := hc2.2.2.2.2.2.2.2.2.2
    have hF1_0 := hF1_ev.self_of_nhds
    have hF2_0 := hF2_ev.self_of_nhds
    have hIn1_0 : AtlasInChart O1.OY (O1.Q 0 σ.1 σ.2 q0) i := hq0_dsrc.2.1
    have hy0_V1 : atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q0) i ∈ c1.affHom.Vsrc i := hq0_dsrc.2.2.1
    have hmaps0_2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f
        (O1.Q 0 σ.1 σ.2 q0) (O2.Q (c2.affHom.base 0) τ.1 τ.2 q0') := by
      rw [← hbase0]; exact (hW_maps _ _ (hW_nbhd.2 _ ⟨σ.1, σ.2, q0, rfl⟩)).mp hmaps0
    have hy0_V2 : atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q0) i ∈ c2.affHom.Vsrc i :=
      hc2.2.2.1 σ.1 σ.2 q0 i hIn1_0
    have hv1 := hF1_val i j q0 q0' hIn1_0 hy0_V1 hmaps0 hq0'_dtgt
    have hv2 := hF2_val i j q0 q0' hIn1_0 hy0_V2 hmaps0_2 (hP2.2.2.2.2.2.1 hq0'_Wt)
    rw [hF1_0.2.2.2] at hv1
    rw [hF2_0.2.2.2, ← hbase0] at hv2
    -- Show c2.affHom.unit i j y0 = c1.affHom.unit i j y0 via hWop_coord_unit at (q0', 1)
    have hq0'_Wop : f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q0') j) 1 ∈ W_op i j :=
      (hWt_sub hq0'_Wt).2
    have hunit_eq : c2.affHom.unit i j (atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q0) i) =
        c1.affHom.unit i j (atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q0) i) := by
      have h1 := (hWop_coord_unit i j _ hq0'_Wop).2
      have hy0'_V1 : atlasCoord O2.phiY (O2.Q x2 τ.1 τ.2 q0') j ∈ c1.affHom.Vtgt j := by
        have h2 := hq0'_dtgt.1.2.2.2.1
        rwa [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] at h2
      have hinv1_0 := h4c2_atlasMapsTo_coord hAt2 hAt1 hc1.1.2.2.2.2.2.2.2.1
        hq0'_dtgt.1.2.1 hy0'_V1 hIn1_0 ((hbij1 _ _).mp hmaps0)
      rwa [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero, hinv1_0.2] at h1
    rw [hv1, hv2, hunit_eq] at hEq0
    have hu1_ne : c1.affHom.unit i j (atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q0) i) ≠ 0 := by
      have hfwd1_0 := h4c2_atlasMapsTo_coord hAt1 hAt2 hc1.1.2.2.2.2.2.2.1
        hIn1_0 hy0_V1 hq0'_dtgt.1.2.1 hmaps0
      exact (hc1.1.2.2.2.2.2.2.2.2.2.2.2.1 i _ j hy0_V1 hfwd1_0.1).1
    have hsky2_ne : O2.skyFrame x2 j q0' ≠ 0 :=
      (hStd2_sky j (q0', (1 : ℂ)) hq0'_dtgt.1.1).2
    have hfac_ne : (c1.affHom.unit i j (atlasCoord O1.phiY (O1.Q 0 σ.1 σ.2 q0) i))⁻¹ *
        (O2.coneFrame x2 * O2.skyFrame x2 j q0') ≠ 0 :=
      mul_ne_zero (inv_ne_zero hu1_ne) (mul_ne_zero hF1_0.2.1 hsky2_ne)
    exact mul_right_cancel₀ hfac_ne (by simpa [one_mul] using hEq0.symm)
  have hfin := hF_prop d v (h4c2_opModIsAnalytic_mono hWs0_o hWs0_c hWs0_sub hv) k pt' ⟨hq0'_Vt1, hpt'_ne⟩
  rw [hc_eq_one] at hfin
  simpa [opModSmul] using hfin

private lemma h4c2_part1a_top_eq
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (c1 c2 : OpPhysicalComparison ι κ)
    (hc1 : IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1)
    (hc2 : IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2)
    (W_op : ι → κ → Set F1PhasePt) (P : ι → κ → F1ZSym)
    (hWop_o : ∀ i j, IsOpen (W_op i j))
    (hWop_c : ∀ i j, f1IsConic (W_op i j))
    (hWop_sub : ∀ i j, W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j)
    (hWop_g1 : ∀ i j, W_op i j ⊆ opCompDgood O1 O2 c1.affHom i j)
    (hWop_g2 : ∀ i j, W_op i j ⊆ opCompDgood O1 O2 c2.affHom i j)
    (hWop_phase : ∀ i j, ∀ q ∈ W_op i j,
      opCompPhaseMap O1 c1.affHom i j q = opCompPhaseMap O1 c2.affHom i j q)
    (hP_an : ∀ i j, f1ZIsAnalytic 0 (W_op i j) (P i j))
    (hP_unit : ∀ i j, f1FirstUnitClass (W_op i j) (P i j))
    (hP_ul : ∀ i j, f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 (P i j)) (P i j)) f1ZOne)
    (hP_ur : ∀ i j, f1ZEqOn (W_op i j) (f1ZProd 0 0 (P i j) (f1ZAdjoint 0 (P i j))) f1ZOne)
    (hP_conj : ∀ i j (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
      Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (c2.kOp i j A)
          (f1ZProd m 0 (f1ZProd 0 m (P i j) (c1.kOp i j A)) (f1ZAdjoint 0 (P i j))))
    (i1 i2 : ι) (j1 j2 : κ) :
    let W_ov : Set F1PhasePt :=
      {q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 ∩ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 |
        q ∈ W_op i1 j1 ∧
        f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2}
    f1ZEqOn W_ov
      (f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2)))
      (f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2)) := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
  have hDarb1 := hO1.2.2.2.1
  have hDarb2 := hO2.2.2.2.1
  have hUOp1o := hO1.1.1
  have hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector :=
    fun j => ⟨(hO2.1.1 j).1, (hO2.1.1 j).2, (hO2.2.2.2.2.1 j).1⟩
  have hOOp2_sub : ∀ a b, O2.OOp a b ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.OOp a b) (O2.OY a b) :=
    fun a b => ⟨(hO2.1.2.1 a b).2.2.trans (hO2.2.2.2.2.1 a).1, (hO2.2.2.2.2.2.1 a b).1⟩
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hc1.1.2.2.2.2.2.2.2.2.1 p q, hc1.1.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hgood1 := fun i j => h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2 hUOp1o hUOp2o
    hc1.1.2.2.2.2.1.1 hc1.1.2.2.2.2.2.1.1 hc1.1.2.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.2.1 hbij1
    (fun a b => (hc1.1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hc1.1.2.2.2.2.2.2.2.2.2.2.2.1 i j
  intro W_ov
  -- Characterize W_ov as conic open subset of O2.OOp j1 j2
  have hWov_eq : W_ov = {q ∈ O2.OOp j1 j2 |
      q ∈ W_op i1 j1 ∧ f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q ∈ W_op i2 j2 ∧
      opCompPhaseMap O1 c1.affHom i1 j1 q ∈ O1.OOp i1 i2} := by
    ext q; constructor
    · intro ⟨⟨hq1, _⟩, hqW1, hqW2⟩
      exact ⟨hq1.1, hqW1, hqW2, hq1.2.2.2.2.2.1⟩
    · rintro ⟨hqO2, hqW1, hqW2, hqO1⟩
      have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hqO2
      have hy1'_oy : f1PhaseToContact q ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hqO2
      have hcy2_ne : O2.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
        have hmul := hCon2.1.2.2 j1 j2 j1 _ hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
        rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
        intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
      have hp2c_2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
          O2.phiY j1 j2 (f1PhaseToContact q) :=
        h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
      have h1 : q ∈ opCompDov O1 O2 c1.affHom i1 i2 j1 j2 :=
        ⟨hqO2, (hWop_g1 i1 j1 hqW1).1.2.1, hp2c_2 ▸ (hWop_g1 i2 j2 hqW2).1.2.1, (hWop_g1 i1 j1 hqW1).1.2.2.1,
          hp2c_2 ▸ (hWop_g1 i2 j2 hqW2).1.2.2.1, hqO1, (hWop_g1 i2 j2 hqW2).1.2.2.2⟩
      have h2 : q ∈ opCompDov O1 O2 c2.affHom i1 i2 j1 j2 :=
        ⟨hqO2, (hWop_g2 i1 j1 hqW1).1.2.1, hp2c_2 ▸ (hWop_g2 i2 j2 hqW2).1.2.1, (hWop_g2 i1 j1 hqW1).1.2.2.1,
          hp2c_2 ▸ (hWop_g2 i2 j2 hqW2).1.2.2.1, hWop_phase i1 j1 q hqW1 ▸ hqO1, (hWop_g2 i2 j2 hqW2).1.2.2.2⟩
      exact ⟨⟨h1, h2⟩, hqW1, hqW2⟩
  have hcs2_cont : ContinuousOn (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (O2.OOp j1 j2) := by
    have hphi_an := hC2a.1.2.1 P9Pt 5 (O2.OY j1 j2) (O2.phiY j1 j2) (hAt2.2.1 j1 j2).1 (hAt2.2.2.2.1 j1 j2)
    have hcy_an := hC2a.1.1 P9Pt (O2.OY j1 j2) (O2.cY j1 j2) (hAt2.2.1 j1 j2).1 (hCon2.1.1 j1 j2)
    have hcy_ne : ∀ y ∈ O2.OY j1 j2, O2.cY j1 j2 y ≠ 0 := fun y hy => by
      have hmul := hCon2.1.2.2 j1 j2 j1 y hy (hAt2.2.2.2.2.1 j1 j2 hy)
      rw [hCon2.1.2.1 j1 y ((hAt2.2.1 j1 j2).2 hy)] at hmul
      intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
    exact (h4c2_f1ContactSymplect_analytic hC2a (hAt2.2.1 j1 j2).1 hphi_an hcy_an hcy_ne).continuousOn.mono
      fun q hq => ⟨(hOOp2_sub j1 j2).1 hq, (hOOp2_sub j1 j2).2 hq⟩
  have hcs1_cont : ContinuousOn (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)) (O1.OOp i1 i2) := by
    have hphi_an := hC2a.1.2.1 P9Pt 5 (O1.OY i1 i2) (O1.phiY i1 i2) (hAt1.2.1 i1 i2).1 (hAt1.2.2.2.1 i1 i2)
    have hcy_an := hC2a.1.1 P9Pt (O1.OY i1 i2) (O1.cY i1 i2) (hAt1.2.1 i1 i2).1 (hCon1.1.1 i1 i2)
    have hcy_ne : ∀ y ∈ O1.OY i1 i2, O1.cY i1 i2 y ≠ 0 := fun y hy => by
      have hmul := hCon1.1.2.2 i1 i2 i1 y hy (hAt1.2.2.2.2.1 i1 i2 hy)
      rw [hCon1.1.2.1 i1 y ((hAt1.2.1 i1 i2).2 hy)] at hmul
      intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
    exact (h4c2_f1ContactSymplect_analytic hC2a (hAt1.2.1 i1 i2).1 hphi_an hcy_an hcy_ne).continuousOn.mono
      fun q hq => ⟨(hO1.2.2.2.2.1 i1).1 ((hO1.1.2.1 i1 i2).2.2 hq), (hO1.2.2.2.2.2.1 i1 i2).1 hq⟩
  have hWov_o : IsOpen W_ov := by
    rw [hWov_eq]
    have h1 : IsOpen (O2.OOp j1 j2 ∩ W_op i1 j1) := (hO2.1.2.1 j1 j2).1.inter (hWop_o i1 j1)
    have h2 : IsOpen ((O2.OOp j1 j2 ∩ W_op i1 j1) ∩
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) ⁻¹' W_op i2 j2) :=
      (hcs2_cont.mono Set.inter_subset_left).isOpen_inter_preimage h1 (hWop_o i2 j2)
    have h3 : IsOpen (((O2.OOp j1 j2 ∩ W_op i1 j1) ∩
        (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) ⁻¹' W_op i2 j2) ∩
        (opCompPhaseMap O1 c1.affHom i1 j1) ⁻¹' O1.OOp i1 i2) :=
      ((hgood1 i1 j1).2.2.1.mono fun _ h => hWop_g1 i1 j1 h.1.2).isOpen_inter_preimage h2 (hO1.1.2.1 i1 i2).1
    convert h3 using 1; ext q; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]; tauto
  have hWov_c : f1IsConic W_ov := by
    intro q hq c hc
    rw [hWov_eq] at hq ⊢
    refine ⟨(hO2.1.2.1 j1 j2).2.1 q hq.1 c hc, hWop_c i1 j1 q hq.2.1 c hc, ?_, ?_⟩
    · rw [h4c2_f1ContactSymplect_smul _ _ q hc]; exact hWop_c i2 j2 _ hq.2.2.1 c hc
    · rw [(hgood1 i1 j1).2.2.2.1 q (hWop_g1 i1 j1 hq.2.1) c hc]; exact (hO1.1.2.1 i1 i2).2.1 _ hq.2.2.2 c hc
  have hWov_sec : W_ov ⊆ f1ConicSector := fun _ h => (hOOp2_sub j1 j2).1 h.1.1.1
  let Φ_ov : F1PhasePt → F1PhasePt := fun q =>
    opCompPhaseMap O1 c1.affHom i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)
  let ψ_mid : F1ZSym → F1ZSym := fun A => O2.phiOp j1 j2 (c1.kOp i2 j2 A)
  let Q1 : F1ZSym := f1ZProd 0 0 (c2.TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (P i2 j2))
  let Q2 : F1ZSym := f1ZProd 0 0 (P i1 j1) (c1.TOp i1 i2 j1 j2)
  -- Overlap phase compatibility on W_ov
  have hOv_comm : ∀ q ∈ W_ov,
      f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 c1.affHom i1 j1 q) = Φ_ov q := by
    intro q hq
    have hq0 : q.2 0 ≠ 0 := (hOOp2_sub j1 j2).1 hq.1.1.1
    have hy1'_oy : f1PhaseToContact q ∈ O2.OY j1 j2 := (hOOp2_sub j1 j2).2 hq.1.1.1
    have hcy2_ne : O2.cY j1 j2 (f1PhaseToContact q) ≠ 0 := by
      have hmul := hCon2.1.2.2 j1 j2 j1 _ hy1'_oy (hAt2.2.2.2.2.1 j1 j2 hy1'_oy)
      rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hy1'_oy)] at hmul
      intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul.symm
    have hp2c_2 : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q) =
        O2.phiY j1 j2 (f1PhaseToContact q) :=
      h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne) hq0)
    exact h4c2_opCompPhaseMap_overlap hAt1 hAt2 hCon1 hCon2 hOOp2_sub
      (fun a => (hc1.1.2.2.2.2.1.1 a).2) (fun b => (hc1.1.2.2.2.2.2.1.1 b).2)
      hc1.1.2.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.2.1 hbij1
      (fun a1 a2 b1 b2 y y2 h1 h2 h3 h4 h5 => (hc1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 a1 a2 b1 b2 y y2 h1 h2 h3 h4 h5).1)
      hq.1.1 (hWop_g1 i1 j1 hq.2.1).2 (hp2c_2 ▸ (hWop_g1 i2 j2 hq.2.2).2) ((hgood1 i1 j1).2.2.2.2.1 q (hWop_g1 i1 j1 hq.2.1)).2.2
  -- Sheaf-locality of ψ_mid : O1.UOp i2 → W_ov over Φ_ov
  have hψ_mid_sl : f1IsSheafLocalOpMap (O1.UOp i2) W_ov ψ_mid Φ_ov :=
    h4c2_f1IsSheafLocalOpMap_comp' (D2 := W_op i2 j2)
      (hWop_o i2 j2) (hWop_c i2 j2)
      ((hgood1 i2 j2).2.2.1.mono (hWop_g1 i2 j2))
      (fun q hq c hc => (hgood1 i2 j2).2.2.2.1 q (hWop_g1 i2 j2 hq) c hc)
      (fun _ h => h.2.2)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
        hc1.2.2.2.2.1 i2 j2 Vs Vt hVso hVsc hVs hVto hVtc
          (hVt.trans fun _ h => (hWop_sub i2 j2 h).1) hmap)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
        hO2.2.1 j1 j2 Vs Vt hVso hVsc (hVs.trans fun _ h => (hWop_sub i2 j2 h).1.1)
          hVto hVtc (hVt.trans fun _ h => h.1.1.1) hmap)
  -- Unitarity & analyticity of Q1 and Q2 on W_ov
  have hP1_an : f1ZIsAnalytic 0 W_ov (P i1 j1) :=
    h4c2_f1ZIsAnalytic_mono hWov_o hWov_c (fun _ h => h.2.1) (hP_an i1 j1)
  have hP1a_an : f1ZIsAnalytic 0 W_ov (f1ZAdjoint 0 (P i1 j1)) :=
    h4c2_f1ZAdjoint_analytic hF1 hP1_an
  have hT1_an : f1ZIsAnalytic 0 W_ov (c1.TOp i1 i2 j1 j2) :=
    h4c2_f1ZIsAnalytic_mono hWov_o hWov_c (fun _ h => h.1.1) (hc1.2.2.2.2.2.1 i1 i2 j1 j2).1
  have hT1a_an : f1ZIsAnalytic 0 W_ov (f1ZAdjoint 0 (c1.TOp i1 i2 j1 j2)) :=
    h4c2_f1ZAdjoint_analytic hF1 hT1_an
  have hT2_an : f1ZIsAnalytic 0 W_ov (c2.TOp i1 i2 j1 j2) :=
    h4c2_f1ZIsAnalytic_mono hWov_o hWov_c (fun _ h => h.1.2) (hc2.2.2.2.2.2.1 i1 i2 j1 j2).1
  have hT2a_an : f1ZIsAnalytic 0 W_ov (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2)) :=
    h4c2_f1ZAdjoint_analytic hF1 hT2_an
  have hloc_phi2 := hO2.2.1 j1 j2 (W_op i2 j2) W_ov (hWop_o i2 j2) (hWop_c i2 j2)
    (fun _ h => (hWop_sub i2 j2 h).1.1) hWov_o hWov_c (fun _ h => h.1.1.1) (fun _ h => h.2.2)
  have hphiP2_an : f1ZIsAnalytic 0 W_ov (O2.phiOp j1 j2 (P i2 j2)) :=
    (hloc_phi2.2.2.2.2.1 0 (P i2 j2) (hP_an i2 j2)).1
  have hphiP2a_an : f1ZIsAnalytic 0 W_ov (f1ZAdjoint 0 (O2.phiOp j1 j2 (P i2 j2))) :=
    h4c2_f1ZAdjoint_analytic hF1 hphiP2_an
  have hphiP2_unit : f1FirstUnitClass W_ov (O2.phiOp j1 j2 (P i2 j2)) :=
    h4c2_f1FirstUnitClass_localOp hloc_phi2 (fun _ h => h.2.2) (hP_an i2 j2) (hP_unit i2 j2)
  have hphiP2_ul : f1ZEqOn W_ov (f1ZProd 0 0 (f1ZAdjoint 0 (O2.phiOp j1 j2 (P i2 j2))) (O2.phiOp j1 j2 (P i2 j2))) f1ZOne := by
    have hP2a := h4c2_f1ZAdjoint_analytic hF1 (hP_an i2 j2)
    have h1 := h4c2_f1ZProd_congr hWov_o 0 0 (h4c2_f1ZEqOn_symm (hloc_phi2.2.2.2.2.2.2 0 _ (hP_an i2 j2)))
      (h4c2_f1ZEqOn_refl W_ov (O2.phiOp j1 j2 (P i2 j2)))
    have h2 := h4c2_f1ZEqOn_symm (hloc_phi2.2.2.2.2.2.1 0 0 _ _ hP2a (hP_an i2 j2))
    have h3 := hloc_phi2.1 _ _ (hP_ul i2 j2)
    exact h4c2_f1ZEqOn_trans h1 (h4c2_f1ZEqOn_trans h2 (h4c2_f1ZEqOn_trans h3 hloc_phi2.2.1))
  have hphiP2_ur : f1ZEqOn W_ov (f1ZProd 0 0 (O2.phiOp j1 j2 (P i2 j2)) (f1ZAdjoint 0 (O2.phiOp j1 j2 (P i2 j2)))) f1ZOne := by
    have hP2a := h4c2_f1ZAdjoint_analytic hF1 (hP_an i2 j2)
    have h1 := h4c2_f1ZProd_congr hWov_o 0 0 (h4c2_f1ZEqOn_refl W_ov (O2.phiOp j1 j2 (P i2 j2)))
      (h4c2_f1ZEqOn_symm (hloc_phi2.2.2.2.2.2.2 0 _ (hP_an i2 j2)))
    have h2 := h4c2_f1ZEqOn_symm (hloc_phi2.2.2.2.2.2.1 0 0 _ _ (hP_an i2 j2) hP2a)
    have h3 := hloc_phi2.1 _ _ (hP_ur i2 j2)
    exact h4c2_f1ZEqOn_trans h1 (h4c2_f1ZEqOn_trans h2 (h4c2_f1ZEqOn_trans h3 hloc_phi2.2.1))
  have hQ1_an : f1ZIsAnalytic 0 W_ov Q1 := h4c2_f1ZProd_analytic hF1 hT2_an hphiP2_an
  have hQ2_an : f1ZIsAnalytic 0 W_ov Q2 := h4c2_f1ZProd_analytic hF1 hP1_an hT1_an
  have hQ1_unit : f1FirstUnitClass W_ov Q1 :=
    h4c2_f1ZProd_firstUnit (h4c2_f1FirstUnitClass_mono (fun _ h => h.1.2) (hc2.2.2.2.2.2.1 i1 i2 j1 j2).2.1) hphiP2_unit
  have hQ2_unit : f1FirstUnitClass W_ov Q2 :=
    h4c2_f1ZProd_firstUnit (h4c2_f1FirstUnitClass_mono (fun _ h => h.2.1) (hP_unit i1 j1))
      (h4c2_f1FirstUnitClass_mono (fun _ h => h.1.1) (hc1.2.2.2.2.2.1 i1 i2 j1 j2).2.1)
  have hQ1_u := h4c2_f1ZProd_unitary hF1 hWov_o hT2_an hphiP2_an
    (h4c2_f1ZEqOn_mono (fun _ h => h.1.2) (hc2.2.2.2.2.2.1 i1 i2 j1 j2).2.2.1)
    (h4c2_f1ZEqOn_mono (fun _ h => h.1.2) (hc2.2.2.2.2.2.1 i1 i2 j1 j2).2.2.2.1)
    hphiP2_ul hphiP2_ur
  have hQ2_u := h4c2_f1ZProd_unitary hF1 hWov_o hP1_an hT1_an
    (h4c2_f1ZEqOn_mono (fun _ h => h.2.1) (hP_ul i1 j1))
    (h4c2_f1ZEqOn_mono (fun _ h => h.2.1) (hP_ur i1 j1))
    (h4c2_f1ZEqOn_mono (fun _ h => h.1.1) (hc1.2.2.2.2.2.1 i1 i2 j1 j2).2.2.1)
    (h4c2_f1ZEqOn_mono (fun _ h => h.1.1) (hc1.2.2.2.2.2.1 i1 i2 j1 j2).2.2.2.1)
  -- Apply universal uniqueness of normalized unitary intertwiners (T_h_4c2a Clause 5)
  refine hC2a.2.2.2.2.1 (O1.UOp i2) W_ov Φ_ov ψ_mid Q1 Q2
    (hUOp1o i2).1 (hUOp1o i2).2 (hO1.2.2.2.2.1 i2).1
    hWov_o hWov_c hWov_sec
    (fun q0 hq0 => h4c2_opCompDov_local_darboux hC2a hAt1 hAt2 hCon2 hDarb1 hDarb2 hUOp1o hUOp2o
      hOOp2_sub hc1.1.2.2.2.2.1.1 hc1.1.2.2.2.2.2.1.1 hc1.1.2.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.2.1 hbij1
      (fun a b => (hc1.1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hc1.1.2.2.2.2.2.2.2.2.2.2.2.1
      hWov_o hWov_c (fun _ h => h.1.1.1) (fun _ h => hWop_g1 i2 j2 h.2.2) q0 hq0)
    hψ_mid_sl hQ1_an hQ1_unit hQ1_u.1 hQ1_u.2 hQ2_an hQ2_unit hQ2_u.1 ?_
  -- Verify Ad(Q1)(ψ_mid A) = Ad(Q2)(ψ_mid A) on every conic open sub-pair (V_src, V_tgt)
  intro Vs Vt hVso hVsc hVs hVto hVtc hVt hmap m A hA
  have hVt_sec : Vt ⊆ f1ConicSector := hVt.trans hWov_sec
  have hψA_an : f1ZIsAnalytic m Vt (ψ_mid A) :=
    ((hψ_mid_sl Vs Vt hVso hVsc hVs hVto hVtc hVt hmap).2.2.2.2.1 m A hA).1
  -- Side 2: Ad(Q2)(ψ_mid A) = c2.kOp i1 j1 (O1.phiOp i1 i2 A)
  let V_mid1 : Set F1PhasePt := {z ∈ O1.OOp i1 i2 | f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) z ∈ Vs}
  have hVm1_o : IsOpen V_mid1 := hcs1_cont.isOpen_inter_preimage (hO1.1.2.1 i1 i2).1 hVso
  have hVm1_c : f1IsConic V_mid1 := fun z hz c hc =>
    ⟨(hO1.1.2.1 i1 i2).2.1 z hz.1 c hc, by
      rw [h4c2_f1ContactSymplect_smul _ _ z hc]; exact hVsc _ hz.2 c hc⟩
  have hOp1_Vt : Set.MapsTo (opCompPhaseMap O1 c1.affHom i1 j1) Vt V_mid1 := fun q hq =>
    ⟨(hVt hq).1.1.2.2.2.2.2.1, by rw [hOv_comm q (hVt hq)]; exact hmap hq⟩
  have hphi1A_an : f1ZIsAnalytic m V_mid1 (O1.phiOp i1 i2 A) :=
    ((hO1.2.1 i1 i2 Vs V_mid1 hVso hVsc hVs hVm1_o hVm1_c Set.inter_subset_left (fun _ h => h.2)).2.2.2.2.1 m A hA).1
  have hside2 : f1ZEqOn Vt (c2.kOp i1 j1 (O1.phiOp i1 i2 A))
      (f1ZProd m 0 (f1ZProd 0 m Q2 (ψ_mid A)) (f1ZAdjoint 0 Q2)) := by
    have hstep1 := hP_conj i1 j1 V_mid1 Vt hVm1_o hVm1_c (Set.inter_subset_left.trans (hO1.1.2.1 i1 i2).2.2)
      hVto hVtc (hVt.trans fun _ h => h.2.1) hOp1_Vt m (O1.phiOp i1 i2 A) hphi1A_an
    have hstep2 := (hc1.2.2.2.2.2.1 i1 i2 j1 j2).2.2.2.2 Vs Vt hVso hVsc hVs hVto hVtc
      (hVt.trans fun _ h => h.1.1) hmap m A hA
    have hstep3 := h4c2_f1ZProd_congr hVto m 0
      (h4c2_f1ZProd_congr hVto 0 m (h4c2_f1ZEqOn_refl Vt (P i1 j1)) hstep2)
      (h4c2_f1ZEqOn_refl Vt (f1ZAdjoint 0 (P i1 j1)))
    have hstep4 := h4c2_f1ZEqOn_symm (h4c2_f1ZAd_comp hF1 hVto
      (h4c2_f1ZIsAnalytic_mono hVto hVtc hVt hP1_an) (h4c2_f1ZIsAnalytic_mono hVto hVtc hVt hT1_an) hψA_an)
    exact h4c2_f1ZEqOn_trans hstep1 (h4c2_f1ZEqOn_trans hstep3 hstep4)
  -- Side 1: Ad(Q1)(ψ_mid A) = c2.kOp i1 j1 (O1.phiOp i1 i2 A)
  let V_mid2 : Set F1PhasePt := {z ∈ W_op i2 j2 | opCompPhaseMap O1 c1.affHom i2 j2 z ∈ Vs}
  have hVm2_o : IsOpen V_mid2 :=
    ((hgood1 i2 j2).2.2.1.mono (hWop_g1 i2 j2)).isOpen_inter_preimage (hWop_o i2 j2) hVso
  have hVm2_c : f1IsConic V_mid2 := fun z hz c hc =>
    ⟨hWop_c i2 j2 z hz.1 c hc, by
      rw [(hgood1 i2 j2).2.2.2.1 z (hWop_g1 i2 j2 hz.1) c hc]; exact hVsc _ hz.2 c hc⟩
  have hcs2_Vt : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) Vt V_mid2 := fun q hq =>
    ⟨(hVt hq).2.2, hmap hq⟩
  have hmap2_Vt : Set.MapsTo (fun q => opCompPhaseMap O1 c2.affHom i2 j2
      (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q)) Vt Vs := fun q hq => by
    dsimp only; rw [← hWop_phase i2 j2 _ (hVt hq).2.2]; exact hmap hq
  have hside1 : f1ZEqOn Vt (c2.kOp i1 j1 (O1.phiOp i1 i2 A))
      (f1ZProd m 0 (f1ZProd 0 m Q1 (ψ_mid A)) (f1ZAdjoint 0 Q1)) := by
    have hstep1 := (hc2.2.2.2.2.2.1 i1 i2 j1 j2).2.2.2.2 Vs Vt hVso hVsc hVs hVto hVtc
      (hVt.trans fun _ h => h.1.2) hmap2_Vt m A hA
    have hconj2 := hP_conj i2 j2 Vs V_mid2 hVso hVsc hVs hVm2_o hVm2_c Set.inter_subset_left
      (fun _ h => h.2) m A hA
    have hloc_phi2_v := hO2.2.1 j1 j2 V_mid2 Vt hVm2_o hVm2_c
      (Set.inter_subset_left.trans fun _ h => (hWop_sub i2 j2 h).1.1)
      hVto hVtc (hVt.trans fun _ h => h.1.1.1) hcs2_Vt
    have hk1_m2 : f1ZIsAnalytic m V_mid2 (c1.kOp i2 j2 A) :=
      ((hc1.2.2.2.2.1 i2 j2 Vs V_mid2 hVso hVsc hVs hVm2_o hVm2_c
        (Set.inter_subset_left.trans fun _ h => (hWop_sub i2 j2 h).1) (fun _ h => h.2)).2.2.2.2.1 m A hA).1
    have hP2_m2 : f1ZIsAnalytic 0 V_mid2 (P i2 j2) :=
      h4c2_f1ZIsAnalytic_mono hVm2_o hVm2_c Set.inter_subset_left (hP_an i2 j2)
    have hP2a_m2 : f1ZIsAnalytic 0 V_mid2 (f1ZAdjoint 0 (P i2 j2)) :=
      h4c2_f1ZAdjoint_analytic hF1 hP2_m2
    have hP2k1_m2 : f1ZIsAnalytic m V_mid2 (f1ZProd 0 m (P i2 j2) (c1.kOp i2 j2 A)) := by
      have h1 := h4c2_f1ZProd_analytic hF1 hP2_m2 hk1_m2
      rwa [zero_add] at h1
    have hphi2_conj : f1ZEqOn Vt (O2.phiOp j1 j2 (c2.kOp i2 j2 A))
        (f1ZProd m 0 (f1ZProd 0 m (O2.phiOp j1 j2 (P i2 j2)) (ψ_mid A))
          (f1ZAdjoint 0 (O2.phiOp j1 j2 (P i2 j2)))) :=
      h4c2_f1ZEqOn_trans (hloc_phi2_v.1 _ _ hconj2)
        (h4c2_f1ZEqOn_trans (hloc_phi2_v.2.2.2.2.2.1 m 0 _ _ hP2k1_m2 hP2a_m2)
          (h4c2_f1ZProd_congr hVto m 0
            (hloc_phi2_v.2.2.2.2.2.1 0 m _ _ hP2_m2 hk1_m2)
            (hloc_phi2_v.2.2.2.2.2.2 0 _ hP2_m2)))
    have hstep3 := h4c2_f1ZProd_congr hVto m 0
      (h4c2_f1ZProd_congr hVto 0 m (h4c2_f1ZEqOn_refl Vt (c2.TOp i1 i2 j1 j2)) hphi2_conj)
      (h4c2_f1ZEqOn_refl Vt (f1ZAdjoint 0 (c2.TOp i1 i2 j1 j2)))
    have hstep4 := h4c2_f1ZEqOn_symm (h4c2_f1ZAd_comp hF1 hVto
      (h4c2_f1ZIsAnalytic_mono hVto hVtc hVt hT2_an) (h4c2_f1ZIsAnalytic_mono hVto hVtc hVt hphiP2_an) hψA_an)
    exact h4c2_f1ZEqOn_trans hstep1 (h4c2_f1ZEqOn_trans hstep3 hstep4)
  exact h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm hside1) hside2

private lemma h4c2_part1a_faithfulness
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (c1 c2 : OpPhysicalComparison ι κ)
    (hc1 : IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1)
    (hc2 : IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2) :
    OpPhysicalHomEquivV2 O1 O2 c1 c2 ↔
      CalibratedAffinePhysicalArrowGermEq
        (opToCalibratedAffine O1) (opToCalibratedAffine O2)
        (c1.affHom, c1.spin) (c2.affHom, c2.spin) := by
  constructor
  · rintro ⟨P, hP⟩; exact hP.1
  · intro hEq
    have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1
    have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hDarb1 := hO1.2.2.2.1
    have hDarb2 := hO2.2.2.2.1
    have hUOp1o := hO1.1.1
    have hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector :=
      fun j => ⟨(hO2.1.1 j).1, (hO2.1.1 j).2, (hO2.2.2.2.2.1 j).1⟩
    have hCov1 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∀ i, AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i →
          f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i) t ∈ O1.UOp i := by
      obtain ⟨W, hW0, _, hCov⟩ := hO1.2.2.2.2.2.2.2.2.1
      intro ab1 ab2 z t ht i hIn
      exact (hCov 0 (mem_of_mem_nhds hW0) ab1 ab2 z t ht).1 i hIn
    -- Unpack calibrated affine germ equivalence hEq.1
    obtain ⟨W, hW_nbhd, _, hW_maps, hW_unit⟩ := hEq.1.2
    have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
        AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
      fun p q => ⟨hc1.1.2.2.2.2.2.2.2.2.1 p q, hc1.1.2.2.2.2.2.2.2.2.2.1 p q⟩
    have hbij2 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p q ↔
        AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c2.affHom.Vtgt c2.affHom.fInv q p :=
      fun p q => ⟨hc2.1.2.2.2.2.2.2.2.2.1 p q, hc2.1.2.2.2.2.2.2.2.2.2.1 p q⟩
    have hgood1 := fun i j => h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2 hUOp1o hUOp2o
      hc1.1.2.2.2.2.1.1 hc1.1.2.2.2.2.2.1.1 hc1.1.2.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.2.1 hbij1
      (fun a b => (hc1.1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hc1.1.2.2.2.2.2.2.2.2.2.2.2.1 i j
    have hgood2 := fun i j => h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2 hUOp1o hUOp2o
      hc2.1.2.2.2.2.1.1 hc2.1.2.2.2.2.2.1.1 hc2.1.2.2.2.2.2.2.1 hc2.1.2.2.2.2.2.2.2.1 hbij2
      (fun a b => (hc2.1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hc2.1.2.2.2.2.2.2.2.2.2.2.2.1 i j
    -- Chartwise saturation W_sat i of W (open in O1.UY i)
    let W_sat : ι → Set P9Pt := fun i => {y ∈ O1.UY i | AtlasIn O1.OY O1.phiY W (i, y)}
    have hWsat_o : ∀ i, IsOpen (W_sat i) := by
      intro i
      have heq : W_sat i = ⋃ k : ι, {y ∈ O1.OY i k | O1.phiY i k y ∈ W k} := by
        ext y; simp only [W_sat, Set.mem_ofPred_eq, Set.mem_iUnion, AtlasIn, AtlasSame]
        constructor
        · rintro ⟨_, ⟨k, z⟩, ⟨hyk, hphi⟩, hzW⟩
          exact ⟨k, hyk, hphi ▸ hzW⟩
        · rintro ⟨k, hyk, hphiW⟩
          exact ⟨(hAt1.2.1 i k).2 hyk, ⟨k, O1.phiY i k y⟩, ⟨hyk, rfl⟩, hphiW⟩
      rw [heq]
      exact isOpen_iUnion fun k =>
        (hAt1.2.2.2.1 i k).continuousOn.isOpen_inter_preimage (hAt1.2.1 i k).1 (hW_nbhd.1 k).1
    -- Open conic germ neighborhood W_op i j
    let W_op : ι → κ → Set F1PhasePt := fun i j =>
      {q ∈ opCompDgood O1 O2 c1.affHom i j ∩ opCompDgood O1 O2 c2.affHom i j |
        atlasCoord O1.phiY (c1.affHom.fInv (j, f1PhaseToContact q)) i ∈ W_sat i}
    have hWop_o : ∀ i j, IsOpen (W_op i j) := by
      intro i j
      rw [isOpen_iff_mem_nhds]
      intro q ⟨⟨hq1, hq2⟩, hqW⟩
      obtain ⟨r1, hr1, hΦ_an, _, _, _, _, _, _, hTube_t, _, _⟩ :=
        (hgood1 i j).2.2.2.2.2 (opCompDgood O1 O2 c1.affHom i j) (hgood1 i j).1 (hgood1 i j).2.1 Subset.rfl q hq1
      have hq_ne : q.2 0 ≠ 0 := (hO2.2.2.2.2.1 j).1 hq1.1.1
      have hcont : ContinuousAt (fun z : F1PhasePt =>
          atlasCoord O1.phiY (c1.affHom.fInv (j, f1PhaseToContact z)) i) q :=
        (hΦ_an _ (Metric.mem_ball_self hr1)).continuousAt.comp
          (h4c2_continuousOn_f1PhaseToContact.continuousAt (h4c2_isOpen_f1ConicSector.mem_nhds hq_ne))
      have h1 := ((hgood1 i j).1.inter (hgood2 i j).1).mem_nhds ⟨hq1, hq2⟩
      have h2 := hcont.eventually ((hWsat_o i).mem_nhds hqW)
      exact Filter.mem_of_superset (Filter.inter_mem h1 h2) fun z ⟨hz1, hz2⟩ => ⟨hz1, hz2⟩
    have hWop_c : ∀ i j, f1IsConic (W_op i j) := by
      intro i j q ⟨⟨hq1, hq2⟩, hqW⟩ c hc
      refine ⟨⟨(hgood1 i j).2.1 q hq1 c hc, (hgood2 i j).2.1 q hq2 c hc⟩, ?_⟩
      rw [h4c2_f1PhaseToContact_smul q hc]; exact hqW
    have hWop_sub : ∀ i j, W_op i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j :=
      fun i j _ hq => ⟨hq.1.1.1, hq.1.2.1⟩
    -- Phase map and unit agreement on W_op i j
    have hWop_coord_unit : ∀ i j, ∀ q ∈ W_op i j,
        let y' := f1PhaseToContact q
        let y1 := atlasCoord O1.phiY (c1.affHom.fInv (j, y')) i
        let y2 := atlasCoord O1.phiY (c2.affHom.fInv (j, y')) i
        y2 = y1 ∧ c2.affHom.unit i j y1 = c1.affHom.unit i j y1 := by
      intro i j q ⟨⟨hq1, hq2⟩, hqW⟩ y' y1 y2
      have hf1 := (hgood1 i j).2.2.2.2.1 q hq1
      have hf2 := (hgood2 i j).2.2.2.2.1 q hq2
      have hy1_id : O1.phiY i i y1 = y1 := (hAt1.2.2.1 i).2 y1 ((hc1.1.2.2.2.2.1.1 i).2 hq1.2)
      have hy'_id : O2.phiY j j y' = y' := (hAt2.2.2.1 j).2 y' ((hc1.1.2.2.2.2.2.1.1 j).2 hq1.1.2.1)
      have hmt1 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f (i, y1) (j, y') :=
        ⟨(i, y1), h4c2_atlasSame_refl hAt1 ((hc1.1.2.2.2.2.1.1 i).2 hq1.2), hq1.2, ⟨hf1.1, hf1.2.1⟩⟩
      have hmt2 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f (i, y1) (j, y') :=
        (hW_maps (i, y1) (j, y') hqW.2).mp hmt1
      have hmt2_inv := (hbij2 (i, y1) (j, y')).mp hmt2
      have hIn_j : AtlasInChart O2.OY (j, y') j := by
        rw [AtlasInChart, (hAt2.2.2.1 j).1]; exact (hc2.1.2.2.2.2.2.1.1 j).2 hq2.1.2.1
      have hIn_i : AtlasInChart O1.OY (i, y1) i := by
        rw [AtlasInChart, (hAt1.2.2.1 i).1]; exact (hc1.1.2.2.2.2.1.1 i).2 hq1.2
      have hcoord := h4c2_atlasMapsTo_coord hAt2 hAt1 hc2.1.2.2.2.2.2.2.2.1 hIn_j
        (by simp only [atlasCoord, hy'_id]; exact hq2.1.2.1) hIn_i hmt2_inv
      have hy2_eq : y2 = y1 := by dsimp only [y2]; simpa only [atlasCoord, hy'_id, hy1_id] using hcoord.2
      have hunit_eq : c2.affHom.unit i j y1 = c1.affHom.unit i j y1 := by
        have hu := (hW_unit i i j y1 y1 hq1.2 (hy2_eq ▸ hq2.2) hqW.2
          (h4c2_atlasSame_refl hAt1 ((hc1.1.2.2.2.2.1.1 i).2 hq1.2)) hf1.1 (hy2_eq ▸ hf2.1)).1
        dsimp only [opToCalibratedAffine] at hu
        rw [hCon1.1.2.1 i y1 ((hc1.1.2.2.2.2.1.1 i).2 hq1.2), mul_one] at hu
        exact hu
      exact ⟨hy2_eq, hunit_eq⟩
    have hWop_phase : ∀ i j, ∀ q ∈ W_op i j,
        opCompPhaseMap O1 c1.affHom i j q = opCompPhaseMap O1 c2.affHom i j q := by
      intro i j q hq
      obtain ⟨hy_eq, hu_eq⟩ := hWop_coord_unit i j q hq
      dsimp only [opCompPhaseMap]
      rw [hy_eq, hu_eq]
    -- Sky coverage of W_op i j
    have hWop_sky : ∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
        t' ≠ 0 →
        let p := O1.Q 0 ab1 ab2 z
        let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
        AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
        atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i →
        atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
        atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j →
        atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
        f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_op i j := by
      intro i j ab1 ab2 z ab1' ab2' z' t' ht' p p' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2
      let y := atlasCoord O1.phiY p i
      let y' := atlasCoord O2.phiY p' j
      have hp2c : f1PhaseToContact (f1ContactToPhase y' t') = y' :=
        h4c2_f1PhaseToContact_contactToPhase y' ht'
      have hq_u2 : f1ContactToPhase y' t' ∈ O2.UOp j := (hc1.2.2.2.1 ab1' ab2' z' j hIn2).2 t' ht'
      have hinv1 := h4c2_atlasMapsTo_coord hAt2 hAt1 hc1.1.2.2.2.2.2.2.2.1 hIn2 hy1' hIn1 ((hbij1 p p').mp hm1)
      have hinv2 := h4c2_atlasMapsTo_coord hAt2 hAt1 hc2.1.2.2.2.2.2.2.2.1 hIn2 hy2' hIn1 ((hbij2 p p').mp hm2)
      have hfwd1 := h4c2_atlasMapsTo_coord hAt1 hAt2 hc1.1.2.2.2.2.2.2.1 hIn1 hy1 hIn2 hm1
      have hfwd2 := h4c2_atlasMapsTo_coord hAt1 hAt2 hc2.1.2.2.2.2.2.2.1 hIn1 hy2 hIn2 hm2
      have hu1_ne : c1.affHom.unit i j y ≠ 0 := (hc1.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy1 hfwd1.1).1
      have hu2_ne : c2.affHom.unit i j y ≠ 0 := (hc2.1.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy2 hfwd2.1).1
      have hgood1_mem : f1ContactToPhase y' t' ∈ opCompDgood O1 O2 c1.affHom i j := by
        refine ⟨⟨hq_u2, by rw [hp2c]; exact hy1', by rw [hp2c]; exact hinv1.1, ?_⟩, ?_⟩
        · dsimp only [opCompPhaseMap]; rw [hp2c, hinv1.2]
          exact hCov1 ab1 ab2 z (c1.affHom.unit i j y * t') (mul_ne_zero hu1_ne ht') i hIn1
        · rw [hp2c, hinv1.2]; exact hy1
      have hgood2_mem : f1ContactToPhase y' t' ∈ opCompDgood O1 O2 c2.affHom i j := by
        refine ⟨⟨hq_u2, by rw [hp2c]; exact hy2', by rw [hp2c]; exact hinv2.1, ?_⟩, ?_⟩
        · dsimp only [opCompPhaseMap]; rw [hp2c, hinv2.2]
          exact hCov1 ab1 ab2 z (c2.affHom.unit i j y * t') (mul_ne_zero hu2_ne ht') i hIn1
        · rw [hp2c, hinv2.2]; exact hy2
      refine ⟨⟨hgood1_mem, hgood2_mem⟩, ?_⟩
      change atlasCoord O1.phiY (c1.affHom.fInv (j, f1PhaseToContact (f1ContactToPhase y' t'))) i ∈ W_sat i
      rw [hp2c, hinv1.2]
      refine ⟨(hc1.1.2.2.2.2.1.1 i).2 hy1, ?_⟩
      obtain ⟨r, hpr, hrW⟩ := hW_nbhd.2 p ⟨ab1, ab2, z, rfl⟩
      exact ⟨r, h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 (h4c2_atlasSame_coord hIn1)) hpr, hrW⟩
    -- Construct P i j on W_op i j via universal unitary intertwiner existence (T_h_4c2a Clause 6)
    have hP_ex : ∀ i j, ∃ Pij : F1ZSym,
        f1ZIsAnalytic 0 (W_op i j) Pij ∧
        f1FirstUnitClass (W_op i j) Pij ∧
        f1ZEqOn (W_op i j) (f1ZProd 0 0 (f1ZAdjoint 0 Pij) Pij) f1ZOne ∧
        f1ZEqOn (W_op i j) (f1ZProd 0 0 Pij (f1ZAdjoint 0 Pij)) f1ZOne ∧
        (∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_op i j →
          Set.MapsTo (opCompPhaseMap O1 c1.affHom i j) V_tgt V_src →
          ∀ m A, f1ZIsAnalytic m V_src A →
            f1ZEqOn V_tgt (c2.kOp i j A)
              (f1ZProd m 0 (f1ZProd 0 m Pij (c1.kOp i j A)) (f1ZAdjoint 0 Pij))) := by
      intro i j
      refine hC2a.2.2.2.2.2 (O1.UOp i) (W_op i j) (opCompPhaseMap O1 c1.affHom i j)
        (c1.kOp i j) (c2.kOp i j)
        (hUOp1o i).1 (hUOp1o i).2 (hO1.2.2.2.2.1 i).1
        (hWop_o i j) (hWop_c i j)
        ((hWop_sub i j).trans fun q hq => (hUOp2o j).2.2 hq.1.1)
        (fun q0 hq0 => by
          obtain ⟨r1, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
            (hgood1 i j).2.2.2.2.2 (W_op i j) (hWop_o i j) (hWop_c i j) (fun _ h => h.1.1) q0 hq0
          exact ⟨r1, _, _, _, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩)
        (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
          hc1.2.2.2.2.1 i j Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => (hWop_sub i j h).1) hmap)
        (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap => by
          have hmap2 : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) Vt Vs := fun q hq => by
            rw [← hWop_phase i j q (hVt hq)]; exact hmap hq
          have hloc := hc2.2.2.2.2.1 i j Vs Vt hVso hVsc hVs hVto hVtc
            (hVt.trans fun _ h => (hWop_sub i j h).2) hmap2
          refine ⟨hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2.1, fun m P hP => ?_,
            hloc.2.2.2.2.2.1, hloc.2.2.2.2.2.2⟩
          obtain ⟨hAn, hPr⟩ := hloc.2.2.2.2.1 m P hP
          exact ⟨hAn, fun q hq => by dsimp only; rw [hPr q hq, hWop_phase i j q (hVt hq)]⟩)
    choose P hP_an hP_unit hP_ul hP_ur hP_conj using hP_ex
    refine ⟨P, hEq, W_op,
      fun i j => ⟨hWop_o i j, hWop_c i j, hWop_sub i j, hWop_phase i j⟩,
      hWop_sky, fun i j => ?_, fun i1 i2 j1 j2 => ?_⟩
    -- Clause 3 of OpNormalizedCompIsoV2: P properties, kOp conjugation, and FMod equation
    · refine ⟨hP_an i j, hP_unit i j, hP_ul i j, hP_ur i j,
        fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap1 _ m A hA =>
          hP_conj i j Vs Vt hVso hVsc hVs hVto hVtc hVt hmap1 m A hA, ?_⟩
      -- FMod equation on (W_src, W_tgt)
      exact fun W_src W_tgt hP1 hP2 hWt_sub d v hv =>
        h4c2_part1a_mod_eq hF1 hG1 hH4a hH4b2 hC2a hO1 hO2 c1 c2 hc1 hc2 hEq
          W_op P hWop_o hWop_c hWop_sub hWop_coord_unit hWop_phase
          hP_an hP_unit hP_ul hP_ur hP_conj i j W_src W_tgt hP1 hP2 hWt_sub d v hv
    · exact h4c2_part1a_top_eq hF1 hC2a hO1 hO2 c1 c2 hc1 hc2
        W_op P hWop_o hWop_c hWop_sub
        (fun a b _ h => h.1.1) (fun a b _ h => h.1.2) hWop_phase
        hP_an hP_unit hP_ul hP_ur hP_conj i1 i2 j1 j2

/-- Part (1b) of `T_h_4c2`: exact uniqueness of normalized comparison isomorphism `P` on a
sky-covering conic open germ neighborhood `W_eq i j`. -/
private lemma h4c2_part1b_counit_unique
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {rho2 : ℝ} {E2 : Point → Matrix Index Index ℂ} {phi2 psi2 : Point → Point}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1)
    (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (c1 c2 : OpPhysicalComparison ι κ) (P P' : ι → κ → F1ZSym)
    (hc1 : IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c1)
    (_hc2 : IsOpPhysicalComparisonV2 O1 O2 rho2 E2 phi2 psi2 c2)
    (hP : OpNormalizedCompIsoV2 O1 O2 c1 c2 P)
    (hP' : OpNormalizedCompIsoV2 O1 O2 c1 c2 P') :
    ∃ W_eq : ι → κ → Set F1PhasePt,
      (∀ i j, IsOpen (W_eq i j) ∧ f1IsConic (W_eq i j) ∧
        W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j ∧
        f1ZEqOn (W_eq i j) (P' i j) (P i j)) ∧
      (∀ (i : ι) (j : κ) (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ),
        t' ≠ 0 →
        let p := O1.Q 0 ab1 ab2 z
        let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
        AtlasInChart O1.OY p i → AtlasInChart O2.OY p' j →
        atlasCoord O1.phiY p i ∈ c1.affHom.Vsrc i →
        atlasCoord O1.phiY p i ∈ c2.affHom.Vsrc i →
        atlasCoord O2.phiY p' j ∈ c1.affHom.Vtgt j →
        atlasCoord O2.phiY p' j ∈ c2.affHom.Vtgt j →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p p' →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c2.affHom.Vsrc c2.affHom.f p p' →
        f1ContactToPhase (atlasCoord O2.phiY p' j) t' ∈ W_eq i j) := by
  have hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY := hO1.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY := hO2.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hUOp1o := hO1.1.1
  have hUOp2o : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector :=
    fun j => ⟨(hO2.1.1 j).1, (hO2.1.1 j).2, (hO2.2.2.2.2.1 j).1⟩
  have hbij1 : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY c1.affHom.Vsrc c1.affHom.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY c1.affHom.Vtgt c1.affHom.fInv q p :=
    fun p q => ⟨hc1.1.2.2.2.2.2.2.2.2.1 p q, hc1.1.2.2.2.2.2.2.2.2.2.1 p q⟩
  have hgood1 := fun i j => h4c2_opComp_good_props hC2a hAt1 hAt2 hO1.2.2.2.1 hO2.2.2.2.1 hUOp1o hUOp2o
    hc1.1.2.2.2.2.1.1 hc1.1.2.2.2.2.2.1.1 hc1.1.2.2.2.2.2.2.1 hc1.1.2.2.2.2.2.2.2.1 hbij1
    (fun a b => (hc1.1.2.2.2.2.2.2.2.2.2.2.1 a b).1) hc1.1.2.2.2.2.2.2.2.2.2.2.2.1 i j
  obtain ⟨W1, hW1_p, hW1_sky, hW1_P, _⟩ := hP.2
  obtain ⟨W2, hW2_p, hW2_sky, hW2_P, _⟩ := hP'.2
  let W_eq : ι → κ → Set F1PhasePt := fun i j => W1 i j ∩ W2 i j ∩ opCompDgood O1 O2 c1.affHom i j
  refine ⟨W_eq, fun i j => ?_, fun i j ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2 => ?_⟩
  · have hWo : IsOpen (W_eq i j) := ((hW1_p i j).1.inter (hW2_p i j).1).inter (hgood1 i j).1
    have hWc : f1IsConic (W_eq i j) := fun q hq c hc =>
      ⟨⟨(hW1_p i j).2.1 q hq.1.1 c hc, (hW2_p i j).2.1 q hq.1.2 c hc⟩, (hgood1 i j).2.1 q hq.2 c hc⟩
    have hWsub : W_eq i j ⊆ opCompDtgt O1 O2 c1.affHom i j ∩ opCompDtgt O1 O2 c2.affHom i j :=
      fun _ h => (hW1_p i j).2.2.1 h.1.1
    refine ⟨hWo, hWc, hWsub, ?_⟩
    refine hC2a.2.2.2.2.1 (O1.UOp i) (W_eq i j) (opCompPhaseMap O1 c1.affHom i j)
      (c1.kOp i j) (P' i j) (P i j)
      (hUOp1o i).1 (hUOp1o i).2 (hO1.2.2.2.2.1 i).1
      hWo hWc (hWsub.trans fun _ h => (hUOp2o j).2.2 h.1.1)
      (fun q0 hq0 => by
        obtain ⟨r1, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
          (hgood1 i j).2.2.2.2.2 (W_eq i j) hWo hWc (fun _ h => h.2) q0 hq0
        exact ⟨r1, _, _, _, hr1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
        hc1.2.2.2.2.1 i j Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => (hWsub h).1) hmap)
      (h4c2_f1ZIsAnalytic_mono hWo hWc (fun _ h => h.1.2) (hW2_P i j).1)
      (h4c2_f1FirstUnitClass_mono (fun _ h => h.1.2) (hW2_P i j).2.1)
      (h4c2_f1ZEqOn_mono (fun _ h => h.1.2) (hW2_P i j).2.2.1)
      (h4c2_f1ZEqOn_mono (fun _ h => h.1.2) (hW2_P i j).2.2.2.1)
      (h4c2_f1ZIsAnalytic_mono hWo hWc (fun _ h => h.1.1) (hW1_P i j).1)
      (h4c2_f1FirstUnitClass_mono (fun _ h => h.1.1) (hW1_P i j).2.1)
      (h4c2_f1ZEqOn_mono (fun _ h => h.1.1) (hW1_P i j).2.2.1)
      (fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap m A hA => by
        have hmap2 : Set.MapsTo (opCompPhaseMap O1 c2.affHom i j) Vt Vs := fun q hq => by
          rw [← (hW1_p i j).2.2.2 q (hVt hq).1.1]; exact hmap hq
        have h1 := (hW2_P i j).2.2.2.2.1 Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => h.1.2) hmap hmap2 m A hA
        have h2 := (hW1_P i j).2.2.2.2.1 Vs Vt hVso hVsc hVs hVto hVtc (hVt.trans fun _ h => h.1.1) hmap hmap2 m A hA
        exact h4c2_f1ZEqOn_trans (h4c2_f1ZEqOn_symm h1) h2)
  · let p := O1.Q 0 ab1 ab2 z
    let p' := O2.Q (c1.affHom.base 0) ab1' ab2' z'
    have h1 := hW1_sky i j ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2
    have h2 := hW2_sky i j ab1 ab2 z ab1' ab2' z' t' ht' hIn1 hIn2 hy1 hy2 hy1' hy2' hm1 hm2
    have hinv1 := h4c2_atlasMapsTo_coord hAt2 hAt1 hc1.1.2.2.2.2.2.2.2.1 hIn2 hy1' hIn1 ((hbij1 p p').mp hm1)
    refine ⟨⟨h1, h2⟩, ((hW1_p i j).2.2.1 h1).1, ?_⟩
    rw [h4c2_f1PhaseToContact_contactToPhase _ ht', hinv1.2]; exact hy1


/-! ### Main Theorem -/

theorem S_h_4c2b1_faithfulness_and_biholo_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2b1_faithfulness_and_biholo_v1 := by
  refine ⟨⟨fun _ O x i q0 hUOp hStd hpt =>
      h4c2_invert_straight hF1 hH4a hC2a hUOp hStd i q0 hpt,
    fun _ _ _ _ _ _ _ _ hVso hVsc hVsne hVto hrZ hrTh hF1s hF2s hInv_l hInv_r hInv_c hInv_sm hpt0 =>
      h4c2_end_mod0_const hG1 hH4b2 hVso hVsc hVsne hVto hrZ hrTh hF1s hF2s hInv_l hInv_r hInv_c hInv_sm hpt0,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hUOp1 hStd1 hLaw1 hLaw2 hLift1 hLift2 hq0 hq0p hts hΦ_pt hpsi hF_loc w hw =>
      h4c2_semi_principal_mul hF1 hG1 hH4a hC2a hUOp1 hStd1 hLaw1 hLaw2 hLift1 hLift2 hpsi hq0 hq0p hts hΦ_pt hF_loc w hw⟩,
    ?_, ?_⟩
  · intro Lam ι κ O1 O2 rho2 E2 phi2 psi2 hO1 hO2
    have hEqv := hH4a.2.2.2.2.2 Lam ι κ O1 O2 rho2 E2 phi2 psi2 hO1 hO2
    exact ⟨fun c1 c2 hc1 hc2 => h4c2_part1a_faithfulness hF1 hG1 hH4a hH4b2 hC2a hO1 hO2 c1 c2 hc1 hc2,
      fun c1 c2 P P' hc1 hc2 hP hP' => h4c2_part1b_counit_unique hC2a hO1 hO2 c1 c2 P P' hc1 hc2 hP hP',
      hEqv.1, hEqv.2.1, hEqv.2.2⟩
  · intro ι κ O1 O2 h i j q0 q0' V1 V2 rZ1 rTh1 rZ2 rTh2 U1 U2 phi1 phi1Inv phi2 phi2Inv
      hAt1 hAt2 hSky1 hHol1 hDarb1 hDarb2 hUOp1o hUOp2o hStd1 hStd2 hVsrc hVtgt hf hfInv hbij
      hunit_d hunit_c hV1o hq0V1 hrZ1 hrTh1 hU1o hU1c hU1_sub hphi1_an hphi1Inv_an hphi1_maps hphi1Inv_maps
      hphi1_l hphi1_r hphi1_hom hphi1Inv_hom hphi1_1f hphi1_lam
      hV2o hq0'V2 hrZ2 hrTh2 hV2_dom hU2o hU2c hU2_sub hphi2_an hphi2Inv_an hphi2_maps hphi2Inv_maps
      hphi2_l hphi2_r hphi2_hom hphi2Inv_hom hphi2_1f hphi2_lam hdtgt0 hdsrc0 hmaps0 hnear
    exact h4c2_sky_comp_local_biholo hC2a hAt1 hAt2 hSky1 hHol1 hDarb1 hDarb2 hUOp1o hUOp2o
      hStd1 hStd2 hVsrc hVtgt hf hfInv hbij hunit_d hunit_c
      hV1o hq0V1 hrZ1 hrTh1 hU1o hU1c hU1_sub hphi1_an hphi1Inv_an hphi1_maps hphi1Inv_maps
      hphi1_l hphi1_r hphi1_hom hphi1Inv_hom hphi1_1f hphi1_lam
      hV2o hq0'V2 hrZ2 hrTh2 hV2_dom hU2o hU2c hU2_sub hphi2_an hphi2Inv_an hphi2_maps hphi2Inv_maps
      hphi2_l hphi2_r hphi2_hom hphi2Inv_hom hphi2_1f hphi2_lam hdtgt0 hdsrc0 hmaps0 hnear

end ProjectiveTwistorEinsteinGerms.Cards

end
