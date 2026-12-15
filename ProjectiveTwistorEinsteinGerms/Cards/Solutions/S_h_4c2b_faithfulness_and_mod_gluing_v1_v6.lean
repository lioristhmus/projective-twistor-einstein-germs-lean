module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_faithfulness_and_mod_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_local_intertwiner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_local_overlap_comparison_v1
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
# Proof of Appendix H.4 Block C2b (`S_h_4c2b_faithfulness_and_mod_gluing_v1_v5`)

Constructive, complete proof of `T_h_4c2b_faithfulness_and_mod_gluing_v1`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private theorem h4c2_analyticAt_prodMk {E F G : Type*}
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

private theorem h4c2_analyticAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun u => (![f u, g u] : H3ModQ)) x :=
  AnalyticAt.pi (f := fun (k : Fin 2) (u : E) => (![f u, g u] : H3ModQ) k) fun k => by
    fin_cases k
    · exact hf
    · exact hg

private theorem h4c2_f1ZEqOn_refl (U : Set F1PhasePt) (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private theorem h4c2_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private theorem h4c2_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hsub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hsub hq)

private theorem h4c2_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private theorem h4c2_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)

private theorem h4c2_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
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

private theorem h4c2_f1ZOne_analytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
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

private theorem h4c2_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZProd, h4c2_f1ToDrop_ofDrop]
  exact (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne)
    hP.2 hQ.2 (h4c2_f1ZOne_analytic hP.2.1 hP.2.2.1).2).2.2.2

private theorem h4c2_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd q _ => by simp [f1ZAdjoint, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZAdjoint, h4c2_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private theorem h4c2_f1FirstUnitClass_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hsub : V ⊆ U) (hP : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), fun q hq => hP.2 q (hsub hq)⟩

private theorem h4c2_h2ToP9_p9ToH2 (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private theorem h4c2_p9ToH2_h2ToP9 (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  rcases x with ⟨z, q, p⟩
  refine Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl))

private theorem h4c2_p9ToH2_linear :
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

private theorem h4c2_norm_p9ToH2 (y : P9Pt) : ‖p9ToH2Pt y‖ = ‖y‖ := by
  have h1 : ‖p9ToH2Pt y‖ = max ‖y 0‖ (max (max ‖y 1‖ ‖y 4‖) (max ‖y 2‖ ‖y 3‖)) := by
    simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ]
  have h2 : ‖y‖ = max ‖y 0‖ (max ‖y 1‖ (max ‖y 2‖ (max ‖y 3‖ ‖y 4‖))) := by
    simp [Pi.norm_def, Fin.univ_succ]
  rw [h1, h2]
  grind

private theorem h4c2_f1PhaseToContact_contactToPhase (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem h4c2_f1ContactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private theorem h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private theorem h4c2_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul]
  congr 1; ring

private theorem h4c2_continuousOn_f1PhaseToContact :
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

private theorem h4c2_continuous_f1ContactToPhase :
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

private theorem h4c2_an_fst (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.1 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q

private theorem h4c2_an_snd (k : Fin 3) (q : F1PhasePt) :
    AnalyticAt ℂ (fun x : F1PhasePt => x.2 k) q :=
  ((ContinuousLinearMap.proj (R := ℂ) k : F1Coord →L[ℂ] ℂ).comp
    (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q

private theorem h4c2_an_q2 (k : Fin 2) (y : H3ModQ) : AnalyticAt ℂ (fun x : H3ModQ => x k) y :=
  (ContinuousLinearMap.proj (R := ℂ) k : H3ModQ →L[ℂ] ℂ).analyticAt y

private theorem h4c2_an_pair_fst (k : Fin 5) (p : P9Pt × ℂ) :
    AnalyticAt ℂ (fun x : P9Pt × ℂ => x.1 k) p :=
  ((ContinuousLinearMap.proj (R := ℂ) k : P9Pt →L[ℂ] ℂ).comp
    (ContinuousLinearMap.fst ℂ P9Pt ℂ)).analyticAt p

private theorem h4c2_an_pair_snd (p : P9Pt × ℂ) : AnalyticAt ℂ (fun x : P9Pt × ℂ => x.2) p :=
  (ContinuousLinearMap.snd ℂ P9Pt ℂ).analyticAt p

private theorem h4c2_analyticAt_f1PhaseToContact {q : F1PhasePt} (hq : q.2 0 ≠ 0) :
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

private theorem h4c2_analyticAt_c2p (p : P9Pt × ℂ) :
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

private theorem h4c2_opModEqOn_refl (W : Set ((ℂ × ℂ) × ℂ)) (m : OpModSec) :
    opModEqOn W m m := fun _ _ _ => rfl

private theorem h4c2_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h : opModEqOn W m1 m2) : opModEqOn W m2 m1 :=
  fun d pt hpt => (h d pt hpt).symm

private theorem h4c2_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 m3 : OpModSec}
    (h12 : opModEqOn W m1 m2) (h23 : opModEqOn W m2 m3) : opModEqOn W m1 m3 :=
  fun d pt hpt => (h12 d pt hpt).trans (h23 d pt hpt)

private theorem h4c2_opModEqOn_mono {W1 W2 : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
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

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private theorem h4c2_opMod_conic_eq_cone {W : Set ((ℂ × ℂ) × ℂ)}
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

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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

private theorem h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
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

private theorem h4c2_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private theorem h4c2_opModIsAnalytic_mono {d : ℤ} {B : Set H3ModQ} {W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0})
    (hsub : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} ⊆ W2)
    (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} v := by
  let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0}
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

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

private theorem h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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

private theorem h4c2_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v1 v2 : OpModSec}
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

private theorem h4c2_atlasSame_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {i : ι} {y : P9Pt} (hy : y ∈ U i) : AtlasSame O phi (i, y) (i, y) :=
  ⟨by rw [(hAt.2.2.1 i).1]; exact hy, (hAt.2.2.1 i).2 y hy⟩

private theorem h4c2_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem h4c2_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private theorem h4c2_atlasInChart_of_same {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {j : ι} (hs : AtlasSame O phi p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord phi q j = atlasCoord phi p j := by
  have h1 := h4c2_atlasSame_trans hAt (h4c2_atlasSame_symm hAt hs)
    (show AtlasSame O phi p (j, atlasCoord phi p j) from ⟨hj, rfl⟩)
  exact ⟨h1.1, h1.2⟩

private theorem h4c2_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {p : ι × P9Pt} {j : ι} (hj : AtlasInChart O p j) :
    AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨hj, rfl⟩

private theorem h4c2_atlasCoord_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} {i1 i2 : ι} (h1 : AtlasInChart O p i1) (h2 : AtlasInChart O p i2)
    (hsame : AtlasSame O phi p q) :
    atlasCoord phi p i1 ∈ O i1 i2 ∧ phi i1 i2 (atlasCoord phi p i1) = atlasCoord phi q i2 := by
  have h12 := h4c2_atlasInChart_of_same hAt (h4c2_atlasSame_coord h1) h2
  have hq := h4c2_atlasInChart_of_same hAt hsame h2
  exact ⟨h12.1, h12.2.trans hq.2.symm⟩

private theorem h4c2_atlasMapsTo_coord {ι κ : Type}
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

private theorem h4c2_isOpen_atlasInChart_hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private theorem h4c2_p1Same_symm {a b : Bool} {z w : ℂ} (h : P1Same a z b w) : P1Same b w a z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hne, hz, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hne.symm, inv_ne_zero hz, (inv_inv z).symm⟩

private theorem h4c2_p1Same_trans {a b c : Bool} {z1 z2 z3 : ℂ}
    (h1 : P1Same a z1 b z2) (h2 : P1Same b z2 c z3) : P1Same a z1 c z3 := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨h1ne, hz1, rfl⟩
  · exact h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨h2ne, _, rfl⟩
    · exact Or.inr ⟨h1ne, hz1, rfl⟩
    · have hac : a = c := by cases a <;> cases b <;> cases c <;> simp_all
      exact Or.inl ⟨hac, (inv_inv z1).symm⟩

private theorem h4c2_p1p1Same_symm {a1 b1 a2 b2 : Bool} {z w : ℂ × ℂ}
    (h : P1P1Same a1 b1 z a2 b2 w) : P1P1Same a2 b2 w a1 b1 z :=
  ⟨h4c2_p1Same_symm h.1, h4c2_p1Same_symm h.2⟩

private theorem h4c2_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h1 : P1P1Same a1 b1 z1 a2 b2 z2) (h2 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 :=
  ⟨h4c2_p1Same_trans h1.1 h2.1, h4c2_p1Same_trans h1.2 h2.2⟩

private theorem h4c2_p1p1Same_p1p1Coord {σ τ : P1P1Chart} {q : ℂ × ℂ}
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases heq : σ.1 = τ.1
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h1 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
  · by_cases heq : σ.2 = τ.2
    · exact Or.inl ⟨heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩
    · exact Or.inr ⟨heq, h2 heq, by simp [p1p1Coord, p1FactorCoord, heq]⟩

private theorem h4c2_p1p1Coord_of_same {a1 b1 a2 b2 : Bool} {q1 q2 : ℂ × ℂ}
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

private theorem h4c2_f1ContactSymplect_analytic (_hC2a : T_h_4c2a_local_quant_and_unitary_v1)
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

private def opCompDgood {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) : Set F1PhasePt :=
  {q ∈ opCompDtgt O1 O2 h i j |
    atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i}

private theorem h4c2_opComp_good_props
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

private theorem h4c2_opCompPhaseMap_overlap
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

private theorem h4c2_opModIsAnalytic_drop {W : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec}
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

private theorem h4c2_opModIsAnalytic_of_local {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m : OpModSec}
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

private theorem h4c2_invert_straight
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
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
      (∀ V1, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_s →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv (straight P)) P) ∧
      (∀ V2, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V' rZ' rTh' →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (straightInv Q)) Q) ∧
      (∀ (V'' : Set H3ModQ), IsOpen V'' → V'' ⊆ V' →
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
            opModEqOn W'' (iso (O.modAct x i P v)) (opStdModAct m d (straight P) (iso v)))) :=
  hC2b1.1.1 ι O x i q0 hUOp hStd hq0

private theorem h4c2_end_mod0_const
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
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
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} (F2 v) (opModSmul c (F1 v)) :=
  hC2b1.1.2.1 V_s V_t rZ rTh psi F1 F2 F1Inv hVso hVsc hVsne hVto hrZ hrTh hF1 hF2 hInv_l hInv_r hInv_c hInv_sm hpt0

private theorem h4c2_semi_principal_mul
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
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
    (hLift2 : OpModDomLiftsInto O2 x2 j U_t W_t)
    (hpsi : f1IsSheafLocalOpMap U_s U_t psi Φ)
    (hq0_mem : (q0, (1 : ℂ)) ∈ W_s) (hq0'_mem : (q0', (1 : ℂ)) ∈ W_t)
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
      opModPrincipal 0 w q0 1 * opModPrincipal 0 (F opModGen0) q0' 1 :=
  hC2b1.1.2.2 ι κ O1 O2 x1 x2 i j U_s U_t W_s W_t Φ psi F q0 q0' t_s
    hUOp1 hStd1 hLaw1 hLaw2 hLift1 hLift2 hq0_mem hq0'_mem ht_s hΦ_pt hpsi hF_loc w hw

private def p1p1H3 (σ τ : P1P1Chart) (q : H3ModQ) : H3ModQ :=
  ![(p1p1Coord σ τ (q 0, q 1)).1, (p1p1Coord σ τ (q 0, q 1)).2]

private theorem h4c2_p1p1H3_analyticAt (σ τ : P1P1Chart) (q : H3ModQ)
    (h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    AnalyticAt ℂ (p1p1H3 σ τ) q := by
  refine h4c2_analyticAt_vec2 ?_ ?_
  · change AnalyticAt ℂ (fun u : H3ModQ => p1FactorCoord σ.1 τ.1 (u 0)) q
    by_cases heq : σ.1 = τ.1
    · simp only [p1FactorCoord, heq, ↓reduceIte]; exact h4c2_an_q2 0 q
    · simp only [p1FactorCoord, heq, ↓reduceIte]; exact (h4c2_an_q2 0 q).inv (h1 heq)
  · change AnalyticAt ℂ (fun u : H3ModQ => p1FactorCoord σ.2 τ.2 (u 1)) q
    by_cases heq : σ.2 = τ.2
    · simp only [p1FactorCoord, heq, ↓reduceIte]; exact h4c2_an_q2 1 q
    · simp only [p1FactorCoord, heq, ↓reduceIte]; exact (h4c2_an_q2 1 q).inv (h2 heq)

private theorem h4c2_p1p1H3_inv (σ τ : P1P1Chart) (q : H3ModQ)
    (_h1 : σ.1 ≠ τ.1 → q 0 ≠ 0) (_h2 : σ.2 ≠ τ.2 → q 1 ≠ 0) :
    p1p1H3 τ σ (p1p1H3 σ τ q) = q := by
  funext k
  fin_cases k
  · change p1FactorCoord τ.1 σ.1 (p1FactorCoord σ.1 τ.1 (q 0)) = q 0
    by_cases heq : σ.1 = τ.1
    · simp [p1FactorCoord, heq]
    · have hne : τ.1 ≠ σ.1 := Ne.symm heq
      simp [p1FactorCoord, heq, hne, inv_inv]
  · change p1FactorCoord τ.2 σ.2 (p1FactorCoord σ.2 τ.2 (q 1)) = q 1
    by_cases heq : σ.2 = τ.2
    · simp [p1FactorCoord, heq]
    · have hne : τ.2 ≠ σ.2 := Ne.symm heq
      simp [p1FactorCoord, heq, hne, inv_inv]

private theorem h4c2_p1p1H3_comp (σ1 σ2 σ3 : P1P1Chart) (q : H3ModQ)
    (h12 : P1P1Same σ1.1 σ1.2 (q 0, q 1) σ2.1 σ2.2 (p1p1Coord σ1 σ2 (q 0, q 1)))
    (h23 : P1P1Same σ2.1 σ2.2 (p1p1Coord σ1 σ2 (q 0, q 1)) σ3.1 σ3.2
      (p1p1Coord σ2 σ3 (p1p1Coord σ1 σ2 (q 0, q 1)))) :
    p1p1H3 σ2 σ3 (p1p1H3 σ1 σ2 q) = p1p1H3 σ1 σ3 q := by
  have h13 := h4c2_p1p1Same_trans h12 h23
  have heq := (h4c2_p1p1Coord_of_same h13).2.2
  funext k
  fin_cases k
  · change (p1p1Coord σ2 σ3 (p1p1Coord σ1 σ2 (q 0, q 1))).1 = (p1p1Coord σ1 σ3 (q 0, q 1)).1
    rw [← heq]
  · change (p1p1Coord σ2 σ3 (p1p1Coord σ1 σ2 (q 0, q 1))).2 = (p1p1Coord σ1 σ3 (q 0, q 1)).2
    rw [← heq]

/-- Cross-chart overlap proportionality: on any overlap of two local `kOp`-semilinear intertwiners
`(F1, χ1)` on `(i1, j1)` and `(F2, χ2)` on `(i2, j2)`, `End(ℳ_0) = ℂ` yields a nonzero constant
`c12 : ℂ` intertwining `F1 ∘ τ_1 = c12 • (TOp · τ_2 ∘ F2)` and scaling the canonical framing
ratio `ratio_1(q) = c12 * ratio_2(p1p1Coord τ1 τ2 q)`. -/
private theorem h4c2_local_overlap_ratio
    (hOverlap : T_h_4c2b_local_overlap_comparison_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (_hG1 : T_g_1_local_model_v1)
    (_hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym} {c_frame : ℂ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
    (hOOp1 : ∀ i1 i2, IsOpen (O1.OOp i1 i2) ∧ f1IsConic (O1.OOp i1 i2) ∧ O1.OOp i1 i2 ⊆ O1.UOp i1 ∧
      Set.MapsTo f1PhaseToContact (O1.OOp i1 i2) (O1.OY i1 i2))
    (hOOp2 : ∀ j1 j2, IsOpen (O2.OOp j1 j2) ∧ f1IsConic (O2.OOp j1 j2) ∧ O2.OOp j1 j2 ⊆ O2.UOp j1 ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hSky1_OOp : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∀ i1 i2,
      AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i1 → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i2 →
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1) t ∈ O1.OOp i1 i2)
    (hSky2_OOp : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 → ∀ j1 j2,
      AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j1 → AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j2 →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1' ab2' z') j1) t' ∈ O2.OOp j1 j2)
    (hphiOp1 : ∀ i1 i2, f1IsSheafLocalOpMap (O1.UOp i2) (O1.OOp i1 i2) (O1.phiOp i1 i2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)))
    (hphiOp2 : ∀ j1 j2, f1IsSheafLocalOpMap (O2.UOp j2) (O2.OOp j1 j2) (O2.phiOp j1 j2)
      (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)))
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 0) (hLaw1 : h4HasOrder0SymbolLawAt O1 0)
    (hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0)) (hLaw2 : h4HasOrder0SymbolLawAt O2 (h.base 0))
    (hcf1_ne : O1.coneFrame 0 ≠ 0) (hcframe_ne : c_frame ≠ 0)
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
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    {i1 i2 : ι} {j1 j2 : κ}
    (hkOp1 : f1IsSheafLocalOpMap (O1.UOp i1) (opCompDtgt O1 O2 h i1 j1) (kOp i1 j1) (opCompPhaseMap O1 h i1 j1))
    (hkOp2 : f1IsSheafLocalOpMap (O1.UOp i2) (opCompDtgt O1 O2 h i2 j2) (kOp i2 j2) (opCompPhaseMap O1 h i2 j2))
    (hTOp12 :
      let Dov := opCompDov O1 O2 h i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))
          V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (kOp i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P)))
              (f1ZAdjoint 0 (TOp i1 i2 j1 j2))))
    {V_s1 V_t1 V_s2 V_t2 : Set H3ModQ}
    {F1 F1Inv F2 : OpModSec → OpModSec}
    {χ1 χInv1 χ2 χInv2 : H3ModQ → H3ModQ}
    (hVs1_o : IsOpen V_s1) (hVt1_o : IsOpen V_t1) (hVs2_o : IsOpen V_s2) (hVt2_o : IsOpen V_t2)
    (hWs1_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s1 ∧ pt.2 ≠ 0} ⊆ opCompModDsrcV2 O1 O2 h i1 j1)
    (hWt1_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t1 ∧ pt.2 ≠ 0} ⊆ opCompModDtgtV2 O1 O2 h i1 j1)
    (hWs2_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s2 ∧ pt.2 ≠ 0} ⊆ opCompModDsrcV2 O1 O2 h i2 j2)
    (hWt2_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t2 ∧ pt.2 ≠ 0} ⊆ opCompModDtgtV2 O1 O2 h i2 j2)
    (hχ1_an : AnalyticOnNhd ℂ χ1 V_t1) (_hχInv1_an : AnalyticOnNhd ℂ χInv1 V_s1)
    (hχ2_an : AnalyticOnNhd ℂ χ2 V_t2) (hχInv2_an : AnalyticOnNhd ℂ χInv2 V_s2)
    (hχ1_p : ∀ q ∈ V_t1, χ1 q ∈ V_s1 ∧ χInv1 (χ1 q) = q ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (χ1 q 0, χ1 q 1))
        (O2.Q (h.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 (q 0, q 1)))
    (_hχInv1_p : ∀ q ∈ V_s1, χInv1 q ∈ V_t1 ∧ χ1 (χInv1 q) = q)
    (hχ2_p : ∀ q ∈ V_t2, χ2 q ∈ V_s2 ∧ χInv2 (χ2 q) = q ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 (χ2 q 0, χ2 q 1))
        (O2.Q (h.base 0) (O2.modPatch j2).1 (O2.modPatch j2).2 (q 0, q 1)))
    (hχInv2_p : ∀ q ∈ V_s2, χInv2 q ∈ V_t2 ∧ χ2 (χInv2 q) = q)
    (hF2_ne : ∀ q ∈ V_t2, opModPrincipal 0 (F2 opModGen0) (q 0, q 1) 1 ≠ 0)
    (hF1_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
      Set.MapsTo χ1 V2 V1 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W1 m1 m2 → opModEqOn W2 (F1 m1) (F1 m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W2 (F1 (opModAdd m1 m2)) (opModAdd (F1 m1) (F1 m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W1 v →
        opModEqOn W2 (F1 (opModSmul c v)) (opModSmul c (F1 v))) ∧
      (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (F1 v)) ∧
      (∀ (U1 U2 : Set F1PhasePt),
        OpModDomLiftsInto O1 0 i1 U1 W1 → OpModDomLiftsInto O2 (h.base 0) j1 U2 W2 →
        U2 ⊆ opCompDtgt O1 O2 h i1 j1 → Set.MapsTo (opCompPhaseMap O1 h i1 j1) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
          opModEqOn W2 (F1 (O1.modAct 0 i1 P v)) (O2.modAct (h.base 0) j1 (kOp i1 j1 P) (F1 v))))
    (hF1Inv_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
      Set.MapsTo χInv1 V1 V2 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
        opModEqOn W2 m1 m2 → opModEqOn W1 (F1Inv m1) (F1Inv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
        opModEqOn W1 (F1Inv (opModAdd m1 m2)) (opModAdd (F1Inv m1) (F1Inv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W2 v →
        opModEqOn W1 (F1Inv (opModSmul c v)) (opModSmul c (F1Inv v))) ∧
      (∀ d v, opModIsAnalytic d W2 v → opModIsAnalytic d W1 (F1Inv v)))
    (hInv1_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
      Set.MapsTo χ1 V2 V1 → Set.MapsTo χInv1 V1 V2 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (F1Inv (F1 v)) v) ∧
      (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (F1 (F1Inv w)) w))
    (hF2_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s2 → IsOpen V2 → V2 ⊆ V_t2 →
      Set.MapsTo χ2 V2 V1 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W1 m1 m2 → opModEqOn W2 (F2 m1) (F2 m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W2 (F2 (opModAdd m1 m2)) (opModAdd (F2 m1) (F2 m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W1 v →
        opModEqOn W2 (F2 (opModSmul c v)) (opModSmul c (F2 v))) ∧
      (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (F2 v)) ∧
      (∀ (U1 U2 : Set F1PhasePt),
        OpModDomLiftsInto O1 0 i2 U1 W1 → OpModDomLiftsInto O2 (h.base 0) j2 U2 W2 →
        U2 ⊆ opCompDtgt O1 O2 h i2 j2 → Set.MapsTo (opCompPhaseMap O1 h i2 j2) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
          opModEqOn W2 (F2 (O1.modAct 0 i2 P v)) (O2.modAct (h.base 0) j2 (kOp i2 j2 P) (F2 v))))
    {u0' u0'' : H3ModQ} (hu0'1 : u0' ∈ V_t1) (hu0''2 : u0'' ∈ V_t2)
    (hp1_0 : P1P1Same (O2.modPatch j1).1 (O2.modPatch j1).2 (u0' 0, u0' 1)
      (O2.modPatch j2).1 (O2.modPatch j2).2 (u0'' 0, u0'' 1)) :
    let x2 : MPt := h.base 0
    let σ1 := O1.modPatch i1; let σ2 := O1.modPatch i2
    let τ1 := O2.modPatch j1; let τ2 := O2.modPatch j2
    ∃ (c12 : ℂ) (B_s2 B_t : Set H3ModQ),
      c12 ≠ 0 ∧ IsOpen B_s2 ∧ IsOpen B_t ∧
      χ2 u0'' ∈ B_s2 ∧ u0' ∈ B_t ∧
      B_s2 ⊆ V_s2 ∧ B_t ⊆ V_t1 ∧
      (∀ q ∈ B_t, (τ1.1 ≠ τ2.1 → q 0 ≠ 0) ∧ (τ1.2 ≠ τ2.2 → q 1 ≠ 0) ∧
        p1p1H3 τ1 τ2 q ∈ V_t2 ∧ χ2 (p1p1H3 τ1 τ2 q) ∈ B_s2) ∧
      (∀ q ∈ B_s2, (σ2.1 ≠ σ1.1 → q 0 ≠ 0) ∧ (σ2.2 ≠ σ1.2 → q 1 ≠ 0) ∧
        p1p1H3 σ2 σ1 q ∈ V_s1) ∧
      (∀ d v, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} v →
        opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
          (F1 (O1.tauMod 0 i1 i2 v))
          (opModSmul c12 (O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (F2 v))))) ∧
      (∀ q ∈ B_t,
        let q1' := (q 0, q 1)
        let q2' := p1p1Coord τ1 τ2 q1'
        let q1 := (χ1 q 0, χ1 q 1)
        let q2 := (χ2 (p1p1H3 τ1 τ2 q) 0, χ2 (p1p1H3 τ1 τ2 q) 1)
        opModPrincipal 0 (F1 opModGen0) q1' 1 * (O1.coneFrame 0 * O1.skyFrame 0 i1 q1) *
          h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) / (c_frame * O2.skyFrame x2 j1 q1') =
        c12 * (opModPrincipal 0 (F2 opModGen0) q2' 1 * (O1.coneFrame 0 * O1.skyFrame 0 i2 q2) *
          h.unit i2 j2 (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 q2) i2) / (c_frame * O2.skyFrame x2 j2 q2'))) := by
  intro x2 σ1 σ2 τ1 τ2
  rcases hStd1 with ⟨hStd1_dom_o, hStd1_dom_iff, hStd1_dom_uop, hStd1_cov,
    hStd1_congr, hStd1_an, hStd1_one, hStd1_mul, hStd1_addP, hStd1_smulP, hStd1_addV, hStd1_smulV,
    hStd1_unit, hStd1_st, hStd1_tau, hStd1_tauInv, hStd1_tauSemi, hStd1_tauId, hStd1_tau3,
    hStd1_tauPrinc, hStd1_sf_an, hStd1_sf_coc⟩
  rcases hStd2 with ⟨hStd2_dom_o, hStd2_dom_iff, hStd2_dom_uop, hStd2_cov,
    hStd2_congr, hStd2_an, hStd2_one, hStd2_mul, hStd2_addP, hStd2_smulP, hStd2_addV, hStd2_smulV,
    hStd2_unit, hStd2_st, hStd2_tau, hStd2_tauInv, hStd2_tauSemi, hStd2_tauId, hStd2_tau3,
    hStd2_tauPrinc, hStd2_sf_an, hStd2_sf_coc⟩
  have hStd1' : OpIsLocallyStandardModuleAtV2 O1 0 :=
    ⟨hStd1_dom_o, hStd1_dom_iff, hStd1_dom_uop, hStd1_cov, hStd1_congr, hStd1_an, hStd1_one,
     hStd1_mul, hStd1_addP, hStd1_smulP, hStd1_addV, hStd1_smulV, hStd1_unit, hStd1_st,
     hStd1_tau, hStd1_tauInv, hStd1_tauSemi, hStd1_tauId, hStd1_tau3, hStd1_tauPrinc,
     hStd1_sf_an, hStd1_sf_coc⟩
  have hStd2' : OpIsLocallyStandardModuleAtV2 O2 x2 :=
    ⟨hStd2_dom_o, hStd2_dom_iff, hStd2_dom_uop, hStd2_cov, hStd2_congr, hStd2_an, hStd2_one,
     hStd2_mul, hStd2_addP, hStd2_smulP, hStd2_addV, hStd2_smulV, hStd2_unit, hStd2_st,
     hStd2_tau, hStd2_tauInv, hStd2_tauSemi, hStd2_tauId, hStd2_tau3, hStd2_tauPrinc,
     hStd2_sf_an, hStd2_sf_coc⟩
  -- Helper: any overlapping pair (q1' ∈ V_t1, q2' ∈ V_t2) with P1P1Same yields P1P1Same for (χ1 q1', χ2 q2')
  have hsrc_same : ∀ (q1' q2' : H3ModQ), q1' ∈ V_t1 → q2' ∈ V_t2 →
      P1P1Same τ1.1 τ1.2 (q1' 0, q1' 1) τ2.1 τ2.2 (q2' 0, q2' 1) →
      P1P1Same σ1.1 σ1.2 (χ1 q1' 0, χ1 q1' 1) σ2.1 σ2.2 (χ2 q2' 0, χ2 q2' 1) := by
    intro q1' q2' hq1' hq2' hp
    have hm1 := (hbij _ _).mp (hχ1_p q1' hq1').2.2
    have hm2 := (hbij _ _).mp (hχ2_p q2' hq2').2.2
    rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩
    rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
    have ht_same := hSky2.1 τ1.1 τ1.2 (q1' 0, q1' 1) τ2.1 τ2.2 (q2' 0, q2' 1) hp
    have hs_same := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp1)
      (h4c2_atlasSame_trans hAt1 (hfInv.1 p1 p2 hp1V hp2V
        (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp1s)
          (h4c2_atlasSame_trans hAt2 ht_same hp2s))) hfp2)
    exact hSky1.2.1.1 σ1.1 σ1.2 _ σ2.1 σ2.2 _ hs_same
  let u0_1 : H3ModQ := χ1 u0'
  let u0_2 : H3ModQ := χ2 u0''
  have hu0_1_s1 : u0_1 ∈ V_s1 := (hχ1_p u0' hu0'1).1
  have hu0_2_s2 : u0_2 ∈ V_s2 := (hχ2_p u0'' hu0''2).1
  have hp1_t0 := h4c2_p1p1Coord_of_same hp1_0
  have hp1_t0_sym := h4c2_p1p1Coord_of_same (h4c2_p1p1Same_symm hp1_0)
  have hp1_s0_raw := hsrc_same u0' u0'' hu0'1 hu0''2 hp1_0
  have hp1_s0 := h4c2_p1p1Coord_of_same hp1_s0_raw
  have hp1_s0_sym := h4c2_p1p1Coord_of_same (h4c2_p1p1Same_symm hp1_s0_raw)
  have hu0''_eq : p1p1H3 τ1 τ2 u0' = u0'' := funext fun k => by
    fin_cases k <;> [exact congrArg Prod.fst hp1_t0.2.2; exact congrArg Prod.snd hp1_t0.2.2]
  have hu0'_eq : p1p1H3 τ2 τ1 u0'' = u0' := funext fun k => by
    fin_cases k <;> [exact congrArg Prod.fst hp1_t0_sym.2.2; exact congrArg Prod.snd hp1_t0_sym.2.2]
  have hu0_2_eq : p1p1H3 σ1 σ2 u0_1 = u0_2 := funext fun k => by
    fin_cases k <;> [exact congrArg Prod.fst hp1_s0.2.2; exact congrArg Prod.snd hp1_s0.2.2]
  have hu0_1_eq : p1p1H3 σ2 σ1 u0_2 = u0_1 := funext fun k => by
    fin_cases k <;> [exact congrArg Prod.fst hp1_s0_sym.2.2; exact congrArg Prod.snd hp1_s0_sym.2.2]
  -- Invert straightenings at u0_2 (O1, 0, i2) and u0' (O2, x2, j1)
  obtain ⟨V_st_s, rZ_s, rTh_s, U_st_s, phi_s, phiInv_s, st_s, stInv_s, iso_s, isoInv_s,
    hVss_o, _, hu0_2_Vst, hrZ_s, hrTh_s, _, hUss_o, hUss_c, hUss_sub, _,
    hphis_an, hphiInvs_an, hphis_maps, _, hphis_l, hphis_r, hphis_hom, hphiInvs_hom, _, hphis_lam,
    hsts_sl, hstInvs_sl, _, hsts_inv_r, hiso_s⟩ :=
    h4c2_invert_straight hC2b1 (fun a => (hUOp1 a).2.2.1) hStd1' i2 (u0_2 0, u0_2 1)
      (hWs2_sub ⟨by change ![u0_2 0, u0_2 1] ∈ V_s2; rw [h4c2_vec2_eta]; exact hu0_2_s2, one_ne_zero⟩).1.1
  obtain ⟨V_st_t, rZ_t, rTh_t, U_st_t, phi_t, phiInv_t, st_t, stInv_t, iso_t, isoInv_t,
    hVst_o, _, hu0'_Vst, hrZ_t, hrTh_t, _, hUst_o, hUst_c, hUst_sub, _,
    hphit_an, hphiInvt_an, hphit_maps, _, hphit_l, hphit_r, hphit_hom, hphiInvt_hom, _, hphit_lam,
    hstt_sl, _, _, _, hiso_t⟩ :=
    h4c2_invert_straight hC2b1 (fun b => (hUOp2 b).2.2.1) hStd2' j1 (u0' 0, u0' 1)
      (hWt1_sub ⟨by change ![u0' 0, u0' 1] ∈ V_t1; rw [h4c2_vec2_eta]; exact hu0'1, one_ne_zero⟩).1.1
  -- Construct open conic overlap phase sets
  have hgood1 := h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2
    (fun a => ⟨(hUOp1 a).1, (hUOp1 a).2.1⟩) (fun b => ⟨(hUOp2 b).1, (hUOp2 b).2.1, (hUOp2 b).2.2.1⟩)
    hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i1 j1
  have hgood2 := h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2
    (fun a => ⟨(hUOp1 a).1, (hUOp1 a).2.1⟩) (fun b => ⟨(hUOp2 b).1, (hUOp2 b).2.1, (hUOp2 b).2.2.1⟩)
    hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i2 j2
  have hcs1_cont : ContinuousOn (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)) (O1.OOp i1 i2) := by
    have hcy_ne : ∀ y ∈ O1.OY i1 i2, O1.cY i1 i2 y ≠ 0 := fun y hy h0 => by
      have hm := hCon1.1.2.2 i1 i2 i1 y hy (hAt1.2.2.2.2.1 i1 i2 hy)
      rw [hCon1.1.2.1 i1 y ((hAt1.2.1 i1 i2).2 hy), h0, mul_zero] at hm; exact one_ne_zero hm.symm
    exact (h4c2_f1ContactSymplect_analytic hC2a (hAt1.2.1 i1 i2).1
      (hC2a.1.2.1 _ 5 _ _ (hAt1.2.1 i1 i2).1 (hAt1.2.2.2.1 i1 i2))
      (hC2a.1.1 _ _ _ (hAt1.2.1 i1 i2).1 (hCon1.1.1 i1 i2)) hcy_ne).continuousOn.mono
      fun _ hz => ⟨(hUOp1 i1).2.2.1 ((hOOp1 i1 i2).2.2.1 hz), (hOOp1 i1 i2).2.2.2 hz⟩
  have hcs2_cont : ContinuousOn (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (O2.OOp j1 j2) := by
    have hcy_ne : ∀ y ∈ O2.OY j1 j2, O2.cY j1 j2 y ≠ 0 := fun y hy h0 => by
      have hm := hCon2.1.2.2 j1 j2 j1 y hy (hAt2.2.2.2.2.1 j1 j2 hy)
      rw [hCon2.1.2.1 j1 y ((hAt2.2.1 j1 j2).2 hy), h0, mul_zero] at hm; exact one_ne_zero hm.symm
    exact (h4c2_f1ContactSymplect_analytic hC2a (hAt2.2.1 j1 j2).1
      (hC2a.1.2.1 _ 5 _ _ (hAt2.2.1 j1 j2).1 (hAt2.2.2.2.1 j1 j2))
      (hC2a.1.1 _ _ _ (hAt2.2.1 j1 j2).1 (hCon2.1.1 j1 j2)) hcy_ne).continuousOn.mono
      fun _ hz => ⟨(hUOp2 j1).2.2.1 ((hOOp2 j1 j2).2.2.1 hz), (hOOp2 j1 j2).2.2.2 hz⟩
  let U_ov_open : Set F1PhasePt :=
    {z ∈ O2.OOp j1 j2 ∩ opCompDgood O1 O2 h i1 j1 |
      f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) z ∈ opCompDgood O1 O2 h i2 j2 ∧
      opCompPhaseMap O1 h i1 j1 z ∈ O1.OOp i1 i2}
  have hUov_o : IsOpen U_ov_open := by
    convert ((hcs2_cont.mono Set.inter_subset_left).isOpen_inter_preimage ((hOOp2 j1 j2).1.inter hgood1.1) hgood2.1).inter
      ((hgood1.2.2.1.mono Set.inter_subset_right).isOpen_inter_preimage ((hOOp2 j1 j2).1.inter hgood1.1) (hOOp1 i1 i2).1) using 1
    ext z; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
  have hUov_c : f1IsConic U_ov_open := fun z hz c hc =>
    ⟨⟨(hOOp2 j1 j2).2.1 z hz.1.1 c hc, hgood1.2.1 z hz.1.2 c hc⟩,
     ⟨by rw [h4c2_f1ContactSymplect_smul _ _ z hc]; exact hgood2.2.1 _ hz.2.1 c hc,
      by rw [hgood1.2.2.2.1 z hz.1.2 c hc]; exact (hOOp1 i1 i2).2.1 _ hz.2.2 c hc⟩⟩
  have hUov_sub_Dov : U_ov_open ⊆ opCompDov O1 O2 h i1 i2 j1 j2 := fun z hz => by
    have hcy2_ne : O2.cY j1 j2 (f1PhaseToContact z) ≠ 0 := fun h0 => by
      have hy := (hOOp2 j1 j2).2.2.2 hz.1.1
      have hm := hCon2.1.2.2 j1 j2 j1 _ hy (hAt2.2.2.2.2.1 j1 j2 hy)
      rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hy), h0, mul_zero] at hm; exact one_ne_zero hm.symm
    have hp2c_cs : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) z) =
        O2.phiY j1 j2 (f1PhaseToContact z) :=
      h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne)
        ((hUOp2 j1).2.2.1 ((hOOp2 j1 j2).2.2.1 hz.1.1)))
    refine ⟨hz.1.1, hz.1.2.1.2.1, ?_, hz.1.2.1.2.2.1, ?_, hz.2.2, hz.2.1.1.2.2.2⟩
    · have h1 := hz.2.1.1.2.1; rwa [hp2c_cs] at h1
    · have h1 := hz.2.1.1.2.2.1; rwa [hp2c_cs] at h1
  have hUov_comm : ∀ z ∈ U_ov_open,
      f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) (opCompPhaseMap O1 h i1 j1 z) =
        opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) z) := fun z hz => by
    have hcy2_ne : O2.cY j1 j2 (f1PhaseToContact z) ≠ 0 := fun h0 => by
      have hy := (hOOp2 j1 j2).2.2.2 hz.1.1
      have hm := hCon2.1.2.2 j1 j2 j1 _ hy (hAt2.2.2.2.2.1 j1 j2 hy)
      rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hy), h0, mul_zero] at hm; exact one_ne_zero hm.symm
    have hp2c_cs : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) z) =
        O2.phiY j1 j2 (f1PhaseToContact z) :=
      h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne)
        ((hUOp2 j1).2.2.1 ((hOOp2 j1 j2).2.2.1 hz.1.1)))
    have hg2 : atlasCoord O1.phiY (h.fInv (j2, O2.phiY j1 j2 (f1PhaseToContact z))) i2 ∈ h.Vsrc i2 := by
      have h1 := hz.2.1.2; rwa [hp2c_cs] at h1
    exact h4c2_opCompPhaseMap_overlap hAt1 hAt2 hCon1 hCon2
      (fun a b => ⟨(hOOp2 a b).2.2.1.trans (hUOp2 a).2.2.1, (hOOp2 a b).2.2.2⟩)
      (fun a => (hVsrc a).2) (fun b => (hVtgt b).2) hf hfInv hbij hunit_coc
      (hUov_sub_Dov hz) hz.1.2.2 hg2 (hgood1.2.2.2.2.1 z hz.1.2).2.2
  -- Shrink convex ball B_s2 around u0_2 with matched open sets B_s1, B_t2, B_t
  let V_t_ok : Set H3ModQ := {q ∈ V_t1 ∩ V_st_t | (τ1.1 ≠ τ2.1 → q 0 ≠ 0) ∧ (τ1.2 ≠ τ2.2 → q 1 ≠ 0)}
  have hVtok_o : IsOpen V_t_ok := by
    refine (hVt1_o.inter hVst_o).inter (IsOpen.inter ?_ ?_)
    · by_cases h1 : τ1.1 = τ2.1
      · exact (show (fun q : H3ModQ => τ1.1 ≠ τ2.1 → q 0 ≠ 0) = Set.univ by funext q; exact propext ⟨fun _ => trivial, fun _ h => absurd h1 h⟩) ▸ isOpen_univ
      · exact (show (fun q : H3ModQ => τ1.1 ≠ τ2.1 → q 0 ≠ 0) = (fun p : H3ModQ => p 0) ⁻¹' {y : ℂ | y ≠ 0} by funext q; exact propext ⟨fun h => h h1, fun h _ => h⟩) ▸ isOpen_ne.preimage (continuous_apply (0 : Fin 2))
    · by_cases h2 : τ1.2 = τ2.2
      · exact (show (fun q : H3ModQ => τ1.2 ≠ τ2.2 → q 1 ≠ 0) = Set.univ by funext q; exact propext ⟨fun _ => trivial, fun _ h => absurd h2 h⟩) ▸ isOpen_univ
      · exact (show (fun q : H3ModQ => τ1.2 ≠ τ2.2 → q 1 ≠ 0) = (fun p : H3ModQ => p 1) ⁻¹' {y : ℂ | y ≠ 0} by funext q; exact propext ⟨fun h => h h2, fun h _ => h⟩) ▸ isOpen_ne.preimage (continuous_apply (1 : Fin 2))
  have hVt2_inv_o : IsOpen {q ∈ V_t2 | (τ2.1 ≠ τ1.1 → q 0 ≠ 0) ∧ (τ2.2 ≠ τ1.2 → q 1 ≠ 0)} := by
    refine hVt2_o.inter (IsOpen.inter ?_ ?_)
    · by_cases h1 : τ2.1 = τ1.1
      · exact (show (fun q : H3ModQ => τ2.1 ≠ τ1.1 → q 0 ≠ 0) = Set.univ by funext q; exact propext ⟨fun _ => trivial, fun _ h => absurd h1 h⟩) ▸ isOpen_univ
      · exact (show (fun q : H3ModQ => τ2.1 ≠ τ1.1 → q 0 ≠ 0) = (fun p : H3ModQ => p 0) ⁻¹' {y : ℂ | y ≠ 0} by funext q; exact propext ⟨fun h => h h1, fun h _ => h⟩) ▸ isOpen_ne.preimage (continuous_apply (0 : Fin 2))
    · by_cases h2 : τ2.2 = τ1.2
      · exact (show (fun q : H3ModQ => τ2.2 ≠ τ1.2 → q 1 ≠ 0) = Set.univ by funext q; exact propext ⟨fun _ => trivial, fun _ h => absurd h2 h⟩) ▸ isOpen_univ
      · exact (show (fun q : H3ModQ => τ2.2 ≠ τ1.2 → q 1 ≠ 0) = (fun p : H3ModQ => p 1) ⁻¹' {y : ℂ | y ≠ 0} by funext q; exact propext ⟨fun h => h h2, fun h _ => h⟩) ▸ isOpen_ne.preimage (continuous_apply (1 : Fin 2))
  have hVs2_inv_o : IsOpen {q ∈ V_s2 ∩ V_st_s | (σ2.1 ≠ σ1.1 → q 0 ≠ 0) ∧ (σ2.2 ≠ σ1.2 → q 1 ≠ 0)} := by
    refine (hVs2_o.inter hVss_o).inter (IsOpen.inter ?_ ?_)
    · by_cases h1 : σ2.1 = σ1.1
      · exact (show (fun q : H3ModQ => σ2.1 ≠ σ1.1 → q 0 ≠ 0) = Set.univ by funext q; exact propext ⟨fun _ => trivial, fun _ h => absurd h1 h⟩) ▸ isOpen_univ
      · exact (show (fun q : H3ModQ => σ2.1 ≠ σ1.1 → q 0 ≠ 0) = (fun p : H3ModQ => p 0) ⁻¹' {y : ℂ | y ≠ 0} by funext q; exact propext ⟨fun h => h h1, fun h _ => h⟩) ▸ isOpen_ne.preimage (continuous_apply (0 : Fin 2))
    · by_cases h2 : σ2.2 = σ1.2
      · exact (show (fun q : H3ModQ => σ2.2 ≠ σ1.2 → q 1 ≠ 0) = Set.univ by funext q; exact propext ⟨fun _ => trivial, fun _ h => absurd h2 h⟩) ▸ isOpen_univ
      · exact (show (fun q : H3ModQ => σ2.2 ≠ σ1.2 → q 1 ≠ 0) = (fun p : H3ModQ => p 1) ⁻¹' {y : ℂ | y ≠ 0} by funext q; exact propext ⟨fun h => h h2, fun h _ => h⟩) ▸ isOpen_ne.preimage (continuous_apply (1 : Fin 2))
  have hVs1_inv_o : IsOpen {q ∈ V_s1 | (σ1.1 ≠ σ2.1 → q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → q 1 ≠ 0)} := by
    refine hVs1_o.inter (IsOpen.inter ?_ ?_)
    · by_cases h1 : σ1.1 = σ2.1
      · exact (show (fun q : H3ModQ => σ1.1 ≠ σ2.1 → q 0 ≠ 0) = Set.univ by funext q; exact propext ⟨fun _ => trivial, fun _ h => absurd h1 h⟩) ▸ isOpen_univ
      · exact (show (fun q : H3ModQ => σ1.1 ≠ σ2.1 → q 0 ≠ 0) = (fun p : H3ModQ => p 0) ⁻¹' {y : ℂ | y ≠ 0} by funext q; exact propext ⟨fun h => h h1, fun h _ => h⟩) ▸ isOpen_ne.preimage (continuous_apply (0 : Fin 2))
    · by_cases h2 : σ1.2 = σ2.2
      · exact (show (fun q : H3ModQ => σ1.2 ≠ σ2.2 → q 1 ≠ 0) = Set.univ by funext q; exact propext ⟨fun _ => trivial, fun _ h => absurd h2 h⟩) ▸ isOpen_univ
      · exact (show (fun q : H3ModQ => σ1.2 ≠ σ2.2 → q 1 ≠ 0) = (fun p : H3ModQ => p 1) ⁻¹' {y : ℂ | y ≠ 0} by funext q; exact propext ⟨fun h => h h2, fun h _ => h⟩) ▸ isOpen_ne.preimage (continuous_apply (1 : Fin 2))
  -- Continuity of p1p1H3 maps at u0_2 and u0''
  have hcont_s2s1 : ContinuousAt (p1p1H3 σ2 σ1) u0_2 :=
    (h4c2_p1p1H3_analyticAt σ2 σ1 u0_2 hp1_s0_sym.1 hp1_s0_sym.2.1).continuousAt
  have hcont_t2t1 : ContinuousAt (fun q => p1p1H3 τ2 τ1 (χInv2 q)) u0_2 :=
    ContinuousAt.comp (g := p1p1H3 τ2 τ1) (f := χInv2)
      (by
        have hχ20 : χInv2 u0_2 = u0'' := (hχ2_p u0'' hu0''2).2.1
        rw [hχ20]
        exact (h4c2_p1p1H3_analyticAt τ2 τ1 u0'' hp1_t0_sym.1 hp1_t0_sym.2.1).continuousAt)
      (hχInv2_an u0_2 hu0_2_s2).continuousAt
  have hnhds_s2 : {q | q ∈ V_s2 ∩ V_st_s ∧ (σ2.1 ≠ σ1.1 → q 0 ≠ 0) ∧ (σ2.2 ≠ σ1.2 → q 1 ≠ 0) ∧
      p1p1H3 σ2 σ1 q ∈ V_s1 ∧
      (τ2.1 ≠ τ1.1 → χInv2 q 0 ≠ 0) ∧ (τ2.2 ≠ τ1.2 → χInv2 q 1 ≠ 0) ∧
      p1p1H3 τ2 τ1 (χInv2 q) ∈ V_t_ok} ∈ 𝓝 u0_2 := by
    have h1 : {q ∈ V_s2 ∩ V_st_s | (σ2.1 ≠ σ1.1 → q 0 ≠ 0) ∧ (σ2.2 ≠ σ1.2 → q 1 ≠ 0)} ∈ 𝓝 u0_2 :=
      hVs2_inv_o.mem_nhds ⟨⟨hu0_2_s2, by rwa [h4c2_vec2_eta] at hu0_2_Vst⟩, hp1_s0_sym.1, hp1_s0_sym.2.1⟩
    have h2 : p1p1H3 σ2 σ1 ⁻¹' V_s1 ∈ 𝓝 u0_2 :=
      hcont_s2s1 (hVs1_o.mem_nhds (by rw [hu0_1_eq]; exact hu0_1_s1))
    have h3 : χInv2 ⁻¹' {q ∈ V_t2 | (τ2.1 ≠ τ1.1 → q 0 ≠ 0) ∧ (τ2.2 ≠ τ1.2 → q 1 ≠ 0)} ∈ 𝓝 u0_2 :=
      (hχInv2_an u0_2 hu0_2_s2).continuousAt
        (hVt2_inv_o.mem_nhds (by rw [(hχ2_p u0'' hu0''2).2.1]; exact ⟨hu0''2, hp1_t0_sym.1, hp1_t0_sym.2.1⟩))
    have h4 : (fun q => p1p1H3 τ2 τ1 (χInv2 q)) ⁻¹' V_t_ok ∈ 𝓝 u0_2 :=
      hcont_t2t1 (hVtok_o.mem_nhds (by
        dsimp only
        rw [(hχ2_p u0'' hu0''2).2.1, hu0'_eq]
        exact ⟨⟨hu0'1, by rwa [h4c2_vec2_eta] at hu0'_Vst⟩, hp1_t0.1, hp1_t0.2.1⟩))
    filter_upwards [Filter.inter_mem (Filter.inter_mem h1 h2) (Filter.inter_mem h3 h4)] with q hq
    exact ⟨hq.1.1.1, hq.1.1.2.1, hq.1.1.2.2, hq.1.2, hq.2.1.2.1, hq.2.1.2.2, hq.2.2⟩
  obtain ⟨r_s2, hr_s2, hBs2_ok⟩ := Metric.mem_nhds_iff.mp hnhds_s2
  let B_s2 : Set H3ModQ := Metric.ball u0_2 r_s2
  let B_t : Set H3ModQ :=
    {q ∈ V_t_ok | p1p1H3 τ1 τ2 q ∈ V_t2 ∧ χ2 (p1p1H3 τ1 τ2 q) ∈ B_s2}
  let B_t2 : Set H3ModQ := {q ∈ V_t2 | χ2 q ∈ B_s2}
  let B_s1 : Set H3ModQ :=
    {q ∈ V_s1 | (σ1.1 ≠ σ2.1 → q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → q 1 ≠ 0) ∧ p1p1H3 σ1 σ2 q ∈ B_s2}
  have hBto : IsOpen B_t := by
    have hcont_t1t2 : ContinuousOn (p1p1H3 τ1 τ2) V_t_ok := fun q hq =>
      (h4c2_p1p1H3_analyticAt τ1 τ2 q hq.2.1 hq.2.2).continuousAt.continuousWithinAt
    have h1 : IsOpen {q ∈ V_t_ok | p1p1H3 τ1 τ2 q ∈ V_t2} := hcont_t1t2.isOpen_inter_preimage hVtok_o hVt2_o
    have hcont_c : ContinuousOn (fun q => χ2 (p1p1H3 τ1 τ2 q)) {q ∈ V_t_ok | p1p1H3 τ1 τ2 q ∈ V_t2} :=
      hχ2_an.continuousOn.comp (hcont_t1t2.mono Set.inter_subset_left) fun _ h => h.2
    have h2 : IsOpen {q ∈ {q ∈ V_t_ok | p1p1H3 τ1 τ2 q ∈ V_t2} | χ2 (p1p1H3 τ1 τ2 q) ∈ B_s2} :=
      hcont_c.isOpen_inter_preimage h1 Metric.isOpen_ball
    have heq : B_t = {q ∈ {q ∈ V_t_ok | p1p1H3 τ1 τ2 q ∈ V_t2} | χ2 (p1p1H3 τ1 τ2 q) ∈ B_s2} := by
      ext q; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [heq]; exact h2
  have hBt2o : IsOpen B_t2 := hχ2_an.continuousOn.isOpen_inter_preimage hVt2_o Metric.isOpen_ball
  have hBs1o : IsOpen B_s1 := by
    have hcont_s1s2 : ContinuousOn (p1p1H3 σ1 σ2) {q ∈ V_s1 | (σ1.1 ≠ σ2.1 → q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → q 1 ≠ 0)} :=
      fun q hq => (h4c2_p1p1H3_analyticAt σ1 σ2 q hq.2.1 hq.2.2).continuousAt.continuousWithinAt
    have h1 : IsOpen {q ∈ {q ∈ V_s1 | (σ1.1 ≠ σ2.1 → q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → q 1 ≠ 0)} | p1p1H3 σ1 σ2 q ∈ B_s2} :=
      hcont_s1s2.isOpen_inter_preimage hVs1_inv_o Metric.isOpen_ball
    have heq : B_s1 = {q ∈ {q ∈ V_s1 | (σ1.1 ≠ σ2.1 → q 0 ≠ 0) ∧ (σ1.2 ≠ σ2.2 → q 1 ≠ 0)} | p1p1H3 σ1 σ2 q ∈ B_s2} := by
      ext q; exact ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩⟩
    rw [heq]; exact h1
  have hu0'_Bt : u0' ∈ B_t :=
    ⟨⟨⟨hu0'1, by rwa [h4c2_vec2_eta] at hu0'_Vst⟩, hp1_t0.1, hp1_t0.2.1⟩,
     by rw [hu0''_eq]; exact hu0''2, by rw [hu0''_eq]; exact Metric.mem_ball_self hr_s2⟩
  -- Key bijections among B_s2, B_s1, B_t2, B_t
  have hBt_to_Bs1 : ∀ q ∈ B_t, χ1 q ∈ B_s1 ∧ p1p1H3 σ1 σ2 (χ1 q) = χ2 (p1p1H3 τ1 τ2 q) := by
    intro q hq
    have hp_t : P1P1Same τ1.1 τ1.2 (q 0, q 1) τ2.1 τ2.2 ((p1p1H3 τ1 τ2 q) 0, (p1p1H3 τ1 τ2 q) 1) :=
      h4c2_p1p1Same_p1p1Coord hq.1.2.1 hq.1.2.2
    have hp_s := h4c2_p1p1Coord_of_same (hsrc_same q (p1p1H3 τ1 τ2 q) hq.1.1.1 hq.2.1 hp_t)
    have heq : p1p1H3 σ1 σ2 (χ1 q) = χ2 (p1p1H3 τ1 τ2 q) := funext fun k => by
      fin_cases k <;> [exact congrArg Prod.fst hp_s.2.2; exact congrArg Prod.snd hp_s.2.2]
    exact ⟨⟨(hχ1_p q hq.1.1.1).1, hp_s.1, hp_s.2.1, by rw [heq]; exact hq.2.2⟩, heq⟩
  have hBs2_to_Bt : ∀ q ∈ B_s2, p1p1H3 τ2 τ1 (χInv2 q) ∈ B_t ∧
      χ1 (p1p1H3 τ2 τ1 (χInv2 q)) = p1p1H3 σ2 σ1 q := by
    intro q hq
    have hok := hBs2_ok hq
    have hinv_t : p1p1H3 τ1 τ2 (p1p1H3 τ2 τ1 (χInv2 q)) = χInv2 q :=
      h4c2_p1p1H3_inv τ2 τ1 (χInv2 q) hok.2.2.2.2.1 hok.2.2.2.2.2.1
    have hmem_Bt : p1p1H3 τ2 τ1 (χInv2 q) ∈ B_t :=
      ⟨hok.2.2.2.2.2.2, by rw [hinv_t]; exact (hχInv2_p q hok.1.1).1,
       by rw [hinv_t, (hχInv2_p q hok.1.1).2]; exact hq⟩
    have heq1 := (hBt_to_Bs1 _ hmem_Bt).2
    rw [hinv_t, (hχInv2_p q hok.1.1).2] at heq1
    have h1 := (hBt_to_Bs1 _ hmem_Bt).1
    have hinv_s := h4c2_p1p1H3_inv σ1 σ2 (χ1 (p1p1H3 τ2 τ1 (χInv2 q))) h1.2.1 h1.2.2.1
    rw [heq1] at hinv_s
    exact ⟨hmem_Bt, hinv_s.symm⟩
  have hBs1_to_Bt : ∀ q ∈ B_s1, χInv1 q ∈ B_t := fun q hq => by
    have h2 := hBs2_to_Bt (p1p1H3 σ1 σ2 q) hq.2.2.2
    have hinv_s : p1p1H3 σ2 σ1 (p1p1H3 σ1 σ2 q) = q := h4c2_p1p1H3_inv σ1 σ2 q hq.2.1 hq.2.2.1
    have hq_eq : χ1 (p1p1H3 τ2 τ1 (χInv2 (p1p1H3 σ1 σ2 q))) = q := by rw [h2.2, hinv_s]
    have hχInv_eq : χInv1 q = p1p1H3 τ2 τ1 (χInv2 (p1p1H3 σ1 σ2 q)) := by
      conv_lhs => rw [← hq_eq]
      exact (hχ1_p _ h2.1.1.1.1).2.1
    rw [hχInv_eq]; exact h2.1
  -- Module domains W_s2, W_s1, W_t2, W_t
  let W_s2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0}
  let W_s1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s1 ∧ pt.2 ≠ 0}
  let W_t2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t2 ∧ pt.2 ≠ 0}
  let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
  have hWs2_ov : W_s2 ⊆ opModDomOv O1 0 i2 i1 := fun pt hpt => by
    have hok := hBs2_ok hpt.1
    have hd2 := hWs2_sub ⟨hok.1.1, hpt.2⟩
    have hq1_mem : p1p1H3 σ2 σ1 ![pt.1.1, pt.1.2] ∈ V_s1 := hok.2.2.2.1
    have hd1 := hWs1_sub (show (p1p1Coord σ2 σ1 pt.1, pt.2) ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V_s1 ∧ p.2 ≠ 0} from
      ⟨hq1_mem, hpt.2⟩)
    have hsame_s := hSky1.1 σ2.1 σ2.2 pt.1 σ1.1 σ1.2 (p1p1Coord σ2 σ1 pt.1)
      (h4c2_p1p1Same_p1p1Coord hok.2.1 hok.2.2.1)
    have hIn1 : AtlasInChart O1.OY (O1.Q 0 σ2.1 σ2.2 pt.1) i1 :=
      (h4c2_atlasInChart_of_same hAt1 (h4c2_atlasSame_symm hAt1 hsame_s) hd1.1.2.1).1
    exact ⟨hd2.1.1, hok.2.1, hok.2.2.1, hd2.1.2.1, hIn1,
      hSky1_OOp σ2.1 σ2.2 pt.1 pt.2 hpt.2 i2 i1 hd2.1.2.1 hIn1, hd1.1.1⟩
  have hWs1_ov : W_s1 ⊆ opModDomOv O1 0 i1 i2 := fun pt hpt => by
    have hd1 := hWs1_sub ⟨hpt.1.1, hpt.2⟩
    have hq2_mem : p1p1H3 σ1 σ2 ![pt.1.1, pt.1.2] ∈ B_s2 := hpt.1.2.2.2
    have hd2 := hWs2_sub (show (p1p1Coord σ1 σ2 pt.1, pt.2) ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V_s2 ∧ p.2 ≠ 0} from
      ⟨(hBs2_ok hq2_mem).1.1, hpt.2⟩)
    have hsame_s := hSky1.1 σ1.1 σ1.2 pt.1 σ2.1 σ2.2 (p1p1Coord σ1 σ2 pt.1)
      (h4c2_p1p1Same_p1p1Coord hpt.1.2.1 hpt.1.2.2.1)
    have hIn2 : AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 pt.1) i2 :=
      (h4c2_atlasInChart_of_same hAt1 (h4c2_atlasSame_symm hAt1 hsame_s) hd2.1.2.1).1
    exact ⟨hd1.1.1, hpt.1.2.1, hpt.1.2.2.1, hd1.1.2.1, hIn2,
      hSky1_OOp σ1.1 σ1.2 pt.1 pt.2 hpt.2 i1 i2 hd1.1.2.1 hIn2, hd2.1.1⟩
  have hOv1_fwd : OpModOvPair O1 0 i1 i2 W_s2 W_s1 :=
    ⟨h4c2_isOpen_opCone Metric.isOpen_ball, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, hWs2_ov,
     h4c2_isOpen_opCone hBs1o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, hWs1_ov,
     fun pt hpt => ⟨hpt.1.2.2.2, hpt.2⟩⟩
  have hOv1_bwd : OpModOvPair O1 0 i2 i1 W_s1 W_s2 :=
    ⟨h4c2_isOpen_opCone hBs1o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, hWs1_ov,
     h4c2_isOpen_opCone Metric.isOpen_ball, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, hWs2_ov,
     fun pt hpt => by
       have hok := hBs2_ok hpt.1
       have hinv_s := h4c2_p1p1H3_inv σ2 σ1 ![pt.1.1, pt.1.2] hok.2.1 hok.2.2.1
       have h1 : (σ1.1 ≠ σ2.1 → (p1p1H3 σ2 σ1 ![pt.1.1, pt.1.2]) 0 ≠ 0) ∧
           (σ1.2 ≠ σ2.2 → (p1p1H3 σ2 σ1 ![pt.1.1, pt.1.2]) 1 ≠ 0) :=
         ⟨fun hne => by
           have hne' : σ2.1 ≠ σ1.1 := Ne.symm hne
           simpa [p1p1H3, p1p1Coord, p1FactorCoord, hne'] using inv_ne_zero (hok.2.1 hne'),
          fun hne => by
           have hne' : σ2.2 ≠ σ1.2 := Ne.symm hne
           simpa [p1p1H3, p1p1Coord, p1FactorCoord, hne'] using inv_ne_zero (hok.2.2.1 hne')⟩
       refine ⟨?_, hpt.2⟩
       change p1p1H3 σ2 σ1 ![pt.1.1, pt.1.2] ∈ B_s1
       exact ⟨hok.2.2.2.1, h1.1, h1.2, by rw [hinv_s]; exact hpt.1⟩⟩
  have hWt_ov : W_t ⊆ opModDomOv O2 x2 j1 j2 := fun pt hpt => by
    have hd1 := hWt1_sub ⟨hpt.1.1.1.1, hpt.2⟩
    have hd2 := hWt2_sub (show (p1p1Coord τ1 τ2 pt.1, pt.2) ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V_t2 ∧ p.2 ≠ 0} from
      ⟨hpt.1.2.1, hpt.2⟩)
    have hsame_t := hSky2.1 τ1.1 τ1.2 pt.1 τ2.1 τ2.2 (p1p1Coord τ1 τ2 pt.1)
      (h4c2_p1p1Same_p1p1Coord hpt.1.1.2.1 hpt.1.1.2.2)
    have hIn2 : AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 pt.1) j2 :=
      (h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hsame_t) hd2.1.2.1).1
    exact ⟨hd1.1.1, hpt.1.1.2.1, hpt.1.1.2.2, hd1.1.2.1, hIn2,
      hSky2_OOp τ1.1 τ1.2 pt.1 pt.2 hpt.2 j1 j2 hd1.1.2.1 hIn2, hd2.1.1⟩
  have hWt2_ov : W_t2 ⊆ opModDomOv O2 x2 j2 j1 := fun pt hpt => by
    have hq_s2 : χ2 ![pt.1.1, pt.1.2] ∈ B_s2 := hpt.1.2
    have hok := hBs2_ok hq_s2
    have hinv2 : χInv2 (χ2 ![pt.1.1, pt.1.2]) = ![pt.1.1, pt.1.2] := (hχ2_p _ hpt.1.1).2.1
    have hne1 : τ2.1 ≠ τ1.1 → pt.1.1 ≠ 0 := by simpa [hinv2] using hok.2.2.2.2.1
    have hne2 : τ2.2 ≠ τ1.2 → pt.1.2 ≠ 0 := by simpa [hinv2] using hok.2.2.2.2.2.1
    have hq1_V1 : p1p1H3 τ2 τ1 ![pt.1.1, pt.1.2] ∈ V_t1 := by simpa [hinv2] using hok.2.2.2.2.2.2.1.1
    have hd2 := hWt2_sub ⟨hpt.1.1, hpt.2⟩
    have hd1 := hWt1_sub (show (p1p1Coord τ2 τ1 pt.1, pt.2) ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V_t1 ∧ p.2 ≠ 0} from
      ⟨hq1_V1, hpt.2⟩)
    have hsame_t := hSky2.1 τ2.1 τ2.2 pt.1 τ1.1 τ1.2 (p1p1Coord τ2 τ1 pt.1)
      (h4c2_p1p1Same_p1p1Coord hne1 hne2)
    have hIn1 : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 pt.1) j1 :=
      (h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hsame_t) hd1.1.2.1).1
    exact ⟨hd2.1.1, hne1, hne2, hd2.1.2.1, hIn1,
      hSky2_OOp τ2.1 τ2.2 pt.1 pt.2 hpt.2 j2 j1 hd2.1.2.1 hIn1, hd1.1.1⟩
  have hOv2_fwd : OpModOvPair O2 x2 j1 j2 W_t2 W_t :=
    ⟨h4c2_isOpen_opCone hBt2o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, hWt2_ov,
     h4c2_isOpen_opCone hBto, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, hWt_ov,
     fun pt hpt => ⟨by change p1p1H3 τ1 τ2 ![pt.1.1, pt.1.2] ∈ B_t2; exact ⟨hpt.1.2.1, hpt.1.2.2⟩, hpt.2⟩⟩
  -- Phase-space lifts for U_s2_tube, U_s1_ov, U_t2_ov, U_t_ov
  let U_s2_tube : Set F1PhasePt := {z ∈ U_st_s | phiInv_s z ∈ h3Tube B_s2 rZ_s rTh_s}
  have hUs2t_o : IsOpen U_s2_tube :=
    hphiInvs_an.continuousOn.isOpen_inter_preimage hUss_o (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s rTh_s)
  have hUs2t_c : f1IsConic U_s2_tube := fun z hz c hc =>
    ⟨hUss_c z hz.1 c hc, by
      rw [hphiInvs_hom z hz.1 c hc]; exact h4c2_isConic_h3Tube B_s2 rZ_s rTh_s _ hz.2 c hc⟩
  have hLs2_tube : OpModDomLiftsInto O1 0 i2 U_s2_tube W_s2 :=
    ⟨hUs2t_o, hUs2t_c, Set.inter_subset_left.trans hUss_sub, h4c2_isOpen_opCone Metric.isOpen_ball,
     fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
     fun p hp => (hWs2_sub ⟨(hBs2_ok hp.1).1.1, hp.2⟩).1.1,
     fun p hp => by
       have hT : (![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) ∈ h3Tube B_s2 rZ_s rTh_s :=
         ⟨one_ne_zero, hp.1, by simp [hrZ_s], by simp [hrTh_s], by simp [hrTh_s]⟩
       have hT1 : ((![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V_st_s rZ_s rTh_s :=
         ⟨one_ne_zero, (hBs2_ok hp.1).1.2, by simp [hrZ_s], by simp [hrTh_s], by simp [hrTh_s]⟩
       obtain ⟨t1, ht1, hp1⟩ := hphis_lam ((![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt)
         ⟨hT1, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
       have hm : phi_s (![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) ∈ U_s2_tube :=
         ⟨hphis_maps hT1, by rw [hphis_l _ hT1]; exact hT⟩
       have hp1' : phi_s (![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) =
           f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 p.1) i2) t1 := hp1
       rw [hp1'] at hm
       have hm2 := hUs2t_c _ hm (p.2 * t1⁻¹) (mul_ne_zero hp.2 (inv_ne_zero ht1))
       rw [h4c2_f1ContactToPhase_smul, mul_assoc, inv_mul_cancel₀ ht1, mul_one] at hm2
       exact ⟨(hWs2_sub ⟨(hBs2_ok hp.1).1.1, hp.2⟩).1.2.1, hm2⟩⟩
  let U_s1_ov : Set F1PhasePt := {z ∈ O1.OOp i1 i2 | f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2) z ∈ U_s2_tube}
  have hUs1_o : IsOpen U_s1_ov := hcs1_cont.isOpen_inter_preimage (hOOp1 i1 i2).1 hUs2t_o
  have hUs1_c : f1IsConic U_s1_ov := fun z hz c hc =>
    ⟨(hOOp1 i1 i2).2.1 z hz.1 c hc, by
      rw [h4c2_f1ContactSymplect_smul _ _ z hc]; exact hUs2t_c _ hz.2 c hc⟩
  let U_t2_ov : Set F1PhasePt := {z ∈ opCompDgood O1 O2 h i2 j2 | opCompPhaseMap O1 h i2 j2 z ∈ U_s2_tube}
  have hUt2_o : IsOpen U_t2_ov := hgood2.2.2.1.isOpen_inter_preimage hgood2.1 hUs2t_o
  have hUt2_c : f1IsConic U_t2_ov := fun z hz c hc =>
    ⟨hgood2.2.1 z hz.1 c hc, by
      rw [hgood2.2.2.2.1 z hz.1 c hc]; exact hUs2t_c _ hz.2 c hc⟩
  let Φ_ov : F1PhasePt → F1PhasePt := fun z => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) z)
  let U_t_ov : Set F1PhasePt := {z ∈ U_ov_open ∩ U_st_t | Φ_ov z ∈ U_s2_tube}
  have hUtov_o : IsOpen U_t_ov :=
    (hgood2.2.2.1.comp (hcs2_cont.mono fun _ hz => hz.1.1.1) fun _ hz => hz.1.2.1).isOpen_inter_preimage
      (hUov_o.inter hUst_o) hUs2t_o
  have hUtov_c : f1IsConic U_t_ov := fun z hz c hc =>
    ⟨⟨hUov_c z hz.1.1 c hc, hUst_c z hz.1.2 c hc⟩, by
      dsimp only [Φ_ov]
      rw [h4c2_f1ContactSymplect_smul _ _ z hc, hgood2.2.2.2.1 _ hz.1.1.2.1 c hc]; exact hUs2t_c _ hz.2 c hc⟩
  have hLs1_ov : OpModDomLiftsInto O1 0 i1 U_s1_ov W_s1 := by
    refine ⟨hUs1_o, hUs1_c, Set.inter_subset_left.trans (hOOp1 i1 i2).2.2.1, h4c2_isOpen_opCone hBs1o,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
      fun p hp => (hWs1_ov hp).1, fun p hp => ?_⟩
    have hov := hWs1_ov hp
    refine ⟨hov.2.2.2.1, hov.2.2.2.2.2.1, ?_⟩
    have hsame_s := hSky1.1 σ1.1 σ1.2 p.1 σ2.1 σ2.2 (p1p1Coord σ1 σ2 p.1)
      (h4c2_p1p1Same_p1p1Coord hp.1.2.1 hp.1.2.2.1)
    have hcoord := h4c2_atlasCoord_trans hAt1 hov.2.2.2.1 hov.2.2.2.2.1 hsame_s
    have hcoord2 : O1.phiY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p.1) i1) =
        atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 (p1p1Coord σ1 σ2 p.1)) i2 := hcoord.2
    have hcy1_ne : O1.cY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p.1) i1) ≠ 0 := fun h0 => by
      have hm := hCon1.1.2.2 i1 i2 i1 _ hcoord.1 (hAt1.2.2.2.2.1 i1 i2 hcoord.1)
      rw [hCon1.1.2.1 i1 _ ((hAt1.2.1 i1 i2).2 hcoord.1), h0, mul_zero] at hm; exact one_ne_zero hm.symm
    have h20 : (f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p.1) i1) p.2).2 0 = p.2 := by
      simp [f1ContactToPhase]
    dsimp only [f1ContactSymplect]
    rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hcoord2, h20]
    exact (hLs2_tube.2.2.2.2.2.2 (p1p1Coord σ1 σ2 p.1,
      (O1.cY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 p.1) i1))⁻¹ * p.2)
      ⟨hp.1.2.2.2, mul_ne_zero (inv_ne_zero hcy1_ne) hp.2⟩).2
  have hLt2_ov : OpModDomLiftsInto O2 x2 j2 U_t2_ov W_t2 := by
    refine ⟨hUt2_o, hUt2_c, fun _ hz => hz.1.1.1, h4c2_isOpen_opCone hBt2o,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
      fun p hp => (hWt2_sub ⟨hp.1.1, hp.2⟩).1.1, fun p hp => ?_⟩
    have hd := hWt2_sub ⟨hp.1.1, hp.2⟩
    have hχp := hχ2_p ![p.1.1, p.1.2] hp.1.1
    have hws := hWs2_sub (show ((χ2 ![p.1.1, p.1.2] 0, χ2 ![p.1.1, p.1.2] 1), p.2) ∈
        {q | (![q.1.1, q.1.2] : H3ModQ) ∈ V_s2 ∧ q.2 ≠ 0} from
      ⟨by change ![χ2 ![p.1.1, p.1.2] 0, χ2 ![p.1.1, p.1.2] 1] ∈ V_s2; rw [h4c2_vec2_eta]; exact hχp.1, hp.2⟩)
    have hy2_V : atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 p.1) j2 ∈ h.Vtgt j2 := by
      have hh := hd.1.2.2.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ hp.2] at hh
    have hci := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hd.1.2.1 hy2_V hws.1.2.1 ((hbij _ _).mp hχp.2.2)
    have hcf := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hws.1.2.1 hws.1.2.2.1 hd.1.2.1 hχp.2.2
    have hune := (hunit_c i2 _ j2 hws.1.2.2.1 hcf.1).1
    refine ⟨hd.1.2.1, ⟨⟨hd.1.2.2.1, hd.1.2.2.2.1, hd.1.2.2.2.2.1, hd.1.2.2.2.2.2⟩,
      by rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hci.2]; exact hws.1.2.2.1⟩, ?_⟩
    dsimp only [x2, opCompPhaseMap]
    rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hci.2]
    exact (hLs2_tube.2.2.2.2.2.2 ((χ2 ![p.1.1, p.1.2] 0, χ2 ![p.1.1, p.1.2] 1),
      h.unit i2 j2 (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 (χ2 ![p.1.1, p.1.2] 0, χ2 ![p.1.1, p.1.2] 1)) i2) * p.2)
      ⟨by change ![χ2 ![p.1.1, p.1.2] 0, χ2 ![p.1.1, p.1.2] 1] ∈ B_s2; rw [h4c2_vec2_eta]; exact hp.1.2,
       mul_ne_zero hune hp.2⟩).2
  have hLt_ov : OpModDomLiftsInto O2 x2 j1 U_t_ov W_t := by
    refine ⟨hUtov_o, hUtov_c, fun _ hz => hUst_sub hz.1.2, h4c2_isOpen_opCone hBto,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
      fun p hp => (hWt_ov hp).1, fun p hp => ?_⟩
    have hov := hWt_ov hp
    have hd1 := hWt1_sub ⟨hp.1.1.1.1, hp.2⟩
    have hχ1p := hχ1_p ![p.1.1, p.1.2] hp.1.1.1.1
    have hws1 := hWs1_sub (show ((χ1 ![p.1.1, p.1.2] 0, χ1 ![p.1.1, p.1.2] 1), p.2) ∈
        {q | (![q.1.1, q.1.2] : H3ModQ) ∈ V_s1 ∧ q.2 ≠ 0} from
      ⟨by change ![χ1 ![p.1.1, p.1.2] 0, χ1 ![p.1.1, p.1.2] 1] ∈ V_s1; rw [h4c2_vec2_eta]; exact hχ1p.1, hp.2⟩)
    have hy1'_V : atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1 ∈ h.Vtgt j1 := by
      have hh := hd1.1.2.2.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ hp.2] at hh
    have hci1 := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hd1.1.2.1 hy1'_V hws1.1.2.1 ((hbij _ _).mp hχ1p.2.2)
    have hcf1 := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hws1.1.2.1 hws1.1.2.2.1 hd1.1.2.1 hχ1p.2.2
    have hune1 := (hunit_c i1 _ j1 hws1.1.2.2.1 hcf1.1).1
    have hT2 : ((![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V_st_t rZ_t rTh_t :=
      ⟨one_ne_zero, hp.1.1.1.2, by simp [hrZ_t], by simp [hrTh_t], by simp [hrTh_t]⟩
    obtain ⟨t2, ht2, hp2⟩ := hphit_lam ((![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt)
      ⟨hT2, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hp2' : phi_t (![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) t2 := hp2
    have hmem_Ust : f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2 ∈ U_st_t := by
      have h1 := hUst_c _ (hp2' ▸ hphit_maps hT2) (p.2 * t2⁻¹) (mul_ne_zero hp.2 (inv_ne_zero ht2))
      rwa [h4c2_f1ContactToPhase_smul, mul_assoc, inv_mul_cancel₀ ht2, mul_one] at h1
    have hsame_t := hSky2.1 τ1.1 τ1.2 p.1 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)
      (h4c2_p1p1Same_p1p1Coord hp.1.1.2.1 hp.1.1.2.2)
    have hcoord_t := h4c2_atlasCoord_trans hAt2 hov.2.2.2.1 hov.2.2.2.2.1 hsame_t
    have hcoord_t2 : O2.phiY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) =
        atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)) j2 := hcoord_t.2
    have hcy2_ne : O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) ≠ 0 := fun h0 => by
      have hm := hCon2.1.2.2 j1 j2 j1 _ hcoord_t.1 (hAt2.2.2.2.2.1 j1 j2 hcoord_t.1)
      rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hcoord_t.1), h0, mul_zero] at hm; exact one_ne_zero hm.symm
    have hcs_lift := (hLt2_ov.2.2.2.2.2.2 (p1p1Coord τ1 τ2 p.1,
      (O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1))⁻¹ * p.2)
      ⟨by change p1p1H3 τ1 τ2 ![p.1.1, p.1.2] ∈ B_t2; exact ⟨hp.1.2.1, hp.1.2.2⟩,
       mul_ne_zero (inv_ne_zero hcy2_ne) hp.2⟩).2
    have hcs_eq : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
        (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)) j2)
          ((O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1))⁻¹ * p.2) := by
      have h20 : (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2).2 0 = p.2 := by
        simp [f1ContactToPhase]
      dsimp only [f1ContactSymplect]
      rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hcoord_t2, h20]
    have hop1_OOp : opCompPhaseMap O1 h i1 j1 (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2) ∈
        O1.OOp i1 i2 := by
      dsimp only [x2, opCompPhaseMap]
      rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hci1.2]
      have h1 := hBt_to_Bs1 ![p.1.1, p.1.2] hp.1
      exact (hWs1_ov (show ((χ1 ![p.1.1, p.1.2] 0, χ1 ![p.1.1, p.1.2] 1),
        h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 (χ1 ![p.1.1, p.1.2] 0, χ1 ![p.1.1, p.1.2] 1)) i1) * p.2) ∈ W_s1 from
        ⟨by change ![χ1 ![p.1.1, p.1.2] 0, χ1 ![p.1.1, p.1.2] 1] ∈ B_s1; rw [h4c2_vec2_eta]; exact h1.1,
         mul_ne_zero hune1 hp.2⟩)).2.2.2.2.2.1
    refine ⟨hd1.1.2.1, ⟨⟨⟨hov.2.2.2.2.2.1, ⟨hd1.1.2.2.1, hd1.1.2.2.2.1, hd1.1.2.2.2.2.1, hd1.1.2.2.2.2.2⟩,
      by rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hci1.2]; exact hws1.1.2.2.1⟩,
      by rw [hcs_eq]; exact hcs_lift.1, hop1_OOp⟩, hmem_Ust⟩, ?_⟩
    dsimp only [Φ_ov]
    rw [hcs_eq]; exact hcs_lift.2
  -- Define M1, M2, M1Inv, G1, G2, G1Inv, ψ_std
  let M1 : OpModSec → OpModSec := fun v => F1 (O1.tauMod 0 i1 i2 v)
  let M2 : OpModSec → OpModSec := fun v => O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (F2 v))
  obtain ⟨tau1Inv, htau1Inv⟩ := hStd1_tauInv i1 i2
  let M1Inv : OpModSec → OpModSec := fun w => tau1Inv (F1Inv w)
  let G1 : OpModSec → OpModSec := fun v => iso_t (M1 (isoInv_s v))
  let G2 : OpModSec → OpModSec := fun v => iso_t (M2 (isoInv_s v))
  let G1Inv : OpModSec → OpModSec := fun w => iso_s (M1Inv (isoInv_t w))
  let ψ_std : F1ZSym → F1ZSym := fun P => st_t (kOp i1 j1 (O1.phiOp i1 i2 (stInv_s P)))
  have hi_s := hiso_s B_s2 Metric.isOpen_ball (fun _ hq => (hBs2_ok hq).1.2)
  have hi_t := hiso_t B_t hBto (fun _ hq => hq.1.1.2)
  have hF1_B := hF1_p B_s1 B_t hBs1o (fun _ h => h.1) hBto (fun _ h => h.1.1.1) (fun _ h => (hBt_to_Bs1 _ h).1)
  have hF1I_B := hF1Inv_p B_s1 B_t hBs1o (fun _ h => h.1) hBto (fun _ h => h.1.1.1) hBs1_to_Bt
  have hInv1_B := hInv1_p B_s1 B_t hBs1o (fun _ h => h.1) hBto (fun _ h => h.1.1.1) (fun _ h => (hBt_to_Bs1 _ h).1) hBs1_to_Bt
  have hF2_B := hF2_p B_s2 B_t2 Metric.isOpen_ball (fun _ h => (hBs2_ok h).1.1) hBt2o (fun _ h => h.1) (fun _ h => h.2)
  have htau1_B := hStd1_tau i1 i2 W_s2 W_s1 hOv1_fwd
  have htau1I_B := htau1Inv W_s2 W_s1 hOv1_fwd hOv1_bwd
  have htau2_B := hStd2_tau j1 j2 W_t2 W_t hOv2_fwd
  have hT_an : f1ZIsAnalytic 0 U_t_ov (TOp i1 i2 j1 j2) :=
    h4c2_f1ZIsAnalytic_mono hUtov_o hUtov_c (fun _ hz => hUov_sub_Dov hz.1.1) hTOp12.1
  have hTa_an : f1ZIsAnalytic 0 U_t_ov (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) :=
    h4c2_f1ZAdjoint_analytic hF1 hT_an
  have hUtov_to_Us1 : Set.MapsTo (opCompPhaseMap O1 h i1 j1) U_t_ov U_s1_ov := fun z hz =>
    ⟨hz.1.1.2.2, by rw [hUov_comm z hz.1.1]; exact hz.2⟩
  have hUtov_to_Ut2 : Set.MapsTo (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) U_t_ov U_t2_ov := fun z hz =>
    ⟨hz.1.1.2.1, hz.2⟩
  -- Basic linearity/analyticity of M1, M2, M1Inv and semilinearity of M1, M2
  have hM1_an : ∀ d v, opModIsAnalytic d W_s2 v → opModIsAnalytic d W_t (M1 v) :=
    fun d v hv => hF1_B.2.2.2.1 d _ (htau1_B.2.2.2 d v hv)
  have hM2_an : ∀ d v, opModIsAnalytic d W_s2 v → opModIsAnalytic d W_t (M2 v) := fun d v hv => by
    have h1 := hStd2_an j1 U_t_ov W_t 0 d (TOp i1 i2 j1 j2) _ hLt_ov hT_an (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d v hv))
    rwa [zero_add] at h1
  have hM1_semi : ∀ m d P v, f1ZIsAnalytic m U_s2_tube P → opModIsAnalytic d W_s2 v →
      opModEqOn W_t (M1 (O1.modAct 0 i2 P v)) (O2.modAct x2 j1 (kOp i1 j1 (O1.phiOp i1 i2 P)) (M1 v)) := by
    intro m d P v hP hv
    have hphiP_an : f1ZIsAnalytic m U_s1_ov (O1.phiOp i1 i2 P) :=
      ((hphiOp1 i1 i2 U_s2_tube U_s1_ov hUs2t_o hUs2t_c (Set.inter_subset_left.trans hUss_sub)
        hUs1_o hUs1_c Set.inter_subset_left (fun _ hz => hz.2)).2.2.2.2.1 m P hP).1
    have h1 := hStd1_tauSemi i1 i2 U_s2_tube U_s1_ov W_s2 W_s1 hOv1_fwd hLs2_tube hLs1_ov
      Set.inter_subset_left (fun _ hz => hz.2) m d P v hP hv
    have h2 := hF1_B.1 (m + d) _ _ (htau1_B.2.2.2 (m + d) _ (hStd1_an i2 U_s2_tube W_s2 m d P v hLs2_tube hP hv))
      (hStd1_an i1 U_s1_ov W_s1 m d _ _ hLs1_ov hphiP_an (htau1_B.2.2.2 d v hv)) h1
    have h3 := hF1_B.2.2.2.2 U_s1_ov U_t_ov hLs1_ov hLt_ov (fun _ hz => hz.1.1.1.2.1) hUtov_to_Us1
      m d (O1.phiOp i1 i2 P) (O1.tauMod 0 i1 i2 v) hphiP_an (htau1_B.2.2.2 d v hv)
    exact h4c2_opModEqOn_trans h2 h3
  have hM2_semi : ∀ m d P v, f1ZIsAnalytic m U_s2_tube P → opModIsAnalytic d W_s2 v →
      opModEqOn W_t (M2 (O1.modAct 0 i2 P v)) (O2.modAct x2 j1 (kOp i1 j1 (O1.phiOp i1 i2 P)) (M2 v)) := by
    intro m d P v hP hv
    have hk2P_an : f1ZIsAnalytic m U_t2_ov (kOp i2 j2 P) :=
      ((hkOp2 U_s2_tube U_t2_ov hUs2t_o hUs2t_c (Set.inter_subset_left.trans hUss_sub)
        hUt2_o hUt2_c (fun _ hz => hz.1.1) (fun _ hz => hz.2)).2.2.2.2.1 m P hP).1
    have hphi2kP_an : f1ZIsAnalytic m U_t_ov (O2.phiOp j1 j2 (kOp i2 j2 P)) :=
      ((hphiOp2 j1 j2 U_t2_ov U_t_ov hUt2_o hUt2_c (fun _ hz => hz.1.1.1)
        hUtov_o hUtov_c (fun _ hz => hz.1.1.1.1) hUtov_to_Ut2).2.2.2.2.1 m _ hk2P_an).1
    have hF2v_an := hF2_B.2.2.2.1 d v hv
    have hτ2F2v_an := htau2_B.2.2.2 d _ hF2v_an
    have h1 := hF2_B.2.2.2.2 U_s2_tube U_t2_ov hLs2_tube hLt2_ov (fun _ hz => hz.1.1) (fun _ hz => hz.2) m d P v hP hv
    have h2 := htau2_B.1 (m + d) _ _ (hF2_B.2.2.2.1 (m + d) _ (hStd1_an i2 U_s2_tube W_s2 m d P v hLs2_tube hP hv))
      (hStd2_an j2 U_t2_ov W_t2 m d _ _ hLt2_ov hk2P_an hF2v_an) h1
    have h3 := hStd2_tauSemi j1 j2 U_t2_ov U_t_ov W_t2 W_t hOv2_fwd hLt2_ov hLt_ov
      (fun _ hz => hz.1.1.1.1) hUtov_to_Ut2 m d (kOp i2 j2 P) (F2 v) hk2P_an hF2v_an
    have hstep1 := hStd2_congr j1 U_t_ov W_t 0 (m + d) _ _ _ _ hLt_ov hT_an hT_an
      (htau2_B.2.2.2 (m + d) _ (hF2_B.2.2.2.1 (m + d) _ (hStd1_an i2 U_s2_tube W_s2 m d P v hLs2_tube hP hv)))
      (hStd2_an j1 U_t_ov W_t m d _ _ hLt_ov hphi2kP_an hτ2F2v_an)
      (h4c2_f1ZEqOn_refl _ _) (h4c2_opModEqOn_trans h2 h3)
    have hstep2 := h4c2_opModEqOn_symm (hStd2_mul j1 U_t_ov W_t 0 m d (TOp i1 i2 j1 j2)
      (O2.phiOp j1 j2 (kOp i2 j2 P)) (O2.tauMod x2 j1 j2 (F2 v)) hLt_ov hT_an hphi2kP_an hτ2F2v_an)
    have hTphi_an : f1ZIsAnalytic m U_t_ov (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P))) := by
      have h := h4c2_f1ZProd_analytic hF1 hT_an hphi2kP_an
      rwa [zero_add] at h
    have hAd_an : f1ZIsAnalytic m U_t_ov
        (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P))) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) := by
      have h := h4c2_f1ZProd_analytic hF1 hTphi_an hTa_an
      rwa [add_zero] at h
    have hkphi_eq := hTOp12.2.2.2.2 U_s2_tube U_t_ov hUs2t_o hUs2t_c (Set.inter_subset_left.trans hUss_sub)
      hUtov_o hUtov_c (fun _ hz => hUov_sub_Dov hz.1.1) (fun _ hz => hz.2) m P hP
    have hkphi_an : f1ZIsAnalytic m U_t_ov (kOp i1 j1 (O1.phiOp i1 i2 P)) :=
      h4c2_f1ZIsAnalytic_congr hAd_an (h4c2_f1ZEqOn_symm hkphi_eq)
    have hstep3 : opModEqOn W_t
        (O2.modAct x2 j1 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P))) (O2.tauMod x2 j1 j2 (F2 v)))
        (O2.modAct x2 j1 (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P)))
          (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) (M2 v)) := by
      have ha1 := h4c2_opModEqOn_symm (hStd2_mul j1 U_t_ov W_t m 0 d
        (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P))) (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (M2 v)
        hLt_ov hTphi_an hTa_an (hM2_an d v hv))
      have ha2 : opModEqOn W_t (O2.modAct x2 j1 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (M2 v)) (O2.tauMod x2 j1 j2 (F2 v)) :=
        h4c2_opModEqOn_trans
          (h4c2_opModEqOn_symm (hStd2_mul j1 U_t_ov W_t 0 0 d (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2) _
            hLt_ov hTa_an hT_an hτ2F2v_an))
          (h4c2_opModEqOn_trans
            (hStd2_congr j1 U_t_ov W_t 0 d _ _ _ _ hLt_ov
              (h4c2_f1ZProd_analytic hF1 hTa_an hT_an)
              (h4c2_f1ZOne_analytic hUtov_o hUtov_c) hτ2F2v_an hτ2F2v_an
              (h4c2_f1ZEqOn_mono (fun _ hz => hUov_sub_Dov hz.1.1) hTOp12.2.2.1) (h4c2_opModEqOn_refl _ _))
            (hStd2_one j1 U_t_ov W_t d _ hLt_ov hτ2F2v_an))
      have ha3 := hStd2_congr j1 U_t_ov W_t m d _ _ _ _ hLt_ov hTphi_an hTphi_an hτ2F2v_an
        (by have h := hStd2_an j1 U_t_ov W_t 0 d _ _ hLt_ov hTa_an (hM2_an d v hv); rwa [zero_add] at h)
        (h4c2_f1ZEqOn_refl _ _) (h4c2_opModEqOn_symm ha2)
      exact h4c2_opModEqOn_trans ha3 ha1
    have hstep4 := hStd2_congr j1 U_t_ov W_t m d _ _ _ _ hLt_ov hAd_an hkphi_an (hM2_an d v hv) (hM2_an d v hv)
      (h4c2_f1ZEqOn_symm hkphi_eq) (h4c2_opModEqOn_refl _ _)
    exact h4c2_opModEqOn_trans hstep1 (h4c2_opModEqOn_trans hstep2 (h4c2_opModEqOn_trans hstep3 hstep4))
  -- Build h4IsOpModSemiOn for G1 and G2 over h3Tube B_s2 rZ_s rTh_s
  have hphi_Us2 : Set.MapsTo phi_s (h3Tube B_s2 rZ_s rTh_s) U_s2_tube := fun z hz =>
    ⟨hphis_maps ⟨hz.1, (hBs2_ok hz.2.1).1.2, hz.2.2⟩,
     by rw [hphis_l z ⟨hz.1, (hBs2_ok hz.2.1).1.2, hz.2.2⟩]; exact hz⟩
  have hG_of_M : ∀ (M : OpModSec → OpModSec),
      (∀ d m1 m2, opModIsAnalytic d W_s2 m1 → opModIsAnalytic d W_s2 m2 →
        opModEqOn W_s2 m1 m2 → opModEqOn W_t (M m1) (M m2)) →
      (∀ d m1 m2, opModIsAnalytic d W_s2 m1 → opModIsAnalytic d W_s2 m2 →
        opModEqOn W_t (M (opModAdd m1 m2)) (opModAdd (M m1) (M m2))) →
      (∀ d (c : ℂ) v, opModIsAnalytic d W_s2 v →
        opModEqOn W_t (M (opModSmul c v)) (opModSmul c (M v))) →
      (∀ d v, opModIsAnalytic d W_s2 v → opModIsAnalytic d W_t (M v)) →
      (∀ m d P v, f1ZIsAnalytic m U_s2_tube P → opModIsAnalytic d W_s2 v →
        opModEqOn W_t (M (O1.modAct 0 i2 P v)) (O2.modAct x2 j1 (kOp i1 j1 (O1.phiOp i1 i2 P)) (M v))) →
      h4IsOpModSemiOn (h3Tube B_s2 rZ_s rTh_s) W_s2 W_t h4GermStdModAct h4GermStdModAct ψ_std
        (fun v => iso_t (M (isoInv_s v))) := fun M hMc hMa hMs hMan hMsem =>
    hOverlap.2 i1 i2 j1 hStd1' hStd2' (hOOp1 i1 i2).2.2.1 (hphiOp1 i1 i2) hkOp1
      Metric.isOpen_ball (fun _ h => (hBs2_ok h).1.2) hBto (fun _ h => h.1.1.2) hrZ_s hrTh_s hrZ_t hrTh_t
      hUss_sub hUs2t_o hUs2t_c Set.inter_subset_left (fun _ hz => hz.2)
      hUs1_o hUs1_c Set.inter_subset_left (fun _ hz => hz.2)
      hUtov_o hUtov_c (fun _ hz => hz.1.1.1.2.1) (fun _ hz => hz.1.2) hUtov_to_Us1
      hphi_Us2 hphit_an hphit_hom hphit_lam hstInvs_sl hsts_inv_r hstt_sl hiso_s hiso_t
      hLs2_tube hLt_ov M hMc hMa hMs hMan hMsem
  have hG1_semi := hG_of_M M1
    (fun d m1 m2 h1 h2 heq => hF1_B.1 d _ _ (htau1_B.2.2.2 d m1 h1) (htau1_B.2.2.2 d m2 h2) (htau1_B.1 d m1 m2 h1 h2 heq))
    (fun d m1 m2 h1 h2 => h4c2_opModEqOn_trans
      (hF1_B.1 d _ _ (htau1_B.2.2.2 d _ (h4c2_opModIsAnalytic_add h1 h2))
        (h4c2_opModIsAnalytic_add (htau1_B.2.2.2 d m1 h1) (htau1_B.2.2.2 d m2 h2)) (htau1_B.2.1 d m1 m2 h1 h2))
      (hF1_B.2.1 d _ _ (htau1_B.2.2.2 d m1 h1) (htau1_B.2.2.2 d m2 h2)))
    (fun d c v hv => h4c2_opModEqOn_trans
      (hF1_B.1 d _ _ (htau1_B.2.2.2 d _ (h4c2_opModIsAnalytic_smul c hv))
        (h4c2_opModIsAnalytic_smul c (htau1_B.2.2.2 d v hv)) (htau1_B.2.2.1 d c v hv))
      (hF1_B.2.2.1 d c _ (htau1_B.2.2.2 d v hv)))
    hM1_an hM1_semi
  have hG2_semi := hG_of_M M2
    (fun d m1 m2 h1 h2 heq => hStd2_congr j1 U_t_ov W_t 0 d _ _ _ _ hLt_ov hT_an hT_an
      (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d m1 h1)) (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d m2 h2))
      (h4c2_f1ZEqOn_refl _ _) (htau2_B.1 d _ _ (hF2_B.2.2.2.1 d m1 h1) (hF2_B.2.2.2.1 d m2 h2) (hF2_B.1 d m1 m2 h1 h2 heq)))
    (fun d m1 m2 h1 h2 => h4c2_opModEqOn_trans
      (hStd2_congr j1 U_t_ov W_t 0 d _ _ _ _ hLt_ov hT_an hT_an
        (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2)))
        (h4c2_opModIsAnalytic_add (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d m1 h1)) (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d m2 h2)))
        (h4c2_f1ZEqOn_refl _ _)
        (h4c2_opModEqOn_trans
          (htau2_B.1 d _ _ (hF2_B.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2))
            (h4c2_opModIsAnalytic_add (hF2_B.2.2.2.1 d m1 h1) (hF2_B.2.2.2.1 d m2 h2)) (hF2_B.2.1 d m1 m2 h1 h2))
          (htau2_B.2.1 d _ _ (hF2_B.2.2.2.1 d m1 h1) (hF2_B.2.2.2.1 d m2 h2))))
      (hStd2_addV j1 U_t_ov W_t 0 d _ _ _ hLt_ov hT_an
        (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d m1 h1)) (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d m2 h2))))
    (fun d c v hv => h4c2_opModEqOn_trans
      (hStd2_congr j1 U_t_ov W_t 0 d _ _ _ _ hLt_ov hT_an hT_an
        (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hv)))
        (h4c2_opModIsAnalytic_smul c (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d v hv)))
        (h4c2_f1ZEqOn_refl _ _)
        (h4c2_opModEqOn_trans
          (htau2_B.1 d _ _ (hF2_B.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hv))
            (h4c2_opModIsAnalytic_smul c (hF2_B.2.2.2.1 d v hv)) (hF2_B.2.2.1 d c v hv))
          (htau2_B.2.2.1 d c _ (hF2_B.2.2.2.1 d v hv))))
      (hStd2_smulV j1 U_t_ov W_t 0 d c _ _ hLt_ov hT_an (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d v hv))))
    hM2_an hM2_semi
  -- M1Inv / G1Inv inverse laws
  have hM1I_an : ∀ d w, opModIsAnalytic d W_t w → opModIsAnalytic d W_s2 (M1Inv w) :=
    fun d w hw => htau1I_B.2.2.2.1 d _ (hF1I_B.2.2.2 d w hw)
  have hM1I_c : ∀ d m1 m2, opModIsAnalytic d W_t m1 → opModIsAnalytic d W_t m2 →
      opModEqOn W_t m1 m2 → opModEqOn W_s2 (M1Inv m1) (M1Inv m2) :=
    fun d m1 m2 h1 h2 heq => htau1I_B.1 d _ _ (hF1I_B.2.2.2 d m1 h1) (hF1I_B.2.2.2 d m2 h2) (hF1I_B.1 d m1 m2 h1 h2 heq)
  have hM1I_sm : ∀ d (c : ℂ) w, opModIsAnalytic d W_t w → opModEqOn W_s2 (M1Inv (opModSmul c w)) (opModSmul c (M1Inv w)) :=
    fun d c w hw => h4c2_opModEqOn_trans
      (htau1I_B.1 d _ _ (hF1I_B.2.2.2 d _ (h4c2_opModIsAnalytic_smul c hw))
        (h4c2_opModIsAnalytic_smul c (hF1I_B.2.2.2 d w hw)) (hF1I_B.2.2.1 d c w hw))
      (htau1I_B.2.2.1 d c _ (hF1I_B.2.2.2 d w hw))
  have hM1I_l : ∀ d v, opModIsAnalytic d W_s2 v → opModEqOn W_s2 (M1Inv (M1 v)) v := fun d v hv =>
    h4c2_opModEqOn_trans
      (htau1I_B.1 d _ _ (hF1I_B.2.2.2 d _ (hM1_an d v hv)) (htau1_B.2.2.2 d v hv) (hInv1_B.1 d _ (htau1_B.2.2.2 d v hv)))
      (htau1I_B.2.2.2.2.1 d v hv)
  have hM1I_r : ∀ d w, opModIsAnalytic d W_t w → opModEqOn W_t (M1 (M1Inv w)) w := fun d w hw =>
    h4c2_opModEqOn_trans
      (hF1_B.1 d _ _ (htau1_B.2.2.2 d _ (hM1I_an d w hw)) (hF1I_B.2.2.2 d w hw) (htau1I_B.2.2.2.2.2 d _ (hF1I_B.2.2.2 d w hw)))
      (hInv1_B.2 d w hw)
  have hG1Inv_r : ∀ d w, opModIsAnalytic d W_t w →
      opModIsAnalytic d W_s2 (G1Inv w) ∧ opModEqOn W_t (G1 (G1Inv w)) w := fun d w hw => by
    have h1 := (hi_t.2.2.2.1 d w hw).2
    have h2 := hM1I_an d _ h1
    refine ⟨(hi_s.2.2.2.1 d _ h2).1, ?_⟩
    have hs1 : opModEqOn W_t (M1 (isoInv_s (G1Inv w))) (isoInv_t w) :=
      h4c2_opModEqOn_trans
        (hF1_B.1 d _ _ (htau1_B.2.2.2 d _ (hi_s.2.2.2.1 d _ (hi_s.2.2.2.1 d _ h2).1).2) (htau1_B.2.2.2 d _ h2)
          (htau1_B.1 d _ _ (hi_s.2.2.2.1 d _ (hi_s.2.2.2.1 d _ h2).1).2 h2 (hi_s.2.2.2.2.1 d _ h2).1))
        (hM1I_r d _ h1)
    exact h4c2_opModEqOn_trans
      ((hi_t.1 d _ _ (hM1_an d _ (hi_s.2.2.2.1 d _ (hi_s.2.2.2.1 d _ h2).1).2) h1 hs1).1)
      (hi_t.2.2.2.2.1 d w hw).2
  have hG1Inv_l : ∀ d v, opModIsAnalytic d W_s2 v → opModEqOn W_s2 (G1Inv (G1 v)) v := fun d v hv => by
    have h1 := (hi_s.2.2.2.1 d v hv).2
    have h2 := hM1_an d _ h1
    have hs1 : opModEqOn W_s2 (M1Inv (isoInv_t (G1 v))) (isoInv_s v) :=
      h4c2_opModEqOn_trans (hM1I_c d _ _ (hi_t.2.2.2.1 d _ (hi_t.2.2.2.1 d _ h2).1).2 h2 (hi_t.2.2.2.2.1 d _ h2).1)
        (hM1I_l d _ h1)
    exact h4c2_opModEqOn_trans
      ((hi_s.1 d _ _ (hM1I_an d _ (hi_t.2.2.2.1 d _ (hi_t.2.2.2.1 d _ h2).1).2) h1 hs1).1)
      (hi_s.2.2.2.2.1 d v hv).2
  have hG1Inv_c : ∀ d m1 m2, opModIsAnalytic d W_t m1 → opModIsAnalytic d W_t m2 →
      opModEqOn W_t m1 m2 → opModEqOn W_s2 (G1Inv m1) (G1Inv m2) := fun d m1 m2 h1 h2 heq =>
    (hi_s.1 d _ _ (hM1I_an d _ (hi_t.2.2.2.1 d m1 h1).2) (hM1I_an d _ (hi_t.2.2.2.1 d m2 h2).2)
      (hM1I_c d _ _ (hi_t.2.2.2.1 d m1 h1).2 (hi_t.2.2.2.1 d m2 h2).2 (hi_t.1 d m1 m2 h1 h2 heq).2)).1
  have hG1Inv_sm : ∀ d (c : ℂ) w, opModIsAnalytic d W_t w →
      opModEqOn W_s2 (G1Inv (opModSmul c w)) (opModSmul c (G1Inv w)) := fun d c w hw =>
    h4c2_opModEqOn_trans
      ((hi_s.1 d _ _ (hM1I_an d _ (hi_t.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hw)).2)
        (h4c2_opModIsAnalytic_smul c (hM1I_an d _ (hi_t.2.2.2.1 d w hw).2))
        (h4c2_opModEqOn_trans
          (hM1I_c d _ _ (hi_t.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hw)).2
            (h4c2_opModIsAnalytic_smul c (hi_t.2.2.2.1 d w hw).2) (hi_t.2.2.1 d c w hw).2)
          (hM1I_sm d c _ (hi_t.2.2.2.1 d w hw).2))).1)
      (hi_s.2.2.1 d c _ (hM1I_an d _ (hi_t.2.2.2.1 d w hw).2)).1
  -- Apply End(ℳ_0) = ℂ to get c_inv with M2 = c_inv • M1 (or c12 = c_inv⁻¹ with M1 = c12 • M2!)
  have hG1_ne : ∃ pt0 ∈ W_t, opModPrincipal 0 (G1 opModGen0) pt0.1 pt0.2 ≠ 0 := by
    by_contra hall; push Not at hall
    have hgen0 : opModIsAnalytic 0 W_s2 opModGen0 :=
      h4c2_opModGen0_analytic (h4c2_isOpen_opCone Metric.isOpen_ball)
        fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
    have hinv_m1 := (hG1Inv_r (-1) _ (h4c2_opModIsAnalytic_drop (hG1_semi.2.2.2.1 0 opModGen0 hgen0) hall)).1
    have hu0_mem : (![u0_2 0, u0_2 1] : H3ModQ) ∈ B_s2 := by
      rw [h4c2_vec2_eta]; exact Metric.mem_ball_self hr_s2
    have h0 := hinv_m1.1 0 (by omega) ((u0_2 0, u0_2 1), 1) ⟨hu0_mem, one_ne_zero⟩
    have h1 := hG1Inv_l 0 opModGen0 hgen0 0 ((u0_2 0, u0_2 1), 1) ⟨hu0_mem, one_ne_zero⟩
    rw [h0] at h1; exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [opModGen0] using h1.symm)
  obtain ⟨c_raw, hc_raw⟩ := h4c2_end_mod0_const hC2b1 Metric.isOpen_ball
    (convex_ball u0_2 r_s2).isPreconnected ⟨u0_2, Metric.mem_ball_self hr_s2⟩
    hBto hrZ_s hrTh_s hG1_semi hG2_semi hG1Inv_l hG1Inv_r hG1Inv_c hG1Inv_sm hG1_ne
  -- Unconjugate: M2 v = c_raw • M1 v on W_t
  have hM2_eq_cM1 : ∀ d v, opModIsAnalytic d W_s2 v → opModEqOn W_t (M2 v) (opModSmul c_raw (M1 v)) := by
    intro d v hv
    have hu := (hi_s.2.2.2.1 d v hv).1
    have hsc := hc_raw d (iso_s v) hu
    have h1 : opModEqOn W_t (G2 (iso_s v)) (iso_t (M2 v)) :=
      (hi_t.1 d _ _ (hM2_an d _ (hi_s.2.2.2.1 d _ hu).2) (hM2_an d v hv)
        (hStd2_congr j1 U_t_ov W_t 0 d _ _ _ _ hLt_ov hT_an hT_an
          (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d _ (hi_s.2.2.2.1 d _ hu).2)) (htau2_B.2.2.2 d _ (hF2_B.2.2.2.1 d v hv))
          (h4c2_f1ZEqOn_refl _ _) (htau2_B.1 d _ _ (hF2_B.2.2.2.1 d _ (hi_s.2.2.2.1 d _ hu).2) (hF2_B.2.2.2.1 d v hv)
            (hF2_B.1 d _ _ (hi_s.2.2.2.1 d _ hu).2 hv (hi_s.2.2.2.2.1 d v hv).1)))).1
    have h2 : opModEqOn W_t (G1 (iso_s v)) (iso_t (M1 v)) :=
      (hi_t.1 d _ _ (hM1_an d _ (hi_s.2.2.2.1 d _ hu).2) (hM1_an d v hv)
        (hF1_B.1 d _ _ (htau1_B.2.2.2 d _ (hi_s.2.2.2.1 d _ hu).2) (htau1_B.2.2.2 d v hv)
          (htau1_B.1 d _ _ (hi_s.2.2.2.1 d _ hu).2 hv (hi_s.2.2.2.2.1 d v hv).1))).1
    have h2s : opModEqOn W_t (opModSmul c_raw (G1 (iso_s v))) (opModSmul c_raw (iso_t (M1 v))) :=
      fun k p hp => congrArg (c_raw * ·) (h2 k p hp)
    have h3 : opModEqOn W_t (iso_t (M2 v)) (iso_t (opModSmul c_raw (M1 v))) :=
      h4c2_opModEqOn_trans (h4c2_opModEqOn_symm h1)
        (h4c2_opModEqOn_trans hsc
          (h4c2_opModEqOn_trans h2s
            (h4c2_opModEqOn_symm (hi_t.2.2.1 d c_raw (M1 v) (hM1_an d v hv)).1)))
    exact h4c2_opModEqOn_trans (h4c2_opModEqOn_symm (hi_t.2.2.2.2.1 d _ (hM2_an d v hv)).1)
      (h4c2_opModEqOn_trans
        ((hi_t.1 d _ _ (hi_t.2.2.2.1 d _ (hM2_an d v hv)).1
          (hi_t.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c_raw (hM1_an d v hv))).1 h3).2)
        (hi_t.2.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c_raw (hM1_an d v hv))).1)
  -- Compute principal-symbol relation at every q ∈ B_t to get c_raw ≠ 0 and ratio_1(q) = c_raw⁻¹ * ratio_2(q')
  have hgen0_Ws2 : opModIsAnalytic 0 W_s2 opModGen0 :=
    h4c2_opModGen0_analytic (h4c2_isOpen_opCone Metric.isOpen_ball)
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
  have hprinc_rel : ∀ q ∈ B_t,
      let q1' := (q 0, q 1)
      let q2' := p1p1Coord τ1 τ2 q1'
      let q1 := (χ1 q 0, χ1 q 1)
      let q2 := (χ2 (p1p1H3 τ1 τ2 q) 0, χ2 (p1p1H3 τ1 τ2 q) 1)
      O2.rootTrans j1 j2 x2 τ1.1 τ1.2 q1' * opModPrincipal 0 (F2 opModGen0) q2' 1 =
        c_raw * (O1.rootTrans i1 i2 0 σ1.1 σ1.2 q1 * opModPrincipal 0 (F1 opModGen0) q1' 1) ∧
      opModPrincipal 0 (F1 opModGen0) q1' 1 * (O1.coneFrame 0 * O1.skyFrame 0 i1 q1) *
        h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) / (c_frame * O2.skyFrame x2 j1 q1') * c_raw =
      opModPrincipal 0 (F2 opModGen0) q2' 1 * (O1.coneFrame 0 * O1.skyFrame 0 i2 q2) *
        h.unit i2 j2 (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 q2) i2) / (c_frame * O2.skyFrame x2 j2 q2') := by
    intro q hq q1' q2' q1 q2
    have hq_Wt : (q1', (1 : ℂ)) ∈ W_t :=
      ⟨by change ![q 0, q 1] ∈ B_t; rw [h4c2_vec2_eta]; exact hq, one_ne_zero⟩
    have hq2'_Wt2 : (q2', (1 : ℂ)) ∈ W_t2 :=
      ⟨by change p1p1H3 τ1 τ2 q ∈ B_t2; exact ⟨hq.2.1, hq.2.2⟩, one_ne_zero⟩
    have hq1_Ws1 : (q1, (1 : ℂ)) ∈ W_s1 :=
      ⟨by change ![χ1 q 0, χ1 q 1] ∈ B_s1; rw [h4c2_vec2_eta]; exact (hBt_to_Bs1 q hq).1, one_ne_zero⟩
    have hq2_eq : p1p1Coord σ1 σ2 q1 = q2 := by
      have h := (hBt_to_Bs1 q hq).2
      exact Prod.ext (congrFun h 0) (congrFun h 1)
    have hq2_Ws2 : (q2, (1 : ℂ)) ∈ W_s2 :=
      ⟨by change ![χ2 (p1p1H3 τ1 τ2 q) 0, χ2 (p1p1H3 τ1 τ2 q) 1] ∈ B_s2; rw [h4c2_vec2_eta]; exact hq.2.2, one_ne_zero⟩
    -- 1. Evaluate M2 opModGen0 = c_raw • M1 opModGen0 at (q1', 1)
    have hev := hM2_eq_cM1 0 opModGen0 hgen0_Ws2 0 (q1', 1) hq_Wt
    change opModPrincipal 0 (O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (F2 opModGen0))) q1' 1 =
      c_raw * opModPrincipal 0 (F1 (O1.tauMod 0 i1 i2 opModGen0)) q1' 1 at hev
    -- 2. Simplify LHS via hStd2_unit (TOp has f1FirstUnitClass) + h4c2_semi_principal_mul on O2.tauMod + hStd2_tauPrinc
    have hT_unit_ov : f1FirstUnitClass U_t_ov (TOp i1 i2 j1 j2) :=
      h4c2_f1FirstUnitClass_mono (fun _ hz => hUov_sub_Dov hz.1.1) hTOp12.2.1
    rw [hStd2_unit j1 U_t_ov W_t (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (F2 opModGen0)) hLt_ov hT_an hT_unit_ov
      (htau2_B.2.2.2 0 _ (hF2_B.2.2.2.1 0 opModGen0 hgen0_Ws2)) (q1', 1) hq_Wt] at hev
    have hcy2_ne : O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 q1') j1) ≠ 0 := fun h0 => by
      have hy := (hOOp2 j1 j2).2.2.2 (hWt_ov hq_Wt).2.2.2.2.2.1
      rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] at hy
      have hm := hCon2.1.2.2 j1 j2 j1 _ hy (hAt2.2.2.2.2.1 j1 j2 hy)
      rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hy), h0, mul_zero] at hm; exact one_ne_zero hm.symm
    have hsame_t := hSky2.1 τ1.1 τ1.2 q1' τ2.1 τ2.2 q2' (h4c2_p1p1Same_p1p1Coord hq.1.2.1 hq.1.2.2)
    have hcoord_t := h4c2_atlasCoord_trans hAt2 (hWt_ov hq_Wt).2.2.2.1 (hWt_ov hq_Wt).2.2.2.2.1 hsame_t
    have hcoord_t2 : O2.phiY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 q1') j1) =
        atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 q2') j2 := hcoord_t.2
    have hΦ_tau2 : f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
        (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 q1') j1) 1) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 q2') j2)
          (O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 q1') j1))⁻¹ := by
      have h20 : (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 q1') j1) 1).2 0 = 1 := by
        simp [f1ContactToPhase]
      dsimp only [f1ContactSymplect]
      rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero, hcoord_t2, h20, mul_one]
    have hmul_tau2 := h4c2_semi_principal_mul hC2b1 (fun b => (hUOp2 b).2.2.1) hStd2' hLaw2 hLaw2
      hLt2_ov hLt_ov
      (fun Vs Vt hVso' hVsc' hVs' hVto' hVtc' hVt' hmap' =>
        hphiOp2 j1 j2 Vs Vt hVso' hVsc' (hVs'.trans fun _ hz => hz.1.1.1)
          hVto' hVtc' (hVt'.trans fun _ hz => hz.1.1.1.1) hmap')
      hq2'_Wt2 hq_Wt (inv_ne_zero hcy2_ne) hΦ_tau2
      (fun U1_1 W1_1 hU1s hW1s hq2'_W1 hL1_1 => by
        obtain ⟨hV1o, hW1_eq, _⟩ := h4c2_opMod_conic_eq_cone hL1_1.2.2.2.1 hL1_1.2.2.2.2.1
        let V1_1 : Set H3ModQ := {u | ((u 0, u 1), (1 : ℂ)) ∈ W1_1}
        let V2_1 : Set H3ModQ := {u ∈ B_t | p1p1H3 τ1 τ2 u ∈ V1_1}
        let W2_1 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V2_1 ∧ p.2 ≠ 0}
        let U2_1 : Set F1PhasePt := {z ∈ U_t_ov | f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) z ∈ U1_1}
        have hcont_p1 : ContinuousOn (p1p1H3 τ1 τ2) B_t :=
          fun u hu => (h4c2_p1p1H3_analyticAt τ1 τ2 u hu.1.2.1 hu.1.2.2).continuousAt.continuousWithinAt
        have hV2o : IsOpen V2_1 := hcont_p1.isOpen_inter_preimage hBto hV1o
        have hU2o : IsOpen U2_1 := (hcs2_cont.mono fun _ hz => hz.1.1.1.1).isOpen_inter_preimage hUtov_o hL1_1.1
        have hU2c : f1IsConic U2_1 := fun z hz c hc =>
          ⟨hUtov_c z hz.1 c hc, by
            rw [h4c2_f1ContactSymplect_smul _ _ z hc]; exact hL1_1.2.1 _ hz.2 c hc⟩
        have hL2_1 : OpModDomLiftsInto O2 x2 j1 U2_1 W2_1 := by
          refine ⟨hU2o, hU2c, fun _ hz => hUst_sub hz.1.1.2, h4c2_isOpen_opCone hV2o,
            fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
            fun p hp => (hWt_ov ⟨hp.1.1, hp.2⟩).1, fun p hp => ?_⟩
          have hl := hLt_ov.2.2.2.2.2.2 p ⟨hp.1.1, hp.2⟩
          refine ⟨hl.1, hl.2, ?_⟩
          have hst := hSky2.1 τ1.1 τ1.2 p.1 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)
            (h4c2_p1p1Same_p1p1Coord hp.1.1.1.2.1 hp.1.1.1.2.2)
          have hct := h4c2_atlasCoord_trans hAt2 (hWt_ov ⟨hp.1.1, hp.2⟩).2.2.2.1 (hWt_ov ⟨hp.1.1, hp.2⟩).2.2.2.2.1 hst
          have hct2 : O2.phiY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) =
              atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)) j2 := hct.2
          have hcy_p : O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) ≠ 0 := fun h0 => by
            have hm := hCon2.1.2.2 j1 j2 j1 _ hct.1 (hAt2.2.2.2.2.1 j1 j2 hct.1)
            rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hct.1), h0, mul_zero] at hm; exact one_ne_zero hm.symm
          have h20 : (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2).2 0 = p.2 := by
            simp [f1ContactToPhase]
          change f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
            (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2) ∈ U1_1
          dsimp only [f1ContactSymplect]
          rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hct2, h20]
          have hmem : (p1p1Coord τ1 τ2 p.1,
              (O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1))⁻¹ * p.2) ∈ W1_1 := by
            rw [hW1_eq]
            exact ⟨by simpa [V1_1, p1p1H3] using hp.1.2, mul_ne_zero (inv_ne_zero hcy_p) hp.2⟩
          exact (hL1_1.2.2.2.2.2.2 _ hmem).2
        have hOv2_1 : OpModOvPair O2 x2 j1 j2 W1_1 W2_1 :=
          ⟨hL1_1.2.2.2.1, hL1_1.2.2.2.2.1, hW1s.trans hWt2_ov, h4c2_isOpen_opCone hV2o,
           fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
           fun p hp => hWt_ov ⟨hp.1.1, hp.2⟩,
           fun p hp => by rw [hW1_eq]; exact ⟨by simpa [V1_1, p1p1H3] using hp.1.2, hp.2⟩⟩
        exact ⟨U2_1, W2_1, Set.inter_subset_left, fun p hp => ⟨hp.1.1, hp.2⟩,
          ⟨⟨by change ![q 0, q 1] ∈ B_t; rw [h4c2_vec2_eta]; exact hq,
            by simpa [V1_1, p1p1H3, q1', q2'] using hq2'_W1⟩, one_ne_zero⟩,
          hL2_1, fun _ hz => hz.2,
          fun m1 m2 h1 h2 heq => (hStd2_tau j1 j2 W1_1 W2_1 hOv2_1).1 0 m1 m2 h1 h2 heq,
          fun v hv => (hStd2_tau j1 j2 W1_1 W2_1 hOv2_1).2.2.2 0 v hv,
          fun P v hP hv => hStd2_tauSemi j1 j2 U1_1 U2_1 W1_1 W2_1 hOv2_1 hL1_1 hL2_1
            (fun _ hz => hz.1.1.1.1.1) (fun _ hz => hz.2) 0 0 P v hP hv⟩)
      (F2 opModGen0) (hF2_B.2.2.2.1 0 opModGen0 hgen0_Ws2)
    rw [hmul_tau2, hStd2_tauPrinc j1 j2 q1' 1 (hWt_ov hq_Wt)] at hev
    -- 3. Simplify RHS via h4c2_semi_principal_mul on F1 + hStd1_tauPrinc
    have hχ1p := hχ1_p q hq.1.1.1
    have hws1 := hWs1_sub (show (q1, (1 : ℂ)) ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V_s1 ∧ p.2 ≠ 0} from
      ⟨by change ![χ1 q 0, χ1 q 1] ∈ V_s1; rw [h4c2_vec2_eta]; exact hχ1p.1, one_ne_zero⟩)
    have hd1 := hWt1_sub (show (q1', (1 : ℂ)) ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V_t1 ∧ p.2 ≠ 0} from
      ⟨by change ![q 0, q 1] ∈ V_t1; rw [h4c2_vec2_eta]; exact hq.1.1.1, one_ne_zero⟩)
    have hy1'_V : atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 q1') j1 ∈ h.Vtgt j1 := by
      have hh := hd1.1.2.2.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] at hh
    have hci1 := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hd1.1.2.1 hy1'_V hws1.1.2.1 ((hbij _ _).mp hχ1p.2.2)
    have hcf1 := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hws1.1.2.1 hws1.1.2.2.1 hd1.1.2.1 hχ1p.2.2
    have hune1 := (hunit_c i1 _ j1 hws1.1.2.2.1 hcf1.1).1
    have hΦ_F1 : opCompPhaseMap O1 h i1 j1
        (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 q1') j1) 1) =
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1)
          (h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1)) := by
      dsimp only [x2, opCompPhaseMap]
      rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero, hci1.2]
      change f1ContactToPhase _ (_ * (1 : ℂ)) = _; rw [mul_one]
    have hmul_F1 := h4c2_semi_principal_mul hC2b1 (fun a => (hUOp1 a).2.2.1) hStd1' hLaw1 hLaw2
      hLs1_ov hLt_ov
      (fun Vs Vt hVso' hVsc' hVs' hVto' hVtc' hVt' hmap' =>
        hkOp1 Vs Vt hVso' hVsc' (hVs'.trans (Set.inter_subset_left.trans (hOOp1 i1 i2).2.2.1))
          hVto' hVtc' (hVt'.trans fun _ hz => hz.1.1.1.2.1) hmap')
      hq1_Ws1 hq_Wt hune1 hΦ_F1
      (fun U1_1 W1_1 hU1s hW1s hq1_W1 hL1_1 => by
        obtain ⟨hV1o, hW1_eq, _⟩ := h4c2_opMod_conic_eq_cone hL1_1.2.2.2.1 hL1_1.2.2.2.2.1
        let V1_1 : Set H3ModQ := {u | ((u 0, u 1), (1 : ℂ)) ∈ W1_1}
        let V2_1 : Set H3ModQ := {u ∈ B_t | χ1 u ∈ V1_1}
        let W2_1 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V2_1 ∧ p.2 ≠ 0}
        let U2_1 : Set F1PhasePt := {z ∈ U_t_ov | opCompPhaseMap O1 h i1 j1 z ∈ U1_1}
        have hV1sub : V1_1 ⊆ B_s1 := fun u hu => by
          have h1 := (hW1s hu).1; rwa [h4c2_vec2_eta] at h1
        have hV2o : IsOpen V2_1 := (hχ1_an.continuousOn.mono fun _ hu => hu.1.1.1).isOpen_inter_preimage hBto hV1o
        have hU2o : IsOpen U2_1 := (hgood1.2.2.1.mono fun _ hz => hz.1.1.1.2).isOpen_inter_preimage hUtov_o hL1_1.1
        have hU2c : f1IsConic U2_1 := fun z hz c hc =>
          ⟨hUtov_c z hz.1 c hc, by
            rw [hgood1.2.2.2.1 z hz.1.1.1.1.2 c hc]; exact hL1_1.2.1 _ hz.2 c hc⟩
        have hL2_1 : OpModDomLiftsInto O2 x2 j1 U2_1 W2_1 := by
          refine ⟨hU2o, hU2c, fun _ hz => hUst_sub hz.1.1.2, h4c2_isOpen_opCone hV2o,
            fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
            fun p hp => (hWt_ov ⟨hp.1.1, hp.2⟩).1, fun p hp => ?_⟩
          have hl := hLt_ov.2.2.2.2.2.2 p ⟨hp.1.1, hp.2⟩
          refine ⟨hl.1, hl.2, ?_⟩
          have hχp := hχ1_p ![p.1.1, p.1.2] hp.1.1.1.1.1
          let q_s : ℂ × ℂ := (χ1 ![p.1.1, p.1.2] 0, χ1 ![p.1.1, p.1.2] 1)
          have hwsp := hWs1_sub (show (q_s, p.2) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s1 ∧ pt.2 ≠ 0} from
            ⟨by change ![χ1 ![p.1.1, p.1.2] 0, χ1 ![p.1.1, p.1.2] 1] ∈ V_s1; rw [h4c2_vec2_eta]; exact hχp.1, hp.2⟩)
          have hdp := hWt1_sub (show (p.1, p.2) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t1 ∧ pt.2 ≠ 0} from
            ⟨hp.1.1.1.1.1, hp.2⟩)
          have hχp_map : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
              (O1.Q 0 σ1.1 σ1.2 q_s) (O2.Q x2 τ1.1 τ1.2 p.1) := by
            simpa [x2, σ1, τ1, q_s] using hχp.2.2
          have hy'_p : atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1 ∈ h.Vtgt j1 := by
            have hh := hdp.1.2.2.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ hp.2] at hh
          have hcip := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hl.1 hy'_p hwsp.1.2.1 ((hbij _ _).mp hχp_map)
          have hcfp := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hwsp.1.2.1 hwsp.1.2.2.1 hl.1 hχp_map
          have hunep := (hunit_c i1 _ j1 hwsp.1.2.2.1 hcfp.1).1
          have h20 : (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2).2 0 = p.2 := by
            simp [f1ContactToPhase]
          change opCompPhaseMap O1 h i1 j1
            (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2) ∈ U1_1
          dsimp only [x2, opCompPhaseMap]
          rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hcip.2, h20]
          have hmem : (q_s, h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q_s) i1) * p.2) ∈ W1_1 := by
            rw [hW1_eq]
            exact ⟨by simpa [V1_1, q_s] using hp.1.2, mul_ne_zero hunep hp.2⟩
          exact (hL1_1.2.2.2.2.2.2 _ hmem).2
        have hF1_1 := hF1_p V1_1 V2_1 hV1o (hV1sub.trans fun _ hu => hu.1) hV2o
          (Set.inter_subset_left.trans fun _ hu => hu.1.1.1) (fun _ hu => hu.2)
        refine ⟨U2_1, W2_1, Set.inter_subset_left, fun p hp => ⟨hp.1.1, hp.2⟩,
          ⟨⟨by change ![q 0, q 1] ∈ B_t; rw [h4c2_vec2_eta]; exact hq,
            by change ((χ1 ![q 0, q 1] 0, χ1 ![q 0, q 1] 1), (1 : ℂ)) ∈ W1_1; rw [h4c2_vec2_eta]; exact hq1_W1⟩, one_ne_zero⟩,
          hL2_1, fun _ hz => hz.2,
          fun m1 m2 h1 h2 heq => hF1_1.1 0 m1 m2 (by rwa [← hW1_eq]) (by rwa [← hW1_eq]) (by rwa [← hW1_eq]),
          fun v hv => hF1_1.2.2.2.1 0 v (by rwa [← hW1_eq]),
          fun P v hP hv => hF1_1.2.2.2.2 U1_1 U2_1 (by rwa [← hW1_eq]) hL2_1
            (fun _ hz => hz.1.1.1.1.2.1) (fun _ hz => hz.2) 0 0 P v hP (by rwa [← hW1_eq])⟩)
      (O1.tauMod 0 i1 i2 opModGen0) (htau1_B.2.2.2 0 opModGen0 hgen0_Ws2)
    rw [hmul_F1, hStd1_tauPrinc i1 i2 q1 1 (hWs1_ov hq1_Ws1)] at hev
    have hstar : O2.rootTrans j1 j2 x2 τ1.1 τ1.2 q1' * opModPrincipal 0 (F2 opModGen0) q2' 1 =
        c_raw * (O1.rootTrans i1 i2 0 σ1.1 σ1.2 q1 * opModPrincipal 0 (F1 opModGen0) q1' 1) := by
      simpa only [mul_comm (O2.rootTrans _ _ _ _ _ _)] using hev
    refine ⟨hstar, ?_⟩
    -- 4. Combine hstar with skyFrame cocycles and h.unit cocycle
    have hsf1 := hStd1_sf_coc i1 i2 (q1, 1) (hWs1_ov hq1_Ws1)
    dsimp only at hsf1
    rw [hq2_eq] at hsf1
    have hsf2 := hStd2_sf_coc j1 j2 (q1', 1) (hWt_ov hq_Wt)
    have hsf1_ne := (hStd1_sf_an i1 (q1, 1) (hWs1_ov hq1_Ws1).1).2
    have hsf2_ne := (hStd1_sf_an i2 (q2, 1) (hWs2_ov hq2_Ws2).1).2
    have hsf1'_ne := (hStd2_sf_an j1 (q1', 1) (hWt_ov hq_Wt).1).2
    have hsf2'_ne := (hStd2_sf_an j2 (q2', 1) (hWt2_ov hq2'_Wt2).1).2
    have hp1s : P1P1Same σ1.1 σ1.2 q1 σ2.1 σ2.2 q2 := by
      rw [← hq2_eq]; exact h4c2_p1p1Same_p1p1Coord (σ := σ1) (τ := σ2) (hWs1_ov hq1_Ws1).2.1 (hWs1_ov hq1_Ws1).2.2.1
    have hsame_s := hSky1.1 σ1.1 σ1.2 q1 σ2.1 σ2.2 q2 hp1s
    have hcoord_s := h4c2_atlasCoord_trans hAt1 (hWs1_ov hq1_Ws1).2.2.2.1 (hWs1_ov hq1_Ws1).2.2.2.2.1 hsame_s
    have hcoord_s2 : O1.phiY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) =
        atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 q2) i2 := hcoord_s.2
    have hcy1_ne : O1.cY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) ≠ 0 := fun h0 => by
      have hm := hCon1.1.2.2 i1 i2 i1 _ hcoord_s.1 (hAt1.2.2.2.2.1 i1 i2 hcoord_s.1)
      rw [hCon1.1.2.1 i1 _ ((hAt1.2.1 i1 i2).2 hcoord_s.1), h0, mul_zero] at hm; exact one_ne_zero hm.symm
    have hχ2p := hχ2_p (p1p1H3 τ1 τ2 q) hq.2.1
    have hws2 := hWs2_sub (show (q2, (1 : ℂ)) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s2 ∧ pt.2 ≠ 0} from
      ⟨(hBs2_ok hq2_Ws2.1).1.1, one_ne_zero⟩)
    have hd2 := hWt2_sub (show (q2', (1 : ℂ)) ∈ {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t2 ∧ pt.2 ≠ 0} from
      ⟨hq2'_Wt2.1.1, one_ne_zero⟩)
    have hχ2_map : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 σ2.1 σ2.2 q2) (O2.Q x2 τ2.1 τ2.2 q2') := by
      simpa [x2, σ2, τ2, q2, q2', p1p1H3] using hχ2p.2.2
    have hcf2 := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hws2.1.2.1 hws2.1.2.2.1 hd2.1.2.1 hχ2_map
    have hucoc := hunit_coc i1 i2 j1 j2
      (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 q2) i2)
      hws1.1.2.2.1 hws2.1.2.2.1 ⟨hcoord_s.1, hcoord_s2⟩ hcf1.1 hcf2.1
    rw [hcf1.2] at hucoc
    -- Algebraic cancellation
    have hkey :
        O1.cY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) *
          (O1.skyFrame 0 i2 q2 * O2.skyFrame x2 j2 q2') *
          (opModPrincipal 0 (F1 opModGen0) q1' 1 * (O1.coneFrame 0 * O1.skyFrame 0 i1 q1) *
            h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) * c_raw * O2.skyFrame x2 j2 q2') =
        O1.cY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) *
          (O1.skyFrame 0 i2 q2 * O2.skyFrame x2 j2 q2') *
          (opModPrincipal 0 (F2 opModGen0) q2' 1 * (O1.coneFrame 0 * O1.skyFrame 0 i2 q2) *
            h.unit i2 j2 (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 q2) i2) * O2.skyFrame x2 j1 q1') := by
      have h1 : O1.cY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) * O1.skyFrame 0 i1 q1 =
          O1.rootTrans i1 i2 0 σ1.1 σ1.2 q1 * O1.skyFrame 0 i2 q2 := hsf1
      have h2 : O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 q1') j1) * O2.skyFrame x2 j1 q1' =
          O2.rootTrans j1 j2 x2 τ1.1 τ1.2 q1' * O2.skyFrame x2 j2 q2' := hsf2
      calc _
          = O1.coneFrame 0 * O1.skyFrame 0 i2 q2 * O2.skyFrame x2 j2 q2' * O2.skyFrame x2 j2 q2' *
              h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) *
              (O1.cY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) * O1.skyFrame 0 i1 q1) *
              (c_raw * opModPrincipal 0 (F1 opModGen0) q1' 1) := by ring
        _ = O1.coneFrame 0 * (O1.skyFrame 0 i2 q2) ^ 2 * (O2.skyFrame x2 j2 q2') ^ 2 *
              h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) *
              (c_raw * (O1.rootTrans i1 i2 0 σ1.1 σ1.2 q1 * opModPrincipal 0 (F1 opModGen0) q1' 1)) := by
            rw [h1]; ring
        _ = O1.coneFrame 0 * (O1.skyFrame 0 i2 q2) ^ 2 * (O2.skyFrame x2 j2 q2') ^ 2 *
              h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) *
              (O2.rootTrans j1 j2 x2 τ1.1 τ1.2 q1' * opModPrincipal 0 (F2 opModGen0) q2' 1) := by
            rw [← hstar]
        _ = O1.coneFrame 0 * (O1.skyFrame 0 i2 q2) ^ 2 * O2.skyFrame x2 j2 q2' *
              opModPrincipal 0 (F2 opModGen0) q2' 1 *
              h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) *
              (O2.rootTrans j1 j2 x2 τ1.1 τ1.2 q1' * O2.skyFrame x2 j2 q2') := by ring
        _ = O1.coneFrame 0 * (O1.skyFrame 0 i2 q2) ^ 2 * O2.skyFrame x2 j2 q2' *
              opModPrincipal 0 (F2 opModGen0) q2' 1 * O2.skyFrame x2 j1 q1' *
              (O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 q1') j1) *
                h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1)) := by
            rw [← h2]; ring
        _ = O1.coneFrame 0 * (O1.skyFrame 0 i2 q2) ^ 2 * O2.skyFrame x2 j2 q2' *
              opModPrincipal 0 (F2 opModGen0) q2' 1 * O2.skyFrame x2 j1 q1' *
              (h.unit i2 j2 (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 q2) i2) *
                O1.cY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1)) := by
            rw [← hucoc]
        _ = _ := by ring
    have hfac_ne : O1.cY i1 i2 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) *
        (O1.skyFrame 0 i2 q2 * O2.skyFrame x2 j2 q2') ≠ 0 :=
      mul_ne_zero hcy1_ne (mul_ne_zero hsf2_ne hsf2'_ne)
    have hraw := mul_left_cancel₀ hfac_ne hkey
    rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hcframe_ne hsf1'_ne) (mul_ne_zero hcframe_ne hsf2'_ne)]
    calc _ = c_frame * (opModPrincipal 0 (F1 opModGen0) q1' 1 * (O1.coneFrame 0 * O1.skyFrame 0 i1 q1) *
              h.unit i1 j1 (atlasCoord O1.phiY (O1.Q 0 σ1.1 σ1.2 q1) i1) * c_raw * O2.skyFrame x2 j2 q2') := by ring
      _ = c_frame * (opModPrincipal 0 (F2 opModGen0) q2' 1 * (O1.coneFrame 0 * O1.skyFrame 0 i2 q2) *
              h.unit i2 j2 (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 q2) i2) * O2.skyFrame x2 j1 q1') := by rw [hraw]
      _ = _ := by ring
  -- Deduce c_raw ≠ 0 from hprinc_rel at u0'
  have hc_raw_ne : c_raw ≠ 0 := by
    intro h0
    have hrel0 := (hprinc_rel u0' hu0'_Bt).2
    rw [h0, mul_zero] at hrel0
    have hq2_eq : (χ2 (p1p1H3 τ1 τ2 u0') 0, χ2 (p1p1H3 τ1 τ2 u0') 1) = (u0_2 0, u0_2 1) := by
      rw [hu0''_eq]
    have hq2'_eq : p1p1Coord τ1 τ2 (u0' 0, u0' 1) = (u0'' 0, u0'' 1) := hp1_t0.2.2
    rw [hq2_eq, hq2'_eq] at hrel0
    have hws2 := hWs2_sub (show ((u0_2 0, u0_2 1), (1 : ℂ)) ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V_s2 ∧ p.2 ≠ 0} from
      ⟨by change ![u0_2 0, u0_2 1] ∈ V_s2; rw [h4c2_vec2_eta]; exact hu0_2_s2, one_ne_zero⟩)
    have hd2 := hWt2_sub (show ((u0'' 0, u0'' 1), (1 : ℂ)) ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V_t2 ∧ p.2 ≠ 0} from
      ⟨by change ![u0'' 0, u0'' 1] ∈ V_t2; rw [h4c2_vec2_eta]; exact hu0''2, one_ne_zero⟩)
    have hcf2 := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hws2.1.2.1 hws2.1.2.2.1 hd2.1.2.1 (hχ2_p u0'' hu0''2).2.2
    have hnum_ne : opModPrincipal 0 (F2 opModGen0) (u0'' 0, u0'' 1) 1 *
        (O1.coneFrame 0 * O1.skyFrame 0 i2 (u0_2 0, u0_2 1)) *
        h.unit i2 j2 (atlasCoord O1.phiY (O1.Q 0 σ2.1 σ2.2 (u0_2 0, u0_2 1)) i2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hF2_ne u0'' hu0''2)
        (mul_ne_zero hcf1_ne (hStd1_sf_an i2 ((u0_2 0, u0_2 1), 1) hws2.1.1).2))
        (hunit_c i2 _ j2 hws2.1.2.2.1 hcf2.1).1
    have hden_ne : c_frame * O2.skyFrame x2 j2 (u0'' 0, u0'' 1) ≠ 0 :=
      mul_ne_zero hcframe_ne (hStd2_sf_an j2 ((u0'' 0, u0'' 1), 1) hd2.1.1).2
    exact div_ne_zero hnum_ne hden_ne hrel0.symm
  refine ⟨c_raw⁻¹, B_s2, B_t, inv_ne_zero hc_raw_ne, Metric.isOpen_ball, hBto,
    Metric.mem_ball_self hr_s2, hu0'_Bt, fun _ h => (hBs2_ok h).1.1, fun _ h => h.1.1.1,
    fun q hq => ⟨hq.1.2.1, hq.1.2.2, hq.2.1, hq.2.2⟩,
    fun q hq => ⟨(hBs2_ok hq).2.1, (hBs2_ok hq).2.2.1, (hBs2_ok hq).2.2.2.1⟩,
    fun d v hv k pt hpt => ?_, fun q hq => ?_⟩
  · have h1 := hM2_eq_cM1 d v hv k pt hpt
    change M2 v k pt.1 pt.2 = c_raw * M1 v k pt.1 pt.2 at h1
    change M1 v k pt.1 pt.2 = c_raw⁻¹ * M2 v k pt.1 pt.2
    rw [h1, inv_mul_cancel_left₀ hc_raw_ne]
  · have h2 := (hprinc_rel q hq).2
    calc _
        = _ * c_raw * c_raw⁻¹ := by rw [mul_inv_cancel_right₀ hc_raw_ne]
      _ = _ * c_raw⁻¹ := by rw [h2]
      _ = c_raw⁻¹ * _ := mul_comm _ _

private abbrev H4C2LocalPkgData :=
  ℝ × Set H3ModQ × (OpModSec → OpModSec) × (OpModSec → OpModSec) × (H3ModQ → H3ModQ) × (H3ModQ → H3ModQ)

private def H4C2LocalPkgSpec {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (kOp : ι → κ → F1ZSym → F1ZSym)
    (i : ι) (j : κ) (q0' : ℂ × ℂ) (d : H4C2LocalPkgData) : Prop :=
  let x2 := h.base 0
  let r_t := d.1; let V_s := d.2.1; let F := d.2.2.1; let FInv := d.2.2.2.1
  let χ := d.2.2.2.2.1; let χInv := d.2.2.2.2.2
  let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
  let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
  let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
  0 < r_t ∧ IsOpen V_s ∧ IsPreconnected V_s ∧
  W_s ⊆ opCompModDsrcV2 O1 O2 h i j ∧ W_t ⊆ opCompModDtgtV2 O1 O2 h i j ∧
  AnalyticOnNhd ℂ χ V_t ∧ AnalyticOnNhd ℂ χInv V_s ∧
  (∀ q ∈ V_t, χ q ∈ V_s ∧ χInv (χ q) = q ∧
    AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1))
      (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1))) ∧
  (∀ q ∈ V_s, χInv q ∈ V_t ∧ χ (χInv q) = q) ∧
  (∀ q ∈ V_t, opModPrincipal 0 (F opModGen0) (q 0, q 1) 1 ≠ 0) ∧
  AnalyticOnNhd ℂ (fun q : H3ModQ => opModPrincipal 0 (F opModGen0) (q 0, q 1) 1) V_t ∧
  (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s → IsOpen V2 → V2 ⊆ V_t →
    Set.MapsTo χ V2 V1 →
    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
    (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
      opModEqOn W1 m1 m2 → opModEqOn W2 (F m1) (F m2)) ∧
    (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
      opModEqOn W2 (F (opModAdd m1 m2)) (opModAdd (F m1) (F m2))) ∧
    (∀ d (c : ℂ) v, opModIsAnalytic d W1 v →
      opModEqOn W2 (F (opModSmul c v)) (opModSmul c (F v))) ∧
    (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (F v)) ∧
    (∀ (U1 U2 : Set F1PhasePt),
      OpModDomLiftsInto O1 0 i U1 W1 → OpModDomLiftsInto O2 x2 j U2 W2 →
      U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
      ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
        opModEqOn W2 (F (O1.modAct 0 i P v)) (O2.modAct x2 j (kOp i j P) (F v)))) ∧
  (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s → IsOpen V2 → V2 ⊆ V_t →
    Set.MapsTo χInv V1 V2 →
    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
    (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
      opModEqOn W2 m1 m2 → opModEqOn W1 (FInv m1) (FInv m2)) ∧
    (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
      opModEqOn W1 (FInv (opModAdd m1 m2)) (opModAdd (FInv m1) (FInv m2))) ∧
    (∀ d (c : ℂ) v, opModIsAnalytic d W2 v →
      opModEqOn W1 (FInv (opModSmul c v)) (opModSmul c (FInv v))) ∧
    (∀ d v, opModIsAnalytic d W2 v → opModIsAnalytic d W1 (FInv v))) ∧
  (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s → IsOpen V2 → V2 ⊆ V_t →
    Set.MapsTo χ V2 V1 → Set.MapsTo χInv V1 V2 →
    let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
    let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
    (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (FInv (F v)) v) ∧
    (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (F (FInv w)) w))

private def h4c2_glue_ratioRaw {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (Allowed : ι → κ → Prop) (c_frame : ℂ)
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (i : ι) (j : κ) (hA : Allowed i j) (q0' : ℂ × ℂ)
    (hd : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j) (u : H3ModQ) : ℂ :=
  let d := pkg i j hA q0' hd
  let F := d.2.2.1; let χ := d.2.2.2.2.1
  opModPrincipal 0 (F opModGen0) (u 0, u 1) 1 *
    (O1.coneFrame 0 * O1.skyFrame 0 i (χ u 0, χ u 1)) *
    h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ u 0, χ u 1)) i) /
    (c_frame * O2.skyFrame (h.base 0) j (u 0, u 1))

private def h4c2_glue_Fnorm {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (Allowed : ι → κ → Prop) (c_frame : ℂ)
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (i : ι) (j : κ) (hA : Allowed i j) (q0' : ℂ × ℂ)
    (hd : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j) (v : OpModSec) : OpModSec :=
  opModSmul (h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd ![q0'.1, q0'.2])⁻¹
    ((pkg i j hA q0' hd).2.2.1 v)

private def h4c2_glue_FInvNorm {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (Allowed : ι → κ → Prop) (c_frame : ℂ)
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (i : ι) (j : κ) (hA : Allowed i j) (q0' : ℂ × ℂ)
    (hd : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j) (w : OpModSec) : OpModSec :=
  opModSmul (h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd ![q0'.1, q0'.2])
    ((pkg i j hA q0' hd).2.2.2.1 w)

private def h4c2_glue_FMod {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (Allowed : ι → κ → Prop) (c_frame : ℂ)
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (i : ι) (j : κ) (v : OpModSec) : OpModSec := fun k q' t' =>
  if h_ok : Allowed i j ∧ (q', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j then
    h4c2_glue_Fnorm O1 O2 h Allowed c_frame pkg i j h_ok.1 q' h_ok.2 v k q' t'
  else 0

private def h4c2_glue_FModInv {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (Allowed : ι → κ → Prop) (c_frame : ℂ)
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (i : ι) (j : κ) (w : OpModSec) : OpModSec := fun k q t =>
  if h_ok : Allowed i j ∧ ∃ q' : ℂ × ℂ, (q', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q)
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q') then
    h4c2_glue_FInvNorm O1 O2 h Allowed c_frame pkg i j h_ok.1 h_ok.2.choose h_ok.2.choose_spec.1 w k q t
  else 0

private theorem h4c2_glue_ratio_an_ne
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {c_frame : ℂ}
    {i : ι} {j : κ} {V_s V_t : Set H3ModQ}
    {F : OpModSec → OpModSec} {χ : H3ModQ → H3ModQ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hHol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z))
    (hStd1_sf_an : ∀ a, ∀ pt ∈ O1.modDom 0 a, AnalyticAt ℂ (O1.skyFrame 0 a) pt.1 ∧ O1.skyFrame 0 a pt.1 ≠ 0)
    (hStd2_sf_an : ∀ b, ∀ pt ∈ O2.modDom (h.base 0) b,
      AnalyticAt ℂ (O2.skyFrame (h.base 0) b) pt.1 ∧ O2.skyFrame (h.base 0) b pt.1 ≠ 0)
    (hcf1_ne : O1.coneFrame 0 ≠ 0) (hcframe_ne : c_frame ≠ 0)
    (hVsrc : ∀ a, IsOpen (h.Vsrc a) ∧ h.Vsrc a ⊆ O1.UY a)
    (hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (hunit_d : ∀ a b, DifferentiableOn ℂ (h.unit a b)
      {y | y ∈ h.Vsrc a ∧ AtlasInChart O2.OY (h.f (a, y)) b})
    (hunit_c : ∀ a y b, y ∈ h.Vsrc a → AtlasInChart O2.OY (h.f (a, y)) b →
      h.unit a b y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY b (atlasCoord O2.phiY (h.f (a, y)) b)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (a, y')) b) y w) =
        h.unit a b y * O1.alphaY a y w)
    (hWs_sub : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} ⊆ opCompModDsrcV2 O1 O2 h i j)
    (hWt_sub : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0} ⊆ opCompModDtgtV2 O1 O2 h i j)
    (hχ_an : AnalyticOnNhd ℂ χ V_t)
    (hχ_p : ∀ u ∈ V_t, χ u ∈ V_s ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ u 0, χ u 1))
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (u 0, u 1)))
    (hF_ne : ∀ u ∈ V_t, opModPrincipal 0 (F opModGen0) (u 0, u 1) 1 ≠ 0)
    (hF_an : AnalyticOnNhd ℂ (fun u : H3ModQ => opModPrincipal 0 (F opModGen0) (u 0, u 1) 1) V_t) :
    let g : H3ModQ → ℂ := fun u =>
      opModPrincipal 0 (F opModGen0) (u 0, u 1) 1 *
        (O1.coneFrame 0 * O1.skyFrame 0 i (χ u 0, χ u 1)) *
        h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ u 0, χ u 1)) i) /
        (c_frame * O2.skyFrame (h.base 0) j (u 0, u 1))
    AnalyticOnNhd ℂ g V_t ∧ ∀ u ∈ V_t, g u ≠ 0 := by
  intro g
  have hunit_dom := h4c2_isOpen_atlasInChart_hol (g := fun y => h.f (i, y)) hAt2 (hVsrc i).1
    (fun y hy => hf.2 (i, y) hy) j
  have hunit_an : AnalyticOnNhd ℂ (h.unit i j) {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j} :=
    hC2a.1.1 _ _ _ hunit_dom.1 (hunit_d i j)
  have hQ1_dom := h4c2_isOpen_atlasInChart_hol (g := fun z : ℂ × ℂ => O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 z)
    hAt1 isOpen_univ (fun z _ => hHol1 (O1.modPatch i).1 (O1.modPatch i).2 z trivial) i
  have hQ1_an : AnalyticOnNhd ℂ (fun z : ℂ × ℂ => atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 z) i)
      {z : ℂ × ℂ | z ∈ Set.univ ∧ AtlasInChart O1.OY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 z) i} :=
    hC2a.1.2.1 _ 5 _ _ hQ1_dom.1 hQ1_dom.2
  have h_u2 : ∀ u : H3ModQ, AnalyticAt ℂ (fun v : H3ModQ => (v 0, v 1)) u :=
    fun u => h4c2_analyticAt_prodMk (h4c2_an_q2 0 u) (h4c2_an_q2 1 u)
  have hboth : ∀ u ∈ V_t, AnalyticAt ℂ g u ∧ g u ≠ 0 := fun u hu => by
    have hχu := hχ_p u hu
    have hws := hWs_sub (a := ((χ u 0, χ u 1), (1 : ℂ)))
      ⟨by change ![χ u 0, χ u 1] ∈ V_s; rw [h4c2_vec2_eta]; exact hχu.1, one_ne_zero⟩
    have hwt := hWt_sub (a := ((u 0, u 1), (1 : ℂ)))
      ⟨by change ![u 0, u 1] ∈ V_t; rw [h4c2_vec2_eta]; exact hu, one_ne_zero⟩
    have hcf := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hws.1.2.1 hws.1.2.2.1 hwt.1.2.1 hχu.2
    have hχ_pair : AnalyticAt ℂ (fun v : H3ModQ => (χ v 0, χ v 1)) u :=
      (h_u2 (χ u)).comp (hχ_an u hu)
    have ha1 := hF_an u hu
    have hsf1_at : AnalyticAt ℂ (O1.skyFrame 0 i) (χ u 0, χ u 1) := (hStd1_sf_an i ((χ u 0, χ u 1), 1) hws.1.1).1
    have hQ1_at : AnalyticAt ℂ (fun z : ℂ × ℂ => atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 z) i)
        (χ u 0, χ u 1) := hQ1_an (χ u 0, χ u 1) ⟨trivial, hws.1.2.1⟩
    have hsf2_at : AnalyticAt ℂ (O2.skyFrame (h.base 0) j) (u 0, u 1) := (hStd2_sf_an j ((u 0, u 1), 1) hwt.1.1).1
    have ha2 : AnalyticAt ℂ (fun v : H3ModQ => O1.coneFrame 0 * O1.skyFrame 0 i (χ v 0, χ v 1)) u :=
      analyticAt_const.mul (hsf1_at.comp_of_eq hχ_pair rfl)
    have hQχ : AnalyticAt ℂ (fun v : H3ModQ =>
        atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ v 0, χ v 1)) i) u :=
      hQ1_at.comp_of_eq hχ_pair rfl
    have hun_at : AnalyticAt ℂ (h.unit i j)
        (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ u 0, χ u 1)) i) :=
      hunit_an _ ⟨hws.1.2.2.1, hcf.1⟩
    have ha3 : AnalyticAt ℂ (fun v : H3ModQ => h.unit i j
        (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ v 0, χ v 1)) i)) u :=
      hun_at.comp_of_eq hQχ rfl
    have ha4 : AnalyticAt ℂ (fun v : H3ModQ => c_frame * O2.skyFrame (h.base 0) j (v 0, v 1)) u :=
      analyticAt_const.mul (hsf2_at.comp_of_eq (h_u2 u) rfl)
    exact ⟨((ha1.mul ha2).mul ha3).div ha4 (mul_ne_zero hcframe_ne (hStd2_sf_an j _ hwt.1.1).2),
      div_ne_zero
        (mul_ne_zero (mul_ne_zero (hF_ne u hu)
          (mul_ne_zero hcf1_ne (hStd1_sf_an i _ hws.1.1).2)) (hunit_c i _ j hws.1.2.2.1 hcf.1).1)
        (mul_ne_zero hcframe_ne (hStd2_sf_an j _ hwt.1.1).2)⟩
  exact ⟨fun u hu => (hboth u hu).1, fun u hu => (hboth u hu).2⟩

private theorem h4c2_glue_ratio_const
    (hOverlap : T_h_4c2b_local_overlap_comparison_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    {Allowed : ι → κ → Prop} {c_frame : ℂ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hHol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z))
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
    (hOOp1 : ∀ i1 i2, IsOpen (O1.OOp i1 i2) ∧ f1IsConic (O1.OOp i1 i2) ∧ O1.OOp i1 i2 ⊆ O1.UOp i1 ∧
      Set.MapsTo f1PhaseToContact (O1.OOp i1 i2) (O1.OY i1 i2))
    (hOOp2 : ∀ j1 j2, IsOpen (O2.OOp j1 j2) ∧ f1IsConic (O2.OOp j1 j2) ∧ O2.OOp j1 j2 ⊆ O2.UOp j1 ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hSky1_OOp : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∀ i1 i2,
      AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i1 → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i2 →
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1) t ∈ O1.OOp i1 i2)
    (hSky2_OOp : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 → ∀ j1 j2,
      AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j1 → AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j2 →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1' ab2' z') j1) t' ∈ O2.OOp j1 j2)
    (hphiOp1 : ∀ i1 i2, f1IsSheafLocalOpMap (O1.UOp i2) (O1.OOp i1 i2) (O1.phiOp i1 i2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)))
    (hphiOp2 : ∀ j1 j2, f1IsSheafLocalOpMap (O2.UOp j2) (O2.OOp j1 j2) (O2.phiOp j1 j2)
      (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)))
    (hStd1' : OpIsLocallyStandardModuleAtV2 O1 0) (hLaw1 : h4HasOrder0SymbolLawAt O1 0)
    (hStd2' : OpIsLocallyStandardModuleAtV2 O2 (h.base 0)) (hLaw2 : h4HasOrder0SymbolLawAt O2 (h.base 0))
    (hcf1_ne : O1.coneFrame 0 ≠ 0) (hcframe_ne : c_frame ≠ 0)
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
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    (hCov_allowed : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ),
      ∃ (i : ι) (j : κ) (q' : ℂ × ℂ), Allowed i j ∧
        P1P1Same ab1' ab2' z' (O2.modPatch j).1 (O2.modPatch j).2 q' ∧
        (q', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j)
    (hkOp : ∀ i j, Allowed i j →
      f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j) (opCompPhaseMap O1 h i j))
    (hTOp : ∀ i1 i2 j1 j2, Allowed i1 j1 → Allowed i2 j2 →
      let Dov := opCompDov O1 O2 h i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))
          V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (kOp i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P)))
              (f1ZAdjoint 0 (TOp i1 i2 j1 j2))))
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (hpkg : ∀ i j hA q0' hd, H4C2LocalPkgSpec O1 O2 h kOp i j q0' (pkg i j hA q0' hd)) :
    (∀ i j hA q0' hd,
      let d := pkg i j hA q0' hd
      AnalyticOnNhd ℂ (h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd)
        (Metric.ball ![q0'.1, q0'.2] d.1) ∧
      ∀ u ∈ Metric.ball ![q0'.1, q0'.2] d.1,
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u ≠ 0) ∧
    (∀ i j hA q0' hd, ∀ u ∈ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1,
      h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u =
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd ![q0'.1, q0'.2]) := by
  let x2 := h.base 0
  let ratioRaw := h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg
  have hStd1_sf_an : ∀ a, ∀ pt ∈ O1.modDom 0 a, AnalyticAt ℂ (O1.skyFrame 0 a) pt.1 ∧ O1.skyFrame 0 a pt.1 ≠ 0 :=
    hStd1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStd2_sf_an : ∀ b, ∀ pt ∈ O2.modDom (h.base 0) b,
      AnalyticAt ℂ (O2.skyFrame (h.base 0) b) pt.1 ∧ O2.skyFrame (h.base 0) b pt.1 ≠ 0 :=
    hStd2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Analyticity and nonvanishing of ratioRaw on each local ball
  have hratio_an_ne : ∀ i j hA q0' hd,
      let d := pkg i j hA q0' hd
      AnalyticOnNhd ℂ (ratioRaw i j hA q0' hd) (Metric.ball ![q0'.1, q0'.2] d.1) ∧
      ∀ u ∈ Metric.ball ![q0'.1, q0'.2] d.1, ratioRaw i j hA q0' hd u ≠ 0 := fun i j hA q0' hd => by
    rcases hpkg i j hA q0' hd with
      ⟨_, _, _, hWs_sub, hWt_sub, hχ_an, _, hχ_p, _, hF_ne, hF_an, _, _, _⟩
    exact h4c2_glue_ratio_an_ne hC2a hAt1 hAt2 hHol1 hStd1_sf_an hStd2_sf_an hcf1_ne hcframe_ne
      hVsrc hf hunit_d hunit_c hWs_sub hWt_sub hχ_an (fun u hu => ⟨(hχ_p u hu).1, (hχ_p u hu).2.2⟩) hF_ne hF_an
  -- Step 2: Prove ratioRaw is constant on every local ball via global holomorphic 1-forms on ℙ¹ × ℙ¹
  have hex_cov : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ t : ι × κ × (ℂ × ℂ), Allowed t.1 t.2.1 ∧
        P1P1Same ab1 ab2 z (O2.modPatch t.2.1).1 (O2.modPatch t.2.1).2 t.2.2 ∧
        (t.2.2, (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h t.1 t.2.1 := fun ab1 ab2 z => by
    obtain ⟨i0, j0, q0', hA0, hp0, hd0⟩ := hCov_allowed ab1 ab2 z
    exact ⟨(i0, j0, q0'), hA0, hp0, hd0⟩
  let cov := fun ab1 ab2 z => (hex_cov ab1 ab2 z).choose
  have hcov := fun ab1 ab2 z => (hex_cov ab1 ab2 z).choose_spec
  let R_cov := fun (ab1 ab2 : Bool) (z : ℂ × ℂ) (u : H3ModQ) =>
    let t := cov ab1 ab2 z; let ht := hcov ab1 ab2 z
    ratioRaw t.1 t.2.1 ht.1 t.2.2 ht.2.2 (p1p1H3 (ab1, ab2) (O2.modPatch t.2.1) u)
  let ω1 := fun (ab1 ab2 : Bool) (z : ℂ × ℂ) =>
    (R_cov ab1 ab2 z ![z.1, z.2])⁻¹ * deriv (fun w1 : ℂ => R_cov ab1 ab2 z ![w1, z.2]) z.1
  let ω2 := fun (ab1 ab2 : Bool) (z : ℂ × ℂ) =>
    (R_cov ab1 ab2 z ![z.1, z.2])⁻¹ * deriv (fun w2 : ℂ => R_cov ab1 ab2 z ![z.1, w2]) z.2
  have hω_local : ∀ (ab1 ab2 : Bool) (i : ι) (j : κ) (hA : Allowed i j) (q0' : ℂ × ℂ)
      (hd : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j) (z0 : ℂ × ℂ),
      let d := pkg i j hA q0' hd
      let τ := O2.modPatch j
      P1P1Same ab1 ab2 z0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z0) →
      p1p1H3 (ab1, ab2) τ ![z0.1, z0.2] ∈ Metric.ball ![q0'.1, q0'.2] d.1 →
      let R_loc : H3ModQ → ℂ := fun u => ratioRaw i j hA q0' hd (p1p1H3 (ab1, ab2) τ u)
      ∃ N_z : Set H3ModQ, IsOpen N_z ∧ (![z0.1, z0.2] : H3ModQ) ∈ N_z ∧
        AnalyticOnNhd ℂ R_loc N_z ∧ (∀ u ∈ N_z, R_loc u ≠ 0) ∧
        ∀ u ∈ N_z,
          ω1 ab1 ab2 (u 0, u 1) = (R_loc u)⁻¹ * deriv (fun w1 : ℂ => R_loc ![w1, u 1]) (u 0) ∧
          ω2 ab1 ab2 (u 0, u 1) = (R_loc u)⁻¹ * deriv (fun w2 : ℂ => R_loc ![u 0, w2]) (u 1) := by
    intro ab1 ab2 i j hA q0' hd z0 d τ hp_z0 hu_ball R_loc
    have hpc0 := h4c2_p1p1Coord_of_same hp_z0
    have hU_ok : IsOpen {u : H3ModQ | ((ab1 ≠ τ.1 → u 0 ≠ 0) ∧ (ab2 ≠ τ.2 → u 1 ≠ 0))} := by
      have h1o : IsOpen {u : H3ModQ | ab1 ≠ τ.1 → u 0 ≠ 0} := by
        by_cases h1 : ab1 = τ.1
        · have heq : {u : H3ModQ | ab1 ≠ τ.1 → u 0 ≠ 0} = Set.univ := by ext u; simp [h1]
          rw [heq]; exact isOpen_univ
        · have heq : {u : H3ModQ | ab1 ≠ τ.1 → u 0 ≠ 0} = (fun p : H3ModQ => p 0) ⁻¹' {y : ℂ | y ≠ 0} := by ext u; simp [h1]
          rw [heq]; exact isOpen_ne.preimage (continuous_apply (0 : Fin 2))
      have h2o : IsOpen {u : H3ModQ | ab2 ≠ τ.2 → u 1 ≠ 0} := by
        by_cases h2 : ab2 = τ.2
        · have heq : {u : H3ModQ | ab2 ≠ τ.2 → u 1 ≠ 0} = Set.univ := by ext u; simp [h2]
          rw [heq]; exact isOpen_univ
        · have heq : {u : H3ModQ | ab2 ≠ τ.2 → u 1 ≠ 0} = (fun p : H3ModQ => p 1) ⁻¹' {y : ℂ | y ≠ 0} := by ext u; simp [h2]
          rw [heq]; exact isOpen_ne.preimage (continuous_apply (1 : Fin 2))
      exact h1o.inter h2o
    have hcont_p : ContinuousOn (p1p1H3 (ab1, ab2) τ) {u : H3ModQ | (ab1 ≠ τ.1 → u 0 ≠ 0) ∧ (ab2 ≠ τ.2 → u 1 ≠ 0)} :=
      fun u hu => (h4c2_p1p1H3_analyticAt (ab1, ab2) τ u hu.1 hu.2).continuousAt.continuousWithinAt
    let N_z : Set H3ModQ := {u ∈ {u : H3ModQ | (ab1 ≠ τ.1 → u 0 ≠ 0) ∧ (ab2 ≠ τ.2 → u 1 ≠ 0)} |
      p1p1H3 (ab1, ab2) τ u ∈ Metric.ball ![q0'.1, q0'.2] d.1}
    have hNzo : IsOpen N_z := hcont_p.isOpen_inter_preimage hU_ok Metric.isOpen_ball
    refine ⟨N_z, hNzo, ⟨⟨hpc0.1, hpc0.2.1⟩, hu_ball⟩,
      fun u hu => ((hratio_an_ne i j hA q0' hd).1 _ hu.2).comp (h4c2_p1p1H3_analyticAt _ _ u hu.1.1 hu.1.2),
      fun u hu => (hratio_an_ne i j hA q0' hd).2 _ hu.2, fun u hu => ?_⟩
    let z : ℂ × ℂ := (u 0, u 1)
    let t := cov ab1 ab2 z; let ht := hcov ab1 ab2 z
    let d_c := pkg t.1 t.2.1 ht.1 t.2.2 ht.2.2
    have hp_d := hpkg i j hA q0' hd
    have hp_dc := hpkg t.1 t.2.1 ht.1 t.2.2 ht.2.2
    have hsame_t : P1P1Same τ.1 τ.2 ((p1p1H3 (ab1, ab2) τ u) 0, (p1p1H3 (ab1, ab2) τ u) 1)
        (O2.modPatch t.2.1).1 (O2.modPatch t.2.1).2 t.2.2 :=
      h4c2_p1p1Same_trans (h4c2_p1p1Same_symm (h4c2_p1p1Same_p1p1Coord hu.1.1 hu.1.2)) ht.2.1
    obtain ⟨c12, _, B_t, hc12_ne, _, hBto, _, hu_Bt, _, _, hBt_ok, _, _, hratio_ov⟩ :=
      h4c2_local_overlap_ratio hOverlap hF1 hG1 hH4b2 hC2a hC2b1 hAt1 hAt2 hCon1 hCon2 hSky1 hSky2 hDarb1 hDarb2
        hUOp1 hUOp2 hOOp1 hOOp2 hSky1_OOp hSky2_OOp hphiOp1 hphiOp2 hStd1' hLaw1 hStd2' hLaw2
        hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hunit_coc
        (hkOp i j hA) (hkOp t.1 t.2.1 ht.1) (hTOp i t.1 j t.2.1 hA ht.1)
        hp_d.2.1 Metric.isOpen_ball hp_dc.2.1 Metric.isOpen_ball
        hp_d.2.2.2.1 hp_d.2.2.2.2.1 hp_dc.2.2.2.1 hp_dc.2.2.2.2.1
        hp_d.2.2.2.2.2.1 hp_d.2.2.2.2.2.2.1 hp_dc.2.2.2.2.2.1 hp_dc.2.2.2.2.2.2.1
        hp_d.2.2.2.2.2.2.2.1 hp_d.2.2.2.2.2.2.2.2.1 hp_dc.2.2.2.2.2.2.2.1 hp_dc.2.2.2.2.2.2.2.2.1
        hp_dc.2.2.2.2.2.2.2.2.2.1
        hp_d.2.2.2.2.2.2.2.2.2.2.2.1 hp_d.2.2.2.2.2.2.2.2.2.2.2.2.1 hp_d.2.2.2.2.2.2.2.2.2.2.2.2.2
        hp_dc.2.2.2.2.2.2.2.2.2.2.2.1
        hu.2 (Metric.mem_ball_self hp_dc.1) hsame_t
    have hev_u : R_loc =ᶠ[𝓝 u] fun v => c12 * R_cov ab1 ab2 z v := by
      have hpre : p1p1H3 (ab1, ab2) τ ⁻¹' B_t ∈ 𝓝 u :=
        (h4c2_p1p1H3_analyticAt (ab1, ab2) τ u hu.1.1 hu.1.2).continuousAt (hBto.mem_nhds hu_Bt)
      filter_upwards [Filter.inter_mem (hNzo.mem_nhds hu) hpre] with v ⟨hvN, hvBt⟩
      have hcomp : p1p1H3 τ (O2.modPatch t.2.1) (p1p1H3 (ab1, ab2) τ v) = p1p1H3 (ab1, ab2) (O2.modPatch t.2.1) v :=
        h4c2_p1p1H3_comp (ab1, ab2) τ (O2.modPatch t.2.1) v
          (h4c2_p1p1Same_p1p1Coord hvN.1.1 hvN.1.2)
          (h4c2_p1p1Same_p1p1Coord (hBt_ok _ hvBt).1 (hBt_ok _ hvBt).2.1)
      have hov := hratio_ov (p1p1H3 (ab1, ab2) τ v) hvBt
      dsimp only [R_loc, R_cov, ratioRaw, h4c2_glue_ratioRaw]
      rw [← hcomp]
      exact hov
    have heq_at : R_loc u = c12 * R_cov ab1 ab2 z ![z.1, z.2] := by
      have hu_eq : (![z.1, z.2] : H3ModQ) = u := funext fun k => by fin_cases k <;> rfl
      rw [hu_eq]; exact hev_u.eq_of_nhds
    have hslice1 : (fun w1 : ℂ => R_loc ![w1, u 1]) =ᶠ[𝓝 (u 0)] (fun w1 : ℂ => c12 * R_cov ab1 ab2 z ![w1, u 1]) := by
      have hc : ContinuousAt (fun w1 : ℂ => (![w1, u 1] : H3ModQ)) (u 0) :=
        (continuous_pi fun k => by fin_cases k; exact continuous_id; exact continuous_const).continuousAt
      have heq_pt : (![u 0, u 1] : H3ModQ) = u := funext fun k => by fin_cases k <;> rfl
      exact hev_u.comp_tendsto (by simpa only [heq_pt] using hc.tendsto)
    have hslice2 : (fun w2 : ℂ => R_loc ![u 0, w2]) =ᶠ[𝓝 (u 1)] (fun w2 : ℂ => c12 * R_cov ab1 ab2 z ![u 0, w2]) := by
      have hc : ContinuousAt (fun w2 : ℂ => (![u 0, w2] : H3ModQ)) (u 1) :=
        (continuous_pi fun k => by fin_cases k; exact continuous_const; exact continuous_id).continuousAt
      have heq_pt : (![u 0, u 1] : H3ModQ) = u := funext fun k => by fin_cases k <;> rfl
      exact hev_u.comp_tendsto (by simpa only [heq_pt] using hc.tendsto)
    have hd1 : deriv (fun w1 : ℂ => R_loc ![w1, u 1]) (u 0) =
        c12 * deriv (fun w1 : ℂ => R_cov ab1 ab2 z ![w1, z.2]) z.1 := by
      rw [hslice1.deriv_eq, deriv_const_mul_field]
    have hd2 : deriv (fun w2 : ℂ => R_loc ![u 0, w2]) (u 1) =
        c12 * deriv (fun w2 : ℂ => R_cov ab1 ab2 z ![z.1, w2]) z.2 := by
      rw [hslice2.deriv_eq, deriv_const_mul_field]
    constructor
    · dsimp only [ω1]; rw [heq_at, hd1, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hc12_ne]
    · dsimp only [ω2]; rw [heq_at, hd2, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hc12_ne]
  -- ω1 and ω2 are entire in their respective variables and obey the ℙ¹ 1-form law → vanish identically!
  have hω1_diff : ∀ ab1 ab2 z2, Differentiable ℂ (fun z1 : ℂ => ω1 ab1 ab2 (z1, z2)) := by
    intro ab1 ab2 z2 z1
    let t := cov ab1 ab2 (z1, z2); let ht := hcov ab1 ab2 (z1, z2)
    have hp_eq : p1p1Coord (ab1, ab2) (O2.modPatch t.2.1) (z1, z2) = t.2.2 :=
      (h4c2_p1p1Coord_of_same ht.2.1).2.2
    obtain ⟨N_z, hNzo, hz0_N, hR_an, hR_ne, hω_eq⟩ :=
      hω_local ab1 ab2 t.1 t.2.1 ht.1 t.2.2 ht.2.2 (z1, z2) (by rw [hp_eq]; exact ht.2.1)
        (by
          have h1 : p1p1H3 (ab1, ab2) (O2.modPatch t.2.1) ![z1, z2] = ![t.2.2.1, t.2.2.2] := by
            funext k; fin_cases k <;> [exact congrArg Prod.fst hp_eq; exact congrArg Prod.snd hp_eq]
          rw [h1]; exact Metric.mem_ball_self (hpkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1)
    let g : ℂ → ℂ := fun w1 => ratioRaw t.1 t.2.1 ht.1 t.2.2 ht.2.2 (p1p1H3 (ab1, ab2) (O2.modPatch t.2.1) ![w1, z2])
    have hg_an : AnalyticAt ℂ g z1 :=
      (hR_an ![z1, z2] hz0_N).comp (f := fun w1 : ℂ => (![w1, z2] : H3ModQ))
        (h4c2_analyticAt_vec2 analyticAt_id analyticAt_const)
    have hdiff_loc : DifferentiableAt ℂ (fun w1 : ℂ => (g w1)⁻¹ * deriv g w1) z1 :=
      ((hg_an.inv (hR_ne ![z1, z2] hz0_N)).mul hg_an.deriv).differentiableAt
    refine hdiff_loc.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun w1 : ℂ => (![w1, z2] : H3ModQ)) z1 :=
      (continuous_pi fun k => by fin_cases k; exact continuous_id; exact continuous_const).continuousAt
    filter_upwards [hc (hNzo.mem_nhds hz0_N)] with w1 hw1
    exact (hω_eq ![w1, z2] hw1).1
  have hω2_diff : ∀ ab1 ab2 z1, Differentiable ℂ (fun z2 : ℂ => ω2 ab1 ab2 (z1, z2)) := by
    intro ab1 ab2 z1 z2
    let t := cov ab1 ab2 (z1, z2); let ht := hcov ab1 ab2 (z1, z2)
    have hp_eq : p1p1Coord (ab1, ab2) (O2.modPatch t.2.1) (z1, z2) = t.2.2 :=
      (h4c2_p1p1Coord_of_same ht.2.1).2.2
    obtain ⟨N_z, hNzo, hz0_N, hR_an, hR_ne, hω_eq⟩ :=
      hω_local ab1 ab2 t.1 t.2.1 ht.1 t.2.2 ht.2.2 (z1, z2) (by rw [hp_eq]; exact ht.2.1)
        (by
          have h1 : p1p1H3 (ab1, ab2) (O2.modPatch t.2.1) ![z1, z2] = ![t.2.2.1, t.2.2.2] := by
            funext k; fin_cases k <;> [exact congrArg Prod.fst hp_eq; exact congrArg Prod.snd hp_eq]
          rw [h1]; exact Metric.mem_ball_self (hpkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1)
    let g : ℂ → ℂ := fun w2 => ratioRaw t.1 t.2.1 ht.1 t.2.2 ht.2.2 (p1p1H3 (ab1, ab2) (O2.modPatch t.2.1) ![z1, w2])
    have hg_an : AnalyticAt ℂ g z2 :=
      (hR_an ![z1, z2] hz0_N).comp (f := fun w2 : ℂ => (![z1, w2] : H3ModQ))
        (h4c2_analyticAt_vec2 analyticAt_const analyticAt_id)
    have hdiff_loc : DifferentiableAt ℂ (fun w2 : ℂ => (g w2)⁻¹ * deriv g w2) z2 :=
      ((hg_an.inv (hR_ne ![z1, z2] hz0_N)).mul hg_an.deriv).differentiableAt
    refine hdiff_loc.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun w2 : ℂ => (![z1, w2] : H3ModQ)) z2 :=
      (continuous_pi fun k => by fin_cases k; exact continuous_const; exact continuous_id).continuousAt
    filter_upwards [hc (hNzo.mem_nhds hz0_N)] with w2 hw2
    exact (hω_eq ![z1, w2] hw2).2
  have hω1_trans : ∀ (a b : Bool) (z2 z1 : ℂ), z1 ≠ 0 →
      ω1 a b (z1, z2) = -(z1 ^ 2)⁻¹ * ω1 (!a) b (z1⁻¹, z2) := by
    intro a b z2 z1 hz1
    let t := cov a b (z1, z2); let ht := hcov a b (z1, z2)
    have hp_a : p1p1Coord (a, b) (O2.modPatch t.2.1) (z1, z2) = t.2.2 := (h4c2_p1p1Coord_of_same ht.2.1).2.2
    have hsame_ab : P1P1Same (!a) b (z1⁻¹, z2) a b (z1, z2) :=
      ⟨Or.inr ⟨by cases a <;> decide, inv_ne_zero hz1, (inv_inv z1).symm⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hsame_not : P1P1Same (!a) b (z1⁻¹, z2) (O2.modPatch t.2.1).1 (O2.modPatch t.2.1).2 t.2.2 :=
      h4c2_p1p1Same_trans hsame_ab ht.2.1
    have hp_na : p1p1Coord (!a, b) (O2.modPatch t.2.1) (z1⁻¹, z2) = t.2.2 :=
      (h4c2_p1p1Coord_of_same hsame_not).2.2
    have hball_a : p1p1H3 (a, b) (O2.modPatch t.2.1) ![z1, z2] ∈
        Metric.ball ![t.2.2.1, t.2.2.2] (pkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1 := by
      have h1 : p1p1H3 (a, b) (O2.modPatch t.2.1) ![z1, z2] = ![t.2.2.1, t.2.2.2] := by
        funext k; fin_cases k <;> [exact congrArg Prod.fst hp_a; exact congrArg Prod.snd hp_a]
      rw [h1]; exact Metric.mem_ball_self (hpkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1
    have hball_na : p1p1H3 (!a, b) (O2.modPatch t.2.1) ![z1⁻¹, z2] ∈
        Metric.ball ![t.2.2.1, t.2.2.2] (pkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1 := by
      have h1 : p1p1H3 (!a, b) (O2.modPatch t.2.1) ![z1⁻¹, z2] = ![t.2.2.1, t.2.2.2] := by
        funext k; fin_cases k <;> [exact congrArg Prod.fst hp_na; exact congrArg Prod.snd hp_na]
      rw [h1]; exact Metric.mem_ball_self (hpkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1
    obtain ⟨Na, _, hza, _, _, hωa⟩ := hω_local a b t.1 t.2.1 ht.1 t.2.2 ht.2.2 (z1, z2)
      (by rw [hp_a]; exact ht.2.1) hball_a
    obtain ⟨Nna, _, hzna, hRna_an, _, hωna⟩ := hω_local (!a) b t.1 t.2.1 ht.1 t.2.2 ht.2.2 (z1⁻¹, z2)
      (by rw [hp_na]; exact hsame_not) hball_na
    let fa : ℂ → ℂ := fun w => ratioRaw t.1 t.2.1 ht.1 t.2.2 ht.2.2 (p1p1H3 (a, b) (O2.modPatch t.2.1) ![w, z2])
    let fna : ℂ → ℂ := fun s => ratioRaw t.1 t.2.1 ht.1 t.2.2 ht.2.2 (p1p1H3 (!a, b) (O2.modPatch t.2.1) ![s, z2])
    have hev_inv : fa =ᶠ[𝓝 z1] fun w => fna w⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
      have h1 : p1p1H3 (a, b) (O2.modPatch t.2.1) ![w, z2] = p1p1H3 (!a, b) (O2.modPatch t.2.1) ![w⁻¹, z2] := by
        funext k; fin_cases k
        · change p1FactorCoord a (O2.modPatch t.2.1).1 w = p1FactorCoord (!a) (O2.modPatch t.2.1).1 w⁻¹
          cases a <;> cases (O2.modPatch t.2.1).1 <;> simp [p1FactorCoord, inv_inv]
        · rfl
      dsimp only [fa, fna]; rw [h1]
    have hfna_diff : DifferentiableAt ℂ fna z1⁻¹ :=
      ((hRna_an ![z1⁻¹, z2] hzna).comp (f := fun s : ℂ => (![s, z2] : H3ModQ))
        (h4c2_analyticAt_vec2 analyticAt_id analyticAt_const)).differentiableAt
    have hderiv : deriv fa z1 = -(z1 ^ 2)⁻¹ * deriv fna z1⁻¹ := by
      rw [hev_inv.deriv_eq]
      have hcomp := hfna_diff.hasDerivAt.comp z1 (hasDerivAt_inv hz1)
      change deriv (fna ∘ Inv.inv) z1 = _; rw [hcomp.deriv]; ring
    have hval : fa z1 = fna z1⁻¹ := hev_inv.eq_of_nhds
    have h1 := (hωa ![z1, z2] hza).1
    have h2 := (hωna ![z1⁻¹, z2] hzna).1
    change ω1 a b (z1, z2) = (fa z1)⁻¹ * deriv fa z1 at h1
    change ω1 (!a) b (z1⁻¹, z2) = (fna z1⁻¹)⁻¹ * deriv fna z1⁻¹ at h2
    rw [h1, h2, hval, hderiv]; ring
  have hω1_zero : ∀ ab1 ab2 z, ω1 ab1 ab2 z = 0 := fun ab1 ab2 ⟨z1, z2⟩ =>
    hC2a.1.2.2 (fun w => ω1 ab1 ab2 (w, z2)) (fun w => ω1 (!ab1) ab2 (w, z2))
      (hω1_diff ab1 ab2 z2) (hω1_diff (!ab1) ab2 z2)
      (fun w hw => hω1_trans ab1 ab2 z2 w hw) z1
  have hω2_trans : ∀ (a b : Bool) (z1 z2 : ℂ), z2 ≠ 0 →
      ω2 a b (z1, z2) = -(z2 ^ 2)⁻¹ * ω2 a (!b) (z1, z2⁻¹) := by
    intro a b z1 z2 hz2
    let t := cov a b (z1, z2); let ht := hcov a b (z1, z2)
    have hp_b : p1p1Coord (a, b) (O2.modPatch t.2.1) (z1, z2) = t.2.2 := (h4c2_p1p1Coord_of_same ht.2.1).2.2
    have hsame_nb : P1P1Same a (!b) (z1, z2⁻¹) a b (z1, z2) :=
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by cases b <;> decide, inv_ne_zero hz2, (inv_inv z2).symm⟩⟩
    have hsame_not : P1P1Same a (!b) (z1, z2⁻¹) (O2.modPatch t.2.1).1 (O2.modPatch t.2.1).2 t.2.2 :=
      h4c2_p1p1Same_trans hsame_nb ht.2.1
    have hp_nb : p1p1Coord (a, !b) (O2.modPatch t.2.1) (z1, z2⁻¹) = t.2.2 :=
      (h4c2_p1p1Coord_of_same hsame_not).2.2
    have hball_b : p1p1H3 (a, b) (O2.modPatch t.2.1) ![z1, z2] ∈
        Metric.ball ![t.2.2.1, t.2.2.2] (pkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1 := by
      have h1 : p1p1H3 (a, b) (O2.modPatch t.2.1) ![z1, z2] = ![t.2.2.1, t.2.2.2] := by
        funext k; fin_cases k <;> [exact congrArg Prod.fst hp_b; exact congrArg Prod.snd hp_b]
      rw [h1]; exact Metric.mem_ball_self (hpkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1
    have hball_nb : p1p1H3 (a, !b) (O2.modPatch t.2.1) ![z1, z2⁻¹] ∈
        Metric.ball ![t.2.2.1, t.2.2.2] (pkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1 := by
      have h1 : p1p1H3 (a, !b) (O2.modPatch t.2.1) ![z1, z2⁻¹] = ![t.2.2.1, t.2.2.2] := by
        funext k; fin_cases k <;> [exact congrArg Prod.fst hp_nb; exact congrArg Prod.snd hp_nb]
      rw [h1]; exact Metric.mem_ball_self (hpkg t.1 t.2.1 ht.1 t.2.2 ht.2.2).1
    obtain ⟨Nb, _, hzb, _, _, hωb⟩ := hω_local a b t.1 t.2.1 ht.1 t.2.2 ht.2.2 (z1, z2)
      (by rw [hp_b]; exact ht.2.1) hball_b
    obtain ⟨Nnb, _, hznb, hRnb_an, _, hωnb⟩ := hω_local a (!b) t.1 t.2.1 ht.1 t.2.2 ht.2.2 (z1, z2⁻¹)
      (by rw [hp_nb]; exact hsame_not) hball_nb
    let fb : ℂ → ℂ := fun w => ratioRaw t.1 t.2.1 ht.1 t.2.2 ht.2.2 (p1p1H3 (a, b) (O2.modPatch t.2.1) ![z1, w])
    let fnb : ℂ → ℂ := fun s => ratioRaw t.1 t.2.1 ht.1 t.2.2 ht.2.2 (p1p1H3 (a, !b) (O2.modPatch t.2.1) ![z1, s])
    have hev_inv : fb =ᶠ[𝓝 z2] fun w => fnb w⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hz2] with w hw
      have h1 : p1p1H3 (a, b) (O2.modPatch t.2.1) ![z1, w] = p1p1H3 (a, !b) (O2.modPatch t.2.1) ![z1, w⁻¹] := by
        funext k; fin_cases k
        · rfl
        · change p1FactorCoord b (O2.modPatch t.2.1).2 w = p1FactorCoord (!b) (O2.modPatch t.2.1).2 w⁻¹
          cases b <;> cases (O2.modPatch t.2.1).2 <;> simp [p1FactorCoord, inv_inv]
      dsimp only [fb, fnb]; rw [h1]
    have hfnb_diff : DifferentiableAt ℂ fnb z2⁻¹ :=
      ((hRnb_an ![z1, z2⁻¹] hznb).comp (f := fun s : ℂ => (![z1, s] : H3ModQ))
        (h4c2_analyticAt_vec2 analyticAt_const analyticAt_id)).differentiableAt
    have hderiv : deriv fb z2 = -(z2 ^ 2)⁻¹ * deriv fnb z2⁻¹ := by
      rw [hev_inv.deriv_eq]
      have hcomp := hfnb_diff.hasDerivAt.comp z2 (hasDerivAt_inv hz2)
      change deriv (fnb ∘ Inv.inv) z2 = _; rw [hcomp.deriv]; ring
    have hval : fb z2 = fnb z2⁻¹ := hev_inv.eq_of_nhds
    have h1 := (hωb ![z1, z2] hzb).2
    have h2 := (hωnb ![z1, z2⁻¹] hznb).2
    change ω2 a b (z1, z2) = (fb z2)⁻¹ * deriv fb z2 at h1
    change ω2 a (!b) (z1, z2⁻¹) = (fnb z2⁻¹)⁻¹ * deriv fnb z2⁻¹ at h2
    rw [h1, h2, hval, hderiv]; ring
  have hω2_zero : ∀ ab1 ab2 z, ω2 ab1 ab2 z = 0 := fun ab1 ab2 ⟨z1, z2⟩ =>
    hC2a.1.2.2 (fun w => ω2 ab1 ab2 (z1, w)) (fun w => ω2 ab1 (!ab2) (z1, w))
      (hω2_diff ab1 ab2 z1) (hω2_diff ab1 (!ab2) z1) (fun w hw => hω2_trans ab1 ab2 z1 w hw) z2
  -- Deduce ratioRaw is constant on every local convex ball
  have hratio_const : ∀ i j hA q0' hd,
      ∀ u ∈ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1,
        ratioRaw i j hA q0' hd u = ratioRaw i j hA q0' hd ![q0'.1, q0'.2] := by
    intro i j hA q0' hd u hu
    let d := pkg i j hA q0' hd
    let τ := O2.modPatch j
    have hp_id : ∀ v : H3ModQ, p1p1H3 (τ.1, τ.2) (O2.modPatch j) v = v := fun v => funext fun k => by
      fin_cases k <;> simp [τ, p1p1H3, p1p1Coord, p1FactorCoord]
    have hfd_zero : ∀ v ∈ Metric.ball ![q0'.1, q0'.2] d.1,
        fderivWithin ℂ (ratioRaw i j hA q0' hd) (Metric.ball ![q0'.1, q0'.2] d.1) v = 0 := by
      intro v hv
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hv]
      have hdiff_v : DifferentiableAt ℂ (ratioRaw i j hA q0' hd) v :=
        ((hratio_an_ne i j hA q0' hd).1 v hv).differentiableAt
      have hv_eq : (![v 0, v 1] : H3ModQ) = v := funext fun k => by fin_cases k <;> rfl
      obtain ⟨N_z, _, hv_N, _, _, hω_eq⟩ := hω_local τ.1 τ.2 i j hA q0' hd (v 0, v 1)
        (h4c2_p1p1Same_p1p1Coord (fun h => absurd rfl h) (fun h => absurd rfl h))
        (by rw [hp_id, hv_eq]; exact hv)
      have h1 := (hω_eq ![v 0, v 1] hv_N).1
      have h2 := (hω_eq ![v 0, v 1] hv_N).2
      dsimp only at h1 h2
      simp only [hp_id, hv_eq] at h1 h2
      rw [hω1_zero τ.1 τ.2 (v 0, v 1)] at h1
      rw [hω2_zero τ.1 τ.2 (v 0, v 1)] at h2
      have hne_v := (hratio_an_ne i j hA q0' hd).2 v hv
      have hd1 : deriv (fun w1 : ℂ => ratioRaw i j hA q0' hd ![w1, v 1]) (v 0) = 0 :=
        (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero hne_v)
      have hd2 : deriv (fun w2 : ℂ => ratioRaw i j hA q0' hd ![v 0, w2]) (v 1) = 0 :=
        (mul_eq_zero.mp h2.symm).resolve_left (inv_ne_zero hne_v)
      have hlin1 : HasDerivAt (fun w1 : ℂ => (![w1, v 1] : H3ModQ)) ![1, 0] (v 0) := by
        have heq : (fun w1 : ℂ => (![w1, v 1] : H3ModQ)) = fun w1 => w1 • (![1, 0] : H3ModQ) + (![0, v 1] : H3ModQ) :=
          funext fun w1 => funext fun k => by fin_cases k <;> simp
        rw [heq]
        simpa using ((hasDerivAt_id (v 0)).smul_const (![1, 0] : H3ModQ)).add_const (![0, v 1] : H3ModQ)
      have hlin2 : HasDerivAt (fun w2 : ℂ => (![v 0, w2] : H3ModQ)) ![0, 1] (v 1) := by
        have heq : (fun w2 : ℂ => (![v 0, w2] : H3ModQ)) = fun w2 => w2 • (![0, 1] : H3ModQ) + (![v 0, 0] : H3ModQ) :=
          funext fun w2 => funext fun k => by fin_cases k <;> simp
        rw [heq]
        simpa using ((hasDerivAt_id (v 1)).smul_const (![0, 1] : H3ModQ)).add_const (![v 0, 0] : H3ModQ)
      have hdiff_v' : DifferentiableAt ℂ (ratioRaw i j hA q0' hd) ![v 0, v 1] := by rwa [hv_eq]
      have hf1 : fderiv ℂ (ratioRaw i j hA q0' hd) v ![1, 0] = 0 := by
        have hc := (hdiff_v'.hasFDerivAt.comp_hasDerivAt (v 0) hlin1).deriv
        rw [hv_eq] at hc
        simpa [Function.comp_def, hd1] using hc.symm
      have hf2 : fderiv ℂ (ratioRaw i j hA q0' hd) v ![0, 1] = 0 := by
        have hc := (hdiff_v'.hasFDerivAt.comp_hasDerivAt (v 1) hlin2).deriv
        rw [hv_eq] at hc
        simpa [Function.comp_def, hd2] using hc.symm
      ext w
      have hw_dec : w = w 0 • (![1, 0] : H3ModQ) + w 1 • (![0, 1] : H3ModQ) :=
        funext fun k => by fin_cases k <;> simp
      rw [hw_dec, map_add, map_smul, map_smul, hf1, hf2]; simp
    exact (convex_ball (![q0'.1, q0'.2] : H3ModQ) d.1).is_const_of_fderivWithin_eq_zero
      (fun v hv => ((hratio_an_ne i j hA q0' hd).1 v hv).differentiableAt.differentiableWithinAt)
      hfd_zero hu (Metric.mem_ball_self (hpkg i j hA q0' hd).1)
  exact ⟨hratio_an_ne, hratio_const⟩

private theorem h4c2_glue_Fnorm_props
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {Allowed : ι → κ → Prop} {c_frame : ℂ}
    (hStd2' : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (hkOp : ∀ i j, Allowed i j →
      f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j) (opCompPhaseMap O1 h i j))
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (hpkg : ∀ i j hA q0' hd, H4C2LocalPkgSpec O1 O2 h kOp i j q0' (pkg i j hA q0' hd))
    (hratio_an_ne : ∀ i j hA q0' hd,
      let d := pkg i j hA q0' hd
      AnalyticOnNhd ℂ (h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd)
        (Metric.ball ![q0'.1, q0'.2] d.1) ∧
      ∀ u ∈ Metric.ball ![q0'.1, q0'.2] d.1,
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u ≠ 0)
    (hratio_const : ∀ i j hA q0' hd, ∀ u ∈ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1,
      h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u =
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd ![q0'.1, q0'.2]) :
    let x2 := h.base 0
    let F_norm := h4c2_glue_Fnorm O1 O2 h Allowed c_frame pkg
    let FInv_norm := h4c2_glue_FInvNorm O1 O2 h Allowed c_frame pkg
    (∀ i j hA q0' hd, ∀ u ∈ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1,
      let χ := (pkg i j hA q0' hd).2.2.2.2.1
      opModPrincipal 0 (F_norm i j hA q0' hd opModGen0) (u 0, u 1) 1 *
        (O1.coneFrame 0 * O1.skyFrame 0 i (χ u 0, χ u 1)) *
        h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ u 0, χ u 1)) i) /
        (c_frame * O2.skyFrame x2 j (u 0, u 1)) = 1) ∧
    (∀ i j hA q0' hd, ∀ u ∈ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1,
      opModPrincipal 0 (F_norm i j hA q0' hd opModGen0) (u 0, u 1) 1 ≠ 0) ∧
    (∀ i j hA q0' hd,
      let d := pkg i j hA q0' hd
      ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ d.2.1 → IsOpen V2 → V2 ⊆ Metric.ball ![q0'.1, q0'.2] d.1 →
        Set.MapsTo d.2.2.2.2.1 V2 V1 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
        let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
        (∀ d0 m1 m2, opModIsAnalytic d0 W1 m1 → opModIsAnalytic d0 W1 m2 →
          opModEqOn W1 m1 m2 → opModEqOn W2 (F_norm i j hA q0' hd m1) (F_norm i j hA q0' hd m2)) ∧
        (∀ d0 m1 m2, opModIsAnalytic d0 W1 m1 → opModIsAnalytic d0 W1 m2 →
          opModEqOn W2 (F_norm i j hA q0' hd (opModAdd m1 m2))
            (opModAdd (F_norm i j hA q0' hd m1) (F_norm i j hA q0' hd m2))) ∧
        (∀ d0 (c : ℂ) v, opModIsAnalytic d0 W1 v →
          opModEqOn W2 (F_norm i j hA q0' hd (opModSmul c v)) (opModSmul c (F_norm i j hA q0' hd v))) ∧
        (∀ d0 v, opModIsAnalytic d0 W1 v → opModIsAnalytic d0 W2 (F_norm i j hA q0' hd v)) ∧
        (∀ (U1 U2 : Set F1PhasePt),
          OpModDomLiftsInto O1 0 i U1 W1 → OpModDomLiftsInto O2 x2 j U2 W2 →
          U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
          ∀ m d0 P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d0 W1 v →
            opModEqOn W2 (F_norm i j hA q0' hd (O1.modAct 0 i P v))
              (O2.modAct x2 j (kOp i j P) (F_norm i j hA q0' hd v)))) ∧
    (∀ i j hA q0' hd,
      let d := pkg i j hA q0' hd
      ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ d.2.1 → IsOpen V2 → V2 ⊆ Metric.ball ![q0'.1, q0'.2] d.1 →
        Set.MapsTo d.2.2.2.2.2 V1 V2 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
        let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
        (∀ d0 m1 m2, opModIsAnalytic d0 W2 m1 → opModIsAnalytic d0 W2 m2 →
          opModEqOn W2 m1 m2 → opModEqOn W1 (FInv_norm i j hA q0' hd m1) (FInv_norm i j hA q0' hd m2)) ∧
        (∀ d0 m1 m2, opModIsAnalytic d0 W2 m1 → opModIsAnalytic d0 W2 m2 →
          opModEqOn W1 (FInv_norm i j hA q0' hd (opModAdd m1 m2))
            (opModAdd (FInv_norm i j hA q0' hd m1) (FInv_norm i j hA q0' hd m2))) ∧
        (∀ d0 (c : ℂ) v, opModIsAnalytic d0 W2 v →
          opModEqOn W1 (FInv_norm i j hA q0' hd (opModSmul c v)) (opModSmul c (FInv_norm i j hA q0' hd v))) ∧
        (∀ d0 v, opModIsAnalytic d0 W2 v → opModIsAnalytic d0 W1 (FInv_norm i j hA q0' hd v))) ∧
    (∀ i j hA q0' hd,
      let d := pkg i j hA q0' hd
      ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ d.2.1 → IsOpen V2 → V2 ⊆ Metric.ball ![q0'.1, q0'.2] d.1 →
        Set.MapsTo d.2.2.2.2.1 V2 V1 → Set.MapsTo d.2.2.2.2.2 V1 V2 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
        let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
        (∀ d0 v, opModIsAnalytic d0 W1 v → opModEqOn W1 (FInv_norm i j hA q0' hd (F_norm i j hA q0' hd v)) v) ∧
        (∀ d0 w, opModIsAnalytic d0 W2 w → opModEqOn W2 (F_norm i j hA q0' hd (FInv_norm i j hA q0' hd w)) w)) := by
  intro x2 F_norm FInv_norm
  have hStd2_smulV := hStd2'.2.2.2.2.2.2.2.2.2.2.2.1
  let ratioRaw := h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg
  let c0 := fun i j hA q0' hd => ratioRaw i j hA q0' hd ![q0'.1, q0'.2]
  have hc0_ne : ∀ i j hA q0' hd, c0 i j hA q0' hd ≠ 0 :=
    fun i j hA q0' hd => (hratio_an_ne i j hA q0' hd).2 _ (Metric.mem_ball_self (hpkg i j hA q0' hd).1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hA q0' hd u hu
    have hrc := hratio_const i j hA q0' hd u hu
    have hrew : opModPrincipal 0 (F_norm i j hA q0' hd opModGen0) (u 0, u 1) 1 *
          (O1.coneFrame 0 * O1.skyFrame 0 i ((pkg i j hA q0' hd).2.2.2.2.1 u 0, (pkg i j hA q0' hd).2.2.2.2.1 u 1)) *
          h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2
            ((pkg i j hA q0' hd).2.2.2.2.1 u 0, (pkg i j hA q0' hd).2.2.2.2.1 u 1)) i) /
          (c_frame * O2.skyFrame (h.base 0) j (u 0, u 1)) =
        (c0 i j hA q0' hd)⁻¹ * ratioRaw i j hA q0' hd u := by
      simp only [F_norm, h4c2_glue_Fnorm, opModPrincipal, opModSmul, ratioRaw, h4c2_glue_ratioRaw, c0]
      ring
    change opModPrincipal 0 (F_norm i j hA q0' hd opModGen0) (u 0, u 1) 1 *
        (O1.coneFrame 0 * O1.skyFrame 0 i ((pkg i j hA q0' hd).2.2.2.2.1 u 0, (pkg i j hA q0' hd).2.2.2.2.1 u 1)) *
        h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2
          ((pkg i j hA q0' hd).2.2.2.2.1 u 0, (pkg i j hA q0' hd).2.2.2.2.1 u 1)) i) /
        (c_frame * O2.skyFrame (h.base 0) j (u 0, u 1)) = 1
    rw [hrew]; dsimp only [ratioRaw]; rw [hrc, inv_mul_cancel₀ (hc0_ne i j hA q0' hd)]
  · exact fun i j hA q0' hd u hu => mul_ne_zero (inv_ne_zero (hc0_ne i j hA q0' hd))
      ((hpkg i j hA q0' hd).2.2.2.2.2.2.2.2.2.1 u hu)
  · intro i j hA q0' hd d V1 V2 hV1o hV1 hV2o hV2 hmap W1 W2
    have hF := (hpkg i j hA q0' hd).2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 hV1o hV1 hV2o hV2 hmap
    refine ⟨fun d0 m1 m2 h1 h2 heq k pt hpt => by simp only [F_norm, h4c2_glue_Fnorm, opModSmul, hF.1 d0 m1 m2 h1 h2 heq k pt hpt],
      fun d0 m1 m2 h1 h2 k pt hpt => by simp only [F_norm, h4c2_glue_Fnorm, opModSmul, opModAdd, hF.2.1 d0 m1 m2 h1 h2 k pt hpt]; ring,
      fun d0 c v hv k pt hpt => by simp only [F_norm, h4c2_glue_Fnorm, opModSmul, hF.2.2.1 d0 c v hv k pt hpt]; ring,
      fun d0 v hv => h4c2_opModIsAnalytic_smul _ (hF.2.2.2.1 d0 v hv),
      fun U1 U2 hL1 hL2 hU2s hmapU m d0 P v hP hv =>
        h4c2_opModEqOn_trans
          (fun k pt hpt => by simp only [F_norm, h4c2_glue_Fnorm, opModSmul, hF.2.2.2.2 U1 U2 hL1 hL2 hU2s hmapU m d0 P v hP hv k pt hpt])
          (h4c2_opModEqOn_symm (hStd2_smulV j U2 W2 m d0 _ (kOp i j P) _ hL2
            ((hkOp i j hA U1 U2 hL1.1 hL1.2.1 hL1.2.2.1 hL2.1 hL2.2.1 hU2s hmapU).2.2.2.2.1 m P hP).1
            (hF.2.2.2.1 d0 v hv)))⟩
  · intro i j hA q0' hd d V1 V2 hV1o hV1 hV2o hV2 hmap W1 W2
    have hFI := (hpkg i j hA q0' hd).2.2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 hV1o hV1 hV2o hV2 hmap
    exact ⟨fun d0 m1 m2 h1 h2 heq k pt hpt => by simp only [FInv_norm, h4c2_glue_FInvNorm, opModSmul, hFI.1 d0 m1 m2 h1 h2 heq k pt hpt],
      fun d0 m1 m2 h1 h2 k pt hpt => by simp only [FInv_norm, h4c2_glue_FInvNorm, opModSmul, opModAdd, hFI.2.1 d0 m1 m2 h1 h2 k pt hpt]; ring,
      fun d0 c v hv k pt hpt => by simp only [FInv_norm, h4c2_glue_FInvNorm, opModSmul, hFI.2.2.1 d0 c v hv k pt hpt]; ring,
      fun d0 v hv => h4c2_opModIsAnalytic_smul _ (hFI.2.2.2 d0 v hv)⟩
  · intro i j hA q0' hd d V1 V2 hV1o hV1 hV2o hV2 hmapF hmapI W1 W2
    have hF := (hpkg i j hA q0' hd).2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 hV1o hV1 hV2o hV2 hmapF
    have hFI := (hpkg i j hA q0' hd).2.2.2.2.2.2.2.2.2.2.2.2.1 V1 V2 hV1o hV1 hV2o hV2 hmapI
    have hI := (hpkg i j hA q0' hd).2.2.2.2.2.2.2.2.2.2.2.2.2 V1 V2 hV1o hV1 hV2o hV2 hmapF hmapI
    refine ⟨fun d0 v hv k pt hpt => ?_, fun d0 w hw k pt hpt => ?_⟩
    · have h1 := hFI.2.2.1 d0 (c0 i j hA q0' hd)⁻¹ _ (hF.2.2.2.1 d0 v hv) k pt hpt
      have h2 := hI.1 d0 v hv k pt hpt
      change c0 i j hA q0' hd * d.2.2.2.1 (opModSmul (c0 i j hA q0' hd)⁻¹ (d.2.2.1 v)) k pt.1 pt.2 = v k pt.1 pt.2
      rw [h1]; change c0 i j hA q0' hd * ((c0 i j hA q0' hd)⁻¹ * _) = _; rw [mul_inv_cancel_left₀ (hc0_ne _ _ _ _ _), h2]
    · have h1 := hF.2.2.1 d0 (c0 i j hA q0' hd) _ (hFI.2.2.2 d0 w hw) k pt hpt
      have h2 := hI.2 d0 w hw k pt hpt
      change (c0 i j hA q0' hd)⁻¹ * d.2.2.1 (opModSmul (c0 i j hA q0' hd) (d.2.2.2.1 w)) k pt.1 pt.2 = w k pt.1 pt.2
      rw [h1]; change (c0 i j hA q0' hd)⁻¹ * (c0 i j hA q0' hd * _) = _; rw [inv_mul_cancel_left₀ (hc0_ne _ _ _ _ _), h2]

private theorem h4c2_glue_loc_rep
    (hOverlap : T_h_4c2b_local_overlap_comparison_v1)
    (_hG1 : T_g_1_local_model_v1)
    (_hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (_hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (_hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {Allowed : ι → κ → Prop} {c_frame : ℂ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
    (hStd1' : OpIsLocallyStandardModuleAtV2 O1 0)
    (hStd2' : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (_hcf1_ne : O1.coneFrame 0 ≠ 0) (_hcframe_ne : c_frame ≠ 0)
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
    (hkOp : ∀ i j, Allowed i j →
      f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j) (opCompPhaseMap O1 h i j))
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (hpkg : ∀ i j hA q0' hd, H4C2LocalPkgSpec O1 O2 h kOp i j q0' (pkg i j hA q0' hd))
    (hratio_an_ne : ∀ i j hA q0' hd,
      let d := pkg i j hA q0' hd
      AnalyticOnNhd ℂ (h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd)
        (Metric.ball ![q0'.1, q0'.2] d.1) ∧
      ∀ u ∈ Metric.ball ![q0'.1, q0'.2] d.1,
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u ≠ 0)
    (hratio_const : ∀ i j hA q0' hd, ∀ u ∈ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1,
      h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u =
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd ![q0'.1, q0'.2]) :
    let F_norm := h4c2_glue_Fnorm O1 O2 h Allowed c_frame pkg
    let FInv_norm := h4c2_glue_FInvNorm O1 O2 h Allowed c_frame pkg
    let FMod := h4c2_glue_FMod O1 O2 h Allowed c_frame pkg
    let FModInv := h4c2_glue_FModInv O1 O2 h Allowed c_frame pkg
    (∀ i j (hA : Allowed i j) W_src W_tgt, OpCompModPair O1 O2 h i j W_src W_tgt →
      ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ W_tgt →
      ∃ (B_s B_t : Set H3ModQ) (hd : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j),
        IsOpen B_s ∧ IsOpen B_t ∧ (![q0'.1, q0'.2] : H3ModQ) ∈ B_t ∧
        B_s ⊆ (pkg i j hA q0' hd).2.1 ∧ B_t ⊆ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1 ∧
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s ∧ pt.2 ≠ 0} ⊆ W_src ∧
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} ⊆ W_tgt ∧
        Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.1 B_t B_s ∧
        Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.2 B_s B_t ∧
        ∀ d0 v, opModIsAnalytic d0 W_src v →
          opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
            (FMod i j v) (F_norm i j hA q0' hd v)) ∧
    (∀ i j (hA : Allowed i j) W_src W_tgt, OpCompModBiPair O1 O2 h i j W_src W_tgt →
      ∀ q0 : ℂ × ℂ, (q0, (1 : ℂ)) ∈ W_src →
      ∃ (q0' : ℂ × ℂ) (B_s B_t : Set H3ModQ) (hd : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j),
        IsOpen B_s ∧ IsOpen B_t ∧ (![q0.1, q0.2] : H3ModQ) ∈ B_s ∧ (![q0'.1, q0'.2] : H3ModQ) ∈ B_t ∧
        B_s ⊆ (pkg i j hA q0' hd).2.1 ∧ B_t ⊆ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1 ∧
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s ∧ pt.2 ≠ 0} ⊆ W_src ∧
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} ⊆ W_tgt ∧
        Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.1 B_t B_s ∧
        Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.2 B_s B_t ∧
        (∀ d0 v, opModIsAnalytic d0 W_src v →
          opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (FMod i j v) (F_norm i j hA q0' hd v)) ∧
        (∀ d0 w, opModIsAnalytic d0 W_tgt w →
          opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s ∧ pt.2 ≠ 0} (FModInv i j w) (FInv_norm i j hA q0' hd w))) := by
  intro F_norm FInv_norm FMod FModInv
  let x2 := h.base 0
  obtain ⟨hFnorm_princ, hFnorm_ne, hFnorm_p, hFInv_norm_p, hInv_norm_p⟩ :=
    h4c2_glue_Fnorm_props hStd2' hkOp pkg hpkg hratio_an_ne hratio_const
  -- Key local representation: on any OpCompModPair, FMod agrees locally with F_norm
  have hFMod_loc : ∀ i j (hA : Allowed i j) W_src W_tgt, OpCompModPair O1 O2 h i j W_src W_tgt →
      ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ W_tgt →
      ∃ (B_s B_t : Set H3ModQ) (hd : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j),
        IsOpen B_s ∧ IsOpen B_t ∧ (![q0'.1, q0'.2] : H3ModQ) ∈ B_t ∧
        B_s ⊆ (pkg i j hA q0' hd).2.1 ∧ B_t ⊆ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1 ∧
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s ∧ pt.2 ≠ 0} ⊆ W_src ∧
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} ⊆ W_tgt ∧
        Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.1 B_t B_s ∧
        Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.2 B_s B_t ∧
        ∀ d0 v, opModIsAnalytic d0 W_src v →
          opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
            (FMod i j v) (F_norm i j hA q0' hd v) := by
    intro i j hA W_src W_tgt hPair q0' hq0'
    have hd : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j := hPair.2.2.2.2.2.1 hq0'
    rcases hpkg i j hA q0' hd with
      ⟨hr0, hVs0o, _, hWs0s, hWt0s, hχ0_an, hχ0Inv_an, hχ0_p, hχ0Inv_p, _, _, _, _, _⟩
    obtain ⟨hVsW_o, hWs_eq, _⟩ := h4c2_opMod_conic_eq_cone hPair.1 hPair.2.1
    obtain ⟨hVtW_o, hWt_eq, _⟩ := h4c2_opMod_conic_eq_cone hPair.2.2.2.1 hPair.2.2.2.2.1
    let V_Ws : Set H3ModQ := {u | ((u 0, u 1), (1 : ℂ)) ∈ W_src}
    let V_Wt : Set H3ModQ := {u | ((u 0, u 1), (1 : ℂ)) ∈ W_tgt}
    have hq0_in_Ws : (pkg i j hA q0' hd).2.2.2.2.1 ![q0'.1, q0'.2] ∈ V_Ws := by
      obtain ⟨q_w, hqw, hmw⟩ := hPair.2.2.2.2.2.2 (q0', 1) hq0'
      have hm0 := (hχ0_p ![q0'.1, q0'.2] (Metric.mem_ball_self hr0)).2.2
      have hm1 := (hbij _ _).mp hmw; have hm2 := (hbij _ _).mp hm0
      rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩; rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
      have hs := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp2)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p2 p1 hp2V hp1V
          (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp2s) hp1s)) hfp1)
      have heq := (h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hs)).2.2
      simp only [p1p1Coord, p1FactorCoord, ↓reduceIte] at heq
      change (((pkg i j hA q0' hd).2.2.2.2.1 ![q0'.1, q0'.2] 0, (pkg i j hA q0' hd).2.2.2.2.1 ![q0'.1, q0'.2] 1), 1) ∈ W_src
      rwa [heq]
    let B_t : Set H3ModQ := {u ∈ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1 ∩ V_Wt |
      (pkg i j hA q0' hd).2.2.2.2.1 u ∈ V_Ws}
    let B_s : Set H3ModQ := {u ∈ (pkg i j hA q0' hd).2.1 ∩ V_Ws |
      (pkg i j hA q0' hd).2.2.2.2.2 u ∈ B_t}
    have hBto : IsOpen B_t :=
      (hχ0_an.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
        (Metric.isOpen_ball.inter hVtW_o) hVsW_o
    have hBso : IsOpen B_s :=
      (hχ0Inv_an.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage
        (hVs0o.inter hVsW_o) hBto
    refine ⟨B_s, B_t, hd, hBso, hBto, ⟨⟨Metric.mem_ball_self hr0, hq0'⟩, hq0_in_Ws⟩,
      fun _ h => h.1.1, fun _ h => h.1.1,
      fun pt hpt => by rw [hWs_eq]; exact ⟨hpt.1.1.2, hpt.2⟩,
      fun pt hpt => by rw [hWt_eq]; exact ⟨hpt.1.1.2, hpt.2⟩,
      fun u hu => ⟨⟨(hχ0_p u hu.1.1).1, hu.2⟩, by rw [(hχ0_p u hu.1.1).2.1]; exact hu⟩,
      fun _ h => h.2, fun d0 v hv k pt hpt => ?_⟩
    have hd_pt : (pt.1, (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j :=
      hPair.2.2.2.2.2.1 (by rw [hWt_eq]; exact ⟨hpt.1.1.2, one_ne_zero⟩)
    change (if h_ok : Allowed i j ∧ (pt.1, (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j then
      F_norm i j h_ok.1 pt.1 h_ok.2 v k pt.1 pt.2 else 0) = F_norm i j hA q0' hd v k pt.1 pt.2
    simp only [hA, hd_pt, and_self, ↓reduceDIte]
    rcases hpkg i j hA pt.1 hd_pt with
      ⟨hr_pt, hVs_pto, _, _, _, _, _, hχ_pt_p, _, _, _, _, _, _⟩
    have hχ_eq_pt : (pkg i j hA pt.1 hd_pt).2.2.2.2.1 ![pt.1.1, pt.1.2] =
        (pkg i j hA q0' hd).2.2.2.2.1 ![pt.1.1, pt.1.2] := by
      have hm1 := (hbij _ _).mp (hχ0_p _ hpt.1.1.1).2.2
      have hm2 := (hbij _ _).mp (hχ_pt_p _ (Metric.mem_ball_self hr_pt)).2.2
      rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩; rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
      have hs := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp2)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p2 p1 hp2V hp1V
          (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp2s) hp1s)) hfp1)
      have hpp := (h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hs)).2.2
      simp only [p1p1Coord, p1FactorCoord, ↓reduceIte] at hpp
      funext a; fin_cases a <;> [exact congrArg Prod.fst hpp; exact congrArg Prod.snd hpp]
    have hpeq_pt : opModPrincipal 0 (F_norm i j hA pt.1 hd_pt opModGen0) pt.1 1 =
        opModPrincipal 0 (F_norm i j hA q0' hd opModGen0) pt.1 1 := by
      have hr1 := hFnorm_princ i j hA q0' hd ![pt.1.1, pt.1.2] hpt.1.1.1
      have hr2 := hFnorm_princ i j hA pt.1 hd_pt ![pt.1.1, pt.1.2] (Metric.mem_ball_self hr_pt)
      dsimp only at hr1 hr2
      rw [hχ_eq_pt] at hr2
      rw [mul_assoc, mul_div_assoc] at hr1 hr2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr1 hr2
      have hfac_ne : (O1.coneFrame 0 * O1.skyFrame 0 i ((pkg i j hA q0' hd).2.2.2.2.1 ![pt.1.1, pt.1.2] 0,
          (pkg i j hA q0' hd).2.2.2.2.1 ![pt.1.1, pt.1.2] 1) *
          h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2
            ((pkg i j hA q0' hd).2.2.2.2.1 ![pt.1.1, pt.1.2] 0, (pkg i j hA q0' hd).2.2.2.2.1 ![pt.1.1, pt.1.2] 1)) i)) /
          (c_frame * O2.skyFrame (h.base 0) j pt.1) ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hr1; exact one_ne_zero hr1.symm
      exact mul_right_cancel₀ hfac_ne (hr2.trans hr1.symm)
    obtain ⟨Ba, _, hBao, _, _, hptb, hBa_s, _, _, _, hEq⟩ :=
      hOverlap.1 hAt1 hAt2 hSky1 hDarb1 hDarb2 hUOp1 hUOp2 hStd1' hStd2'
        hVsrc hVtgt hf hfInv hbij hunit_d hunit_c (hkOp i j hA)
        hBso hBto hVs_pto Metric.isOpen_ball
        (fun p h => hWs0s ⟨h.1.1.1, h.2⟩) (fun p h => hWt0s ⟨h.1.1.1, h.2⟩)
        (hχ0_an.mono fun _ h => h.1.1) (hχ0Inv_an.mono fun _ h => h.1.1)
        (fun u hu => ⟨⟨⟨(hχ0_p u hu.1.1).1, hu.2⟩, by rw [(hχ0_p u hu.1.1).2.1]; exact hu⟩,
          (hχ0_p u hu.1.1).2.1, (hχ0_p u hu.1.1).2.2⟩)
        (fun u hu => ⟨hu.2, (hχ0Inv_p u hu.1.1).2⟩)
        (fun u hu => ⟨(hχ_pt_p u hu).1, (hχ_pt_p u hu).2.2⟩)
        (fun V1 V2 h1 h1s h2 h2s hm => hFnorm_p i j hA q0' hd V1 V2 h1 (h1s.trans fun _ h => h.1.1) h2 (h2s.trans fun _ h => h.1.1) hm)
        (fun V1 V2 h1 h1s h2 h2s hm => hFInv_norm_p i j hA q0' hd V1 V2 h1 (h1s.trans fun _ h => h.1.1) h2 (h2s.trans fun _ h => h.1.1) hm)
        (fun V1 V2 h1 h1s h2 h2s hm1 hm2 => hInv_norm_p i j hA q0' hd V1 V2 h1 (h1s.trans fun _ h => h.1.1) h2 (h2s.trans fun _ h => h.1.1) hm1 hm2)
        (hFnorm_p i j hA pt.1 hd_pt) hpt.1 (Metric.mem_ball_self hr_pt)
        (hFnorm_ne i j hA q0' hd ![pt.1.1, pt.1.2] hpt.1.1.1) hpeq_pt
    have hBa_Ws : {p | (![p.1.1, p.1.2] : H3ModQ) ∈ Ba ∧ p.2 ≠ 0} ⊆ W_src :=
      fun p h => by rw [hWs_eq]; exact ⟨(hBa_s h.1).1.1.2, h.2⟩
    exact hEq d0 v (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBao) hBa_Ws hv) k pt ⟨hptb, hpt.2⟩
  -- Symmetric local representation for FModInv on any OpCompModBiPair
  have hFModInv_loc : ∀ i j (hA : Allowed i j) W_src W_tgt, OpCompModBiPair O1 O2 h i j W_src W_tgt →
      ∀ q0 : ℂ × ℂ, (q0, (1 : ℂ)) ∈ W_src →
      ∃ (q0' : ℂ × ℂ) (B_s B_t : Set H3ModQ) (hd : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j),
        IsOpen B_s ∧ IsOpen B_t ∧ (![q0.1, q0.2] : H3ModQ) ∈ B_s ∧ (![q0'.1, q0'.2] : H3ModQ) ∈ B_t ∧
        B_s ⊆ (pkg i j hA q0' hd).2.1 ∧ B_t ⊆ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1 ∧
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s ∧ pt.2 ≠ 0} ⊆ W_src ∧
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} ⊆ W_tgt ∧
        Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.1 B_t B_s ∧
        Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.2 B_s B_t ∧
        (∀ d0 v, opModIsAnalytic d0 W_src v →
          opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (FMod i j v) (F_norm i j hA q0' hd v)) ∧
        (∀ d0 w, opModIsAnalytic d0 W_tgt w →
          opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s ∧ pt.2 ≠ 0} (FModInv i j w) (FInv_norm i j hA q0' hd w)) := by
    intro i j hA W_src W_tgt hBi q0 hq0
    obtain ⟨q0', hq0'_Wt, hm0⟩ := hBi.2 (q0, 1) hq0
    obtain ⟨B_s, B_t, hd, hBso, hBto, hq0'_Bt, hBs_sub, hBt_sub, hBs_Ws, hBt_Wt, hmapF, hmapI, hF_eq⟩ :=
      hFMod_loc i j hA W_src W_tgt hBi.1 q0' hq0'_Wt
    have hp := hpkg i j hA q0' hd
    have hχ_q0' : (pkg i j hA q0' hd).2.2.2.2.1 ![q0'.1, q0'.2] = ![q0.1, q0.2] := by
      have hm1 := (hbij _ _).mp hm0; have hm2 := (hbij _ _).mp (hp.2.2.2.2.2.2.2.1 _ (Metric.mem_ball_self hp.1)).2.2
      rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩; rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
      have hs := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp2)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p2 p1 hp2V hp1V
          (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp2s) hp1s)) hfp1)
      have hpp := (h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hs)).2.2
      simp only [p1p1Coord, p1FactorCoord, ↓reduceIte] at hpp
      funext a; fin_cases a <;> [exact congrArg Prod.fst hpp; exact congrArg Prod.snd hpp]
    have hq0_Bs : (![q0.1, q0.2] : H3ModQ) ∈ B_s := by rw [← hχ_q0']; exact hmapF hq0'_Bt
    refine ⟨q0', B_s, B_t, hd, hBso, hBto, hq0_Bs, hq0'_Bt, hBs_sub, hBt_sub, hBs_Ws, hBt_Wt, hmapF, hmapI, hF_eq, ?_⟩
    intro d0 w hw k pt hpt
    have hpt_Ws : pt ∈ W_src := hBs_Ws hpt
    have hpt1_Ws : (pt.1, (1 : ℂ)) ∈ W_src := by
      have h1 := (hBi.1.2.1 pt hpt_Ws).2 pt.2⁻¹ (inv_ne_zero hpt.2); rwa [inv_mul_cancel₀ hpt.2] at h1
    obtain ⟨q_ex', hq_ex'_Wt, hm_ex⟩ := hBi.2 (pt.1, 1) hpt1_Ws
    have h_ok : Allowed i j ∧ ∃ q' : ℂ × ℂ, (q', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j ∧
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
          (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1)
          (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 q') :=
      ⟨hA, q_ex', hBi.1.2.2.2.2.2.1 hq_ex'_Wt, hm_ex⟩
    dsimp only [FModInv, h4c2_glue_FModInv]
    rw [dite_eq_left_of_eq_true (eq_true h_ok)]
    let q_ch' := h_ok.2.choose
    have hch_spec := h_ok.2.choose_spec
    let u_t : H3ModQ := (pkg i j hA q0' hd).2.2.2.2.2 ![pt.1.1, pt.1.2]
    have hu_t_Bt : u_t ∈ B_t := hmapI hpt.1
    have hq_ch_eq : (![q_ch'.1, q_ch'.2] : H3ModQ) = u_t := by
      have hm1 := hch_spec.2
      have hm2 := (hp.2.2.2.2.2.2.2.1 u_t (hBt_sub hu_t_Bt)).2.2
      rw [(hp.2.2.2.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hBs_sub hpt.1)).2] at hm2
      rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩; rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
      have hs := h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hfp1)
        (h4c2_atlasSame_trans hAt2 (hf.1 p1 p2 hp1V hp2V
          (h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hp1s) hp2s)) hfp2)
      have hpp := (h4c2_p1p1Coord_of_same (hSky2.2.1.1 _ _ _ _ _ _ hs)).2.2
      simp only [p1p1Coord, p1FactorCoord, ↓reduceIte] at hpp
      funext a; fin_cases a <;> [exact congrArg Prod.fst hpp; exact congrArg Prod.snd hpp]
    have hch_Wt : (q_ch', (1 : ℂ)) ∈ W_tgt := hBt_Wt ⟨by rw [hq_ch_eq]; exact hu_t_Bt, one_ne_zero⟩
    obtain ⟨B_s2, B_t2, hd2, hBs2o, hBt2o, hqch_Bt2, hBs2_s, hBt2_s, _, _, hmapF2, _, _⟩ :=
      hFMod_loc i j hA W_src W_tgt hBi.1 q_ch' hch_Wt
    let B_t12 := B_t ∩ B_t2
    let B_s12 := {u ∈ B_s ∩ B_s2 | (pkg i j hA q0' hd).2.2.2.2.2 u ∈ B_t12}
    have hBt12_o : IsOpen B_t12 := hBto.inter hBt2o
    have hBs12_o : IsOpen B_s12 :=
      (hp.2.2.2.2.2.2.1.continuousOn.mono fun _ h => hBs_sub h.1).isOpen_inter_preimage (hBso.inter hBs2o) hBt12_o
    have hu_t_12 : u_t ∈ B_t12 := ⟨hu_t_Bt, by rw [← hq_ch_eq]; exact hqch_Bt2⟩
    have hχ2_eq : ∀ u ∈ B_t12, (pkg i j hA q_ch' hd2).2.2.2.2.1 u = (pkg i j hA q0' hd).2.2.2.2.1 u := fun u hu => by
      have hm1 := (hbij _ _).mp (hp.2.2.2.2.2.2.2.1 u (hBt_sub hu.1)).2.2
      have hm2 := (hbij _ _).mp ((hpkg i j hA q_ch' hd2).2.2.2.2.2.2.2.1 u (hBt2_s hu.2)).2.2
      rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩; rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
      have hs := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp2)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p2 p1 hp2V hp1V
          (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp2s) hp1s)) hfp1)
      have hpp := (h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hs)).2.2
      simp only [p1p1Coord, p1FactorCoord, ↓reduceIte] at hpp
      funext a; fin_cases a <;> [exact congrArg Prod.fst hpp; exact congrArg Prod.snd hpp]
    have hpt_Bs2 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 := by
      have h1 := hmapF2 hu_t_12.2
      rw [hχ2_eq u_t hu_t_12, (hp.2.2.2.2.2.2.2.2.1 ![pt.1.1, pt.1.2] (hBs_sub hpt.1)).2] at h1
      exact h1
    have hpt_Bs12 : (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s12 := ⟨⟨hpt.1, hpt_Bs2⟩, hu_t_12⟩
    let B_t_m := {u ∈ B_t12 | (pkg i j hA q0' hd).2.2.2.2.1 u ∈ B_s12}
    have hBtm_o : IsOpen B_t_m :=
      (hp.2.2.2.2.2.1.continuousOn.mono fun _ h => hBt_sub h.1).isOpen_inter_preimage hBt12_o hBs12_o
    have hmapF1_m : Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.1 B_t_m B_s12 := fun _ h => h.2
    have hmapI1_m : Set.MapsTo (pkg i j hA q0' hd).2.2.2.2.2 B_s12 B_t_m := fun u hu =>
      ⟨hu.2, by rw [(hp.2.2.2.2.2.2.2.2.1 u (hBs_sub hu.1.1)).2]; exact hu⟩
    have hmapF2_m : Set.MapsTo (pkg i j hA q_ch' hd2).2.2.2.2.1 B_t_m B_s12 := fun u hu => by
      rw [hχ2_eq u hu.1]; exact hu.2
    have hmapI2_m : Set.MapsTo (pkg i j hA q_ch' hd2).2.2.2.2.2 B_s12 B_t_m := fun u hu => by
      have h1 : (pkg i j hA q_ch' hd2).2.2.2.2.2 u = (pkg i j hA q0' hd).2.2.2.2.2 u := by
        have h2 := hχ2_eq _ hu.2
        rw [(hp.2.2.2.2.2.2.2.2.1 u (hBs_sub hu.1.1)).2] at h2
        conv_lhs => rw [← h2]
        exact ((hpkg i j hA q_ch' hd2).2.2.2.2.2.2.2.1 _ (hBt2_s hu.2.2)).2.1
      rw [h1]; exact hmapI1_m hu
    let W_sm : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_s12 ∧ p.2 ≠ 0}
    let W_tm : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_t_m ∧ p.2 ≠ 0}
    have hw_m : opModIsAnalytic d0 W_tm w :=
      h4c2_opModIsAnalytic_mono (B := B_t_m) (W2 := W_tgt) (h4c2_isOpen_opCone hBtm_o)
        (fun p hp => hBt_Wt ⟨hp.1.1.1, hp.2⟩) hw
    have hFI2_m := hFInv_norm_p i j hA q_ch' hd2 B_s12 B_t_m hBs12_o (fun _ h => hBs2_s h.1.2) hBtm_o
      (fun _ h => hBt2_s h.1.2) hmapI2_m
    have hFI1_m := hFInv_norm_p i j hA q0' hd B_s12 B_t_m hBs12_o (fun _ h => hBs_sub h.1.1) hBtm_o
      (fun _ h => hBt_sub h.1.1) hmapI1_m
    have hI1_m := hInv_norm_p i j hA q0' hd B_s12 B_t_m hBs12_o (fun _ h => hBs_sub h.1.1) hBtm_o
      (fun _ h => hBt_sub h.1.1) hmapF1_m hmapI1_m
    have hI2_m := hInv_norm_p i j hA q_ch' hd2 B_s12 B_t_m hBs12_o (fun _ h => hBs2_s h.1.2) hBtm_o
      (fun _ h => hBt2_s h.1.2) hmapF2_m hmapI2_m
    have hv_an : opModIsAnalytic d0 W_sm (FInv_norm i j hA q_ch' hd2 w) := hFI2_m.2.2.2 d0 w hw_m
    have hF1_eq_F2 : opModEqOn W_tm (F_norm i j hA q0' hd (FInv_norm i j hA q_ch' hd2 w)) w := by
      have h1 : opModEqOn W_tm (F_norm i j hA q_ch' hd2 (FInv_norm i j hA q_ch' hd2 w)) w := hI2_m.2 d0 w hw_m
      have h2 : opModEqOn W_tm (F_norm i j hA q0' hd (FInv_norm i j hA q_ch' hd2 w))
          (F_norm i j hA q_ch' hd2 (FInv_norm i j hA q_ch' hd2 w)) := by
        intro k0 p hp0
        have hp_c := hpkg i j hA q_ch' hd2
        have hpeq_p : opModPrincipal 0 (F_norm i j hA q_ch' hd2 opModGen0) p.1 1 =
            opModPrincipal 0 (F_norm i j hA q0' hd opModGen0) p.1 1 := by
          have hr1 := hFnorm_princ i j hA q0' hd ![p.1.1, p.1.2] (hBt_sub hp0.1.1.1)
          have hr2 := hFnorm_princ i j hA q_ch' hd2 ![p.1.1, p.1.2] (hBt2_s hp0.1.1.2)
          dsimp only at hr1 hr2
          rw [hχ2_eq ![p.1.1, p.1.2] hp0.1.1] at hr2
          rw [mul_assoc, mul_div_assoc] at hr1 hr2
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hr1 hr2
          have hfac_ne : (O1.coneFrame 0 * O1.skyFrame 0 i ((pkg i j hA q0' hd).2.2.2.2.1 ![p.1.1, p.1.2] 0,
              (pkg i j hA q0' hd).2.2.2.2.1 ![p.1.1, p.1.2] 1) *
              h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2
                ((pkg i j hA q0' hd).2.2.2.2.1 ![p.1.1, p.1.2] 0, (pkg i j hA q0' hd).2.2.2.2.1 ![p.1.1, p.1.2] 1)) i)) /
              (c_frame * O2.skyFrame (h.base 0) j p.1) ≠ 0 := fun h0 => by
            rw [h0, mul_zero] at hr1; exact one_ne_zero hr1.symm
          exact mul_right_cancel₀ hfac_ne (hr2.trans hr1.symm)
        obtain ⟨Ba', _, hBao', _, _, hp0_Bb', hBa'_s, _, _, _, hEq'⟩ :=
          hOverlap.1 hAt1 hAt2 hSky1 hDarb1 hDarb2 hUOp1 hUOp2 hStd1' hStd2'
            hVsrc hVtgt hf hfInv hbij hunit_d hunit_c (hkOp i j hA)
            hBs12_o hBtm_o hBs12_o hBtm_o
            (fun q h => hp.2.2.2.1 ⟨hBs_sub h.1.1.1, h.2⟩) (fun q h => hp.2.2.2.2.1 ⟨hBt_sub h.1.1.1, h.2⟩)
            (hp.2.2.2.2.2.1.mono fun _ h => hBt_sub h.1.1) (hp.2.2.2.2.2.2.1.mono fun _ h => hBs_sub h.1.1)
            (fun u hu => ⟨hmapF1_m hu, (hp.2.2.2.2.2.2.2.1 u (hBt_sub hu.1.1)).2.1,
              (hp.2.2.2.2.2.2.2.1 u (hBt_sub hu.1.1)).2.2⟩)
            (fun u hu => ⟨hmapI1_m hu, (hp.2.2.2.2.2.2.2.2.1 u (hBs_sub hu.1.1)).2⟩)
            (fun u hu => ⟨hmapF2_m hu, (hp_c.2.2.2.2.2.2.2.1 u (hBt2_s hu.1.2)).2.2⟩)
            (fun V1 V2 h1 h1s h2 h2s hm => hFnorm_p i j hA q0' hd V1 V2 h1 (h1s.trans fun _ h => hBs_sub h.1.1) h2 (h2s.trans fun _ h => hBt_sub h.1.1) hm)
            (fun V1 V2 h1 h1s h2 h2s hm => hFInv_norm_p i j hA q0' hd V1 V2 h1 (h1s.trans fun _ h => hBs_sub h.1.1) h2 (h2s.trans fun _ h => hBt_sub h.1.1) hm)
            (fun V1 V2 h1 h1s h2 h2s hm1 hm2 => hInv_norm_p i j hA q0' hd V1 V2 h1 (h1s.trans fun _ h => hBs_sub h.1.1) h2 (h2s.trans fun _ h => hBt_sub h.1.1) hm1 hm2)
            (fun V1 V2 h1 h1s h2 h2s hm => hFnorm_p i j hA q_ch' hd2 V1 V2 h1 (h1s.trans fun _ h => hBs2_s h.1.2) h2 (h2s.trans fun _ h => hBt2_s h.1.2) hm)
            hp0.1 hp0.1 (hFnorm_ne i j hA q0' hd ![p.1.1, p.1.2] (hBt_sub hp0.1.1.1)) hpeq_p
        exact (hEq' d0 _ (h4c2_opModIsAnalytic_mono (B := Ba') (W2 := W_sm) (h4c2_isOpen_opCone hBao')
          (fun q h => ⟨(hBa'_s h.1).1, h.2⟩) hv_an) k0 p ⟨hp0_Bb', hp0.2⟩).symm
      exact h4c2_opModEqOn_trans h2 h1
    have hfinal := h4c2_opModEqOn_trans
      (h4c2_opModEqOn_symm (hI1_m.1 d0 _ hv_an))
      (hFI1_m.1 d0 _ _
        ((hFnorm_p i j hA q0' hd B_s12 B_t_m hBs12_o (fun _ h => hBs_sub h.1.1) hBtm_o
          (fun _ h => hBt_sub h.1.1) hmapF1_m).2.2.2.1 d0 _ hv_an)
        hw_m hF1_eq_F2)
    exact hfinal k pt ⟨hpt_Bs12, hpt.2⟩
  exact ⟨hFMod_loc, hFModInv_loc⟩

private theorem h4c2_glue_overlap_descent
    (hOverlap : T_h_4c2b_local_overlap_comparison_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    {Allowed : ι → κ → Prop} {c_frame : ℂ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
    (hOOp1 : ∀ i1 i2, IsOpen (O1.OOp i1 i2) ∧ f1IsConic (O1.OOp i1 i2) ∧ O1.OOp i1 i2 ⊆ O1.UOp i1 ∧
      Set.MapsTo f1PhaseToContact (O1.OOp i1 i2) (O1.OY i1 i2))
    (hOOp2 : ∀ j1 j2, IsOpen (O2.OOp j1 j2) ∧ f1IsConic (O2.OOp j1 j2) ∧ O2.OOp j1 j2 ⊆ O2.UOp j1 ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hSky1_OOp : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∀ i1 i2,
      AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i1 → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i2 →
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1) t ∈ O1.OOp i1 i2)
    (hSky2_OOp : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 → ∀ j1 j2,
      AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j1 → AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j2 →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1' ab2' z') j1) t' ∈ O2.OOp j1 j2)
    (hphiOp1 : ∀ i1 i2, f1IsSheafLocalOpMap (O1.UOp i2) (O1.OOp i1 i2) (O1.phiOp i1 i2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)))
    (hphiOp2 : ∀ j1 j2, f1IsSheafLocalOpMap (O2.UOp j2) (O2.OOp j1 j2) (O2.phiOp j1 j2)
      (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)))
    (hStd1' : OpIsLocallyStandardModuleAtV2 O1 0) (hLaw1 : h4HasOrder0SymbolLawAt O1 0)
    (hStd2' : OpIsLocallyStandardModuleAtV2 O2 (h.base 0)) (hLaw2 : h4HasOrder0SymbolLawAt O2 (h.base 0))
    (hcf1_ne : O1.coneFrame 0 ≠ 0) (hcframe_ne : c_frame ≠ 0)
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
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    (hkOp : ∀ i j, Allowed i j →
      f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j) (opCompPhaseMap O1 h i j))
    (hTOp : ∀ i1 i2 j1 j2, Allowed i1 j1 → Allowed i2 j2 →
      let Dov := opCompDov O1 O2 h i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))
          V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (kOp i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P)))
              (f1ZAdjoint 0 (TOp i1 i2 j1 j2))))
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (hpkg : ∀ i j hA q0' hd, H4C2LocalPkgSpec O1 O2 h kOp i j q0' (pkg i j hA q0' hd))
    (hratio_an_ne : ∀ i j hA q0' hd,
      let d := pkg i j hA q0' hd
      AnalyticOnNhd ℂ (h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd)
        (Metric.ball ![q0'.1, q0'.2] d.1) ∧
      ∀ u ∈ Metric.ball ![q0'.1, q0'.2] d.1,
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u ≠ 0)
    (hratio_const : ∀ i j hA q0' hd, ∀ u ∈ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1,
      h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u =
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd ![q0'.1, q0'.2]) :
    let x2 : MPt := h.base 0
    let FMod := h4c2_glue_FMod O1 O2 h Allowed c_frame pkg
    ∀ i1 i2 j1 j2 W_src W_ov, Allowed i1 j1 → Allowed i2 j2 →
      IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
      W_src ⊆ opCompModDsrcV2 O1 O2 h i2 j2 ∩ opModDomOv O1 0 i2 i1 →
      IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
      W_ov ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2 →
      (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
          (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 q1)
          (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt'.1) →
        (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) q1, pt'.2) ∈ W_src) →
      ∀ d v, opModIsAnalytic d W_src v →
        opModEqOn W_ov (FMod i1 j1 (O1.tauMod 0 i1 i2 v))
          (O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (FMod i2 j2 v))) := by
  intro x2 FMod i1 i2 j1 j2 W_src W_ov hA1 hA2 hWs_oc hWs_sub hWov_oc hWov_sub hmap_ov d0 v hv k pt' hpt'
  have hStd1_tau := hStd1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStd2_congr := hStd2'.2.2.2.2.1
  have hStd2_tau := hStd2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let F_norm := h4c2_glue_Fnorm O1 O2 h Allowed c_frame pkg
  obtain ⟨hFnorm_princ, hFnorm_ne, hFnorm_p, hFInv_norm_p, hInv_norm_p⟩ :=
    h4c2_glue_Fnorm_props hStd2' hkOp pkg hpkg hratio_an_ne hratio_const
  obtain ⟨hFMod_loc, _⟩ :=
    h4c2_glue_loc_rep hOverlap hG1 hH4b2 hC2a hC2b1 hAt1 hAt2 hSky1 hSky2 hDarb1 hDarb2 hUOp1 hUOp2 hStd1' hStd2'
      hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hkOp pkg hpkg hratio_an_ne hratio_const
  let τ1 := O2.modPatch j1; let τ2 := O2.modPatch j2
  let σ1 := O1.modPatch i1; let σ2 := O1.modPatch i2
  have hpt'1 : (pt'.1, (1 : ℂ)) ∈ W_ov := by
    have h1 := (hWov_oc.2 pt' hpt').2 pt'.2⁻¹ (inv_ne_zero (hWov_oc.2 pt' hpt').1)
    rwa [inv_mul_cancel₀ (hWov_oc.2 pt' hpt').1] at h1
  have hdov1 := hWov_sub hpt'1
  have hd1 : (pt'.1, (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i1 j1 := hdov1.2.1
  have hd2 : (p1p1Coord τ1 τ2 pt'.1, (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i2 j2 := hdov1.2.2
  let q2' := p1p1Coord τ1 τ2 pt'.1
  have hp_t0 : P1P1Same τ1.1 τ1.2 pt'.1 τ2.1 τ2.2 q2' :=
    h4c2_p1p1Same_p1p1Coord hdov1.1.2.1 hdov1.1.2.2.1
  rcases hpkg i1 j1 hA1 pt'.1 hd1 with ⟨hr1, hVs1o, _, hWs1s, hWt1s, hχ1_an, hχ1Inv_an, hχ1_p, hχ1Inv_p, _, _, _, _, _⟩
  rcases hpkg i2 j2 hA2 q2' hd2 with ⟨hr2, hVs2o, _, hWs2s, hWt2s, hχ2_an, hχ2Inv_an, hχ2_p, hχ2Inv_p, _, _, _, _, _⟩
  obtain ⟨_, B_s2, B_t, _, hBs2o, hBto, _, hpt'_Bt, hBs2_sub, hBt_sub, hBt_ok, hBs2_ok, _, _⟩ :=
    h4c2_local_overlap_ratio hOverlap hF1 hG1 hH4b2 hC2a hC2b1 hAt1 hAt2 hCon1 hCon2 hSky1 hSky2 hDarb1 hDarb2
      hUOp1 hUOp2 hOOp1 hOOp2 hSky1_OOp hSky2_OOp hphiOp1 hphiOp2 hStd1' hLaw1 hStd2' hLaw2
      hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hunit_coc
      (hkOp i1 j1 hA1) (hkOp i2 j2 hA2) (hTOp i1 i2 j1 j2 hA1 hA2)
      hVs1o Metric.isOpen_ball hVs2o Metric.isOpen_ball
      hWs1s hWt1s hWs2s hWt2s
      hχ1_an hχ1Inv_an hχ2_an hχ2Inv_an
      hχ1_p hχ1Inv_p hχ2_p hχ2Inv_p
      (hFnorm_ne i2 j2 hA2 q2' hd2)
      (hFnorm_p i1 j1 hA1 pt'.1 hd1) (hFInv_norm_p i1 j1 hA1 pt'.1 hd1) (hInv_norm_p i1 j1 hA1 pt'.1 hd1)
      (hFnorm_p i2 j2 hA2 q2' hd2)
      (Metric.mem_ball_self hr1) (Metric.mem_ball_self hr2) hp_t0
  obtain ⟨hVsW_o, hWs_eq, _⟩ := h4c2_opMod_conic_eq_cone hWs_oc.1 hWs_oc.2
  obtain ⟨hWovV_o, _, _⟩ := h4c2_opMod_conic_eq_cone hWov_oc.1 hWov_oc.2
  let V_Ws : Set H3ModQ := {u | ((u 0, u 1), (1 : ℂ)) ∈ W_src}
  let V_Wov : Set H3ModQ := {u | ((u 0, u 1), (1 : ℂ)) ∈ W_ov}
  have hq2_VWs : (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![q2'.1, q2'.2] ∈ V_Ws := by
    have hm1 := (hχ1_p ![pt'.1.1, pt'.1.2] (Metric.mem_ball_self hr1)).2.2
    have hmem := hmap_ov (pt'.1, 1) hpt'1 _ hm1
    have hm2 := (hχ2_p ![q2'.1, q2'.2] (Metric.mem_ball_self hr2)).2.2
    have hsame_t := hSky2.1 τ1.1 τ1.2 pt'.1 τ2.1 τ2.2 q2' hp_t0
    rcases (hbij _ _).mp hm1 with ⟨p1, hp1s, hp1V, hfp1⟩
    rcases (hbij _ _).mp hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
    have hsame_s := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp1)
      (h4c2_atlasSame_trans hAt1 (hfInv.1 p1 p2 hp1V hp2V
        (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp1s)
          (h4c2_atlasSame_trans hAt2 hsame_t hp2s))) hfp2)
    have hpp := (h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hsame_s)).2.2
    change (((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![q2'.1, q2'.2] 0,
      (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![q2'.1, q2'.2] 1), 1) ∈ W_src
    rwa [← hpp]
  have hpt'_sh : (![pt'.1.1, pt'.1.2] : H3ModQ) ∈
      {u ∈ B_t ∩ V_Wov | (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 u) ∈ V_Ws} :=
    ⟨⟨hpt'_Bt, hpt'1⟩, by
      have heq : p1p1H3 τ1 τ2 ![pt'.1.1, pt'.1.2] = ![q2'.1, q2'.2] := rfl
      rw [heq]; exact hq2_VWs⟩
  let B_s2' : Set H3ModQ := B_s2 ∩ V_Ws
  let B_t' : Set H3ModQ := {u ∈ B_t ∩ V_Wov | (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 u) ∈ B_s2'}
  let B_t2' : Set H3ModQ := {u ∈ Metric.ball ![q2'.1, q2'.2] (pkg i2 j2 hA2 q2' hd2).1 |
    (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 u ∈ B_s2'}
  let B_s1' : Set H3ModQ := {u ∈ (pkg i1 j1 hA1 pt'.1 hd1).2.1 |
    (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.2 u ∈ B_t'}
  have hBs2'o : IsOpen B_s2' := hBs2o.inter hVsW_o
  have hBt'o : IsOpen B_t' := by
    have hcont : ContinuousOn (fun u => (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 u)) (B_t ∩ V_Wov) :=
      hχ2_an.continuousOn.comp
        (fun u hu => (h4c2_p1p1H3_analyticAt τ1 τ2 u (hBt_ok u hu.1).1 (hBt_ok u hu.1).2.1).continuousAt.continuousWithinAt)
        fun u hu => (hBt_ok u hu.1).2.2.1
    exact hcont.isOpen_inter_preimage (hBto.inter hWovV_o) hBs2'o
  have hBt2'o : IsOpen B_t2' := hχ2_an.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hBs2'o
  have hBs1'o : IsOpen B_s1' := hχ1Inv_an.continuousOn.isOpen_inter_preimage hVs1o hBt'o
  let W_s2' : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_s2' ∧ p.2 ≠ 0}
  let W_t' : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_t' ∧ p.2 ≠ 0}
  let W_t2' : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_t2' ∧ p.2 ≠ 0}
  let W_s1' : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_s1' ∧ p.2 ≠ 0}
  have hpt'_Bt' : (![pt'.1.1, pt'.1.2] : H3ModQ) ∈ B_t' := ⟨hpt'_sh.1, (hBt_ok _ hpt'_Bt).2.2.2, hpt'_sh.2⟩
  have hWs2'_sub_Ws : W_s2' ⊆ W_src := fun p hp => by rw [hWs_eq]; exact ⟨hp.1.2, hp.2⟩
  have hv_Ws2' : opModIsAnalytic d0 W_s2' v := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBs2'o) hWs2'_sub_Ws hv
  have hPair1 : OpCompModPair O1 O2 h i1 j1 W_s1' W_t' :=
    ⟨h4c2_isOpen_opCone hBs1'o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
     fun p hp => hWs1s ⟨hp.1.1, hp.2⟩, h4c2_isOpen_opCone hBt'o,
     fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
     fun p hp => hWt1s ⟨hBt_sub hp.1.1.1, hp.2⟩,
     fun p hp => ⟨((pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 0,
        (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 1),
       ⟨by change ![(pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 0,
            (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 1] ∈ B_s1'
           rw [h4c2_vec2_eta]
           exact ⟨(hχ1_p _ (hBt_sub hp.1.1.1)).1, by rw [(hχ1_p _ (hBt_sub hp.1.1.1)).2.1]; exact hp.1⟩, hp.2⟩,
       (hχ1_p _ (hBt_sub hp.1.1.1)).2.2⟩⟩
  have hPair2 : OpCompModPair O1 O2 h i2 j2 W_s2' W_t2' :=
    ⟨h4c2_isOpen_opCone hBs2'o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
     fun p hp => hWs2s ⟨hBs2_sub hp.1.1, hp.2⟩, h4c2_isOpen_opCone hBt2'o,
     fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
     fun p hp => hWt2s ⟨hp.1.1, hp.2⟩,
     fun p hp => ⟨((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![p.1.1, p.1.2] 0,
        (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![p.1.1, p.1.2] 1),
       ⟨by change ![(pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![p.1.1, p.1.2] 0,
            (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![p.1.1, p.1.2] 1] ∈ B_s2'
           rw [h4c2_vec2_eta]; exact hp.1.2, hp.2⟩,
       (hχ2_p _ hp.1.1).2.2⟩⟩
  have hOv1' : OpModOvPair O1 0 i1 i2 W_s2' W_s1' := by
    refine ⟨h4c2_isOpen_opCone hBs2'o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
      hWs2'_sub_Ws.trans fun _ h => (hWs_sub h).2, h4c2_isOpen_opCone hBs1'o,
      fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, ?_, ?_⟩
    · intro p hp
      let u' := (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.2 ![p.1.1, p.1.2]
      have hu'_Bt' : u' ∈ B_t' := hp.1.2
      have hχ1u' : (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 u' = ![p.1.1, p.1.2] := (hχ1Inv_p _ hp.1.1).2
      have hm1 := (hχ1_p u' (hBt_sub hu'_Bt'.1.1)).2.2
      rw [hχ1u'] at hm1
      have hm2 := (hχ2_p (p1p1H3 τ1 τ2 u') (hBt_ok u' hu'_Bt'.1.1).2.2.1).2.2
      have hst := hSky2.1 τ1.1 τ1.2 (u' 0, u' 1) τ2.1 τ2.2 ((p1p1H3 τ1 τ2 u') 0, (p1p1H3 τ1 τ2 u') 1)
        (h4c2_p1p1Same_p1p1Coord (hBt_ok u' hu'_Bt'.1.1).1 (hBt_ok u' hu'_Bt'.1.1).2.1)
      rcases (hbij _ _).mp hm1 with ⟨p1, hp1s, hp1V, hfp1⟩
      rcases (hbij _ _).mp hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
      have hss := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp1)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p1 p2 hp1V hp2V
          (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp1s)
            (h4c2_atlasSame_trans hAt2 hst hp2s))) hfp2)
      have hpp := h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hss)
      have hpp_eq : p1p1Coord (O1.modPatch i1) (O1.modPatch i2) p.1 =
          ((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 u') 0,
           (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 u') 1) := by
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hpp.2.2
      have hd1p := hWs1s ⟨hp.1.1, hp.2⟩
      have hd2p := hWs2s (show (((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 u') 0,
          (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 u') 1), p.2) ∈
          {q | (![q.1.1, q.1.2] : H3ModQ) ∈ (pkg i2 j2 hA2 q2' hd2).2.1 ∧ q.2 ≠ 0} from
        ⟨by rw [h4c2_vec2_eta]; exact hBs2_sub hu'_Bt'.2.1, hp.2⟩)
      have hIn2 : AtlasInChart O1.OY (O1.Q 0 σ1.1 σ1.2 p.1) i2 :=
        (h4c2_atlasInChart_of_same hAt1 (h4c2_atlasSame_symm hAt1 hss) hd2p.1.2.1).1
      exact ⟨hd1p.1.1, hpp.1, hpp.2.1, hd1p.1.2.1, hIn2,
        hSky1_OOp σ1.1 σ1.2 p.1 p.2 hp.2 i1 i2 hd1p.1.2.1 hIn2, by rw [hpp_eq]; exact hd2p.1.1⟩
    · intro p hp
      let u' := (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.2 ![p.1.1, p.1.2]
      have hu'_Bt' : u' ∈ B_t' := hp.1.2
      have hχ1u' : (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 u' = ![p.1.1, p.1.2] := (hχ1Inv_p _ hp.1.1).2
      have hm1 := (hχ1_p u' (hBt_sub hu'_Bt'.1.1)).2.2
      rw [hχ1u'] at hm1
      have hm2 := (hχ2_p (p1p1H3 τ1 τ2 u') (hBt_ok u' hu'_Bt'.1.1).2.2.1).2.2
      have hst := hSky2.1 τ1.1 τ1.2 (u' 0, u' 1) τ2.1 τ2.2 ((p1p1H3 τ1 τ2 u') 0, (p1p1H3 τ1 τ2 u') 1)
        (h4c2_p1p1Same_p1p1Coord (hBt_ok u' hu'_Bt'.1.1).1 (hBt_ok u' hu'_Bt'.1.1).2.1)
      rcases (hbij _ _).mp hm1 with ⟨p1, hp1s, hp1V, hfp1⟩
      rcases (hbij _ _).mp hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
      have hss := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp1)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p1 p2 hp1V hp2V
          (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp1s)
            (h4c2_atlasSame_trans hAt2 hst hp2s))) hfp2)
      have hpp_eq : p1p1Coord σ1 σ2 p.1 =
          ((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 u') 0,
           (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 u') 1) := by
        simpa [σ1, σ2, Matrix.cons_val_zero, Matrix.cons_val_one] using
          (h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hss)).2.2
      refine ⟨?_, hp.2⟩
      change ![(p1p1Coord σ1 σ2 p.1).1, (p1p1Coord σ1 σ2 p.1).2] ∈ B_s2'
      rw [hpp_eq, h4c2_vec2_eta]; exact hu'_Bt'.2
  have hOv2' : OpModOvPair O2 x2 j1 j2 W_t2' W_t' := by
    refine ⟨h4c2_isOpen_opCone hBt2'o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, ?_,
      h4c2_isOpen_opCone hBt'o, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩, ?_,
      fun p hp => ⟨by change p1p1H3 τ1 τ2 ![p.1.1, p.1.2] ∈ B_t2'; exact ⟨(hBt_ok _ hp.1.1.1).2.2.1, hp.1.2⟩, hp.2⟩⟩
    · intro p hp
      have hd2p := hWt2s ⟨hp.1.1, hp.2⟩
      have hok := hBs2_ok _ hp.1.2.1
      have hm2 := (hχ2_p _ hp.1.1).2.2
      have hq1_s := hok.2.2
      have hq1_t := (hχ1Inv_p _ hq1_s).1
      have hm1 := (hχ1_p _ hq1_t).2.2
      rw [(hχ1Inv_p _ hq1_s).2] at hm1
      let q_s2 := (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![p.1.1, p.1.2]
      have hss := hSky1.1 σ2.1 σ2.2 (q_s2 0, q_s2 1) σ1.1 σ1.2 _
        (h4c2_p1p1Same_p1p1Coord (σ := σ2) (τ := σ1) (q := (q_s2 0, q_s2 1))
          hok.1 hok.2.1)
      rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩; rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩
      have hst := h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hfp2)
        (h4c2_atlasSame_trans hAt2 (hf.1 p2 p1 hp2V hp1V
          (h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hp2s)
            (h4c2_atlasSame_trans hAt1 hss hp1s))) hfp1)
      have hpp := h4c2_p1p1Coord_of_same (hSky2.2.1.1 _ _ _ _ _ _ hst)
      have hpp_eq : p1p1Coord (O2.modPatch j2) (O2.modPatch j1) p.1 =
          ((pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.2
            (p1p1H3 σ2 σ1 ((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![p.1.1, p.1.2])) 0,
           (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.2
            (p1p1H3 σ2 σ1 ((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![p.1.1, p.1.2])) 1) := by
        simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hpp.2.2
      have hd1p := hWt1s (a := (((pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.2
            (p1p1H3 σ2 σ1 ((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![p.1.1, p.1.2])) 0,
          (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.2
            (p1p1H3 σ2 σ1 ((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 ![p.1.1, p.1.2])) 1), p.2))
        ⟨by rw [h4c2_vec2_eta]; exact hq1_t, hp.2⟩
      have hIn1 : AtlasInChart O2.OY (O2.Q x2 τ2.1 τ2.2 p.1) j1 :=
        (h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hst) hd1p.1.2.1).1
      exact ⟨hd2p.1.1, hpp.1, hpp.2.1, hd2p.1.2.1, hIn1,
        hSky2_OOp τ2.1 τ2.2 p.1 p.2 hp.2 j2 j1 hd2p.1.2.1 hIn1, by rw [hpp_eq]; exact hd1p.1.1⟩
    · intro p hp
      have hd1p := hWt1s ⟨hBt_sub hp.1.1.1, hp.2⟩
      have hd2p := hWt2s (a := (p1p1Coord τ1 τ2 p.1, p.2)) ⟨(hBt_ok _ hp.1.1.1).2.2.1, hp.2⟩
      have hst := hSky2.1 τ1.1 τ1.2 p.1 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)
        (h4c2_p1p1Same_p1p1Coord (hBt_ok _ hp.1.1.1).1 (hBt_ok _ hp.1.1.1).2.1)
      have hIn2 : AtlasInChart O2.OY (O2.Q x2 τ1.1 τ1.2 p.1) j2 :=
        (h4c2_atlasInChart_of_same hAt2 (h4c2_atlasSame_symm hAt2 hst) hd2p.1.2.1).1
      exact ⟨hd1p.1.1, (hBt_ok _ hp.1.1.1).1, (hBt_ok _ hp.1.1.1).2.1, hd1p.1.2.1, hIn2,
        hSky2_OOp τ1.1 τ1.2 p.1 p.2 hp.2 j1 j2 hd1p.1.2.1 hIn2, hd2p.1.1⟩
  obtain ⟨_, _, _, _, _, hpt'_B1t, _, _, _, _, _, _, hF1_eq⟩ :=
    hFMod_loc i1 j1 hA1 W_s1' W_t' hPair1 pt'.1 ⟨hpt'_Bt', one_ne_zero⟩
  obtain ⟨_, B2t, _, _, hB2to, hq2'_B2t, _, _, _, hB2t_sub, _, _, hF2_eq⟩ :=
    hFMod_loc i2 j2 hA2 W_s2' W_t2' hPair2 q2'
      ⟨⟨Metric.mem_ball_self hr2, (hBt_ok _ hpt'_Bt).2.2.2, hpt'_sh.2⟩, one_ne_zero⟩
  have hτ1v_an : opModIsAnalytic d0 W_s1' (O1.tauMod 0 i1 i2 v) :=
    (hStd1_tau i1 i2 W_s2' W_s1' hOv1').2.2.2 d0 v hv_Ws2'
  have hstep1 : FMod i1 j1 (O1.tauMod 0 i1 i2 v) k pt'.1 pt'.2 =
      F_norm i1 j1 hA1 pt'.1 hd1 (O1.tauMod 0 i1 i2 v) k pt'.1 pt'.2 :=
    hF1_eq d0 _ hτ1v_an k pt' ⟨hpt'_B1t, (hWov_oc.2 pt' hpt').1⟩
  have hstep2 : F_norm i1 j1 hA1 pt'.1 hd1 (O1.tauMod 0 i1 i2 v) k pt'.1 pt'.2 =
      O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (F_norm i2 j2 hA2 q2' hd2 v)) k pt'.1 pt'.2 := by
    obtain ⟨c12', Ba2, _, _, hBa2o, _, _, hpt'_Bat, hBa2_s, _, hBat_ok, _, hEq', hrat'⟩ :=
      h4c2_local_overlap_ratio hOverlap hF1 hG1 hH4b2 hC2a hC2b1 hAt1 hAt2 hCon1 hCon2 hSky1 hSky2 hDarb1 hDarb2
        hUOp1 hUOp2 hOOp1 hOOp2 hSky1_OOp hSky2_OOp hphiOp1 hphiOp2 hStd1' hLaw1 hStd2' hLaw2
        hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hunit_coc
        (hkOp i1 j1 hA1) (hkOp i2 j2 hA2) (hTOp i1 i2 j1 j2 hA1 hA2)
        hBs1'o hBt'o hBs2'o hBt2'o
        hPair1.2.2.1 hPair1.2.2.2.2.2.1 hPair2.2.2.1 hPair2.2.2.2.2.2.1
        (hχ1_an.mono fun _ h => hBt_sub h.1.1) (hχ1Inv_an.mono fun _ h => h.1)
        (hχ2_an.mono fun _ h => h.1) (hχ2Inv_an.mono fun _ h => hBs2_sub h.1)
        (fun u hu => ⟨⟨(hχ1_p u (hBt_sub hu.1.1)).1, by rw [(hχ1_p u (hBt_sub hu.1.1)).2.1]; exact hu⟩,
          (hχ1_p u (hBt_sub hu.1.1)).2.1, (hχ1_p u (hBt_sub hu.1.1)).2.2⟩)
        (fun u hu => ⟨hu.2, (hχ1Inv_p u hu.1).2⟩)
        (fun u hu => ⟨hu.2, (hχ2_p u hu.1).2.1, (hχ2_p u hu.1).2.2⟩)
        (fun u hu => ⟨⟨(hχ2Inv_p u (hBs2_sub hu.1)).1, by rw [(hχ2Inv_p u (hBs2_sub hu.1)).2]; exact hu⟩,
          (hχ2Inv_p u (hBs2_sub hu.1)).2⟩)
        (fun q hq => hFnorm_ne i2 j2 hA2 q2' hd2 q hq.1)
        (fun V1 V2 h1 h1s h2 h2s hm => hFnorm_p i1 j1 hA1 pt'.1 hd1 V1 V2 h1 (h1s.trans fun _ h => h.1) h2 (h2s.trans fun _ h => hBt_sub h.1.1) hm)
        (fun V1 V2 h1 h1s h2 h2s hm => hFInv_norm_p i1 j1 hA1 pt'.1 hd1 V1 V2 h1 (h1s.trans fun _ h => h.1) h2 (h2s.trans fun _ h => hBt_sub h.1.1) hm)
        (fun V1 V2 h1 h1s h2 h2s hm1 hm2 => hInv_norm_p i1 j1 hA1 pt'.1 hd1 V1 V2 h1 (h1s.trans fun _ h => h.1) h2 (h2s.trans fun _ h => hBt_sub h.1.1) hm1 hm2)
        (fun V1 V2 h1 h1s h2 h2s hm => hFnorm_p i2 j2 hA2 q2' hd2 V1 V2 h1 (h1s.trans fun _ h => hBs2_sub h.1) h2 (h2s.trans fun _ h => h.1) hm)
        hpt'_Bt' ⟨Metric.mem_ball_self hr2, (hBt_ok _ hpt'_Bt).2.2.2, hpt'_sh.2⟩ hp_t0
    have hc12'_one : c12' = 1 := by
      have hr := hrat' ![pt'.1.1, pt'.1.2] hpt'_Bat
      have hr1_pr := hFnorm_princ i1 j1 hA1 pt'.1 hd1 ![pt'.1.1, pt'.1.2] (Metric.mem_ball_self hr1)
      have hr2_pr := hFnorm_princ i2 j2 hA2 q2' hd2 (p1p1H3 τ1 τ2 ![pt'.1.1, pt'.1.2]) (hBat_ok _ hpt'_Bat).2.2.1.1
      dsimp only at hr1_pr hr2_pr hr
      rw [hr1_pr] at hr
      have h2 : (1 : ℂ) = c12' * 1 := hr.trans (congrArg (fun x => c12' * x) hr2_pr)
      rw [mul_one] at h2; exact h2.symm
    have hres := hEq' d0 v (h4c2_opModIsAnalytic_mono (B := Ba2) (W2 := W_s2') (h4c2_isOpen_opCone hBa2o)
      (fun p hp => ⟨hBa2_s hp.1, hp.2⟩) hv_Ws2') k pt' ⟨hpt'_Bat, (hWov_oc.2 pt' hpt').1⟩
    rw [hc12'_one] at hres; simpa [opModSmul] using hres
  have hstep3 : O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (F_norm i2 j2 hA2 q2' hd2 v)) k pt'.1 pt'.2 =
      O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (FMod i2 j2 v)) k pt'.1 pt'.2 := by
    let B_t_c : Set H3ModQ := {u ∈ B_t' | p1p1H3 τ1 τ2 u ∈ B2t}
    have hcont_p1 : ContinuousOn (p1p1H3 τ1 τ2) B_t' :=
      fun u hu => (h4c2_p1p1H3_analyticAt τ1 τ2 u (hBt_ok u hu.1.1).1 (hBt_ok u hu.1.1).2.1).continuousAt.continuousWithinAt
    have hBtc_o : IsOpen B_t_c := hcont_p1.isOpen_inter_preimage hBt'o hB2to
    let W_tc : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_t_c ∧ p.2 ≠ 0}
    let W_b2t : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B2t ∧ p.2 ≠ 0}
    have hWtc_sub : W_tc ⊆ W_t' := by
      intro p hp
      exact ⟨hp.1.1, hp.2⟩
    have hWt'_ov : W_t' ⊆ opModDomOv O2 x2 j1 j2 := hOv2'.2.2.2.2.2.1
    have hOv2_c : OpModOvPair O2 x2 j1 j2 W_b2t W_tc :=
      ⟨h4c2_isOpen_opCone hB2to, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
       hB2t_sub.trans hOv2'.2.2.1, h4c2_isOpen_opCone hBtc_o,
       fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
       hWtc_sub.trans hWt'_ov,
       fun p hp => ⟨by change p1p1H3 τ1 τ2 ![p.1.1, p.1.2] ∈ B2t; exact hp.1.2, hp.2⟩⟩
    have hF2n_an : opModIsAnalytic d0 W_b2t (F_norm i2 j2 hA2 q2' hd2 v) :=
      h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hB2to) hB2t_sub
        ((hFnorm_p i2 j2 hA2 q2' hd2 B_s2' B_t2' hBs2'o (fun _ h => hBs2_sub h.1) hBt2'o
          (fun _ h => h.1) (fun _ h => h.2)).2.2.2.1 d0 v hv_Ws2')
    have hF2g_an : opModIsAnalytic d0 W_b2t (FMod i2 j2 v) :=
      h4c2_opModIsAnalytic_congr hF2n_an (h4c2_opModEqOn_symm (hF2_eq d0 v hv_Ws2'))
    have htau_eq := (hStd2_tau j1 j2 W_b2t W_tc hOv2_c).1 d0 _ _ hF2n_an hF2g_an
      (h4c2_opModEqOn_symm (hF2_eq d0 v hv_Ws2'))
    have hgood1 := h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2
      (fun a => ⟨(hUOp1 a).1, (hUOp1 a).2.1⟩) (fun b => ⟨(hUOp2 b).1, (hUOp2 b).2.1, (hUOp2 b).2.2.1⟩)
      hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i1 j1
    have hgood2 := h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2
      (fun a => ⟨(hUOp1 a).1, (hUOp1 a).2.1⟩) (fun b => ⟨(hUOp2 b).1, (hUOp2 b).2.1, (hUOp2 b).2.2.1⟩)
      hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i2 j2
    have hcs2_cont : ContinuousOn (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)) (O2.OOp j1 j2) := by
      have hcy_ne : ∀ y ∈ O2.OY j1 j2, O2.cY j1 j2 y ≠ 0 := fun y hy h0 => by
        have hm := hCon2.1.2.2 j1 j2 j1 y hy (hAt2.2.2.2.2.1 j1 j2 hy)
        rw [hCon2.1.2.1 j1 y ((hAt2.2.1 j1 j2).2 hy), h0, mul_zero] at hm; exact one_ne_zero hm.symm
      exact (h4c2_f1ContactSymplect_analytic hC2a (hAt2.2.1 j1 j2).1
        (hC2a.1.2.1 _ 5 _ _ (hAt2.2.1 j1 j2).1 (hAt2.2.2.2.1 j1 j2))
        (hC2a.1.1 _ _ _ (hAt2.2.1 j1 j2).1 (hCon2.1.1 j1 j2)) hcy_ne).continuousOn.mono
        fun _ hz => ⟨(hUOp2 j1).2.2.1 ((hOOp2 j1 j2).2.2.1 hz), (hOOp2 j1 j2).2.2.2 hz⟩
    let U_dov : Set F1PhasePt :=
      {z ∈ O2.OOp j1 j2 ∩ opCompDgood O1 O2 h i1 j1 |
        f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) z ∈ opCompDgood O1 O2 h i2 j2 ∧
        opCompPhaseMap O1 h i1 j1 z ∈ O1.OOp i1 i2}
    have hUdov_o : IsOpen U_dov := by
      have heq : U_dov =
          {z ∈ O2.OOp j1 j2 ∩ opCompDgood O1 O2 h i1 j1 |
            f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) z ∈ opCompDgood O1 O2 h i2 j2} ∩
          {z ∈ O2.OOp j1 j2 ∩ opCompDgood O1 O2 h i1 j1 | opCompPhaseMap O1 h i1 j1 z ∈ O1.OOp i1 i2} := by
        ext z; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
      rw [heq]
      exact ((hcs2_cont.mono Set.inter_subset_left).isOpen_inter_preimage ((hOOp2 j1 j2).1.inter hgood1.1) hgood2.1).inter
        ((hgood1.2.2.1.mono Set.inter_subset_right).isOpen_inter_preimage ((hOOp2 j1 j2).1.inter hgood1.1) (hOOp1 i1 i2).1)
    have hUdov_c : f1IsConic U_dov := fun z hz c hc =>
      ⟨⟨(hOOp2 j1 j2).2.1 z hz.1.1 c hc, hgood1.2.1 z hz.1.2 c hc⟩,
       ⟨by
           rw [h4c2_f1ContactSymplect_smul _ _ z hc]; exact hgood2.2.1 _ hz.2.1 c hc,
        by
           rw [hgood1.2.2.2.1 z hz.1.2 c hc]; exact (hOOp1 i1 i2).2.1 _ hz.2.2 c hc⟩⟩
    have hUdov_sub : U_dov ⊆ opCompDov O1 O2 h i1 i2 j1 j2 := fun z hz => by
      have hcy2_ne : O2.cY j1 j2 (f1PhaseToContact z) ≠ 0 := fun h0 => by
        have hy := (hOOp2 j1 j2).2.2.2 hz.1.1
        have hm := hCon2.1.2.2 j1 j2 j1 _ hy (hAt2.2.2.2.2.1 j1 j2 hy)
        rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hy), h0, mul_zero] at hm; exact one_ne_zero hm.symm
      have hp2c : f1PhaseToContact (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) z) =
          O2.phiY j1 j2 (f1PhaseToContact z) :=
        h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne)
          ((hUOp2 j1).2.2.1 ((hOOp2 j1 j2).2.2.1 hz.1.1)))
      exact ⟨hz.1.1, hz.1.2.1.2.1, by have h1 := hz.2.1.1.2.1; rwa [hp2c] at h1,
        hz.1.2.1.2.2.1, by have h1 := hz.2.1.1.2.2.1; rwa [hp2c] at h1, hz.2.2, hz.2.1.1.2.2.2⟩
    have hL_dov : OpModDomLiftsInto O2 x2 j1 U_dov W_tc := by
      refine ⟨hUdov_o, hUdov_c, fun _ hz => (hOOp2 j1 j2).2.2.1 hz.1.1, h4c2_isOpen_opCone hBtc_o,
        fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
        fun p hp => (hOv2_c.2.2.2.2.2.1 hp).1, fun p hp => ?_⟩
      have hov := hOv2_c.2.2.2.2.2.1 hp
      have hd1p := hWt1s ⟨hBt_sub hp.1.1.1.1, hp.2⟩
      have hd2p := hWt2s (a := (p1p1Coord τ1 τ2 p.1, p.2)) ⟨(hBt_ok _ hp.1.1.1.1).2.2.1, hp.2⟩
      have hχ1p := hχ1_p ![p.1.1, p.1.2] (hBt_sub hp.1.1.1.1)
      have hws1 := hWs1s (a := (((pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 0,
          (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 1), p.2))
        ⟨by rw [h4c2_vec2_eta]; exact hχ1p.1, hp.2⟩
      have hy1'_V : atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1 ∈ h.Vtgt j1 := by
        have hh := hd1p.1.2.2.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ hp.2] at hh
      have hci1 := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hd1p.1.2.1 hy1'_V hws1.1.2.1 ((hbij _ _).mp hχ1p.2.2)
      have hcf1 := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hws1.1.2.1 hws1.1.2.2.1 hd1p.1.2.1 hχ1p.2.2
      have hune1 := (hunit_c i1 _ j1 hws1.1.2.2.1 hcf1.1).1
      have hst := hSky2.1 τ1.1 τ1.2 p.1 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)
        (h4c2_p1p1Same_p1p1Coord (hBt_ok _ hp.1.1.1.1).1 (hBt_ok _ hp.1.1.1.1).2.1)
      have hct := h4c2_atlasCoord_trans hAt2 hov.2.2.2.1 hov.2.2.2.2.1 hst
      have hct2 : O2.phiY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) =
          atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)) j2 := hct.2
      have hcy2_ne : O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) ≠ 0 := fun h0 => by
        have hm := hCon2.1.2.2 j1 j2 j1 _ hct.1 (hAt2.2.2.2.2.1 j1 j2 hct.1)
        rw [hCon2.1.2.1 j1 _ ((hAt2.2.1 j1 j2).2 hct.1), h0, mul_zero] at hm; exact one_ne_zero hm.symm
      have hχ2p := hχ2_p (p1p1H3 τ1 τ2 ![p.1.1, p.1.2]) (hBt_ok _ hp.1.1.1.1).2.2.1
      have hws2 := hWs2s (a := (((pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 ![p.1.1, p.1.2]) 0,
          (pkg i2 j2 hA2 q2' hd2).2.2.2.2.1 (p1p1H3 τ1 τ2 ![p.1.1, p.1.2]) 1),
          (O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1))⁻¹ * p.2))
        ⟨by rw [h4c2_vec2_eta]; exact hχ2p.1, mul_ne_zero (inv_ne_zero hcy2_ne) hp.2⟩
      have hy2'_V : atlasCoord O2.phiY (O2.Q x2 τ2.1 τ2.2 (p1p1Coord τ1 τ2 p.1)) j2 ∈ h.Vtgt j2 := by
        have hh := hd2p.1.2.2.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ hp.2] at hh
      have hci2 := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hd2p.1.2.1 hy2'_V hws2.1.2.1 ((hbij _ _).mp hχ2p.2.2)
      have hd2p_sc := hWt2s (a := (p1p1Coord τ1 τ2 p.1,
          (O2.cY j1 j2 (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1))⁻¹ * p.2))
        ⟨(hBt_ok _ hp.1.1.1.1).2.2.1, mul_ne_zero (inv_ne_zero hcy2_ne) hp.2⟩
      have h20 : (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2).2 0 = p.2 := by
        simp [f1ContactToPhase]
      refine ⟨hd1p.1.2.1, ⟨hov.2.2.2.2.2.1, ⟨hd1p.1.2.2.1, hd1p.1.2.2.2.1, hd1p.1.2.2.2.2.1, hd1p.1.2.2.2.2.2⟩,
        by rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hci1.2]; exact hws1.1.2.2.1⟩, ?_, ?_⟩
      · change f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)
          (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2) ∈ opCompDgood O1 O2 h i2 j2
        dsimp only [f1ContactSymplect]
        rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hct2, h20]
        exact ⟨⟨hd2p_sc.1.2.2.1, hd2p_sc.1.2.2.2.1, hd2p_sc.1.2.2.2.2.1, hd2p_sc.1.2.2.2.2.2⟩,
          by rw [h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hcy2_ne) hp.2), hci2.2]; exact hws2.1.2.2.1⟩
      · change opCompPhaseMap O1 h i1 j1
          (f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 τ1.1 τ1.2 p.1) j1) p.2) ∈ O1.OOp i1 i2
        dsimp only [x2, opCompPhaseMap]
        rw [h4c2_f1PhaseToContact_contactToPhase _ hp.2, hci1.2, h20]
        have h1 : (((pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 0,
            (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 1),
            h.unit i1 j1 _ * p.2) ∈ W_s1' :=
          ⟨by change ![(pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 0,
                (pkg i1 j1 hA1 pt'.1 hd1).2.2.2.2.1 ![p.1.1, p.1.2] 1] ∈ B_s1'
              rw [h4c2_vec2_eta]; exact ⟨hχ1p.1, by rw [hχ1p.2.1]; exact hp.1.1⟩,
           mul_ne_zero hune1 hp.2⟩
        exact (hOv1'.2.2.2.2.2.1 h1).2.2.2.2.2.1
    have hT_an := h4c2_f1ZIsAnalytic_mono hUdov_o hUdov_c hUdov_sub (hTOp i1 i2 j1 j2 hA1 hA2).1
    exact hStd2_congr j1 U_dov W_tc 0 d0 _ _ _ _ hL_dov hT_an hT_an
      ((hStd2_tau j1 j2 W_b2t W_tc hOv2_c).2.2.2 d0 _ hF2n_an)
      ((hStd2_tau j1 j2 W_b2t W_tc hOv2_c).2.2.2 d0 _ hF2g_an)
      (h4c2_f1ZEqOn_refl _ _) htau_eq k pt' ⟨⟨hpt'_Bt', hq2'_B2t⟩, (hWov_oc.2 pt' hpt').1⟩
  exact hstep1.trans (hstep2.trans hstep3)

private theorem h4c2_glue_conclusions
    (hOverlap : T_h_4c2b_local_overlap_comparison_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    {Allowed : ι → κ → Prop} {c_frame : ℂ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
    (hOOp1 : ∀ i1 i2, IsOpen (O1.OOp i1 i2) ∧ f1IsConic (O1.OOp i1 i2) ∧ O1.OOp i1 i2 ⊆ O1.UOp i1 ∧
      Set.MapsTo f1PhaseToContact (O1.OOp i1 i2) (O1.OY i1 i2))
    (hOOp2 : ∀ j1 j2, IsOpen (O2.OOp j1 j2) ∧ f1IsConic (O2.OOp j1 j2) ∧ O2.OOp j1 j2 ⊆ O2.UOp j1 ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hSky1_OOp : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∀ i1 i2,
      AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i1 → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i2 →
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1) t ∈ O1.OOp i1 i2)
    (hSky2_OOp : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 → ∀ j1 j2,
      AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j1 → AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j2 →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1' ab2' z') j1) t' ∈ O2.OOp j1 j2)
    (hphiOp1 : ∀ i1 i2, f1IsSheafLocalOpMap (O1.UOp i2) (O1.OOp i1 i2) (O1.phiOp i1 i2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)))
    (hphiOp2 : ∀ j1 j2, f1IsSheafLocalOpMap (O2.UOp j2) (O2.OOp j1 j2) (O2.phiOp j1 j2)
      (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)))
    (hStd1' : OpIsLocallyStandardModuleAtV2 O1 0) (hLaw1 : h4HasOrder0SymbolLawAt O1 0)
    (hStd2' : OpIsLocallyStandardModuleAtV2 O2 (h.base 0)) (hLaw2 : h4HasOrder0SymbolLawAt O2 (h.base 0))
    (hcf1_ne : O1.coneFrame 0 ≠ 0) (hcframe_ne : c_frame ≠ 0)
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
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    (hkOp : ∀ i j, Allowed i j →
      f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j) (opCompPhaseMap O1 h i j))
    (hTOp : ∀ i1 i2 j1 j2, Allowed i1 j1 → Allowed i2 j2 →
      let Dov := opCompDov O1 O2 h i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))
          V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (kOp i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P)))
              (f1ZAdjoint 0 (TOp i1 i2 j1 j2))))
    (pkg : ∀ i j, Allowed i j → ∀ q0' : ℂ × ℂ, (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j → H4C2LocalPkgData)
    (hpkg : ∀ i j hA q0' hd, H4C2LocalPkgSpec O1 O2 h kOp i j q0' (pkg i j hA q0' hd))
    (hratio_an_ne : ∀ i j hA q0' hd,
      let d := pkg i j hA q0' hd
      AnalyticOnNhd ℂ (h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd)
        (Metric.ball ![q0'.1, q0'.2] d.1) ∧
      ∀ u ∈ Metric.ball ![q0'.1, q0'.2] d.1,
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u ≠ 0)
    (hratio_const : ∀ i j hA q0' hd, ∀ u ∈ Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd).1,
      h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd u =
        h4c2_glue_ratioRaw O1 O2 h Allowed c_frame pkg i j hA q0' hd ![q0'.1, q0'.2]) :
    let x2 : MPt := h.base 0
    ∃ FMod : ι → κ → OpModSec → OpModSec,
      (∀ i j, Allowed i j →
        (∀ W_src W_tgt, OpCompModPair O1 O2 h i j W_src W_tgt →
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
            opModEqOn W_src m1 m2 → opModEqOn W_tgt (FMod i j m1) (FMod i j m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
            opModEqOn W_tgt (FMod i j (opModAdd m1 m2)) (opModAdd (FMod i j m1) (FMod i j m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
            opModEqOn W_tgt (FMod i j (opModSmul c v)) (opModSmul c (FMod i j v))) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (FMod i j v))) ∧
        (∃ inv : OpModSec → OpModSec,
          ∀ W_src W_tgt, OpCompModBiPair O1 O2 h i j W_src W_tgt →
            (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
              opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
            (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
              opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
            (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
              opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
            (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
            (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (FMod i j v)) v) ∧
            (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (FMod i j (inv v)) v)) ∧
        (∀ U_src U_tgt W_src W_tgt,
          OpCompModPair O1 O2 h i j W_src W_tgt →
          OpModDomLiftsInto O1 0 i U_src W_src →
          OpModDomLiftsInto O2 x2 j U_tgt W_tgt →
          U_tgt ⊆ opCompDtgt O1 O2 h i j →
          Set.MapsTo (opCompPhaseMap O1 h i j) U_tgt U_src →
          ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
            opModEqOn W_tgt (FMod i j (O1.modAct 0 i P v))
              (O2.modAct x2 j (kOp i j P) (FMod i j v)))) ∧
      (∀ i1 i2 j1 j2 W_src W_ov, Allowed i1 j1 → Allowed i2 j2 →
        IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
        W_src ⊆ opCompModDsrcV2 O1 O2 h i2 j2 ∩ opModDomOv O1 0 i2 i1 →
        IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
        W_ov ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2 →
        (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
            (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 q1)
            (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt'.1) →
          (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) q1, pt'.2) ∈ W_src) →
        ∀ d v, opModIsAnalytic d W_src v →
          opModEqOn W_ov (FMod i1 j1 (O1.tauMod 0 i1 i2 v))
            (O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (FMod i2 j2 v)))) ∧
      (∀ (i : ι) (j : κ) (q0 q0' : ℂ × ℂ), Allowed i j →
        let σ := O1.modPatch i
        let τ := O2.modPatch j
        let p := O1.Q 0 σ.1 σ.2 q0
        let p' := O2.Q x2 τ.1 τ.2 q0'
        AtlasInChart O1.OY p i →
        atlasCoord O1.phiY p i ∈ h.Vsrc i →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p p' →
        (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j →
        opModPrincipal 0
          (FMod i j (opModSmul (O1.coneFrame 0 * O1.skyFrame 0 i q0) opModGen0)) q0' 1 =
          (h.unit i j (atlasCoord O1.phiY p i))⁻¹ * (c_frame * O2.skyFrame x2 j q0')) := by
  intro x2
  have hStd1_an := hStd1'.2.2.2.2.2.1
  have hStd1_tau := hStd1'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStd2_congr := hStd2'.2.2.2.2.1
  have hStd2_tau := hStd2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStd2_sf_an := hStd2'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let F_norm := h4c2_glue_Fnorm O1 O2 h Allowed c_frame pkg
  let FInv_norm := h4c2_glue_FInvNorm O1 O2 h Allowed c_frame pkg
  obtain ⟨hFnorm_princ, hFnorm_ne, hFnorm_p, hFInv_norm_p, hInv_norm_p⟩ :=
    h4c2_glue_Fnorm_props hStd2' hkOp pkg hpkg hratio_an_ne hratio_const
  obtain ⟨hFMod_loc, hFModInv_loc⟩ :=
    h4c2_glue_loc_rep hOverlap hG1 hH4b2 hC2a hC2b1 hAt1 hAt2 hSky1 hSky2 hDarb1 hDarb2 hUOp1 hUOp2 hStd1' hStd2'
      hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hkOp pkg hpkg hratio_an_ne hratio_const
  -- Step 4: Verify all 3 global conclusions of T_h_4c2b Part (3)!
  refine ⟨h4c2_glue_FMod O1 O2 h Allowed c_frame pkg, ?_, ?_, ?_⟩
  -- Conclusion 1: OpCompModPair, OpCompModBiPair inverse, and kOp-semilinearity
  · intro i j hA
    refine ⟨?_, ⟨h4c2_glue_FModInv O1 O2 h Allowed c_frame pkg i j, ?_⟩, ?_⟩
    · intro W_src W_tgt hPair
      have hloc := hFMod_loc i j hA W_src W_tgt hPair
      have hq1 : ∀ pt ∈ W_tgt, (pt.1, (1 : ℂ)) ∈ W_tgt := fun pt hpt => by
        have h1 := (hPair.2.2.2.2.1 pt hpt).2 pt.2⁻¹ (inv_ne_zero (hPair.2.2.2.2.1 pt hpt).1)
        rwa [inv_mul_cancel₀ (hPair.2.2.2.2.1 pt hpt).1] at h1
      refine ⟨fun d0 m1 m2 h1 h2 heq k pt hpt => ?_,
        fun d0 m1 m2 h1 h2 k pt hpt => ?_,
        fun d0 c v hv k pt hpt => ?_,
        fun d0 v hv => h4c2_opModIsAnalytic_of_local hPair.2.2.2.1 hPair.2.2.2.2.1 (fun q0' hq0' => ?_)⟩
      · obtain ⟨B_s, B_t, hd, hBso, hBto, hpt_Bt, hBs_s, hBt_s, hBs_Ws, _, hmapF, _, hEq⟩ := hloc pt.1 (hq1 pt hpt)
        have hpt_W : pt ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_t ∧ p.2 ≠ 0} := ⟨hpt_Bt, (hPair.2.2.2.2.1 pt hpt).1⟩
        rw [hEq d0 m1 h1 k pt hpt_W, hEq d0 m2 h2 k pt hpt_W]
        exact (hFnorm_p i j hA pt.1 hd B_s B_t hBso hBs_s hBto hBt_s hmapF).1 d0 m1 m2
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws h1)
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws h2)
          (h4c2_opModEqOn_mono hBs_Ws heq) k pt hpt_W
      · obtain ⟨B_s, B_t, hd, hBso, hBto, hpt_Bt, hBs_s, hBt_s, hBs_Ws, _, hmapF, _, hEq⟩ := hloc pt.1 (hq1 pt hpt)
        have hpt_W : pt ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_t ∧ p.2 ≠ 0} := ⟨hpt_Bt, (hPair.2.2.2.2.1 pt hpt).1⟩
        rw [hEq d0 _ (h4c2_opModIsAnalytic_add h1 h2) k pt hpt_W]
        change _ = h4c2_glue_FMod O1 O2 h Allowed c_frame pkg i j m1 k pt.1 pt.2 +
          h4c2_glue_FMod O1 O2 h Allowed c_frame pkg i j m2 k pt.1 pt.2
        rw [hEq d0 m1 h1 k pt hpt_W, hEq d0 m2 h2 k pt hpt_W]
        exact (hFnorm_p i j hA pt.1 hd B_s B_t hBso hBs_s hBto hBt_s hmapF).2.1 d0 m1 m2
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws h1)
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws h2) k pt hpt_W
      · obtain ⟨B_s, B_t, hd, hBso, hBto, hpt_Bt, hBs_s, hBt_s, hBs_Ws, _, hmapF, _, hEq⟩ := hloc pt.1 (hq1 pt hpt)
        have hpt_W : pt ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_t ∧ p.2 ≠ 0} := ⟨hpt_Bt, (hPair.2.2.2.2.1 pt hpt).1⟩
        rw [hEq d0 _ (h4c2_opModIsAnalytic_smul c hv) k pt hpt_W]
        change _ = c * h4c2_glue_FMod O1 O2 h Allowed c_frame pkg i j v k pt.1 pt.2
        rw [hEq d0 v hv k pt hpt_W]
        exact (hFnorm_p i j hA pt.1 hd B_s B_t hBso hBs_s hBto hBt_s hmapF).2.2.1 d0 c v
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws hv) k pt hpt_W
      · obtain ⟨B_s, B_t, hd, hBso, hBto, hq0'_Bt, hBs_s, hBt_s, hBs_Ws, _, hmapF, _, hEq⟩ := hloc q0' hq0'
        exact ⟨B_t, F_norm i j hA q0' hd v, hBto, hq0'_Bt,
          (hFnorm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapF).2.2.2.1 d0 v
            (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws hv),
          h4c2_opModEqOn_mono Set.inter_subset_left (hEq d0 v hv)⟩
    · intro W_src W_tgt hBi
      have hloc := hFModInv_loc i j hA W_src W_tgt hBi
      have hlocF := hFMod_loc i j hA W_src W_tgt hBi.1
      have hq1_s : ∀ pt ∈ W_src, (pt.1, (1 : ℂ)) ∈ W_src := fun pt hpt => by
        have h1 := (hBi.1.2.1 pt hpt).2 pt.2⁻¹ (inv_ne_zero (hBi.1.2.1 pt hpt).1)
        rwa [inv_mul_cancel₀ (hBi.1.2.1 pt hpt).1] at h1
      have hq1_t : ∀ pt ∈ W_tgt, (pt.1, (1 : ℂ)) ∈ W_tgt := fun pt hpt => by
        have h1 := (hBi.1.2.2.2.2.1 pt hpt).2 pt.2⁻¹ (inv_ne_zero (hBi.1.2.2.2.2.1 pt hpt).1)
        rwa [inv_mul_cancel₀ (hBi.1.2.2.2.2.1 pt hpt).1] at h1
      have hF_an : ∀ d0 v, opModIsAnalytic d0 W_src v →
          opModIsAnalytic d0 W_tgt (h4c2_glue_FMod O1 O2 h Allowed c_frame pkg i j v) := fun d0 v hv =>
        h4c2_opModIsAnalytic_of_local hBi.1.2.2.2.1 hBi.1.2.2.2.2.1 (fun q0' hq0' => by
          obtain ⟨B_s, B_t, hd, hBso, hBto, hq0'_Bt, hBs_s, hBt_s, hBs_Ws, _, hmapF, _, hEq⟩ := hlocF q0' hq0'
          exact ⟨B_t, F_norm i j hA q0' hd v, hBto, hq0'_Bt,
            (hFnorm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapF).2.2.2.1 d0 v
              (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws hv),
            h4c2_opModEqOn_mono Set.inter_subset_left (hEq d0 v hv)⟩)
      have hFI_an : ∀ d0 w, opModIsAnalytic d0 W_tgt w →
          opModIsAnalytic d0 W_src (h4c2_glue_FModInv O1 O2 h Allowed c_frame pkg i j w) := fun d0 w hw =>
        h4c2_opModIsAnalytic_of_local hBi.1.1 hBi.1.2.1 (fun q0 hq0 => by
          obtain ⟨q0', B_s, B_t, hd, hBso, hBto, hq0_Bs, _, hBs_s, hBt_s, _, hBt_Wt, _, hmapI, _, hEqI⟩ := hloc q0 hq0
          exact ⟨B_s, FInv_norm i j hA q0' hd w, hBso, hq0_Bs,
            (hFInv_norm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapI).2.2.2 d0 w
              (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBto) hBt_Wt hw),
            h4c2_opModEqOn_mono Set.inter_subset_left (hEqI d0 w hw)⟩)
      refine ⟨fun d0 m1 m2 h1 h2 heq k pt hpt => ?_,
        fun d0 m1 m2 h1 h2 k pt hpt => ?_,
        fun d0 c v hv k pt hpt => ?_,
        hFI_an,
        fun d0 v hv k pt hpt => ?_,
        fun d0 w hw k pt hpt => ?_⟩
      · obtain ⟨q0', B_s, B_t, hd, hBso, hBto, hpt_Bs, _, hBs_s, hBt_s, _, hBt_Wt, _, hmapI, _, hEqI⟩ := hloc pt.1 (hq1_s pt hpt)
        have hpt_W : pt ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_s ∧ p.2 ≠ 0} := ⟨hpt_Bs, (hBi.1.2.1 pt hpt).1⟩
        rw [hEqI d0 m1 h1 k pt hpt_W, hEqI d0 m2 h2 k pt hpt_W]
        exact (hFInv_norm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapI).1 d0 m1 m2
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBto) hBt_Wt h1)
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBto) hBt_Wt h2)
          (h4c2_opModEqOn_mono hBt_Wt heq) k pt hpt_W
      · obtain ⟨q0', B_s, B_t, hd, hBso, hBto, hpt_Bs, _, hBs_s, hBt_s, _, hBt_Wt, _, hmapI, _, hEqI⟩ := hloc pt.1 (hq1_s pt hpt)
        have hpt_W : pt ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_s ∧ p.2 ≠ 0} := ⟨hpt_Bs, (hBi.1.2.1 pt hpt).1⟩
        rw [hEqI d0 _ (h4c2_opModIsAnalytic_add h1 h2) k pt hpt_W]
        change _ = h4c2_glue_FModInv O1 O2 h Allowed c_frame pkg i j m1 k pt.1 pt.2 +
          h4c2_glue_FModInv O1 O2 h Allowed c_frame pkg i j m2 k pt.1 pt.2
        rw [hEqI d0 m1 h1 k pt hpt_W, hEqI d0 m2 h2 k pt hpt_W]
        exact (hFInv_norm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapI).2.1 d0 m1 m2
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBto) hBt_Wt h1)
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBto) hBt_Wt h2) k pt hpt_W
      · obtain ⟨q0', B_s, B_t, hd, hBso, hBto, hpt_Bs, _, hBs_s, hBt_s, _, hBt_Wt, _, hmapI, _, hEqI⟩ := hloc pt.1 (hq1_s pt hpt)
        have hpt_W : pt ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_s ∧ p.2 ≠ 0} := ⟨hpt_Bs, (hBi.1.2.1 pt hpt).1⟩
        rw [hEqI d0 _ (h4c2_opModIsAnalytic_smul c hv) k pt hpt_W]
        change _ = c * h4c2_glue_FModInv O1 O2 h Allowed c_frame pkg i j v k pt.1 pt.2
        rw [hEqI d0 v hv k pt hpt_W]
        exact (hFInv_norm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapI).2.2.1 d0 c v
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBto) hBt_Wt hv) k pt hpt_W
      · obtain ⟨q0', B_s, B_t, hd, hBso, hBto, hpt_Bs, _, hBs_s, hBt_s, hBs_Ws, hBt_Wt, hmapF, hmapI, hEqF, hEqI⟩ :=
          hloc pt.1 (hq1_s pt hpt)
        have hpt_W : pt ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_s ∧ p.2 ≠ 0} := ⟨hpt_Bs, (hBi.1.2.1 pt hpt).1⟩
        rw [hEqI d0 _ (hF_an d0 v hv) k pt hpt_W]
        have hv_Bs := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws hv
        have h1 := (hFInv_norm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapI).1 d0 _ _
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBto) hBt_Wt (hF_an d0 v hv))
          ((hFnorm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapF).2.2.2.1 d0 v hv_Bs)
          (hEqF d0 v hv) k pt hpt_W
        exact h1.trans ((hInv_norm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapF hmapI).1 d0 v hv_Bs k pt hpt_W)
      · obtain ⟨q0, hq0_Ws, hm0⟩ := hBi.1.2.2.2.2.2.2 (pt.1, 1) (hq1_t pt hpt)
        obtain ⟨q0', B_s, B_t, hd, hBso, hBto, hq0_Bs, _, hBs_s, hBt_s, hBs_Ws, hBt_Wt, hmapF, hmapI, hEqF, hEqI⟩ :=
          hloc q0 hq0_Ws
        have hpt_Bt : (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t := by
          have hp := hpkg i j hA q0' hd
          have hm1 := hm0
          have hm2 := (hp.2.2.2.2.2.2.2.1 _ (hBt_s (hmapI hq0_Bs))).2.2
          rw [(hp.2.2.2.2.2.2.2.2.1 _ (hBs_s hq0_Bs)).2] at hm2
          rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩; rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
          have hs := h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hfp1)
            (h4c2_atlasSame_trans hAt2 (hf.1 p1 p2 hp1V hp2V
              (h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hp1s) hp2s)) hfp2)
          have hpp := (h4c2_p1p1Coord_of_same (hSky2.2.1.1 _ _ _ _ _ _ hs)).2.2
          simp only [p1p1Coord, p1FactorCoord, ↓reduceIte] at hpp
          have heq : (![pt.1.1, pt.1.2] : H3ModQ) = (pkg i j hA q0' hd).2.2.2.2.2 ![q0.1, q0.2] :=
            funext fun a => by fin_cases a <;> [exact congrArg Prod.fst hpp; exact congrArg Prod.snd hpp]
          rw [heq]; exact hmapI hq0_Bs
        have hpt_W : pt ∈ {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_t ∧ p.2 ≠ 0} := ⟨hpt_Bt, (hBi.1.2.2.2.2.1 pt hpt).1⟩
        rw [hEqF d0 _ (hFI_an d0 w hw) k pt hpt_W]
        have hw_Bt := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBto) hBt_Wt hw
        have h1 := (hFnorm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapF).1 d0 _ _
          (h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws (hFI_an d0 w hw))
          ((hFInv_norm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapI).2.2.2 d0 w hw_Bt)
          (hEqI d0 w hw) k pt hpt_W
        exact h1.trans ((hInv_norm_p i j hA q0' hd B_s B_t hBso hBs_s hBto hBt_s hmapF hmapI).2 d0 w hw_Bt k pt hpt_W)
    · intro U_src U_tgt W_src W_tgt hPair hL1 hL2 hUt_sub hmapU m d0 P v hP hv k pt hpt
      have hq1_t : (pt.1, (1 : ℂ)) ∈ W_tgt := by
        have h1 := (hPair.2.2.2.2.1 pt hpt).2 pt.2⁻¹ (inv_ne_zero (hPair.2.2.2.2.1 pt hpt).1)
        rwa [inv_mul_cancel₀ (hPair.2.2.2.2.1 pt hpt).1] at h1
      obtain ⟨B_s, B_t, hd, hBso, hBto, hpt_Bt, hBs_s, hBt_s, hBs_Ws, hBt_Wt, hmapF, _, hEq⟩ :=
        hFMod_loc i j hA W_src W_tgt hPair pt.1 hq1_t
      let W_bs : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_s ∧ p.2 ≠ 0}
      let W_bt : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_t ∧ p.2 ≠ 0}
      have hpt_W : pt ∈ W_bt := ⟨hpt_Bt, (hPair.2.2.2.2.1 pt hpt).1⟩
      have hL1_b : OpModDomLiftsInto O1 0 i U_src W_bs :=
        ⟨hL1.1, hL1.2.1, hL1.2.2.1, h4c2_isOpen_opCone hBso,
         fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
         hBs_Ws.trans hL1.2.2.2.2.2.1, fun p hp => hL1.2.2.2.2.2.2 p (hBs_Ws hp)⟩
      have hL2_b : OpModDomLiftsInto O2 x2 j U_tgt W_bt :=
        ⟨hL2.1, hL2.2.1, hL2.2.2.1, h4c2_isOpen_opCone hBto,
         fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
         hBt_Wt.trans hL2.2.2.2.2.2.1, fun p hp => hL2.2.2.2.2.2.2 p (hBt_Wt hp)⟩
      have hv_Bs := h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hBso) hBs_Ws hv
      have hPv_an := hStd1_an i U_src W_src m d0 P v hL1 hP hv
      have hkP_an : f1ZIsAnalytic m U_tgt (kOp i j P) :=
        ((hkOp i j hA U_src U_tgt hL1.1 hL1.2.1 hL1.2.2.1 hL2.1 hL2.2.1 hUt_sub hmapU).2.2.2.2.1 m P hP).1
      have hF_an_b : opModIsAnalytic d0 W_bt (h4c2_glue_FMod O1 O2 h Allowed c_frame pkg i j v) :=
        h4c2_opModIsAnalytic_congr ((hFnorm_p i j hA pt.1 hd B_s B_t hBso hBs_s hBto hBt_s hmapF).2.2.2.1 d0 v hv_Bs)
          (h4c2_opModEqOn_symm (hEq d0 v hv))
      have h1 := hEq (m + d0) _ hPv_an k pt hpt_W
      have h2 := (hFnorm_p i j hA pt.1 hd B_s B_t hBso hBs_s hBto hBt_s hmapF).2.2.2.2
        U_src U_tgt hL1_b hL2_b hUt_sub hmapU m d0 P v hP hv_Bs k pt hpt_W
      have h3 := hStd2_congr j U_tgt W_bt m d0 _ _ _ _ hL2_b hkP_an hkP_an
        ((hFnorm_p i j hA pt.1 hd B_s B_t hBso hBs_s hBto hBt_s hmapF).2.2.2.1 d0 v hv_Bs) hF_an_b
        (h4c2_f1ZEqOn_refl _ _) (h4c2_opModEqOn_symm (hEq d0 v hv)) k pt hpt_W
      exact h1.trans (h2.trans h3)
  -- Conclusion 2: Global cross-chart overlap descent
  · exact h4c2_glue_overlap_descent hOverlap hF1 hG1 hH4b2 hC2a hC2b1 hAt1 hAt2 hCon1 hCon2 hSky1 hSky2 hDarb1 hDarb2
      hUOp1 hUOp2 hOOp1 hOOp2 hSky1_OOp hSky2_OOp hphiOp1 hphiOp2 hStd1' hLaw1 hStd2' hLaw2
      hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hunit_coc hkOp hTOp pkg hpkg
      hratio_an_ne hratio_const
  -- Conclusion 3: Clause (6) framing
  · intro i j q0 q0' hA σ _ p _ hIn1 hy1 hm0 hd0
    have hp := hpkg i j hA q0' hd0
    have hχ_eq : (pkg i j hA q0' hd0).2.2.2.2.1 ![q0'.1, q0'.2] = ![q0.1, q0.2] := by
      have hm1 := (hbij _ _).mp hm0; have hm2 := (hbij _ _).mp (hp.2.2.2.2.2.2.2.1 _ (Metric.mem_ball_self hp.1)).2.2
      rcases hm1 with ⟨p1, hp1s, hp1V, hfp1⟩; rcases hm2 with ⟨p2, hp2s, hp2V, hfp2⟩
      have hs := h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp2)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p2 p1 hp2V hp1V
          (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp2s) hp1s)) hfp1)
      have hpp := (h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hs)).2.2
      simp only [σ, p1p1Coord, p1FactorCoord, ↓reduceIte] at hpp
      funext a; fin_cases a <;> [exact congrArg Prod.fst hpp; exact congrArg Prod.snd hpp]
    have hgen0 : opModIsAnalytic 0 {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ (pkg i j hA q0' hd0).2.1 ∧ pt.2 ≠ 0} opModGen0 :=
      h4c2_opModGen0_analytic (h4c2_isOpen_opCone hp.2.1) fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
    have hlin := (hFnorm_p i j hA q0' hd0 (pkg i j hA q0' hd0).2.1 (Metric.ball ![q0'.1, q0'.2] (pkg i j hA q0' hd0).1)
      hp.2.1 le_rfl Metric.isOpen_ball le_rfl (fun u hu => (hp.2.2.2.2.2.2.2.1 u hu).1)).2.2.1 0
      (O1.coneFrame 0 * O1.skyFrame 0 i q0) opModGen0 hgen0 0 (q0', 1) ⟨Metric.mem_ball_self hp.1, one_ne_zero⟩
    have hFMod_eq : opModPrincipal 0
        (h4c2_glue_FMod O1 O2 h Allowed c_frame pkg i j (opModSmul (O1.coneFrame 0 * O1.skyFrame 0 i q0) opModGen0)) q0' 1 =
        (O1.coneFrame 0 * O1.skyFrame 0 i q0) * opModPrincipal 0 (F_norm i j hA q0' hd0 opModGen0) q0' 1 := by
      change (if h_ok : Allowed i j ∧ (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j then
        F_norm i j h_ok.1 q0' h_ok.2 (opModSmul (O1.coneFrame 0 * O1.skyFrame 0 i q0) opModGen0) 0 q0' 1 else 0) = _
      simp only [hA, hd0, and_self, ↓reduceDIte]
      exact hlin
    rw [hFMod_eq]
    have hrat := hFnorm_princ i j hA q0' hd0 ![q0'.1, q0'.2] (Metric.mem_ball_self hp.1)
    dsimp only at hrat
    rw [hχ_eq] at hrat
    have hcf := h4c2_atlasMapsTo_coord hAt1 hAt2 hf hIn1 hy1 (hd0.1.2.1) hm0
    have hune := (hunit_c i _ j hy1 hcf.1).1
    have hden_ne : c_frame * O2.skyFrame x2 j q0' ≠ 0 :=
      mul_ne_zero hcframe_ne (hStd2_sf_an j (q0', 1) hd0.1.1).2
    have h1 : opModPrincipal 0 (F_norm i j hA q0' hd0 opModGen0) q0' 1 *
        (O1.coneFrame 0 * O1.skyFrame 0 i q0) * h.unit i j (atlasCoord O1.phiY p i) =
        c_frame * O2.skyFrame x2 j q0' := (div_eq_one_iff_eq hden_ne).mp hrat
    calc (O1.coneFrame 0 * O1.skyFrame 0 i q0) * opModPrincipal 0 (F_norm i j hA q0' hd0 opModGen0) q0' 1
        = (h.unit i j (atlasCoord O1.phiY p i))⁻¹ *
            (opModPrincipal 0 (F_norm i j hA q0' hd0 opModGen0) q0' 1 *
              (O1.coneFrame 0 * O1.skyFrame 0 i q0) * h.unit i j (atlasCoord O1.phiY p i)) := by
          field_simp [hune]
      _ = (h.unit i j (atlasCoord O1.phiY p i))⁻¹ * (c_frame * O2.skyFrame x2 j q0') := by rw [h1]

/-- Unified framed module gluing (`T_h_4c2b` Part 3): normalizes local `kOp`-semilinear module
intertwiners using global vanishing of holomorphic 1-forms on `ℙ¹ × ℙ¹` (`T_h_4c2a` Part 1c),
glues them via same-chart rigidity and cross-chart `TOp`-descent, and verifies Clause (6) framing. -/
private theorem h4c2_glue_framed_mod
    (hLocal : T_h_4c2b_local_intertwiner_v1)
    (hOverlap : T_h_4c2b_local_overlap_comparison_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (_hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    {Allowed : ι → κ → Prop} {c_frame : ℂ}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hHol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z))
    (_hHol2 : ∀ ab1 ab2, IsAtlasHolOn O2.OY O2.phiY Set.univ (fun z : ℂ × ℂ => O2.Q (h.base 0) ab1 ab2 z))
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
    (hOOp1 : ∀ i1 i2, IsOpen (O1.OOp i1 i2) ∧ f1IsConic (O1.OOp i1 i2) ∧ O1.OOp i1 i2 ⊆ O1.UOp i1 ∧
      Set.MapsTo f1PhaseToContact (O1.OOp i1 i2) (O1.OY i1 i2))
    (hOOp2 : ∀ j1 j2, IsOpen (O2.OOp j1 j2) ∧ f1IsConic (O2.OOp j1 j2) ∧ O2.OOp j1 j2 ⊆ O2.UOp j1 ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (hSky1_OOp : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∀ i1 i2,
      AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i1 → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i2 →
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1) t ∈ O1.OOp i1 i2)
    (hSky2_OOp : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 → ∀ j1 j2,
      AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j1 → AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j2 →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1' ab2' z') j1) t' ∈ O2.OOp j1 j2)
    (hphiOp1 : ∀ i1 i2, f1IsSheafLocalOpMap (O1.UOp i2) (O1.OOp i1 i2) (O1.phiOp i1 i2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)))
    (hphiOp2 : ∀ j1 j2, f1IsSheafLocalOpMap (O2.UOp j2) (O2.OOp j1 j2) (O2.phiOp j1 j2)
      (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)))
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 0) (hLaw1 : h4HasOrder0SymbolLawAt O1 0)
    (hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0)) (hLaw2 : h4HasOrder0SymbolLawAt O2 (h.base 0))
    (hcf1_ne : O1.coneFrame 0 ≠ 0) (hcframe_ne : c_frame ≠ 0)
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
    (hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    (hCov_allowed : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ),
      ∃ (i : ι) (j : κ) (q' : ℂ × ℂ), Allowed i j ∧
        P1P1Same ab1' ab2' z' (O2.modPatch j).1 (O2.modPatch j).2 q' ∧
        (q', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j)
    (hkOp : ∀ i j, Allowed i j →
      f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j) (opCompPhaseMap O1 h i j))
    (hTOp : ∀ i1 i2 j1 j2, Allowed i1 j1 → Allowed i2 j2 →
      let Dov := opCompDov O1 O2 h i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))
          V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (kOp i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P)))
              (f1ZAdjoint 0 (TOp i1 i2 j1 j2)))) :
    let x2 : MPt := h.base 0
    ∃ FMod : ι → κ → OpModSec → OpModSec,
      (∀ i j, Allowed i j →
        (∀ W_src W_tgt, OpCompModPair O1 O2 h i j W_src W_tgt →
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
            opModEqOn W_src m1 m2 → opModEqOn W_tgt (FMod i j m1) (FMod i j m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
            opModEqOn W_tgt (FMod i j (opModAdd m1 m2)) (opModAdd (FMod i j m1) (FMod i j m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
            opModEqOn W_tgt (FMod i j (opModSmul c v)) (opModSmul c (FMod i j v))) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (FMod i j v))) ∧
        (∃ inv : OpModSec → OpModSec,
          ∀ W_src W_tgt, OpCompModBiPair O1 O2 h i j W_src W_tgt →
            (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
              opModEqOn W_tgt m1 m2 → opModEqOn W_src (inv m1) (inv m2)) ∧
            (∀ d m1 m2, opModIsAnalytic d W_tgt m1 → opModIsAnalytic d W_tgt m2 →
              opModEqOn W_src (inv (opModAdd m1 m2)) (opModAdd (inv m1) (inv m2))) ∧
            (∀ d (c : ℂ) v, opModIsAnalytic d W_tgt v →
              opModEqOn W_src (inv (opModSmul c v)) (opModSmul c (inv v))) ∧
            (∀ d v, opModIsAnalytic d W_tgt v → opModIsAnalytic d W_src (inv v)) ∧
            (∀ d v, opModIsAnalytic d W_src v → opModEqOn W_src (inv (FMod i j v)) v) ∧
            (∀ d v, opModIsAnalytic d W_tgt v → opModEqOn W_tgt (FMod i j (inv v)) v)) ∧
        (∀ U_src U_tgt W_src W_tgt,
          OpCompModPair O1 O2 h i j W_src W_tgt →
          OpModDomLiftsInto O1 0 i U_src W_src →
          OpModDomLiftsInto O2 x2 j U_tgt W_tgt →
          U_tgt ⊆ opCompDtgt O1 O2 h i j →
          Set.MapsTo (opCompPhaseMap O1 h i j) U_tgt U_src →
          ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
            opModEqOn W_tgt (FMod i j (O1.modAct 0 i P v))
              (O2.modAct x2 j (kOp i j P) (FMod i j v)))) ∧
      (∀ i1 i2 j1 j2 W_src W_ov, Allowed i1 j1 → Allowed i2 j2 →
        IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
        W_src ⊆ opCompModDsrcV2 O1 O2 h i2 j2 ∩ opModDomOv O1 0 i2 i1 →
        IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
        W_ov ⊆ opCompModDovV2 O1 O2 h i1 i2 j1 j2 →
        (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
          AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
            (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 q1)
            (O2.Q x2 (O2.modPatch j1).1 (O2.modPatch j1).2 pt'.1) →
          (p1p1Coord (O1.modPatch i1) (O1.modPatch i2) q1, pt'.2) ∈ W_src) →
        ∀ d v, opModIsAnalytic d W_src v →
          opModEqOn W_ov (FMod i1 j1 (O1.tauMod 0 i1 i2 v))
            (O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (FMod i2 j2 v)))) ∧
      (∀ (i : ι) (j : κ) (q0 q0' : ℂ × ℂ), Allowed i j →
        let σ := O1.modPatch i
        let τ := O2.modPatch j
        let p := O1.Q 0 σ.1 σ.2 q0
        let p' := O2.Q x2 τ.1 τ.2 q0'
        AtlasInChart O1.OY p i →
        atlasCoord O1.phiY p i ∈ h.Vsrc i →
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p p' →
        (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j →
        opModPrincipal 0
          (FMod i j (opModSmul (O1.coneFrame 0 * O1.skyFrame 0 i q0) opModGen0)) q0' 1 =
          (h.unit i j (atlasCoord O1.phiY p i))⁻¹ * (c_frame * O2.skyFrame x2 j q0')) := by
  have hex_loc : ∀ (i : ι) (j : κ) (_ : Allowed i j) (q0' : ℂ × ℂ)
      (_ : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j),
      ∃ d : H4C2LocalPkgData, H4C2LocalPkgSpec O1 O2 h kOp i j q0' d := by
    intro i j hA q0' hd
    obtain ⟨r_t, V_s, F, FInv, χ, χInv, h1⟩ :=
      hLocal hAt1 hAt2 hSky1 hSky2 hHol1 hDarb1 hDarb2
        hUOp1 hUOp2 hStd1 hLaw1 hStd2 hLaw2 hVsrc hVtgt hf hfInv hbij hunit_d hunit_c
        hCov_allowed hkOp i j hA q0' hd
    exact ⟨(r_t, V_s, F, FInv, χ, χInv), h1⟩
  let pkg := fun i j hA q0' hd => (hex_loc i j hA q0' hd).choose
  have hpkg : ∀ i j hA q0' hd, H4C2LocalPkgSpec O1 O2 h kOp i j q0' (pkg i j hA q0' hd) :=
    fun i j hA q0' hd => (hex_loc i j hA q0' hd).choose_spec
  obtain ⟨hratio_an_ne, hratio_const⟩ :=
    h4c2_glue_ratio_const hOverlap hF1 hG1 hH4b2 hC2a hC2b1 hAt1 hAt2 hCon1 hCon2 hSky1 hSky2 hHol1 hDarb1 hDarb2
      hUOp1 hUOp2 hOOp1 hOOp2 hSky1_OOp hSky2_OOp hphiOp1 hphiOp2 hStd1 hLaw1 hStd2 hLaw2
      hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hunit_coc hCov_allowed hkOp hTOp pkg hpkg
  exact h4c2_glue_conclusions hOverlap hF1 hG1 hH4b2 hC2a hC2b1 hAt1 hAt2 hCon1 hCon2 hSky1 hSky2 hDarb1 hDarb2
    hUOp1 hUOp2 hOOp1 hOOp2 hSky1_OOp hSky2_OOp hphiOp1 hphiOp2 hStd1 hLaw1 hStd2 hLaw2
    hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hunit_coc hkOp hTOp pkg hpkg
    hratio_an_ne hratio_const

/-! ### Main Theorem -/

/-! ### Main Theorem -/

theorem S_h_4c2b_faithfulness_and_mod_gluing_v1_v6
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    (hLocal : T_h_4c2b_local_intertwiner_v1)
    (hOverlap : T_h_4c2b_local_overlap_comparison_v1) :
    T_h_4c2b_faithfulness_and_mod_gluing_v1 :=
  ⟨hC2b1.1, hC2b1.2.1,
   fun _ _ _ _ _ _ _ _ _ hAt1 hAt2 hCon1 hCon2 hSky1 hSky2 hHol1 hHol2
      hDarb1 hDarb2 hUOp1 hUOp2 hOOp1 hOOp2 hSky1_OOp hSky2_OOp hphiOp1 hphiOp2
      hStd1 hLaw1 hStd2 hLaw2 hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hunit_coc
      hCov_allowed hkOp hTOp =>
    h4c2_glue_framed_mod hLocal hOverlap hF1 hG1 hH4a hH4b2 hC2a hC2b1 hAt1 hAt2 hCon1 hCon2 hSky1 hSky2 hHol1 hHol2
      hDarb1 hDarb2 hUOp1 hUOp2 hOOp1 hOOp2 hSky1_OOp hSky2_OOp hphiOp1 hphiOp2
      hStd1 hLaw1 hStd2 hLaw2 hcf1_ne hcframe_ne hVsrc hVtgt hf hfInv hbij hunit_d hunit_c hunit_coc
      hCov_allowed hkOp hTOp⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
