module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_overlap_retained_windows_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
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
# Actual local Hom ratio for Appendix H.4

Compare the two original maps after expressing them in the same standard charts.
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
private theorem h4c2_actual_hom_overlap_ratio
    (hOverlap : T_h_4c2b_local_overlap_comparison_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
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
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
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
    (_hχ1_an : AnalyticOnNhd ℂ χ1 V_t1) (_hχInv1_an : AnalyticOnNhd ℂ χInv1 V_s1)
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
    (hF2_surj : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s2 → IsOpen V2 → V2 ⊆ V_t2 →
      Set.MapsTo χ2 V2 V1 → Set.MapsTo χInv2 V1 V2 →
      ∀ d w, opModIsAnalytic d (h1SymbolCone V2) w →
        ∃ v, opModIsAnalytic d (h1SymbolCone V1) v ∧ opModEqOn (h1SymbolCone V2) (F2 v) w)
    {u0' u0'' : H3ModQ} (hu0'1 : u0' ∈ V_t1) (hu0''2 : u0'' ∈ V_t2)
    (hp1_0 : P1P1Same (O2.modPatch j1).1 (O2.modPatch j1).2 (u0' 0, u0' 1)
      (O2.modPatch j2).1 (O2.modPatch j2).2 (u0'' 0, u0'' 1))
    {N_s N_t : Set H3ModQ}
    (hNs_o : IsOpen N_s) (hNt_o : IsOpen N_t)
    (hNs0 : χ2 u0'' ∈ N_s) (hNt0 : u0' ∈ N_t) :
    let x2 : MPt := h.base 0
    let _σ1 := O1.modPatch i1
    let _σ2 := O1.modPatch i2
    let τ1 := O2.modPatch j1
    let τ2 := O2.modPatch j2
    let q1' := (u0' 0, u0' 1)
    let q2' := p1p1Coord τ1 τ2 q1'
    let q1 := (χ1 u0' 0, χ1 u0' 1)
    let q2 := (χ2 u0'' 0, χ2 u0'' 1)
    ∃ (B_s1 B_s2 B_t B_t2 : Set H3ModQ) (U_s1 U_s2 U_t U_t2 : Set F1PhasePt),
      let W_s1 := h1SymbolCone B_s1
      let W_s2 := h1SymbolCone B_s2
      let W_t := h1SymbolCone B_t
      let W_t2 := h1SymbolCone B_t2
      let L := fun v => F1 (O1.tauMod 0 i1 i2 v)
      let R := fun v => O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (F2 v))
      IsOpen B_s1 ∧ IsOpen B_s2 ∧ IsOpen B_t ∧ IsOpen B_t2 ∧
      OpModDomLiftsInto O1 0 i1 U_s1 W_s1 ∧ OpModDomLiftsInto O1 0 i2 U_s2 W_s2 ∧
      OpModDomLiftsInto O2 x2 j1 U_t W_t ∧ OpModDomLiftsInto O2 x2 j2 U_t2 W_t2 ∧
      (q1, (1 : ℂ)) ∈ W_s1 ∧ (q2, (1 : ℂ)) ∈ W_s2 ∧
      (q1', (1 : ℂ)) ∈ W_t ∧ (q2', (1 : ℂ)) ∈ W_t2 ∧
      B_s1 ⊆ V_s1 ∧ B_s2 ⊆ V_s2 ∩ N_s ∧ B_t ⊆ V_t1 ∩ N_t ∧ B_t2 ⊆ V_t2 ∧
      OpModOvPair O1 0 i1 i2 W_s2 W_s1 ∧ OpModOvPair O2 x2 j1 j2 W_t2 W_t ∧
      Set.MapsTo χ1 B_t B_s1 ∧ Set.MapsTo χInv1 B_s1 B_t ∧
      Set.MapsTo χ2 B_t2 B_s2 ∧ Set.MapsTo χInv2 B_s2 B_t2 ∧
      f1ZIsAnalytic 0 U_t (TOp i1 i2 j1 j2) ∧ f1FirstUnitClass U_t (TOp i1 i2 j1 j2) ∧
      ∃ c : ℂ, c ≠ 0 ∧
        (∀ d v, opModIsAnalytic d W_s2 v → opModEqOn W_t (L v) (opModSmul c (R v))) ∧
        (∀ (B_s' : Set H3ModQ) (W_t' : Set ((ℂ × ℂ) × ℂ)),
          IsOpen B_s' → B_s' ⊆ B_s2 → W_t' ⊆ W_t → W_t'.Nonempty →
          ∀ c' : ℂ,
          (∀ d v, opModIsAnalytic d (h1SymbolCone B_s') v →
            opModEqOn W_t' (L v) (opModSmul c' (R v))) → c' = c) := by
  intro x2 σ1 σ2 τ1 τ2 q1' q2' q1 q2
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
  have hNs : N_s ∈ 𝓝 u0_2 := hNs_o.mem_nhds hNs0
  have hNt_pre : (fun q => p1p1H3 τ2 τ1 (χInv2 q)) ⁻¹' N_t ∈ 𝓝 u0_2 :=
    hcont_t2t1 (hNt_o.mem_nhds (by
      change p1p1H3 τ2 τ1 (χInv2 u0_2) ∈ N_t
      rw [(hχ2_p u0'' hu0''2).2.1, hu0'_eq]
      exact hNt0))
  obtain ⟨r_s2, hr_s2, hBs2_fit⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds_s2 (Filter.inter_mem hNs hNt_pre))
  let B_s2 : Set H3ModQ := Metric.ball u0_2 r_s2
  have hBs2_ok := fun {q : H3ModQ} (hq : q ∈ B_s2) => (hBs2_fit hq).1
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
  have hq_Wt : (q1', (1 : ℂ)) ∈ W_t :=
    ⟨by change ![u0' 0, u0' 1] ∈ B_t; rw [h4c2_vec2_eta]; exact hu0'_Bt, one_ne_zero⟩
  have hq2'_Wt2 : (q2', (1 : ℂ)) ∈ W_t2 :=
    ⟨by change p1p1H3 τ1 τ2 u0' ∈ B_t2; exact ⟨hu0'_Bt.2.1, hu0'_Bt.2.2⟩, one_ne_zero⟩
  have hq1_Ws1 : (q1, (1 : ℂ)) ∈ W_s1 :=
    ⟨by
      change ![χ1 u0' 0, χ1 u0' 1] ∈ B_s1
      rw [h4c2_vec2_eta]
      exact (hBt_to_Bs1 u0' hu0'_Bt).1, one_ne_zero⟩
  have hq2_eq : p1p1Coord σ1 σ2 q1 = q2 := by
    have he := (hBt_to_Bs1 u0' hu0'_Bt).2
    rw [hu0''_eq] at he
    exact Prod.ext (congrFun he 0) (congrFun he 1)
  have hq2_Ws2 : (q2, (1 : ℂ)) ∈ W_s2 :=
    ⟨by
      change ![u0_2 0, u0_2 1] ∈ B_s2
      rw [h4c2_vec2_eta]
      exact Metric.mem_ball_self hr_s2, one_ne_zero⟩
  have hBt_sub_Nt : B_t ⊆ N_t := by
    intro q hq
    have hz := (hBs2_fit hq.2.2).2.2
    change p1p1H3 τ2 τ1 (χInv2 (χ2 (p1p1H3 τ1 τ2 q))) ∈ N_t at hz
    rw [(hχ2_p _ hq.2.1).2.1, h4c2_p1p1H3_inv τ1 τ2 q hq.1.2.1 hq.1.2.2] at hz
    exact hz
  have hOv2_bwd : OpModOvPair O2 x2 j2 j1 W_t W_t2 := by
    refine ⟨hOv2_fwd.2.2.2.1, hOv2_fwd.2.2.2.2.1, hWt_ov,
      hOv2_fwd.1, hOv2_fwd.2.1, hWt2_ov, ?_⟩
    intro pt hpt
    have hh := (hBs2_to_Bt _ hpt.1.2).1
    rw [(hχ2_p _ hpt.1.1).2.1] at hh
    exact ⟨hh, hpt.2⟩
  obtain ⟨tau2Inv, htau2Inv⟩ := hStd2_tauInv j1 j2
  have htau2I_B := htau2Inv W_t2 W_t hOv2_fwd hOv2_bwd
  have hgen := h4c2_opModGen0_analytic hOv2_fwd.2.2.2.1 hOv2_fwd.2.2.2.2.1
  have hinv_gen := htau2I_B.2.2.2.1 0 opModGen0 hgen
  have hχInv2_maps : Set.MapsTo χInv2 B_s2 B_t2 := fun _ hq =>
    ⟨(hχInv2_p _ (hBs2_ok hq).1.1).1, by rw [(hχInv2_p _ (hBs2_ok hq).1.1).2]; exact hq⟩
  obtain ⟨v₀, hv₀, hv₀_right⟩ := hF2_surj B_s2 B_t2 Metric.isOpen_ball (fun _ hq => (hBs2_ok hq).1.1)
    hBt2o (fun _ hq => hq.1) (fun _ hq => hq.2) hχInv2_maps 0 (tau2Inv opModGen0) hinv_gen
  have hτgen : opModEqOn W_t (O2.tauMod x2 j1 j2 (F2 v₀)) opModGen0 :=
    h4c2_opModEqOn_trans
      (htau2_B.1 0 _ _ (hF2_B.2.2.2.1 0 _ hv₀) hinv_gen hv₀_right)
      (htau2I_B.2.2.2.2.2 0 _ hgen)
  have hT_unit : f1FirstUnitClass U_t_ov (TOp i1 i2 j1 j2) :=
    h4c2_f1FirstUnitClass_mono (fun _ hz => hUov_sub_Dov hz.1.1) hTOp12.2.1
  have hRtest : ∀ p ∈ W_t, M2 v₀ 0 p.1 p.2 = 1 := by
    intro p hp
    have he := hStd2_congr j1 U_t_ov W_t 0 0 _ _ _ _ hLt_ov hT_an hT_an
      (htau2_B.2.2.2 0 _ (hF2_B.2.2.2.1 0 _ hv₀)) hgen (h4c2_f1ZEqOn_refl _ _) hτgen
    have h1 := hStd2_unit j1 U_t_ov W_t _ opModGen0 hLt_ov hT_an hT_unit hgen p hp
    exact (he 0 p hp).trans (h1.trans (by simp [opModPrincipal, opModGen0]))
  have hc_ne : c_raw ≠ 0 := by
    intro hc
    have he := hM2_eq_cM1 0 v₀ hv₀ 0 (q1', 1) hq_Wt
    change M2 v₀ 0 q1' 1 = c_raw * M1 v₀ 0 q1' 1 at he
    rw [hRtest (q1', 1) hq_Wt, hc, zero_mul] at he
    exact one_ne_zero he
  have hRatio : ∀ d v, opModIsAnalytic d W_s2 v → opModEqOn W_t (M1 v) (opModSmul c_raw⁻¹ (M2 v)) := by
    intro d v hv k p hp
    have he := hM2_eq_cM1 d v hv k p hp
    change M2 v k p.1 p.2 = c_raw * M1 v k p.1 p.2 at he
    change M1 v k p.1 p.2 = c_raw⁻¹ * M2 v k p.1 p.2
    rw [he, inv_mul_cancel_left₀ hc_ne]
  refine ⟨B_s1, B_s2, B_t, B_t2, U_s1_ov, U_s2_tube, U_t_ov, U_t2_ov,
    hBs1o, Metric.isOpen_ball, hBto, hBt2o, hLs1_ov, hLs2_tube, hLt_ov, hLt2_ov,
    hq1_Ws1, hq2_Ws2, hq_Wt, hq2'_Wt2, fun _ hq => hq.1,
    fun _ hq => ⟨(hBs2_ok hq).1.1, (hBs2_fit hq).2.1⟩,
    fun _ hq => ⟨hq.1.1.1, hBt_sub_Nt hq⟩, fun _ hq => hq.1,
    hOv1_fwd, hOv2_fwd, (fun q hq => (hBt_to_Bs1 q hq).1), hBs1_to_Bt,
    (fun _ hq => hq.2), hχInv2_maps, hT_an, hT_unit, c_raw⁻¹, inv_ne_zero hc_ne, hRatio, ?_⟩
  intro B_s' W_t' hBs'o hBs'sub hWt'sub hWt'ne c' hc'
  obtain ⟨p, hp⟩ := hWt'ne
  have hcone_sub : h1SymbolCone B_s' ⊆ W_s2 := fun _ hq => ⟨hBs'sub hq.1, hq.2⟩
  have hv₀' : opModIsAnalytic 0 (h1SymbolCone B_s') v₀ :=
    h4c2_opModIsAnalytic_mono (B := B_s') (W2 := W_s2) (h4c2_isOpen_opCone hBs'o) hcone_sub hv₀
  have hs := hc' 0 v₀ hv₀' 0 p hp
  have ht := hRatio 0 v₀ hv₀ 0 p (hWt'sub hp)
  change M1 v₀ 0 p.1 p.2 = c' * M2 v₀ 0 p.1 p.2 at hs
  change M1 v₀ 0 p.1 p.2 = c_raw⁻¹ * M2 v₀ 0 p.1 p.2 at ht
  rw [hRtest p (hWt'sub hp), mul_one] at hs ht
  exact hs.symm.trans ht

theorem S_h_4c2b_hom_overlap_retained_windows_v1_v1
    (hOverlap : T_h_4c2b_local_overlap_comparison_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1) :
    T_h_4c2b_hom_overlap_retained_windows_v1 :=
  h4c2_actual_hom_overlap_ratio hOverlap hF1 hC2a hC2b1

end ProjectiveTwistorEinsteinGerms.Cards

end
