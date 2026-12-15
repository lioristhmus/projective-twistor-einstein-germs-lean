module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_fixed_slot_straightening_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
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

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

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

private lemma h4c2_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)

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

private lemma h4c2_f1ZAdjoint_firstUnit (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic 0 U P) (hU1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  have hS := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.2 hP.2).2.2.2.2.1
  refine ⟨(h4c2_f1ZAdjoint_analytic hF1 hP).1, fun q hq => ?_⟩
  simp only [f1ZAdjoint, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero]
  rw [hS q hq, zpow_zero, one_mul]
  simpa [f1ToDrop] using hU1.2 q hq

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

private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

theorem S_j_6e_h3d_fixed_slot_straightening_inverse_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    : T_j_6e_h3d_fixed_slot_straightening_inverse_v1 := by
  intro ι O x hUOp hStd i q0 hq0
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

end ProjectiveTwistorEinsteinGerms.Cards
end
