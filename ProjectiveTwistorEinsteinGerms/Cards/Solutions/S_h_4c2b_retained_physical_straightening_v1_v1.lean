module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_retained_physical_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2_intertwiner_and_witnesses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b1_faithfulness_and_biholo_v1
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

/-! Local packages for the framed module comparison in H.4. -/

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

private theorem h4c2_f1ZEqOn_refl (U : Set F1PhasePt) (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private theorem h4c2_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private theorem h4c2_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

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

private theorem h4c2_f1DY_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DY i f q = f1DY i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DY, hev.fderiv_eq]

private theorem h4c2_f1DP_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DP i f q = f1DP i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DP, hev.fderiv_eq]

private theorem h4c2_iter_congr {U : Set F1PhasePt} (op : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (hop : ∀ f g, (∀ q ∈ U, f q = g q) → ∀ q ∈ U, op f q = op g q)
    (n : ℕ) {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, op^[n] f q = op^[n] g q := by
  induction n with
  | zero => exact hfg
  | succ k ih =>
    intro q hq
    simp only [Function.iterate_succ_apply']
    exact hop _ _ ih q hq

private theorem h4c2_f1IterY_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
  refine h4c2_iter_congr (f1DY 2) (fun _ _ h => h4c2_f1DY_congr hU 2 h) (α 2) ?_
  refine h4c2_iter_congr (f1DY 1) (fun _ _ h => h4c2_f1DY_congr hU 1 h) (α 1) ?_
  exact h4c2_iter_congr (f1DY 0) (fun _ _ h => h4c2_f1DY_congr hU 0 h) (α 0) hfg

private theorem h4c2_f1IterP_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
  refine h4c2_iter_congr (f1DP 2) (fun _ _ h => h4c2_f1DP_congr hU 2 h) (α 2) ?_
  refine h4c2_iter_congr (f1DP 1) (fun _ _ h => h4c2_f1DP_congr hU 1 h) (α 1) ?_
  exact h4c2_iter_congr (f1DP 0) (fun _ _ h => h4c2_f1DP_congr hU 0 h) (α 0) hfg

private theorem h4c2_f1ZProd_congr {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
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

private theorem h4c2_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd q _ => by simp [f1ZAdjoint, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZAdjoint, h4c2_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private theorem h4c2_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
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

private theorem h4c2_f1ZAdjoint_firstUnit (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic 0 U P) (hU1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  have hS := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.2 hP.2).2.2.2.2.1
  refine ⟨(h4c2_f1ZAdjoint_analytic hF1 hP).1, fun q hq => ?_⟩
  simp only [f1ZAdjoint, f1OfDrop, le_refl, ↓reduceIte, sub_self, Int.toNat_zero]
  rw [hS q hq, zpow_zero, one_mul]
  simpa [f1ToDrop] using hU1.2 q hq

private theorem h4c2_f1IsLocalOpMap_comp {D1 D2 D3 : Set F1PhasePt}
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

private theorem h4c2_isOpen_f1ConicSector : IsOpen f1ConicSector :=
  isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)

private theorem h4c2_isOpen_h2ConicTube (a0 : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a0 r) := by
  obtain ⟨L, hL, _⟩ := h4c2_p9ToH2_linear
  have hc : ContinuousOn (fun q : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact q) - a0‖)
      f1ConicSector := by
    have h1 : ContinuousOn (fun q : F1PhasePt => L (f1PhaseToContact q) - a0) f1ConicSector :=
      (L.continuous.continuousOn.comp h4c2_continuousOn_f1PhaseToContact (fun _ _ => Set.mem_univ _)).sub
        continuousOn_const
    simpa only [hL] using h1.norm
  exact hc.isOpen_inter_preimage h4c2_isOpen_f1ConicSector isOpen_Iio

private theorem h4c2_isConic_h2ConicTube (a0 : H2ContactPt) (r : ℝ) :
    f1IsConic (h2ConicTube a0 r) := by
  intro q ⟨hq0, hqr⟩ c hc
  refine ⟨mul_ne_zero hc hq0, ?_⟩
  simpa only [h4c2_f1PhaseToContact_smul _ hc] using hqr

private theorem h4c2_f1IsSheafLocalOpMap_comp' {D1 D2 D3 : Set F1PhasePt}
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

private theorem h4c2_opModEqOn_refl (W : Set ((ℂ × ℂ) × ℂ)) (m : OpModSec) :
    opModEqOn W m m := fun _ _ _ => rfl

private theorem h4c2_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h : opModEqOn W m1 m2) : opModEqOn W m2 m1 :=
  fun d pt hpt => (h d pt hpt).symm

private theorem h4c2_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 m3 : OpModSec}
    (h12 : opModEqOn W m1 m2) (h23 : opModEqOn W m2 m3) : opModEqOn W m1 m3 :=
  fun d pt hpt => (h12 d pt hpt).trans (h23 d pt hpt)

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

private theorem h4c2_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]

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

private theorem h4c2_sky_comp_local_biholo
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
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
    (hV1o : IsOpen V1) (hq0V1 : (![q0.1, q0.2] : H3ModQ) ∈ V1) (hrZ1 : 0 < rZ1) (hrTh1 : 0 < rTh1)
    (hU1o : IsOpen U1) (hU1c : f1IsConic U1) (hU1_sub : U1 ⊆ O1.UOp i)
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
    (hV2o : IsOpen V2) (hq0'V2 : (![q0'.1, q0'.2] : H3ModQ) ∈ V2) (hrZ2 : 0 < rZ2) (hrTh2 : 0 < rTh2)
    (hV2_dom : ∀ q ∈ V2, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O2.modDom (h.base 0) j)
    (hU2o : IsOpen U2) (hU2c : f1IsConic U2) (hU2_sub : U2 ⊆ O2.UOp j)
    (hphi2_an : AnalyticOnNhd ℂ phi2 (h3Tube V2 rZ2 rTh2))
    (hphi2Inv_an : AnalyticOnNhd ℂ phi2Inv U2)
    (hphi2_maps : Set.MapsTo phi2 (h3Tube V2 rZ2 rTh2) U2)
    (hphi2Inv_maps : Set.MapsTo phi2Inv U2 (h3Tube V2 rZ2 rTh2))
    (hphi2_l : ∀ q ∈ h3Tube V2 rZ2 rTh2, phi2Inv (phi2 q) = q)
    (hphi2_r : ∀ z ∈ U2, phi2 (phi2Inv z) = z)
    (hphi2_hom : ∀ q ∈ h3Tube V2 rZ2 rTh2, ∀ c : ℂ, c ≠ 0 →
      phi2 (q.1, c • q.2) = ((phi2 q).1, c • (phi2 q).2))
    (hphi2Inv_hom : ∀ z ∈ U2, ∀ c : ℂ, c ≠ 0 →
      phi2Inv (z.1, c • z.2) = ((phi2Inv z).1, c • (phi2Inv z).2))
    (hphi2_1f : ∀ q ∈ h3Tube V2 rZ2 rTh2, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (phi2 q).2 a * (fderiv ℂ phi2 q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    (hphi2_lam : ∀ q ∈ h3Tube V2 rZ2 rTh2 ∩ h3Lambda0Set,
      let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧
        phi2 q = f1ContactToPhase
          (atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) j) t')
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
      IsOpen U_t_loc ∧ f1IsConic U_t_loc ∧
        U_t_loc ⊆ U2 ∩ {q ∈ opCompDtgt O1 O2 h i j |
          atlasCoord O1.phiY (h.fInv (j, f1PhaseToContact q)) i ∈ h.Vsrc i} ∧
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
        Φ_comp (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0])) :=
  hC2b1.2.2 ι κ O1 O2 h i j q0 q0' V1 V2 rZ1 rTh1 rZ2 rTh2 U1 U2 phi1 phi1Inv phi2 phi2Inv
    hAt1 hAt2 hSky1 hHol1 hDarb1 hDarb2 hUOp1o hUOp2o hStd1 hStd2 hVsrc hVtgt hf hfInv hbij
    hunit_d hunit_c hV1o hq0V1 hrZ1 hrTh1 hU1o hU1c hU1_sub hphi1_an hphi1Inv_an hphi1_maps hphi1Inv_maps
    hphi1_l hphi1_r hphi1_hom hphi1Inv_hom hphi1_1f hphi1_lam
    hV2o hq0'V2 hrZ2 hrTh2 hV2_dom hU2o hU2c hU2_sub hphi2_an hphi2Inv_an hphi2_maps hphi2Inv_maps
    hphi2_l hphi2_r hphi2_hom hphi2Inv_hom hphi2_1f hphi2_lam hdtgt0 hdsrc0 hmaps0 hnear

private theorem h4c2_local_semi_F_semi
    (hG1 : T_g_1_local_model_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {kOp : ι → κ → F1ZSym → F1ZSym}
    (i : ι) (j : κ)
    (hStd1 : OpIsLocallyStandardModuleAtV2 O1 0) (hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    {V1 V2 V_s1 V_s' V_t0 V_t1 V_t' Va Vb : Set H3ModQ}
    {rZ1 rTh1 rZ2 rTh2 rZ_s1 rTh_s1 rZ_t0 rTh_t0 rZ_t1 rTh_t1 rZ' rTh' : ℝ}
    {U1 U2 U_src_q U_tgt_q : Set F1PhasePt}
    {phi1 phi1Inv phi2 phi2Inv : F1PhasePt → F1PhasePt}
    {st1 st1Inv st2 : F1ZSym → F1ZSym}
    {iso1 iso1Inv iso2 iso2Inv : OpModSec → OpModSec}
    {χ : H3ModQ → H3ModQ} {lam : H3ModQ → ℂ} {τ : (Fin 0 → ℂ) → OpModSec → OpModSec}
    (hVao : IsOpen Va) (hVbo : IsOpen Vb) (hmap : Set.MapsTo χ Vb Va)
    (hVa_s' : Va ⊆ V_s') (hVa_s1 : Va ⊆ V_s1) (hVa_V1 : Va ⊆ V1)
    (hVb_t' : Vb ⊆ V_t') (hVb_t1 : Vb ⊆ V_t1) (hVb_t0 : Vb ⊆ V_t0) (hVb_V2 : Vb ⊆ V2)
    (hrZ1 : 0 < rZ1) (hrTh1 : 0 < rTh1) (hrZ2 : 0 < rZ2) (hrTh2 : 0 < rTh2)
    (hrZ_s1 : 0 < rZ_s1) (hrZ_s1_le : rZ_s1 ≤ rZ1) (hrTh_s1 : 0 < rTh_s1) (hrTh_s1_le : rTh_s1 ≤ rTh1)
    (hrZ_t0 : 0 < rZ_t0) (hrTh_t0 : 0 < rTh_t0)
    (hrZ' : 0 < rZ') (hrZ'_le : rZ' ≤ rZ_t1) (hrZ'_le_2 : rZ' ≤ rZ2)
    (hrTh' : 0 < rTh') (hrTh'_le : rTh' ≤ rTh_t1) (hrTh'_le_2 : rTh' ≤ rTh2)
    (hTs1_sub1 : h3Tube V_s1 rZ_s1 rTh_s1 ⊆ h3Tube V1 rZ1 rTh1)
    (hTt1_sub0 : h3Tube V_t1 rZ_t1 rTh_t1 ⊆ h3Tube V_t0 rZ_t0 rTh_t0)
    (hTt1_sub2 : h3Tube V_t1 rZ_t1 rTh_t1 ⊆ h3Tube V2 rZ2 rTh2)
    (hU2_sub : U2 ⊆ O2.UOp j)
    (hUsq_o : IsOpen U_src_q) (hUsq_c : f1IsConic U_src_q) (hUsq_U1 : U_src_q ⊆ U1)
    (hUtq_o : IsOpen U_tgt_q) (hUtq_c : f1IsConic U_tgt_q) (hUtq_U2 : U_tgt_q ⊆ U2)
    (hOp_Utq_Usq : Set.MapsTo (opCompPhaseMap O1 h i j) U_tgt_q U_src_q)
    (hphi1_an : AnalyticOnNhd ℂ phi1 (h3Tube V1 rZ1 rTh1))
    (hphi1Inv_an : AnalyticOnNhd ℂ phi1Inv U1)
    (hphi1_l : ∀ q ∈ h3Tube V1 rZ1 rTh1, phi1Inv (phi1 q) = q)
    (hphi1_hom : ∀ q ∈ h3Tube V1 rZ1 rTh1, ∀ c : ℂ, c ≠ 0 → phi1 (q.1, c • q.2) = ((phi1 q).1, c • (phi1 q).2))
    (hphi1Inv_hom : ∀ z ∈ U1, ∀ c : ℂ, c ≠ 0 → phi1Inv (z.1, c • z.2) = ((phi1Inv z).1, c • (phi1Inv z).2))
    (hphi1_lam : ∀ q ∈ h3Tube V1 rZ1 rTh1 ∩ h3Lambda0Set,
      let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧ phi1 q = f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q2) i) t')
    (hphi1_Ts1 : Set.MapsTo phi1 (h3Tube V_s1 rZ_s1 rTh_s1) U_src_q)
    (hphi2_an : AnalyticOnNhd ℂ phi2 (h3Tube V2 rZ2 rTh2))
    (hphi2Inv_an : AnalyticOnNhd ℂ phi2Inv U2)
    (hphi2_l : ∀ q ∈ h3Tube V2 rZ2 rTh2, phi2Inv (phi2 q) = q)
    (hphi2_r : ∀ z ∈ U2, phi2 (phi2Inv z) = z)
    (hphi2_hom : ∀ q ∈ h3Tube V2 rZ2 rTh2, ∀ c : ℂ, c ≠ 0 → phi2 (q.1, c • q.2) = ((phi2 q).1, c • (phi2 q).2))
    (hphi2Inv_hom : ∀ z ∈ U2, ∀ c : ℂ, c ≠ 0 → phi2Inv (z.1, c • z.2) = ((phi2Inv z).1, c • (phi2Inv z).2))
    (hphi2_lam : ∀ q ∈ h3Tube V2 rZ2 rTh2 ∩ h3Lambda0Set,
      let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧ phi2 q = f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) j) t')
    (hphi2_Tt1 : Set.MapsTo phi2 (h3Tube V_t1 rZ_t1 rTh_t1) U_tgt_q)
    (hχ_an : AnalyticOnNhd ℂ χ V_t0)
    (hlam_ne : ∀ q ∈ V_t0, lam q ≠ 0)
    (hΦc_an : AnalyticOnNhd ℂ (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))) (h3Tube V_t0 rZ_t0 rTh_t0))
    (hΦc_hom : ∀ pt ∈ h3Tube V_t0 rZ_t0 rTh_t0, ∀ c : ℂ, c ≠ 0 →
      (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))) (pt.1, c • pt.2) =
      (((fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))) pt).1,
       c • ((fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))) pt).2))
    (hΦc_lam : ∀ q ∈ V_t0, ∀ t : ℂ, t ≠ 0 →
      (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))) (![0, q 0, q 1], ![t, 0, 0]) =
      (![0, (χ q) 0, (χ q) 1], ![lam q * t, 0, 0]))
    (hst1_sl : f1IsSheafLocalOpMap U1 (h3Tube V1 rZ1 rTh1) st1 phi1)
    (hst1_inv_l : ∀ V, IsOpen V → f1IsConic V → V ⊆ U1 → ∀ m P, f1ZIsAnalytic m V P → f1ZEqOn V (st1Inv (st1 P)) P)
    (hst2_sl : f1IsSheafLocalOpMap U2 (h3Tube V2 rZ2 rTh2) st2 phi2)
    (hkOp_sl_q : f1IsSheafLocalOpMap U_src_q U_tgt_q (kOp i j) (opCompPhaseMap O1 h i j))
    (hiso1 : ∀ (V'' : Set H3ModQ), IsOpen V'' → V'' ⊆ V1 →
      let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 → opModEqOn W'' m1 m2 →
        opModEqOn W'' (iso1 m1) (iso1 m2) ∧ opModEqOn W'' (iso1Inv m1) (iso1Inv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' (iso1 (opModAdd m1 m2)) (opModAdd (iso1 m1) (iso1 m2)) ∧
        opModEqOn W'' (iso1Inv (opModAdd m1 m2)) (opModAdd (iso1Inv m1) (iso1Inv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
        opModEqOn W'' (iso1 (opModSmul c v)) (opModSmul c (iso1 v)) ∧
        opModEqOn W'' (iso1Inv (opModSmul c v)) (opModSmul c (iso1Inv v))) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso1 v) ∧ opModIsAnalytic d W'' (iso1Inv v)) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModEqOn W'' (iso1Inv (iso1 v)) v ∧ opModEqOn W'' (iso1 (iso1Inv v)) v) ∧
      (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ),
        0 < rZ'' → rZ'' ≤ rZ1 → 0 < rTh'' → rTh'' ≤ rTh1 →
        IsOpen U'' → f1IsConic U'' → U'' ⊆ U1 →
        Set.MapsTo phi1 (h3Tube V'' rZ'' rTh'') U'' →
        ∀ m d P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
          opModEqOn W'' (iso1 (O1.modAct 0 i P v)) (opStdModAct m d (st1 P) (iso1 v))))
    (hiso2 : ∀ (V'' : Set H3ModQ), IsOpen V'' → V'' ⊆ V2 →
      let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 → opModEqOn W'' m1 m2 →
        opModEqOn W'' (iso2 m1) (iso2 m2) ∧ opModEqOn W'' (iso2Inv m1) (iso2Inv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' (iso2 (opModAdd m1 m2)) (opModAdd (iso2 m1) (iso2 m2)) ∧
        opModEqOn W'' (iso2Inv (opModAdd m1 m2)) (opModAdd (iso2Inv m1) (iso2Inv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
        opModEqOn W'' (iso2 (opModSmul c v)) (opModSmul c (iso2 v)) ∧
        opModEqOn W'' (iso2Inv (opModSmul c v)) (opModSmul c (iso2Inv v))) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso2 v) ∧ opModIsAnalytic d W'' (iso2Inv v)) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModEqOn W'' (iso2Inv (iso2 v)) v ∧ opModEqOn W'' (iso2 (iso2Inv v)) v) ∧
      (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ),
        0 < rZ'' → rZ'' ≤ rZ2 → 0 < rTh'' → rTh'' ≤ rTh2 →
        IsOpen U'' → f1IsConic U'' → U'' ⊆ U2 →
        Set.MapsTo phi2 (h3Tube V'' rZ'' rTh'') U'' →
        ∀ m d P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
          opModEqOn W'' (iso2 (O2.modAct (h.base 0) j P v)) (opStdModAct m d (st2 P) (iso2 v))))
    (hτ0_semi : ∀ (Vs' Vt' : Set H3ModQ) (rZ1' rTh1' rZ2' rTh2' : ℝ),
      IsOpen Vs' → Vs' ⊆ V_s' → IsOpen Vt' → Vt' ⊆ V_t' →
      0 < rZ1' → rZ1' ≤ rZ_s1 → 0 < rTh1' → rTh1' ≤ rTh_s1 →
      0 < rZ2' → rZ2' ≤ rZ' → 0 < rTh2' → rTh2' ≤ rTh' →
      Set.MapsTo χ Vt' Vs' →
      Set.MapsTo (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))) (h3Tube Vt' rZ2' rTh2') (h3Tube Vs' rZ1' rTh1') →
      h4IsOpModSemiOn (h3Tube Vs' rZ1' rTh1')
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vs' ∧ pt.2 ≠ 0}
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vt' ∧ pt.2 ≠ 0}
        h4GermStdModAct h4GermStdModAct (fun P => st2 (kOp i j (st1Inv P))) (τ 0))
    (U1_loc U2_loc : Set F1PhasePt)
    (hL1 : OpModDomLiftsInto O1 0 i U1_loc {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Va ∧ pt.2 ≠ 0})
    (hL2 : OpModDomLiftsInto O2 (h.base 0) j U2_loc {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vb ∧ pt.2 ≠ 0})
    (hmapU : Set.MapsTo (opCompPhaseMap O1 h i j) U2_loc U1_loc)
    (m d : ℤ) (P : F1ZSym) (v : OpModSec)
    (hP : f1ZIsAnalytic m U1_loc P)
    (hv : opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Va ∧ pt.2 ≠ 0} v) :
    opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vb ∧ pt.2 ≠ 0}
      (iso2Inv (τ 0 (iso1 (O1.modAct 0 i P v))))
      (O2.modAct (h.base 0) j (kOp i j P) (iso2Inv (τ 0 (iso1 v)))) := by
  let x2 := h.base 0
  let Φ_comp : F1PhasePt → F1PhasePt := fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))
  let ψ_comp : F1ZSym → F1ZSym := fun A => st2 (kOp i j (st1Inv A))
  let F : OpModSec → OpModSec := fun u => iso2Inv (τ 0 (iso1 u))
  let Wa : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Va ∧ pt.2 ≠ 0}
  intro k pt hpt
  -- Pointwise kOp-semilinearity at pt ∈ Wb by shrinking local tubes inside U1_loc ∩ U_src_q and U2_loc ∩ U_tgt_q
  let w' : H3ModQ := ![pt.1.1, pt.1.2]
  let w : H3ModQ := χ w'
  have hw'_Vb : w' ∈ Vb := hpt.1
  have hw_Va : w ∈ Va := hmap hw'_Vb
  have hbw : h3BaseQ ((![0, w 0, w 1], ![(1 : ℂ), 0, 0]) : F1PhasePt) = w := h4c2_vec2_eta w
  have hphi1_w_mem : phi1 (![0, w 0, w 1], ![(1 : ℂ), 0, 0]) ∈ U1_loc ∩ U_src_q := by
    have hw_T1 : ((![0, w 0, w 1], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V1 rZ1 rTh1 :=
      ⟨one_ne_zero, by rw [hbw]; exact hVa_V1 (hw_Va), by simp [hrZ1], by simp [hrTh1], by simp [hrTh1]⟩
    obtain ⟨t1, ht1, hp1⟩ := hphi1_lam ((![0, w 0, w 1], ![(1 : ℂ), 0, 0]) : F1PhasePt)
      ⟨hw_T1, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hp1' : phi1 (![0, w 0, w 1], ![(1 : ℂ), 0, 0]) =
        f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (w 0, w 1)) i) t1 := hp1
    exact ⟨by rw [hp1']; exact (hL1.2.2.2.2.2.2 ((w 0, w 1), t1) ⟨by rw [h4c2_vec2_eta w]; exact hw_Va, ht1⟩).2,
      hphi1_Ts1 ⟨one_ne_zero, by rw [hbw]; exact hVa_s1 (hw_Va), by simp [hrZ_s1], by simp [hrTh_s1], by simp [hrTh_s1]⟩⟩
  have hphi2_w'_mem : phi2 (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) ∈ U2_loc ∩ U_tgt_q := by
    have hw'_T2 : ((![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V2 rZ2 rTh2 :=
      ⟨one_ne_zero, by change ![w' 0, w' 1] ∈ V2; rw [h4c2_vec2_eta]; exact hVb_V2 hw'_Vb, by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩
    obtain ⟨t2, ht2, hp2⟩ := hphi2_lam ((![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) : F1PhasePt)
      ⟨hw'_T2, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hp2' : phi2 (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (w' 0, w' 1)) j) t2 := hp2
    exact ⟨by rw [hp2']; exact (hL2.2.2.2.2.2.2 ((w' 0, w' 1), t2) ⟨by rw [h4c2_vec2_eta w']; exact hw'_Vb, ht2⟩).2,
      hphi2_Tt1 ⟨one_ne_zero, by change ![w' 0, w' 1] ∈ V_t1; rw [h4c2_vec2_eta]; exact hVb_t1 hw'_Vb,
        by simp [lt_of_lt_of_le hrZ' hrZ'_le], by simp [lt_of_lt_of_le hrTh' hrTh'_le],
        by simp [lt_of_lt_of_le hrTh' hrTh'_le]⟩⟩
  -- Shrink B_w ⊆ Va around w so phi1(h3Tube B_w rZw1 rThw1) ⊆ U1_loc ∩ U_src_q
  have hc_p1 : ContinuousAt phi1 (![0, w 0, w 1], ![(1 : ℂ), 0, 0]) :=
    (hphi1_an _ ⟨one_ne_zero, by rw [hbw]; exact hVa_V1 (hw_Va), by simp [hrZ1], by simp [hrTh1], by simp [hrTh1]⟩).continuousAt
  obtain ⟨δ1, hδ1, hδ1_sub⟩ := Metric.mem_nhds_iff.mp (hc_p1 ((hL1.1.inter hUsq_o).mem_nhds hphi1_w_mem))
  obtain ⟨δ1', hδ1', hδ1'_sub⟩ := Metric.isOpen_iff.mp hVao w hw_Va
  let r_w1 := min δ1' (δ1 / 2)
  let rZ_w1 := min rZ_s1 (δ1 / 2)
  let rTh_w1 := min rTh_s1 (δ1 / 2)
  have hr_w1 : 0 < r_w1 := lt_min hδ1' (half_pos hδ1)
  have hrZ_w1 : 0 < rZ_w1 := lt_min hrZ_s1 (half_pos hδ1)
  have hrTh_w1 : 0 < rTh_w1 := lt_min hrTh_s1 (half_pos hδ1)
  let B_w1 : Set H3ModQ := Metric.ball w r_w1
  have hBw1_sub : B_w1 ⊆ Va := (Metric.ball_subset_ball (min_le_left _ _)).trans hδ1'_sub
  have hphi1_Bw1 : Set.MapsTo phi1 (h3Tube B_w1 rZ_w1 rTh_w1) (U1_loc ∩ U_src_q) := fun z hz => by
    have hz_T1 : z ∈ h3Tube V1 rZ1 rTh1 :=
      hTs1_sub1 ⟨hz.1, hVa_s1 ((hBw1_sub hz.2.1)), lt_of_lt_of_le hz.2.2.1 (min_le_left _ _),
        lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩
    have hb : ‖h3BaseQ z - w‖ < r_w1 := by
      simpa [B_w1, Metric.mem_ball, dist_eq_norm] using hz.2.1
    have hsc : (z.1, (z.2 0)⁻¹ • z.2) ∈ Metric.ball (![0, w 0, w 1], ![(1 : ℂ), 0, 0]) δ1 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hδ1]
        intro a; fin_cases a
        · simpa using lt_of_lt_of_le hz.2.2.1 ((min_le_right _ _).trans (by linarith))
        · exact lt_of_le_of_lt (by simpa [h3BaseQ] using norm_le_pi_norm (h3BaseQ z - w) 0)
            (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
        · exact lt_of_le_of_lt (by simpa [h3BaseQ] using norm_le_pi_norm (h3BaseQ z - w) 1)
            (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
      · rw [dist_eq_norm, pi_norm_lt_iff hδ1]
        intro a; fin_cases a
        · simp [inv_mul_cancel₀ hz.1, hδ1]
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hz.2.2.2.1 ((min_le_right _ _).trans (by linarith))
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hz.2.2.2.2 ((min_le_right _ _).trans (by linarith))
    have hmem := hδ1_sub hsc
    have hcon : phi1 (z.1, (z.2 0)⁻¹ • z.2) ∈ U1_loc ∧ phi1 (z.1, (z.2 0)⁻¹ • z.2) ∈ U_src_q := hmem
    have hmem2 : ((phi1 (z.1, (z.2 0)⁻¹ • z.2)).1, (z.2 0) • (phi1 (z.1, (z.2 0)⁻¹ • z.2)).2) ∈ U1_loc ∩ U_src_q :=
      ⟨hL1.2.1 _ hcon.1 (z.2 0) hz.1, hUsq_c _ hcon.2 (z.2 0) hz.1⟩
    rw [← hphi1_hom _ (h4c2_isConic_h3Tube V1 rZ1 rTh1 z hz_T1 (z.2 0)⁻¹ (inv_ne_zero hz.1)) (z.2 0) hz.1,
      smul_smul, mul_inv_cancel₀ hz.1, one_smul] at hmem2
    exact hmem2
  -- Shrink B_w2 ⊆ Vb around w' so χ(B_w2) ⊆ B_w1, phi2(T_w2) ⊆ U2_loc ∩ U_tgt_q, Φ_comp(T_w2) ⊆ T_w1
  have hbw' : h3BaseQ ((![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) : F1PhasePt) = w' := h4c2_vec2_eta w'
  have hΦ_w' : Φ_comp (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) ∈ h3Tube B_w1 rZ_w1 rTh_w1 := by
    have hlam1 := hΦc_lam w' (hVb_t0 (hw'_Vb)) 1 one_ne_zero
    change (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt)))
      (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) ∈ h3Tube B_w1 rZ_w1 rTh_w1
    rw [hlam1, mul_one]
    exact ⟨hlam_ne w' (hVb_t0 hw'_Vb),
      by change ![w 0, w 1] ∈ B_w1; rw [h4c2_vec2_eta]; exact Metric.mem_ball_self hr_w1,
      by simp [hrZ_w1], by simp [hrTh_w1], by simp [hrTh_w1]⟩
  have hc_χw : ContinuousAt χ w' := (hχ_an w' (hVb_t0 (hw'_Vb))).continuousAt
  have hc_p2 : ContinuousAt phi2 (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) :=
    (hphi2_an _ ⟨one_ne_zero, by rw [hbw']; exact hVb_V2 (hw'_Vb), by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩).continuousAt
  have hc_Φw : ContinuousAt Φ_comp (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) :=
    (hΦc_an _ ⟨one_ne_zero, by rw [hbw']; exact hVb_t0 (hw'_Vb), by simp [hrZ_t0], by simp [hrTh_t0], by simp [hrTh_t0]⟩).continuousAt
  obtain ⟨δ2_χ, hδ2_χ, hδ2_χ_sub⟩ := Metric.mem_nhds_iff.mp (hc_χw (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_w1)))
  obtain ⟨δ2_v, hδ2_v, hδ2_v_sub⟩ := Metric.isOpen_iff.mp hVbo w' hw'_Vb
  obtain ⟨δ2_p, hδ2_p, hδ2_p_sub⟩ := Metric.mem_nhds_iff.mp (hc_p2 ((hL2.1.inter hUtq_o).mem_nhds hphi2_w'_mem))
  obtain ⟨δ2_Φ, hδ2_Φ, hδ2_Φ_sub⟩ := Metric.mem_nhds_iff.mp
    (hc_Φw ((h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_w1 rTh_w1).mem_nhds hΦ_w'))
  let δ2 := min δ2_p δ2_Φ
  have hδ2 : 0 < δ2 := lt_min hδ2_p hδ2_Φ
  let r_w2 := min (min δ2_v δ2_χ) (δ2 / 2)
  let rZ_w2 := min rZ' (δ2 / 2)
  let rTh_w2 := min rTh' (δ2 / 2)
  have hr_w2 : 0 < r_w2 := lt_min (lt_min hδ2_v hδ2_χ) (half_pos hδ2)
  have hrZ_w2 : 0 < rZ_w2 := lt_min hrZ' (half_pos hδ2)
  have hrTh_w2 : 0 < rTh_w2 := lt_min hrTh' (half_pos hδ2)
  let B_w2 : Set H3ModQ := Metric.ball w' r_w2
  have hBw2_sub : B_w2 ⊆ Vb := (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hδ2_v_sub
  have hχ_Bw : Set.MapsTo χ B_w2 B_w1 := fun u hu =>
    hδ2_χ_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu)
  have hTw2_sc : ∀ z ∈ h3Tube B_w2 rZ_w2 rTh_w2,
      (z.1, (z.2 0)⁻¹ • z.2) ∈ Metric.ball (![0, w' 0, w' 1], ![(1 : ℂ), 0, 0]) δ2 := by
    intro z hz
    have hb : ‖h3BaseQ z - w'‖ < r_w2 := by
      simpa [B_w2, Metric.mem_ball, dist_eq_norm] using hz.2.1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hδ2]
      intro a; fin_cases a
      · simpa using lt_of_lt_of_le hz.2.2.1 ((min_le_right _ _).trans (by linarith))
      · exact lt_of_le_of_lt (by simpa [h3BaseQ] using norm_le_pi_norm (h3BaseQ z - w') 0)
          (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
      · exact lt_of_le_of_lt (by simpa [h3BaseQ] using norm_le_pi_norm (h3BaseQ z - w') 1)
          (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
    · rw [dist_eq_norm, pi_norm_lt_iff hδ2]
      intro a; fin_cases a
      · simp [inv_mul_cancel₀ hz.1, hδ2]
      · simpa [div_eq_inv_mul] using lt_of_lt_of_le hz.2.2.2.1 ((min_le_right _ _).trans (by linarith))
      · simpa [div_eq_inv_mul] using lt_of_lt_of_le hz.2.2.2.2 ((min_le_right _ _).trans (by linarith))
  have hphi2_Bw2 : Set.MapsTo phi2 (h3Tube B_w2 rZ_w2 rTh_w2) (U2_loc ∩ U_tgt_q) := fun z hz => by
    have hz_T2 : z ∈ h3Tube V2 rZ2 rTh2 :=
      hTt1_sub2 ⟨hz.1, hVb_t1 (hBw2_sub hz.2.1),
        lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans hrZ'_le),
        lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans hrTh'_le),
        lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans hrTh'_le)⟩
    have hmem := hδ2_p_sub (Metric.ball_subset_ball (min_le_left _ _) (hTw2_sc z hz))
    have hmem2 : ((phi2 (z.1, (z.2 0)⁻¹ • z.2)).1, (z.2 0) • (phi2 (z.1, (z.2 0)⁻¹ • z.2)).2) ∈ U2_loc ∩ U_tgt_q :=
      ⟨hL2.2.1 _ hmem.1 (z.2 0) hz.1, hUtq_c _ hmem.2 (z.2 0) hz.1⟩
    rw [← hphi2_hom _ (h4c2_isConic_h3Tube V2 rZ2 rTh2 z hz_T2 (z.2 0)⁻¹ (inv_ne_zero hz.1)) (z.2 0) hz.1,
      smul_smul, mul_inv_cancel₀ hz.1, one_smul] at hmem2
    exact hmem2
  have hΦ_Bw : Set.MapsTo Φ_comp (h3Tube B_w2 rZ_w2 rTh_w2) (h3Tube B_w1 rZ_w1 rTh_w1) := fun z hz => by
    have hz_T0 : z ∈ h3Tube V_t0 rZ_t0 rTh_t0 :=
      hTt1_sub0 ⟨hz.1, hVb_t1 (hBw2_sub hz.2.1),
        lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans hrZ'_le),
        lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans hrTh'_le),
        lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans hrTh'_le)⟩
    have hmem := h4c2_isConic_h3Tube B_w1 rZ_w1 rTh_w1 _
      (hδ2_Φ_sub (Metric.ball_subset_ball (min_le_right _ _) (hTw2_sc z hz))) (z.2 0) hz.1
    rw [← hΦc_hom _ (h4c2_isConic_h3Tube V_t0 rZ_t0 rTh_t0 z hz_T0 (z.2 0)⁻¹ (inv_ne_zero hz.1)) (z.2 0) hz.1,
      smul_smul, mul_inv_cancel₀ hz.1, one_smul] at hmem
    exact hmem
  -- Now compute F (O1.modAct 0 i P v) = O2.modAct x2 j (kOp i j P) (F v) on opCone B_w2
  let W_w1 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_w1 ∧ p.2 ≠ 0}
  let W_w2 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ B_w2 ∧ p.2 ≠ 0}
  let U_w1 : Set F1PhasePt := {z ∈ U1_loc ∩ U_src_q | phi1Inv z ∈ h3Tube B_w1 rZ_w1 rTh_w1}
  let U_w2 : Set F1PhasePt := {z ∈ U2_loc ∩ U_tgt_q | phi2Inv z ∈ h3Tube B_w2 rZ_w2 rTh_w2}
  have hUw1_o : IsOpen U_w1 :=
    (hphi1Inv_an.continuousOn.mono (fun _ hz => hUsq_U1 (hz.2))).isOpen_inter_preimage
      (hL1.1.inter hUsq_o) (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_w1 rTh_w1)
  have hUw1_c : f1IsConic U_w1 := fun z hz c hc =>
    ⟨⟨hL1.2.1 z hz.1.1 c hc, hUsq_c z hz.1.2 c hc⟩, by
      rw [hphi1Inv_hom z (hUsq_U1 (hz.1.2)) c hc]
      exact h4c2_isConic_h3Tube B_w1 rZ_w1 rTh_w1 _ hz.2 c hc⟩
  have hUw2_o : IsOpen U_w2 :=
    (hphi2Inv_an.continuousOn.mono (fun _ hz => hUtq_U2 hz.2)).isOpen_inter_preimage
      (hL2.1.inter hUtq_o) (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_w2 rTh_w2)
  have hUw2_c : f1IsConic U_w2 := fun z hz c hc =>
    ⟨⟨hL2.2.1 z hz.1.1 c hc, hUtq_c z hz.1.2 c hc⟩, by
      rw [hphi2Inv_hom z (hUtq_U2 hz.1.2) c hc]
      exact h4c2_isConic_h3Tube B_w2 rZ_w2 rTh_w2 _ hz.2 c hc⟩
  have hphi1_Uw1 : Set.MapsTo phi1 (h3Tube B_w1 rZ_w1 rTh_w1) U_w1 := fun z hz =>
    ⟨hphi1_Bw1 hz, by rw [hphi1_l z (hTs1_sub1 ⟨hz.1, hVa_s1 ((hBw1_sub hz.2.1)),
      lt_of_lt_of_le hz.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _),
      lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩)]; exact hz⟩
  have hphi2_Uw2 : Set.MapsTo phi2 (h3Tube B_w2 rZ_w2 rTh_w2) U_w2 := fun z hz =>
    ⟨hphi2_Bw2 hz, by rw [hphi2_l z (hTt1_sub2 ⟨hz.1, hVb_t1 (hBw2_sub hz.2.1),
      lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans hrZ'_le),
      lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans hrTh'_le),
      lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans hrTh'_le)⟩)]; exact hz⟩
  have hop_Uw : Set.MapsTo (opCompPhaseMap O1 h i j) U_w2 U_w1 := fun z hz => by
    have hp2_inv : phi2 (phi2Inv z) = z := hphi2_r z (hUtq_U2 hz.1.2)
    have hΦc_z : phi1Inv (opCompPhaseMap O1 h i j z) = Φ_comp (phi2Inv z) := by
      dsimp only [Φ_comp]; rw [hp2_inv]
    exact ⟨⟨hmapU hz.1.1, hOp_Utq_Usq hz.1.2⟩,
      by rw [hΦc_z]; exact hΦ_Bw hz.2⟩
  have hP_Uw1 : f1ZIsAnalytic m U_w1 P := h4c2_f1ZIsAnalytic_mono hUw1_o hUw1_c (fun _ hz => hz.1.1) hP
  have hv_Ww1 : opModIsAnalytic d W_w1 v :=
    h4c2_opModIsAnalytic_mono (B := B_w1) (W2 := Wa) (h4c2_isOpen_opCone Metric.isOpen_ball) (fun p hp => ⟨hBw1_sub hp.1, hp.2⟩) hv
  have hst1P_an : f1ZIsAnalytic m (h3Tube B_w1 rZ_w1 rTh_w1) (st1 P) :=
    ((hst1_sl U_w1 (h3Tube B_w1 rZ_w1 rTh_w1) hUw1_o hUw1_c (fun _ hz => hUsq_U1 (hz.1.2))
      (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_w1 rTh_w1) (h4c2_isConic_h3Tube _ _ _)
      (fun z hz => hTs1_sub1 ⟨hz.1, hVa_s1 ((hBw1_sub hz.2.1)),
        lt_of_lt_of_le hz.2.2.1 (min_le_left _ _), lt_of_lt_of_le hz.2.2.2.1 (min_le_left _ _),
        lt_of_lt_of_le hz.2.2.2.2 (min_le_left _ _)⟩) hphi1_Uw1).2.2.2.2.1 m P hP_Uw1).1
  have hψ_eq : f1ZEqOn (h3Tube B_w2 rZ_w2 rTh_w2) (ψ_comp (st1 P)) (st2 (kOp i j P)) := by
    have h1 := hst1_inv_l U_w1 hUw1_o hUw1_c (fun _ hz => hUsq_U1 (hz.1.2)) m P hP_Uw1
    have h2 := (hkOp_sl_q U_w1 U_w2 hUw1_o hUw1_c (fun _ hz => hz.1.2) hUw2_o hUw2_c
      (fun _ hz => hz.1.2) hop_Uw).1 _ _ h1
    have h3 := (hst2_sl U_w2 (h3Tube B_w2 rZ_w2 rTh_w2) hUw2_o hUw2_c
      (fun _ hz => hUtq_U2 hz.1.2)
      (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_w2 rTh_w2) (h4c2_isConic_h3Tube _ _ _)
      (fun z hz => hTt1_sub2 ⟨hz.1, hVb_t1 (hBw2_sub hz.2.1),
        lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans hrZ'_le),
        lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans hrTh'_le),
        lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans hrTh'_le)⟩) hphi2_Uw2).1 _ _ h2
    exact h3
  have hst2kP_an : f1ZIsAnalytic m (h3Tube B_w2 rZ_w2 rTh_w2) (st2 (kOp i j P)) :=
    ((hst2_sl U_w2 (h3Tube B_w2 rZ_w2 rTh_w2) hUw2_o hUw2_c
      (fun _ hz => hUtq_U2 hz.1.2)
      (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_w2 rTh_w2) (h4c2_isConic_h3Tube _ _ _)
      (fun z hz => hTt1_sub2 ⟨hz.1, hVb_t1 (hBw2_sub hz.2.1),
        lt_of_lt_of_le hz.2.2.1 ((min_le_left _ _).trans hrZ'_le),
        lt_of_lt_of_le hz.2.2.2.1 ((min_le_left _ _).trans hrTh'_le),
        lt_of_lt_of_le hz.2.2.2.2 ((min_le_left _ _).trans hrTh'_le)⟩) hphi2_Uw2).2.2.2.2.1 m _
      ((hkOp_sl_q U_w1 U_w2 hUw1_o hUw1_c (fun _ hz => hz.1.2) hUw2_o hUw2_c
        (fun _ hz => hz.1.2) hop_Uw).2.2.2.2.1 m P hP_Uw1).1).1
  have hψst1P_an : f1ZIsAnalytic m (h3Tube B_w2 rZ_w2 rTh_w2) (ψ_comp (st1 P)) :=
    h4c2_f1ZIsAnalytic_congr hst2kP_an (h4c2_f1ZEqOn_symm hψ_eq)
  have hτ_semi_w := hτ0_semi B_w1 B_w2 rZ_w1 rTh_w1 rZ_w2 rTh_w2
    Metric.isOpen_ball (hBw1_sub.trans hVa_s')
    Metric.isOpen_ball (hBw2_sub.trans hVb_t')
    hrZ_w1 (min_le_left _ _) hrTh_w1 (min_le_left _ _) hrZ_w2 (min_le_left _ _) hrTh_w2 (min_le_left _ _)
    hχ_Bw hΦ_Bw
  have hi1_w := hiso1 B_w1 Metric.isOpen_ball (hBw1_sub.trans hVa_V1)
  have hi2_w := hiso2 B_w2 Metric.isOpen_ball (hBw2_sub.trans hVb_V2)
  have hPv_an : opModIsAnalytic (m + d) W_w1 (O1.modAct 0 i P v) :=
    h4c2_opModIsAnalytic_mono (B := B_w1) (W2 := Wa) (h4c2_isOpen_opCone Metric.isOpen_ball) (fun p hp => ⟨hBw1_sub hp.1, hp.2⟩) (hStd1.2.2.2.2.2.1 i U1_loc Wa m d P v hL1 hP hv)
  have hiso1_act : opModEqOn W_w1 (iso1 (O1.modAct 0 i P v)) (h4GermStdModAct (st1 P) (iso1 v)) :=
    h4c2_opModEqOn_trans
      (hi1_w.2.2.2.2.2 U_w1 rZ_w1 rTh_w1 hrZ_w1 ((min_le_left _ _).trans hrZ_s1_le)
        hrTh_w1 ((min_le_left _ _).trans hrTh_s1_le) hUw1_o hUw1_c
        (fun _ hz => hUsq_U1 (hz.1.2)) hphi1_Uw1 m d P v hP_Uw1 hv_Ww1)
      (h4c2_opModEqOn_symm (hH4b2.1.2.2 B_w1 rZ_w1 rTh_w1 W_w1 m d (st1 P) (iso1 v)
        Metric.isOpen_ball hrZ_w1 hrTh_w1 (h4c2_isOpen_opCone Metric.isOpen_ball)
        (fun p hp => ⟨hp.2, hp.1⟩) hst1P_an (hi1_w.2.2.2.1 d v hv_Ww1).1))
  have hgerm1_an : opModIsAnalytic (m + d) W_w1 (h4GermStdModAct (st1 P) (iso1 v)) :=
    h4c2_opModIsAnalytic_congr (hi1_w.2.2.2.1 (m + d) _ hPv_an).1 hiso1_act
  have hstepA : opModEqOn W_w2 (τ 0 (iso1 (O1.modAct 0 i P v))) (h4GermStdModAct (ψ_comp (st1 P)) (τ 0 (iso1 v))) :=
    h4c2_opModEqOn_trans
      (hτ_semi_w.1 (m + d) _ _ (hi1_w.2.2.2.1 (m + d) _ hPv_an).1 hgerm1_an hiso1_act)
      (hτ_semi_w.2.2.2.2 m d (st1 P) (iso1 v) hst1P_an (hi1_w.2.2.2.1 d v hv_Ww1).1)
  have hτv_an : opModIsAnalytic d W_w2 (τ 0 (iso1 v)) :=
    hτ_semi_w.2.2.2.1 d _ (hi1_w.2.2.2.1 d v hv_Ww1).1
  have hFv_an_w2 : opModIsAnalytic d W_w2 (F v) := (hi2_w.2.2.2.1 d _ hτv_an).2
  have hstepB : opModEqOn W_w2 (h4GermStdModAct (ψ_comp (st1 P)) (τ 0 (iso1 v)))
      (opStdModAct m d (st2 (kOp i j P)) (iso2 (F v))) := by
    have h1 := hH4b2.1.2.2 B_w2 rZ_w2 rTh_w2 W_w2 m d (ψ_comp (st1 P)) (τ 0 (iso1 v))
      Metric.isOpen_ball hrZ_w2 hrTh_w2 (h4c2_isOpen_opCone Metric.isOpen_ball)
      (fun p hp => ⟨hp.2, hp.1⟩) hψst1P_an hτv_an
    have h2 : opModEqOn W_w2 (opStdModAct m d (ψ_comp (st1 P)) (τ 0 (iso1 v)))
        (opStdModAct m d (st2 (kOp i j P)) (iso2 (F v))) := by
      have hact_eq := (hG1.2.2.2.1 B_w2 rZ_w2 rTh_w2 Metric.isOpen_ball hrZ_w2 hrTh_w2).2.1 m
        (ψ_comp (st1 P)) (st2 (kOp i j P)) (opModToH3Form d (τ 0 (iso1 v))) (opModToH3Form d (iso2 (F v)))
        hψ_eq
        (fun r qt hqt => by
          have hmem : ((qt.1 0, qt.1 1), qt.2) ∈ W_w2 :=
            ⟨by change ![qt.1 0, qt.1 1] ∈ B_w2; rw [h4c2_vec2_eta]; exact hqt.1, hqt.2⟩
          exact ((hi2_w.2.2.2.2.1 d _ hτv_an).2 (d - r) _ hmem).symm)
      intro k0 p hp
      simp only [opStdModAct, opModOfH3Form]
      split_ifs with hle
      · rw [h4c2_h3Act_eq_g1Act]
        exact hact_eq (m + d - k0).toNat (![p.1.1, p.1.2], p.2) ⟨hp.1, hp.2⟩
      · rfl
    exact h4c2_opModEqOn_trans h1 h2
  have hFv_act_an : opModIsAnalytic (m + d) W_w2 (O2.modAct x2 j (kOp i j P) (F v)) := by
    have hLw2 : OpModDomLiftsInto O2 x2 j U_w2 W_w2 :=
      ⟨hUw2_o, hUw2_c, fun _ hz => hU2_sub (hUtq_U2 hz.1.2),
       h4c2_isOpen_opCone Metric.isOpen_ball, fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩,
       fun p hp => hL2.2.2.2.2.2.1 ⟨hBw2_sub hp.1, hp.2⟩,
       fun p hp => by
         have hp_T2 : ((![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube B_w2 rZ_w2 rTh_w2 :=
           ⟨one_ne_zero, hp.1, by simp [hrZ_w2], by simp [hrTh_w2], by simp [hrTh_w2]⟩
         obtain ⟨t2, ht2, hp2⟩ := hphi2_lam ((![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) : F1PhasePt)
           ⟨hTt1_sub2 ⟨one_ne_zero, hVb_t1 (hBw2_sub hp.1),
             by simp [lt_of_lt_of_le hrZ_w2 ((min_le_left _ _).trans hrZ'_le)],
             by simp [lt_of_lt_of_le hrTh_w2 ((min_le_left _ _).trans hrTh'_le)],
             by simp [lt_of_lt_of_le hrTh_w2 ((min_le_left _ _).trans hrTh'_le)]⟩,
            ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
         have hp2' : phi2 (![0, p.1.1, p.1.2], ![(1 : ℂ), 0, 0]) =
             f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 p.1) j) t2 := hp2
         have hmem0 : f1ContactToPhase (atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 p.1) j) t2 ∈ U_w2 := by
           rw [← hp2']; exact hphi2_Uw2 hp_T2
         have hmem := hUw2_c _ hmem0 (p.2 * t2⁻¹) (mul_ne_zero hp.2 (inv_ne_zero ht2))
         rw [h4c2_f1ContactToPhase_smul, mul_assoc, inv_mul_cancel₀ ht2, mul_one] at hmem
         exact ⟨(hL2.2.2.2.2.2.2 p ⟨hBw2_sub hp.1, hp.2⟩).1, hmem⟩⟩
    exact hStd2.2.2.2.2.2.1 j U_w2 W_w2 m d (kOp i j P) (F v) hLw2
      ((hkOp_sl_q U_w1 U_w2 hUw1_o hUw1_c (fun _ hz => hz.1.2) hUw2_o hUw2_c
        (fun _ hz => hz.1.2) hop_Uw).2.2.2.2.1 m P hP_Uw1).1 hFv_an_w2
  have hstepC : opModEqOn W_w2 (opStdModAct m d (st2 (kOp i j P)) (iso2 (F v)))
      (iso2 (O2.modAct x2 j (kOp i j P) (F v))) :=
    h4c2_opModEqOn_symm (hi2_w.2.2.2.2.2 U_w2 rZ_w2 rTh_w2 hrZ_w2
      ((min_le_left _ _).trans hrZ'_le_2)
      hrTh_w2 ((min_le_left _ _).trans hrTh'_le_2)
      hUw2_o hUw2_c (fun _ hz => hUtq_U2 hz.1.2) hphi2_Uw2 m d (kOp i j P) (F v)
      ((hkOp_sl_q U_w1 U_w2 hUw1_o hUw1_c (fun _ hz => hz.1.2) hUw2_o hUw2_c
        (fun _ hz => hz.1.2) hop_Uw).2.2.2.2.1 m P hP_Uw1).1 hFv_an_w2)
  have hfinal := h4c2_opModEqOn_trans
    ((hi2_w.1 (m + d) _ _ (hτ_semi_w.2.2.2.1 (m + d) _ (hi1_w.2.2.2.1 (m + d) _ hPv_an).1)
      (hi2_w.2.2.2.1 (m + d) _ hFv_act_an).1
      (h4c2_opModEqOn_trans hstepA (h4c2_opModEqOn_trans hstepB hstepC))).2)
    (hi2_w.2.2.2.2.1 (m + d) _ hFv_act_an).1
  exact hfinal k pt ⟨Metric.mem_ball_self hr_w2, hpt.2⟩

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


private theorem h4c2_std_drop (P : F1ZSym) (v : OpModSec)
    (q : ℂ × ℂ) (t : ℂ) :
    opModPrincipal 0 (opStdModAct 0 0 P v) q t =
      f1Principal 0 P ((![0, q.1, q.2], ![(1 : ℂ), 0, 0])) * opModPrincipal 0 v q t := by
  simp only [opModPrincipal, opStdModAct, opModOfH3Form, add_zero, le_refl, ↓reduceIte,
    sub_self, Int.toNat_zero, h3Act, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.sub_zero, h3SymTaylorCoeff, Nat.factorial_zero, mul_one, Nat.cast_one, inv_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero_apply, f1ZPiece,
    Nat.cast_zero, zpow_zero, h3ModIterQ, h3ModPiece, opModToH3Form,
    f1Principal]

private theorem h4c2_principal_lift_scale {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (y : P9Pt) {t s : ℂ} (ht : t ≠ 0) (hs : s ≠ 0)
    (h : f1ContactToPhase y t ∈ U) :
    f1Principal 0 P (f1ContactToPhase y s) = f1Principal 0 P (f1ContactToPhase y t) := by
  have hhom : f1IsHomog 0 U (f1Principal 0 P) := by
    intro q hq c hc
    simpa only [f1Principal, f1Piece, f1ToDrop, Nat.cast_zero, sub_zero] using
      (hP.2.2.2.1 0).2 q hq c hc
  have hscale :
      ((f1ContactToPhase y t).1, (s / t) • (f1ContactToPhase y t).2) = f1ContactToPhase y s := by
    have hst : (s / t) * t = s := div_mul_cancel₀ s ht
    refine Prod.ext ?_ ?_
    · rfl
    · funext k
      fin_cases k
      · exact hst
      · change (s / t) * (t * y 2) = s * y 2
        rw [← mul_assoc, hst]
      · change (s / t) * (t * y 3) = s * y 3
        rw [← mul_assoc, hst]
  rw [← hscale]
  simpa only [zpow_zero, one_mul] using hhom _ h (s / t) (div_ne_zero hs ht)

private theorem retained_cone_eq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) :
    h1SymbolCone V = {p ∈ O.modDom x i | (![p.1.1, p.1.2] : H3ModQ) ∈ V} := by
  ext p
  constructor
  · intro hp
    exact ⟨hDom _ hp.1 p.2 hp.2, hp.1⟩
  · rintro ⟨hp, hq⟩
    exact ⟨hq, ((hStd.1 i).2 p hp).1⟩

private theorem retained_make_straightening
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {V out : Set H3ModQ} {rZ rTh : ℝ} {U : Set F1PhasePt}
    {phi_st phiInv_st : F1PhasePt → F1PhasePt} {straight straightInv : F1ZSym → F1ZSym}
    {iso isoInv : OpModSec → OpModSec}
    (q0 : ℂ × ℂ) (hOut : out ⊆ V) (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hV : IsOpen V) (hVpc : IsPreconnected V) (hq0 : (![q0.1,q0.2] : H3ModQ) ∈ V)
    (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i)
    (hUo : IsOpen U) (hUc : f1IsConic U) (hU : U ⊆ O.UOp i)
    (hLift : OpModDomLiftsInto O x i U (h1SymbolCone V))
    (hφA : AnalyticOnNhd ℂ phi_st (h3Tube V rZ rTh))
    (hφIA : AnalyticOnNhd ℂ phiInv_st U)
    (hφTo : Set.MapsTo phi_st (h3Tube V rZ rTh) U)
    (hφITo : Set.MapsTo phiInv_st U (h3Tube V rZ rTh))
    (hφL : ∀ q ∈ h3Tube V rZ rTh, phiInv_st (phi_st q) = q)
    (hφR : ∀ z ∈ U, phi_st (phiInv_st z) = z)
    (hφHom : ∀ q ∈ h3Tube V rZ rTh, ∀ c : ℂ, c ≠ 0 →
      phi_st (q.1, c • q.2) = ((phi_st q).1, c • (phi_st q).2))
    (hφIHom : ∀ z ∈ U, ∀ c : ℂ, c ≠ 0 →
      phiInv_st (z.1, c • z.2) = ((phiInv_st z).1, c • (phiInv_st z).2))
    (hφ1F : ∀ q ∈ h3Tube V rZ rTh, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (phi_st q).2 a * (fderiv ℂ phi_st q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    (hφAxis : ∀ q ∈ h3Tube V rZ rTh ∩ h3Lambda0Set,
      let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧
        phi_st q = f1ContactToPhase
          (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 q2) i) t')
    (hForward : f1IsSheafLocalOpMap U (h3Tube V rZ rTh) straight phi_st)
    (hBackward : f1IsSheafLocalOpMap (h3Tube V rZ rTh) U straightInv phiInv_st)
    (hLeft : ∀ U', IsOpen U' → f1IsConic U' → U' ⊆ U →
      ∀ m P, f1ZIsAnalytic m U' P → f1ZEqOn U' (straightInv (straight P)) P)
    (hRight : ∀ W', IsOpen W' → f1IsConic W' → W' ⊆ h3Tube V rZ rTh →
      ∀ m Q, f1ZIsAnalytic m W' Q → f1ZEqOn W' (straight (straightInv Q)) Q)
    (hIso : (∀ (V'' : Set H3ModQ), IsOpen V'' → V'' ⊆ V →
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
          0 < rZ'' → rZ'' ≤ rZ → 0 < rTh'' → rTh'' ≤ rTh →
          IsOpen U'' → f1IsConic U'' → U'' ⊆ U →
          Set.MapsTo phi_st (h3Tube V'' rZ'' rTh'') U'' →
          ∀ (m d : ℤ) P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
            opModEqOn W'' (iso (O.modAct x i P v)) (opStdModAct m d (straight P) (iso v))))) :
    Nonempty (H1RetainedPhysicalStraighteningV1 O x i out phi_st phiInv_st iso isoInv) := by
  let phasePair : H1ChosenStraighteningPhaseInverseV1 V rZ rTh phi_st :=
    ⟨U, phiInv_st, hUo, hUc, hφIA, hφTo, hφITo, hφL, hφR, hφIHom⟩
  let operatorPair : H1ChosenStraighteningOperatorInverseV1 phasePair straight :=
    ⟨straightInv, hForward, hBackward, hLeft, hRight⟩
  have hChosen : H1ChosenStraighteningV1 O x i q0 V rZ rTh phi_st straight iso isoInv := by
    refine ⟨hV, hVpc, hq0, hrZ, hrTh, hDom, hφA, (fun _ hp => hU (hφTo hp)), hφHom, hφ1F, hφAxis, ?_, ?_⟩
    · intro U' W' hUo' hUc' _ hWo' hWc' hW' hInto
      have ho : IsOpen (U' ∩ U) := hUo'.inter hUo
      have hc : f1IsConic (U' ∩ U) := fun p hp c hc => ⟨hUc' p hp.1 c hc, hUc p hp.2 c hc⟩
      have hm : Set.MapsTo phi_st W' (U' ∩ U) :=
        fun _ hp => ⟨hInto hp, hφTo (hW' hp)⟩
      have hL := hForward (U' ∩ U) W' ho hc inter_subset_right hWo' hWc' hW' hm
      have hA : ∀ m P, f1ZIsAnalytic m U' P → f1ZIsAnalytic m (U' ∩ U) P :=
        fun _ _ h => h4c2_f1ZIsAnalytic_mono ho hc inter_subset_left h
      exact ⟨fun P Q h => hL.1 P Q (fun n p hp => h n p hp.1),
        hL.2.1, hL.2.2.1, hL.2.2.2.1,
        fun m P h => hL.2.2.2.2.1 m P (hA m P h),
        fun m n P Q hp hq => hL.2.2.2.2.2.1 m n P Q (hA m P hp) (hA n Q hq),
        fun m P hp => hL.2.2.2.2.2.2 m P (hA m P hp)⟩
    · intro V' hV'o hV'
      rw [← retained_cone_eq hStd (fun q hq => hDom q (hV' hq))]
      have hLoc := hIso V' hV'o hV'
      refine ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, hLoc.2.2.2.2.1, ?_⟩
      intro U' rZ' rTh' hrZ' hZ' hrTh' hTh' hUo' hUc' _ hInto m n P v hP hv
      have ho : IsOpen (U' ∩ U) := hUo'.inter hUo
      have hc : f1IsConic (U' ∩ U) := fun p hp c hc => ⟨hUc' p hp.1 c hc, hUc p hp.2 c hc⟩
      have hm : Set.MapsTo phi_st (h3Tube V' rZ' rTh') (U' ∩ U) := fun p hp =>
        ⟨hInto hp, hφTo ⟨hp.1, hV' hp.2.1, hp.2.2.1.trans_le hZ',
          hp.2.2.2.1.trans_le hTh', hp.2.2.2.2.trans_le hTh'⟩⟩
      exact hLoc.2.2.2.2.2 (U' ∩ U) rZ' rTh' hrZ' hZ' hrTh' hTh' ho hc inter_subset_right
        hm m n P v (h4c2_f1ZIsAnalytic_mono ho hc inter_subset_left hP) hv
  exact ⟨⟨q0, V, hOut, rZ, rTh, straight, hChosen, phasePair, rfl, operatorPair, hLift⟩⟩

private theorem h4c2_local_semi_intertwiner
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {Allowed : ι → κ → Prop}
    (hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (hHol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z))
    (hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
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
    (hCov_allowed : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ),
      ∃ (i' : ι) (j' : κ) (q' : ℂ × ℂ), Allowed i' j' ∧
        P1P1Same ab1' ab2' z' (O2.modPatch j').1 (O2.modPatch j').2 q' ∧
        (q', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i' j')
    (hkOp : ∀ i j, Allowed i j →
      f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j)
        (opCompPhaseMap O1 h i j))
    (i : ι) (j : κ) (hAll : Allowed i j)
    (q0' : ℂ × ℂ) (hdtgt0 : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j) :
    let x2 : MPt := h.base 0
    ∃ (r_t : ℝ) (V_s : Set H3ModQ) (F FInv : OpModSec → OpModSec)
      (χ χInv : H3ModQ → H3ModQ) (lam J : H3ModQ → ℂ)
      (phi1 phi1Inv phi2 phi2Inv Φ : F1PhasePt → F1PhasePt)
      (iso1 iso1Inv iso2 iso2Inv τ τInv : OpModSec → OpModSec),
      0 < r_t ∧
      let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      IsOpen V_s ∧ IsPreconnected V_s ∧
      W_s ⊆ opCompModDsrcV2 O1 O2 h i j ∧
      W_t ⊆ opCompModDtgtV2 O1 O2 h i j ∧
      AnalyticOnNhd ℂ χ V_t ∧ AnalyticOnNhd ℂ χInv V_s ∧
      (∀ q ∈ V_t, χ q ∈ V_s ∧ χInv (χ q) = q ∧
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
          (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1))
          (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1))) ∧
      (∀ q ∈ V_s, χInv q ∈ V_t ∧ χ (χInv q) = q) ∧
      V_s = χ '' V_t ∧
      Φ = (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))) ∧
      F = (fun v => iso2Inv (τ (iso1 v))) ∧
      FInv = (fun v => iso1Inv (τInv (iso2 v))) ∧
      AnalyticOnNhd ℂ J V_t ∧
      (∀ q ∈ V_t, lam q ≠ 0 ∧ J q ≠ 0 ∧
        J q ^ 2 =
          (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0])) ∧
      (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 →
        let p_t : F1PhasePt := (![0, q 0, q 1], ![t, 0, 0])
        let p_s : F1PhasePt := (![0, χ q 0, χ q 1], ![lam q * t, 0, 0])
        Φ p_t = p_s ∧ opCompPhaseMap O1 h i j (phi2 p_t) = phi1 p_s ∧
        (∃ t_s : ℂ, t_s ≠ 0 ∧ phi1 p_s =
          f1ContactToPhase (atlasCoord O1.phiY
            (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1)) i) t_s) ∧
        (∃ t_t : ℂ, t_t ≠ 0 ∧ phi2 p_t =
          f1ContactToPhase (atlasCoord O2.phiY
            (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1)) j) t_t)) ∧
      (∀ V, IsOpen V → V ⊆ V_s → ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
        opModIsAnalytic d (h1SymbolCone V) (iso1 v)) ∧
      (∀ V, IsOpen V → V ⊆ V_t → ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
        opModIsAnalytic d (h1SymbolCone V) (iso2 v)) ∧
      (let e₁ := iso1Inv opModGen0
       opModIsAnalytic 0 W_s e₁ ∧
       opModEqOn W_s (iso1 e₁) opModGen0 ∧
       opModEqOn W_t (iso2 (F e₁)) (τ opModGen0) ∧
       (∀ pt ∈ W_t, opModPrincipal 0 (iso2 (F e₁)) pt.1 pt.2 = J ![pt.1.1, pt.1.2]) ∧
       ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ V_s → IsOpen Vb → Vb ⊆ V_t →
         Set.MapsTo χ Vb Va →
         ∀ (v : OpModSec), opModIsAnalytic 0 (h1SymbolCone Va) v → ∀ pt ∈ h1SymbolCone Vb,
           let q := (![pt.1.1, pt.1.2] : H3ModQ)
           let m₁ := opModPrincipal 0 (iso1 v) (χ q 0, χ q 1) (lam q * pt.2)
           opModPrincipal 0 (iso2 (F v)) pt.1 pt.2 = m₁ * J q ∧
           ∀ (m₂ : ℂ), m₁ ≠ 0 → m₂ ≠ 0 →
             let a := m₂ / (m₁ * J ![pt.1.1, pt.1.2])
             a ≠ 0 ∧ opModPrincipal 0 (iso2 (opModSmul a (F v))) pt.1 pt.2 = m₂) ∧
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
        (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (F (FInv w)) w)) ∧
      Nonempty (H1RetainedPhysicalStraighteningV1 O1 0 i V_s phi1 phi1Inv iso1 iso1Inv) ∧
      Nonempty (H1RetainedPhysicalStraighteningV1 O2 x2 j V_t phi2 phi2Inv iso2 iso2Inv) := by
  intro x2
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
  obtain ⟨q0, hdsrc0, hmaps0⟩ := hdtgt0.2
  have hUOp1o : ∀ a, IsOpen (O1.UOp a) ∧ f1IsConic (O1.UOp a) := fun a => ⟨(hUOp1 a).1, (hUOp1 a).2.1⟩
  have hUOp2o : ∀ b, IsOpen (O2.UOp b) ∧ f1IsConic (O2.UOp b) ∧ O2.UOp b ⊆ f1ConicSector :=
    fun b => ⟨(hUOp2 b).1, (hUOp2 b).2.1, (hUOp2 b).2.2.1⟩
  -- Step 1: Invert local straightenings at (O1, 0, i, q0) and (O2, x2, j, q0')
  obtain ⟨V1, rZ1, rTh1, U1, phi1, phi1Inv, st1, st1Inv, iso1, iso1Inv,
    hV1o, hV1pc, hq0V1, hrZ1, hrTh1, hV1_dom, hU1o, hU1c, hU1_sub, hLift1,
    hphi1_an, hphi1Inv_an, hphi1_maps, hphi1Inv_maps, hphi1_l, hphi1_r,
    hphi1_hom, hphi1Inv_hom, hphi1_1f, hphi1_lam, hst1_sl, hst1Inv_sl,
    hst1_inv_l, hst1_inv_r, hiso1⟩ :=
    h4c2_invert_straight hC2b1 (fun a => (hUOp1 a).2.2.1) hStd1' i q0 hdsrc0.1
  obtain ⟨V2, rZ2, rTh2, U2, phi2, phi2Inv, st2, st2Inv, iso2, iso2Inv,
    hV2o, hV2pc, hq0'V2, hrZ2, hrTh2, hV2_dom, hU2o, hU2c, hU2_sub, hLift2,
    hphi2_an, hphi2Inv_an, hphi2_maps, hphi2Inv_maps, hphi2_l, hphi2_r,
    hphi2_hom, hphi2Inv_hom, hphi2_1f, hphi2_lam, hst2_sl, hst2Inv_sl,
    hst2_inv_l, hst2_inv_r, hiso2⟩ :=
    h4c2_invert_straight hC2b1 (fun b => (hUOp2 b).2.2.1) hStd2' j q0' hdtgt0.1.1
  -- Step 2: Local sky biholomorphism and composite symplectomorphism (Φ_comp, ΦInv_comp)
  have hnear : ∀ᶠ q' in 𝓝 q0', ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 ab1 ab2 z) (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 q') :=
    Filter.Eventually.of_forall fun q' => by
      obtain ⟨i', j', q'', _, hp1, hdt'⟩ :=
        hCov_allowed (O2.modPatch j).1 (O2.modPatch j).2 q'
      obtain ⟨q1, _, hm'⟩ := hdt'.2
      rcases hm' with ⟨p0, hp0s, hp0V, hfp0⟩
      exact ⟨(O1.modPatch i').1, (O1.modPatch i').2, q1, p0, hp0s, hp0V,
        h4c2_atlasSame_trans hAt2 hfp0
          (h4c2_atlasSame_symm hAt2 (hSky2.1 _ _ q' _ _ q'' hp1))⟩
  obtain ⟨r_s0, r_t0, rZ_s0, rTh_s0, rZ_t0, rTh_t0, U_s_loc, U_t_loc, χ, χInv, lam, J,
    hr_s0, hr_t0, hrZ_s0, hrZ_s0_le, hrTh_s0, hrTh_s0_le, hrZ_t0, hrZ_t0_le, hrTh_t0, hrTh_t0_le,
    hVs0_sub, hVt0_sub, hUsl_o, hUsl_c, hUsl_sub, hUtl_o, hUtl_c, hUtl_sub,
    hphi1_sl, hphi2_tl, hop_ts, hΦInv_st, hΦInv_l, hΦInv_r,
    hΦc_an, hΦInvc_an, hχ_an, hχInv_an, hlam_an, hJ_an, hVt0_props, hVs0_props,
    hΦc_maps, hΦc_inv_l, hΦc_inv_r, hΦc_hom, hΦc_1f, hΦc_lam⟩ :=
    h4c2_sky_comp_local_biholo hC2b1 hAt1 hAt2 hSky1 hHol1 hDarb1 hDarb2 hUOp1o hUOp2o
      hStd1' hStd2' hVsrc hVtgt hf hfInv hbij hunit_d hunit_c
      hV1o hq0V1 hrZ1 hrTh1 hU1o hU1c hU1_sub hphi1_an hphi1Inv_an hphi1_maps hphi1Inv_maps
      hphi1_l hphi1_r hphi1_hom hphi1Inv_hom hphi1_1f hphi1_lam
      hV2o hq0'V2 hrZ2 hrTh2 hV2_dom hU2o hU2c hU2_sub hphi2_an hphi2Inv_an hphi2_maps hphi2Inv_maps
      hphi2_l hphi2_r hphi2_hom hphi2Inv_hom hphi2_1f hphi2_lam
      hdtgt0 hdsrc0 hmaps0 hnear
  let Φ_c : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i
  let ΦInv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j
  let c_c : P9Pt → ℂ := fun y' => (h.unit i j (Φ_c y'))⁻¹
  let ΦInv_op : F1PhasePt → F1PhasePt := f1ContactSymplect ΦInv_c (fun y => (c_c (ΦInv_c y))⁻¹)
  let Φ_comp : F1PhasePt → F1PhasePt := fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))
  let ΦInv_comp : F1PhasePt → F1PhasePt := fun pt => phi2Inv (ΦInv_op (phi1 pt))
  let V_s0 : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_s0
  let V_t0 : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t0
  -- Step 3: Locally invert kOp i j around y0' via shifted Darboux quantization + unitary intertwiner
  let y0 : P9Pt := atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0) i
  let y0' : P9Pt := atlasCoord O2.phiY (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 q0') j
  have hgood := h4c2_opComp_good_props hC2a hAt1 hAt2 hDarb1 hDarb2 hUOp1o hUOp2o
    hVsrc hVtgt hf hfInv hbij hunit_d hunit_c i j
  have hqt0_mem : f1ContactToPhase y0' 1 ∈ U_t_loc := by
    have hpt2_mem : ((![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V_t0 rZ_t0 rTh_t0 :=
      ⟨one_ne_zero, Metric.mem_ball_self hr_t0, by simp [hrZ_t0], by simp [hrTh_t0], by simp [hrTh_t0]⟩
    obtain ⟨t2, ht2, hp2⟩ := hphi2_lam ((![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) : F1PhasePt)
      ⟨⟨hpt2_mem.1, hVt0_sub hpt2_mem.2.1, lt_of_lt_of_le hpt2_mem.2.2.1 hrZ_t0_le,
        lt_of_lt_of_le hpt2_mem.2.2.2.1 hrTh_t0_le, lt_of_lt_of_le hpt2_mem.2.2.2.2 hrTh_t0_le⟩,
       ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hp2' : phi2 (![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) = f1ContactToPhase y0' t2 := hp2
    have h1 : f1ContactToPhase y0' t2 ∈ U_t_loc := by rw [← hp2']; exact hphi2_tl hpt2_mem
    have h2 := hUtl_c _ h1 t2⁻¹ (inv_ne_zero ht2)
    rwa [h4c2_f1ContactToPhase_smul, inv_mul_cancel₀ ht2] at h2
  have hqs0_mem : f1ContactToPhase y0 1 ∈ U_s_loc := by
    have hpt1_mem : ((![0, q0.1, q0.2], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V_s0 rZ_s0 rTh_s0 :=
      ⟨one_ne_zero, Metric.mem_ball_self hr_s0, by simp [hrZ_s0], by simp [hrTh_s0], by simp [hrTh_s0]⟩
    obtain ⟨t1, ht1, hp1⟩ := hphi1_lam ((![0, q0.1, q0.2], ![(1 : ℂ), 0, 0]) : F1PhasePt)
      ⟨⟨hpt1_mem.1, hVs0_sub hpt1_mem.2.1, lt_of_lt_of_le hpt1_mem.2.2.1 hrZ_s0_le,
        lt_of_lt_of_le hpt1_mem.2.2.2.1 hrTh_s0_le, lt_of_lt_of_le hpt1_mem.2.2.2.2 hrTh_s0_le⟩,
       ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hp1' : phi1 (![0, q0.1, q0.2], ![(1 : ℂ), 0, 0]) = f1ContactToPhase y0 t1 := hp1
    have h1 : f1ContactToPhase y0 t1 ∈ U_s_loc := by rw [← hp1']; exact hphi1_sl hpt1_mem
    have h2 := hUsl_c _ h1 t1⁻¹ (inv_ne_zero ht1)
    rwa [h4c2_f1ContactToPhase_smul, inv_mul_cancel₀ ht1] at h2
  obtain ⟨r1_g, hr1_g, hΦc_an1, hΦInvc_an1, hcc_an1, hcc_ne1, hDarb_c1, hΦInv_Φ1, hΦ_ΦInv1,
    htube_t1, htube_s1, hop_eq1⟩ :=
    hgood.2.2.2.2.2 U_t_loc hUtl_o hUtl_c (fun _ hq => hUtl_sub hq |>.2) (f1ContactToPhase y0' 1) hqt0_mem
  have hp2c_y0' : f1PhaseToContact (f1ContactToPhase y0' 1) = y0' :=
    h4c2_f1PhaseToContact_contactToPhase y0' one_ne_zero
  rw [hp2c_y0'] at hΦc_an1 hΦInvc_an1 hcc_an1 hcc_ne1 hDarb_c1 hΦInv_Φ1 hΦ_ΦInv1 htube_t1 htube_s1 hop_eq1
  have hΦc_y0' : Φ_c y0' = y0 := by
    have hy0'_V : y0' ∈ h.Vtgt j := by
      have h1 := hdtgt0.1.2.2.2.1; rwa [hp2c_y0'] at h1
    exact (h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hdtgt0.1.2.1 hy0'_V hdsrc0.2.1
      ((hbij _ _).mp hmaps0)).2
  obtain ⟨L_p9, hL_p9, _⟩ := h4c2_p9ToH2_linear
  -- Shrink r1_g so h2ConicTube (p9ToH2Pt y0) r1 ⊆ U_s_loc
  obtain ⟨r_stube, hr_stube, hr_stube_sub⟩ :
      ∃ r > 0, h2ConicTube (p9ToH2Pt y0) r ⊆ U_s_loc := by
    have hc_c2p : ContinuousAt (fun y : P9Pt => f1ContactToPhase y 1) y0 :=
      (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hc_c2p (hUsl_o.mem_nhds hqs0_mem))
    refine ⟨δ, hδ, fun q hq => ?_⟩
    have hy_ball : f1PhaseToContact q ∈ Metric.ball y0 δ := by
      have hsub : p9ToH2Pt (f1PhaseToContact q - y0) = p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt y0 := by
        rw [← hL_p9, map_sub, hL_p9, hL_p9]
      rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]
      exact hq.2
    have h1 : f1ContactToPhase (f1PhaseToContact q) 1 ∈ U_s_loc := hδ_sub hy_ball
    have h2 := hUsl_c _ h1 (q.2 0) hq.1
    rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at h2
    exact h2
  let r1 : ℝ := min r1_g r_stube
  have hr1 : 0 < r1 := lt_min hr1_g hr_stube
  have hr1_le : r1 ≤ r1_g := min_le_left _ _
  have hball_r1 : Metric.ball y0' r1 ⊆ Metric.ball y0' r1_g := Metric.ball_subset_ball hr1_le
  have hball_s1 : Metric.ball (Φ_c y0') r1 ⊆ Metric.ball (Φ_c y0') r1_g := Metric.ball_subset_ball hr1_le
  have htube_r1_sub : h2ConicTube (p9ToH2Pt y0') r1 ⊆ h2ConicTube (p9ToH2Pt y0') r1_g :=
    fun _ hq => ⟨hq.1, lt_of_lt_of_le hq.2 hr1_le⟩
  obtain ⟨r_tgt_q, r_src_in, U_src_q, k0, k0Inv,
    hr_tgt_q, hr_tgt_q_le, hr_src_in, hr_src_in_le,
    hUsq_o, hUsq_c, hUsq_sec, hUsq_in, hUsq_out,
    hΦs_cont, hΦInvs_cont, hΦs_maps, hΦInvs_maps, hΦs_l, hΦs_r,
    hk0_sl, hk0Inv_sl, hk0_r, hk0_l⟩ :=
    hC2a.2.2.2.1 y0' r1 Φ_c ΦInv_c c_c hr1
      (hΦc_an1.mono hball_r1) (hΦInvc_an1.mono hball_s1) (hcc_an1.mono hball_r1) hcc_ne1
      (fun y hy v => hDarb_c1 y (hball_r1 hy) v) hΦInv_Φ1 hΦ_ΦInv1
  let U_tgt_q : Set F1PhasePt := h2ConicTube (p9ToH2Pt y0') r_tgt_q
  have hUtq_o : IsOpen U_tgt_q := h4c2_isOpen_h2ConicTube _ _
  have hUtq_c : f1IsConic U_tgt_q := h4c2_isConic_h2ConicTube _ _
  have hUtq_sub_r1 : U_tgt_q ⊆ h2ConicTube (p9ToH2Pt y0') r1 :=
    fun _ hq => ⟨hq.1, lt_of_lt_of_le hq.2 hr_tgt_q_le⟩
  have hUtq_sub_Utl : U_tgt_q ⊆ U_t_loc := (hUtq_sub_r1.trans htube_r1_sub).trans htube_t1
  have hUsq_sub_Usl : U_src_q ⊆ U_s_loc :=
    hUsq_out.trans fun q hq => hr_stube_sub ⟨hq.1, by rw [← hΦc_y0']; exact lt_of_lt_of_le hq.2 (min_le_right _ _)⟩
  have hop_eq_Utq : ∀ q ∈ U_tgt_q, opCompPhaseMap O1 h i j q = f1ContactSymplect Φ_c c_c q :=
    fun q hq => hop_eq1 q (htube_r1_sub (hUtq_sub_r1 hq))
  -- Compare k0 and kOp i j on (U_src_q, U_tgt_q) via T_h_4c2a Clause 6
  have hk0_sl_op : f1IsSheafLocalOpMap U_src_q U_tgt_q k0 (opCompPhaseMap O1 h i j) := by
    intro Vs Vt hVso hVsc hVs hVto hVtc hVt hmap
    have hmap' : Set.MapsTo (f1ContactSymplect Φ_c c_c) Vt Vs :=
      fun q hq => by rw [← hop_eq_Utq q (hVt hq)]; exact hmap hq
    have hloc := hk0_sl Vs Vt hVso hVsc hVs hVto hVtc hVt hmap'
    refine ⟨hloc.1, hloc.2.1, hloc.2.2.1, hloc.2.2.2.1, fun m P hP => ?_, hloc.2.2.2.2.2.1, hloc.2.2.2.2.2.2⟩
    refine ⟨(hloc.2.2.2.2.1 m P hP).1, fun q hq => ?_⟩
    dsimp only; rw [(hloc.2.2.2.2.1 m P hP).2 q hq]; dsimp only; rw [hop_eq_Utq q (hVt hq)]
  have hkOp_sl_q : f1IsSheafLocalOpMap U_src_q U_tgt_q (kOp i j) (opCompPhaseMap O1 h i j) :=
    fun Vs Vt hVso hVsc hVs hVto hVtc hVt hmap =>
      hkOp i j hAll Vs Vt hVso hVsc (hVs.trans (hUsq_sub_Usl.trans (hUsl_sub.trans hU1_sub)))
        hVto hVtc (hVt.trans (hUtq_sub_Utl.trans fun _ hq => (hUtl_sub hq).2.1)) hmap
  obtain ⟨U_int, hUint_an, hUint_u, hUint_ul, hUint_ur, hUint_conj⟩ :=
    hC2a.2.2.2.2.2 U_src_q U_tgt_q (opCompPhaseMap O1 h i j) k0 (kOp i j)
      hUsq_o hUsq_c hUsq_sec hUtq_o hUtq_c (fun _ hq => hq.1)
      (fun q1 hq1 => by
        obtain ⟨r_a, hr_a, h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩ :=
          hgood.2.2.2.2.2 U_tgt_q hUtq_o hUtq_c (hUtq_sub_Utl.trans fun _ hq => (hUtl_sub hq).2) q1 hq1
        have hq1_img : f1ContactToPhase (Φ_c (f1PhaseToContact q1)) 1 ∈ U_src_q := by
          have hm1 : f1ContactSymplect Φ_c c_c q1 ∈ U_src_q := hΦs_maps hq1
          have htne : (c_c (f1PhaseToContact q1))⁻¹ * q1.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero h4) hq1.1
          have h2 := hUsq_c _ hm1 ((c_c (f1PhaseToContact q1))⁻¹ * q1.2 0)⁻¹ (inv_ne_zero htne)
          rw [f1ContactSymplect, h4c2_f1ContactToPhase_smul] at h2
          rwa [inv_mul_cancel₀ htne] at h2
        have hc_c2p : ContinuousAt (fun y : P9Pt => f1ContactToPhase y 1) (Φ_c (f1PhaseToContact q1)) :=
          (h4c2_continuous_f1ContactToPhase.comp (continuous_id.prodMk continuous_const)).continuousAt
        obtain ⟨δ_s, hδ_s, hδ_s_sub⟩ := Metric.mem_nhds_iff.mp (hc_c2p (hUsq_o.mem_nhds hq1_img))
        let r_b := min r_a δ_s
        have hr_b : 0 < r_b := lt_min hr_a hδ_s
        refine ⟨r_b, Φ_c, ΦInv_c, c_c, hr_b,
          h1.mono (Metric.ball_subset_ball (min_le_left _ _)),
          h2.mono (Metric.ball_subset_ball (min_le_left _ _)),
          h3.mono (Metric.ball_subset_ball (min_le_left _ _)), h4,
          fun y hy v => h5 y (Metric.ball_subset_ball (min_le_left _ _) hy) v, h6, h7,
          fun q hq => h8 ⟨hq.1, lt_of_lt_of_le hq.2 (min_le_left _ _)⟩,
          fun q hq => ?_,
          fun q hq => h10 q ⟨hq.1, lt_of_lt_of_le hq.2 (min_le_left _ _)⟩⟩
        have hy_b : f1PhaseToContact q ∈ Metric.ball (Φ_c (f1PhaseToContact q1)) δ_s := by
          have hsub : p9ToH2Pt (f1PhaseToContact q - Φ_c (f1PhaseToContact q1)) =
              p9ToH2Pt (f1PhaseToContact q) - p9ToH2Pt (Φ_c (f1PhaseToContact q1)) := by
            rw [← hL_p9, map_sub, hL_p9, hL_p9]
          rw [Metric.mem_ball, dist_eq_norm, ← h4c2_norm_p9ToH2, hsub]
          exact lt_of_lt_of_le hq.2 (min_le_right _ _)
        have hmem := hUsq_c _ (hδ_s_sub hy_b) (q.2 0) hq.1
        rw [h4c2_f1ContactToPhase_smul, mul_one, h4c2_f1ContactToPhase_phaseToContact hq.1] at hmem
        exact hmem)
      hk0_sl_op hkOp_sl_q
  -- Build sheaf-local inverse kInv := k0Inv ∘ Ad(U_int^*)
  have hUintA_an : f1ZIsAnalytic 0 U_tgt_q (f1ZAdjoint 0 U_int) :=
    h4c2_f1ZAdjoint_analytic hF1 hUint_an
  have hUintA_u : f1FirstUnitClass U_tgt_q (f1ZAdjoint 0 U_int) :=
    h4c2_f1ZAdjoint_firstUnit hF1 hUint_an hUint_u
  have hUintA_ul : f1ZEqOn U_tgt_q
      (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZAdjoint 0 U_int)) (f1ZAdjoint 0 U_int)) f1ZOne :=
    h4c2_f1ZEqOn_trans
      (h4c2_f1ZProd_congr hUtq_o 0 0 (h4c2_f1ZAdjoint_invol hF1 hUint_an)
        (h4c2_f1ZEqOn_refl _ _)) hUint_ur
  have hUintA_ur : f1ZEqOn U_tgt_q
      (f1ZProd 0 0 (f1ZAdjoint 0 U_int) (f1ZAdjoint 0 (f1ZAdjoint 0 U_int))) f1ZOne :=
    h4c2_f1ZEqOn_trans
      (h4c2_f1ZProd_congr hUtq_o 0 0 (h4c2_f1ZEqOn_refl _ _)
        (h4c2_f1ZAdjoint_invol hF1 hUint_an)) hUint_ul
  have hAdU := hH4a.2.2.1 U_tgt_q U_int hUtq_o hUtq_c (fun _ hq => hq.1) hUint_an hUint_u hUint_ul hUint_ur
  have hAdUA := hH4a.2.2.1 U_tgt_q (f1ZAdjoint 0 U_int) hUtq_o hUtq_c (fun _ hq => hq.1)
    hUintA_an hUintA_u hUintA_ul hUintA_ur
  let kInv : F1ZSym → F1ZSym := fun Q => k0Inv (h4AdUnit U_tgt_q (f1ZAdjoint 0 U_int) Q)
  have hkInv_sl : f1IsSheafLocalOpMap U_tgt_q U_src_q kInv ΦInv_op :=
    h4c2_f1IsSheafLocalOpMap_comp' (Φ1 := id) (Φ2 := ΦInv_op) hUtq_o hUtq_c continuousOn_id
      (fun _ _ _ _ => rfl) hΦInvs_maps hAdUA.1 hk0Inv_sl
  -- Step 4: Shrink balls V_s1 ⊆ V_s0 and V_t1 ⊆ V_t0 so phi1/phi2 land in U_src_q / U_tgt_q
  have hpt1_tube : phi1 (![0, q0.1, q0.2], ![(1 : ℂ), 0, 0]) ∈ U_src_q := by
    have hpt1_m : ((![0, q0.1, q0.2], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V1 rZ1 rTh1 :=
      ⟨one_ne_zero, hq0V1, by simp [hrZ1], by simp [hrTh1], by simp [hrTh1]⟩
    obtain ⟨t1, ht1, hp1⟩ := hphi1_lam ((![0, q0.1, q0.2], ![(1 : ℂ), 0, 0]) : F1PhasePt)
      ⟨hpt1_m, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hp1' : phi1 (![0, q0.1, q0.2], ![(1 : ℂ), 0, 0]) = f1ContactToPhase y0 t1 := hp1
    rw [hp1']
    exact hUsq_in ⟨ht1, by rw [hΦc_y0', h4c2_f1PhaseToContact_contactToPhase y0 ht1, sub_self, norm_zero]; exact hr_src_in⟩
  have hpt2_tube : phi2 (![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) ∈ U_tgt_q := by
    have hpt2_m : ((![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) : F1PhasePt) ∈ h3Tube V2 rZ2 rTh2 :=
      ⟨one_ne_zero, hq0'V2, by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩
    obtain ⟨t2, ht2, hp2⟩ := hphi2_lam ((![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) : F1PhasePt)
      ⟨hpt2_m, ⟨rfl, rfl, rfl, one_ne_zero⟩⟩
    have hp2' : phi2 (![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) = f1ContactToPhase y0' t2 := hp2
    rw [hp2']
    exact ⟨ht2, by rw [h4c2_f1PhaseToContact_contactToPhase y0' ht2, sub_self, norm_zero]; exact hr_tgt_q⟩
  -- Shrink (r_s1, rZ_s1, rTh_s1) around ![q0.1, q0.2]
  have hphi1_c0 : ContinuousAt phi1 (![0, q0.1, q0.2], ![(1 : ℂ), 0, 0]) :=
    (hphi1_an (![0, q0.1, q0.2], ![(1 : ℂ), 0, 0])
      ⟨one_ne_zero, hq0V1, by simp [hrZ1], by simp [hrTh1], by simp [hrTh1]⟩).continuousAt
  obtain ⟨δ_s1, hδ_s1, hδ_s1_sub⟩ := Metric.mem_nhds_iff.mp (hphi1_c0 (hUsq_o.mem_nhds hpt1_tube))
  let r_s1 : ℝ := min r_s0 (δ_s1 / 2)
  let rZ_s1 : ℝ := min rZ_s0 (δ_s1 / 2)
  let rTh_s1 : ℝ := min rTh_s0 (δ_s1 / 2)
  have hr_s1 : 0 < r_s1 := lt_min hr_s0 (half_pos hδ_s1)
  have hrZ_s1 : 0 < rZ_s1 := lt_min hrZ_s0 (half_pos hδ_s1)
  have hrTh_s1 : 0 < rTh_s1 := lt_min hrTh_s0 (half_pos hδ_s1)
  let V_s1 : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_s1
  have hVs1_sub0 : V_s1 ⊆ V_s0 := Metric.ball_subset_ball (min_le_left _ _)
  have hTs1_sub0 : h3Tube V_s1 rZ_s1 rTh_s1 ⊆ h3Tube V_s0 rZ_s0 rTh_s0 := fun _ hq =>
    ⟨hq.1, hVs1_sub0 hq.2.1, lt_of_lt_of_le hq.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.2 (min_le_left _ _)⟩
  have hTs1_sub1 : h3Tube V_s1 rZ_s1 rTh_s1 ⊆ h3Tube V1 rZ1 rTh1 := fun _ hq =>
    ⟨hq.1, hVs0_sub (hVs1_sub0 hq.2.1), lt_of_lt_of_le hq.2.2.1 ((min_le_left _ _).trans hrZ_s0_le),
     lt_of_lt_of_le hq.2.2.2.1 ((min_le_left _ _).trans hrTh_s0_le),
     lt_of_lt_of_le hq.2.2.2.2 ((min_le_left _ _).trans hrTh_s0_le)⟩
  have hphi1_Ts1 : Set.MapsTo phi1 (h3Tube V_s1 rZ_s1 rTh_s1) U_src_q := fun q hq => by
    have hq_sc : (q.1, (q.2 0)⁻¹ • q.2) ∈ Metric.ball (![0, q0.1, q0.2], ![(1 : ℂ), 0, 0]) δ_s1 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hδ_s1]
        intro k; fin_cases k
        · simpa using lt_of_lt_of_le hq.2.2.1 ((min_le_right _ _).trans (by linarith))
        · have h := norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 0
          have hb : ‖h3BaseQ q - ![q0.1, q0.2]‖ < r_s1 := by simpa [V_s1, dist_eq_norm] using hq.2.1
          exact lt_of_le_of_lt (by simpa [h3BaseQ] using h) (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
        · have h := norm_le_pi_norm (h3BaseQ q - ![q0.1, q0.2]) 1
          have hb : ‖h3BaseQ q - ![q0.1, q0.2]‖ < r_s1 := by simpa [V_s1, dist_eq_norm] using hq.2.1
          exact lt_of_le_of_lt (by simpa [h3BaseQ] using h) (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
      · rw [dist_eq_norm, pi_norm_lt_iff hδ_s1]
        intro k; fin_cases k
        · simp [inv_mul_cancel₀ hq.1, hδ_s1]
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hq.2.2.2.1 ((min_le_right _ _).trans (by linarith))
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hq.2.2.2.2 ((min_le_right _ _).trans (by linarith))
    have hmem := hUsq_c _ (hδ_s1_sub hq_sc) (q.2 0) hq.1
    have hq_sc_T1 : (q.1, (q.2 0)⁻¹ • q.2) ∈ h3Tube V1 rZ1 rTh1 :=
      h4c2_isConic_h3Tube V1 rZ1 rTh1 q (hTs1_sub1 hq) (q.2 0)⁻¹ (inv_ne_zero hq.1)
    rw [← hphi1_hom _ hq_sc_T1 (q.2 0) hq.1, smul_smul, mul_inv_cancel₀ hq.1, one_smul] at hmem
    exact hmem
  -- Shrink (r_t1, rZ_t1, rTh_t1) around ![q0'.1, q0'.2] so χ(V_t1) ⊆ V_s1, phi2(T_t1) ⊆ U_tgt_q, Φ_comp(T_t1) ⊆ T_s1
  have hχ_q0' : χ ![q0'.1, q0'.2] = ![q0.1, q0.2] := by
    have hm1 := (hVt0_props _ (Metric.mem_ball_self hr_t0)).2.2.2.2.2.2.2
    have hq0_same : AtlasSame O1.OY O1.phiY
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ ![q0'.1, q0'.2] 0, χ ![q0'.1, q0'.2] 1))
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0) := by
      have hm1' := (hbij _ _).mp hm1
      have hm0' := (hbij _ _).mp hmaps0
      rcases hm1' with ⟨p1, hp1s, hp1V, hfp1⟩
      rcases hm0' with ⟨p2, hp2s, hp2V, hfp2⟩
      exact h4c2_atlasSame_trans hAt1 (h4c2_atlasSame_symm hAt1 hfp1)
        (h4c2_atlasSame_trans hAt1 (hfInv.1 p1 p2 hp1V hp2V
          (h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_symm hAt2 hp1s) hp2s)) hfp2)
    have hp := (h4c2_p1p1Coord_of_same (hSky1.2.1.1 _ _ _ _ _ _ hq0_same)).2.2
    simp only [p1p1Coord, p1FactorCoord, ↓reduceIte] at hp
    funext k; fin_cases k
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  have hΦc_0 : Φ_comp (![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) ∈ h3Tube V_s1 rZ_s1 rTh_s1 := by
    have hlam0 := hΦc_lam ![q0'.1, q0'.2] (Metric.mem_ball_self hr_t0) 1 one_ne_zero
    change (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt)))
      (![0, ![q0'.1, q0'.2] 0, ![q0'.1, q0'.2] 1], ![(1 : ℂ), 0, 0]) ∈ h3Tube V_s1 rZ_s1 rTh_s1
    rw [hlam0, hχ_q0', mul_one]
    exact ⟨(hVt0_props _ (Metric.mem_ball_self hr_t0)).2.2.1, Metric.mem_ball_self hr_s1,
      by simp [hrZ_s1], by simp [hrTh_s1], by simp [hrTh_s1]⟩
  have hχ_c0 : ContinuousAt χ ![q0'.1, q0'.2] := (hχ_an _ (Metric.mem_ball_self hr_t0)).continuousAt
  have hphi2_c0 : ContinuousAt phi2 (![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) :=
    (hphi2_an (![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0])
      ⟨one_ne_zero, hq0'V2, by simp [hrZ2], by simp [hrTh2], by simp [hrTh2]⟩).continuousAt
  have hΦc_c0 : ContinuousAt Φ_comp (![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) :=
    (hΦc_an _ ⟨one_ne_zero, Metric.mem_ball_self hr_t0, by simp [hrZ_t0], by simp [hrTh_t0], by simp [hrTh_t0]⟩).continuousAt
  obtain ⟨δ_χ, hδ_χ, hδ_χ_sub⟩ := Metric.mem_nhds_iff.mp
    (hχ_c0 (Metric.isOpen_ball.mem_nhds (by rw [hχ_q0']; exact Metric.mem_ball_self hr_s1)))
  obtain ⟨δ_p2, hδ_p2, hδ_p2_sub⟩ := Metric.mem_nhds_iff.mp (hphi2_c0 (hUtq_o.mem_nhds hpt2_tube))
  obtain ⟨δ_Φ, hδ_Φ, hδ_Φ_sub⟩ := Metric.mem_nhds_iff.mp
    (hΦc_c0 ((h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s1 rTh_s1).mem_nhds hΦc_0))
  let δ_t1 : ℝ := min δ_p2 δ_Φ
  have hδ_t1 : 0 < δ_t1 := lt_min hδ_p2 hδ_Φ
  let r_t1 : ℝ := min (min r_t0 δ_χ) (δ_t1 / 2)
  let rZ_t1 : ℝ := min rZ_t0 (δ_t1 / 2)
  let rTh_t1 : ℝ := min rTh_t0 (δ_t1 / 2)
  have hr_t1 : 0 < r_t1 := lt_min (lt_min hr_t0 hδ_χ) (half_pos hδ_t1)
  have hrZ_t1 : 0 < rZ_t1 := lt_min hrZ_t0 (half_pos hδ_t1)
  have hrTh_t1 : 0 < rTh_t1 := lt_min hrTh_t0 (half_pos hδ_t1)
  let V_t1 : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t1
  have hVt1_sub0 : V_t1 ⊆ V_t0 := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hTt1_sub0 : h3Tube V_t1 rZ_t1 rTh_t1 ⊆ h3Tube V_t0 rZ_t0 rTh_t0 := fun _ hq =>
    ⟨hq.1, hVt1_sub0 hq.2.1, lt_of_lt_of_le hq.2.2.1 (min_le_left _ _),
     lt_of_lt_of_le hq.2.2.2.1 (min_le_left _ _), lt_of_lt_of_le hq.2.2.2.2 (min_le_left _ _)⟩
  have hTt1_sub2 : h3Tube V_t1 rZ_t1 rTh_t1 ⊆ h3Tube V2 rZ2 rTh2 := fun _ hq =>
    ⟨hq.1, hVt0_sub (hVt1_sub0 hq.2.1), lt_of_lt_of_le hq.2.2.1 ((min_le_left _ _).trans hrZ_t0_le),
     lt_of_lt_of_le hq.2.2.2.1 ((min_le_left _ _).trans hrTh_t0_le),
     lt_of_lt_of_le hq.2.2.2.2 ((min_le_left _ _).trans hrTh_t0_le)⟩
  have hχ_Vt1 : Set.MapsTo χ V_t1 V_s1 := fun q hq =>
    hδ_χ_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hq)
  have hTt1_sc : ∀ q ∈ h3Tube V_t1 rZ_t1 rTh_t1,
      (q.1, (q.2 0)⁻¹ • q.2) ∈ Metric.ball (![0, q0'.1, q0'.2], ![(1 : ℂ), 0, 0]) δ_t1 := by
    intro q hq
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_t1]
      intro k; fin_cases k
      · simpa using lt_of_lt_of_le hq.2.2.1 ((min_le_right _ _).trans (by linarith))
      · have h := norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 0
        have hb : ‖h3BaseQ q - ![q0'.1, q0'.2]‖ < r_t1 := by simpa [V_t1, dist_eq_norm] using hq.2.1
        exact lt_of_le_of_lt (by simpa [h3BaseQ] using h) (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
      · have h := norm_le_pi_norm (h3BaseQ q - ![q0'.1, q0'.2]) 1
        have hb : ‖h3BaseQ q - ![q0'.1, q0'.2]‖ < r_t1 := by simpa [V_t1, dist_eq_norm] using hq.2.1
        exact lt_of_le_of_lt (by simpa [h3BaseQ] using h) (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
    · rw [dist_eq_norm, pi_norm_lt_iff hδ_t1]
      intro k; fin_cases k
      · simp [inv_mul_cancel₀ hq.1, hδ_t1]
      · simpa [div_eq_inv_mul] using lt_of_lt_of_le hq.2.2.2.1 ((min_le_right _ _).trans (by linarith))
      · simpa [div_eq_inv_mul] using lt_of_lt_of_le hq.2.2.2.2 ((min_le_right _ _).trans (by linarith))
  have hphi2_Tt1 : Set.MapsTo phi2 (h3Tube V_t1 rZ_t1 rTh_t1) U_tgt_q := fun q hq => by
    have hmem := hUtq_c _ (hδ_p2_sub (Metric.ball_subset_ball (min_le_left _ _) (hTt1_sc q hq))) (q.2 0) hq.1
    have hq_sc_T2 := h4c2_isConic_h3Tube V2 rZ2 rTh2 q (hTt1_sub2 hq) (q.2 0)⁻¹ (inv_ne_zero hq.1)
    rw [← hphi2_hom _ hq_sc_T2 (q.2 0) hq.1, smul_smul, mul_inv_cancel₀ hq.1, one_smul] at hmem
    exact hmem
  have hΦc_Tt1 : Set.MapsTo Φ_comp (h3Tube V_t1 rZ_t1 rTh_t1) (h3Tube V_s1 rZ_s1 rTh_s1) := fun q hq => by
    have hmem := h4c2_isConic_h3Tube V_s1 rZ_s1 rTh_s1 _
      (hδ_Φ_sub (Metric.ball_subset_ball (min_le_right _ _) (hTt1_sc q hq))) (q.2 0) hq.1
    have hq_sc_T0 := h4c2_isConic_h3Tube V_t0 rZ_t0 rTh_t0 q (hTt1_sub0 hq) (q.2 0)⁻¹ (inv_ne_zero hq.1)
    rw [← hΦc_hom _ hq_sc_T0 (q.2 0) hq.1, smul_smul, mul_inv_cancel₀ hq.1, one_smul] at hmem
    exact hmem
  -- Step 5: Assemble sheaf-local (ψ_comp, ψInv_comp) and invoke T_h_4b2.2.1.1 with E_μ = Fin 0 → ℂ
  let ψ_comp : F1ZSym → F1ZSym := fun P => st2 (kOp i j (st1Inv P))
  let ψInv_comp : F1ZSym → F1ZSym := fun Q => st1 (kInv (st2Inv Q))
  let U_s_tube : Set F1PhasePt := {z ∈ U_src_q | phi1Inv z ∈ h3Tube V_s1 rZ_s1 rTh_s1}
  let U_t_tube : Set F1PhasePt := {z ∈ U_tgt_q | phi2Inv z ∈ h3Tube V_t1 rZ_t1 rTh_t1}
  have hUst_o : IsOpen U_s_tube :=
    (hphi1Inv_an.continuousOn.mono (hUsq_sub_Usl.trans hUsl_sub)).isOpen_inter_preimage hUsq_o
      (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_s1 rTh_s1)
  have hUst_c : f1IsConic U_s_tube := fun z hz c hc =>
    ⟨hUsq_c z hz.1 c hc, by
      rw [hphi1Inv_hom z (hUsl_sub (hUsq_sub_Usl hz.1)) c hc]
      exact h4c2_isConic_h3Tube V_s1 rZ_s1 rTh_s1 _ hz.2 c hc⟩
  have hUtt_o : IsOpen U_t_tube :=
    (hphi2Inv_an.continuousOn.mono (hUtq_sub_Utl.trans fun _ hq => (hUtl_sub hq).1)).isOpen_inter_preimage hUtq_o
      (h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_t1 rTh_t1)
  have hUtt_c : f1IsConic U_t_tube := fun z hz c hc =>
    ⟨hUtq_c z hz.1 c hc, by
      rw [hphi2Inv_hom z ((hUtl_sub (hUtq_sub_Utl hz.1)).1) c hc]
      exact h4c2_isConic_h3Tube V_t1 rZ_t1 rTh_t1 _ hz.2 c hc⟩
  have hψ_comp_sl : f1IsSheafLocalOpMap (h3Tube V_s1 rZ_s1 rTh_s1) (h3Tube V_t1 rZ_t1 rTh_t1) ψ_comp Φ_comp := by
    intro Va Vb hVao hVac hVa hVbo hVbc hVb hmap
    let Ua : Set F1PhasePt := {z ∈ U_s_tube | phi1Inv z ∈ Va}
    let Ub : Set F1PhasePt := {z ∈ U_t_tube | phi2Inv z ∈ Vb}
    have hUao : IsOpen Ua :=
      (hphi1Inv_an.continuousOn.mono (fun _ hz => hUsl_sub (hUsq_sub_Usl hz.1))).isOpen_inter_preimage hUst_o hVao
    have hUac : f1IsConic Ua := fun z hz c hc =>
      ⟨hUst_c z hz.1 c hc, by
        rw [hphi1Inv_hom z (hUsl_sub (hUsq_sub_Usl hz.1.1)) c hc]; exact hVac _ hz.2 c hc⟩
    have hUbo : IsOpen Ub :=
      (hphi2Inv_an.continuousOn.mono (fun _ hz => (hUtl_sub (hUtq_sub_Utl hz.1)).1)).isOpen_inter_preimage hUtt_o hVbo
    have hUbc : f1IsConic Ub := fun z hz c hc =>
      ⟨hUtt_c z hz.1 c hc, by
        rw [hphi2Inv_hom z (hUtl_sub (hUtq_sub_Utl hz.1.1)).1 c hc]; exact hVbc _ hz.2 c hc⟩
    have hm_1 : Set.MapsTo phi1Inv Ua Va := fun _ hz => hz.2
    have hm_2 : Set.MapsTo (opCompPhaseMap O1 h i j) Ub Ua := fun z hz => by
      have hop_z : opCompPhaseMap O1 h i j z ∈ U_src_q := by
        rw [hop_eq_Utq z hz.1.1]; exact hΦs_maps hz.1.1
      have hphi2_inv : phi2 (phi2Inv z) = z := hphi2_r z (hUtl_sub (hUtq_sub_Utl hz.1.1)).1
      have hΦc_z : phi1Inv (opCompPhaseMap O1 h i j z) = Φ_comp (phi2Inv z) := by
        dsimp only [Φ_comp]; rw [hphi2_inv]
      exact ⟨⟨hop_z, by rw [hΦc_z]; exact hΦc_Tt1 (hVb hz.2)⟩, by rw [hΦc_z]; exact hmap hz.2⟩
    have hm_3 : Set.MapsTo phi2 Vb Ub := fun q hq =>
      ⟨⟨hphi2_Tt1 (hVb hq), by rw [hphi2_l q (hTt1_sub2 (hVb hq))]; exact hVb hq⟩,
       by rw [hphi2_l q (hTt1_sub2 (hVb hq))]; exact hq⟩
    have h1 := hst1Inv_sl Va Ua hVao hVac (hVa.trans hTs1_sub1) hUao hUac
      (fun _ hz => hUsl_sub (hUsq_sub_Usl hz.1.1)) hm_1
    have h2 := hkOp_sl_q Ua Ub hUao hUac (fun _ hz => hz.1.1) hUbo hUbc (fun _ hz => hz.1.1) hm_2
    have h3 := hst2_sl Ub Vb hUbo hUbc (fun _ hz => (hUtl_sub (hUtq_sub_Utl hz.1.1)).1)
      hVbo hVbc (hVb.trans hTt1_sub2) hm_3
    exact h4c2_f1IsLocalOpMap_comp (Φ1 := fun z => phi1Inv (opCompPhaseMap O1 h i j z)) (Φ2 := phi2)
      (h4c2_f1IsLocalOpMap_comp (Φ1 := phi1Inv) (Φ2 := opCompPhaseMap O1 h i j) h1 h2 hm_2) h3 hm_3
  have hψInv_comp_sl : f1IsSheafLocalOpMap (h3Tube V_t1 rZ_t1 rTh_t1) (h3Tube V_s1 rZ_s1 rTh_s1) ψInv_comp ΦInv_comp := by
    intro Vb Va hVbo hVbc hVb hVao hVac hVa hmap
    let Ub : Set F1PhasePt := {z ∈ U_t_tube | phi2Inv z ∈ Vb}
    let Ua : Set F1PhasePt := {z ∈ U_s_tube | phi1Inv z ∈ Va}
    have hUao : IsOpen Ua :=
      (hphi1Inv_an.continuousOn.mono (fun _ hz => hUsl_sub (hUsq_sub_Usl hz.1))).isOpen_inter_preimage hUst_o hVao
    have hUac : f1IsConic Ua := fun z hz c hc =>
      ⟨hUst_c z hz.1 c hc, by
        rw [hphi1Inv_hom z (hUsl_sub (hUsq_sub_Usl hz.1.1)) c hc]; exact hVac _ hz.2 c hc⟩
    have hUbo : IsOpen Ub :=
      (hphi2Inv_an.continuousOn.mono (fun _ hz => (hUtl_sub (hUtq_sub_Utl hz.1)).1)).isOpen_inter_preimage hUtt_o hVbo
    have hUbc : f1IsConic Ub := fun z hz c hc =>
      ⟨hUtt_c z hz.1 c hc, by
        rw [hphi2Inv_hom z (hUtl_sub (hUtq_sub_Utl hz.1.1)).1 c hc]; exact hVbc _ hz.2 c hc⟩
    have hm_1 : Set.MapsTo phi2Inv Ub Vb := fun _ hz => hz.2
    have hm_2 : Set.MapsTo ΦInv_op Ua Ub := fun z hz => by
      have hphi1_inv : phi1 (phi1Inv z) = z := hphi1_r z (hUsl_sub (hUsq_sub_Usl hz.1.1))
      have hΦI_z : phi2Inv (ΦInv_op z) = ΦInv_comp (phi1Inv z) := by
        dsimp only [ΦInv_comp]; rw [hphi1_inv]
      exact ⟨⟨hΦInvs_maps hz.1.1, by rw [hΦI_z]; exact hVb (hmap hz.2)⟩, by rw [hΦI_z]; exact hmap hz.2⟩
    have hm_3 : Set.MapsTo phi1 Va Ua := fun q hq =>
      ⟨⟨hphi1_Ts1 (hVa hq), by rw [hphi1_l q (hTs1_sub1 (hVa hq))]; exact hVa hq⟩,
       by rw [hphi1_l q (hTs1_sub1 (hVa hq))]; exact hq⟩
    have h1 := hst2Inv_sl Vb Ub hVbo hVbc (hVb.trans hTt1_sub2) hUbo hUbc
      (fun _ hz => (hUtl_sub (hUtq_sub_Utl hz.1.1)).1) hm_1
    have h2 := hkInv_sl Ub Ua hUbo hUbc (fun _ hz => hz.1.1) hUao hUac (fun _ hz => hz.1.1) hm_2
    have h3 := hst1_sl Ua Va hUao hUac (fun _ hz => hUsl_sub (hUsq_sub_Usl hz.1.1))
      hVao hVac (hVa.trans hTs1_sub1) hm_3
    exact h4c2_f1IsLocalOpMap_comp (Φ1 := fun z => phi2Inv (ΦInv_op z)) (Φ2 := phi1)
      (h4c2_f1IsLocalOpMap_comp (Φ1 := phi2Inv) (Φ2 := ΦInv_op) h1 h2 hm_2) h3 hm_3
  have hψ_comp_inv : ∀ (Va Vb : Set F1PhasePt),
      IsOpen Va → f1IsConic Va → Va ⊆ h3Tube V_s1 rZ_s1 rTh_s1 →
      IsOpen Vb → f1IsConic Vb → Vb ⊆ h3Tube V_t1 rZ_t1 rTh_t1 →
      Set.MapsTo Φ_comp Vb Va → Set.MapsTo ΦInv_comp Va Vb →
      (∀ m P, f1ZIsAnalytic m Va P → f1ZEqOn Va (ψInv_comp (ψ_comp P)) P) ∧
      (∀ m Q, f1ZIsAnalytic m Vb Q → f1ZEqOn Vb (ψ_comp (ψInv_comp Q)) Q) := by
    intro Va Vb hVao hVac hVa hVbo hVbc hVb hmapF hmapI
    let Ua : Set F1PhasePt := {z ∈ U_s_tube | phi1Inv z ∈ Va}
    let Ub : Set F1PhasePt := {z ∈ U_t_tube | phi2Inv z ∈ Vb}
    have hUao : IsOpen Ua :=
      (hphi1Inv_an.continuousOn.mono (fun _ hz => hUsl_sub (hUsq_sub_Usl hz.1))).isOpen_inter_preimage hUst_o hVao
    have hUac : f1IsConic Ua := fun z hz c hc =>
      ⟨hUst_c z hz.1 c hc, by
        rw [hphi1Inv_hom z (hUsl_sub (hUsq_sub_Usl hz.1.1)) c hc]; exact hVac _ hz.2 c hc⟩
    have hUbo : IsOpen Ub :=
      (hphi2Inv_an.continuousOn.mono (fun _ hz => (hUtl_sub (hUtq_sub_Utl hz.1)).1)).isOpen_inter_preimage hUtt_o hVbo
    have hUbc : f1IsConic Ub := fun z hz c hc =>
      ⟨hUtt_c z hz.1 c hc, by
        rw [hphi2Inv_hom z (hUtl_sub (hUtq_sub_Utl hz.1.1)).1 c hc]; exact hVbc _ hz.2 c hc⟩
    have hm_op : Set.MapsTo (opCompPhaseMap O1 h i j) Ub Ua := fun z hz => by
      have hphi2_inv : phi2 (phi2Inv z) = z := hphi2_r z (hUtl_sub (hUtq_sub_Utl hz.1.1)).1
      have hΦc_z : phi1Inv (opCompPhaseMap O1 h i j z) = Φ_comp (phi2Inv z) := by
        dsimp only [Φ_comp]; rw [hphi2_inv]
      exact ⟨⟨by rw [hop_eq_Utq z hz.1.1]; exact hΦs_maps hz.1.1,
        by rw [hΦc_z]; exact hΦc_Tt1 (hVb hz.2)⟩, by rw [hΦc_z]; exact hmapF hz.2⟩
    have hm_opI : Set.MapsTo ΦInv_op Ua Ub := fun z hz => by
      have hphi1_inv : phi1 (phi1Inv z) = z := hphi1_r z (hUsl_sub (hUsq_sub_Usl hz.1.1))
      have hΦI_z : phi2Inv (ΦInv_op z) = ΦInv_comp (phi1Inv z) := by
        dsimp only [ΦInv_comp]; rw [hphi1_inv]
      exact ⟨⟨hΦInvs_maps hz.1.1, by rw [hΦI_z]; exact hVb (hmapI hz.2)⟩, by rw [hΦI_z]; exact hmapI hz.2⟩
    have hm_phi1 : Set.MapsTo phi1 Va Ua := fun q hq =>
      ⟨⟨hphi1_Ts1 (hVa hq), by rw [hphi1_l q (hTs1_sub1 (hVa hq))]; exact hVa hq⟩,
       by rw [hphi1_l q (hTs1_sub1 (hVa hq))]; exact hq⟩
    have hm_phi2 : Set.MapsTo phi2 Vb Ub := fun q hq =>
      ⟨⟨hphi2_Tt1 (hVb hq), by rw [hphi2_l q (hTt1_sub2 (hVb hq))]; exact hVb hq⟩,
       by rw [hphi2_l q (hTt1_sub2 (hVb hq))]; exact hq⟩
    have hloc_st1 := hst1_sl Ua Va hUao hUac (fun _ hz => hUsl_sub (hUsq_sub_Usl hz.1.1)) hVao hVac (hVa.trans hTs1_sub1) hm_phi1
    have hloc_st2 := hst2_sl Ub Vb hUbo hUbc (fun _ hz => (hUtl_sub (hUtq_sub_Utl hz.1.1)).1) hVbo hVbc (hVb.trans hTt1_sub2) hm_phi2
    have hloc_kOp := hkOp_sl_q Ua Ub hUao hUac (fun _ hz => hz.1.1) hUbo hUbc (fun _ hz => hz.1.1) hm_op
    have hloc_k0 := hk0_sl_op Ua Ub hUao hUac (fun _ hz => hz.1.1) hUbo hUbc (fun _ hz => hz.1.1) hm_op
    have hloc_k0I := hk0Inv_sl Ub Ua hUbo hUbc (fun _ hz => hz.1.1) hUao hUac (fun _ hz => hz.1.1) hm_opI
    have hloc_kI := hkInv_sl Ub Ua hUbo hUbc (fun _ hz => hz.1.1) hUao hUac (fun _ hz => hz.1.1) hm_opI
    have hloc_adUA := hAdUA.1 Ub Ub hUbo hUbc (fun _ hz => hz.1.1) hUbo hUbc (fun _ hz => hz.1.1) (fun _ h => h)
    constructor
    · intro m P hP
      have hP1 : f1ZIsAnalytic m Ua (st1Inv P) :=
        ((hst1Inv_sl Va Ua hVao hVac (hVa.trans hTs1_sub1) hUao hUac
          (fun _ hz => hUsl_sub (hUsq_sub_Usl hz.1.1)) (fun _ hz => hz.2)).2.2.2.2.1 m P hP).1
      have hP2 : f1ZIsAnalytic m Ub (kOp i j (st1Inv P)) := (hloc_kOp.2.2.2.2.1 m _ hP1).1
      have hk0P1 : f1ZIsAnalytic m Ub (k0 (st1Inv P)) := (hloc_k0.2.2.2.2.1 m _ hP1).1
      have hstep1 : f1ZEqOn Ub (st2Inv (st2 (kOp i j (st1Inv P)))) (kOp i j (st1Inv P)) :=
        hst2_inv_l Ub hUbo hUbc (fun _ hz => (hUtl_sub (hUtq_sub_Utl hz.1.1)).1) m _ hP2
      have hstep2 : f1ZEqOn Ub (kOp i j (st1Inv P)) (h4AdUnit U_tgt_q U_int (k0 (st1Inv P))) :=
        h4c2_f1ZEqOn_trans
          (hUint_conj Ua Ub hUao hUac (fun _ hz => hz.1.1) hUbo hUbc (fun _ hz => hz.1.1) hm_op m _ hP1)
          (h4c2_f1ZEqOn_symm (hAdU.2 Ub m _ hUbo hUbc (fun _ hz => hz.1.1) hk0P1).1)
      have hstep3 : f1ZEqOn Ub (h4AdUnit U_tgt_q (f1ZAdjoint 0 U_int) (kOp i j (st1Inv P))) (k0 (st1Inv P)) :=
        h4c2_f1ZEqOn_trans (hloc_adUA.1 _ _ hstep2)
          (hAdU.2 Ub m _ hUbo hUbc (fun _ hz => hz.1.1) hk0P1).2.1
      have hstep4 : f1ZEqOn Ua (kInv (st2Inv (st2 (kOp i j (st1Inv P))))) (st1Inv P) :=
        h4c2_f1ZEqOn_trans (hloc_kI.1 _ _ hstep1)
          (h4c2_f1ZEqOn_trans (hloc_k0I.1 _ _ hstep3)
            (hk0_l Ua hUao hUac (fun _ hz => hz.1.1) m _ hP1))
      exact h4c2_f1ZEqOn_trans (hloc_st1.1 _ _ hstep4)
        (hst1_inv_r Va hVao hVac (hVa.trans hTs1_sub1) m P hP)
    · intro m Q hQ
      have hQ1 : f1ZIsAnalytic m Ub (st2Inv Q) :=
        ((hst2Inv_sl Vb Ub hVbo hVbc (hVb.trans hTt1_sub2) hUbo hUbc
          (fun _ hz => (hUtl_sub (hUtq_sub_Utl hz.1.1)).1) (fun _ hz => hz.2)).2.2.2.2.1 m Q hQ).1
      have hQ2 : f1ZIsAnalytic m Ua (kInv (st2Inv Q)) := (hloc_kI.2.2.2.2.1 m _ hQ1).1
      have hAdQ1 : f1ZIsAnalytic m Ub (h4AdUnit U_tgt_q (f1ZAdjoint 0 U_int) (st2Inv Q)) :=
        (hloc_adUA.2.2.2.2.1 m _ hQ1).1
      have hstep1 : f1ZEqOn Ua (st1Inv (st1 (kInv (st2Inv Q)))) (kInv (st2Inv Q)) :=
        hst1_inv_l Ua hUao hUac (fun _ hz => hUsl_sub (hUsq_sub_Usl hz.1.1)) m _ hQ2
      have hstep2 : f1ZEqOn Ub (k0 (kInv (st2Inv Q))) (h4AdUnit U_tgt_q (f1ZAdjoint 0 U_int) (st2Inv Q)) :=
        hk0_r Ub hUbo hUbc (fun _ hz => hz.1.1) m _ hAdQ1
      have hstep3 : f1ZEqOn Ub (kOp i j (kInv (st2Inv Q))) (st2Inv Q) :=
        h4c2_f1ZEqOn_trans
          (hUint_conj Ua Ub hUao hUac (fun _ hz => hz.1.1) hUbo hUbc (fun _ hz => hz.1.1) hm_op m _ hQ2)
          (h4c2_f1ZEqOn_trans
            (h4c2_f1ZEqOn_symm (hAdU.2 Ub m _ hUbo hUbc (fun _ hz => hz.1.1) (hloc_k0.2.2.2.2.1 m _ hQ2).1).1)
            (h4c2_f1ZEqOn_trans
              ((hAdU.1 Ub Ub hUbo hUbc (fun _ hz => hz.1.1) hUbo hUbc (fun _ hz => hz.1.1) (fun _ h => h)).1 _ _ hstep2)
              (hAdU.2 Ub m _ hUbo hUbc (fun _ hz => hz.1.1) hQ1).2.2))
      have hstep4 : f1ZEqOn Ub (kOp i j (st1Inv (st1 (kInv (st2Inv Q))))) (st2Inv Q) :=
        h4c2_f1ZEqOn_trans (hloc_kOp.1 _ _ hstep1) hstep3
      exact h4c2_f1ZEqOn_trans (hloc_st2.1 _ _ hstep4)
        (hst2_inv_r Vb hVbo hVbc (hVb.trans hTt1_sub2) m Q hQ)
  -- Invoke T_h_4b2.2.1.1 with E_μ = Fin 0 → ℂ
  have hfam_of_sl : ∀ {Ds Dt : Set F1PhasePt} {f_op : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt},
      f1IsSheafLocalOpMap Ds Dt f_op Φ →
      ∀ (Va Vb : Set F1PhasePt) (m : ℤ) (P : (Fin 0 → ℂ) → F1ZSym),
        IsOpen Va → f1IsConic Va → Va ⊆ Ds → IsOpen Vb → f1IsConic Vb → Vb ⊆ Dt →
        (∀ _ : Fin 0 → ℂ, Set.MapsTo Φ Vb Va) →
        h2FamilyIsAnalytic m (Set.univ : Set (Fin 0 → ℂ)) Va P →
        h2FamilyIsAnalytic m (Set.univ : Set (Fin 0 → ℂ)) Vb (fun μ => f_op (P μ)) := by
    intro Ds Dt f_op Φ hsl Va Vb m P hVao hVac hVa hVbo hVbc hVb hmap hP
    have hP0 : f1ZIsAnalytic m Va (P 0) :=
      ⟨hP.1.2.2.2.1 0 trivial, hVao, hVac,
       fun r => ⟨fun q hq => (hP.1.2.2.2.2 r).1 (0, q) ⟨trivial, hq⟩ |>.comp
           (h4c2_analyticAt_prodMk analyticAt_const analyticAt_id),
         (hP.1.2.2.2.2 r).2 0 trivial⟩,
       fun K hKc hKV => by
         obtain ⟨M, A, hM, hA, hbd⟩ := hP.2 {0} K isCompact_singleton (Set.subset_univ _) hKc hKV
         exact ⟨M, A, hM, hA, (hbd 0 rfl).2.2⟩⟩
    have hf0 : f1ZIsAnalytic m Vb (f_op (P 0)) :=
      ((hsl Va Vb hVao hVac hVa hVbo hVbc hVb (hmap 0)).2.2.2.2.1 m (P 0) hP0).1
    have hEq : (fun μ : Fin 0 → ℂ => f_op (P μ)) = fun _ => f_op (P 0) :=
      funext fun μ => by rw [Subsingleton.elim μ 0]
    rw [hEq]
    refine ⟨⟨isOpen_univ, hVbo, hVbc, fun _ _ => hf0.1, fun r => ?_⟩, ?_⟩
    · refine ⟨fun p hp => (hf0.2.2.2.1 r).1 p.2 hp.2 |>.comp analyticAt_snd,
        fun _ _ => (hf0.2.2.2.1 r).2⟩
    · intro S K _ _ hKc hKV
      obtain ⟨M, A, hM, hA, hbd⟩ := hf0.2.2.2.2 K hKc hKV
      exact ⟨M, A, hM, hA, fun _ _ => ⟨hM, hA, hbd⟩⟩
  obtain ⟨Ω', V_t', V_s', rZ', rTh', τ, τInv,
    _, h0Ω', _, hVt'_o, _, hq0'Vt', hVt'_sub, hVs'_o, _, hq0Vs', hVs'_sub,
    hrZ', hrZ'_le, hrTh', hrTh'_le, hχ_V', _, hτ_props, _⟩ :=
    hH4b2.2.1.1 (Fin 0 → ℂ) Set.univ 0 V_s1 V_t1 ![q0'.1, q0'.2] rZ_s1 rTh_s1 rZ_t1 rTh_t1
      (fun _ => Φ_comp) (fun _ => ΦInv_comp) (fun _ => χ) (fun _ => χInv)
      (fun _ => lam) (fun _ => J) (fun _ => ψ_comp) (fun _ => ψInv_comp)
      isOpen_univ trivial Metric.isOpen_ball (convex_ball _ _).isPreconnected
      Metric.isOpen_ball (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr_t1)
      hrZ_s1 hrTh_s1 hrZ_t1 hrTh_t1
      ((hΦc_an.mono hTt1_sub0).comp analyticOnNhd_snd fun _ hp => hp.2)
      ((hΦInvc_an.mono hTs1_sub0).comp analyticOnNhd_snd fun _ hp => hp.2)
      ((hχ_an.mono hVt1_sub0).comp analyticOnNhd_snd fun _ hp => hp.2)
      ((hχInv_an.mono hVs1_sub0).comp analyticOnNhd_snd fun _ hp => hp.2)
      ((hlam_an.mono hVt1_sub0).comp analyticOnNhd_snd fun _ hp => hp.2)
      ((hJ_an.mono hVt1_sub0).comp analyticOnNhd_snd fun _ hp => hp.2)
      (fun _ _ q hq => by
        have hp := hVt0_props q (hVt1_sub0 hq)
        exact ⟨hχ_Vt1 hq, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩)
      (fun _ _ => ⟨hΦc_Tt1, fun pt hpt => hΦc_inv_l pt (hTt1_sub0 hpt),
        fun pt hpt c hc => hΦc_hom pt (hTt1_sub0 hpt) c hc,
        fun pt hpt v => hΦc_1f pt (hTt1_sub0 hpt) v,
        fun q hq t ht => hΦc_lam q (hVt1_sub0 hq) t ht⟩)
      (fun _ _ => hψ_comp_sl) (fun _ _ => hψInv_comp_sl)
      (fun _ _ => hψ_comp_inv)
      (fun Va Vb m P hVao hVac hVa hVbo hVbc hVb hmap hP =>
        hfam_of_sl hψ_comp_sl Va Vb m P hVao hVac hVa hVbo hVbc hVb (fun μ => hmap μ trivial) hP)
      (fun Va Vb m Q hVao hVac hVa hVbo hVbc hVb hmap hQ =>
        hfam_of_sl hψInv_comp_sl Vb Va m Q hVbo hVbc hVb hVao hVac hVa (fun μ => hmap μ trivial) hQ)
  have hτ0 := hτ_props 0 h0Ω'
  -- Step 6: Shrink V_t := Metric.ball ![q0'.1, q0'.2] r_t ⊆ V_t' and set V_s := {q ∈ V_s' | χInv q ∈ V_t} = χ '' V_t
  obtain ⟨r_t, hr_t, hVt_sub'⟩ := Metric.isOpen_iff.mp hVt'_o ![q0'.1, q0'.2] hq0'Vt'
  let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
  let V_s : Set H3ModQ := {q ∈ V_s' | χInv q ∈ V_t}
  have hVt_sub0 : V_t ⊆ V_t0 := hVt_sub'.trans (hVt'_sub.trans hVt1_sub0)
  have hVt_sub2 : V_t ⊆ V2 := hVt_sub0.trans hVt0_sub
  have hVs_sub' : V_s ⊆ V_s' := Set.inter_subset_left
  have hVs_sub1 : V_s ⊆ V_s1 := hVs_sub'.trans hVs'_sub
  have hVs_sub0 : V_s ⊆ V_s0 := hVs_sub1.trans hVs1_sub0
  have hVs_subV1 : V_s ⊆ V1 := hVs_sub0.trans hVs0_sub
  have hVso : IsOpen V_s :=
    (hχInv_an.continuousOn.mono (hVs'_sub.trans hVs1_sub0)).isOpen_inter_preimage hVs'_o Metric.isOpen_ball
  have hχ_Vt_Vs : ∀ q ∈ V_t, χ q ∈ V_s := fun q hq =>
    ⟨hχ_V' 0 h0Ω' (hVt_sub' hq), by rw [(hVt0_props q (hVt_sub0 hq)).2.1]; exact hq⟩
  have hVs_eq_img : V_s = χ '' V_t := by
    ext q
    constructor
    · intro hq
      exact ⟨χInv q, hq.2, (hVs0_props q (hVs_sub0 hq)).2⟩
    · rintro ⟨w, hw, rfl⟩
      exact hχ_Vt_Vs w hw
  have hVsc : IsPreconnected V_s := by
    rw [hVs_eq_img]
    exact (convex_ball _ _).isPreconnected.image χ (hχ_an.continuousOn.mono hVt_sub0)
  let F : OpModSec → OpModSec := fun v => iso2Inv (τ 0 (iso1 v))
  let FInv : OpModSec → OpModSec := fun w => iso1Inv (τInv 0 (iso2 w))
  -- Helper: local matching tube for τ 0 on any open sub-pair (Va ⊆ V_s, Vb ⊆ V_t) with χ(Vb) ⊆ Va
  have hτ0_loc : ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ V_s → IsOpen Vb → Vb ⊆ V_t →
      Set.MapsTo χ Vb Va → ∀ q' ∈ Vb,
      ∃ (r_b rZ_b rTh_b : ℝ), 0 < r_b ∧ 0 < rZ_b ∧ rZ_b ≤ rZ' ∧ 0 < rTh_b ∧ rTh_b ≤ rTh' ∧
        Metric.ball q' r_b ⊆ Vb ∧
        Set.MapsTo Φ_comp (h3Tube (Metric.ball q' r_b) rZ_b rTh_b) (h3Tube Va rZ_s1 rTh_s1) := by
    intro Va Vb hVao _ hVbo hVb hmap q' hq'
    have hq'_t1 : q' ∈ V_t1 := hVt'_sub (hVt_sub' (hVb hq'))
    have hΦ_pt : Φ_comp (![0, q' 0, q' 1], ![(1 : ℂ), 0, 0]) ∈ h3Tube Va rZ_s1 rTh_s1 := by
      have hlam1 := hΦc_lam q' (hVt_sub0 (hVb hq')) 1 one_ne_zero
      change (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt)))
        (![0, q' 0, q' 1], ![(1 : ℂ), 0, 0]) ∈ h3Tube Va rZ_s1 rTh_s1
      rw [hlam1, mul_one]
      exact ⟨(hVt0_props q' (hVt_sub0 (hVb hq'))).2.2.1,
        by change ![χ q' 0, χ q' 1] ∈ Va; rw [h4c2_vec2_eta]; exact hmap hq',
        by simp [hrZ_s1], by simp [hrTh_s1], by simp [hrTh_s1]⟩
    have hc_Φ : ContinuousAt Φ_comp (![0, q' 0, q' 1], ![(1 : ℂ), 0, 0]) :=
      (hΦc_an (![0, q' 0, q' 1], ![(1 : ℂ), 0, 0])
        ⟨one_ne_zero, by change ![q' 0, q' 1] ∈ V_t0; rw [h4c2_vec2_eta]; exact hVt_sub0 (hVb hq'),
          by simp [hrZ_t0], by simp [hrTh_t0], by simp [hrTh_t0]⟩).continuousAt
    obtain ⟨δ1, hδ1, hδ1_sub⟩ := Metric.mem_nhds_iff.mp
      (hc_Φ ((h4c2_isOpen_h3Tube hVao rZ_s1 rTh_s1).mem_nhds hΦ_pt))
    obtain ⟨δ2, hδ2, hδ2_sub⟩ := Metric.isOpen_iff.mp hVbo q' hq'
    let r_b := min δ2 (δ1 / 2)
    let rZ_b := min rZ' (δ1 / 2)
    let rTh_b := min rTh' (δ1 / 2)
    refine ⟨r_b, rZ_b, rTh_b, lt_min hδ2 (half_pos hδ1), lt_min hrZ' (half_pos hδ1), min_le_left _ _,
      lt_min hrTh' (half_pos hδ1), min_le_left _ _, (Metric.ball_subset_ball (min_le_left _ _)).trans hδ2_sub, ?_⟩
    intro pt hpt
    have hpt_T0 : pt ∈ h3Tube V_t0 rZ_t0 rTh_t0 :=
      hTt1_sub0 ⟨hpt.1, hVt'_sub (hVt_sub' (hVb (hδ2_sub (Metric.ball_subset_ball (min_le_left _ _) hpt.2.1)))),
        lt_of_lt_of_le hpt.2.2.1 ((min_le_left _ _).trans hrZ'_le),
        lt_of_lt_of_le hpt.2.2.2.1 ((min_le_left _ _).trans hrTh'_le),
        lt_of_lt_of_le hpt.2.2.2.2 ((min_le_left _ _).trans hrTh'_le)⟩
    have hsc : (pt.1, (pt.2 0)⁻¹ • pt.2) ∈ Metric.ball (![0, q' 0, q' 1], ![(1 : ℂ), 0, 0]) δ1 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hδ1]
        intro k; fin_cases k
        · simpa using lt_of_lt_of_le hpt.2.2.1 ((min_le_right _ _).trans (by linarith))
        · have h := norm_le_pi_norm (h3BaseQ pt - q') 0
          have hb : ‖h3BaseQ pt - q'‖ < r_b := by simpa [dist_eq_norm] using hpt.2.1
          exact lt_of_le_of_lt (by simpa [h3BaseQ] using h) (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
        · have h := norm_le_pi_norm (h3BaseQ pt - q') 1
          have hb : ‖h3BaseQ pt - q'‖ < r_b := by simpa [dist_eq_norm] using hpt.2.1
          exact lt_of_le_of_lt (by simpa [h3BaseQ] using h) (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
      · rw [dist_eq_norm, pi_norm_lt_iff hδ1]
        intro k; fin_cases k
        · simp [inv_mul_cancel₀ hpt.1, hδ1]
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hpt.2.2.2.1 ((min_le_right _ _).trans (by linarith))
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hpt.2.2.2.2 ((min_le_right _ _).trans (by linarith))
    have hmem := h4c2_isConic_h3Tube Va rZ_s1 rTh_s1 _ (hδ1_sub hsc) (pt.2 0) hpt.1
    have hpt_sc := h4c2_isConic_h3Tube V_t0 rZ_t0 rTh_t0 pt hpt_T0 (pt.2 0)⁻¹ (inv_ne_zero hpt.1)
    rw [← hΦc_hom _ hpt_sc (pt.2 0) hpt.1, smul_smul, mul_inv_cancel₀ hpt.1, one_smul] at hmem
    exact hmem
  have hτInv0_loc : ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ V_s → IsOpen Vb → Vb ⊆ V_t →
      Set.MapsTo χInv Va Vb → ∀ q ∈ Va,
      ∃ (r_a rZ_a rTh_a : ℝ), 0 < r_a ∧ 0 < rZ_a ∧ rZ_a ≤ rZ_s1 ∧ 0 < rTh_a ∧ rTh_a ≤ rTh_s1 ∧
        Metric.ball q r_a ⊆ Va ∧
        Set.MapsTo ΦInv_comp (h3Tube (Metric.ball q r_a) rZ_a rTh_a) (h3Tube Vb rZ' rTh') := by
    intro Va Vb hVao hVa hVbo hVb hmap q hq
    have hq_s0 : q ∈ V_s0 := hVs_sub0 (hVa hq)
    have hΦI_pt : ΦInv_comp (![0, q 0, q 1], ![(1 : ℂ), 0, 0]) ∈ h3Tube Vb rZ' rTh' := by
      have hχq : χ (χInv q) = q := (hVs0_props q hq_s0).2
      have hlam_ne : lam (χInv q) ≠ 0 := (hVt0_props (χInv q) (hVt_sub0 (hVb (hmap hq)))).2.2.1
      have h1 := hΦc_lam (χInv q) (hVt_sub0 (hVb (hmap hq))) (lam (χInv q))⁻¹ (inv_ne_zero hlam_ne)
      rw [hχq, mul_inv_cancel₀ hlam_ne] at h1
      have hpt_T0 : (![0, χInv q 0, χInv q 1], ![(lam (χInv q))⁻¹, 0, 0]) ∈ h3Tube V_t0 rZ_t0 rTh_t0 :=
        ⟨inv_ne_zero hlam_ne, by change ![χInv q 0, χInv q 1] ∈ V_t0; rw [h4c2_vec2_eta]; exact hVt_sub0 (hVb (hmap hq)),
          by simp [hrZ_t0], by simp [hrTh_t0], by simp [hrTh_t0]⟩
      have h2 := hΦc_inv_l _ hpt_T0
      rw [h1] at h2
      change (fun pt => phi2Inv (f1ContactSymplect (fun y => atlasCoord O2.phiY (h.f (i, y)) j)
        (fun y => ((fun y' => (h.unit i j ((fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i) y'))⁻¹)
          ((fun y => atlasCoord O2.phiY (h.f (i, y)) j) y))⁻¹) (phi1 pt)))
        (![0, q 0, q 1], ![(1 : ℂ), 0, 0]) ∈ h3Tube Vb rZ' rTh'
      rw [h2]
      exact ⟨inv_ne_zero hlam_ne, by change ![χInv q 0, χInv q 1] ∈ Vb; rw [h4c2_vec2_eta]; exact hmap hq,
        by simp [hrZ'], by simp [hrTh'], by simp [hrTh']⟩
    have hc_ΦI : ContinuousAt ΦInv_comp (![0, q 0, q 1], ![(1 : ℂ), 0, 0]) :=
      (hΦInvc_an (![0, q 0, q 1], ![(1 : ℂ), 0, 0])
        ⟨one_ne_zero, by change ![q 0, q 1] ∈ V_s0; rw [h4c2_vec2_eta]; exact hq_s0,
          by simp [hrZ_s0], by simp [hrTh_s0], by simp [hrTh_s0]⟩).continuousAt
    obtain ⟨δ1, hδ1, hδ1_sub⟩ := Metric.mem_nhds_iff.mp
      (hc_ΦI ((h4c2_isOpen_h3Tube hVbo rZ' rTh').mem_nhds hΦI_pt))
    obtain ⟨δ2, hδ2, hδ2_sub⟩ := Metric.isOpen_iff.mp hVao q hq
    let r_a := min δ2 (δ1 / 2)
    let rZ_a := min rZ_s1 (δ1 / 2)
    let rTh_a := min rTh_s1 (δ1 / 2)
    refine ⟨r_a, rZ_a, rTh_a, lt_min hδ2 (half_pos hδ1), lt_min hrZ_s1 (half_pos hδ1), min_le_left _ _,
      lt_min hrTh_s1 (half_pos hδ1), min_le_left _ _, (Metric.ball_subset_ball (min_le_left _ _)).trans hδ2_sub, ?_⟩
    intro pt hpt
    have hpt_T0 : pt ∈ h3Tube V_s0 rZ_s0 rTh_s0 :=
      hTs1_sub0 ⟨hpt.1, hVs_sub1 (hVa (hδ2_sub (Metric.ball_subset_ball (min_le_left _ _) hpt.2.1))),
        lt_of_lt_of_le hpt.2.2.1 (min_le_left _ _),
        lt_of_lt_of_le hpt.2.2.2.1 (min_le_left _ _),
        lt_of_lt_of_le hpt.2.2.2.2 (min_le_left _ _)⟩
    have hsc : (pt.1, (pt.2 0)⁻¹ • pt.2) ∈ Metric.ball (![0, q 0, q 1], ![(1 : ℂ), 0, 0]) δ1 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, pi_norm_lt_iff hδ1]
        intro k; fin_cases k
        · simpa using lt_of_lt_of_le hpt.2.2.1 ((min_le_right _ _).trans (by linarith))
        · have h := norm_le_pi_norm (h3BaseQ pt - q) 0
          have hb : ‖h3BaseQ pt - q‖ < r_a := by simpa [dist_eq_norm] using hpt.2.1
          exact lt_of_le_of_lt (by simpa [h3BaseQ] using h) (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
        · have h := norm_le_pi_norm (h3BaseQ pt - q) 1
          have hb : ‖h3BaseQ pt - q‖ < r_a := by simpa [dist_eq_norm] using hpt.2.1
          exact lt_of_le_of_lt (by simpa [h3BaseQ] using h) (lt_of_lt_of_le hb ((min_le_right _ _).trans (by linarith)))
      · rw [dist_eq_norm, pi_norm_lt_iff hδ1]
        intro k; fin_cases k
        · simp [inv_mul_cancel₀ hpt.1, hδ1]
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hpt.2.2.2.1 ((min_le_right _ _).trans (by linarith))
        · simpa [div_eq_inv_mul] using lt_of_lt_of_le hpt.2.2.2.2 ((min_le_right _ _).trans (by linarith))
    have hmem := h4c2_isConic_h3Tube Vb rZ' rTh' _ (hδ1_sub hsc) (pt.2 0) hpt.1
    have hpt_sc : (pt.1, (pt.2 0)⁻¹ • pt.2) ∈ h3Tube V_s0 rZ_s0 rTh_s0 :=
      h4c2_isConic_h3Tube V_s0 rZ_s0 rTh_s0 pt hpt_T0 (pt.2 0)⁻¹ (inv_ne_zero hpt.1)
    -- Homogeneity of ΦInv_comp on h3Tube V_s0 rZ_s0 rTh_s0
    have hΦI_hom : ΦInv_comp ((pt.1, (pt.2 0)⁻¹ • pt.2).1, (pt.2 0) • (pt.1, (pt.2 0)⁻¹ • pt.2).2) =
        ((ΦInv_comp (pt.1, (pt.2 0)⁻¹ • pt.2)).1, (pt.2 0) • (ΦInv_comp (pt.1, (pt.2 0)⁻¹ • pt.2)).2) := by
      have hp1_m := hphi1_sl hpt_sc
      have hp1_T1 : (pt.1, (pt.2 0)⁻¹ • pt.2) ∈ h3Tube V1 rZ1 rTh1 :=
        ⟨hpt_sc.1, hVs0_sub hpt_sc.2.1, lt_of_lt_of_le hpt_sc.2.2.1 hrZ_s0_le,
         lt_of_lt_of_le hpt_sc.2.2.2.1 hrTh_s0_le, lt_of_lt_of_le hpt_sc.2.2.2.2 hrTh_s0_le⟩
      dsimp only [ΦInv_comp, ΦInv_op]
      rw [hphi1_hom _ hp1_T1 (pt.2 0) hpt.1, h4c2_f1ContactSymplect_smul _ _ _ hpt.1,
        hphi2Inv_hom _ (hUtl_sub (hΦInv_st hp1_m)).1 (pt.2 0) hpt.1]
    rw [← hΦI_hom] at hmem
    simpa only [smul_smul, mul_inv_cancel₀ hpt.1, one_smul] using hmem
  -- Assemble the F / FInv action properties
  have hF_props : ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ V_s → IsOpen Vb → Vb ⊆ V_t →
      Set.MapsTo χ Vb Va →
      let Wa : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Va ∧ pt.2 ≠ 0}
      let Wb : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vb ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d Wa m1 → opModIsAnalytic d Wa m2 →
        opModEqOn Wa m1 m2 → opModEqOn Wb (F m1) (F m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d Wa m1 → opModIsAnalytic d Wa m2 →
        opModEqOn Wb (F (opModAdd m1 m2)) (opModAdd (F m1) (F m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d Wa v →
        opModEqOn Wb (F (opModSmul c v)) (opModSmul c (F v))) ∧
      (∀ d v, opModIsAnalytic d Wa v → opModIsAnalytic d Wb (F v)) ∧
      (∀ (U1 U2 : Set F1PhasePt),
        OpModDomLiftsInto O1 0 i U1 Wa → OpModDomLiftsInto O2 x2 j U2 Wb →
        U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d Wa v →
          opModEqOn Wb (F (O1.modAct 0 i P v)) (O2.modAct x2 j (kOp i j P) (F v))) := by
    intro Va Vb hVao hVa hVbo hVb hmap Wa Wb
    have hi1 := hiso1 Va hVao (hVa.trans hVs_subV1)
    have hi2 := hiso2 Vb hVbo (hVb.trans hVt_sub2)
    have hτ_an : ∀ d v, opModIsAnalytic d Wa v → opModIsAnalytic d Wb (τ 0 v) := fun d v hv => by
      refine h4c2_opModIsAnalytic_of_local (h4c2_isOpen_opCone hVbo)
        (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩) (fun q' hq' => ?_)
      obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
        hτ0_loc Va Vb hVao hVa hVbo hVb hmap ![q'.1, q'.2] hq'.1
      have hs := hτ0.2.1 Va (Metric.ball ![q'.1, q'.2] r_b) rZ_s1 rTh_s1 rZ_b rTh_b
        hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
        hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ h => hmap (hB_sub h)) hΦ_sub
      exact ⟨Metric.ball ![q'.1, q'.2] r_b, τ 0 v, Metric.isOpen_ball, Metric.mem_ball_self hr_b,
        hs.2.2.2.1 d v hv, h4c2_opModEqOn_refl _ _⟩
    have hτ_congr : ∀ d m1 m2, opModIsAnalytic d Wa m1 → opModIsAnalytic d Wa m2 →
        opModEqOn Wa m1 m2 → opModEqOn Wb (τ 0 m1) (τ 0 m2) := fun d m1 m2 h1 h2 heq k pt hpt => by
      obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
        hτ0_loc Va Vb hVao hVa hVbo hVb hmap ![pt.1.1, pt.1.2] hpt.1
      have hs := hτ0.2.1 Va (Metric.ball ![pt.1.1, pt.1.2] r_b) rZ_s1 rTh_s1 rZ_b rTh_b
        hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
        hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ h => hmap (hB_sub h)) hΦ_sub
      exact hs.1 d m1 m2 h1 h2 heq k pt ⟨Metric.mem_ball_self hr_b, hpt.2⟩
    have hτ_add : ∀ d m1 m2, opModIsAnalytic d Wa m1 → opModIsAnalytic d Wa m2 →
        opModEqOn Wb (τ 0 (opModAdd m1 m2)) (opModAdd (τ 0 m1) (τ 0 m2)) := fun d m1 m2 h1 h2 k pt hpt => by
      obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
        hτ0_loc Va Vb hVao hVa hVbo hVb hmap ![pt.1.1, pt.1.2] hpt.1
      have hs := hτ0.2.1 Va (Metric.ball ![pt.1.1, pt.1.2] r_b) rZ_s1 rTh_s1 rZ_b rTh_b
        hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
        hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ h => hmap (hB_sub h)) hΦ_sub
      exact hs.2.1 d m1 m2 h1 h2 k pt ⟨Metric.mem_ball_self hr_b, hpt.2⟩
    have hτ_smul : ∀ d (c : ℂ) v, opModIsAnalytic d Wa v →
        opModEqOn Wb (τ 0 (opModSmul c v)) (opModSmul c (τ 0 v)) := fun d c v hv k pt hpt => by
      obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
        hτ0_loc Va Vb hVao hVa hVbo hVb hmap ![pt.1.1, pt.1.2] hpt.1
      have hs := hτ0.2.1 Va (Metric.ball ![pt.1.1, pt.1.2] r_b) rZ_s1 rTh_s1 rZ_b rTh_b
        hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
        hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ h => hmap (hB_sub h)) hΦ_sub
      exact hs.2.2.1 d c v hv k pt ⟨Metric.mem_ball_self hr_b, hpt.2⟩
    refine ⟨fun d m1 m2 h1 h2 heq =>
        (hi2.1 d _ _ (hτ_an d _ (hi1.2.2.2.1 d m1 h1).1) (hτ_an d _ (hi1.2.2.2.1 d m2 h2).1)
          (hτ_congr d _ _ (hi1.2.2.2.1 d m1 h1).1 (hi1.2.2.2.1 d m2 h2).1 (hi1.1 d m1 m2 h1 h2 heq).1)).2,
      fun d m1 m2 h1 h2 =>
        h4c2_opModEqOn_trans
          ((hi2.1 d _ _ (hτ_an d _ (hi1.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2)).1)
            (h4c2_opModIsAnalytic_add (hτ_an d _ (hi1.2.2.2.1 d m1 h1).1) (hτ_an d _ (hi1.2.2.2.1 d m2 h2).1))
            (h4c2_opModEqOn_trans
              (hτ_congr d _ _ (hi1.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2)).1
                (h4c2_opModIsAnalytic_add (hi1.2.2.2.1 d m1 h1).1 (hi1.2.2.2.1 d m2 h2).1) (hi1.2.1 d m1 m2 h1 h2).1)
              (hτ_add d _ _ (hi1.2.2.2.1 d m1 h1).1 (hi1.2.2.2.1 d m2 h2).1))).2)
          (hi2.2.1 d _ _ (hτ_an d _ (hi1.2.2.2.1 d m1 h1).1) (hτ_an d _ (hi1.2.2.2.1 d m2 h2).1)).2,
      fun d c v hv =>
        h4c2_opModEqOn_trans
          ((hi2.1 d _ _ (hτ_an d _ (hi1.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hv)).1)
            (h4c2_opModIsAnalytic_smul c (hτ_an d _ (hi1.2.2.2.1 d v hv).1))
            (h4c2_opModEqOn_trans
              (hτ_congr d _ _ (hi1.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hv)).1
                (h4c2_opModIsAnalytic_smul c (hi1.2.2.2.1 d v hv).1) (hi1.2.2.1 d c v hv).1)
              (hτ_smul d c _ (hi1.2.2.2.1 d v hv).1))).2)
          (hi2.2.2.1 d c _ (hτ_an d _ (hi1.2.2.2.1 d v hv).1)).2,
      fun d v hv => (hi2.2.2.2.1 d _ (hτ_an d _ (hi1.2.2.2.1 d v hv).1)).2,
      fun U1_loc U2_loc hL1 hL2 _ hmapU m d P v hP hv k pt hpt => ?_⟩
    exact h4c2_local_semi_F_semi hG1 hH4b2 i j hStd1' hStd2'
        hVao hVbo hmap (hVa.trans hVs_sub') (hVa.trans hVs_sub1) (hVa.trans hVs_subV1)
        (hVb.trans hVt_sub') (hVb.trans (hVt_sub'.trans hVt'_sub)) (hVb.trans hVt_sub0) (hVb.trans hVt_sub2)
        hrZ1 hrTh1 hrZ2 hrTh2 hrZ_s1 ((min_le_left _ _).trans hrZ_s0_le) hrTh_s1 ((min_le_left _ _).trans hrTh_s0_le)
        hrZ_t0 hrTh_t0 hrZ' hrZ'_le (hrZ'_le.trans ((min_le_left _ _).trans hrZ_t0_le))
        hrTh' hrTh'_le (hrTh'_le.trans ((min_le_left _ _).trans hrTh_t0_le))
        hTs1_sub1 hTt1_sub0 hTt1_sub2 hU2_sub hUsq_o hUsq_c (hUsq_sub_Usl.trans hUsl_sub)
        hUtq_o hUtq_c (hUtq_sub_Utl.trans fun _ hq => (hUtl_sub hq).1)
        (fun z hz => by rw [hop_eq_Utq z hz]; exact hΦs_maps hz)
        hphi1_an hphi1Inv_an hphi1_l hphi1_hom hphi1Inv_hom hphi1_lam hphi1_Ts1
        hphi2_an hphi2Inv_an hphi2_l hphi2_r hphi2_hom hphi2Inv_hom hphi2_lam hphi2_Tt1
        hχ_an (fun q hq => (hVt0_props q hq).2.2.1) hΦc_an hΦc_hom hΦc_lam
        hst1_sl hst1_inv_l hst2_sl hkOp_sl_q hiso1 hiso2 hτ0.2.1
        U1_loc U2_loc hL1 hL2 hmapU m d P v hP hv k pt hpt
  have hFInv_props : ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ V_s → IsOpen Vb → Vb ⊆ V_t →
      Set.MapsTo χInv Va Vb →
      let Wa : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Va ∧ pt.2 ≠ 0}
      let Wb : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vb ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d Wb m1 → opModIsAnalytic d Wb m2 →
        opModEqOn Wb m1 m2 → opModEqOn Wa (FInv m1) (FInv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d Wb m1 → opModIsAnalytic d Wb m2 →
        opModEqOn Wa (FInv (opModAdd m1 m2)) (opModAdd (FInv m1) (FInv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d Wb v →
        opModEqOn Wa (FInv (opModSmul c v)) (opModSmul c (FInv v))) ∧
      (∀ d v, opModIsAnalytic d Wb v → opModIsAnalytic d Wa (FInv v)) := by
    intro Va Vb hVao hVa hVbo hVb hmap Wa Wb
    have hi1 := hiso1 Va hVao (hVa.trans hVs_subV1)
    have hi2 := hiso2 Vb hVbo (hVb.trans hVt_sub2)
    have hτI_an : ∀ d w, opModIsAnalytic d Wb w → opModIsAnalytic d Wa (τInv 0 w) := fun d w hw => by
      refine h4c2_opModIsAnalytic_of_local (h4c2_isOpen_opCone hVao)
        (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩) (fun q hq => ?_)
      obtain ⟨r_a, rZ_a, rTh_a, hr_a, hrZ_a, hrZ_a_le, hrTh_a, hrTh_a_le, hB_sub, hΦI_sub⟩ :=
        hτInv0_loc Va Vb hVao hVa hVbo hVb hmap ![q.1, q.2] hq.1
      have hs := hτ0.2.2.1 (Metric.ball ![q.1, q.2] r_a) Vb rZ_a rTh_a rZ' rTh'
        Metric.isOpen_ball (hB_sub.trans (hVa.trans hVs_sub')) hVbo (hVb.trans hVt_sub')
        hrZ_a hrZ_a_le hrTh_a hrTh_a_le hrZ' le_rfl hrTh' le_rfl (fun _ h => hmap (hB_sub h)) hΦI_sub
      exact ⟨Metric.ball ![q.1, q.2] r_a, τInv 0 w, Metric.isOpen_ball, Metric.mem_ball_self hr_a,
        hs.2.2.2.1 d w hw, h4c2_opModEqOn_refl _ _⟩
    have hτI_congr : ∀ d m1 m2, opModIsAnalytic d Wb m1 → opModIsAnalytic d Wb m2 →
        opModEqOn Wb m1 m2 → opModEqOn Wa (τInv 0 m1) (τInv 0 m2) := fun d m1 m2 h1 h2 heq k pt hpt => by
      obtain ⟨r_a, rZ_a, rTh_a, hr_a, hrZ_a, hrZ_a_le, hrTh_a, hrTh_a_le, hB_sub, hΦI_sub⟩ :=
        hτInv0_loc Va Vb hVao hVa hVbo hVb hmap ![pt.1.1, pt.1.2] hpt.1
      have hs := hτ0.2.2.1 (Metric.ball ![pt.1.1, pt.1.2] r_a) Vb rZ_a rTh_a rZ' rTh'
        Metric.isOpen_ball (hB_sub.trans (hVa.trans hVs_sub')) hVbo (hVb.trans hVt_sub')
        hrZ_a hrZ_a_le hrTh_a hrTh_a_le hrZ' le_rfl hrTh' le_rfl (fun _ h => hmap (hB_sub h)) hΦI_sub
      exact hs.1 d m1 m2 h1 h2 heq k pt ⟨Metric.mem_ball_self hr_a, hpt.2⟩
    have hτI_add : ∀ d m1 m2, opModIsAnalytic d Wb m1 → opModIsAnalytic d Wb m2 →
        opModEqOn Wa (τInv 0 (opModAdd m1 m2)) (opModAdd (τInv 0 m1) (τInv 0 m2)) := fun d m1 m2 h1 h2 k pt hpt => by
      obtain ⟨r_a, rZ_a, rTh_a, hr_a, hrZ_a, hrZ_a_le, hrTh_a, hrTh_a_le, hB_sub, hΦI_sub⟩ :=
        hτInv0_loc Va Vb hVao hVa hVbo hVb hmap ![pt.1.1, pt.1.2] hpt.1
      have hs := hτ0.2.2.1 (Metric.ball ![pt.1.1, pt.1.2] r_a) Vb rZ_a rTh_a rZ' rTh'
        Metric.isOpen_ball (hB_sub.trans (hVa.trans hVs_sub')) hVbo (hVb.trans hVt_sub')
        hrZ_a hrZ_a_le hrTh_a hrTh_a_le hrZ' le_rfl hrTh' le_rfl (fun _ h => hmap (hB_sub h)) hΦI_sub
      exact hs.2.1 d m1 m2 h1 h2 k pt ⟨Metric.mem_ball_self hr_a, hpt.2⟩
    have hτI_smul : ∀ d (c : ℂ) w, opModIsAnalytic d Wb w →
        opModEqOn Wa (τInv 0 (opModSmul c w)) (opModSmul c (τInv 0 w)) := fun d c w hw k pt hpt => by
      obtain ⟨r_a, rZ_a, rTh_a, hr_a, hrZ_a, hrZ_a_le, hrTh_a, hrTh_a_le, hB_sub, hΦI_sub⟩ :=
        hτInv0_loc Va Vb hVao hVa hVbo hVb hmap ![pt.1.1, pt.1.2] hpt.1
      have hs := hτ0.2.2.1 (Metric.ball ![pt.1.1, pt.1.2] r_a) Vb rZ_a rTh_a rZ' rTh'
        Metric.isOpen_ball (hB_sub.trans (hVa.trans hVs_sub')) hVbo (hVb.trans hVt_sub')
        hrZ_a hrZ_a_le hrTh_a hrTh_a_le hrZ' le_rfl hrTh' le_rfl (fun _ h => hmap (hB_sub h)) hΦI_sub
      exact hs.2.2.1 d c w hw k pt ⟨Metric.mem_ball_self hr_a, hpt.2⟩
    refine ⟨fun d m1 m2 h1 h2 heq =>
        (hi1.1 d _ _ (hτI_an d _ (hi2.2.2.2.1 d m1 h1).1) (hτI_an d _ (hi2.2.2.2.1 d m2 h2).1)
          (hτI_congr d _ _ (hi2.2.2.2.1 d m1 h1).1 (hi2.2.2.2.1 d m2 h2).1 (hi2.1 d m1 m2 h1 h2 heq).1)).2,
      fun d m1 m2 h1 h2 =>
        h4c2_opModEqOn_trans
          ((hi1.1 d _ _ (hτI_an d _ (hi2.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2)).1)
            (h4c2_opModIsAnalytic_add (hτI_an d _ (hi2.2.2.2.1 d m1 h1).1) (hτI_an d _ (hi2.2.2.2.1 d m2 h2).1))
            (h4c2_opModEqOn_trans
              (hτI_congr d _ _ (hi2.2.2.2.1 d _ (h4c2_opModIsAnalytic_add h1 h2)).1
                (h4c2_opModIsAnalytic_add (hi2.2.2.2.1 d m1 h1).1 (hi2.2.2.2.1 d m2 h2).1) (hi2.2.1 d m1 m2 h1 h2).1)
              (hτI_add d _ _ (hi2.2.2.2.1 d m1 h1).1 (hi2.2.2.2.1 d m2 h2).1))).2)
          (hi1.2.1 d _ _ (hτI_an d _ (hi2.2.2.2.1 d m1 h1).1) (hτI_an d _ (hi2.2.2.2.1 d m2 h2).1)).2,
      fun d c w hw =>
        h4c2_opModEqOn_trans
          ((hi1.1 d _ _ (hτI_an d _ (hi2.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hw)).1)
            (h4c2_opModIsAnalytic_smul c (hτI_an d _ (hi2.2.2.2.1 d w hw).1))
            (h4c2_opModEqOn_trans
              (hτI_congr d _ _ (hi2.2.2.2.1 d _ (h4c2_opModIsAnalytic_smul c hw)).1
                (h4c2_opModIsAnalytic_smul c (hi2.2.2.2.1 d w hw).1) (hi2.2.2.1 d c w hw).1)
              (hτI_smul d c _ (hi2.2.2.2.1 d w hw).1))).2)
          (hi1.2.2.1 d c _ (hτI_an d _ (hi2.2.2.2.1 d w hw).1)).2,
      fun d w hw => (hi1.2.2.2.1 d _ (hτI_an d _ (hi2.2.2.2.1 d w hw).1)).2⟩
  have hInv_props : ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ V_s → IsOpen Vb → Vb ⊆ V_t →
      Set.MapsTo χ Vb Va → Set.MapsTo χInv Va Vb →
      let Wa : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Va ∧ pt.2 ≠ 0}
      let Wb : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ Vb ∧ pt.2 ≠ 0}
      (∀ d v, opModIsAnalytic d Wa v → opModEqOn Wa (FInv (F v)) v) ∧
      (∀ d w, opModIsAnalytic d Wb w → opModEqOn Wb (F (FInv w)) w) := by
    intro Va Vb hVao hVa hVbo hVb hmapF hmapI Wa Wb
    have hi1 := hiso1 Va hVao (hVa.trans hVs_subV1)
    have hi2 := hiso2 Vb hVbo (hVb.trans hVt_sub2)
    have hτinv := hτ0.2.2.2 Va Vb hVao (hVa.trans hVs_sub') hVbo (hVb.trans hVt_sub') hmapF hmapI
    have hFp := hF_props Va Vb hVao hVa hVbo hVb hmapF
    have hFIp := hFInv_props Va Vb hVao hVa hVbo hVb hmapI
    constructor
    · intro d v hv
      have hFv_an : opModIsAnalytic d Wb (F v) := hFp.2.2.2.1 d v hv
      have hτv_an : opModIsAnalytic d Wb (τ 0 (iso1 v)) := by
        have h1 := (hi2.2.2.2.1 d _ hFv_an).1
        -- τ 0 (iso1 v) = iso2 (F v) on Wb
        exact h4c2_opModIsAnalytic_of_local (h4c2_isOpen_opCone hVbo)
          (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩) (fun q' hq' => by
            obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
              hτ0_loc Va Vb hVao hVa hVbo hVb hmapF ![q'.1, q'.2] hq'.1
            have hs := hτ0.2.1 Va (Metric.ball ![q'.1, q'.2] r_b) rZ_s1 rTh_s1 rZ_b rTh_b
              hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
              hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ h => hmapF (hB_sub h)) hΦ_sub
            exact ⟨Metric.ball ![q'.1, q'.2] r_b, τ 0 (iso1 v), Metric.isOpen_ball, Metric.mem_ball_self hr_b,
              hs.2.2.2.1 d _ (hi1.2.2.2.1 d v hv).1, h4c2_opModEqOn_refl _ _⟩)
      have hstep1 : opModEqOn Wa (τInv 0 (iso2 (F v))) (τInv 0 (τ 0 (iso1 v))) := by
        intro k pt hpt
        obtain ⟨r_a, rZ_a, rTh_a, hr_a, hrZ_a, hrZ_a_le, hrTh_a, hrTh_a_le, hB_sub, hΦI_sub⟩ :=
          hτInv0_loc Va Vb hVao hVa hVbo hVb hmapI ![pt.1.1, pt.1.2] hpt.1
        have hs := hτ0.2.2.1 (Metric.ball ![pt.1.1, pt.1.2] r_a) Vb rZ_a rTh_a rZ' rTh'
          Metric.isOpen_ball (hB_sub.trans (hVa.trans hVs_sub')) hVbo (hVb.trans hVt_sub')
          hrZ_a hrZ_a_le hrTh_a hrTh_a_le hrZ' le_rfl hrTh' le_rfl (fun _ h => hmapI (hB_sub h)) hΦI_sub
        exact hs.1 d _ _ (hi2.2.2.2.1 d _ hFv_an).1 hτv_an (hi2.2.2.2.2.1 d _ hτv_an).2 k pt
          ⟨Metric.mem_ball_self hr_a, hpt.2⟩
      have hτI_an : opModIsAnalytic d Wa (τInv 0 (iso2 (F v))) := by
        refine h4c2_opModIsAnalytic_of_local (h4c2_isOpen_opCone hVao)
          (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩) (fun q hq => ?_)
        obtain ⟨r_a, rZ_a, rTh_a, hr_a, hrZ_a, hrZ_a_le, hrTh_a, hrTh_a_le, hB_sub, hΦI_sub⟩ :=
          hτInv0_loc Va Vb hVao hVa hVbo hVb hmapI ![q.1, q.2] hq.1
        have hs := hτ0.2.2.1 (Metric.ball ![q.1, q.2] r_a) Vb rZ_a rTh_a rZ' rTh'
          Metric.isOpen_ball (hB_sub.trans (hVa.trans hVs_sub')) hVbo (hVb.trans hVt_sub')
          hrZ_a hrZ_a_le hrTh_a hrTh_a_le hrZ' le_rfl hrTh' le_rfl (fun _ h => hmapI (hB_sub h)) hΦI_sub
        exact ⟨Metric.ball ![q.1, q.2] r_a, τInv 0 (iso2 (F v)), Metric.isOpen_ball, Metric.mem_ball_self hr_a,
          hs.2.2.2.1 d _ (hi2.2.2.2.1 d _ hFv_an).1, h4c2_opModEqOn_refl _ _⟩
      exact h4c2_opModEqOn_trans
        ((hi1.1 d _ _ hτI_an (hi1.2.2.2.1 d v hv).1
          (h4c2_opModEqOn_trans hstep1 (hτinv.1 d _ (hi1.2.2.2.1 d v hv).1))).2)
        (hi1.2.2.2.2.1 d v hv).1
    · intro d w hw
      have hFIw_an : opModIsAnalytic d Wa (FInv w) := hFIp.2.2.2 d w hw
      have hτIw_an : opModIsAnalytic d Wa (τInv 0 (iso2 w)) := by
        refine h4c2_opModIsAnalytic_of_local (h4c2_isOpen_opCone hVao)
          (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩) (fun q hq => ?_)
        obtain ⟨r_a, rZ_a, rTh_a, hr_a, hrZ_a, hrZ_a_le, hrTh_a, hrTh_a_le, hB_sub, hΦI_sub⟩ :=
          hτInv0_loc Va Vb hVao hVa hVbo hVb hmapI ![q.1, q.2] hq.1
        have hs := hτ0.2.2.1 (Metric.ball ![q.1, q.2] r_a) Vb rZ_a rTh_a rZ' rTh'
          Metric.isOpen_ball (hB_sub.trans (hVa.trans hVs_sub')) hVbo (hVb.trans hVt_sub')
          hrZ_a hrZ_a_le hrTh_a hrTh_a_le hrZ' le_rfl hrTh' le_rfl (fun _ h => hmapI (hB_sub h)) hΦI_sub
        exact ⟨Metric.ball ![q.1, q.2] r_a, τInv 0 (iso2 w), Metric.isOpen_ball, Metric.mem_ball_self hr_a,
          hs.2.2.2.1 d _ (hi2.2.2.2.1 d w hw).1, h4c2_opModEqOn_refl _ _⟩
      have hstep1 : opModEqOn Wb (τ 0 (iso1 (FInv w))) (τ 0 (τInv 0 (iso2 w))) := by
        intro k pt hpt
        obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
          hτ0_loc Va Vb hVao hVa hVbo hVb hmapF ![pt.1.1, pt.1.2] hpt.1
        have hs := hτ0.2.1 Va (Metric.ball ![pt.1.1, pt.1.2] r_b) rZ_s1 rTh_s1 rZ_b rTh_b
          hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
          hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ h => hmapF (hB_sub h)) hΦ_sub
        exact hs.1 d _ _ (hi1.2.2.2.1 d _ hFIw_an).1 hτIw_an (hi1.2.2.2.2.1 d _ hτIw_an).2 k pt
          ⟨Metric.mem_ball_self hr_b, hpt.2⟩
      have hτ_an : opModIsAnalytic d Wb (τ 0 (iso1 (FInv w))) := by
        refine h4c2_opModIsAnalytic_of_local (h4c2_isOpen_opCone hVbo)
          (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩) (fun q' hq' => ?_)
        obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
          hτ0_loc Va Vb hVao hVa hVbo hVb hmapF ![q'.1, q'.2] hq'.1
        have hs := hτ0.2.1 Va (Metric.ball ![q'.1, q'.2] r_b) rZ_s1 rTh_s1 rZ_b rTh_b
          hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
          hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ h => hmapF (hB_sub h)) hΦ_sub
        exact ⟨Metric.ball ![q'.1, q'.2] r_b, τ 0 (iso1 (FInv w)), Metric.isOpen_ball, Metric.mem_ball_self hr_b,
          hs.2.2.2.1 d _ (hi1.2.2.2.1 d _ hFIw_an).1, h4c2_opModEqOn_refl _ _⟩
      exact h4c2_opModEqOn_trans
        ((hi2.1 d _ _ hτ_an (hi2.2.2.2.1 d w hw).1
          (h4c2_opModEqOn_trans hstep1 (hτinv.2 d _ (hi2.2.2.2.1 d w hw).1))).2)
        (hi2.2.2.2.2.1 d w hw).1
  -- Nonvanishing and analyticity of opModPrincipal 0 (F opModGen0) on V_t
  let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
  let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
  have hWs_sub : W_s ⊆ opCompModDsrcV2 O1 O2 h i j := fun pt hpt => by
    have hq' := (hVs0_props _ (hVs_sub0 hpt.1))
    have h1 := (hVt0_props _ (hVt_sub0 hpt.1.2)).2.2.2.2.2.2.1
    rw [hq'.2] at h1
    have hcon := h1.1
    have hpt1_m : (pt.1, pt.2) ∈ opCompModDsrc O1 O2 h i j := by
      have hdom := (hStd1_dom_o i).2 ((pt.1.1, pt.1.2), 1) hcon.1 |>.2 pt.2 hpt.2
      rw [mul_one] at hdom
      refine ⟨hdom, hcon.2.1, hcon.2.2.1, hcon.2.2.2.1, ?_⟩
      have hdt1 := hcon.2.2.2.2
      have hgood_dt : f1ContactToPhase (atlasCoord O2.phiY (h.f (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i)) j)
          ((h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i))⁻¹ * 1) ∈ opCompDgood O1 O2 h i j := by
        refine ⟨hdt1, ?_⟩
        have h1' := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv hcon.2.2.2.1
          (by have hh := hdt1.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero (hunit_c i _ j hcon.2.2.1 hcon.2.2.2.1).1) one_ne_zero)] at hh)
          hcon.2.1 ((hbij _ _).mp ⟨(i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i),
            h4c2_atlasSame_coord (phi := O1.phiY) hcon.2.1, hcon.2.2.1,
            h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_coord (phi := O2.phiY) hcon.2.2.2.1)
              (h4c2_atlasSame_symm hAt2 (h4c2_atlasSame_coord (phi := O2.phiY) hcon.2.2.2.1))⟩)
        have hu_ne : h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i) ≠ 0 :=
          (hunit_c i _ j hcon.2.2.1 hcon.2.2.2.1).1
        have h1eq : atlasCoord O1.phiY (h.fInv (j, atlasCoord O2.phiY (h.f (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i)) j)) i =
            atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i := h1'.2
        rw [h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hu_ne) one_ne_zero), h1eq]
        exact hcon.2.2.1
      have hsc := (hgood.2.1 _ hgood_dt pt.2 hpt.2).1
      rw [h4c2_f1ContactToPhase_smul] at hsc
      rwa [show pt.2 * ((h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i))⁻¹ * 1) =
        (h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 pt.1) i))⁻¹ * pt.2 by ring] at hsc
    have hq'_dtgt : ((χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1), pt.2) ∈ opCompModDtgt O1 O2 h i j := by
      have h2 := (hVt0_props _ (hVt_sub0 hpt.1.2)).2.2.2.2.2.1.1
      have hdom := (hStd2_dom_o j).2 _ h2.1 |>.2 pt.2 hpt.2
      rw [mul_one] at hdom
      refine ⟨hdom, h2.2.1, ?_, ?_, ?_, ?_⟩
      · have hu := (hUOp2 j).2.1 _ h2.2.2.1 pt.2 hpt.2
        rwa [h4c2_f1ContactToPhase_smul, mul_one] at hu
      · simpa [h4c2_f1PhaseToContact_contactToPhase _ hpt.2, h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]
          using h2.2.2.2.1
      · simpa [h4c2_f1PhaseToContact_contactToPhase _ hpt.2, h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]
          using h2.2.2.2.2.1
      · have hu := (hUOp1 i).2.1 _ h2.2.2.2.2.2 pt.2 hpt.2
        have hsm := hgood.2.2.2.1 _ ⟨⟨h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2⟩, by
          have hy_s := hcon.2.2.1
          have hcoord := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv h2.2.1
            (by have hh := h2.2.2.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] at hh)
            hcon.2.1 ((hbij _ _).mp (by
              have hm := (hVt0_props _ (hVt_sub0 hpt.1.2)).2.2.2.2.2.2.2
              rwa [hq'.2] at hm))
          rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero, hcoord.2]; exact hy_s⟩ pt.2 hpt.2
        rw [h4c2_f1ContactToPhase_smul, mul_one] at hsm
        rwa [← hsm] at hu
    refine ⟨hpt1_m, (χInv ![pt.1.1, pt.1.2] 0, χInv ![pt.1.1, pt.1.2] 1), hq'_dtgt, ?_⟩
    have hm := (hVt0_props _ (hVt_sub0 hpt.1.2)).2.2.2.2.2.2.2
    rw [hq'.2] at hm; exact hm
  have hWt_sub : W_t ⊆ opCompModDtgtV2 O1 O2 h i j := fun pt hpt => by
    have h1 := (hVt0_props _ (hVt_sub0 hpt.1)).2.2.2.2.2.1
    have h2 := (hVt0_props _ (hVt_sub0 hpt.1)).2.2.2.2.2.2.1
    have hm := (hVt0_props _ (hVt_sub0 hpt.1)).2.2.2.2.2.2.2
    have hdom2 := (hStd2_dom_o j).2 _ h1.1.1 |>.2 pt.2 hpt.2
    rw [mul_one] at hdom2
    have hdom1 := (hStd1_dom_o i).2 _ h2.1.1 |>.2 pt.2 hpt.2
    rw [mul_one] at hdom1
    have hdtgt_pt : pt ∈ opCompModDtgt O1 O2 h i j := by
      refine ⟨hdom2, h1.1.2.1, ?_, ?_, ?_, ?_⟩
      · have hu := (hUOp2 j).2.1 _ h1.1.2.2.1 pt.2 hpt.2
        rwa [h4c2_f1ContactToPhase_smul, mul_one] at hu
      · simpa [h4c2_f1PhaseToContact_contactToPhase _ hpt.2, h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]
          using h1.1.2.2.2.1
      · simpa [h4c2_f1PhaseToContact_contactToPhase _ hpt.2, h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero]
          using h1.1.2.2.2.2.1
      · have hu := (hUOp1 i).2.1 _ h1.1.2.2.2.2.2 pt.2 hpt.2
        have hsm := hgood.2.2.2.1 _ ⟨⟨h1.1.2.2.1, h1.1.2.2.2.1, h1.1.2.2.2.2.1, h1.1.2.2.2.2.2⟩, by
          have hcoord := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv h1.1.2.1
            (by have hh := h1.1.2.2.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero] at hh)
            h2.1.2.1 ((hbij _ _).mp hm)
          rw [h4c2_f1PhaseToContact_contactToPhase _ one_ne_zero, hcoord.2]; exact h2.1.2.2.1⟩ pt.2 hpt.2
        rw [h4c2_f1ContactToPhase_smul, mul_one] at hsm
        rwa [← hsm] at hu
    refine ⟨hdtgt_pt, (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1),
      ⟨hdom1, h2.1.2.1, h2.1.2.2.1, h2.1.2.2.2.1, ?_⟩, hm⟩
    have hdt1 := h2.1.2.2.2.2
    have hu_ne : h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1)) i) ≠ 0 :=
      (hunit_c i _ j h2.1.2.2.1 h2.1.2.2.2.1).1
    have hgood_dt : f1ContactToPhase (atlasCoord O2.phiY (h.f (i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1)) i)) j)
        ((h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1)) i))⁻¹ * 1) ∈ opCompDgood O1 O2 h i j := by
      refine ⟨hdt1, ?_⟩
      have h1' := h4c2_atlasMapsTo_coord hAt2 hAt1 hfInv h2.1.2.2.2.1
        (by have hh := hdt1.2.1; rwa [h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hu_ne) one_ne_zero)] at hh)
        h2.1.2.1 ((hbij _ _).mp ⟨(i, atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1)) i),
          h4c2_atlasSame_coord (phi := O1.phiY) h2.1.2.1, h2.1.2.2.1,
          h4c2_atlasSame_trans hAt2 (h4c2_atlasSame_coord (phi := O2.phiY) h2.1.2.2.2.1)
            (h4c2_atlasSame_symm hAt2 (h4c2_atlasSame_coord (phi := O2.phiY) h2.1.2.2.2.1))⟩)
      rw [h4c2_f1PhaseToContact_contactToPhase _ (mul_ne_zero (inv_ne_zero hu_ne) one_ne_zero), h1'.2]
      exact h2.1.2.2.1
    have hsc := (hgood.2.1 _ hgood_dt pt.2 hpt.2).1
    rw [h4c2_f1ContactToPhase_smul] at hsc
    rwa [show pt.2 * ((h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1)) i))⁻¹ * 1) =
      (h.unit i j (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1)) i))⁻¹ * pt.2 by ring] at hsc
  have hτ_on : ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ V_s → IsOpen Vb → Vb ⊆ V_t →
      Set.MapsTo χ Vb Va →
      let Wa := h1SymbolCone Va
      let Wb := h1SymbolCone Vb
      (∀ d v, opModIsAnalytic d Wa v → opModIsAnalytic d Wb (τ 0 v)) ∧
      (∀ d v w, opModIsAnalytic d Wa v → opModIsAnalytic d Wa w →
        opModEqOn Wa v w → opModEqOn Wb (τ 0 v) (τ 0 w)) := by
    intro Va Vb hVao hVa hVbo hVb hmap Wa Wb
    have hτ_an : ∀ d v, opModIsAnalytic d Wa v → opModIsAnalytic d Wb (τ 0 v) := fun d v hv => by
      refine h4c2_opModIsAnalytic_of_local (h4c2_isOpen_opCone hVbo)
        (fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩) (fun q' hq' => ?_)
      obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
        hτ0_loc Va Vb hVao hVa hVbo hVb hmap ![q'.1, q'.2] hq'.1
      have hs := hτ0.2.1 Va (Metric.ball ![q'.1, q'.2] r_b) rZ_s1 rTh_s1 rZ_b rTh_b
        hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
        hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ h => hmap (hB_sub h)) hΦ_sub
      exact ⟨Metric.ball ![q'.1, q'.2] r_b, τ 0 v, Metric.isOpen_ball, Metric.mem_ball_self hr_b,
        hs.2.2.2.1 d v hv, h4c2_opModEqOn_refl _ _⟩
    have hτ_congr : ∀ d m1 m2, opModIsAnalytic d Wa m1 → opModIsAnalytic d Wa m2 →
        opModEqOn Wa m1 m2 → opModEqOn Wb (τ 0 m1) (τ 0 m2) := fun d m1 m2 h1 h2 heq k pt hpt => by
      obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
        hτ0_loc Va Vb hVao hVa hVbo hVb hmap ![pt.1.1, pt.1.2] hpt.1
      have hs := hτ0.2.1 Va (Metric.ball ![pt.1.1, pt.1.2] r_b) rZ_s1 rTh_s1 rZ_b rTh_b
        hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
        hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ h => hmap (hB_sub h)) hΦ_sub
      exact hs.1 d m1 m2 h1 h2 heq k pt ⟨Metric.mem_ball_self hr_b, hpt.2⟩
    exact ⟨hτ_an, hτ_congr⟩
  have hτ_local := hτ_on V_s V_t hVso Subset.rfl Metric.isOpen_ball Subset.rfl hχ_Vt_Vs
  have hi1 := hiso1 V_s hVso hVs_subV1
  have hi2 := hiso2 V_t Metric.isOpen_ball hVt_sub2
  have hGen : opModIsAnalytic 0 W_s opModGen0 :=
    h4c2_opModGen0_analytic (h4c2_isOpen_opCone hVso)
      fun pt hpt => ⟨hpt.2, fun c hc => ⟨hpt.1, mul_ne_zero hc hpt.2⟩⟩
  let e₁ := iso1Inv opModGen0
  have heAn : opModIsAnalytic 0 W_s e₁ := (hi1.2.2.2.1 0 _ hGen).2
  have heEq : opModEqOn W_s (iso1 e₁) opModGen0 := (hi1.2.2.2.2.1 0 _ hGen).2
  have hieAn := (hi1.2.2.2.1 0 _ heAn).1
  have hτeAn := hτ_local.1 0 _ hieAn
  have hτeEq := hτ_local.2 0 _ _ hieAn hGen heEq
  have hFeEq : opModEqOn W_t (iso2 (F e₁)) (τ 0 opModGen0) :=
    h4c2_opModEqOn_trans (hi2.2.2.2.2.1 0 _ hτeAn).2 hτeEq
  have hFeLead : ∀ pt ∈ W_t, opModPrincipal 0 (iso2 (F e₁)) pt.1 pt.2 = J ![pt.1.1, pt.1.2] :=
    fun pt hpt => (hFeEq 0 pt hpt).trans (hτ0.1 pt ⟨hVt_sub' hpt.1, hpt.2⟩)
  have hJne (q : H3ModQ) (hq : q ∈ V_t) : J q ≠ 0 :=
    (hVt0_props q (hVt_sub0 hq)).2.2.2.1
  refine ⟨r_t, V_s, F, FInv, χ, χInv, lam, J, phi1, phi1Inv, phi2, phi2Inv, Φ_comp,
    iso1, iso1Inv, iso2, iso2Inv, τ 0, τInv 0, hr_t, hVso, hVsc, hWs_sub, hWt_sub,
    hχ_an.mono hVt_sub0, hχInv_an.mono hVs_sub0,
    fun q hq => ⟨hχ_Vt_Vs q hq, (hVt0_props q (hVt_sub0 hq)).2.1, (hVt0_props q (hVt_sub0 hq)).2.2.2.2.2.2.2⟩,
    fun q hq => ⟨hq.2, (hVs0_props q (hVs_sub0 hq)).2⟩,
    hVs_eq_img, rfl, rfl, rfl, hJ_an.mono hVt_sub0,
    (fun q hq => let hq₀ := hVt0_props q (hVt_sub0 hq)
      ⟨hq₀.2.2.1, hq₀.2.2.2.1, hq₀.2.2.2.2.1⟩),
    ?_,
    (fun V ho hsub d v hv => ((hiso1 V ho (hsub.trans hVs_subV1)).2.2.2.1 d v hv).1),
    (fun V ho hsub d v hv => ((hiso2 V ho (hsub.trans hVt_sub2)).2.2.2.1 d v hv).1),
    ⟨heAn, heEq, hFeEq, hFeLead, ?_⟩, hF_props, hFInv_props, hInv_props, ?_, ?_⟩
  · intro q hq t ht p_t p_s
    have hpt0 : p_t ∈ h3Tube V_t0 rZ_t0 rTh_t0 := by
      refine ⟨ht, ?_, by simp [p_t, hrZ_t0], by simp [p_t, hrTh_t0], by simp [p_t, hrTh_t0]⟩
      change ![q 0, q 1] ∈ V_t0
      rw [h4c2_vec2_eta]
      exact hVt_sub0 hq
    have hφ : Φ_comp p_t = p_s := hΦc_lam q (hVt_sub0 hq) t ht
    have hImg := hUsl_sub (hop_ts (hphi2_tl hpt0))
    have hPhase : opCompPhaseMap O1 h i j (phi2 p_t) = phi1 p_s := by
      rw [← hφ]
      exact (hphi1_r _ hImg).symm
    have hl : lam q * t ≠ 0 := mul_ne_zero (hVt0_props q (hVt_sub0 hq)).2.2.1 ht
    have hps1 : p_s ∈ h3Tube V1 rZ1 rTh1 := by
      refine ⟨hl, ?_, by simp [p_s, hrZ1], by simp [p_s, hrTh1], by simp [p_s, hrTh1]⟩
      change ![χ q 0, χ q 1] ∈ V1
      rw [h4c2_vec2_eta]
      exact hVs_subV1 (hχ_Vt_Vs q hq)
    have hpt2 : p_t ∈ h3Tube V2 rZ2 rTh2 := by
      refine ⟨ht, ?_, by simp [p_t, hrZ2], by simp [p_t, hrTh2], by simp [p_t, hrTh2]⟩
      change ![q 0, q 1] ∈ V2
      rw [h4c2_vec2_eta]
      exact hVt_sub2 hq
    refine ⟨hφ, hPhase, ?_, ?_⟩
    · exact hphi1_lam p_s ⟨hps1, rfl, rfl, rfl, hl⟩
    · exact hphi2_lam p_t ⟨hpt2, rfl, rfl, rfl, ht⟩
  · intro Va Vb hVao hVa hVbo hVb hmap v hv pt hpt
    let Wa := h1SymbolCone Va
    have hi1 := hiso1 Va hVao (hVa.trans hVs_subV1)
    have hi2 := hiso2 Vb hVbo (hVb.trans hVt_sub2)
    have hτ_loc := hτ_on Va Vb hVao hVa hVbo hVb hmap
    have hFOn := hF_props Va Vb hVao hVa hVbo hVb hmap
    have hGen : opModIsAnalytic 0 Wa opModGen0 :=
      h4c2_opModGen0_analytic (h4c2_isOpen_opCone hVao)
        (fun z hz => ⟨hz.2, fun c hc => ⟨hz.1, mul_ne_zero hc hz.2⟩⟩)
    let q : H3ModQ := ![pt.1.1, pt.1.2]
    let q_s := χ q
    let m₁ := opModPrincipal 0 (iso1 v) (q_s 0, q_s 1) (lam q * pt.2)
    have hq : q ∈ V_t := hVb hpt.1
    have hqs : q_s ∈ Va := hmap hpt.1
    let u := iso1 v
    have hu : opModIsAnalytic 0 Wa u := (hi1.2.2.2.1 0 v hv).1
    let U_s := h3Tube Va rZ_s1 rTh_s1
    have hUso : IsOpen U_s := h4c2_isOpen_h3Tube hVao rZ_s1 rTh_s1
    have hUsc : f1IsConic U_s := h4c2_isConic_h3Tube Va rZ_s1 rTh_s1
    have hWs_h3 : opModToH3Set Wa = g1ConeDom Va := by
      ext ⟨w, t⟩
      simp [opModToH3Set, Wa, h1SymbolCone, g1ConeDom, h4c2_vec2_eta]
    let form := opModToH3Form 0 u
    have hform : g1ModIsAnalytic 0 (g1ConeDom Va) form := by
      rw [← hWs_h3]
      exact hu.2
    let P := g1FormToSym 0 form
    have hdiv := hG1.2.2.1 Va rZ_s1 rTh_s1 0 f1ZOne hVao hrZ_s1 hrTh_s1
      (h4c2_f1ZOne_analytic hUso hUsc)
    have hP : f1ZIsAnalytic 0 U_s P := (hdiv.2.2.2.2.2.2.1 form hform).1
    have hPga := (hdiv.2.2.2.2.2.2.1 form hform).2
    have hAct : opModEqOn Wa (opStdModAct 0 0 P opModGen0) u := by
      intro k x hx
      by_cases hk : k ≤ 0
      · have hxG : ((![x.1.1, x.1.2] : G1Q), x.2) ∈ g1ConeDom Va := ⟨hx.1, hx.2⟩
        have hgen : opModToH3Form 0 opModGen0 = g1ModGen := by
          funext r w t
          by_cases hr : r = 0
          · subst hr; simp [opModToH3Form, opModGen0, g1ModGen]
          · simp [opModToH3Form, opModGen0, g1ModGen, hr]
        simp only [opStdModAct, opModOfH3Form, zero_add, hk, ↓reduceIte,
          h4c2_h3Act_eq_g1Act, hgen]
        rw [hPga (0 - k).toNat ((![x.1.1, x.1.2] : G1Q), x.2) hxG]
        have hidx : (0 : ℤ) - ((0 - k).toNat : ℤ) = k := by omega
        change u ((0 : ℤ) - ((0 - k).toNat : ℤ)) x.1 x.2 = u k x.1 x.2
        rw [hidx]
      · simp only [opStdModAct, opModOfH3Form, zero_add, hk, ↓reduceIte]
        exact (hu.1 k (by omega) x hx).symm
    have hsModel := hH4b2.1.2.2 Va rZ_s1 rTh_s1 Wa 0 0 P opModGen0
      hVao hrZ_s1 hrTh_s1 (h4c2_isOpen_opCone hVao) (fun _ hx => ⟨hx.2, hx.1⟩) hP hGen
    have hsRep := h4c2_opModEqOn_trans hsModel hAct
    have hsAn := h4c2_opModIsAnalytic_congr hu (h4c2_opModEqOn_symm hsRep)
    obtain ⟨r_b, rZ_b, rTh_b, hr_b, hrZ_b, hrZ_b_le, hrTh_b, hrTh_b_le, hB_sub, hΦ_sub⟩ :=
      hτ0_loc Va Vb hVao hVa hVbo hVb hmap q hpt.1
    let B := Metric.ball q r_b
    let W_b : Set ((ℂ × ℂ) × ℂ) := {x | (![x.1.1, x.1.2] : H3ModQ) ∈ B ∧ x.2 ≠ 0}
    let U_b := h3Tube B rZ_b rTh_b
    have hptb : pt ∈ W_b := ⟨Metric.mem_ball_self hr_b, hpt.2⟩
    have hUbo : IsOpen U_b := h4c2_isOpen_h3Tube Metric.isOpen_ball rZ_b rTh_b
    have hUbc : f1IsConic U_b := h4c2_isConic_h3Tube B rZ_b rTh_b
    have hUsSub : U_s ⊆ h3Tube V_s1 rZ_s1 rTh_s1 :=
      fun _ hx => ⟨hx.1, hVs_sub1 (hVa hx.2.1), hx.2.2⟩
    have hUbSub : U_b ⊆ h3Tube V_t1 rZ_t1 rTh_t1 := fun _ hx =>
      ⟨hx.1, hVt'_sub (hVt_sub' (hVb (hB_sub hx.2.1))),
        hx.2.2.1.trans_le (hrZ_b_le.trans hrZ'_le),
        hx.2.2.2.1.trans_le (hrTh_b_le.trans hrTh'_le), hx.2.2.2.2.trans_le (hrTh_b_le.trans hrTh'_le)⟩
    have hψP := (hψ_comp_sl U_s U_b hUso hUsc hUsSub hUbo hUbc hUbSub hΦ_sub).2.2.2.2.1 0 P hP
    have hτsemi := hτ0.2.1 Va B rZ_s1 rTh_s1 rZ_b rTh_b
      hVao (hVa.trans hVs_sub') Metric.isOpen_ball (hB_sub.trans (hVb.trans hVt_sub'))
      hrZ_s1 le_rfl hrTh_s1 le_rfl hrZ_b hrZ_b_le hrTh_b hrTh_b_le (fun _ hx => hmap (hB_sub hx)) hΦ_sub
    have htGenAn : opModIsAnalytic 0 W_b (τ 0 opModGen0) := hτsemi.2.2.2.1 0 _ hGen
    have htModel := hH4b2.1.2.2 B rZ_b rTh_b W_b 0 0 (ψ_comp P) (τ 0 opModGen0)
      Metric.isOpen_ball hrZ_b hrTh_b (h4c2_isOpen_opCone Metric.isOpen_ball)
      (fun _ hx => ⟨hx.2, hx.1⟩) hψP.1 htGenAn
    have hsPoint : ((q_s 0, q_s 1), lam q * pt.2) ∈ Wa := by
      refine ⟨?_, mul_ne_zero (hVt0_props q (hVt_sub0 hq)).2.2.1 hpt.2⟩
      change ![q_s 0, q_s 1] ∈ Va
      rwa [h4c2_vec2_eta]
    let p_t : F1PhasePt := (![0, q 0, q 1], ![(1 : ℂ), 0, 0])
    let p_s : F1PhasePt := (![0, q_s 0, q_s 1], ![(1 : ℂ), 0, 0])
    have htAx : p_t ∈ U_b := by
      refine ⟨one_ne_zero, ?_, by simp [p_t, hrZ_b], by simp [p_t, hrTh_b], by simp [p_t, hrTh_b]⟩
      change ![q 0, q 1] ∈ B
      rw [h4c2_vec2_eta]
      exact Metric.mem_ball_self hr_b
    have hsAx : p_s ∈ U_s := by
      refine ⟨one_ne_zero, ?_, by simp [p_s, hrZ_s1], by simp [p_s, hrTh_s1], by simp [p_s, hrTh_s1]⟩
      change ![q_s 0, q_s 1] ∈ Va
      rwa [h4c2_vec2_eta]
    have hPhi : Φ_comp p_t = (p_s.1, lam q • p_s.2) := by
      rw [show Φ_comp p_t = (![0, q_s 0, q_s 1], ![lam q * 1, 0, 0]) from
        hΦc_lam q (hVt_sub0 hq) 1 one_ne_zero]
      congr 1
      funext j
      fin_cases j <;> simp [p_s, Pi.smul_apply, smul_eq_mul]
    have hsym : f1Principal 0 (ψ_comp P) p_t = f1Principal 0 P p_s := by
      rw [hψP.2 p_t htAx]
      change f1Principal 0 P (Φ_comp p_t) = f1Principal 0 P p_s
      rw [hPhi]
      simpa only [f1Principal, f1Piece, f1ToDrop, Nat.cast_zero, sub_zero, zpow_zero, one_mul] using (hP.2.2.2.1 0).2 p_s hsAx (lam q)
        (hVt0_props q (hVt_sub0 hq)).2.2.1
    have hm₁ : f1Principal 0 P p_s = m₁ := by
      have he := hAct 0 _ hsPoint
      change opModPrincipal 0 (opStdModAct 0 0 P opModGen0)
        (q_s 0, q_s 1) (lam q * pt.2) = m₁ at he
      rw [h4c2_std_drop] at he
      simpa [opModPrincipal, opModGen0, p_s] using he
    have hFvAn := hFOn.2.2.2.1 0 v hv
    have hvLead : opModPrincipal 0 (iso2 (F v)) pt.1 pt.2 = m₁ * J q := by
      calc
        _ = opModPrincipal 0 (τ 0 u) pt.1 pt.2 :=
          (hi2.2.2.2.2.1 0 _ (hτ_loc.1 0 u hu)).2 0 pt hpt
        _ = opModPrincipal 0 (τ 0 (h4GermStdModAct P opModGen0)) pt.1 pt.2 :=
          (hτsemi.1 0 _ _ hsAn hu hsRep 0 pt hptb).symm
        _ = opModPrincipal 0 (h4GermStdModAct (ψ_comp P) (τ 0 opModGen0)) pt.1 pt.2 :=
          hτsemi.2.2.2.2 0 0 P opModGen0 hP hGen 0 pt hptb
        _ = opModPrincipal 0 (opStdModAct 0 0 (ψ_comp P) (τ 0 opModGen0)) pt.1 pt.2 :=
          htModel 0 pt hptb
        _ = _ := by
          rw [h4c2_std_drop, ← show p_t = (![0, pt.1.1, pt.1.2], ![(1 : ℂ), 0, 0]) from rfl,
            hsym, hm₁, hτ0.1 pt ⟨hVt_sub' (hVb hpt.1), hpt.2⟩]
    change _ = m₁ * J q ∧ _
    refine ⟨hvLead, ?_⟩
    intro m₂ hMarked₁ hm₂
    dsimp
    have hDen := mul_ne_zero hMarked₁ (hJne q hq)
    refine ⟨div_ne_zero hm₂ hDen, ?_⟩
    calc
      _ = (m₂ / (m₁ * J q)) * opModPrincipal 0 (iso2 (F v)) pt.1 pt.2 :=
        (hi2.2.2.1 0 _ _ hFvAn).1 0 pt hpt
      _ = m₂ := by rw [hvLead, div_mul_cancel₀ _ hDen]

  · exact retained_make_straightening q0 hVs_subV1 hStd1' hV1o hV1pc hq0V1 hrZ1 hrTh1 hV1_dom
      hU1o hU1c hU1_sub hLift1 hphi1_an hphi1Inv_an hphi1_maps hphi1Inv_maps hphi1_l hphi1_r
      hphi1_hom hphi1Inv_hom hphi1_1f hphi1_lam hst1_sl hst1Inv_sl hst1_inv_l hst1_inv_r hiso1
  · exact retained_make_straightening q0' hVt_sub2 hStd2' hV2o hV2pc hq0'V2 hrZ2 hrTh2 hV2_dom
      hU2o hU2c hU2_sub hLift2 hphi2_an hphi2Inv_an hphi2_maps hphi2Inv_maps hphi2_l hphi2_r
      hphi2_hom hphi2Inv_hom hphi2_1f hphi2_lam hst2_sl hst2Inv_sl hst2_inv_l hst2_inv_r hiso2

theorem S_h_4c2b_retained_physical_straightening_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hG1 : T_g_1_local_model_v1)
    (hH4a : T_h_4a_closed_star_and_contracts_v1)
    (hH4b2 : T_h_4b2_intertwiner_and_witnesses_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hC2b1 : T_h_4c2b1_faithfulness_and_biholo_v1) : T_h_4c2b_retained_physical_straightening_v1 :=
  h4c2_local_semi_intertwiner hF1 hG1 hH4a hH4b2 hC2a hC2b1

end ProjectiveTwistorEinsteinGerms.Cards

end
