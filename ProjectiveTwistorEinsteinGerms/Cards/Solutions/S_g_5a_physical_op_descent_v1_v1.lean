module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_analytic_transport_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_analytic_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_record_flow_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5a_physical_op_descent_v1
import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHorizontalQRecursion
import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureRecordAction
import ProjectiveTwistorEinsteinGerms.Curvature.OriginalCurvatureEpsilonBridge
import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordOriginalField
import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedAnalyticRecordSpace
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of Appendix G.5 (Part A): Physical Amplitude Family, Initialized Analytic Operator Lifts,
and Both-Associator Overlap Descent (`S_g_5a_physical_op_descent_v1_v1`)

Proves `T_g_5a_physical_op_descent_v1` from `T_f_1_local_model_and_finite_descent_v1`,
`T_f_4_analytic_transport_and_unit_v1`, `T_f_8_relative_normalized_inner_v1`,
`T_f_6_analytic_descent_v1`, and `T_8_3_record_flow_readout_v1` (exact `public import` order
matching binder order; Stage 1).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-! ### Part 0: Shared Basic Helpers for `F1ZSym` and Partial Derivatives -/

private theorem g5a_f1ZIsAnalytic_of_eqOn {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hEq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  refine ⟨fun d hd q hq => (hEq d q hq).symm.trans (hP.1 d hd q hq),
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
        (Filter.eventually_of_mem (hP.2.1.mem_nhds hq) fun z hz => hEq (m - r) z hz),
      fun q hq c hc => ?_⟩
    change Q (m - r) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * Q (m - r) q.1 q.2
    rw [← hEq (m - r) (q.1, c • q.2) (hP.2.2.1 q hq c hc), ← hEq (m - r) q hq]
    exact (hP.2.2.2.1 r).2 q hq c hc
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    exact ⟨M, A, hM, hA, fun r q hq => by
      change ‖Q (m - r) q.1 q.2‖ ≤ _
      rw [← hEq (m - r) q (hKU hq)]
      exact hG r q hq⟩

private theorem g5a_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hVU : V ⊆ U)
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private theorem g5a_f1ZIsAnalytic_zero (m : ℤ) {U : Set F1PhasePt}
    (hOU : IsOpen U) (hCU : f1IsConic U) : f1ZIsAnalytic m U f1ZZero :=
  ⟨fun _ _ _ _ => rfl, hOU, hCU,
   fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [f1Piece, f1ToDrop, f1ZZero]⟩,
   fun _ _ _ => ⟨0, 1, le_refl _, zero_lt_one, fun _ _ _ => by simp [f1ToDrop, f1ZZero]⟩⟩

private theorem g5a_f1ZIsAnalytic_one {U : Set F1PhasePt}
    (hOU : IsOpen U) (hCU : f1IsConic U) : f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by
      have hnd : ¬ d ≤ 0 := by omega
      simp [f1ZOne, f1OfDrop, hnd],
    hOU, hCU, fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · cases r with
    | zero =>
      refine ⟨?_, fun q _ c _ => by
        simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]⟩
      have hEq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
        funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      rw [hEq]; exact analyticOnNhd_const
    | succ r =>
      have hEq : f1Piece (f1ToDrop 0 f1ZOne) (r + 1) = fun _ => (0 : ℂ) := by
        funext q
        simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      rw [hEq]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · cases r with
    | zero =>
      simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    | succ r =>
      have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have htn : (0 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
      simp only [f1ToDrop, f1ZOne, f1OfDrop, hle, ↓reduceIte, htn, f1DropOne,
        Nat.succ_ne_zero, norm_zero]
      positivity

private theorem g5a_f1DropOne_analytic {U : Set F1PhasePt}
    (hOU : IsOpen U) (hCU : f1IsConic U) : f1DropIsAnalytic 0 U f1DropOne := by
  have hto : f1ToDrop 0 f1ZOne = f1DropOne := by
    funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
  rw [← hto]
  exact (g5a_f1ZIsAnalytic_one hOU hCU).2

private theorem g5a_f1ZIsAnalytic_coordY (a : Fin 3) {U : Set F1PhasePt}
    (hOU : IsOpen U) (hCU : f1IsConic U) : f1ZIsAnalytic 0 U (f1ZCoordY a) := by
  refine ⟨fun d hd q _ => by
      have hnd : ¬ d ≤ 0 := by omega
      simp [f1ZCoordY, f1OfDrop, hnd],
    hOU, hCU, fun r => ?_, fun K hK _ => ?_⟩
  · cases r with
    | zero =>
      have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY a)) 0 = fun q => q.1 a := by
        funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hEq]
      refine ⟨fun q _ => ((ContinuousLinearMap.proj a).comp
          (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q,
        fun q _ c _ => by simp⟩
    | succ r =>
      have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY a)) (r + 1) = fun _ => (0 : ℂ) := by
        funext q
        simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [hEq]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : F1PhasePt)
    refine ⟨max 0 M, 1, le_max_left _ _, zero_lt_one, fun r q hq => ?_⟩
    cases r with
    | zero =>
      have h1 : ‖q.1 a‖ ≤ ‖q‖ :=
        (norm_le_pi_norm q.1 a).trans (le_max_left _ _)
      have h2 : ‖q‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM hq
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using h1.trans (h2.trans (le_max_right 0 M))
    | succ r =>
      have hle : (0 : ℤ) - ((r + 1 : ℕ) : ℤ) ≤ 0 := by omega
      have htn : (0 - ((0 : ℤ) - ((r + 1 : ℕ) : ℤ))).toNat = r + 1 := by omega
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, hle, ↓reduceIte, htn, f1DropQ0,
        Nat.succ_ne_zero, norm_zero]
      positivity

private theorem g5a_f1ZIsAnalytic_shift {m m' : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hle : m ≤ m') (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m' U P := by
  set k : ℕ := (m' - m).toNat
  have hk : m' - (k : ℤ) = m := by omega
  refine ⟨fun d hd q hq => hP.1 d (by omega) q hq, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      have hEq : Set.EqOn (f1Piece (f1ToDrop m' P) r) (fun _ => (0 : ℂ)) U :=
        fun q hq => hP.1 (m' - r) hgt q hq
      exact ⟨fun q hq => (analyticAt_const (v := (0 : ℂ))).congr
          (Filter.eventually_of_mem (hP.2.1.mem_nhds hq) fun z hz => (hEq hz).symm),
        fun q hq c hc => by rw [hEq (hP.2.2.1 q hq c hc), hEq hq, mul_zero]⟩
    · have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      have hEq : f1Piece (f1ToDrop m' P) r = f1Piece (f1ToDrop m P) (r - k) := by
        funext q; simp only [f1Piece, f1ToDrop, hsub]
      rw [hEq, hsub]
      exact hP.2.2.2.1 (r - k)
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M, max 1 A, hM, lt_of_lt_of_le zero_lt_one (le_max_left 1 A), fun r q hq => ?_⟩
    by_cases hr : r < k
    · have hgt : m < m' - (r : ℤ) := by omega
      change ‖P (m' - r) q.1 q.2‖ ≤ _
      rw [hP.1 (m' - r) hgt q (hKU hq), norm_zero]
      positivity
    · have hsub : m' - (r : ℤ) = m - ((r - k : ℕ) : ℤ) := by omega
      change ‖P (m' - r) q.1 q.2‖ ≤ _
      rw [hsub]
      calc ‖P (m - ((r - k : ℕ) : ℤ)) q.1 q.2‖
          ≤ M * A ^ (r - k) * ((r - k).factorial : ℝ) := hG (r - k) q hq
        _ ≤ M * (max 1 A) ^ r * (r.factorial : ℝ) := by
            have h1 : A ^ (r - k) ≤ (max 1 A) ^ (r - k) :=
              pow_le_pow_left₀ hA.le (le_max_right 1 A) _
            have h2 : (max 1 A) ^ (r - k) ≤ (max 1 A) ^ r :=
              pow_le_pow_right₀ (le_max_left 1 A) (Nat.sub_le r k)
            have h3 : ((r - k).factorial : ℝ) ≤ (r.factorial : ℝ) := by
              exact_mod_cast Nat.factorial_le (Nat.sub_le r k)
            have h4 : M * A ^ (r - k) ≤ M * (max 1 A) ^ r :=
              mul_le_mul_of_nonneg_left (h1.trans h2) hM
            exact mul_le_mul h4 h3 (Nat.cast_nonneg _) (by positivity)

private theorem g5a_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨(hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1, fun q hq c hc => ?_⟩
    have hp := (hP.2.2.2.1 r).2 q hq c hc
    have hq' := (hQ.2.2.2.1 r).2 q hq c hc
    change P (m - r) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * P (m - r) q.1 q.2 at hp
    change Q (m - r) q.1 (c • q.2) = c ^ (m - (r : ℤ)) * Q (m - r) q.1 q.2 at hq'
    change P (m - r) q.1 (c • q.2) + Q (m - r) q.1 (c • q.2) =
      c ^ (m - (r : ℤ)) * (P (m - r) q.1 q.2 + Q (m - r) q.1 q.2)
    rw [hp, hq', mul_add]
  · obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2.2.2.2 K hK hKU
    obtain ⟨MQ, AQ, hMQ, hAQ, hGQ⟩ := hQ.2.2.2.2 K hK hKU
    refine ⟨MP + MQ, max AP AQ, add_nonneg hMP hMQ, lt_of_lt_of_le hAP (le_max_left _ _),
      fun r q hq => ?_⟩
    change ‖P (m - r) q.1 q.2 + Q (m - r) q.1 q.2‖ ≤ _
    calc ‖P (m - r) q.1 q.2 + Q (m - r) q.1 q.2‖
        ≤ ‖P (m - r) q.1 q.2‖ + ‖Q (m - r) q.1 q.2‖ := norm_add_le _ _
      _ ≤ MP * AP ^ r * (r.factorial : ℝ) + MQ * AQ ^ r * (r.factorial : ℝ) :=
          add_le_add (hGP r q hq) (hGQ r q hq)
      _ ≤ MP * (max AP AQ) ^ r * (r.factorial : ℝ) + MQ * (max AP AQ) ^ r * (r.factorial : ℝ) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (MP + MQ) * (max AP AQ) ^ r * (r.factorial : ℝ) := by ring

private theorem g5a_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} (c : ℂ) {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · refine ⟨analyticOnNhd_const.mul (hP.2.2.2.1 r).1, fun q hq s hs => ?_⟩
    have hp := (hP.2.2.2.1 r).2 q hq s hs
    change P (m - r) q.1 (s • q.2) = s ^ (m - (r : ℤ)) * P (m - r) q.1 q.2 at hp
    change c * P (m - r) q.1 (s • q.2) = s ^ (m - (r : ℤ)) * (c * P (m - r) q.1 q.2)
    rw [hp]; ring
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r q hq => ?_⟩
    change ‖c * P (m - r) q.1 q.2‖ ≤ _
    rw [norm_mul, mul_assoc (‖c‖) M, mul_assoc (‖c‖)]
    exact mul_le_mul_of_nonneg_left (hG r q hq) (norm_nonneg c)

private theorem g5a_f1ZIsAnalytic_to_formal {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) : f1ZIsFormalAnalytic m U P :=
  ⟨hP.2.1, hP.2.2.1, hP.1, hP.2.2.2.1⟩

private theorem g5a_f1ZProd_congr {U : Set F1PhasePt} (hOU : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g U → Set.EqOn ((fun h q => fderiv ℂ h q v)^[k] f)
        ((fun h q => fderiv ℂ h q v)^[k] g) U := by
    intro v k
    induction k with
    | zero => intro f g hfg; exact hfg
    | succ k ih =>
      intro f g hfg q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev : (fun h q => fderiv ℂ h q v)^[k] f =ᶠ[𝓝 q]
          (fun h q => fderiv ℂ h q v)^[k] g :=
        Filter.eventually_of_mem (hOU.mem_nhds hq) (ih hfg)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq
  have hIterY : ∀ (α : Fin 3 → ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g U → Set.EqOn (f1IterY α f) (f1IterY α g) U := fun α _ _ hfg =>
    hDirCongr (Pi.single 2 1, 0) (α 2)
      (hDirCongr (Pi.single 1 1, 0) (α 1)
        (hDirCongr (Pi.single 0 1, 0) (α 0) hfg))
  have hIterP : ∀ (α : Fin 3 → ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g U → Set.EqOn (f1IterP α f) (f1IterP α g) U := fun α _ _ hfg =>
    hDirCongr (0, Pi.single 2 1) (α 2)
      (hDirCongr (0, Pi.single 1 1) (α 1)
        (hDirCongr (0, Pi.single 0 1) (α 0) hfg))
  intro d q hq
  unfold f1ZProd f1OfDrop
  split_ifs with hd
  · unfold f1DropProd
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    unfold f1MultiSum
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have h1 := hIterP ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop m P1) r) (g := f1Piece (f1ToDrop m P2) r)
      (fun z hz => hP (m - r) z hz) hq
    have h2 := hIterY ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop n Q1) s) (g := f1Piece (f1ToDrop n Q2) s)
      (fun z hz => hQ (n - s) z hz) hq
    dsimp only
    rw [show (q.1, q.2) = q from rfl] at *
    rw [h1, h2]
  · rfl

private theorem g5a_f1ZAdjoint_congr {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    (m : ℤ) {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZAdjoint m P1) (f1ZAdjoint m P2) := by
  have hDirCongr : ∀ (v : F1PhasePt) (k : ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g U → Set.EqOn ((fun h q => fderiv ℂ h q v)^[k] f)
        ((fun h q => fderiv ℂ h q v)^[k] g) U := by
    intro v k
    induction k with
    | zero => intro f g hfg; exact hfg
    | succ k ih =>
      intro f g hfg q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hev : (fun h q => fderiv ℂ h q v)^[k] f =ᶠ[𝓝 q]
          (fun h q => fderiv ℂ h q v)^[k] g :=
        Filter.eventually_of_mem (hOU.mem_nhds hq) (ih hfg)
      exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq
  intro d q hq
  unfold f1ZAdjoint f1OfDrop
  split_ifs with hd
  · unfold f1DropAdjoint
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold f1MultiSum
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hneg : Set.EqOn (f1NegMom (f1Piece (f1ToDrop m P1) r))
        (f1NegMom (f1Piece (f1ToDrop m P2) r)) U := fun z hz => by
      have hz' : (z.1, -z.2) ∈ U := by
        simpa [neg_one_smul] using hCU z hz (-1) (by norm_num)
      exact hP (m - r) (z.1, -z.2) hz'
    have hY := hDirCongr (Pi.single 2 1, 0) ((m - d).toNat - r - a0 - a1)
      (hDirCongr (Pi.single 1 1, 0) a1 (hDirCongr (Pi.single 0 1, 0) a0 hneg))
    have hP' := hDirCongr (0, Pi.single 2 1) ((m - d).toNat - r - a0 - a1)
      (hDirCongr (0, Pi.single 1 1) a1 (hDirCongr (0, Pi.single 0 1) a0 hY)) hq
    exact congrArg (fun z : ℂ => ((f1MultiFact ![a0, a1, (m - d).toNat - r - a0 - a1] : ℂ))⁻¹ * z) hP'
  · rfl

private theorem g5a_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have h1 := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2).2.2.1
  have htoDrop : ∀ (k : ℤ) (D : F1DropSym), f1ToDrop k (f1OfDrop k D) = D := fun k D => by
    funext r y p
    have hle : k - (r : ℤ) ≤ k := by omega
    simp [f1ToDrop, f1OfDrop, hle]
  intro d q hq
  unfold f1ZProd
  rw [htoDrop (m + n), htoDrop (n + l)]
  unfold f1OfDrop
  split_ifs with h1d h2d
  · have heq : (m + n + l - d).toNat = (m + (n + l) - d).toNat := by omega
    rw [heq]
    exact h1 (m + (n + l) - d).toNat q hq
  · omega
  · omega
  · rfl

private theorem g5a_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have htoDrop : ∀ (k : ℤ) (D : F1DropSym), f1ToDrop k (f1OfDrop k D) = D := fun k D => by
    funext r y p
    have hle : k - (r : ℤ) ≤ k := by omega
    simp [f1ToDrop, f1OfDrop, hle]
  refine ⟨fun d hd q _ => by
      have hnd : ¬ d ≤ m + n := by omega
      simp [f1ZProd, f1OfDrop, hnd], ?_⟩
  rw [f1ZProd, htoDrop]
  exact (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) f1DropOne hP.2 hQ.2
    (g5a_f1DropOne_analytic hP.2.1 hP.2.2.1)).2.2.2

private theorem g5a_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  have htoDrop : f1ToDrop 0 f1ZOne = f1DropOne := by
    funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
  have h1 := (hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2
    (g5a_f1DropOne_analytic hP.2.1 hP.2.2.1) (g5a_f1DropOne_analytic hP.2.1 hP.2.2.1)).1
  intro d q hq
  unfold f1ZProd f1OfDrop
  rw [htoDrop]
  split_ifs with hd
  · have hEq := h1 (0 + m - d).toNat q hq
    have hsub : m - ((0 + m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at hEq
    rw [hsub] at hEq
    exact hEq
  · exact (hP.1 d (by omega) q hq).symm

private theorem g5a_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  have htoDrop : f1ToDrop 0 f1ZOne = f1DropOne := by
    funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
  have h1 := (hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2
    (g5a_f1DropOne_analytic hP.2.1 hP.2.2.1) (g5a_f1DropOne_analytic hP.2.1 hP.2.2.1)).2.1
  intro d q hq
  unfold f1ZProd f1OfDrop
  rw [htoDrop]
  split_ifs with hd
  · have hEq := h1 (m + 0 - d).toNat q hq
    have hsub : m - ((m + 0 - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at hEq
    rw [hsub] at hEq
    exact hEq
  · exact (hP.1 d (by omega) q hq).symm

private theorem g5a_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have htoDrop : ∀ (k : ℤ) (D : F1DropSym), f1ToDrop k (f1OfDrop k D) = D := fun k D => by
    funext r y p
    have hle : k - (r : ℤ) ≤ k := by omega
    simp [f1ToDrop, f1OfDrop, hle]
  refine ⟨fun d hd q _ => by
      have hnd : ¬ d ≤ m := by omega
      simp [f1ZAdjoint, f1OfDrop, hnd], ?_⟩
  rw [f1ZAdjoint, htoDrop]
  exact (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2 (g5a_f1DropOne_analytic hP.2.1 hP.2.2.1)).1

private theorem g5a_f1ZAdjoint_one (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
  have htoDrop : f1ToDrop 0 f1ZOne = f1DropOne := by
    funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
  have h1 := (hF1.2.2.1 U 0 0 f1DropOne f1DropOne
    (g5a_f1DropOne_analytic hOU hCU) (g5a_f1DropOne_analytic hOU hCU)).2.1
  intro d q hq
  unfold f1ZAdjoint
  rw [htoDrop]
  unfold f1ZOne f1OfDrop
  split_ifs with hd
  · exact h1 (0 - d).toNat q hq
  · rfl

private theorem g5a_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  have htoDrop : ∀ (k : ℤ) (D : F1DropSym), f1ToDrop k (f1OfDrop k D) = D := fun k D => by
    funext r y p
    have hle : k - (r : ℤ) ≤ k := by omega
    simp [f1ToDrop, f1OfDrop, hle]
  have h1 := (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2
    (g5a_f1DropOne_analytic hP.2.1 hP.2.2.1)).2.2.1
  intro d q hq
  unfold f1ZAdjoint
  rw [htoDrop]
  unfold f1OfDrop
  split_ifs with hd
  · have hEq := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at hEq
    rw [hsub] at hEq
    exact hEq
  · exact (hP.1 d (by omega) q hq).symm

private theorem g5a_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have htoDrop : ∀ (k : ℤ) (D : F1DropSym), f1ToDrop k (f1OfDrop k D) = D := fun k D => by
    funext r y p
    have hle : k - (r : ℤ) ≤ k := by omega
    simp [f1ToDrop, f1OfDrop, hle]
  have h1 := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  intro d q hq
  unfold f1ZAdjoint f1ZProd
  rw [htoDrop (m + n), htoDrop n, htoDrop m]
  unfold f1OfDrop
  split_ifs with h1d h2d
  · have heq : (m + n - d).toNat = (n + m - d).toNat := by omega
    rw [heq]
    exact h1 (n + m - d).toNat q hq
  · omega
  · omega
  · rfl

private theorem g5a_f1ZProd_firstUnit {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1FirstUnitClass U P) (hQ : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  refine ⟨fun d hd q _ => by
      have hnd : ¬ d ≤ 0 := by omega
      simp [f1ZProd, f1OfDrop, hnd],
    fun q hq => ?_⟩
  simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
    f1Piece, f1ToDrop, hP.2 q hq, hQ.2 q hq]

private theorem g5a_f1ZAdjoint_firstUnit {U : Set F1PhasePt} (hCU : f1IsConic U) {P : F1ZSym}
    (hP : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  refine ⟨fun d hd q _ => by
      have hnd : ¬ d ≤ 0 := by omega
      simp [f1ZAdjoint, f1OfDrop, hnd],
    fun q hq => ?_⟩
  have hq' : (q.1, -q.2) ∈ U := by
    simpa [neg_one_smul] using hCU q hq (-1) (by norm_num)
  simp [f1ZAdjoint, f1OfDrop, f1DropAdjoint, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
    f1NegMom, f1Piece, f1ToDrop, hP.2 (q.1, -q.2) hq']

private theorem g5a_normUnit_mul (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {T1 T2 : F1ZSym}
    (h1 : g5IsNormalizedUnitary U T1) (h2 : g5IsNormalizedUnitary U T2) :
    g5IsNormalizedUnitary U (f1ZProd 0 0 T1 T2) := by
  have hOU := h1.1.2.1
  have hCU := h1.1.2.2.1
  have h12A := g5a_f1ZProd_analytic hF1 h1.1 h2.1
  have h1sA := g5a_f1ZAdjoint_analytic hF1 h1.1
  have h2sA := g5a_f1ZAdjoint_analytic hF1 h2.1
  refine ⟨by simpa using h12A, g5a_f1ZProd_firstUnit h1.2.1 h2.2.1, ?_, ?_⟩
  · -- (T1 T2)^* (T1 T2) = T2^* T1^* T1 T2 = 1
    have hadj := g5a_f1ZAdjoint_prod hF1 h1.1 h2.1
    intro d q hq
    calc f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 T1 T2)) (f1ZProd 0 0 T1 T2) d q.1 q.2
        = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 T2) (f1ZAdjoint 0 T1)) (f1ZProd 0 0 T1 T2) d q.1 q.2 :=
            g5a_f1ZProd_congr hOU 0 0 (by simpa using hadj) (fun _ _ _ => rfl) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 T2) (f1ZProd 0 0 (f1ZAdjoint 0 T1) (f1ZProd 0 0 T1 T2)) d q.1 q.2 := by
            simpa using g5a_f1ZProd_assoc hF1 h2sA h1sA (by simpa using h12A) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 T2) (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 T1) T1) T2) d q.1 q.2 :=
            g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
              (fun e z hz => (g5a_f1ZProd_assoc hF1 h1sA h1.1 h2.1 e z hz).symm) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 T2) (f1ZProd 0 0 f1ZOne T2) d q.1 q.2 :=
            g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
              (g5a_f1ZProd_congr hOU 0 0 h1.2.2.1 (fun _ _ _ => rfl)) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 T2) T2 d q.1 q.2 :=
            g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (g5a_f1ZProd_one_left hF1 h2.1) d q hq
      _ = f1ZOne d q.1 q.2 := h2.2.2.1 d q hq
  · -- (T1 T2) (T1 T2)^* = T1 T2 T2^* T1^* = 1
    have hadj := g5a_f1ZAdjoint_prod hF1 h1.1 h2.1
    intro d q hq
    calc f1ZProd 0 0 (f1ZProd 0 0 T1 T2) (f1ZAdjoint 0 (f1ZProd 0 0 T1 T2)) d q.1 q.2
        = f1ZProd 0 0 (f1ZProd 0 0 T1 T2) (f1ZProd 0 0 (f1ZAdjoint 0 T2) (f1ZAdjoint 0 T1)) d q.1 q.2 :=
            g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (by simpa using hadj) d q hq
      _ = f1ZProd 0 0 T1 (f1ZProd 0 0 T2 (f1ZProd 0 0 (f1ZAdjoint 0 T2) (f1ZAdjoint 0 T1))) d q.1 q.2 := by
            simpa using g5a_f1ZProd_assoc hF1 h1.1 h2.1 (by simpa using g5a_f1ZProd_analytic hF1 h2sA h1sA) d q hq
      _ = f1ZProd 0 0 T1 (f1ZProd 0 0 (f1ZProd 0 0 T2 (f1ZAdjoint 0 T2)) (f1ZAdjoint 0 T1)) d q.1 q.2 :=
            g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
              (fun e z hz => (g5a_f1ZProd_assoc hF1 h2.1 h2sA h1sA e z hz).symm) d q hq
      _ = f1ZProd 0 0 T1 (f1ZProd 0 0 f1ZOne (f1ZAdjoint 0 T1)) d q.1 q.2 :=
            g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
              (g5a_f1ZProd_congr hOU 0 0 h2.2.2.2 (fun _ _ _ => rfl)) d q hq
      _ = f1ZProd 0 0 T1 (f1ZAdjoint 0 T1) d q.1 q.2 :=
            g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (g5a_f1ZProd_one_left hF1 h1sA) d q hq
      _ = f1ZOne d q.1 q.2 := h1.2.2.2 d q hq

private theorem g5a_normUnit_adj (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {T : F1ZSym} (hT : g5IsNormalizedUnitary U T) :
    g5IsNormalizedUnitary U (f1ZAdjoint 0 T) := by
  have hOU := hT.1.2.1
  have hCU := hT.1.2.2.1
  have hinv := g5a_f1ZAdjoint_invol hF1 hT.1
  refine ⟨g5a_f1ZAdjoint_analytic hF1 hT.1, g5a_f1ZAdjoint_firstUnit hCU hT.2.1, ?_, ?_⟩
  · intro d q hq
    exact (g5a_f1ZProd_congr hOU 0 0 hinv (fun _ _ _ => rfl) d q hq).trans (hT.2.2.2 d q hq)
  · intro d q hq
    exact (g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) hinv d q hq).trans (hT.2.2.1 d q hq)

private theorem g5a_normUnit_localOpMap (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U_src U_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hφ : f1IsLocalOpMap U_src U_tgt φ E) {T : F1ZSym}
    (hT : g5IsNormalizedUnitary U_src T) :
    g5IsNormalizedUnitary U_tgt (φ T) := by
  have hφT := (hφ.2.2.2.2.1 0 T hT.1).1
  have hOUt := hφT.2.1
  have hφTs := hφ.2.2.2.2.2.2 0 T hT.1
  have h1A := g5a_f1ZIsAnalytic_one hT.1.2.1 hT.1.2.2.1
  have hTsA := g5a_f1ZAdjoint_analytic hF1 hT.1
  refine ⟨hφT, ⟨hφT.1, fun q hq => ?_⟩, ?_, ?_⟩
  · -- Principal symbol of φ T is 1 because φ T = φ (1 + (T - 1)) and φ 1 = 1, T - 1 ∈ F_{-1}
    have hTsub : f1ZIsAnalytic (-1) U_src (f1ZAdd T (f1ZSmul (-1) f1ZOne)) := by
      have hsubA := g5a_f1ZIsAnalytic_add hT.1 (g5a_f1ZIsAnalytic_smul (-1) h1A)
      refine ⟨fun d hd q' hq' => ?_, hsubA.2.1, hsubA.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
      · by_cases hd0 : d = 0
        · subst hd0; simp [f1ZAdd, f1ZSmul, f1ZOne, f1OfDrop, f1DropOne, hT.2.1.2 q' hq']
        · exact hsubA.1 d (by omega) q' hq'
      · have hEq : f1Piece (f1ToDrop (-1) (f1ZAdd T (f1ZSmul (-1) f1ZOne))) r =
            f1Piece (f1ToDrop 0 (f1ZAdd T (f1ZSmul (-1) f1ZOne))) (r + 1) := by
          funext z; simp only [f1Piece, f1ToDrop]; congr 1; omega
        rw [hEq]
        have hsr := hsubA.2.2.2.1 (r + 1)
        refine ⟨hsr.1, fun z hz c hc => ?_⟩
        have hEqDeg : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
        rw [hEqDeg]; exact hsr.2 z hz c hc
      · obtain ⟨M, A, hM, hA, hG⟩ := hsubA.2.2.2.2 K hK hKU
        refine ⟨M * A, 2 * A, mul_nonneg hM hA.le, by positivity, fun r z hz => ?_⟩
        have hsub' : (-1 : ℤ) - (r : ℤ) = (0 : ℤ) - ((r + 1 : ℕ) : ℤ) := by omega
        change ‖f1ZAdd T (f1ZSmul (-1) f1ZOne) ((-1 : ℤ) - (r : ℤ)) z.1 z.2‖ ≤ _
        rw [hsub']
        calc ‖f1ZAdd T (f1ZSmul (-1) f1ZOne) ((0 : ℤ) - ((r + 1 : ℕ) : ℤ)) z.1 z.2‖
            ≤ M * A ^ (r + 1) * ((r + 1).factorial : ℝ) := hG (r + 1) z hz
          _ = (M * A) * A ^ r * (((r : ℝ) + 1) * (r.factorial : ℝ)) := by
              rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
          _ ≤ (M * A) * (2 * A) ^ r * (r.factorial : ℝ) := by
              have h2r : ∀ k : ℕ, ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
                intro k
                induction k with
                | zero => norm_num
                | succ n ih =>
                  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
                  rw [pow_succ]; push_cast; linarith
              rw [mul_pow]
              have hnonneg : 0 ≤ M * A * A ^ r * (r.factorial : ℝ) := by positivity
              calc (M * A) * A ^ r * (((r : ℝ) + 1) * (r.factorial : ℝ))
                  = (M * A * A ^ r * (r.factorial : ℝ)) * ((r : ℝ) + 1) := by ring
                _ ≤ (M * A * A ^ r * (r.factorial : ℝ)) * (2 : ℝ) ^ r :=
                    mul_le_mul_of_nonneg_left (h2r r) hnonneg
                _ = (M * A) * ((2 : ℝ) ^ r * A ^ r) * (r.factorial : ℝ) := by ring
    have hφsub := (hφ.2.2.2.2.1 (-1) _ hTsub).1.1 0 (by omega) q hq
    have hlin := hφ.2.2.1 T (f1ZSmul (-1) f1ZOne) 0 q hq
    have hsm := hφ.2.2.2.1 (-1) f1ZOne 0 q hq
    have h1eq := hφ.2.1 0 q hq
    have h1val : f1ZOne 0 q.1 q.2 = 1 := by simp [f1ZOne, f1OfDrop, f1DropOne]
    simp only [f1ZAdd, f1ZSmul] at hlin hsm
    rw [hlin, hsm, h1eq, h1val] at hφsub
    linear_combination hφsub
  · intro d q hq
    calc f1ZProd 0 0 (f1ZAdjoint 0 (φ T)) (φ T) d q.1 q.2
        = f1ZProd 0 0 (φ (f1ZAdjoint 0 T)) (φ T) d q.1 q.2 :=
            g5a_f1ZProd_congr hOUt 0 0 (fun e z hz => (hφTs e z hz).symm) (fun _ _ _ => rfl) d q hq
      _ = φ (f1ZProd 0 0 (f1ZAdjoint 0 T) T) d q.1 q.2 :=
            (hφ.2.2.2.2.2.1 0 0 (f1ZAdjoint 0 T) T hTsA hT.1 d q hq).symm
      _ = φ f1ZOne d q.1 q.2 := hφ.1 _ _ hT.2.2.1 d q hq
      _ = f1ZOne d q.1 q.2 := hφ.2.1 d q hq
  · intro d q hq
    calc f1ZProd 0 0 (φ T) (f1ZAdjoint 0 (φ T)) d q.1 q.2
        = f1ZProd 0 0 (φ T) (φ (f1ZAdjoint 0 T)) d q.1 q.2 :=
            g5a_f1ZProd_congr hOUt 0 0 (fun _ _ _ => rfl) (fun e z hz => (hφTs e z hz).symm) d q hq
      _ = φ (f1ZProd 0 0 T (f1ZAdjoint 0 T)) d q.1 q.2 :=
            (hφ.2.2.2.2.2.1 0 0 T (f1ZAdjoint 0 T) hT.1 hTsA d q hq).symm
      _ = φ f1ZOne d q.1 q.2 := hφ.1 _ _ hT.2.2.2 d q hq
      _ = f1ZOne d q.1 q.2 := hφ.2.1 d q hq

private theorem g5a_ad_comp (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {T1 T2 P : F1ZSym}
    (h1 : g5IsNormalizedUnitary U T1) (h2 : g5IsNormalizedUnitary U T2)
    (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (g5Ad T1 m (g5Ad T2 m P)) (g5Ad (f1ZProd 0 0 T1 T2) m P) := by
  have hOU := h1.1.2.1
  have h1sA := g5a_f1ZAdjoint_analytic hF1 h1.1
  have h2sA := g5a_f1ZAdjoint_analytic hF1 h2.1
  have h2PA : f1ZIsAnalytic m U (f1ZProd 0 m T2 P) := by simpa using g5a_f1ZProd_analytic hF1 h2.1 hP
  have h12A : f1ZIsAnalytic 0 U (f1ZProd 0 0 T1 T2) := by
    simpa using g5a_f1ZProd_analytic hF1 h1.1 h2.1
  have h12PA : f1ZIsAnalytic m U (f1ZProd 0 m (f1ZProd 0 0 T1 T2) P) := by
    simpa using g5a_f1ZProd_analytic hF1 h12A hP
  have hadj := g5a_f1ZAdjoint_prod hF1 h1.1 h2.1
  intro d q hq
  unfold g5Ad
  calc f1ZProd m 0 (f1ZProd 0 m T1 (f1ZProd m 0 (f1ZProd 0 m T2 P) (f1ZAdjoint 0 T2))) (f1ZAdjoint 0 T1) d q.1 q.2
      = f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m T1 (f1ZProd 0 m T2 P)) (f1ZAdjoint 0 T2)) (f1ZAdjoint 0 T1) d q.1 q.2 :=
          g5a_f1ZProd_congr hOU m 0 (fun e z hz => by
            simpa using (g5a_f1ZProd_assoc hF1 h1.1 h2PA h2sA e z hz).symm)
            (fun _ _ _ => rfl) d q hq
    _ = f1ZProd m 0 (f1ZProd 0 m T1 (f1ZProd 0 m T2 P)) (f1ZProd 0 0 (f1ZAdjoint 0 T2) (f1ZAdjoint 0 T1)) d q.1 q.2 := by
          simpa using g5a_f1ZProd_assoc hF1 (by simpa using g5a_f1ZProd_analytic hF1 h1.1 h2PA) h2sA h1sA d q hq
    _ = f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 T1 T2) P) (f1ZAdjoint 0 (f1ZProd 0 0 T1 T2)) d q.1 q.2 :=
          g5a_f1ZProd_congr hOU m 0
            (fun e z hz => by simpa using (g5a_f1ZProd_assoc hF1 h1.1 h2.1 hP e z hz).symm)
            (fun e z hz => by simpa using (hadj e z hz).symm) d q hq

private theorem g5a_ad_eq_imp_unit_eq (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) (_hUsect : U ⊆ f1ConicSector)
    {L R : F1ZSym} (hL : g5IsNormalizedUnitary U L) (hR : g5IsNormalizedUnitary U R)
    (hAd : ∀ a : Fin 3, f1ZEqOn U (g5Ad L 0 (f1ZCoordY a)) (g5Ad R 0 (f1ZCoordY a))) :
    f1ZEqOn U L R := by
  have hRs := g5a_normUnit_adj hF1 hR
  set Q := f1ZProd 0 0 (f1ZAdjoint 0 R) L
  have hQ : g5IsNormalizedUnitary U Q := g5a_normUnit_mul hF1 hRs hL
  have hQcomm : ∀ a : Fin 3, f1ZEqOn U (f1ZComm 0 0 Q (f1ZCoordY a)) f1ZZero := by
    intro a d q hq
    have hyA := g5a_f1ZIsAnalytic_coordY a hOU hCU
    have hLya : f1ZIsAnalytic 0 U (f1ZProd 0 0 L (f1ZCoordY a)) := by
      simpa using g5a_f1ZProd_analytic hF1 hL.1 hyA
    have hRya : f1ZIsAnalytic 0 U (f1ZProd 0 0 R (f1ZCoordY a)) := by
      simpa using g5a_f1ZProd_analytic hF1 hR.1 hyA
    have hAdLya : f1ZIsAnalytic 0 U (g5Ad L 0 (f1ZCoordY a)) := by
      simpa [g5Ad] using g5a_f1ZProd_analytic hF1 hLya (g5a_f1ZAdjoint_analytic hF1 hL.1)
    have hAdRya : f1ZIsAnalytic 0 U (g5Ad R 0 (f1ZCoordY a)) := by
      simpa [g5Ad] using g5a_f1ZProd_analytic hF1 hRya hRs.1
    -- R^* (L y_a L^*) L = R^* (R y_a R^*) L  =>  Q y_a = y_a Q
    have hstep1 : f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (g5Ad L 0 (f1ZCoordY a))) L)
        (f1ZProd 0 0 Q (f1ZCoordY a)) := by
      intro e z hz
      calc f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (g5Ad L 0 (f1ZCoordY a))) L e z.1 z.2
          = f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 (g5Ad L 0 (f1ZCoordY a)) L) e z.1 z.2 := by
              simpa using g5a_f1ZProd_assoc hF1 hRs.1 hAdLya hL.1 e z hz
        _ = f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 (f1ZProd 0 0 L (f1ZCoordY a)) (f1ZProd 0 0 (f1ZAdjoint 0 L) L)) e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
                (fun e' z' hz' => by simpa [g5Ad] using g5a_f1ZProd_assoc hF1 hLya (g5a_f1ZAdjoint_analytic hF1 hL.1) hL.1 e' z' hz') e z hz
        _ = f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 (f1ZProd 0 0 L (f1ZCoordY a)) f1ZOne) e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
                (g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) hL.2.2.1) e z hz
        _ = f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 L (f1ZCoordY a)) e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (g5a_f1ZProd_one_right hF1 hLya) e z hz
        _ = f1ZProd 0 0 Q (f1ZCoordY a) e z.1 z.2 := by
              simpa [Q] using (g5a_f1ZProd_assoc hF1 hRs.1 hL.1 hyA e z hz).symm
    have hstep2 : f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (g5Ad R 0 (f1ZCoordY a))) L)
        (f1ZProd 0 0 (f1ZCoordY a) Q) := by
      intro e z hz
      calc f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (g5Ad R 0 (f1ZCoordY a))) L e z.1 z.2
          = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 R (f1ZCoordY a))) (f1ZAdjoint 0 R)) L e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0 (fun e' z' hz' => by
                simpa [g5Ad] using (g5a_f1ZProd_assoc hF1 hRs.1 hRya hRs.1 e' z' hz').symm)
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) R) (f1ZCoordY a)) (f1ZAdjoint 0 R)) L e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0
                (g5a_f1ZProd_congr hOU 0 0
                  (fun e' z' hz' => by simpa using (g5a_f1ZProd_assoc hF1 hRs.1 hR.1 hyA e' z' hz').symm)
                  (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 f1ZOne (f1ZCoordY a)) (f1ZAdjoint 0 R)) L e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0
                (g5a_f1ZProd_congr hOU 0 0
                  (g5a_f1ZProd_congr hOU 0 0 hR.2.2.1 (fun _ _ _ => rfl))
                  (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZCoordY a) (f1ZAdjoint 0 R)) L e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0
                (g5a_f1ZProd_congr hOU 0 0 (g5a_f1ZProd_one_left hF1 hyA) (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd 0 0 (f1ZCoordY a) Q e z.1 z.2 := by
              simpa [Q] using g5a_f1ZProd_assoc hF1 hyA hRs.1 hL.1 e z hz
    have hmid : f1ZEqOn U (f1ZProd 0 0 Q (f1ZCoordY a)) (f1ZProd 0 0 (f1ZCoordY a) Q) := by
      intro e z hz
      exact (hstep1 e z hz).symm.trans
        ((g5a_f1ZProd_congr hOU 0 0
          (g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (hAd a))
          (fun _ _ _ => rfl) e z hz).trans (hstep2 e z hz))
    simp only [f1ZComm, f1ZSub, f1ZZero]
    rw [hmid d q hq, sub_self]
  have hQ1 : f1ZEqOn U Q f1ZOne :=
    hF8.2.2.2.2.1.1 U Q (g5a_f1ZIsAnalytic_to_formal hQ.1) hQ.2.1 hQcomm
  intro d q hq
  calc L d q.1 q.2
      = f1ZProd 0 0 f1ZOne L d q.1 q.2 := (g5a_f1ZProd_one_left hF1 hL.1 d q hq).symm
    _ = f1ZProd 0 0 (f1ZProd 0 0 R (f1ZAdjoint 0 R)) L d q.1 q.2 :=
          g5a_f1ZProd_congr hOU 0 0 (fun e z hz => (hR.2.2.2 e z hz).symm) (fun _ _ _ => rfl) d q hq
    _ = f1ZProd 0 0 R Q d q.1 q.2 := by
          simpa [Q] using g5a_f1ZProd_assoc hF1 hR.1 hRs.1 hL.1 d q hq
    _ = f1ZProd 0 0 R f1ZOne d q.1 q.2 :=
          g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) hQ1 d q hq
    _ = R d q.1 q.2 := g5a_f1ZProd_one_right hF1 hR.1 d q hq

/-! ### Part 1a: Concrete Nonlinear Physical Amplitude Contrast `V_ε ≠ ε R_{a,A}(U)` -/

private def g5aWitnessE0 : Spinor.FreePlus ℂ 0 :=
  (Spinor.mixedRecordLinearEquiv ℂ 4 0).symm (fun k => if k = (0, 0) then 1 else 0)

private def g5aWitnessU : Spinor.FreeLists ℂ
  | 0 => (g5aWitnessE0, 0)
  | _ + 1 => (0, 0)

private theorem g5a_spinPullback_one (U : Spinor.FreeLists ℂ) :
    spinPullbackFreeLists 1 U = U := by
  funext r
  apply Prod.ext
  · simp [spinPullbackFreeLists, FiniteSpinCovariantAction.changedFrame_one]
  · simp [spinPullbackFreeLists, FiniteSpinCovariantAction.changedFrame_one]

private theorem g5a_recordAssignment_scale (eps Lam : ℂ) (U : Spinor.FreeLists ℂ)
    (v : FiniteCurvature.RecordVariable) :
    FiniteCurvature.recordAssignment (g5ScaleFreeLists eps U) (eps * Lam) v =
      eps * FiniteCurvature.recordAssignment U Lam v := by
  cases v with
  | inl _ => simp [FiniteCurvature.recordAssignment]
  | inr rk =>
    rcases rk with ⟨r, t, k⟩
    fin_cases t <;>
      simp [FiniteCurvature.recordAssignment, g5ScaleFreeLists, map_smul, smul_eq_mul]

private theorem g5a_QRecord_deg2 (h : Index) (q : FiniteCurvature.ProjectionRow 1) :
    MvPolynomial.IsHomogeneous
      (OriginalHorizontalHighestInsertion.QRecord h 1 q) 2 := by
  have hwt : MvPolynomial.IsWeightedHomogeneous
      OriginalCandidateWeightedHomogeneity.recordWeight
      (OriginalHorizontalHighestInsertion.QRecord h 1 q) 4 := by
    change MvPolynomial.IsWeightedHomogeneous
      OriginalCandidateWeightedHomogeneity.recordWeight
      (OriginalRecordHorizontal.HRecord h (FiniteCurvature.originalRecordVariable 1 q) -
        OriginalHorizontalHighestInsertion.leadingRecord h 1 q) (1 + 3)
    refine (OriginalCandidateWeightedHomogeneity.HRecord_originalRecordVariable_weight h 1 q).sub ?_
    rcases q with ⟨t, k⟩
    by_cases ht : t != 0
    · simpa only [OriginalHorizontalHighestInsertion.leadingRecord, ite_eq_left ht,
        FiniteCurvature.originalRecordVariable, OriginalCandidateWeightedHomogeneity.recordWeight] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ OriginalCandidateWeightedHomogeneity.recordWeight
          (.inr ⟨2, (t, (OriginalHorizontalHighestInsertion.insertCount h.2 k.1,
            OriginalHorizontalHighestInsertion.insertCount h.1 k.2))⟩ : FiniteCurvature.RecordVariable))
    · simpa only [OriginalHorizontalHighestInsertion.leadingRecord, ite_eq_right ht,
        FiniteCurvature.originalRecordVariable, OriginalCandidateWeightedHomogeneity.recordWeight] using
        (MvPolynomial.isWeightedHomogeneous_X ℂ OriginalCandidateWeightedHomogeneity.recordWeight
          (.inr ⟨2, (t, (OriginalHorizontalHighestInsertion.insertCount h.1 k.1,
            OriginalHorizontalHighestInsertion.insertCount h.2 k.2))⟩ : FiniteCurvature.RecordVariable))
  intro d hd
  have h4 : Finsupp.weight OriginalCandidateWeightedHomogeneity.recordWeight d = 4 := hwt hd
  have hall2 : ∀ z ∈ d.support, OriginalCandidateWeightedHomogeneity.recordWeight z = 2 := by
    intro z hz
    have hzQ : z ∈ (OriginalHorizontalHighestInsertion.QRecord h 1 q).vars :=
      (MvPolynomial.mem_vars_iff_mem_support z).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hd, hz⟩
    obtain ⟨v, rfl⟩ := OriginalHorizontalLowerPolynomial.QRecord_vars_lower h 1 q z hzQ
    rcases v with u | ⟨j, p⟩
    · rfl
    · simp [OriginalHorizontalLowerPolynomial.lowerEmbedding,
        OriginalCandidateWeightedHomogeneity.recordWeight]
  have h2d : Finsupp.weight OriginalCandidateWeightedHomogeneity.recordWeight d =
      2 * Finsupp.weight 1 d := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one]
    calc (∑ z ∈ d.support, d z * OriginalCandidateWeightedHomogeneity.recordWeight z)
        = ∑ z ∈ d.support, d z * 2 := Finset.sum_congr rfl fun z hz => by rw [hall2 z hz]
      _ = 2 * ∑ z ∈ d.support, d z := by rw [← Finset.sum_mul, mul_comm]
  omega

private theorem g5a_eval_QRecord_scale (h : Index) (q : FiniteCurvature.ProjectionRow 1)
    (eps Lam : ℂ) (U : Spinor.FreeLists ℂ) :
    FiniteCurvature.recordEvaluation (g5ScaleFreeLists eps U) (eps * Lam)
        (OriginalHorizontalHighestInsertion.QRecord h 1 q) =
      eps ^ 2 * FiniteCurvature.recordEvaluation U Lam
        (OriginalHorizontalHighestInsertion.QRecord h 1 q) := by
  have hhom := g5a_QRecord_deg2 h q
  unfold FiniteCurvature.recordEvaluation
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : Finsupp.weight 1 d = 2 := hhom (MvPolynomial.mem_support_iff.mp hd)
  have hsum2 : ∑ i ∈ d.support, d i = 2 := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] using hdeg
  have hprod : (∏ i ∈ d.support, FiniteCurvature.recordAssignment (g5ScaleFreeLists eps U) (eps * Lam) i ^ d i) =
      eps ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, FiniteCurvature.recordAssignment U Lam i ^ d i := by
    simp_rw [g5a_recordAssignment_scale, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, hsum2]; ring

private theorem g5a_exists_nonzero_QRecord1 :
    ∃ (a_idx : Index) (q : FiniteCurvature.ProjectionRow 1),
      FiniteCurvature.recordEvaluation g5aWitnessU 1
        (OriginalHorizontalHighestInsertion.QRecord a_idx 1 q) ≠ 0 := by
  -- Step 1: Compute spinPlus g5aWitnessU 1 (0, 0) (1, 1) = diag(1/6, -1/6).
  have hcomp_zero : ∀ u1 u2 u3 : SpinIndex,
      Spinor.component (Spinor.plusZeroLinearEquiv ℂ g5aWitnessE0) 0 1 u2 u3 = 0 := by
    intro _ u2 u3
    rw [Spinor.component_eq_record, Spinor.plusZero_record]
    unfold g5aWitnessE0
    rw [Spinor.mixedComponent_inverse]
    have hne : Spinor.countIndex 0 1 u2 u3 ≠ (0 : Fin 5) := by
      fin_cases u2 <;> fin_cases u3 <;> decide
    simp [hne]
  have hspin : ∀ i j : SpinIndex,
      OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1) i j =
        CurvatureEpsilonFormula.plusScalar (0, 0) (1, 1) i j := by
    intro i j
    unfold OriginalCurvatureRecordAction.spinPlus
    rw [OriginalCurvatureEpsilonBridge.alpha_original, one_mul]
    have hw : CurvatureEpsilonFormula.plusWeyl (Spinor.plusZeroLinearEquiv ℂ (g5aWitnessU 0).1)
        (0, 0) (1, 1) i j = 0 := by
      unfold CurvatureEpsilonFormula.plusWeyl
      simp only [Fin.sum_univ_two, g5aWitnessU, hcomp_zero 0 j 0, hcomp_zero 0 j 1,
        mul_zero, add_zero]
    rw [hw, zero_add]
  have hsp00 : OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1) 0 0 = (1 / 6 : ℂ) := by
    rw [hspin 0 0]
    norm_num [CurvatureEpsilonFormula.plusScalar, FixedTangent.metric, FixedTangent.epsilonLower]
  -- Step 2: Evaluate Kplus g5aWitnessU 1 0 (0, 0) (1, 1) at (0, 0): it equals 2/3 ≠ 0.
  have hK_ne : Spinor.mixedComponent ℂ 4 0 0 0
      (OriginalHorizontalQRecursion.Kplus g5aWitnessU 1 0 (0, 0) (1, 1)) ≠ 0 := by
    rw [OriginalCurvatureRecordAction.Kplus_free_record]
    change Spinor.mixedComponent ℂ 4 0 0 0
      (JetSpinProjection.plusInputAction
        (OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1))
        (OriginalCurvatureRecordAction.spinMinus g5aWitnessU 1 (0, 0) (1, 1)) 0 g5aWitnessE0) ≠ 0
    have hcan0 : HighestSpinor.canonical (r := 0) (0 : Fin 5) = fun _ => (0 : SpinIndex) := by
      funext s; rcases s with i | k
      · exact Fin.elim0 i
      · fin_cases k <;> decide
    have hrec0 : Spinor.mixedComponent ℂ 4 0 0 0
        (HighestSpinor.plusProjection
          (TwoSpinSlotAction.action
            (OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1))
            (OriginalCurvatureRecordAction.spinMinus g5aWitnessU 1 (0, 0) (1, 1))
            (HighestSpinor.ofInput g5aWitnessE0))) =
        TwoSpinSlotAction.action
          (OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1))
          (OriginalCurvatureRecordAction.spinMinus g5aWitnessU 1 (0, 0) (1, 1))
          (HighestSpinor.ofInput g5aWitnessE0)
          (HighestSpinor.canonical (0 : Fin 5)) (Spinor.canonicalSlots (0 : Fin 1)) := by
      have h1 := HighestSpinor.ofInput_plusProjection
        (TwoSpinSlotAction.action
          (OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1))
          (OriginalCurvatureRecordAction.spinMinus g5aWitnessU 1 (0, 0) (1, 1))
          (HighestSpinor.ofInput g5aWitnessE0))
      have h2 := congrFun (congrFun h1 (HighestSpinor.canonical (0 : Fin 5)))
        (Spinor.canonicalSlots (0 : Fin 1))
      have hL : HighestSpinor.ofInput
          (HighestSpinor.plusProjection
            (TwoSpinSlotAction.action
              (OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1))
              (OriginalCurvatureRecordAction.spinMinus g5aWitnessU 1 (0, 0) (1, 1))
              (HighestSpinor.ofInput g5aWitnessE0)))
          (HighestSpinor.canonical (0 : Fin 5)) (Spinor.canonicalSlots (0 : Fin 1)) =
        Spinor.mixedComponent ℂ 4 0 0 0
          (HighestSpinor.plusProjection
            (TwoSpinSlotAction.action
              (OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1))
              (OriginalCurvatureRecordAction.spinMinus g5aWitnessU 1 (0, 0) (1, 1))
              (HighestSpinor.ofInput g5aWitnessE0))) := by
        simp [HighestSpinor.ofInput, HighestSpinor.count_canonical, Spinor.onesCount_canonicalSlots]
      rw [← hL, h2]
      unfold HighestSpinor.average
      have hfix1 : ∀ σ : Equiv.Perm (HighestSpinor.Slots 0),
          HighestSpinor.canonical (r := 0) (0 : Fin 5) ∘ σ = HighestSpinor.canonical (r := 0) (0 : Fin 5) :=
        fun σ => funext fun s => by rw [Function.comp_apply, hcan0]
      have hfix2 : ∀ τ : Equiv.Perm (Fin 0),
          Spinor.canonicalSlots (n := 0) (0 : Fin 1) ∘ τ = Spinor.canonicalSlots (n := 0) (0 : Fin 1) :=
        fun _ => funext fun i => Fin.elim0 i
      have hsum_eq : ∀ σ : Equiv.Perm (HighestSpinor.Slots 0), ∀ τ : Equiv.Perm (Fin 0),
          TwoSpinSlotAction.action
            (OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1))
            (OriginalCurvatureRecordAction.spinMinus g5aWitnessU 1 (0, 0) (1, 1))
            (HighestSpinor.ofInput g5aWitnessE0)
            (HighestSpinor.canonical (0 : Fin 5) ∘ σ) (Spinor.canonicalSlots (0 : Fin 1) ∘ τ) =
          TwoSpinSlotAction.action
            (OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1))
            (OriginalCurvatureRecordAction.spinMinus g5aWitnessU 1 (0, 0) (1, 1))
            (HighestSpinor.ofInput g5aWitnessE0)
            (HighestSpinor.canonical (0 : Fin 5)) (Spinor.canonicalSlots (0 : Fin 1)) :=
        fun σ τ => by rw [hfix1 σ, hfix2 τ]
      simp_rw [hsum_eq]
      rw [Finset.sum_const, Finset.card_univ, Finset.sum_const, Finset.card_univ]
      have hc1 : Fintype.card (Equiv.Perm (HighestSpinor.Slots 0)) = 24 := by decide
      have hc2 : Fintype.card (Equiv.Perm (Fin 0)) = 1 := by decide
      rw [hc1, hc2]; simp only [nsmul_eq_mul]; norm_num; ring
    rw [JetSpinProjection.plusInputAction, hrec0]
    have hval : TwoSpinSlotAction.action
        (OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1))
        (OriginalCurvatureRecordAction.spinMinus g5aWitnessU 1 (0, 0) (1, 1))
        (HighestSpinor.ofInput g5aWitnessE0)
        (HighestSpinor.canonical (0 : Fin 5)) (Spinor.canonicalSlots (0 : Fin 1)) = (2 / 3 : ℂ) := by
      unfold TwoSpinSlotAction.action TwoSpinSlotAction.leftAction TwoSpinSlotAction.rightAction
      dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [Pi.add_apply, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have hsum : ∀ s : HighestSpinor.Slots 0,
          (∑ e : SpinIndex,
            OriginalCurvatureRecordAction.spinPlus g5aWitnessU 1 (0, 0) (1, 1) e
              (HighestSpinor.canonical (r := 0) (0 : Fin 5) s) *
              HighestSpinor.ofInput g5aWitnessE0
                (Function.update (HighestSpinor.canonical (r := 0) (0 : Fin 5)) s e)
                (Spinor.canonicalSlots (0 : Fin 1))) = (1 / 6 : ℂ) := by
        intro s
        rcases s with i | k
        · exact Fin.elim0 i
        · rw [hcan0, Fin.sum_univ_two]
          have h0 : HighestSpinor.ofInput g5aWitnessE0
              (Function.update (fun _ : HighestSpinor.Slots 0 => (0 : SpinIndex)) (Sum.inr k) 0)
              (Spinor.canonicalSlots (0 : Fin 1)) = 1 := by
            have hu : Function.update (fun _ : HighestSpinor.Slots 0 => (0 : SpinIndex)) (Sum.inr k) 0 =
                HighestSpinor.canonical (r := 0) (0 : Fin 5) := by
              funext x; rw [hcan0]; by_cases hx : x = Sum.inr k <;> simp [Function.update, hx]
            rw [hu]
            simp [HighestSpinor.ofInput, HighestSpinor.count_canonical,
              Spinor.onesCount_canonicalSlots, g5aWitnessE0, Spinor.mixedComponent_inverse]
          have h1 : HighestSpinor.ofInput g5aWitnessE0
              (Function.update (fun _ : HighestSpinor.Slots 0 => (0 : SpinIndex)) (Sum.inr k) 1)
              (Spinor.canonicalSlots (0 : Fin 1)) = 0 := by
            unfold HighestSpinor.ofInput g5aWitnessE0
            rw [Spinor.mixedComponent_inverse]
            have hcnt : HighestSpinor.count
                (Function.update (fun _ : HighestSpinor.Slots 0 => (0 : SpinIndex)) (Sum.inr k) 1) ≠
                (0 : Fin 5) := by
              fin_cases k <;> decide
            simp [hcnt]
          rw [h0, h1, hsp00]; ring
      rw [Finset.sum_congr rfl fun s _ => hsum s, Finset.sum_const, Finset.card_univ]
      have hcs : Fintype.card (HighestSpinor.Slots 0) = 4 := by decide
      rw [hcs]; simp only [nsmul_eq_mul]; norm_num
    rw [hval]; norm_num
  -- Step 3: Apply original_delta_Qplus at r = 0 (where HQplus = 0 since QRecord _ 0 _ = 0).
  have hHQ0 : OriginalHorizontalQRecursion.HQplus g5aWitnessU 1 0 = 0 := by
    funext a b
    unfold OriginalHorizontalQRecursion.HQplus OriginalUpperRowsTensorBridge.plusRows
    apply Spinor.mixedComponent_ext
    intro i j
    rw [Spinor.mixedComponent_inverse]
    simp [OriginalUpperRowsTensorBridge.derivativeRows,
      OriginalHorizontalHighestInsertion.QRecord_zero]
  have hdelta := OriginalHorizontalQRecursion.original_delta_Qplus g5aWitnessU 1 0
  have hHQd : OriginalUpperRowsTensorBridge.doubleReadout 4 0
      (OriginalHorizontalQRecursion.HQplus g5aWitnessU 1 0) = 0 := by
    ext x; rcases x with ⟨a, b, s⟩
    have h0 : OriginalHorizontalQRecursion.HQplus g5aWitnessU 1 0 a b = 0 := by
      rw [hHQ0]; rfl
    change Spinor.mixedComponent ℂ 4 0 _ _ (OriginalHorizontalQRecursion.HQplus g5aWitnessU 1 0 a b) = 0
    rw [h0, map_zero]
  rw [hHQd, map_zero, sub_zero, add_zero] at hdelta
  -- Evaluate hdelta at ((0, 0), ((1, 1), (fun _ => 0, Fin.elim0))).
  let s0 : FullTensorHermitianNorm.FullIndex 4 0 := (fun _ => (0 : SpinIndex), Fin.elim0)
  have hval_delta := congrArg (fun T : EuclideanSpace ℂ (ActualSpencerFullTensor.DoubleIndex 4 0) =>
    T ((0, 0), ((1, 1), s0))) hdelta
  have hs0_cnt : Spinor.onesCount s0.1 = (0 : Fin 5) ∧ Spinor.onesCount s0.2 = (0 : Fin 1) := by
    constructor <;> decide
  have hRHS_ne : (-OriginalUpperRowsTensorBridge.doubleReadout 4 0
      (OriginalHorizontalQRecursion.Kplus g5aWitnessU 1 0)) ((0, 0), ((1, 1), s0)) ≠ 0 := by
    change -(Spinor.mixedComponent ℂ 4 0 (Spinor.onesCount s0.1) (Spinor.onesCount s0.2)
      (OriginalHorizontalQRecursion.Kplus g5aWitnessU 1 0 (0, 0) (1, 1))) ≠ 0
    rw [hs0_cnt.1, hs0_cnt.2]
    exact neg_ne_zero.mpr hK_ne
  rw [← hval_delta] at hRHS_ne
  rw [ActualSpencerFullTensor.deltaReadout_apply, map_sub] at hRHS_ne
  have hLHS :
      (FullTensorHermitianNorm.fullTensor 4 0
          (OriginalLeadingHermitianBound.basisInsertion (1, 1) 4 0
            (ActualHorizontalQUpperProjection.Qplus g5aWitnessU 1 (0, 0) 1)) s0 -
        FullTensorHermitianNorm.fullTensor 4 0
          (OriginalLeadingHermitianBound.basisInsertion (0, 0) 4 0
            (ActualHorizontalQUpperProjection.Qplus g5aWitnessU 1 (1, 1) 1)) s0) ≠ 0 := hRHS_ne
  rw [OriginalHorizontalQRecursion.inserted_Qplus, OriginalHorizontalQRecursion.inserted_Qplus] at hLHS
  by_contra hall
  push Not at hall
  rw [hall (0, 0) _, hall (1, 1) _, sub_self] at hLHS
  exact hLHS rfl

private theorem g5a_clause1a (hT83 : T_8_3_record_flow_readout_v1) :
    ∃ (Lam : ℂ) (U : Spinor.FreeLists ℂ) (a : Point) (A : FullSpinGroup.Spin)
      (eps : ℂ) (V1 V_eps : Spinor.FreeLists ℂ),
      IsSourceArrow Lam U a A V1 ∧
      IsSourceArrow (eps * Lam) (g5ScaleFreeLists eps U) a A V_eps ∧
      V_eps ≠ g5ScaleFreeLists eps V1 := by
  obtain ⟨a_idx, q_wit, hQ_ne⟩ := g5a_exists_nonzero_QRecord1
  let U1 : Spinor.FreeLists ℂ := g5aWitnessU
  let U2 : Spinor.FreeLists ℂ := g5ScaleFreeLists 2 g5aWitnessU
  have hsum : ∀ (Lam : ℂ) (U : Spinor.FreeLists ℂ),
      (∀ r : ℕ, U (r + 1) = (0, 0)) →
      ActualGroupedAnalyticRecordSpace.SummableFamily 1
        (NormalizedQGroupedInput.originalGrouped U Lam) := by
    intro Lam U hU
    refine summable_of_ne_finset_zero (s := {0}) fun j hj => ?_
    have hj0 : j ≠ 0 := by simpa using hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hzero : NormalizedQGroupedInput.originalGrouped U Lam (r + 1) = 0 := by
      apply Prod.ext
      · exact hU r
      · funext k; exact Fin.elim0 k
    rw [hzero]
    have hgn : NormalizedQGroupedInput.groupedNorm (r + 1) 0 = 0 := by
      have h := ActualGroupedAnalyticRecordSpace.fiber_norm (r + 1) 0
      rw [map_zero, norm_zero] at h
      exact h.symm
    rw [hgn, mul_zero]
  let X1_rec : ActualGroupedAnalyticRecordSpace.Record 1 :=
    ActualGroupedAnalyticRecordSpace.ofFamily 1 zero_le_one
      (NormalizedQGroupedInput.originalGrouped U1 1) (hsum 1 U1 fun _ => rfl)
  let X2_rec : ActualGroupedAnalyticRecordSpace.Record 1 :=
    ActualGroupedAnalyticRecordSpace.ofFamily 1 zero_le_one
      (NormalizedQGroupedInput.originalGrouped U2 2)
      (hsum 2 U2 fun r => by simp [U2, g5ScaleFreeLists, g5aWitnessU])
  obtain ⟨δ1, hδ1, hex1⟩ := hT83.2.2.2.2.2.2.2.2.2.2.2 1 zero_lt_one X1_rec
  obtain ⟨δ2, hδ2, hex2⟩ := hT83.2.2.2.2.2.2.2.2.2.2.2 1 zero_lt_one X2_rec
  have hto1 : ActualGroupedAnalyticRecordSpace.toFamily 1 X1_rec =
      NormalizedQGroupedInput.originalGrouped U1 1 :=
    ActualGroupedAnalyticRecordSpace.toFamily_ofFamily 1 zero_lt_one _ _
  have hto2 : ActualGroupedAnalyticRecordSpace.toFamily 1 X2_rec =
      NormalizedQGroupedInput.originalGrouped U2 2 :=
    ActualGroupedAnalyticRecordSpace.toFamily_ofFamily 1 zero_lt_one _ _
  let a_dir : Point := Pi.single a_idx (1 : ℂ)
  have ha_norm : ‖a_dir‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; by_cases hi : i = a_idx <;> simp [a_dir, hi]
  let r0 : ℝ := min δ1 δ2 / 2
  have hr0_pos : 0 < r0 := by positivity
  have hr0_ball1 : ((r0 : ℂ) • a_dir) ∈ Metric.ball (0 : Point) δ1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr0_pos.le]
    have hmin1 : min δ1 δ2 ≤ δ1 := min_le_left δ1 δ2
    calc r0 * ‖a_dir‖ ≤ r0 * 1 := mul_le_mul_of_nonneg_left ha_norm hr0_pos.le
      _ = min δ1 δ2 / 2 := by ring
      _ < δ1 := by linarith
  have hr0_ball2 : ((r0 : ℂ) • a_dir) ∈ Metric.ball (0 : Point) δ2 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr0_pos.le]
    have hmin2 : min δ1 δ2 ≤ δ2 := min_le_right δ1 δ2
    calc r0 * ‖a_dir‖ ≤ r0 * 1 := mul_le_mul_of_nonneg_left ha_norm hr0_pos.le
      _ = min δ1 δ2 / 2 := by ring
      _ < δ2 := by linarith
  obtain ⟨W1, hArr1⟩ := hex1 ((r0 : ℂ) • a_dir) hr0_ball1 1
  obtain ⟨W2, hArr2⟩ := hex2 ((r0 : ℂ) • a_dir) hr0_ball2 1
  rw [hto1] at hArr1; rw [hto2] at hArr2
  have hsc1 : ActualRecordOriginalField.scalarField (NormalizedQGroupedInput.originalGrouped U1 1) = 1 := rfl
  have hfr1 : ActualRecordOriginalField.freeFields (NormalizedQGroupedInput.originalGrouped U1 1) = U1 := rfl
  have hsc2 : ActualRecordOriginalField.scalarField (NormalizedQGroupedInput.originalGrouped U2 2) = 2 := rfl
  have hfr2 : ActualRecordOriginalField.freeFields (NormalizedQGroupedInput.originalGrouped U2 2) = U2 := rfl
  rw [hsc1, hfr1] at hArr1; rw [hsc2, hfr2] at hArr2
  obtain ⟨ε1, X1, hX1_flow, hX1_0, _⟩ := hArr1
  obtain ⟨ε2, X2, hX2_flow, hX2_0, _⟩ := hArr2
  -- Reparameterize along s ∈ (0, 1] to obtain IsSourceArrow for (s * r0) • a_dir.
  have hscale_arrow : ∀ (Lam : ℂ) (U : Spinor.FreeLists ℂ) (ε : ℝ) (X : ℂ → Spinor.FreeLists ℂ),
      IsHorizontalRecordFlowCurve Lam ((r0 : ℂ) • a_dir) ε X → X 0 = U →
      ∀ s : ℝ, s ∈ Set.Ioc (0 : ℝ) 1 →
        IsSourceArrow Lam U (((s : ℂ) * (r0 : ℂ)) • a_dir) 1 (X (s : ℂ)) := by
    intro Lam U ε X hflow h0 s hs
    have hs_mem : ∀ w ∈ unitStadium ε, (s : ℂ) * w ∈ unitStadium ε := by
      rintro w ⟨u, hu, hwu⟩
      refine ⟨s * u, ⟨mul_nonneg hs.1.le hu.1,
        (mul_le_mul hs.2 hu.2 hu.1 zero_le_one).trans_eq (one_mul 1)⟩, ?_⟩
      have hEq : (s : ℂ) * w - ((s * u : ℝ) : ℂ) = (s : ℂ) * (w - (u : ℂ)) := by push_cast; ring
      rw [hEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
      calc s * ‖w - (u : ℂ)‖ ≤ 1 * ‖w - (u : ℂ)‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ < ε := by simpa using hwu
    refine ⟨ε, fun w => X ((s : ℂ) * w), ⟨hflow.1, ?_, ?_⟩, by simpa using h0,
      by simp [g5a_spinPullback_one]⟩
    · intro r q w hw
      exact (hflow.2.1 r q ((s : ℂ) * w) (hs_mem w hw)).comp (analyticAt_const.mul analyticAt_id)
    · intro w hw r q
      have hd1 := hflow.2.2 ((s : ℂ) * w) (hs_mem w hw) r q
      have hd2 : HasDerivAt (fun z : ℂ => (s : ℂ) * z) (s : ℂ) w := by
        simpa using (hasDerivAt_id w).const_mul (s : ℂ)
      have hcomp := hd1.comp w hd2
      have hHp : OriginalRecordPointHorizontal.HPoint (((s : ℂ) * (r0 : ℂ)) • a_dir) =
          (s : ℂ) • OriginalRecordPointHorizontal.HPoint ((r0 : ℂ) • a_dir) := by
        have hlaw := (OriginalRecordPointHorizontal.HPoint_laws ((r0 : ℂ) • a_dir)).2.2.2.1 (s : ℂ)
        rw [smul_smul] at hlaw
        exact hlaw
      have hEval : FiniteCurvature.recordEvaluation (X ((s : ℂ) * w)) Lam
            (OriginalRecordPointHorizontal.HPoint (((s : ℂ) * (r0 : ℂ)) • a_dir)
              (FiniteCurvature.originalRecordVariable r q)) =
          FiniteCurvature.recordEvaluation (X ((s : ℂ) * w)) Lam
            (OriginalRecordPointHorizontal.HPoint ((r0 : ℂ) • a_dir)
              (FiniteCurvature.originalRecordVariable r q)) * (s : ℂ) := by
        rw [hHp, Derivation.smul_apply, map_smul, smul_eq_mul, mul_comm]
      rw [hEval]
      exact hcomp
  -- Compare derivatives at w = 0 of f1(w) and f2(w).
  let f1 : ℂ → ℂ := fun w =>
    FiniteCurvature.recordEvaluation (X1 w) 1 (FiniteCurvature.originalRecordVariable 1 q_wit)
  let f2 : ℂ → ℂ := fun w =>
    FiniteCurvature.recordEvaluation (X2 w) 2 (FiniteCurvature.originalRecordVariable 1 q_wit)
  have h0_mem1 : (0 : ℂ) ∈ unitStadium ε1 := ⟨0, ⟨le_refl _, zero_le_one⟩, by simpa using hX1_flow.1⟩
  have h0_mem2 : (0 : ℂ) ∈ unitStadium ε2 := ⟨0, ⟨le_refl _, zero_le_one⟩, by simpa using hX2_flow.1⟩
  have hd_f1 : HasDerivAt f1
      ((r0 : ℂ) * FiniteCurvature.recordEvaluation U1 1
        (OriginalHorizontalHighestInsertion.QRecord a_idx 1 q_wit)) 0 := by
    have h0 := hX1_flow.2.2 0 h0_mem1 1 q_wit
    rw [hX1_0] at h0
    have hHp : OriginalRecordPointHorizontal.HPoint ((r0 : ℂ) • a_dir)
          (FiniteCurvature.originalRecordVariable 1 q_wit) =
        (r0 : ℂ) • OriginalRecordHorizontal.HRecord a_idx
          (FiniteCurvature.originalRecordVariable 1 q_wit) := by
      have h1 := (OriginalRecordPointHorizontal.HPoint_laws a_dir).2.2.2.1 (r0 : ℂ)
      have h2 := (OriginalRecordPointHorizontal.HPoint_laws a_dir).2.1 a_idx
      rw [h1, Derivation.smul_apply, h2]
    have hlead0 : FiniteCurvature.recordEvaluation U1 1
        (OriginalHorizontalHighestInsertion.leadingRecord a_idx 1 q_wit) = 0 := by
      rcases q_wit with ⟨t, k⟩
      fin_cases t <;> simp [OriginalHorizontalHighestInsertion.leadingRecord,
        FiniteCurvature.originalRecordVariable, FiniteCurvature.recordEvaluation,
        FiniteCurvature.recordAssignment, U1, g5aWitnessU]
    rw [hHp, map_smul, smul_eq_mul, OriginalHorizontalHighestInsertion.HRecord_eq_leading_add_Q,
      map_add, hlead0, zero_add] at h0
    exact h0
  have hd_f2 : HasDerivAt f2
      ((r0 : ℂ) * (4 * FiniteCurvature.recordEvaluation U1 1
        (OriginalHorizontalHighestInsertion.QRecord a_idx 1 q_wit))) 0 := by
    have h0 := hX2_flow.2.2 0 h0_mem2 1 q_wit
    rw [hX2_0] at h0
    have hHp : OriginalRecordPointHorizontal.HPoint ((r0 : ℂ) • a_dir)
          (FiniteCurvature.originalRecordVariable 1 q_wit) =
        (r0 : ℂ) • OriginalRecordHorizontal.HRecord a_idx
          (FiniteCurvature.originalRecordVariable 1 q_wit) := by
      have h1 := (OriginalRecordPointHorizontal.HPoint_laws a_dir).2.2.2.1 (r0 : ℂ)
      have h2 := (OriginalRecordPointHorizontal.HPoint_laws a_dir).2.1 a_idx
      rw [h1, Derivation.smul_apply, h2]
    have hlead0 : FiniteCurvature.recordEvaluation U2 2
        (OriginalHorizontalHighestInsertion.leadingRecord a_idx 1 q_wit) = 0 := by
      rcases q_wit with ⟨t, k⟩
      fin_cases t <;> simp [OriginalHorizontalHighestInsertion.leadingRecord,
        FiniteCurvature.originalRecordVariable, FiniteCurvature.recordEvaluation,
        FiniteCurvature.recordAssignment, U2, g5ScaleFreeLists, g5aWitnessU]
    have hQ2 := g5a_eval_QRecord_scale a_idx q_wit 2 1 U1
    rw [mul_one] at hQ2
    rw [hHp, map_smul, smul_eq_mul, OriginalHorizontalHighestInsertion.HRecord_eq_leading_add_Q,
      map_add, hlead0, zero_add, hQ2] at h0
    simpa [show (2 : ℂ) ^ 2 = 4 by norm_num] using h0
  let g : ℂ → ℂ := fun w => f2 w - 2 * f1 w
  have hd_g : HasDerivAt g
      ((2 : ℂ) * (r0 : ℂ) * FiniteCurvature.recordEvaluation U1 1
        (OriginalHorizontalHighestInsertion.QRecord a_idx 1 q_wit)) 0 := by
    have h := hd_f2.sub (hd_f1.const_mul 2)
    convert h using 1; ring
  have hdg_ne : (2 : ℂ) * (r0 : ℂ) * FiniteCurvature.recordEvaluation U1 1
      (OriginalHorizontalHighestInsertion.QRecord a_idx 1 q_wit) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) hQ_ne
    exact_mod_cast hr0_pos.ne'
  have hg0 : g 0 = 0 := by
    have hf10 : f1 0 = 0 := by
      simp only [f1, hX1_0]
      rcases q_wit with ⟨t, k⟩
      fin_cases t <;> simp [FiniteCurvature.originalRecordVariable,
        FiniteCurvature.recordEvaluation, FiniteCurvature.recordAssignment, U1, g5aWitnessU]
    have hf20 : f2 0 = 0 := by
      simp only [f2, hX2_0]
      rcases q_wit with ⟨t, k⟩
      fin_cases t <;> simp [FiniteCurvature.originalRecordVariable,
        FiniteCurvature.recordEvaluation, FiniteCurvature.recordAssignment, U2,
        g5ScaleFreeLists, g5aWitnessU]
    simp [g, hf10, hf20]
  -- There must exist s ∈ (0, 1] with g(s) ≠ 0, since g'(0) ≠ 0.
  have hex_s : ∃ s : ℝ, s ∈ Set.Ioc (0 : ℝ) 1 ∧ g (s : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hlim := hd_g.tendsto_slope_zero
    let seq : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := fun n => by
      simp only [seq, ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero]
      exact (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
    have hseq_mem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 := fun n =>
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
    have hseq_tend : Tendsto seq atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hseq_ne⟩
      have hreal : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hseq_tend0 : Tendsto (Complex.ofReal ∘ fun n : ℕ => (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℂ)) := by
        simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      exact hseq_tend0
    have hcomp := hlim.comp hseq_tend
    have hzero : (fun n : ℕ => (seq n)⁻¹ • (g (0 + seq n) - g 0)) = fun _ => (0 : ℂ) := by
      funext n
      rw [zero_add, hg0, sub_zero, hall _ (hseq_mem n), smul_zero]
    rw [Function.comp_def] at hcomp
    simp only [hzero] at hcomp
    exact hdg_ne (tendsto_nhds_unique hcomp tendsto_const_nhds)
  obtain ⟨s, hs, hgs_ne⟩ := hex_s
  refine ⟨1, U1, ((s : ℂ) * (r0 : ℂ)) • a_dir, 1, 2, X1 (s : ℂ), X2 (s : ℂ),
    hscale_arrow 1 U1 ε1 X1 hX1_flow hX1_0 s hs,
    by simpa [U2] using hscale_arrow 2 U2 ε2 X2 hX2_flow hX2_0 s hs, ?_⟩
  intro hEq
  apply hgs_ne
  have hev : f2 (s : ℂ) = 2 * f1 (s : ℂ) := by
    change FiniteCurvature.recordEvaluation (X2 (s : ℂ)) 2
        (FiniteCurvature.originalRecordVariable 1 q_wit) =
      2 * FiniteCurvature.recordEvaluation (X1 (s : ℂ)) 1
        (FiniteCurvature.originalRecordVariable 1 q_wit)
    rw [hEq]
    simp only [FiniteCurvature.recordEvaluation, FiniteCurvature.originalRecordVariable]
    simpa [mul_one] using g5a_recordAssignment_scale 2 1 (X1 (s : ℂ)) (.inr ⟨1, q_wit⟩)
  simp [g, hev]

/-! ### Part 1b: Flat `ε = 0` `det = 1` Twistor Action and Unimodular Affine Reference Lift -/

private theorem g5a_flatTwistorMatrix_props (a b : Point) (A B : FullSpinGroup.Spin) :
    (g5FlatTwistorMatrix a A).det = 1 ∧
    g5FlatTwistorMatrix 0 1 = 1 ∧
    g5FlatTwistorMatrix (a + FullSpinGroup.vectorAction A b) (A * B) =
      g5FlatTwistorMatrix a A * g5FlatTwistorMatrix b B ∧
    g5FlatTwistorMatrix 0 FullSpinGroup.central = -(1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    g5FlatTwistorMatrix 0 FullSpinGroup.central ≠ 1 := by
  have hdetA1 : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := FullSpinGroup.determinant_one A.1
  have hdetA2inv : (A.2⁻¹ : FullSpinGroup.Factor) 0 0 * (A.2⁻¹ : FullSpinGroup.Factor) 1 1 -
      (A.2⁻¹ : FullSpinGroup.Factor) 0 1 * (A.2⁻¹ : FullSpinGroup.Factor) 1 0 = 1 :=
    FullSpinGroup.determinant_one A.2⁻¹
  have hA2inv_mul : ((A.2 : Matrix SpinIndex SpinIndex ℂ) *
      ((A.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ)) = 1 := by
    have h : (A.2 * A.2⁻¹ : FullSpinGroup.Factor) = 1 := mul_inv_cancel A.2
    exact congrArg (fun X : FullSpinGroup.Factor => (X : Matrix SpinIndex SpinIndex ℂ)) h
  have hAB2inv : (((A * B).2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ) =
      ((B.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ) *
        ((A.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ) := by
    have h : (A * B).2⁻¹ = B.2⁻¹ * A.2⁻¹ := mul_inv_rev A.2 B.2
    rw [h]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [g5FlatTwistorMatrix, Matrix.det_succ_column_zero]
    simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.submatrix_apply,
      Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, Matrix.transpose_apply]
    norm_num
    linear_combination (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) * hdetA2inv + hdetA1
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g5FlatTwistorMatrix, g5PointMatrix, Matrix.mul_apply, Matrix.one_apply]
  · -- Product law: block upper triangular multiplication
    have hPmul : ∀ i j : SpinIndex,
        (g5PointMatrix (a + FullSpinGroup.vectorAction A b) *
          (((A * B).2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose) i j =
        (A.1.val * (g5PointMatrix b * ((B.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose) +
          (g5PointMatrix a * ((A.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose) *
            ((B.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose) i j := by
      have hvec : g5PointMatrix (FullSpinGroup.vectorAction A b) =
          A.1.val * g5PointMatrix b * A.2.val.transpose := by
        ext p q
        simp only [g5PointMatrix, FullSpinGroup.vectorAction_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
        ring
      have hadd : g5PointMatrix (a + FullSpinGroup.vectorAction A b) =
          g5PointMatrix a + g5PointMatrix (FullSpinGroup.vectorAction A b) := by
        ext p q; rfl
      have hT : (((A * B).2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose =
          ((A.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose *
            ((B.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose := by
        rw [hAB2inv, Matrix.transpose_mul]
      have hA2t : A.2.val.transpose *
          ((A.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose = 1 := by
        rw [← Matrix.transpose_mul]
        have h : (((A.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ) * A.2.val) = 1 :=
          congrArg (fun X : FullSpinGroup.Factor => (X : Matrix SpinIndex SpinIndex ℂ)) (inv_mul_cancel A.2)
        rw [h, Matrix.transpose_one]
      have hmat : g5PointMatrix (a + FullSpinGroup.vectorAction A b) *
            (((A * B).2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose =
          A.1.val * (g5PointMatrix b * ((B.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose) +
            (g5PointMatrix a * ((A.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose) *
              ((B.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose := by
        rw [hadd, hvec, hT, Matrix.add_mul,
          Matrix.mul_assoc (A.1.val * g5PointMatrix b), ← Matrix.mul_assoc A.2.val.transpose,
          hA2t, Matrix.one_mul, Matrix.mul_assoc A.1.val, ← Matrix.mul_assoc (g5PointMatrix a), add_comm]
      intro i j; exact congrArg (fun M : Matrix SpinIndex SpinIndex ℂ => M i j) hmat
    have hBmul : ∀ i j : SpinIndex,
        (((A * B).2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose i j =
        (((A.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose *
          ((B.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ).transpose) i j := by
      intro i j; rw [hAB2inv, Matrix.transpose_mul]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.isValue, g5FlatTwistorMatrix, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Matrix.cons_val_two, Matrix.cons_val_three, hPmul, hBmul]
       simp [Prod.fst_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
       try ring)
  · ext i j
    have hcen : (FullSpinGroup.central.1 : Matrix SpinIndex SpinIndex ℂ) = -1 ∧
        ((FullSpinGroup.central.2⁻¹ : FullSpinGroup.Factor) : Matrix SpinIndex SpinIndex ℂ) = -1 := by
      constructor
      · ext p q; fin_cases p <;> fin_cases q <;> simp [FullSpinGroup.central, FullSpinGroup.minusIdentity]
      · have h2 : FullSpinGroup.central.2⁻¹ = FullSpinGroup.central.2 := by
          apply inv_eq_of_mul_eq_one_right
          apply Subtype.ext
          change (-1 : Matrix SpinIndex SpinIndex ℂ) * (-1) = 1
          simp
        rw [h2]
        ext p q; fin_cases p <;> fin_cases q <;> simp [FullSpinGroup.central, FullSpinGroup.minusIdentity]
    fin_cases i <;> fin_cases j <;>
      simp [g5FlatTwistorMatrix, g5PointMatrix, hcen.1, hcen.2, Matrix.mul_apply, Matrix.one_apply]
  · intro hEq
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 0) hEq
    have hcen00 : g5FlatTwistorMatrix 0 FullSpinGroup.central 0 0 = -1 := by
      simp [g5FlatTwistorMatrix, FullSpinGroup.central, FullSpinGroup.minusIdentity]
    rw [hcen00] at h00
    norm_num at h00

private theorem g5a_dirD_comm (v w : F1PhasePt) {f : F1PhasePt → ℂ} {q : F1PhasePt}
    (hf : AnalyticAt ℂ f q) :
    fderiv ℂ (fun z => fderiv ℂ f z w) q v = fderiv ℂ (fun z => fderiv ℂ f z v) q w := by
  have hd := hf.fderiv.differentiableAt
  have hreg : ∀ᶠ z in 𝓝 q, HasFDerivAt f (fderiv ℂ f z) z :=
    hf.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasFDerivAt
  have hev (a b : F1PhasePt) : fderiv ℂ (fun z => fderiv ℂ f z b) q a = fderiv ℂ (fderiv ℂ f) q a b := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [hev, hev]
  exact second_derivative_symmetric_of_eventually hreg hd.hasFDerivAt v w

private theorem g5a_dirD_analyticOnNhd (v : F1PhasePt) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun z => fderiv ℂ f z v) U := fun q hq =>
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt (fderiv ℂ f q)).comp (hf q hq).fderiv

private theorem g5a_dirD_iter_analyticOnNhd (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt}
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ ((fun h z => fderiv ℂ h z v)^[n] f) U := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact g5a_dirD_analyticOnNhd v ih

private theorem g5a_dirD_iter_comm (v w : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hOU : IsOpen U)
    {f : F1PhasePt → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] (fun z => fderiv ℂ f z w))
      (fun z => fderiv ℂ ((fun h u => fderiv ℂ h u v)^[n] f) z w) U := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hana := g5a_dirD_iter_analyticOnNhd v n hf
    have hev : (fun h z => fderiv ℂ h z v)^[n] (fun z => fderiv ℂ f z w) =ᶠ[𝓝 q]
        (fun z => fderiv ℂ ((fun h u => fderiv ℂ h u v)^[n] f) z w) :=
      Filter.eventually_of_mem (hOU.mem_nhds hq) ih
    rw [congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq]
    exact g5a_dirD_comm v w (hana q hq)

private theorem g5a_dirD_congr {U : Set F1PhasePt} (hOU : IsOpen U) (v : F1PhasePt)
    {f g : F1PhasePt → ℂ} (h : Set.EqOn f g U) {q : F1PhasePt} (hq : q ∈ U) :
    fderiv ℂ f q v = fderiv ℂ g q v := by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hOU.mem_nhds hq) h
  exact congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hev.fderiv_eq

private theorem g5a_dirD_iter_congr {U : Set F1PhasePt} (hOU : IsOpen U) (v : F1PhasePt) (k : ℕ)
    {f g : F1PhasePt → ℂ} (h : Set.EqOn f g U) :
    Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) ((fun h z => fderiv ℂ h z v)^[k] g) U := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact g5a_dirD_congr hOU v ih hq

private theorem g5a_f1IterY_succ_dir {U : Set F1PhasePt} (hOU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (a0 a1 a2 : ℕ) :
    Set.EqOn (f1IterY ![a0 + 1, a1, a2] f) (f1IterY ![a0, a1, a2] (f1DY 0 f)) U ∧
    Set.EqOn (f1IterY ![a0, a1 + 1, a2] f) (f1IterY ![a0, a1, a2] (f1DY 1 f)) U ∧
    Set.EqOn (f1IterY ![a0, a1, a2 + 1] f) (f1IterY ![a0, a1, a2] (f1DY 2 f)) U := by
  refine ⟨fun q _ => by
      simp only [f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Function.iterate_succ_apply],
    fun q hq => ?_, fun q hq => ?_⟩
  · simp only [f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Function.iterate_succ_apply (f := f1DY 1)]
    exact g5a_dirD_iter_congr hOU (Pi.single 2 1, 0) a2
      (g5a_dirD_iter_congr hOU (Pi.single 1 1, 0) a1
        (fun z hz => (g5a_dirD_iter_comm (Pi.single 0 1, 0) (Pi.single 1 1, 0) a0 hOU hf hz).symm)) hq
  · simp only [f1IterY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Function.iterate_succ_apply (f := f1DY 2)]
    have h0a := g5a_dirD_iter_analyticOnNhd (Pi.single 0 1, 0) a0 hf
    have h1 := g5a_dirD_iter_comm (Pi.single 1 1, 0) (Pi.single 2 1, 0) a1 hOU h0a
    have h0 := g5a_dirD_iter_comm (Pi.single 0 1, 0) (Pi.single 2 1, 0) a0 hOU hf
    exact g5a_dirD_iter_congr hOU (Pi.single 2 1, 0) a2
      (fun z hz => (h1 hz).symm.trans (g5a_dirD_iter_congr hOU (Pi.single 1 1, 0) a1 (fun w hw => (h0 hw).symm) hz)) hq

private theorem g5a_f1IterP_succ_dir {U : Set F1PhasePt} (hOU : IsOpen U) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (a0 a1 a2 : ℕ) :
    Set.EqOn (f1IterP ![a0 + 1, a1, a2] f) (f1IterP ![a0, a1, a2] (f1DP 0 f)) U ∧
    Set.EqOn (f1IterP ![a0, a1 + 1, a2] f) (f1IterP ![a0, a1, a2] (f1DP 1 f)) U ∧
    Set.EqOn (f1IterP ![a0, a1, a2 + 1] f) (f1IterP ![a0, a1, a2] (f1DP 2 f)) U := by
  refine ⟨fun q _ => by
      simp only [f1IterP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Function.iterate_succ_apply],
    fun q hq => ?_, fun q hq => ?_⟩
  · simp only [f1IterP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Function.iterate_succ_apply (f := f1DP 1)]
    exact g5a_dirD_iter_congr hOU (0, Pi.single 2 1) a2
      (g5a_dirD_iter_congr hOU (0, Pi.single 1 1) a1
        (fun z hz => (g5a_dirD_iter_comm (0, Pi.single 0 1) (0, Pi.single 1 1) a0 hOU hf hz).symm)) hq
  · simp only [f1IterP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Function.iterate_succ_apply (f := f1DP 2)]
    have h0a := g5a_dirD_iter_analyticOnNhd (0, Pi.single 0 1) a0 hf
    have h1 := g5a_dirD_iter_comm (0, Pi.single 1 1) (0, Pi.single 2 1) a1 hOU h0a
    have h0 := g5a_dirD_iter_comm (0, Pi.single 0 1) (0, Pi.single 2 1) a0 hOU hf
    exact g5a_dirD_iter_congr hOU (0, Pi.single 2 1) a2
      (fun z hz => (h1 hz).symm.trans (g5a_dirD_iter_congr hOU (0, Pi.single 1 1) a1 (fun w hw => (h0 hw).symm) hz)) hq

private theorem g5a_f1IterY_analytic {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (α : Fin 3 → ℕ) :
    AnalyticOnNhd ℂ (f1IterY α f) U :=
  g5a_dirD_iter_analyticOnNhd (Pi.single 2 1, 0) (α 2)
    (g5a_dirD_iter_analyticOnNhd (Pi.single 1 1, 0) (α 1)
      (g5a_dirD_iter_analyticOnNhd (Pi.single 0 1, 0) (α 0) hf))

private theorem g5a_f1IterP_analytic {U : Set F1PhasePt} {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (α : Fin 3 → ℕ) :
    AnalyticOnNhd ℂ (f1IterP α f) U :=
  g5a_dirD_iter_analyticOnNhd (0, Pi.single 2 1) (α 2)
    (g5a_dirD_iter_analyticOnNhd (0, Pi.single 1 1) (α 1)
      (g5a_dirD_iter_analyticOnNhd (0, Pi.single 0 1) (α 0) hf))

private theorem g5a_f1IterY_add {U : Set F1PhasePt} (hOU : IsOpen U) {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterY α (fun z => f z + g z)) (fun z => f1IterY α f z + f1IterY α g z) U := by
  have hstep : ∀ (v : F1PhasePt) (n : ℕ) {f1 g1 : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f1 U → AnalyticOnNhd ℂ g1 U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] (fun z => f1 z + g1 z))
        (fun z => (fun h z => fderiv ℂ h z v)^[n] f1 z + (fun h z => fderiv ℂ h z v)^[n] g1 z) U := by
    intro v n
    induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro f1 g1 hf1 hg1 q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [g5a_dirD_congr hOU v (ih hf1 hg1) hq,
        fderiv_fun_add ((g5a_dirD_iter_analyticOnNhd v n hf1 q hq).differentiableAt)
          ((g5a_dirD_iter_analyticOnNhd v n hg1 q hq).differentiableAt)]
      rfl
  have h0 := hstep (Pi.single 0 1, 0) (α 0) hf hg
  have h0f := g5a_dirD_iter_analyticOnNhd (Pi.single 0 1, 0) (α 0) hf
  have h0g := g5a_dirD_iter_analyticOnNhd (Pi.single 0 1, 0) (α 0) hg
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1]
      ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] (fun z => f z + g z)))
      (fun z => (fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1] ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] f) z +
        (fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1] ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] g) z) U :=
    fun q hq => (g5a_dirD_iter_congr hOU (Pi.single 1 1, 0) (α 1) h0 hq).trans
      (hstep (Pi.single 1 1, 0) (α 1) h0f h0g hq)
  have h1f := g5a_dirD_iter_analyticOnNhd (Pi.single 1 1, 0) (α 1) h0f
  have h1g := g5a_dirD_iter_analyticOnNhd (Pi.single 1 1, 0) (α 1) h0g
  exact fun q hq => (g5a_dirD_iter_congr hOU (Pi.single 2 1, 0) (α 2) h1 hq).trans
    (hstep (Pi.single 2 1, 0) (α 2) h1f h1g hq)

private theorem g5a_f1IterP_add {U : Set F1PhasePt} (hOU : IsOpen U) {f g : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterP α (fun z => f z + g z)) (fun z => f1IterP α f z + f1IterP α g z) U := by
  have hstep : ∀ (v : F1PhasePt) (n : ℕ) {f1 g1 : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f1 U → AnalyticOnNhd ℂ g1 U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] (fun z => f1 z + g1 z))
        (fun z => (fun h z => fderiv ℂ h z v)^[n] f1 z + (fun h z => fderiv ℂ h z v)^[n] g1 z) U := by
    intro v n
    induction n with
    | zero => intro _ _ _ _ _ _; rfl
    | succ n ih =>
      intro f1 g1 hf1 hg1 q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [g5a_dirD_congr hOU v (ih hf1 hg1) hq,
        fderiv_fun_add ((g5a_dirD_iter_analyticOnNhd v n hf1 q hq).differentiableAt)
          ((g5a_dirD_iter_analyticOnNhd v n hg1 q hq).differentiableAt)]
      rfl
  have h0 := hstep (0, Pi.single 0 1) (α 0) hf hg
  have h0f := g5a_dirD_iter_analyticOnNhd (0, Pi.single 0 1) (α 0) hf
  have h0g := g5a_dirD_iter_analyticOnNhd (0, Pi.single 0 1) (α 0) hg
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1]
      ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] (fun z => f z + g z)))
      (fun z => (fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1] ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] f) z +
        (fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1] ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] g) z) U :=
    fun q hq => (g5a_dirD_iter_congr hOU (0, Pi.single 1 1) (α 1) h0 hq).trans
      (hstep (0, Pi.single 1 1) (α 1) h0f h0g hq)
  have h1f := g5a_dirD_iter_analyticOnNhd (0, Pi.single 1 1) (α 1) h0f
  have h1g := g5a_dirD_iter_analyticOnNhd (0, Pi.single 1 1) (α 1) h0g
  exact fun q hq => (g5a_dirD_iter_congr hOU (0, Pi.single 2 1) (α 2) h1 hq).trans
    (hstep (0, Pi.single 2 1) (α 2) h1f h1g hq)

private theorem g5a_f1IterY_smul {U : Set F1PhasePt} (hOU : IsOpen U) (c : ℂ) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterY α (fun z => c * f z)) (fun z => c * f1IterY α f z) U := by
  have hstep : ∀ (v : F1PhasePt) (n : ℕ) {f1 : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f1 U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] (fun z => c * f1 z))
        (fun z => c * (fun h z => fderiv ℂ h z v)^[n] f1 z) U := by
    intro v n
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro f1 hf1 q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [g5a_dirD_congr hOU v (ih hf1) hq,
        fderiv_const_mul ((g5a_dirD_iter_analyticOnNhd v n hf1 q hq).differentiableAt)]
      rfl
  have h0 := hstep (Pi.single 0 1, 0) (α 0) hf
  have h0f := g5a_dirD_iter_analyticOnNhd (Pi.single 0 1, 0) (α 0) hf
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1]
      ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] (fun z => c * f z)))
      (fun z => c * (fun h z => fderiv ℂ h z (Pi.single 1 1, 0))^[α 1]
        ((fun h z => fderiv ℂ h z (Pi.single 0 1, 0))^[α 0] f) z) U :=
    fun q hq => (g5a_dirD_iter_congr hOU (Pi.single 1 1, 0) (α 1) h0 hq).trans
      (hstep (Pi.single 1 1, 0) (α 1) h0f hq)
  have h1f := g5a_dirD_iter_analyticOnNhd (Pi.single 1 1, 0) (α 1) h0f
  exact fun q hq => (g5a_dirD_iter_congr hOU (Pi.single 2 1, 0) (α 2) h1 hq).trans
    (hstep (Pi.single 2 1, 0) (α 2) h1f hq)

private theorem g5a_f1IterP_smul {U : Set F1PhasePt} (hOU : IsOpen U) (c : ℂ) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (α : Fin 3 → ℕ) :
    Set.EqOn (f1IterP α (fun z => c * f z)) (fun z => c * f1IterP α f z) U := by
  have hstep : ∀ (v : F1PhasePt) (n : ℕ) {f1 : F1PhasePt → ℂ},
      AnalyticOnNhd ℂ f1 U →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[n] (fun z => c * f1 z))
        (fun z => c * (fun h z => fderiv ℂ h z v)^[n] f1 z) U := by
    intro v n
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
      intro f1 hf1 q hq
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [g5a_dirD_congr hOU v (ih hf1) hq,
        fderiv_const_mul ((g5a_dirD_iter_analyticOnNhd v n hf1 q hq).differentiableAt)]
      rfl
  have h0 := hstep (0, Pi.single 0 1) (α 0) hf
  have h0f := g5a_dirD_iter_analyticOnNhd (0, Pi.single 0 1) (α 0) hf
  have h1 : Set.EqOn ((fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1]
      ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] (fun z => c * f z)))
      (fun z => c * (fun h z => fderiv ℂ h z (0, Pi.single 1 1))^[α 1]
        ((fun h z => fderiv ℂ h z (0, Pi.single 0 1))^[α 0] f) z) U :=
    fun q hq => (g5a_dirD_iter_congr hOU (0, Pi.single 1 1) (α 1) h0 hq).trans
      (hstep (0, Pi.single 1 1) (α 1) h0f hq)
  have h1f := g5a_dirD_iter_analyticOnNhd (0, Pi.single 1 1) (α 1) h0f
  exact fun q hq => (g5a_dirD_iter_congr hOU (0, Pi.single 2 1) (α 2) h1 hq).trans
    (hstep (0, Pi.single 2 1) (α 2) h1f hq)

/-- General multiindex splitting identity for `f1MultiSum (n + 1)`:
`(n + 1) * ∑_{|α|=n+1} g(α) = ∑_{|β|=n} ((β₀+1) g(β+e₀) + (β₁+1) g(β+e₁) + (β₂+1) g(β+e₂))`. -/
private theorem g5a_multiSum_succ_split (n : ℕ) (G : ℕ → ℕ → ℕ → ℂ) :
    ((n + 1 : ℕ) : ℂ) *
        (∑ a0 ∈ Finset.range (n + 2), ∑ a1 ∈ Finset.range (n + 2 - a0), G a0 a1 (n + 1 - a0 - a1)) =
      (∑ b0 ∈ Finset.range (n + 1), ∑ b1 ∈ Finset.range (n + 1 - b0),
        ((b0 + 1 : ℕ) : ℂ) * G (b0 + 1) b1 (n - b0 - b1)) +
      (∑ b0 ∈ Finset.range (n + 1), ∑ b1 ∈ Finset.range (n + 1 - b0),
        ((b1 + 1 : ℕ) : ℂ) * G b0 (b1 + 1) (n - b0 - b1)) +
      (∑ b0 ∈ Finset.range (n + 1), ∑ b1 ∈ Finset.range (n + 1 - b0),
        ((n - b0 - b1 + 1 : ℕ) : ℂ) * G b0 b1 (n - b0 - b1 + 1)) := by
  have hL : ((n + 1 : ℕ) : ℂ) *
        (∑ a0 ∈ Finset.range (n + 2), ∑ a1 ∈ Finset.range (n + 2 - a0), G a0 a1 (n + 1 - a0 - a1)) =
      (∑ a0 ∈ Finset.range (n + 2), ∑ a1 ∈ Finset.range (n + 2 - a0),
        (a0 : ℂ) * G a0 a1 (n + 1 - a0 - a1)) +
      (∑ a0 ∈ Finset.range (n + 2), ∑ a1 ∈ Finset.range (n + 2 - a0),
        (a1 : ℂ) * G a0 a1 (n + 1 - a0 - a1)) +
      (∑ a0 ∈ Finset.range (n + 2), ∑ a1 ∈ Finset.range (n + 2 - a0),
        ((n + 1 - a0 - a1 : ℕ) : ℂ) * G a0 a1 (n + 1 - a0 - a1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 ha0 => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a1 ha1 => ?_
    have ha0' : a0 ≤ n + 1 := by have := Finset.mem_range.mp ha0; omega
    have ha1' : a1 ≤ n + 1 - a0 := by have := Finset.mem_range.mp ha1; omega
    have hsum : (a0 : ℂ) + (a1 : ℂ) + ((n + 1 - a0 - a1 : ℕ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by
      exact_mod_cast show a0 + a1 + (n + 1 - a0 - a1) = n + 1 by omega
    linear_combination -G a0 a1 (n + 1 - a0 - a1) * hsum
  rw [hL]
  have h1 : (∑ a0 ∈ Finset.range (n + 2), ∑ a1 ∈ Finset.range (n + 2 - a0),
        (a0 : ℂ) * G a0 a1 (n + 1 - a0 - a1)) =
      ∑ b0 ∈ Finset.range (n + 1), ∑ b1 ∈ Finset.range (n + 1 - b0),
        ((b0 + 1 : ℕ) : ℂ) * G (b0 + 1) b1 (n - b0 - b1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun b0 _ => ?_
    have hsub1 : n + 2 - (b0 + 1) = n + 1 - b0 := by omega
    rw [hsub1]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    have hsub2 : n + 1 - (b0 + 1) - b1 = n - b0 - b1 := by omega
    rw [hsub2]
  have h2 : (∑ a0 ∈ Finset.range (n + 2), ∑ a1 ∈ Finset.range (n + 2 - a0),
        (a1 : ℂ) * G a0 a1 (n + 1 - a0 - a1)) =
      ∑ b0 ∈ Finset.range (n + 1), ∑ b1 ∈ Finset.range (n + 1 - b0),
        ((b1 + 1 : ℕ) : ℂ) * G b0 (b1 + 1) (n - b0 - b1) := by
    rw [Finset.sum_range_succ]
    have hlast : (∑ a1 ∈ Finset.range (n + 2 - (n + 1)),
        (a1 : ℂ) * G (n + 1) a1 (n + 1 - (n + 1) - a1)) = 0 := by
      have : n + 2 - (n + 1) = 1 := by omega
      rw [this]; simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun b0 hb0 => ?_
    have hb0' : b0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)
    have hsub1 : n + 2 - b0 = (n + 1 - b0) + 1 := by omega
    rw [hsub1, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    have hsub2 : n + 1 - b0 - (b1 + 1) = n - b0 - b1 := by omega
    rw [hsub2]
  have h3 : (∑ a0 ∈ Finset.range (n + 2), ∑ a1 ∈ Finset.range (n + 2 - a0),
        ((n + 1 - a0 - a1 : ℕ) : ℂ) * G a0 a1 (n + 1 - a0 - a1)) =
      ∑ b0 ∈ Finset.range (n + 1), ∑ b1 ∈ Finset.range (n + 1 - b0),
        ((n - b0 - b1 + 1 : ℕ) : ℂ) * G b0 b1 (n - b0 - b1 + 1) := by
    rw [Finset.sum_range_succ]
    have hlast : (∑ a1 ∈ Finset.range (n + 2 - (n + 1)),
        ((n + 1 - (n + 1) - a1 : ℕ) : ℂ) * G (n + 1) a1 (n + 1 - (n + 1) - a1)) = 0 := by
      have : n + 2 - (n + 1) = 1 := by omega
      rw [this]; simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun b0 hb0 => ?_
    have hb0' : b0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)
    have hsub1 : n + 2 - b0 = (n + 1 - b0) + 1 := by omega
    rw [hsub1, Finset.sum_range_succ]
    have hlast2 : ((n + 1 - b0 - (n + 1 - b0) : ℕ) : ℂ) *
        G b0 (n + 1 - b0) (n + 1 - b0 - (n + 1 - b0)) = 0 := by simp
    rw [hlast2, add_zero]
    refine Finset.sum_congr rfl fun b1 hb1 => ?_
    have hb1' : b1 ≤ n - b0 := by have := Finset.mem_range.mp hb1; omega
    have hsub2 : n + 1 - b0 - b1 = n - b0 - b1 + 1 := by omega
    rw [hsub2]
  rw [h1, h2, h3]

private theorem g5a_unimodAffine_bidiff_inv (M : Matrix (Fin 3) (Fin 3) ℂ) (b : F1Coord)
    (hdet : M.det = 1) (n : ℕ) :
    ∀ (U_src U_tgt : Set F1PhasePt), IsOpen U_src → IsOpen U_tgt →
      (∀ q ∈ U_tgt, g5UnimodAffinePhase M b q ∈ U_src) →
      ∀ (f g : F1PhasePt → ℂ), AnalyticOnNhd ℂ f U_src → AnalyticOnNhd ℂ g U_src →
        ∀ q ∈ U_tgt,
          f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (fun z => f (g5UnimodAffinePhase M b z)) q *
              f1IterY α (fun z => g (g5UnimodAffinePhase M b z)) q) =
            f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α f (g5UnimodAffinePhase M b q) *
              f1IterY α g (g5UnimodAffinePhase M b q)) := by
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (by rw [hdet]; exact isUnit_one)
  have hΦ_lin : ∃ (L : F1PhasePt →L[ℂ] F1PhasePt),
      (∀ q : F1PhasePt, g5UnimodAffinePhase M b q = L q + (b, 0)) ∧
      (∀ i : Fin 3, L (Pi.single i 1, 0) = (fun k => M k i, 0)) ∧
      (∀ i : Fin 3, L (0, Pi.single i 1) = (0, fun l => M⁻¹ i l)) := by
    let L1 : F1Coord →L[ℂ] F1Coord := (Matrix.toLin' M).toContinuousLinearMap
    let L2 : F1Coord →L[ℂ] F1Coord := (Matrix.toLin' M⁻¹.transpose).toContinuousLinearMap
    let L : F1PhasePt →L[ℂ] F1PhasePt :=
      (L1.comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
        (L2.comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
    refine ⟨L, fun q => ?_, fun i => ?_, fun i => ?_⟩
    · apply Prod.ext <;> [simp [L, L1, g5UnimodAffinePhase]; simp [L, L2, g5UnimodAffinePhase]]
    · apply Prod.ext
      · funext k; simp [L, L1]
      · funext l; simp [L, L2]
    · apply Prod.ext
      · funext k; simp [L, L1]
      · funext l; simp [L, L2]
  obtain ⟨L, hL_eq, hL_y, hL_p⟩ := hΦ_lin
  have hΦ_ana : AnalyticOnNhd ℂ (g5UnimodAffinePhase M b) Set.univ := fun q _ => by
    have heq : g5UnimodAffinePhase M b = fun z => L z + (b, 0) := funext hL_eq
    rw [heq]; exact (L.analyticAt q).add analyticAt_const
  have hΦ_fderiv : ∀ q : F1PhasePt, HasFDerivAt (g5UnimodAffinePhase M b) L q := fun q => by
    have heq : g5UnimodAffinePhase M b = fun z => L z + (b, 0) := funext hL_eq
    rw [heq]
    have h := (L.hasFDerivAt (x := q)).fun_add (hasFDerivAt_const (b, 0) q)
    rwa [add_zero] at h
  have hDY_comp : ∀ (U_src U_tgt : Set F1PhasePt) (_hOs : IsOpen U_src) (_hOt : IsOpen U_tgt)
      (hΦ : ∀ q ∈ U_tgt, g5UnimodAffinePhase M b q ∈ U_src) (f : F1PhasePt → ℂ)
      (hf : AnalyticOnNhd ℂ f U_src) (i : Fin 3) (q : F1PhasePt) (hq : q ∈ U_tgt),
      f1DY i (fun z => f (g5UnimodAffinePhase M b z)) q =
        ∑ k : Fin 3, M k i * f1DY k f (g5UnimodAffinePhase M b q) := by
    intro U_src U_tgt _ _ hΦ f hf i q hq
    have hdiff_f := (hf _ (hΦ q hq)).differentiableAt
    have hcomp := (hdiff_f.hasFDerivAt.comp q (hΦ_fderiv q)).fderiv
    change fderiv ℂ (f ∘ g5UnimodAffinePhase M b) q (Pi.single i 1, 0) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hL_y i]
    have hv : ((fun k : Fin 3 => M k i), (0 : F1Coord)) =
        ∑ k : Fin 3, M k i • (Pi.single k (1 : ℂ), (0 : F1Coord)) := by
      apply Prod.ext
      · funext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  have hDP_comp : ∀ (U_src U_tgt : Set F1PhasePt) (_hOs : IsOpen U_src) (_hOt : IsOpen U_tgt)
      (hΦ : ∀ q ∈ U_tgt, g5UnimodAffinePhase M b q ∈ U_src) (f : F1PhasePt → ℂ)
      (hf : AnalyticOnNhd ℂ f U_src) (i : Fin 3) (q : F1PhasePt) (hq : q ∈ U_tgt),
      f1DP i (fun z => f (g5UnimodAffinePhase M b z)) q =
        ∑ l : Fin 3, M⁻¹ i l * f1DP l f (g5UnimodAffinePhase M b q) := by
    intro U_src U_tgt _ _ hΦ f hf i q hq
    have hdiff_f := (hf _ (hΦ q hq)).differentiableAt
    have hcomp := (hdiff_f.hasFDerivAt.comp q (hΦ_fderiv q)).fderiv
    change fderiv ℂ (f ∘ g5UnimodAffinePhase M b) q (0, Pi.single i 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hL_p i]
    have hv : ((0 : F1Coord), fun l : Fin 3 => M⁻¹ i l) =
        ∑ l : Fin 3, M⁻¹ i l • ((0 : F1Coord), Pi.single l (1 : ℂ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · funext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  -- Helper: B(n, ·, ·) recursion identity `(n + 1) * B(n + 1, f, g) = ∑ i, B(n, f1DP i f, f1DY i g)`.
  have hB_rec : ∀ (k : ℕ) (U : Set F1PhasePt) (hOU : IsOpen U) (f g : F1PhasePt → ℂ)
      (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (q : F1PhasePt) (hq : q ∈ U),
      ((k + 1 : ℕ) : ℂ) *
          f1MultiSum (k + 1) (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α f q * f1IterY α g q) =
        ∑ i : Fin 3,
          f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1DP i f) q * f1IterY α (f1DY i g) q) := by
    intro k U hOU f g hf hg q hq
    unfold f1MultiSum
    rw [g5a_multiSum_succ_split k (fun a0 a1 a2 =>
      ((f1MultiFact ![a0, a1, a2] : ℂ))⁻¹ * f1IterP ![a0, a1, a2] f q * f1IterY ![a0, a1, a2] g q)]
    rw [Fin.sum_univ_three]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
        have hP := (g5a_f1IterP_succ_dir hOU hf b0 b1 (k - b0 - b1)).1 hq
        have hY := (g5a_f1IterY_succ_dir hOU hg b0 b1 (k - b0 - b1)).1 hq
        rw [hP, hY]
        have hf0 : ((f1MultiFact ![b0 + 1, b1, k - b0 - b1] : ℂ)) =
            ((b0 + 1 : ℕ) : ℂ) * (f1MultiFact ![b0, b1, k - b0 - b1] : ℂ) := by
          simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Nat.factorial_succ, Nat.cast_mul]; ring
        have hne : ((b0 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b0)
        rw [hf0]; field_simp [hne]
      · refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
        have hP := (g5a_f1IterP_succ_dir hOU hf b0 b1 (k - b0 - b1)).2.1 hq
        have hY := (g5a_f1IterY_succ_dir hOU hg b0 b1 (k - b0 - b1)).2.1 hq
        rw [hP, hY]
        have hf1 : ((f1MultiFact ![b0, b1 + 1, k - b0 - b1] : ℂ)) =
            ((b1 + 1 : ℕ) : ℂ) * (f1MultiFact ![b0, b1, k - b0 - b1] : ℂ) := by
          simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Nat.factorial_succ, Nat.cast_mul]; ring
        have hne : ((b1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b1)
        rw [hf1]; field_simp [hne]
    · refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
      have hP := (g5a_f1IterP_succ_dir hOU hf b0 b1 (k - b0 - b1)).2.2 hq
      have hY := (g5a_f1IterY_succ_dir hOU hg b0 b1 (k - b0 - b1)).2.2 hq
      rw [hP, hY]
      have hf2 : ((f1MultiFact ![b0, b1, k - b0 - b1 + 1] : ℂ)) =
          ((k - b0 - b1 + 1 : ℕ) : ℂ) * (f1MultiFact ![b0, b1, k - b0 - b1] : ℂ) := by
        simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Nat.factorial_succ, Nat.cast_mul]; ring
      have hne : ((k - b0 - b1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [hf2]; field_simp [hne]
  -- Helper: B(k, ·, ·) bilinearity on finite Fin 3 sums.
  have hB_bilin : ∀ (k : ℕ) (U : Set F1PhasePt) (hOU : IsOpen U)
      (cF cG : Fin 3 → ℂ) (F G : Fin 3 → F1PhasePt → ℂ),
      (∀ i, AnalyticOnNhd ℂ (F i) U) → (∀ j, AnalyticOnNhd ℂ (G j) U) →
      ∀ q ∈ U,
        f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => ∑ i : Fin 3, cF i * F i z) q *
            f1IterY α (fun z => ∑ j : Fin 3, cG j * G j z) q) =
          ∑ i : Fin 3, ∑ j : Fin 3, (cF i * cG j) *
            f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (F i) q * f1IterY α (G j) q) := by
    intro k U hOU cF cG F G hF hG q hq
    have hsumP : ∀ α : Fin 3 → ℕ,
        f1IterP α (fun z => ∑ i : Fin 3, cF i * F i z) q =
          ∑ i : Fin 3, cF i * f1IterP α (F i) q := by
      intro α
      have h3 : (fun z => ∑ i : Fin 3, cF i * F i z) =
          fun z => (cF 0 * F 0 z + cF 1 * F 1 z) + cF 2 * F 2 z := by
        funext z; simp [Fin.sum_univ_three, add_assoc]
      have hF0 : AnalyticOnNhd ℂ (fun z => cF 0 * F 0 z) U := fun z hz => analyticAt_const.mul (hF 0 z hz)
      have hF1' : AnalyticOnNhd ℂ (fun z => cF 1 * F 1 z) U := fun z hz => analyticAt_const.mul (hF 1 z hz)
      have hF2 : AnalyticOnNhd ℂ (fun z => cF 2 * F 2 z) U := fun z hz => analyticAt_const.mul (hF 2 z hz)
      have hF01 : AnalyticOnNhd ℂ (fun z => cF 0 * F 0 z + cF 1 * F 1 z) U := fun z hz => (hF0 z hz).add (hF1' z hz)
      rw [h3, g5a_f1IterP_add hOU hF01 hF2 α hq]; dsimp only
      rw [g5a_f1IterP_add hOU hF0 hF1' α hq]; dsimp only
      rw [g5a_f1IterP_smul hOU (cF 0) (hF 0) α hq, g5a_f1IterP_smul hOU (cF 1) (hF 1) α hq,
        g5a_f1IterP_smul hOU (cF 2) (hF 2) α hq, Fin.sum_univ_three]
    have hsumY : ∀ α : Fin 3 → ℕ,
        f1IterY α (fun z => ∑ j : Fin 3, cG j * G j z) q =
          ∑ j : Fin 3, cG j * f1IterY α (G j) q := by
      intro α
      have h3 : (fun z => ∑ j : Fin 3, cG j * G j z) =
          fun z => (cG 0 * G 0 z + cG 1 * G 1 z) + cG 2 * G 2 z := by
        funext z; simp [Fin.sum_univ_three, add_assoc]
      have hG0 : AnalyticOnNhd ℂ (fun z => cG 0 * G 0 z) U := fun z hz => analyticAt_const.mul (hG 0 z hz)
      have hG1' : AnalyticOnNhd ℂ (fun z => cG 1 * G 1 z) U := fun z hz => analyticAt_const.mul (hG 1 z hz)
      have hG2 : AnalyticOnNhd ℂ (fun z => cG 2 * G 2 z) U := fun z hz => analyticAt_const.mul (hG 2 z hz)
      have hG01 : AnalyticOnNhd ℂ (fun z => cG 0 * G 0 z + cG 1 * G 1 z) U := fun z hz => (hG0 z hz).add (hG1' z hz)
      rw [h3, g5a_f1IterY_add hOU hG01 hG2 α hq]; dsimp only
      rw [g5a_f1IterY_add hOU hG0 hG1' α hq]; dsimp only
      rw [g5a_f1IterY_smul hOU (cG 0) (hG 0) α hq, g5a_f1IterY_smul hOU (cG 1) (hG 1) α hq,
        g5a_f1IterY_smul hOU (cG 2) (hG 2) α hq, Fin.sum_univ_three]
    unfold f1MultiSum
    simp_rw [hsumP, hsumY, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    ring
  -- Main induction on `n`.
  induction n with
  | zero =>
    intro U_src U_tgt _ _ _ f g _ _ q _
    simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]
  | succ n ih =>
    intro U_src U_tgt hOs hOt hΦ f g hf hg q hq
    have hfΦ : AnalyticOnNhd ℂ (fun z => f (g5UnimodAffinePhase M b z)) U_tgt :=
      fun z hz => (hf _ (hΦ z hz)).comp (hΦ_ana z trivial)
    have hgΦ : AnalyticOnNhd ℂ (fun z => g (g5UnimodAffinePhase M b z)) U_tgt :=
      fun z hz => (hg _ (hΦ z hz)).comp (hΦ_ana z trivial)
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    apply mul_left_cancel₀ hne
    rw [hB_rec n U_tgt hOt _ _ hfΦ hgΦ q hq,
      hB_rec n U_src hOs f g hf hg (g5UnimodAffinePhase M b q) (hΦ q hq)]
    have hterm : ∀ i : Fin 3,
        f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1DP i (fun z => f (g5UnimodAffinePhase M b z))) q *
            f1IterY α (f1DY i (fun z => g (g5UnimodAffinePhase M b z))) q) =
        ∑ l : Fin 3, ∑ k : Fin 3, (M⁻¹ i l * M k i) *
          f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1DP l f) (g5UnimodAffinePhase M b q) *
            f1IterY α (f1DY k g) (g5UnimodAffinePhase M b q)) := by
      intro i
      have hPeq : Set.EqOn (f1DP i (fun z => f (g5UnimodAffinePhase M b z)))
          (fun z => ∑ l : Fin 3, M⁻¹ i l * f1DP l f (g5UnimodAffinePhase M b z)) U_tgt :=
        fun z hz => hDP_comp U_src U_tgt hOs hOt hΦ f hf i z hz
      have hYeq : Set.EqOn (f1DY i (fun z => g (g5UnimodAffinePhase M b z)))
          (fun z => ∑ k : Fin 3, M k i * f1DY k g (g5UnimodAffinePhase M b z)) U_tgt :=
        fun z hz => hDY_comp U_src U_tgt hOs hOt hΦ g hg i z hz
      have hcong : f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1DP i (fun z => f (g5UnimodAffinePhase M b z))) q *
            f1IterY α (f1DY i (fun z => g (g5UnimodAffinePhase M b z))) q) =
          f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (fun z => ∑ l : Fin 3, M⁻¹ i l * f1DP l f (g5UnimodAffinePhase M b z)) q *
            f1IterY α (fun z => ∑ k : Fin 3, M k i * f1DY k g (g5UnimodAffinePhase M b z)) q) := by
        unfold f1MultiSum
        refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        have h1 : f1IterP ![a0, a1, n - a0 - a1] (f1DP i (fun z => f (g5UnimodAffinePhase M b z))) q =
            f1IterP ![a0, a1, n - a0 - a1] (fun z => ∑ l : Fin 3, M⁻¹ i l * f1DP l f (g5UnimodAffinePhase M b z)) q :=
          g5a_dirD_iter_congr hOt (0, Pi.single 2 1) (n - a0 - a1)
            (g5a_dirD_iter_congr hOt (0, Pi.single 1 1) a1 (g5a_dirD_iter_congr hOt (0, Pi.single 0 1) a0 hPeq)) hq
        have h2 : f1IterY ![a0, a1, n - a0 - a1] (f1DY i (fun z => g (g5UnimodAffinePhase M b z))) q =
            f1IterY ![a0, a1, n - a0 - a1] (fun z => ∑ k : Fin 3, M k i * f1DY k g (g5UnimodAffinePhase M b z)) q :=
          g5a_dirD_iter_congr hOt (Pi.single 2 1, 0) (n - a0 - a1)
            (g5a_dirD_iter_congr hOt (Pi.single 1 1, 0) a1 (g5a_dirD_iter_congr hOt (Pi.single 0 1, 0) a0 hYeq)) hq
        exact congrArg₂ (· * ·) (congrArg _ h1) h2
      rw [hcong, hB_bilin n U_tgt hOt (fun l => M⁻¹ i l) (fun k => M k i)
        (fun l z => f1DP l f (g5UnimodAffinePhase M b z))
        (fun k z => f1DY k g (g5UnimodAffinePhase M b z))
        (fun l z hz => (g5a_dirD_analyticOnNhd (0, Pi.single l 1) hf _ (hΦ z hz)).comp (hΦ_ana z trivial))
        (fun k z hz => (g5a_dirD_analyticOnNhd (Pi.single k 1, 0) hg _ (hΦ z hz)).comp (hΦ_ana z trivial))
        q hq]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      rw [ih U_src U_tgt hOs hOt hΦ (f1DP l f) (f1DY k g)
        (g5a_dirD_analyticOnNhd _ hf) (g5a_dirD_analyticOnNhd _ hg) q hq]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => rfl)
    calc (∑ l : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, (M⁻¹ i l * M k i) *
            f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1DP l f) (g5UnimodAffinePhase M b q) *
              f1IterY α (f1DY k g) (g5UnimodAffinePhase M b q)))
        = ∑ l : Fin 3, ∑ k : Fin 3, (∑ i : Fin 3, M k i * M⁻¹ i l) *
            f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1DP l f) (g5UnimodAffinePhase M b q) *
              f1IterY α (f1DY k g) (g5UnimodAffinePhase M b q)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ l : Fin 3, ∑ k : Fin 3, (if k = l then (1 : ℂ) else 0) *
            f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1DP l f) (g5UnimodAffinePhase M b q) *
              f1IterY α (f1DY k g) (g5UnimodAffinePhase M b q)) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          have hkl : (∑ i : Fin 3, M k i * M⁻¹ i l) = if k = l then (1 : ℂ) else 0 := by
            have h := congrArg (fun N : Matrix (Fin 3) (Fin 3) ℂ => N k l) hMinv
            simpa [Matrix.mul_apply, Matrix.one_apply] using h
          rw [hkl]
      _ = ∑ l : Fin 3, f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1DP l f) (g5UnimodAffinePhase M b q) *
            f1IterY α (f1DY l g) (g5UnimodAffinePhase M b q)) := by
          refine Finset.sum_congr rfl fun l _ => by simp

private theorem g5a_unimodAffine_adjdiff_inv (M : Matrix (Fin 3) (Fin 3) ℂ) (b : F1Coord)
    (hdet : M.det = 1) (n : ℕ) :
    ∀ (U_src U_tgt : Set F1PhasePt), IsOpen U_src → IsOpen U_tgt →
      (∀ q ∈ U_tgt, g5UnimodAffinePhase M b q ∈ U_src) →
      ∀ (f : F1PhasePt → ℂ), AnalyticOnNhd ℂ f U_src →
        ∀ q ∈ U_tgt,
          f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1IterY α (fun z => f (g5UnimodAffinePhase M b z))) q) =
            f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1IterY α f) (g5UnimodAffinePhase M b q)) := by
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (by rw [hdet]; exact isUnit_one)
  have hΦ_lin : ∃ (L : F1PhasePt →L[ℂ] F1PhasePt),
      (∀ q : F1PhasePt, g5UnimodAffinePhase M b q = L q + (b, 0)) ∧
      (∀ i : Fin 3, L (Pi.single i 1, 0) = (fun k => M k i, 0)) ∧
      (∀ i : Fin 3, L (0, Pi.single i 1) = (0, fun l => M⁻¹ i l)) := by
    let L1 : F1Coord →L[ℂ] F1Coord := (Matrix.toLin' M).toContinuousLinearMap
    let L2 : F1Coord →L[ℂ] F1Coord := (Matrix.toLin' M⁻¹.transpose).toContinuousLinearMap
    let L : F1PhasePt →L[ℂ] F1PhasePt :=
      (L1.comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
        (L2.comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
    refine ⟨L, fun q => ?_, fun i => ?_, fun i => ?_⟩
    · apply Prod.ext <;> [simp [L, L1, g5UnimodAffinePhase]; simp [L, L2, g5UnimodAffinePhase]]
    · apply Prod.ext
      · funext k; simp [L, L1]
      · funext l; simp [L, L2]
    · apply Prod.ext
      · funext k; simp [L, L1]
      · funext l; simp [L, L2]
  obtain ⟨L, hL_eq, hL_y, hL_p⟩ := hΦ_lin
  have hΦ_ana : AnalyticOnNhd ℂ (g5UnimodAffinePhase M b) Set.univ := fun q _ => by
    have heq : g5UnimodAffinePhase M b = fun z => L z + (b, 0) := funext hL_eq
    rw [heq]; exact (L.analyticAt q).add analyticAt_const
  have hΦ_fderiv : ∀ q : F1PhasePt, HasFDerivAt (g5UnimodAffinePhase M b) L q := fun q => by
    have heq : g5UnimodAffinePhase M b = fun z => L z + (b, 0) := funext hL_eq
    rw [heq]
    have h := (L.hasFDerivAt (x := q)).fun_add (hasFDerivAt_const (b, 0) q)
    rwa [add_zero] at h
  have hDY_comp : ∀ (U_src U_tgt : Set F1PhasePt) (_hOs : IsOpen U_src) (_hOt : IsOpen U_tgt)
      (hΦ : ∀ q ∈ U_tgt, g5UnimodAffinePhase M b q ∈ U_src) (f : F1PhasePt → ℂ)
      (hf : AnalyticOnNhd ℂ f U_src) (i : Fin 3) (q : F1PhasePt) (hq : q ∈ U_tgt),
      f1DY i (fun z => f (g5UnimodAffinePhase M b z)) q =
        ∑ k : Fin 3, M k i * f1DY k f (g5UnimodAffinePhase M b q) := by
    intro U_src U_tgt _ _ hΦ f hf i q hq
    have hdiff_f := (hf _ (hΦ q hq)).differentiableAt
    have hcomp := (hdiff_f.hasFDerivAt.comp q (hΦ_fderiv q)).fderiv
    change fderiv ℂ (f ∘ g5UnimodAffinePhase M b) q (Pi.single i 1, 0) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hL_y i]
    have hv : ((fun k : Fin 3 => M k i), (0 : F1Coord)) =
        ∑ k : Fin 3, M k i • (Pi.single k (1 : ℂ), (0 : F1Coord)) := by
      apply Prod.ext
      · funext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  have hDP_comp : ∀ (U_src U_tgt : Set F1PhasePt) (_hOs : IsOpen U_src) (_hOt : IsOpen U_tgt)
      (hΦ : ∀ q ∈ U_tgt, g5UnimodAffinePhase M b q ∈ U_src) (f : F1PhasePt → ℂ)
      (hf : AnalyticOnNhd ℂ f U_src) (i : Fin 3) (q : F1PhasePt) (hq : q ∈ U_tgt),
      f1DP i (fun z => f (g5UnimodAffinePhase M b z)) q =
        ∑ l : Fin 3, M⁻¹ i l * f1DP l f (g5UnimodAffinePhase M b q) := by
    intro U_src U_tgt _ _ hΦ f hf i q hq
    have hdiff_f := (hf _ (hΦ q hq)).differentiableAt
    have hcomp := (hdiff_f.hasFDerivAt.comp q (hΦ_fderiv q)).fderiv
    change fderiv ℂ (f ∘ g5UnimodAffinePhase M b) q (0, Pi.single i 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, hL_p i]
    have hv : ((0 : F1Coord), fun l : Fin 3 => M⁻¹ i l) =
        ∑ l : Fin 3, M⁻¹ i l • ((0 : F1Coord), Pi.single l (1 : ℂ)) := by
      apply Prod.ext
      · simp [Prod.fst_sum]
      · funext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul]; rfl
  have hIterY_DP_comm : ∀ (U : Set F1PhasePt) (hOU : IsOpen U) (f : F1PhasePt → ℂ)
      (hf : AnalyticOnNhd ℂ f U) (α : Fin 3 → ℕ) (i : Fin 3),
      Set.EqOn (f1IterY α (f1DP i f)) (f1DP i (f1IterY α f)) U := by
    intro U hOU f hf α i
    have h0 := g5a_dirD_iter_comm (Pi.single 0 1, 0) (0, Pi.single i 1) (α 0) hOU hf
    have h0a := g5a_dirD_iter_analyticOnNhd (Pi.single 0 1, 0) (α 0) hf
    have h1 := g5a_dirD_iter_comm (Pi.single 1 1, 0) (0, Pi.single i 1) (α 1) hOU h0a
    have h1a := g5a_dirD_iter_analyticOnNhd (Pi.single 1 1, 0) (α 1) h0a
    have h2 := g5a_dirD_iter_comm (Pi.single 2 1, 0) (0, Pi.single i 1) (α 2) hOU h1a
    intro q hq
    exact (g5a_dirD_iter_congr hOU (Pi.single 2 1, 0) (α 2)
      (fun z hz => (g5a_dirD_iter_congr hOU (Pi.single 1 1, 0) (α 1) h0 hz).trans (h1 hz)) hq).trans (h2 hq)
  have hA_rec : ∀ (k : ℕ) (U : Set F1PhasePt) (hOU : IsOpen U) (f : F1PhasePt → ℂ)
      (hf : AnalyticOnNhd ℂ f U) (q : F1PhasePt) (hq : q ∈ U),
      ((k + 1 : ℕ) : ℂ) *
          f1MultiSum (k + 1) (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α f) q) =
        ∑ i : Fin 3,
          f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (f1DP i (f1DY i f))) q) := by
    intro k U hOU f hf q hq
    have hPcongr : ∀ (α : Fin 3 → ℕ) {g1 g2 : F1PhasePt → ℂ},
        Set.EqOn g1 g2 U → Set.EqOn (f1IterP α g1) (f1IterP α g2) U := fun α _ _ h =>
      g5a_dirD_iter_congr hOU (0, Pi.single 2 1) (α 2)
        (g5a_dirD_iter_congr hOU (0, Pi.single 1 1) (α 1) (g5a_dirD_iter_congr hOU (0, Pi.single 0 1) (α 0) h))
    unfold f1MultiSum
    rw [g5a_multiSum_succ_split k (fun a0 a1 a2 =>
      ((f1MultiFact ![a0, a1, a2] : ℂ))⁻¹ * f1IterP ![a0, a1, a2] (f1IterY ![a0, a1, a2] f) q)]
    rw [Fin.sum_univ_three]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
        have hY := (g5a_f1IterY_succ_dir hOU hf b0 b1 (k - b0 - b1)).1
        have hP := (g5a_f1IterP_succ_dir hOU (g5a_f1IterY_analytic hf ![b0 + 1, b1, k - b0 - b1]) b0 b1 (k - b0 - b1)).1 hq
        have hC := hIterY_DP_comm U hOU (f1DY 0 f) (g5a_dirD_analyticOnNhd _ hf) ![b0, b1, k - b0 - b1] 0
        have hstep : f1IterP ![b0 + 1, b1, k - b0 - b1] (f1IterY ![b0 + 1, b1, k - b0 - b1] f) q =
            f1IterP ![b0, b1, k - b0 - b1] (f1IterY ![b0, b1, k - b0 - b1] (f1DP 0 (f1DY 0 f))) q := by
          have hD0 : Set.EqOn (f1DP 0 (f1IterY ![b0 + 1, b1, k - b0 - b1] f))
              (f1IterY ![b0, b1, k - b0 - b1] (f1DP 0 (f1DY 0 f))) U :=
            fun z hz => (g5a_dirD_congr hOU (0, Pi.single 0 1) hY hz).trans (hC hz).symm
          rw [hP, hPcongr ![b0, b1, k - b0 - b1] hD0 hq]
        rw [hstep]
        have hf0 : ((f1MultiFact ![b0 + 1, b1, k - b0 - b1] : ℂ)) =
            ((b0 + 1 : ℕ) : ℂ) * (f1MultiFact ![b0, b1, k - b0 - b1] : ℂ) := by
          simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Nat.factorial_succ, Nat.cast_mul]; ring
        have hne : ((b0 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b0)
        rw [hf0]; field_simp [hne]
      · refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
        have hY := (g5a_f1IterY_succ_dir hOU hf b0 b1 (k - b0 - b1)).2.1
        have hP := (g5a_f1IterP_succ_dir hOU (g5a_f1IterY_analytic hf ![b0, b1 + 1, k - b0 - b1]) b0 b1 (k - b0 - b1)).2.1 hq
        have hC := hIterY_DP_comm U hOU (f1DY 1 f) (g5a_dirD_analyticOnNhd _ hf) ![b0, b1, k - b0 - b1] 1
        have hstep : f1IterP ![b0, b1 + 1, k - b0 - b1] (f1IterY ![b0, b1 + 1, k - b0 - b1] f) q =
            f1IterP ![b0, b1, k - b0 - b1] (f1IterY ![b0, b1, k - b0 - b1] (f1DP 1 (f1DY 1 f))) q := by
          have hD1 : Set.EqOn (f1DP 1 (f1IterY ![b0, b1 + 1, k - b0 - b1] f))
              (f1IterY ![b0, b1, k - b0 - b1] (f1DP 1 (f1DY 1 f))) U :=
            fun z hz => (g5a_dirD_congr hOU (0, Pi.single 1 1) hY hz).trans (hC hz).symm
          rw [hP, hPcongr ![b0, b1, k - b0 - b1] hD1 hq]
        rw [hstep]
        have hf1 : ((f1MultiFact ![b0, b1 + 1, k - b0 - b1] : ℂ)) =
            ((b1 + 1 : ℕ) : ℂ) * (f1MultiFact ![b0, b1, k - b0 - b1] : ℂ) := by
          simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Nat.factorial_succ, Nat.cast_mul]; ring
        have hne : ((b1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b1)
        rw [hf1]; field_simp [hne]
    · refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => ?_
      have hY := (g5a_f1IterY_succ_dir hOU hf b0 b1 (k - b0 - b1)).2.2
      have hP := (g5a_f1IterP_succ_dir hOU (g5a_f1IterY_analytic hf ![b0, b1, k - b0 - b1 + 1]) b0 b1 (k - b0 - b1)).2.2 hq
      have hC := hIterY_DP_comm U hOU (f1DY 2 f) (g5a_dirD_analyticOnNhd _ hf) ![b0, b1, k - b0 - b1] 2
      have hstep : f1IterP ![b0, b1, k - b0 - b1 + 1] (f1IterY ![b0, b1, k - b0 - b1 + 1] f) q =
          f1IterP ![b0, b1, k - b0 - b1] (f1IterY ![b0, b1, k - b0 - b1] (f1DP 2 (f1DY 2 f))) q := by
        have hD2 : Set.EqOn (f1DP 2 (f1IterY ![b0, b1, k - b0 - b1 + 1] f))
            (f1IterY ![b0, b1, k - b0 - b1] (f1DP 2 (f1DY 2 f))) U :=
          fun z hz => (g5a_dirD_congr hOU (0, Pi.single 2 1) hY hz).trans (hC hz).symm
        rw [hP, hPcongr ![b0, b1, k - b0 - b1] hD2 hq]
      rw [hstep]
      have hf2 : ((f1MultiFact ![b0, b1, k - b0 - b1 + 1] : ℂ)) =
          ((k - b0 - b1 + 1 : ℕ) : ℂ) * (f1MultiFact ![b0, b1, k - b0 - b1] : ℂ) := by
        simp only [f1MultiFact, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Nat.factorial_succ, Nat.cast_mul]; ring
      have hne : ((k - b0 - b1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [hf2]; field_simp [hne]
  have hA_lin3 : ∀ (k : ℕ) (U : Set F1PhasePt) (hOU : IsOpen U) (c : Fin 3 → ℂ)
      (F : Fin 3 → F1PhasePt → ℂ) (hF : ∀ i, AnalyticOnNhd ℂ (F i) U) (q : F1PhasePt) (hq : q ∈ U),
      f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (fun z => ∑ i : Fin 3, c i * F i z)) q) =
        ∑ i : Fin 3, c i *
          f1MultiSum k (fun α => ((f1MultiFact α : ℂ))⁻¹ * f1IterP α (f1IterY α (F i)) q) := by
    intro k U hOU c F hF q hq
    have hPcongr : ∀ (α : Fin 3 → ℕ) {g1 g2 : F1PhasePt → ℂ},
        Set.EqOn g1 g2 U → Set.EqOn (f1IterP α g1) (f1IterP α g2) U := fun α _ _ h =>
      g5a_dirD_iter_congr hOU (0, Pi.single 2 1) (α 2)
        (g5a_dirD_iter_congr hOU (0, Pi.single 1 1) (α 1) (g5a_dirD_iter_congr hOU (0, Pi.single 0 1) (α 0) h))
    have hsum : ∀ α : Fin 3 → ℕ,
        f1IterP α (f1IterY α (fun z => ∑ i : Fin 3, c i * F i z)) q =
          ∑ i : Fin 3, c i * f1IterP α (f1IterY α (F i)) q := by
      intro α
      have hF0 : AnalyticOnNhd ℂ (fun z => c 0 * F 0 z) U := fun z hz => analyticAt_const.mul (hF 0 z hz)
      have hF1' : AnalyticOnNhd ℂ (fun z => c 1 * F 1 z) U := fun z hz => analyticAt_const.mul (hF 1 z hz)
      have hF2 : AnalyticOnNhd ℂ (fun z => c 2 * F 2 z) U := fun z hz => analyticAt_const.mul (hF 2 z hz)
      have hF01 : AnalyticOnNhd ℂ (fun z => c 0 * F 0 z + c 1 * F 1 z) U := fun z hz => (hF0 z hz).add (hF1' z hz)
      have hY3 : Set.EqOn (f1IterY α (fun z => ∑ i : Fin 3, c i * F i z))
          (fun z => (c 0 * f1IterY α (F 0) z + c 1 * f1IterY α (F 1) z) + c 2 * f1IterY α (F 2) z) U := by
        intro z hz
        have h3 : (fun w => ∑ i : Fin 3, c i * F i w) =
            fun w => (c 0 * F 0 w + c 1 * F 1 w) + c 2 * F 2 w := by
          funext w; simp [Fin.sum_univ_three, add_assoc]
        rw [h3, g5a_f1IterY_add hOU hF01 hF2 α hz]; dsimp only
        rw [g5a_f1IterY_add hOU hF0 hF1' α hz]; dsimp only
        rw [g5a_f1IterY_smul hOU (c 0) (hF 0) α hz, g5a_f1IterY_smul hOU (c 1) (hF 1) α hz,
          g5a_f1IterY_smul hOU (c 2) (hF 2) α hz]
      have hY0 : AnalyticOnNhd ℂ (fun z => c 0 * f1IterY α (F 0) z) U :=
        fun z hz => analyticAt_const.mul (g5a_f1IterY_analytic (hF 0) α z hz)
      have hY1' : AnalyticOnNhd ℂ (fun z => c 1 * f1IterY α (F 1) z) U :=
        fun z hz => analyticAt_const.mul (g5a_f1IterY_analytic (hF 1) α z hz)
      have hY2 : AnalyticOnNhd ℂ (fun z => c 2 * f1IterY α (F 2) z) U :=
        fun z hz => analyticAt_const.mul (g5a_f1IterY_analytic (hF 2) α z hz)
      have hY01 : AnalyticOnNhd ℂ (fun z => c 0 * f1IterY α (F 0) z + c 1 * f1IterY α (F 1) z) U :=
        fun z hz => (hY0 z hz).add (hY1' z hz)
      rw [hPcongr α hY3 hq, g5a_f1IterP_add hOU hY01 hY2 α hq]; dsimp only
      rw [g5a_f1IterP_add hOU hY0 hY1' α hq]; dsimp only
      rw [g5a_f1IterP_smul hOU (c 0) (g5a_f1IterY_analytic (hF 0) α) α hq,
        g5a_f1IterP_smul hOU (c 1) (g5a_f1IterY_analytic (hF 1) α) α hq,
        g5a_f1IterP_smul hOU (c 2) (g5a_f1IterY_analytic (hF 2) α) α hq, Fin.sum_univ_three]
    unfold f1MultiSum
    simp_rw [hsum, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    ring
  induction n with
  | zero =>
    intro U_src U_tgt _ _ _ f _ q _
    simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]
  | succ n ih =>
    intro U_src U_tgt hOs hOt hΦ f hf q hq
    have hfΦ : AnalyticOnNhd ℂ (fun z => f (g5UnimodAffinePhase M b z)) U_tgt :=
      fun z hz => (hf _ (hΦ z hz)).comp (hΦ_ana z trivial)
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    apply mul_left_cancel₀ hne
    rw [hA_rec n U_tgt hOt _ hfΦ q hq,
      hA_rec n U_src hOs f hf (g5UnimodAffinePhase M b q) (hΦ q hq)]
    have hterm : ∀ i : Fin 3,
        f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (f1DP i (f1DY i (fun z => f (g5UnimodAffinePhase M b z))))) q) =
        ∑ k : Fin 3, ∑ l : Fin 3, (M k i * M⁻¹ i l) *
          f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (f1DP l (f1DY k f))) (g5UnimodAffinePhase M b q)) := by
      intro i
      have hDYeq : Set.EqOn (f1DY i (fun z => f (g5UnimodAffinePhase M b z)))
          (fun z => ∑ k : Fin 3, M k i * f1DY k f (g5UnimodAffinePhase M b z)) U_tgt :=
        fun z hz => hDY_comp U_src U_tgt hOs hOt hΦ f hf i z hz
      have hDPDYeq : Set.EqOn (f1DP i (f1DY i (fun z => f (g5UnimodAffinePhase M b z))))
          (fun z => ∑ k : Fin 3, M k i * (∑ l : Fin 3, M⁻¹ i l *
            f1DP l (f1DY k f) (g5UnimodAffinePhase M b z))) U_tgt := by
        intro z hz
        have h1 : f1DP i (f1DY i (fun w => f (g5UnimodAffinePhase M b w))) z =
            f1DP i (fun w => ∑ k : Fin 3, M k i * f1DY k f (g5UnimodAffinePhase M b w)) z :=
          g5a_dirD_congr hOt (0, Pi.single i 1) hDYeq hz
        rw [h1]
        have h3 : (fun w => ∑ k : Fin 3, M k i * f1DY k f (g5UnimodAffinePhase M b w)) =
            fun w => (M 0 i * f1DY 0 f (g5UnimodAffinePhase M b w) +
              M 1 i * f1DY 1 f (g5UnimodAffinePhase M b w)) +
              M 2 i * f1DY 2 f (g5UnimodAffinePhase M b w) := by
          funext w; simp [Fin.sum_univ_three, add_assoc]
        have ha : ∀ k : Fin 3, AnalyticOnNhd ℂ (fun w => f1DY k f (g5UnimodAffinePhase M b w)) U_tgt :=
          fun k w hw => (g5a_dirD_analyticOnNhd (Pi.single k 1, 0) hf _ (hΦ w hw)).comp (hΦ_ana w trivial)
        have hM0 : AnalyticOnNhd ℂ (fun w => M 0 i * f1DY 0 f (g5UnimodAffinePhase M b w)) U_tgt :=
          fun w hw => analyticAt_const.mul (ha 0 w hw)
        have hM1 : AnalyticOnNhd ℂ (fun w => M 1 i * f1DY 1 f (g5UnimodAffinePhase M b w)) U_tgt :=
          fun w hw => analyticAt_const.mul (ha 1 w hw)
        have hM2 : AnalyticOnNhd ℂ (fun w => M 2 i * f1DY 2 f (g5UnimodAffinePhase M b w)) U_tgt :=
          fun w hw => analyticAt_const.mul (ha 2 w hw)
        have hM01 : AnalyticOnNhd ℂ (fun w => M 0 i * f1DY 0 f (g5UnimodAffinePhase M b w) +
            M 1 i * f1DY 1 f (g5UnimodAffinePhase M b w)) U_tgt :=
          fun w hw => (hM0 w hw).add (hM1 w hw)
        rw [h3]
        change fderiv ℂ _ z (0, Pi.single i 1) = _
        rw [fderiv_fun_add ((hM01 z hz).differentiableAt) ((hM2 z hz).differentiableAt),
            fderiv_fun_add ((hM0 z hz).differentiableAt) ((hM1 z hz).differentiableAt),
            fderiv_const_mul ((ha 0 z hz).differentiableAt),
            fderiv_const_mul ((ha 1 z hz).differentiableAt),
            fderiv_const_mul ((ha 2 z hz).differentiableAt)]
        simp only [Fin.sum_univ_three]
        change M 0 i * f1DP i (fun w => f1DY 0 f (g5UnimodAffinePhase M b w)) z +
            M 1 i * f1DP i (fun w => f1DY 1 f (g5UnimodAffinePhase M b w)) z +
            M 2 i * f1DP i (fun w => f1DY 2 f (g5UnimodAffinePhase M b w)) z = _
        rw [hDP_comp U_src U_tgt hOs hOt hΦ (f1DY 0 f) (g5a_dirD_analyticOnNhd _ hf) i z hz,
          hDP_comp U_src U_tgt hOs hOt hΦ (f1DY 1 f) (g5a_dirD_analyticOnNhd _ hf) i z hz,
          hDP_comp U_src U_tgt hOs hOt hΦ (f1DY 2 f) (g5a_dirD_analyticOnNhd _ hf) i z hz]
        simp only [Fin.sum_univ_three]
      have hcong : f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (f1DP i (f1DY i (fun z => f (g5UnimodAffinePhase M b z))))) q) =
          f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (fun z => ∑ k : Fin 3, M k i *
              (∑ l : Fin 3, M⁻¹ i l * f1DP l (f1DY k f) (g5UnimodAffinePhase M b z)))) q) := by
        unfold f1MultiSum
        refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
        have hY := g5a_dirD_iter_congr hOt (Pi.single 2 1, 0) (n - a0 - a1)
          (g5a_dirD_iter_congr hOt (Pi.single 1 1, 0) a1 (g5a_dirD_iter_congr hOt (Pi.single 0 1, 0) a0 hDPDYeq))
        have hP : f1IterP ![a0, a1, n - a0 - a1]
              (f1IterY ![a0, a1, n - a0 - a1] (f1DP i (f1DY i (fun z => f (g5UnimodAffinePhase M b z))))) q =
            f1IterP ![a0, a1, n - a0 - a1]
              (f1IterY ![a0, a1, n - a0 - a1] (fun z => ∑ k : Fin 3, M k i *
                (∑ l : Fin 3, M⁻¹ i l * f1DP l (f1DY k f) (g5UnimodAffinePhase M b z)))) q :=
          g5a_dirD_iter_congr hOt (0, Pi.single 2 1) (n - a0 - a1)
            (g5a_dirD_iter_congr hOt (0, Pi.single 1 1) a1 (g5a_dirD_iter_congr hOt (0, Pi.single 0 1) a0 hY)) hq
        exact congrArg _ hP
      rw [hcong, hA_lin3 n U_tgt hOt (fun k => M k i)
        (fun k z => ∑ l : Fin 3, M⁻¹ i l * f1DP l (f1DY k f) (g5UnimodAffinePhase M b z))
        (fun k => Finset.analyticOnNhd_fun_sum _ fun l _ => analyticOnNhd_const.mul fun z hz =>
          (g5a_dirD_analyticOnNhd _ (g5a_dirD_analyticOnNhd _ hf) _ (hΦ z hz)).comp (hΦ_ana z trivial))
        q hq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hA_lin3 n U_tgt hOt (fun l => M⁻¹ i l)
        (fun l z => f1DP l (f1DY k f) (g5UnimodAffinePhase M b z))
        (fun l z hz => (g5a_dirD_analyticOnNhd _ (g5a_dirD_analyticOnNhd _ hf) _ (hΦ z hz)).comp (hΦ_ana z trivial))
        q hq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ih U_src U_tgt hOs hOt hΦ (f1DP l (f1DY k f))
        (g5a_dirD_analyticOnNhd _ (g5a_dirD_analyticOnNhd _ hf)) q hq, ← mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    calc (∑ k : Fin 3, ∑ i : Fin 3, ∑ l : Fin 3, (M k i * M⁻¹ i l) *
            f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1IterY α (f1DP l (f1DY k f))) (g5UnimodAffinePhase M b q)))
        = ∑ k : Fin 3, ∑ l : Fin 3, (∑ i : Fin 3, M k i * M⁻¹ i l) *
            f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1IterY α (f1DP l (f1DY k f))) (g5UnimodAffinePhase M b q)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ k : Fin 3, ∑ l : Fin 3, (if k = l then (1 : ℂ) else 0) *
            f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
              f1IterP α (f1IterY α (f1DP l (f1DY k f))) (g5UnimodAffinePhase M b q)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          have hkl : (∑ i : Fin 3, M k i * M⁻¹ i l) = if k = l then (1 : ℂ) else 0 := by
            have h := congrArg (fun N : Matrix (Fin 3) (Fin 3) ℂ => N k l) hMinv
            simpa [Matrix.mul_apply, Matrix.one_apply] using h
          rw [hkl]
      _ = ∑ k : Fin 3, f1MultiSum n (fun α => ((f1MultiFact α : ℂ))⁻¹ *
            f1IterP α (f1IterY α (f1DP k (f1DY k f))) (g5UnimodAffinePhase M b q)) := by
          refine Finset.sum_congr rfl fun k _ => by simp

private theorem g5a_unimodAffineOpLift_props (M : Matrix (Fin 3) (Fin 3) ℂ) (b : F1Coord)
    (U_src U_tgt : Set F1PhasePt) (hdet : M.det = 1)
    (hOs : IsOpen U_src) (hCs : f1IsConic U_src) (hOt : IsOpen U_tgt) (hCt : f1IsConic U_tgt)
    (hΦ : ∀ q ∈ U_tgt, g5UnimodAffinePhase M b q ∈ U_src) :
    g5IsSheafLocalOpMap U_src U_tgt (g5UnimodAffineOpLift M b) (g5UnimodAffinePhase M b) ∧
    f4IsAnalyticLocalOpMap U_src U_tgt (g5UnimodAffineOpLift M b)
      (f4ClassicalPullback (g5UnimodAffinePhase M b)) ∧
    (∀ q : F1PhasePt,
      g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) (g5UnimodAffinePhase M b q) = q ∧
      g5UnimodAffinePhase M b (g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) q) = q) ∧
    (∀ P : F1ZSym,
      g5UnimodAffineOpLift M⁻¹ (-(M⁻¹.mulVec b)) (g5UnimodAffineOpLift M b P) = P ∧
      g5UnimodAffineOpLift M b (g5UnimodAffineOpLift M⁻¹ (-(M⁻¹.mulVec b)) P) = P) := by
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (by rw [hdet]; exact isUnit_one)
  have hMlinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (by rw [hdet]; exact isUnit_one)
  have hMinv_inv : M⁻¹⁻¹ = M := Matrix.nonsing_inv_nonsing_inv M (by rw [hdet]; exact isUnit_one)
  have hΦ_ana : AnalyticOnNhd ℂ (g5UnimodAffinePhase M b) Set.univ := by
    let L1 : F1Coord →L[ℂ] F1Coord := (Matrix.toLin' M).toContinuousLinearMap
    let L2 : F1Coord →L[ℂ] F1Coord := (Matrix.toLin' M⁻¹.transpose).toContinuousLinearMap
    let L : F1PhasePt →L[ℂ] F1PhasePt :=
      (L1.comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
        (L2.comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))
    have hEq : g5UnimodAffinePhase M b = fun q => L q + (b, 0) := by
      funext q; apply Prod.ext <;> [simp [L, L1, g5UnimodAffinePhase]; simp [L, L2, g5UnimodAffinePhase]]
    rw [hEq]; exact fun q _ => (L.analyticAt q).add analyticAt_const
  have hΦ_cont : Continuous (g5UnimodAffinePhase M b) :=
    continuous_iff_continuousAt.mpr fun q => (hΦ_ana q trivial).continuousAt
  have hLocal : ∀ (A B : Set F1PhasePt), IsOpen A → f1IsConic A → IsOpen B → f1IsConic B →
      (∀ q ∈ B, g5UnimodAffinePhase M b q ∈ A) →
      f1IsLocalOpMap A B (g5UnimodAffineOpLift M b) (f4ClassicalPullback (g5UnimodAffinePhase M b)) := by
    intro A B hOA hCA hOB hCB hAB
    refine ⟨fun P Q hPQ d q hq => hPQ d _ (hAB q hq),
      fun d q hq => by simp [g5UnimodAffineOpLift, f1ZOne, f1OfDrop, f1DropOne],
      fun P Q d q hq => rfl, fun c P d q hq => rfl, ?_, ?_, ?_⟩
    · intro m P hP
      refine ⟨⟨fun d hd q hq => hP.1 d hd _ (hAB q hq), hOB, hCB, fun r => ?_, fun K hK hKB => ?_⟩,
        fun q _ => rfl⟩
      · refine ⟨fun q hq => ((hP.2.2.2.1 r).1 _ (hAB q hq)).comp (hΦ_ana q trivial), fun q hq c hc => ?_⟩
        change P (m - r) (M.mulVec q.1 + b) (M⁻¹.transpose.mulVec (c • q.2)) = _
        rw [Matrix.mulVec_smul]
        exact (hP.2.2.2.1 r).2 (g5UnimodAffinePhase M b q) (hAB q hq) c hc
      · obtain ⟨M_b, A_b, hMb, hAb, hG⟩ := hP.2.2.2.2 (g5UnimodAffinePhase M b '' K)
          (hK.image hΦ_cont) (Set.image_subset_iff.mpr fun q hq => hAB q (hKB hq))
        exact ⟨M_b, A_b, hMb, hAb, fun r q hq => hG r _ ⟨q, hq, rfl⟩⟩
    · intro m n P Q hP hQ d q hq
      unfold g5UnimodAffineOpLift f1ZProd f1OfDrop
      split_ifs with hd
      · unfold f1DropProd
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        have hEq := g5a_unimodAffine_bidiff_inv M b hdet ((m + n - d).toNat - r - s) A B hOA hOB hAB
          (f1Piece (f1ToDrop m P) r) (f1Piece (f1ToDrop n Q) s) (hP.2.2.2.1 r).1 (hQ.2.2.2.1 s).1 q hq
        exact hEq.symm
      · rfl
    · intro m P hP d q hq
      change f1ZAdjoint m P d (g5UnimodAffinePhase M b q).1 (g5UnimodAffinePhase M b q).2 =
        f1ZAdjoint m (g5UnimodAffineOpLift M b P) d q.1 q.2
      unfold f1ZAdjoint f1OfDrop
      split_ifs with hd
      · unfold f1DropAdjoint
        refine Finset.sum_congr rfl fun r _ => ?_
        have hneg_ana : AnalyticOnNhd ℂ (f1NegMom (f1Piece (f1ToDrop m P) r)) A := fun z hz => by
          have hz' : (z.1, -z.2) ∈ A := by
            simpa [neg_one_smul] using hCA z hz (-1) (by norm_num)
          exact ((hP.2.2.2.1 r).1 (z.1, -z.2) hz').comp
            (f := fun w : F1PhasePt => (w.1, -w.2))
            (analyticAt_fst.prod analyticAt_snd.neg)
        have hcomm : f1NegMom (f1Piece (f1ToDrop m (g5UnimodAffineOpLift M b P)) r) =
            fun z => f1NegMom (f1Piece (f1ToDrop m P) r) (g5UnimodAffinePhase M b z) := by
          funext z
          simp [f1NegMom, f1Piece, f1ToDrop, g5UnimodAffineOpLift, g5UnimodAffinePhase, Matrix.mulVec_neg]
        rw [hcomm]
        exact (g5a_unimodAffine_adjdiff_inv M b hdet ((m - d).toNat - r) A B hOA hOB hAB
          (f1NegMom (f1Piece (f1ToDrop m P) r)) hneg_ana q hq).symm
      · rfl
  have hinv_pt : ∀ q : F1PhasePt,
      g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) (g5UnimodAffinePhase M b q) = q ∧
      g5UnimodAffinePhase M b (g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) q) = q := by
    intro q
    constructor
    · apply Prod.ext
      · simp [g5UnimodAffinePhase, Matrix.mulVec_add, Matrix.mulVec_mulVec, hMlinv]
      · simp [g5UnimodAffinePhase, hMinv_inv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMlinv]
    · apply Prod.ext
      · simp [g5UnimodAffinePhase, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMinv]
      · simp [g5UnimodAffinePhase, hMinv_inv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hMinv]
  refine ⟨⟨hOs, hCs, hOt, hCt, hΦ, fun A B hOA hCA _ hOB hCB _ hAB => hLocal A B hOA hCA hOB hCB hAB⟩,
    ⟨hLocal U_src U_tgt hOs hCs hOt hCt hΦ, ?_⟩, hinv_pt, fun P => ?_⟩
  · intro E_p _ _ Ω m P hP
    refine ⟨⟨hP.1.1, hOt, hCt, fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd _ (hΦ q hq),
      fun r => ⟨fun x hx => ((hP.1.2.2.2.2 r).1 (x.1, g5UnimodAffinePhase M b x.2) ⟨hx.1, hΦ x.2 hx.2⟩).comp
          (f := fun y : E_p × F1PhasePt => (y.1, g5UnimodAffinePhase M b y.2))
          (analyticAt_fst.prod ((hΦ_ana x.2 trivial).comp analyticAt_snd)),
        fun μ hμ q hq c hc => by
          change P μ (m - r) (M.mulVec q.1 + b) (M⁻¹.transpose.mulVec (c • q.2)) = _
          rw [Matrix.mulVec_smul]
          exact (hP.1.2.2.2.2 r).2 μ hμ (g5UnimodAffinePhase M b q) (hΦ q hq) c hc⟩⟩,
      fun S K hS hSΩ hK hKt => ?_⟩
    obtain ⟨Mb, Ab, hMb, hAb, hG⟩ := hP.2 S (g5UnimodAffinePhase M b '' K) hS hSΩ
      (hK.image hΦ_cont) (Set.image_subset_iff.mpr fun q hq => hΦ q (hKt hq))
    exact ⟨Mb, Ab, hMb, hAb, fun μ hμ => ⟨hMb, hAb, fun r q hq => (hG μ hμ).2.2 r _ ⟨q, hq, rfl⟩⟩⟩
  · constructor
    · funext d y p
      change P d (g5UnimodAffinePhase M b (g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) (y, p))).1
        (g5UnimodAffinePhase M b (g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) (y, p))).2 = P d y p
      rw [(hinv_pt (y, p)).2]
    · funext d y p
      change P d (g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) (g5UnimodAffinePhase M b (y, p))).1
        (g5UnimodAffinePhase M⁻¹ (-(M⁻¹.mulVec b)) (g5UnimodAffinePhase M b (y, p))).2 = P d y p
      rw [(hinv_pt (y, p)).1]

/-! ### Part 2a: Direct Congruence for `f4NormalTransportZ` and Stalk-Linear Extension -/

private theorem g5a_f4NormalTransportZ_congr
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src ∅ U_big H Φ Ψ)
    (B : ℂ → E → F1ZSym)
    {M' : Set F1PhasePt} (hOM' : IsOpen M') (hM'sub : M' ⊆ U_src)
    {t0 : ℂ} (ht0 : t0 ∈ D_t) {μ0 : E} (hμ0 : μ0 ∈ Ω_μ)
    (m : ℤ) {P1 P2 : F1ZSym} (hEq : f1ZEqOn M' P1 P2)
    {q0 : F1PhasePt} (hq0 : q0 ∈ U_big) (hΦq0 : Φ t0 μ0 q0 ∈ M') :
    ∀ d : ℤ,
      f4NormalTransportZ (fun τ => B τ μ0) (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) m P1 t0 d q0.1 q0.2 =
      f4NormalTransportZ (fun τ => B τ μ0) (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) m P2 t0 d q0.1 q0.2 := by
  have hDt := hFlow.1
  have hUbig := hFlow.2.2.2.2.2.2.1
  have hΦana := hFlow.2.2.2.2.2.2.2.2.2.2.2.1
  have hΨbig := hFlow.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIterYP_congr : ∀ {V : Set F1PhasePt}, IsOpen V → ∀ (α β : Fin 3 → ℕ)
      {f g : F1PhasePt → ℂ}, Set.EqOn f g V →
      Set.EqOn (f4IterYP α β f) (f4IterYP α β g) V := fun hOV α β _ _ h =>
    g5a_dirD_iter_congr hOV (0, Pi.single 2 1) (β 2)
      (g5a_dirD_iter_congr hOV (0, Pi.single 1 1) (β 1)
        (g5a_dirD_iter_congr hOV (0, Pi.single 0 1) (β 0)
          (g5a_dirD_iter_congr hOV (Pi.single 2 1, 0) (α 2)
            (g5a_dirD_iter_congr hOV (Pi.single 1 1, 0) (α 1)
              (g5a_dirD_iter_congr hOV (Pi.single 0 1, 0) (α 0) h)))))
  have hWeylConv_congr : ∀ {V : Set F1PhasePt}, IsOpen V → ∀ (c : ℂ) {D1 D2 : F1DropSym},
      (∀ k, Set.EqOn (f1Piece D1 k) (f1Piece D2 k) V) →
      ∀ k, Set.EqOn (f1Piece (f1DropWeylConv c D1) k) (f1Piece (f1DropWeylConv c D2) k) V := by
    intro V hOV c D1 D2 hD k z hz
    unfold f1Piece f1DropWeylConv
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold f1MultiSum
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    exact congrArg _ (hIterYP_congr hOV ![a0, a1, k - r - a0 - a1] ![a0, a1, k - r - a0 - a1] (hD r) hz)
  have hConj_congr : ∀ (t : ℂ), t ∈ D_t → ∀ (Δ : ℕ) {f g : F1PhasePt → ℂ},
      Set.EqOn f g M' →
      Set.EqOn (f4ConjDropOp (f1NormalToWeyl (f1ToDrop 1 (B t μ0))) (Φ t μ0) (Ψ t μ0) Δ f)
        (f4ConjDropOp (f1NormalToWeyl (f1ToDrop 1 (B t μ0))) (Φ t μ0) (Ψ t μ0) Δ g) M' := by
    intro t ht Δ f g hfg z hz
    have hΦcont : ContinuousOn (Φ t μ0) U_big := fun w hw =>
      ((hΦana (t, μ0, w) ⟨ht, hμ0, hw⟩).comp (f := fun u : F1PhasePt => (t, μ0, u))
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
    let N : Set F1PhasePt := U_big ∩ Φ t μ0 ⁻¹' M'
    have hON : IsOpen N := hΦcont.isOpen_inter_preimage hUbig hOM'
    have hΨz : Ψ t μ0 z ∈ N :=
      ⟨(hΨbig t ht μ0 hμ0 z (hM'sub hz)).1, by
        simpa [Set.mem_preimage, (hΨbig t ht μ0 hμ0 z (hM'sub hz)).2] using hz⟩
    have hcomp_eq : Set.EqOn (fun w => f (Φ t μ0 w)) (fun w => g (Φ t μ0 w)) N :=
      fun w hw => hfg hw.2
    unfold f4ConjDropOp f4WeylDropOp
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold f4WeylDiffOp f4MultiSum6 f1MultiSum
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a0 _ =>
      Finset.sum_congr rfl fun a1 _ => Finset.sum_congr rfl fun b0 _ =>
      Finset.sum_congr rfl fun b1 _ => ?_
    exact congrArg _ (hIterYP_congr hON _ _ hcomp_eq hΨz)
  have hNW : ∀ k, Set.EqOn (f1Piece (f1NormalToWeyl (f1ToDrop m P1)) k)
      (f1Piece (f1NormalToWeyl (f1ToDrop m P2)) k) M' :=
    hWeylConv_congr hOM' _ fun k z hz => hEq (m - k) z hz
  have hPref : ∀ (r : ℕ) (t : ℂ), t ∈ D_t → ∀ (k : ℕ),
      Set.EqOn
        (f1Piece (f4WeylInteractPrefix (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ μ0)))
          (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) (f1NormalToWeyl (f1ToDrop m P1)) r t) k)
        (f1Piece (f4WeylInteractPrefix (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ μ0)))
          (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) (f1NormalToWeyl (f1ToDrop m P2)) r t) k) M' := by
    intro r
    induction r with
    | zero =>
      intro t _ k z hz
      simp only [f1Piece, f4WeylInteractPrefix]
      split_ifs with hk
      · exact hNW 0 hz
      · rfl
    | succ r ih =>
      intro t ht k z hz
      simp only [f1Piece, f4WeylInteractPrefix]
      split_ifs with h1 h2
      · exact ih t ht k hz
      · refine congrArg₂ (· + ·) (hNW (r + 1) hz) ?_
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hst : (s : ℂ) * t ∈ D_t := hDt.2.2 t ht s hs
        refine congrArg (t * ·) (Finset.sum_congr rfl fun Δ _ => ?_)
        exact hConj_congr ((s : ℂ) * t) hst Δ (ih ((s : ℂ) * t) hst (r + 1 - Δ)) hz
      · rfl
  -- Transport agrees on open neighborhood `N0 = U_big ∩ Φ t0 μ0 ⁻¹' M' ∋ q0`.
  have hΦ0cont : ContinuousOn (Φ t0 μ0) U_big := fun w hw =>
    ((hΦana (t0, μ0, w) ⟨ht0, hμ0, hw⟩).comp (f := fun u : F1PhasePt => (t0, μ0, u))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))).continuousAt.continuousWithinAt
  let N0 : Set F1PhasePt := U_big ∩ Φ t0 μ0 ⁻¹' M'
  have hON0 : IsOpen N0 := hΦ0cont.isOpen_inter_preimage hUbig hOM'
  have hq0N : q0 ∈ N0 := ⟨hq0, hΦq0⟩
  have hWT : ∀ r, Set.EqOn
      (f1Piece (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ μ0)))
        (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) (f1NormalToWeyl (f1ToDrop m P1)) t0) r)
      (f1Piece (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ μ0)))
        (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) (f1NormalToWeyl (f1ToDrop m P2)) t0) r) N0 :=
    fun r q hq => hPref r t0 ht0 r hq.2
  intro d
  unfold f4NormalTransportZ f1OfDrop
  split_ifs with hd
  · exact hWeylConv_congr hON0 (1 / 2 : ℂ) hWT (m - d).toNat hq0N
  · rfl

private theorem g5a_tubeFlow_sub_src
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src U_big M' : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_src ∅ U_big H Φ Ψ)
    (hOM' : IsOpen M') (hCM' : f1IsConic M') (hM'sub : M' ⊆ U_src) :
    f4IsClassicalTubeFlow D_t Ω_μ M' ∅ U_big H Φ Ψ := by
  have ⟨h1, h2, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := hFlow
  exact ⟨h1, h2, hOM', hCM', h5, h6, h7, h8, h9, h10, h11, h12,
    h13.mono (Set.prod_mono_right (Set.prod_mono_right hM'sub)),
    fun _ _ _ _ _ hq => False.elim hq,
    fun t ht μ hμ z hz => h15 t ht μ hμ z (hM'sub hz),
    h16, fun μ hμ z hz => h17 μ hμ z (hM'sub hz),
    h18, fun t ht μ hμ z hz c hc => h19 t ht μ hμ z (hM'sub hz) c hc, h20⟩

/-- General linear extension of an analytic-only operator family `Qt : ℤ → F1ZSym → F1ZSym`
on a fixed open conic domain `U` (for Clause 4 witness and auxiliary constructions). -/
private theorem g5a_extend_analytic_op (U : Set F1PhasePt) (hOU : IsOpen U) (hCU : f1IsConic U)
    (Qt : ℤ → F1ZSym → F1ZSym)
    (hloc : ∀ m P P', f1ZIsAnalytic m U P → f1ZIsAnalytic m U P' → f1ZEqOn U P P' →
      f1ZEqOn U (Qt m P) (Qt m P'))
    (hfilt : ∀ m m' P, m ≤ m' → f1ZIsAnalytic m U P → f1ZEqOn U (Qt m' P) (Qt m P))
    (hlin : ∀ m c P1 P2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      f1ZEqOn U (Qt m (f1ZAdd P1 P2)) (f1ZAdd (Qt m P1) (Qt m P2)) ∧
      f1ZEqOn U (Qt m (f1ZSmul c P1)) (f1ZSmul c (Qt m P1))) :
    ∃ k : F1ZSym → F1ZSym,
      (∀ P Q, f1ZEqOn U P Q → f1ZEqOn U (k P) (k Q)) ∧
      (∀ P Q, f1ZEqOn U (k (f1ZAdd P Q)) (f1ZAdd (k P) (k Q))) ∧
      (∀ c P, f1ZEqOn U (k (f1ZSmul c P)) (f1ZSmul c (k P))) ∧
      (∀ m P, f1ZIsAnalytic m U P → f1ZEqOn U (k P) (Qt m P)) := by
  let V := ℤ × U → ℂ
  let res : F1ZSym → V := fun P x => P x.1 x.2.1.1 x.2.1.2
  let S : Submodule ℂ V :=
    { carrier := {v : V | ∃ m : ℤ, ∃ P : F1ZSym, f1ZIsAnalytic m U P ∧ res P = v}
      zero_mem' := ⟨0, f1ZZero, g5a_f1ZIsAnalytic_zero 0 hOU hCU, rfl⟩
      add_mem' := by
        rintro v1 v2 ⟨m1, P1, hP1, rfl⟩ ⟨m2, P2, hP2, rfl⟩
        exact ⟨max m1 m2, f1ZAdd P1 P2,
          g5a_f1ZIsAnalytic_add (g5a_f1ZIsAnalytic_shift (le_max_left m1 m2) hP1)
            (g5a_f1ZIsAnalytic_shift (le_max_right m1 m2) hP2), rfl⟩
      smul_mem' := by
        rintro c v ⟨m, P, hP, rfl⟩; exact ⟨m, f1ZSmul c P, g5a_f1ZIsAnalytic_smul c hP, rfl⟩ }
  have hwd : ∀ (v : S) (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U P → res P = v.1 →
      ∀ x : ℤ × U,
        Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2 =
        Qt m P x.1 x.2.1.1 x.2.1.2 := fun v m P hP hres x => by
    set m0 := Classical.choose v.2
    set P0 := Classical.choose (Classical.choose_spec v.2)
    have hspec := Classical.choose_spec (Classical.choose_spec v.2)
    have hEq : f1ZEqOn U P0 P := fun d q hq => congrFun (hspec.2.trans hres.symm) (d, ⟨q, hq⟩)
    set M := max m0 m
    exact (hfilt m0 M P0 (le_max_left m0 m) hspec.1 x.1 x.2.1 x.2.2).symm.trans
      ((hloc M P0 P (g5a_f1ZIsAnalytic_shift (le_max_left m0 m) hspec.1)
        (g5a_f1ZIsAnalytic_shift (le_max_right m0 m) hP) hEq x.1 x.2.1 x.2.2).trans
        (hfilt m M P (le_max_right m0 m) hP x.1 x.2.1 x.2.2))
  classical
  let T0 : S →ₗ[ℂ] V :=
    { toFun := fun v x =>
        Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2
      map_add' := fun v1 v2 => by
        obtain ⟨m1, P1, hP1, hr1⟩ := v1.2; obtain ⟨m2, P2, hP2, hr2⟩ := v2.2
        set M := max m1 m2
        have hP1M := g5a_f1ZIsAnalytic_shift (le_max_left m1 m2) hP1
        have hP2M := g5a_f1ZIsAnalytic_shift (le_max_right m1 m2) hP2
        funext x
        have hadd_res : res (f1ZAdd P1 P2) = (v1 + v2).1 := by
          funext y; change P1 y.1 y.2.1.1 y.2.1.2 + P2 y.1 y.2.1.1 y.2.1.2 = v1.1 y + v2.1 y
          rw [← congrFun hr1 y, ← congrFun hr2 y]
        rw [hwd (v1 + v2) M (f1ZAdd P1 P2) (g5a_f1ZIsAnalytic_add hP1M hP2M) hadd_res x,
          (hlin M 1 P1 P2 hP1M hP2M).1 x.1 x.2.1 x.2.2]
        change Qt M P1 x.1 x.2.1.1 x.2.1.2 + Qt M P2 x.1 x.2.1.1 x.2.1.2 =
          Qt (Classical.choose v1.2) (Classical.choose (Classical.choose_spec v1.2)) x.1 x.2.1.1 x.2.1.2 +
          Qt (Classical.choose v2.2) (Classical.choose (Classical.choose_spec v2.2)) x.1 x.2.1.1 x.2.1.2
        rw [hwd v1 M P1 hP1M hr1 x, hwd v2 M P2 hP2M hr2 x]
      map_smul' := fun c v => by
        obtain ⟨m, P, hP, hr⟩ := v.2; funext x
        have hsmul_res : res (f1ZSmul c P) = (c • v).1 := by
          funext y; change c * P y.1 y.2.1.1 y.2.1.2 = c * v.1 y
          rw [← congrFun hr y]
        rw [hwd (c • v) m (f1ZSmul c P) (g5a_f1ZIsAnalytic_smul c hP) hsmul_res x,
          (hlin m c P P hP hP).2 x.1 x.2.1 x.2.2]
        simp only [RingHom.id_apply]
        change c * Qt m P x.1 x.2.1.1 x.2.1.2 =
          c * Qt (Classical.choose v.2) (Classical.choose (Classical.choose_spec v.2)) x.1 x.2.1.1 x.2.1.2
        rw [hwd v m P hP hr x] }
  obtain ⟨Rcomp, hRcomp⟩ := Submodule.exists_isCompl S
  let T : V →ₗ[ℂ] V := T0.comp (Submodule.projectionOnto S Rcomp hRcomp)
  let k : F1ZSym → F1ZSym := fun P d y p =>
    if h : (y, p) ∈ U then T (res P) (d, ⟨(y, p), h⟩) else 0
  refine ⟨k,
    fun P Q hPQ d q hq => by
      have hres : res P = res Q := by funext x; exact hPQ x.1 x.2.1 x.2.2
      simp only [k, hq, ↓reduceDIte, hres],
    fun P Q d q hq => by
      have hres : res (f1ZAdd P Q) = res P + res Q := rfl
      simp only [k, hq, ↓reduceDIte, hres, map_add, f1ZAdd]; rfl,
    fun c P d q hq => by
      have hres : res (f1ZSmul c P) = c • res P := rfl
      simp only [k, hq, ↓reduceDIte, hres, map_smul, f1ZSmul]; rfl,
    fun m P hP d q hq => by
      have hmem : res P ∈ S := ⟨m, P, hP, rfl⟩
      simp only [k, hq, ↓reduceDIte, T, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_left hRcomp ⟨res P, hmem⟩]
      exact hwd ⟨res P, hmem⟩ m P hP rfl (d, ⟨q, hq⟩)⟩

/-- Stalk-level linear extension producing a genuine sheaf-local operator morphism
`g5IsSheafLocalOpMap U_V_ref W_U k (Φ0 ∘ Φ t0 μ0)` matching `Q m μ0 P t0` on EVERY
conic open sub-pair `(A, B)`. -/
private theorem g5a_stalk_sheaf_lift (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_V_ref U_V_src U_U_big W_U : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1ZSym} {k0 : F1ZSym → F1ZSym} {Φ0 : F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D_t Ω_μ U_V_src ∅ U_U_big H Φ Ψ)
    (hΨΦ : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_U_big, Φ t μ q ∈ U_V_src → Ψ t μ (Φ t μ q) = q)
    (hB_ana : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_U_big (fun x : ℂ × E => B x.1 x.2))
    (hB_princ : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_U_big, f1Principal 1 (B t μ) q = H t μ q)
    (hB_skew : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, f1ZEqOn U_U_big (f1ZAdjoint 1 (B t μ)) (f1ZSmul (-1) (B t μ)))
    (hk0_sheaf : g5IsSheafLocalOpMap U_V_ref U_V_src k0 Φ0)
    (hΦ0_cont : ContinuousOn Φ0 U_V_src)
    (hΦ0_hom : ∀ q ∈ U_V_src, ∀ c : ℂ, c ≠ 0 → Φ0 (q.1, c • q.2) = ((Φ0 q).1, c • (Φ0 q).2))
    {t0 : ℂ} (ht0 : t0 ∈ D_t) {μ0 : E} (hμ0 : μ0 ∈ Ω_μ)
    (hOW : IsOpen W_U) (hCW : f1IsConic W_U) (hWsub : W_U ⊆ U_U_big)
    (hΦW : ∀ q ∈ W_U, Φ t0 μ0 q ∈ U_V_src) :
    let Q : ℤ → F1ZSym → F1ZSym := fun m P =>
      f4NormalTransportZ (fun τ => B τ μ0) (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) m (k0 P) t0
    ∃ k : F1ZSym → F1ZSym,
      g5IsSheafLocalOpMap U_V_ref W_U k (fun q => Φ0 (Φ t0 μ0 q)) ∧
      ∀ m P, f1ZIsAnalytic m U_V_ref P → f1ZEqOn W_U (k P) (Q m P) := by
  intro Q
  have hOU_V_ref : IsOpen U_V_ref := hk0_sheaf.1
  have hCU_V_ref : f1IsConic U_V_ref := hk0_sheaf.2.1
  have hOU_V_src : IsOpen U_V_src := hk0_sheaf.2.2.1
  have hCU_V_src : f1IsConic U_V_src := hk0_sheaf.2.2.2.1
  have hΦ0_map : ∀ z ∈ U_V_src, Φ0 z ∈ U_V_ref := hk0_sheaf.2.2.2.2.1
  -- Pull back any conic open A ⊆ U_V_ref to conic open M_A = U_V_src ∩ Φ0 ⁻¹' A ⊆ U_V_src.
  have hM_open_conic : ∀ A : Set F1PhasePt, IsOpen A → f1IsConic A → A ⊆ U_V_ref →
      let M := U_V_src ∩ Φ0 ⁻¹' A
      IsOpen M ∧ f1IsConic M ∧ M ⊆ U_V_src ∧ (∀ z ∈ M, Φ0 z ∈ A) := by
    intro A hOA hCA _ M
    refine ⟨hΦ0_cont.isOpen_inter_preimage hOU_V_src hOA, ?_, Set.inter_subset_left, fun _ hz => hz.2⟩
    intro z hz c hc
    refine ⟨hCU_V_src z hz.1 c hc, ?_⟩
    change Φ0 (z.1, c • z.2) ∈ A
    rw [hΦ0_hom z hz.1 c hc]
    exact hCA (Φ0 z) hz.2 c hc
  -- Pointwise stalk linear map L_q : F1ZSym →ₗ[ℂ] (ℤ → ℂ) for each q ∈ W_U.
  have hpoint : ∀ q : F1PhasePt, q ∈ W_U →
      ∃ L : F1ZSym →ₗ[ℂ] (ℤ → ℂ),
        (∀ (V : Set F1PhasePt), IsOpen V → Φ0 (Φ t0 μ0 q) ∈ V →
          ∀ P1 P2 : F1ZSym, f1ZEqOn V P1 P2 → L P1 = L P2) ∧
        (∀ (A : Set F1PhasePt), IsOpen A → f1IsConic A → A ⊆ U_V_ref → Φ0 (Φ t0 μ0 q) ∈ A →
          ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m A P →
            ∀ d : ℤ, L P d = Q m P d q.1 q.2) := by
    intro q hq
    set z0 : F1PhasePt := Φ t0 μ0 q
    have hz0 : z0 ∈ U_V_src := hΦW q hq
    set w0 : F1PhasePt := Φ0 z0
    have hw0 : w0 ∈ U_V_ref := hΦ0_map z0 hz0
    -- Germ kernel N at w0 inside the ℂ-vector space F1ZSym.
    let N : Submodule ℂ F1ZSym :=
      { carrier := {P : F1ZSym | ∃ V : Set F1PhasePt, IsOpen V ∧ w0 ∈ V ∧ f1ZEqOn V P f1ZZero}
        zero_mem' := ⟨Set.univ, isOpen_univ, trivial, fun _ _ _ => rfl⟩
        add_mem' := by
          rintro P1 P2 ⟨V1, hO1, hw1, hZ1⟩ ⟨V2, hO2, hw2, hZ2⟩
          refine ⟨V1 ∩ V2, hO1.inter hO2, ⟨hw1, hw2⟩, fun d u hu => ?_⟩
          change P1 d u.1 u.2 + P2 d u.1 u.2 = 0
          rw [hZ1 d u hu.1, hZ2 d u hu.2]; simp [f1ZZero]
        smul_mem' := by
          rintro c P ⟨V, hOV, hwV, hZV⟩
          refine ⟨V, hOV, hwV, fun d u hu => ?_⟩
          change c * P d u.1 u.2 = 0
          rw [hZV d u hu]; simp [f1ZZero] }
    -- Subspace S of F1ZSym of symbols analytic on some conic open A ⊆ U_V_ref containing w0,
    -- modulo N (i.e., S_total = S_ana ⊔ N as a submodule of F1ZSym).
    let S_ana : Submodule ℂ F1ZSym :=
      { carrier := {P : F1ZSym | ∃ A : Set F1PhasePt, IsOpen A ∧ f1IsConic A ∧ A ⊆ U_V_ref ∧
          w0 ∈ A ∧ ∃ m : ℤ, f1ZIsAnalytic m A P}
        zero_mem' := ⟨U_V_ref, hOU_V_ref, hCU_V_ref, Set.Subset.rfl, hw0, 0,
          g5a_f1ZIsAnalytic_zero 0 hOU_V_ref hCU_V_ref⟩
        add_mem' := by
          rintro P1 P2 ⟨A1, hO1, hC1, hS1, hw1, m1, hP1⟩ ⟨A2, hO2, hC2, hS2, hw2, m2, hP2⟩
          have hO12 : IsOpen (A1 ∩ A2) := hO1.inter hO2
          have hC12 : f1IsConic (A1 ∩ A2) := fun u hu c hc => ⟨hC1 u hu.1 c hc, hC2 u hu.2 c hc⟩
          refine ⟨A1 ∩ A2, hO12, hC12, Set.inter_subset_left.trans hS1, ⟨hw1, hw2⟩, max m1 m2, ?_⟩
          exact g5a_f1ZIsAnalytic_add
            (g5a_f1ZIsAnalytic_shift (le_max_left m1 m2) (g5a_f1ZIsAnalytic_mono hO12 hC12 Set.inter_subset_left hP1))
            (g5a_f1ZIsAnalytic_shift (le_max_right m1 m2) (g5a_f1ZIsAnalytic_mono hO12 hC12 Set.inter_subset_right hP2))
        smul_mem' := by
          rintro c P ⟨A, hOA, hCA, hSA, hwA, m, hP⟩
          exact ⟨A, hOA, hCA, hSA, hwA, m, g5a_f1ZIsAnalytic_smul c hP⟩ }
    -- Well-definedness on S_ana + N: if P1 ∈ S_ana, P2 ∈ S_ana and P1 - P2 ∈ N, then Q m1 P1 q = Q m2 P2 q.
    have hwd_pair : ∀ (A1 A2 : Set F1PhasePt) (m1 m2 : ℤ) (P1 P2 : F1ZSym),
        IsOpen A1 → f1IsConic A1 → A1 ⊆ U_V_ref → w0 ∈ A1 → f1ZIsAnalytic m1 A1 P1 →
        IsOpen A2 → f1IsConic A2 → A2 ⊆ U_V_ref → w0 ∈ A2 → f1ZIsAnalytic m2 A2 P2 →
        (∃ V : Set F1PhasePt, IsOpen V ∧ w0 ∈ V ∧ f1ZEqOn V P1 P2) →
        ∀ d : ℤ, Q m1 P1 d q.1 q.2 = Q m2 P2 d q.1 q.2 := by
      intro A1 A2 m1 m2 P1 P2 hO1 hC1 hS1 hw1 hP1 hO2 hC2 hS2 hw2 hP2 ⟨V, hOV, hwV, hVP⟩ d
      set A12 : Set F1PhasePt := A1 ∩ A2
      have hO12 : IsOpen A12 := hO1.inter hO2
      have hC12 : f1IsConic A12 := fun u hu c hc => ⟨hC1 u hu.1 c hc, hC2 u hu.2 c hc⟩
      have hS12 : A12 ⊆ U_V_ref := Set.inter_subset_left.trans hS1
      set M_ord : ℤ := max m1 m2
      have hP1' : f1ZIsAnalytic M_ord A12 P1 :=
        g5a_f1ZIsAnalytic_shift (le_max_left m1 m2) (g5a_f1ZIsAnalytic_mono hO12 hC12 Set.inter_subset_left hP1)
      have hP2' : f1ZIsAnalytic M_ord A12 P2 :=
        g5a_f1ZIsAnalytic_shift (le_max_right m1 m2) (g5a_f1ZIsAnalytic_mono hO12 hC12 Set.inter_subset_right hP2)
      -- Conic saturation A' = {u ∈ A12 | ∃ c ≠ 0, (u.1, c • u.2) ∈ V ∩ A12}.
      let A' : Set F1PhasePt := A12 ∩ ⋃ (c : ℂ) (_ : c ≠ 0), (fun u : F1PhasePt => (u.1, c • u.2)) ⁻¹' (V ∩ A12)
      have hOA' : IsOpen A' := by
        refine hO12.inter (isOpen_iUnion fun c => isOpen_iUnion fun _ => ?_)
        have hcont : Continuous (fun u : F1PhasePt => (u.1, c • u.2)) :=
          continuous_fst.prodMk (continuous_snd.const_smul c)
        exact (hOV.inter hO12).preimage hcont
      have hCA' : f1IsConic A' := by
        intro u hu s hs
        refine ⟨hC12 u hu.1 s hs, ?_⟩
        obtain ⟨_, ⟨c, rfl⟩, ⟨_, ⟨hc, rfl⟩, hcu⟩⟩ := hu.2
        refine Set.mem_iUnion.mpr ⟨c * s⁻¹, Set.mem_iUnion.mpr ⟨mul_ne_zero hc (inv_ne_zero hs), ?_⟩⟩
        change (u.1, (c * s⁻¹) • (s • u.2)) ∈ V ∩ A12
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs, mul_one]
        exact hcu
      have hA'sub12 : A' ⊆ A12 := Set.inter_subset_left
      have hw0A' : w0 ∈ A' := by
        refine ⟨⟨hw1, hw2⟩, Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨one_ne_zero, ?_⟩⟩⟩
        change (w0.1, (1 : ℂ) • w0.2) ∈ V ∩ A12
        rw [one_smul]; exact ⟨hwV, hw1, hw2⟩
      -- By homogeneity, P1 = P2 on all of conic open A'.
      have hEqA' : f1ZEqOn A' P1 P2 := by
        intro e u hu
        obtain ⟨hu12, _, ⟨c, rfl⟩, ⟨_, ⟨hc, rfl⟩, hcu⟩⟩ := hu
        by_cases he : M_ord < e
        · rw [hP1'.1 e he u hu12, hP2'.1 e he u hu12]
        · set r : ℕ := (M_ord - e).toNat
          have hr : M_ord - (r : ℤ) = e := by omega
          have h1 := (hP1'.2.2.2.1 r).2 u hu12 c hc
          have h2 := (hP2'.2.2.2.1 r).2 u hu12 c hc
          change P1 (M_ord - r) u.1 (c • u.2) = c ^ (M_ord - (r : ℤ)) * P1 (M_ord - r) u.1 u.2 at h1
          change P2 (M_ord - r) u.1 (c • u.2) = c ^ (M_ord - (r : ℤ)) * P2 (M_ord - r) u.1 u.2 at h2
          rw [hr] at h1 h2
          have hEqc : P1 e u.1 (c • u.2) = P2 e u.1 (c • u.2) := hVP e (u.1, c • u.2) hcu.1
          rw [h1, h2] at hEqc
          exact mul_left_cancel₀ (zpow_ne_zero e hc) hEqc
      -- Pull back A' to M' = U_V_src ∩ Φ0 ⁻¹' A' ⊆ U_V_src.
      let M' : Set F1PhasePt := U_V_src ∩ Φ0 ⁻¹' A'
      have ⟨hOM', hCM', hM'sub, hM'map⟩ := hM_open_conic A' hOA' hCA' (hA'sub12.trans hS12)
      have hz0M' : z0 ∈ M' := ⟨hz0, hw0A'⟩
      have hk0_M' := hk0_sheaf.2.2.2.2.2 A' M' hOA' hCA' (hA'sub12.trans hS12) hOM' hCM' hM'sub hM'map
      have hk0P1_m1 : f1ZIsAnalytic m1 M' (k0 P1) :=
        (hk0_M'.2.2.2.2.1 m1 P1 (g5a_f1ZIsAnalytic_mono hOA' hCA' (hA'sub12.trans Set.inter_subset_left) hP1)).1
      have hk0P2_m2 : f1ZIsAnalytic m2 M' (k0 P2) :=
        (hk0_M'.2.2.2.2.1 m2 P2 (g5a_f1ZIsAnalytic_mono hOA' hCA' (hA'sub12.trans Set.inter_subset_right) hP2)).1
      have hk0Eq : f1ZEqOn M' (k0 P1) (k0 P2) := hk0_M'.1 P1 P2 hEqA'
      have hFlowM' := g5a_tubeFlow_sub_src hFlow hOM' hCM' hM'sub
      have h8 := (hF4.2.2.2.2.2.2.2.2 E D_t Ω_μ M' U_U_big H Φ Ψ B hFlowM'
        (fun t ht μ hμ u hu hΦu => hΨΦ t ht μ hμ u hu (hM'sub hΦu)) hB_ana hB_princ).2.2
        t0 μ0 q ht0 hμ0 (hWsub hq) hz0M'
      have h1 := h8.1 m1 M_ord (k0 P1) (le_max_left m1 m2) hk0P1_m1 d
      have h2 := g5a_f4NormalTransportZ_congr hFlow B hOM' hM'sub ht0 hμ0 M_ord hk0Eq (hWsub hq) hz0M' d
      have h3 := h8.1 m2 M_ord (k0 P2) (le_max_right m1 m2) hk0P2_m2 d
      exact h1.symm.trans (h2.trans h3)
    -- Pass to the quotient F1ZSym ⧸ N and extend from S_ana.map N.mkQ to all of F1ZSym ⧸ N.
    let S_q : Submodule ℂ (F1ZSym ⧸ N) := S_ana.map N.mkQ
    have hmem_Sq : ∀ v : S_q, ∃ (A : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen A ∧ f1IsConic A ∧ A ⊆ U_V_ref ∧ w0 ∈ A ∧ f1ZIsAnalytic m A P ∧ N.mkQ P = v.1 := by
      intro v
      obtain ⟨P, ⟨A, hOA, hCA, hSA, hwA, m, hP⟩, hmk⟩ := v.2
      exact ⟨A, m, P, hOA, hCA, hSA, hwA, hP, hmk⟩
    have hwd_Sq : ∀ (v : S_q) (A : Set F1PhasePt) (m : ℤ) (P : F1ZSym),
        IsOpen A → f1IsConic A → A ⊆ U_V_ref → w0 ∈ A → f1ZIsAnalytic m A P → N.mkQ P = v.1 →
        ∀ d : ℤ,
          Q (Classical.choose (Classical.choose_spec (hmem_Sq v)))
            (Classical.choose (Classical.choose_spec (Classical.choose_spec (hmem_Sq v)))) d q.1 q.2 =
          Q m P d q.1 q.2 := by
      intro v A m P hOA hCA hSA hwA hP hmk d
      set A0 := Classical.choose (hmem_Sq v)
      set m0 := Classical.choose (Classical.choose_spec (hmem_Sq v))
      set P0 := Classical.choose (Classical.choose_spec (Classical.choose_spec (hmem_Sq v)))
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hmem_Sq v)))
      have hsub : P0 - P ∈ N := by
        rw [← Submodule.Quotient.eq (p := N)]
        exact hspec.2.2.2.2.2.trans hmk.symm
      obtain ⟨V, hOV, hwV, hZV⟩ := hsub
      have hEqV : f1ZEqOn V P0 P := fun e u hu => by
        have h0 : P0 e u.1 u.2 - P e u.1 u.2 = 0 := hZV e u hu
        exact sub_eq_zero.mp h0
      exact hwd_pair A0 A m0 m P0 P hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1
        hOA hCA hSA hwA hP ⟨V, hOV, hwV, hEqV⟩ d
    classical
    let T0 : S_q →ₗ[ℂ] (ℤ → ℂ) :=
      { toFun := fun v d =>
          Q (Classical.choose (Classical.choose_spec (hmem_Sq v)))
            (Classical.choose (Classical.choose_spec (Classical.choose_spec (hmem_Sq v)))) d q.1 q.2
        map_add' := fun v1 v2 => by
          obtain ⟨A1, m1, P1, hO1, hC1, hS1, hw1, hP1, hmk1⟩ := hmem_Sq v1
          obtain ⟨A2, m2, P2, hO2, hC2, hS2, hw2, hP2, hmk2⟩ := hmem_Sq v2
          set A12 : Set F1PhasePt := A1 ∩ A2
          have hO12 : IsOpen A12 := hO1.inter hO2
          have hC12 : f1IsConic A12 := fun u hu c hc => ⟨hC1 u hu.1 c hc, hC2 u hu.2 c hc⟩
          have hS12 : A12 ⊆ U_V_ref := Set.inter_subset_left.trans hS1
          set M_ord := max m1 m2
          have hP1' := g5a_f1ZIsAnalytic_shift (le_max_left m1 m2)
            (g5a_f1ZIsAnalytic_mono hO12 hC12 Set.inter_subset_left hP1)
          have hP2' := g5a_f1ZIsAnalytic_shift (le_max_right m1 m2)
            (g5a_f1ZIsAnalytic_mono hO12 hC12 Set.inter_subset_right hP2)
          have hP12 := g5a_f1ZIsAnalytic_add hP1' hP2'
          have hmk12 : N.mkQ (f1ZAdd P1 P2) = (v1 + v2).1 := by
            change N.mkQ (P1 + P2) = v1.1 + v2.1; rw [map_add, hmk1, hmk2]
          let M' : Set F1PhasePt := U_V_src ∩ Φ0 ⁻¹' A12
          have ⟨hOM', hCM', hM'sub, hM'map⟩ := hM_open_conic A12 hO12 hC12 hS12
          have hz0M' : z0 ∈ M' := ⟨hz0, hw1, hw2⟩
          have hk0_M' := hk0_sheaf.2.2.2.2.2 A12 M' hO12 hC12 hS12 hOM' hCM' hM'sub hM'map
          have hk0P1 := (hk0_M'.2.2.2.2.1 M_ord P1 hP1').1
          have hk0P2 := (hk0_M'.2.2.2.2.1 M_ord P2 hP2').1
          have hFlowM' := g5a_tubeFlow_sub_src hFlow hOM' hCM' hM'sub
          have h8 := (hF4.2.2.2.2.2.2.2.2 E D_t Ω_μ M' U_U_big H Φ Ψ B hFlowM'
            (fun t ht μ hμ u hu hΦu => hΨΦ t ht μ hμ u hu (hM'sub hΦu)) hB_ana hB_princ).2.2
            t0 μ0 q ht0 hμ0 (hWsub hq) hz0M'
          funext d
          rw [hwd_Sq (v1 + v2) A12 M_ord (f1ZAdd P1 P2) hO12 hC12 hS12 ⟨hw1, hw2⟩ hP12 hmk12 d]
          dsimp only [Q]
          have h8add := (h8.2.2.1 M_ord 1 (k0 P1) (k0 P2) hk0P1 hk0P2).1 d
          dsimp only at h8add
          rw [g5a_f4NormalTransportZ_congr hFlow B hOM' hM'sub ht0 hμ0 M_ord
              (hk0_M'.2.2.1 P1 P2) (hWsub hq) hz0M' d, h8add]
          simp only [Pi.add_apply]
          change Q M_ord P1 d q.1 q.2 + Q M_ord P2 d q.1 q.2 =
            Q (Classical.choose (Classical.choose_spec (hmem_Sq v1)))
              (Classical.choose (Classical.choose_spec (Classical.choose_spec (hmem_Sq v1)))) d q.1 q.2 +
            Q (Classical.choose (Classical.choose_spec (hmem_Sq v2)))
              (Classical.choose (Classical.choose_spec (Classical.choose_spec (hmem_Sq v2)))) d q.1 q.2
          rw [hwd_Sq v1 A12 M_ord P1 hO12 hC12 hS12 ⟨hw1, hw2⟩ hP1' hmk1 d,
            hwd_Sq v2 A12 M_ord P2 hO12 hC12 hS12 ⟨hw1, hw2⟩ hP2' hmk2 d]
        map_smul' := fun c v => by
          obtain ⟨A, m, P, hOA, hCA, hSA, hwA, hP, hmk⟩ := hmem_Sq v
          have hcP := g5a_f1ZIsAnalytic_smul c hP
          have hmkc : N.mkQ (f1ZSmul c P) = (c • v).1 := by
            change N.mkQ (c • P) = c • v.1; rw [map_smul, hmk]
          let M' : Set F1PhasePt := U_V_src ∩ Φ0 ⁻¹' A
          have ⟨hOM', hCM', hM'sub, hM'map⟩ := hM_open_conic A hOA hCA hSA
          have hz0M' : z0 ∈ M' := ⟨hz0, hwA⟩
          have hk0_M' := hk0_sheaf.2.2.2.2.2 A M' hOA hCA hSA hOM' hCM' hM'sub hM'map
          have hk0P := (hk0_M'.2.2.2.2.1 m P hP).1
          have hFlowM' := g5a_tubeFlow_sub_src hFlow hOM' hCM' hM'sub
          have h8 := (hF4.2.2.2.2.2.2.2.2 E D_t Ω_μ M' U_U_big H Φ Ψ B hFlowM'
            (fun t ht μ hμ u hu hΦu => hΨΦ t ht μ hμ u hu (hM'sub hΦu)) hB_ana hB_princ).2.2
            t0 μ0 q ht0 hμ0 (hWsub hq) hz0M'
          funext d
          rw [hwd_Sq (c • v) A m (f1ZSmul c P) hOA hCA hSA hwA hcP hmkc d]
          dsimp only [Q]
          have h8sm := (h8.2.2.1 m c (k0 P) (k0 P) hk0P hk0P).2 d
          dsimp only at h8sm
          rw [g5a_f4NormalTransportZ_congr hFlow B hOM' hM'sub ht0 hμ0 m
              (hk0_M'.2.2.2.1 c P) (hWsub hq) hz0M' d, h8sm]
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
          change c * Q m P d q.1 q.2 =
            c * Q (Classical.choose (Classical.choose_spec (hmem_Sq v)))
              (Classical.choose (Classical.choose_spec (Classical.choose_spec (hmem_Sq v)))) d q.1 q.2
          rw [hwd_Sq v A m P hOA hCA hSA hwA hP hmk d] }
    obtain ⟨Rcomp, hRcomp⟩ := Submodule.exists_isCompl S_q
    let L : F1ZSym →ₗ[ℂ] (ℤ → ℂ) := (T0.comp (Submodule.projectionOnto S_q Rcomp hRcomp)).comp N.mkQ
    refine ⟨L, ?_, ?_⟩
    · intro V hOV hwV P1 P2 hEqV
      have hmkEq : N.mkQ P1 = N.mkQ P2 := by
        change Submodule.Quotient.mk P1 = Submodule.Quotient.mk P2
        rw [Submodule.Quotient.eq (p := N)]
        exact ⟨V, hOV, hwV, fun d u hu => by change P1 d u.1 u.2 - P2 d u.1 u.2 = 0; rw [hEqV d u hu, sub_self]⟩
      simp only [L, LinearMap.comp_apply, hmkEq]
    · intro A hOA hCA hSA hwA m P hP d
      have hmem : N.mkQ P ∈ S_q := ⟨P, ⟨A, hOA, hCA, hSA, hwA, m, hP⟩, rfl⟩
      simp only [L, LinearMap.comp_apply,
        Submodule.projectionOnto_apply_left hRcomp ⟨N.mkQ P, hmem⟩]
      exact hwd_Sq ⟨N.mkQ P, hmem⟩ A m P hOA hCA hSA hwA hP rfl d
  classical
  let k : F1ZSym → F1ZSym := fun P d y p =>
    if h : (y, p) ∈ W_U then (Classical.choose (hpoint (y, p) h)) P d else 0
  have hk_eq : ∀ (A B_set : Set F1PhasePt),
      IsOpen A → f1IsConic A → A ⊆ U_V_ref →
      IsOpen B_set → f1IsConic B_set → B_set ⊆ W_U →
      (∀ q ∈ B_set, Φ0 (Φ t0 μ0 q) ∈ A) →
      ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m A P →
        f1ZEqOn B_set (k P) (Q m P) := by
    intro A B_set hOA hCA hSA _ _ hBW hAB m P hP d q hq
    simp only [k, hBW hq, ↓reduceDIte]
    exact (Classical.choose_spec (hpoint q (hBW hq))).2 A hOA hCA hSA (hAB q hq) m P hP d
  refine ⟨k, ⟨hOU_V_ref, hCU_V_ref, hOW, hCW, fun q hq => hΦ0_map _ (hΦW q hq), ?_⟩,
    fun m P hP => hk_eq U_V_ref W_U hOU_V_ref hCU_V_ref Set.Subset.rfl hOW hCW Set.Subset.rfl
      (fun q hq => hΦ0_map _ (hΦW q hq)) m P hP⟩
  intro A B_set hOA hCA hSA hOB hCB hBW hAB
  let M_A : Set F1PhasePt := U_V_src ∩ Φ0 ⁻¹' A
  have ⟨hOMA, hCMA, hMAsub, hMAmap⟩ := hM_open_conic A hOA hCA hSA
  have hk0_MA := hk0_sheaf.2.2.2.2.2 A M_A hOA hCA hSA hOMA hCMA hMAsub hMAmap
  have hFlowMA := g5a_tubeFlow_sub_src hFlow hOMA hCMA hMAsub
  have h8MA := hF4.2.2.2.2.2.2.2.2 E D_t Ω_μ M_A U_U_big H Φ Ψ B hFlowMA
    (fun t ht μ hμ u hu hΦu => hΨΦ t ht μ hμ u hu (hMAsub hΦu)) hB_ana hB_princ
  have hΦB_MA : ∀ q ∈ B_set, Φ t0 μ0 q ∈ M_A := fun q hq => ⟨hΦW q (hBW hq), hAB q hq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Congruence on A
    intro P1 P2 hP12 d q hq
    simp only [k, hBW hq, ↓reduceDIte]
    exact congrFun ((Classical.choose_spec (hpoint q (hBW hq))).1 A hOA (hAB q hq) P1 P2 hP12) d
  · -- Unitality k 1 = 1
    intro d q hq
    rw [hk_eq A B_set hOA hCA hSA hOB hCB hBW hAB 0 f1ZOne (g5a_f1ZIsAnalytic_one hOA hCA) d q hq]
    exact (g5a_f4NormalTransportZ_congr hFlow B hOMA hMAsub ht0 hμ0 0 hk0_MA.2.1 (hWsub (hBW hq)) (hΦB_MA q hq) d).trans
      ((h8MA.2.2 t0 μ0 q ht0 hμ0 (hWsub (hBW hq)) (hΦB_MA q hq)).2.1 d)
  · -- Additivity
    intro P1 P2 d q hq
    simp only [k, hBW hq, ↓reduceDIte, f1ZAdd]
    change (Classical.choose (hpoint q (hBW hq))) (P1 + P2) d = _
    rw [map_add]; rfl
  · -- Scalar mult
    intro c P d q hq
    simp only [k, hBW hq, ↓reduceDIte, f1ZSmul]
    change (Classical.choose (hpoint q (hBW hq))) (c • P) d = _
    rw [map_smul]; rfl
  · -- Analyticity & principal symbol
    intro m P hP
    have hk0P := (hk0_MA.2.2.2.2.1 m P hP).1
    have hQP_ana : f1ZIsAnalytic m B_set (Q m P) :=
      h8MA.2.1 m t0 μ0 B_set (k0 P) ht0 hμ0 hOB hCB (hBW.trans hWsub) hΦB_MA hk0P
    have heq := hk_eq A B_set hOA hCA hSA hOB hCB hBW hAB m P hP
    refine ⟨g5a_f1ZIsAnalytic_of_eqOn hQP_ana (fun d q hq => (heq d q hq).symm), fun q hq => ?_⟩
    unfold f1Principal f4ClassicalPullback
    rw [heq m q hq]
    have hp1 := (h8MA.2.2 t0 μ0 q ht0 hμ0 (hWsub (hBW hq)) (hΦB_MA q hq)).2.2.2.2.2.1 m (k0 P) hk0P
    have hp2 := (hk0_MA.2.2.2.2.1 m P hP).2 (Φ t0 μ0 q) (hΦB_MA q hq)
    exact hp1.trans hp2
  · -- Multiplicativity
    intro m n P1 P2 hP1 hP2 d q hq
    have hk0P1 := (hk0_MA.2.2.2.2.1 m P1 hP1).1
    have hk0P2 := (hk0_MA.2.2.2.2.1 n P2 hP2).1
    have hP12 := g5a_f1ZProd_analytic hF1 hP1 hP2
    have hEq1 := hk_eq A B_set hOA hCA hSA hOB hCB hBW hAB m P1 hP1
    have hEq2 := hk_eq A B_set hOA hCA hSA hOB hCB hBW hAB n P2 hP2
    rw [hk_eq A B_set hOA hCA hSA hOB hCB hBW hAB (m + n) (f1ZProd m n P1 P2) hP12 d q hq]
    calc Q (m + n) (f1ZProd m n P1 P2) d q.1 q.2
        = f4NormalTransportZ (fun τ => B τ μ0) (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0)
            (m + n) (f1ZProd m n (k0 P1) (k0 P2)) t0 d q.1 q.2 :=
          g5a_f4NormalTransportZ_congr hFlow B hOMA hMAsub ht0 hμ0 (m + n)
            (hk0_MA.2.2.2.2.2.1 m n P1 P2 hP1 hP2) (hWsub (hBW hq)) (hΦB_MA q hq) d
      _ = f1ZProd m n (Q m P1) (Q n P2) d q.1 q.2 :=
          (h8MA.2.2 t0 μ0 q ht0 hμ0 (hWsub (hBW hq)) (hΦB_MA q hq)).2.2.2.1 m n (k0 P1) (k0 P2) hk0P1 hk0P2 d
      _ = f1ZProd m n (k P1) (k P2) d q.1 q.2 :=
          g5a_f1ZProd_congr hOB m n (fun e z hz => (hEq1 e z hz).symm) (fun e z hz => (hEq2 e z hz).symm) d q hq
  · -- Adjoint preservation
    intro m P hP d q hq
    have hk0P := (hk0_MA.2.2.2.2.1 m P hP).1
    have hPs := g5a_f1ZAdjoint_analytic hF1 hP
    have hEqP := hk_eq A B_set hOA hCA hSA hOB hCB hBW hAB m P hP
    rw [hk_eq A B_set hOA hCA hSA hOB hCB hBW hAB m (f1ZAdjoint m P) hPs d q hq]
    calc Q m (f1ZAdjoint m P) d q.1 q.2
        = f4NormalTransportZ (fun τ => B τ μ0) (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0)
            m (f1ZAdjoint m (k0 P)) t0 d q.1 q.2 :=
          g5a_f4NormalTransportZ_congr hFlow B hOMA hMAsub ht0 hμ0 m
            (hk0_MA.2.2.2.2.2.2 m P hP) (hWsub (hBW hq)) (hΦB_MA q hq) d
      _ = f1ZAdjoint m (Q m P) d q.1 q.2 :=
          (h8MA.2.2 t0 μ0 q ht0 hμ0 (hWsub (hBW hq)) (hΦB_MA q hq)).2.2.2.2.1 m (k0 P) hk0P
            (fun τ hτ => hB_skew τ hτ μ0 hμ0) d
      _ = f1ZAdjoint m (k P) d q.1 q.2 :=
          g5a_f1ZAdjoint_congr hOB hCB m (fun e z hz => (hEqP e z hz).symm) d q hq

/-! ### Part 3: Four-Map Sheaf-Local Quotient and Concrete `g5ExpInvP0` Witness -/

private theorem g5a_localOpMap_comp_pullback {A B C : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 : F1PhasePt → F1PhasePt}
    (hΦ2 : ∀ q ∈ C, Φ2 q ∈ B)
    (h1 : f1IsLocalOpMap A B φ1 (f4ClassicalPullback Φ1))
    (h2 : f1IsLocalOpMap B C φ2 (f4ClassicalPullback Φ2)) :
    f1IsLocalOpMap A C (fun P => φ2 (φ1 P)) (f4ClassicalPullback (fun q => Φ1 (Φ2 q))) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 (φ1 P) (φ1 Q) d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c (φ1 P) d q hq),
    fun m P hP => ?_, fun m n P Q hP hQ d q hq => ?_, fun m P hP d q hq => ?_⟩
  · have h1P := h1.2.2.2.2.1 m P hP
    have h2P := h2.2.2.2.2.1 m (φ1 P) h1P.1
    refine ⟨h2P.1, fun q hq => ?_⟩
    exact (h2P.2 q hq).trans (h1P.2 (Φ2 q) (hΦ2 q hq))
  · exact (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
      (h2.2.2.2.2.2.1 m n (φ1 P) (φ1 Q) (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq)
  · exact (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
      (h2.2.2.2.2.2.2 m (φ1 P) (h1.2.2.2.2.1 m P hP).1 d q hq)

private theorem g5a_four_map_quotient
    (U_Vi U_Vj U_Uj W_ij : Set F1PhasePt)
    (k_i φV_ij k_jInv φU_ji : F1ZSym → F1ZSym)
    (Φk_i ΦV_ij Ψk_j ΦU_ji : F1PhasePt → F1PhasePt)
    (hk_i : g5IsSheafLocalOpMap U_Vi W_ij k_i Φk_i)
    (hφV : g5IsSheafLocalOpMap U_Vj U_Vi φV_ij ΦV_ij)
    (hk_jInv : g5IsSheafLocalOpMap U_Uj U_Vj k_jInv Ψk_j)
    (hφU : g5IsSheafLocalOpMap W_ij U_Uj φU_ji ΦU_ji)
    (_hCk : ContinuousOn Φk_i W_ij) (hCV : ContinuousOn ΦV_ij U_Vi)
    (hCj : ContinuousOn Ψk_j U_Vj) (hCU : ContinuousOn ΦU_ji U_Uj)
    (_hHk : ∀ q ∈ W_ij, ∀ c : ℂ, c ≠ 0 → Φk_i (q.1, c • q.2) = ((Φk_i q).1, c • (Φk_i q).2))
    (hHV : ∀ q ∈ U_Vi, ∀ c : ℂ, c ≠ 0 → ΦV_ij (q.1, c • q.2) = ((ΦV_ij q).1, c • (ΦV_ij q).2))
    (hHj : ∀ q ∈ U_Vj, ∀ c : ℂ, c ≠ 0 → Ψk_j (q.1, c • q.2) = ((Ψk_j q).1, c • (Ψk_j q).2))
    (hHU : ∀ q ∈ U_Uj, ∀ c : ℂ, c ≠ 0 → ΦU_ji (q.1, c • q.2) = ((ΦU_ji q).1, c • (ΦU_ji q).2))
    (hcomp : ∀ q ∈ W_ij, ΦU_ji (Ψk_j (ΦV_ij (Φk_i q))) = q)
    (V : Set F1PhasePt) (hVW : V ⊆ W_ij) (hOV : IsOpen V) (hCV_set : f1IsConic V) :
    f1IsLocalOpMap V V (fun P => k_i (φV_ij (k_jInv (φU_ji P)))) id := by
  have hpre : ∀ {S T A : Set F1PhasePt} {F : F1PhasePt → F1PhasePt},
      IsOpen T → f1IsConic T → IsOpen A → f1IsConic A → ContinuousOn F T →
      (∀ q ∈ T, ∀ c : ℂ, c ≠ 0 → F (q.1, c • q.2) = ((F q).1, c • (F q).2)) →
      IsOpen (T ∩ F ⁻¹' A) ∧ f1IsConic (T ∩ F ⁻¹' A) ∧ (T ∩ F ⁻¹' A) ⊆ T ∧
      ∀ q ∈ T ∩ F ⁻¹' A, F q ∈ A := by
    intro S T A F hOT hCT hOA hCA hCF hHF
    refine ⟨hCF.isOpen_inter_preimage hOT hOA, fun q hq c hc => ⟨hCT q hq.1 c hc, ?_⟩,
      Set.inter_subset_left, fun _ hq => hq.2⟩
    change F (q.1, c • q.2) ∈ A
    rw [hHF q hq.1 c hc]; exact hCA (F q) hq.2 c hc
  set V_Uj := U_Uj ∩ ΦU_ji ⁻¹' V
  have ⟨hO_Uj, hC_Uj, hS_Uj, hM_Uj⟩ :=
    hpre (S := W_ij) hφU.2.2.1 hφU.2.2.2.1 hOV hCV_set hCU hHU
  set V_Vj := U_Vj ∩ Ψk_j ⁻¹' V_Uj
  have ⟨hO_Vj, hC_Vj, hS_Vj, hM_Vj⟩ :=
    hpre (S := U_Uj) hk_jInv.2.2.1 hk_jInv.2.2.2.1 hO_Uj hC_Uj hCj hHj
  set V_Vi := U_Vi ∩ ΦV_ij ⁻¹' V_Vj
  have ⟨hO_Vi, hC_Vi, hS_Vi, hM_Vi⟩ :=
    hpre (S := U_Vj) hφV.2.2.1 hφV.2.2.2.1 hO_Vj hC_Vj hCV hHV
  have hM_V : ∀ q ∈ V, Φk_i q ∈ V_Vi := fun q hq => by
    have h1 : Φk_i q ∈ U_Vi := hk_i.2.2.2.2.1 q (hVW hq)
    have h2 : ΦV_ij (Φk_i q) ∈ U_Vj := hφV.2.2.2.2.1 _ h1
    have h3 : Ψk_j (ΦV_ij (Φk_i q)) ∈ U_Uj := hk_jInv.2.2.2.2.1 _ h2
    have h4 : ΦU_ji (Ψk_j (ΦV_ij (Φk_i q))) ∈ V := by rw [hcomp q (hVW hq)]; exact hq
    exact ⟨h1, h2, h3, h4⟩
  have hm1 := hφU.2.2.2.2.2 V V_Uj hOV hCV_set hVW hO_Uj hC_Uj hS_Uj hM_Uj
  have hm2 := hk_jInv.2.2.2.2.2 V_Uj V_Vj hO_Uj hC_Uj hS_Uj hO_Vj hC_Vj hS_Vj hM_Vj
  have hm3 := hφV.2.2.2.2.2 V_Vj V_Vi hO_Vj hC_Vj hS_Vj hO_Vi hC_Vi hS_Vi hM_Vi
  have hm4 := hk_i.2.2.2.2.2 V_Vi V hO_Vi hC_Vi hS_Vi hOV hCV_set hVW hM_V
  have hc12 := g5a_localOpMap_comp_pullback hM_Vj hm1 hm2
  have hc123 := g5a_localOpMap_comp_pullback hM_Vi hc12 hm3
  have hc1234 := g5a_localOpMap_comp_pullback hM_V hc123 hm4
  refine ⟨hc1234.1, hc1234.2.1, hc1234.2.2.1, hc1234.2.2.2.1, fun m P hP => ?_,
    hc1234.2.2.2.2.2.1, hc1234.2.2.2.2.2.2⟩
  have hp := hc1234.2.2.2.2.1 m P hP
  refine ⟨hp.1, fun q hq => (hp.2 q hq).trans ?_⟩
  change f1Principal m P (ΦU_ji (Ψk_j (ΦV_ij (Φk_i q)))) = f1Principal m P q
  rw [hcomp q (hVW hq)]

/-! ### Part 4: Concrete Nontrivial Witness Properties for `g5ExpInvP0` -/

private theorem g5a_conicSector_open_conic :
    IsOpen f1ConicSector ∧ f1IsConic f1ConicSector := by
  refine ⟨?_, fun q hq c hc => ?_⟩
  · have hcont : Continuous (fun q : F1PhasePt => q.2 0) :=
      (continuous_apply 0).comp continuous_snd
    exact isOpen_ne.preimage hcont
  · change c * q.2 0 ≠ 0
    exact mul_ne_zero hc hq

private theorem g5a_expInvP0_analytic (c : ℂ) :
    f1ZIsAnalytic 0 f1ConicSector (g5ExpInvP0 c) := by
  have ⟨hO, hC⟩ := g5a_conicSector_open_conic
  refine ⟨fun d hd q _ => by
      have hnd : ¬ d ≤ 0 := by omega
      simp [g5ExpInvP0, hnd],
    hO, hC, fun r => ?_, fun K hK hKs => ?_⟩
  · have hEq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r =
        fun q : F1PhasePt => ((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r := by
      funext q
      simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [hEq]
    refine ⟨fun q hq => analyticAt_const.mul
        ((analyticAt_const.div (((ContinuousLinearMap.proj 0).comp
          (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q) hq).pow r),
      fun q hq s hs => ?_⟩
    change ((r.factorial : ℂ))⁻¹ * (c / (s * q.2 0)) ^ r =
      s ^ ((0 : ℤ) - (r : ℤ)) * (((r.factorial : ℂ))⁻¹ * (c / q.2 0) ^ r)
    rw [div_mul_eq_div_div, div_pow, zero_sub, zpow_neg, zpow_natCast, div_eq_mul_inv]
    ring
  · by_cases hKe : K.Nonempty
    · have hcont : ContinuousOn (fun q : F1PhasePt => ‖q.2 0‖) K :=
        (((continuous_apply 0).comp continuous_snd).norm).continuousOn
      obtain ⟨q0, hq0, hmin⟩ := hK.exists_isMinOn hKe hcont
      have hpos : 0 < ‖q0.2 0‖ := norm_pos_iff.mpr (hKs hq0)
      refine ⟨1, max 1 (‖c‖ / ‖q0.2 0‖), zero_le_one,
        lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r q hq => ?_⟩
      have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
      change ‖g5ExpInvP0 c ((0 : ℤ) - (r : ℤ)) q.1 q.2‖ ≤ _
      simp only [g5ExpInvP0, hle, ↓reduceIte, htn, norm_mul, norm_inv, Complex.norm_natCast,
        norm_pow, norm_div]
      have hinv_le : ((r.factorial : ℝ))⁻¹ ≤ (r.factorial : ℝ) := by
        have hf : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
        exact (inv_le_one_of_one_le₀ hf).trans hf
      have hdiv_le : ‖c‖ / ‖q.2 0‖ ≤ max 1 (‖c‖ / ‖q0.2 0‖) :=
        (div_le_div_of_nonneg_left (norm_nonneg c) hpos (hmin hq)).trans (le_max_right _ _)
      calc ((r.factorial : ℝ))⁻¹ * (‖c‖ / ‖q.2 0‖) ^ r
          ≤ (r.factorial : ℝ) * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r :=
            mul_le_mul hinv_le (pow_le_pow_left₀ (by positivity) hdiv_le r) (by positivity) (by positivity)
        _ = 1 * (max 1 (‖c‖ / ‖q0.2 0‖)) ^ r * (r.factorial : ℝ) := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hKe
      subst hKe
      exact ⟨0, 1, le_refl _, zero_lt_one, fun _ _ hq => False.elim hq⟩

private theorem g5a_expInvP0_y_zero (c : ℂ) (r : ℕ) (i : Fin 3) :
    Set.EqOn (f1DY i (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)) (fun _ => 0) f1ConicSector := by
  intro q _
  have hconst : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r ∘ (fun y : F1Coord => (y, q.2)) =
      fun _ => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r q := rfl
  let emb : F1Coord →L[ℂ] F1PhasePt := ContinuousLinearMap.inl ℂ F1Coord F1Coord
  have hdiff : DifferentiableAt ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q :=
    ((g5a_expInvP0_analytic c).2.2.2.1 r).1 q ‹q ∈ f1ConicSector› |>.differentiableAt
  have hcomp : HasFDerivAt (fun y : F1Coord => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (y, q.2))
      ((fderiv ℂ (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r) q).comp emb) q.1 := by
    have h1 : HasFDerivAt (fun y : F1Coord => (y, q.2)) emb q.1 := by
      have heq : (fun y : F1Coord => (y, q.2)) = fun y => emb y + (0, q.2) := by
        funext y; simp [emb]
      rw [heq]
      have h := (emb.hasFDerivAt (x := q.1)).fun_add (hasFDerivAt_const (0, q.2) q.1)
      rwa [add_zero] at h
    exact hdiff.hasFDerivAt.comp q.1 h1
  have hzero : HasFDerivAt (fun y : F1Coord => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (y, q.2))
      (0 : F1Coord →L[ℂ] ℂ) q.1 := by
    have heq : (fun y : F1Coord => f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r (y, q.2)) =
        fun _ => g5ExpInvP0 c (0 - r) q.1 q.2 := by
      funext y; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [heq]; exact hasFDerivAt_const (𝕜 := ℂ) _ q.1
  have hEq := hcomp.unique hzero
  have happ := congrArg (fun L : F1Coord →L[ℂ] ℂ => L (Pi.single i 1)) hEq
  simpa [f1DY, emb] using happ

private theorem g5a_expInvP0_iterY_zero (c : ℂ) (r : ℕ) (α : Fin 3 → ℕ)
    (hα : α 0 + α 1 + α 2 ≠ 0) :
    Set.EqOn (f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)) (fun _ => 0) f1ConicSector := by
  have hO := g5a_conicSector_open_conic.1
  have hDirZero : ∀ (v : F1PhasePt) (k : ℕ) {f : F1PhasePt → ℂ},
      Set.EqOn f (fun _ => 0) f1ConicSector →
      Set.EqOn ((fun h z => fderiv ℂ h z v)^[k] f) (fun _ => 0) f1ConicSector := by
    intro v k
    induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro f hf z hz
      rw [Function.iterate_succ_apply', g5a_dirD_congr hO v (ih hf) hz, fderiv_const_apply]
      rfl
  by_cases h0 : α 0 ≠ 0
  · obtain ⟨k0, hk0⟩ := Nat.exists_eq_succ_of_ne_zero h0
    unfold f1IterY
    rw [hk0, Function.iterate_succ_apply]
    exact hDirZero _ (α 2) (hDirZero _ (α 1) (hDirZero _ k0 (g5a_expInvP0_y_zero c r 0)))
  · by_cases h1 : α 1 ≠ 0
    · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h1
      have h0' : α 0 = 0 := not_not.mp h0
      unfold f1IterY
      rw [h0', Function.iterate_zero_apply, hk1, Function.iterate_succ_apply]
      exact hDirZero _ (α 2) (hDirZero _ k1 (g5a_expInvP0_y_zero c r 1))
    · have h0' : α 0 = 0 := not_not.mp h0
      have h1' : α 1 = 0 := not_not.mp h1
      have h2 : α 2 ≠ 0 := by omega
      obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero h2
      unfold f1IterY
      rw [h0', h1', Function.iterate_zero_apply, Function.iterate_zero_apply, hk2,
        Function.iterate_succ_apply]
      exact hDirZero _ k2 (g5a_expInvP0_y_zero c r 2)

private theorem g5a_expInvP0_algebra (c c1 c2 : ℂ) :
    f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne ∧
    f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) ∧
    f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 c1) (g5ExpInvP0 c2)) (g5ExpInvP0 (c1 + c2)) ∧
    g5IsNormalizedUnitary f1ConicSector (g5ExpInvP0 c) := by
  have hO := g5a_conicSector_open_conic.1
  have h0 : f1ZEqOn f1ConicSector (g5ExpInvP0 0) f1ZOne := by
    intro d q _
    unfold g5ExpInvP0 f1ZOne f1OfDrop f1DropOne
    split_ifs with h1 h2
    · rw [h2]; simp
    · have hne : (-d).toNat ≠ 0 := by omega
      simp [zero_div, zero_pow hne]
    · rfl
  have hadj : f1ZEqOn f1ConicSector (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 (-c)) := by
    intro d q hq
    unfold f1ZAdjoint f1OfDrop
    split_ifs with hd
    · unfold f1DropAdjoint
      set k := (0 - d).toNat
      have hneg_eq : ∀ r : ℕ, Set.EqOn (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r))
          (f1Piece (f1ToDrop 0 (g5ExpInvP0 (-c))) r) f1ConicSector := by
        intro r z _
        have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
        have htn : (0 - ((0 : ℤ) - (r : ℤ))).toNat = r := by omega
        simp only [f1NegMom, f1Piece, f1ToDrop, g5ExpInvP0, hle, ↓reduceIte, htn, Pi.neg_apply]
        rw [div_neg, ← neg_div]
      have hDirZero : ∀ (v : F1PhasePt) (m : ℕ) {f : F1PhasePt → ℂ},
          Set.EqOn f (fun _ => 0) f1ConicSector →
          Set.EqOn ((fun h z => fderiv ℂ h z v)^[m] f) (fun _ => 0) f1ConicSector := by
        intro v m
        induction m with
        | zero => intro _ h; exact h
        | succ m ih =>
          intro f hf z hz
          rw [Function.iterate_succ_apply', g5a_dirD_congr hO v (ih hf) hz, fderiv_const_apply]
          rfl
      rw [Finset.sum_eq_single k]
      · have hEq := hneg_eq k hq
        have hdk : (0 : ℤ) - (k : ℤ) = d := by omega
        change f1MultiSum (k - k) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
          f1IterP α (f1IterY α (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) k))) q) =
          g5ExpInvP0 (-c) d q.1 q.2
        rw [Nat.sub_self]
        simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY]
        rw [hEq]
        change g5ExpInvP0 (-c) ((0 : ℤ) - (k : ℤ)) q.1 q.2 = g5ExpInvP0 (-c) d q.1 q.2
        rw [hdk]
      · intro r hr hne
        have hrlt : r < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
        unfold f1MultiSum
        refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
        have ha0' : a0 ≤ k - r := by have := Finset.mem_range.mp ha0; omega
        have ha1' : a1 ≤ k - r - a0 := by have := Finset.mem_range.mp ha1; omega
        have hlen : (![a0, a1, k - r - a0 - a1] 0) + (![a0, a1, k - r - a0 - a1] 1) +
            (![a0, a1, k - r - a0 - a1] 2) ≠ 0 := by simp; omega
        have hYeq : Set.EqOn (f1IterY ![a0, a1, k - r - a0 - a1] (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r)))
            (fun _ => 0) f1ConicSector := fun z hz =>
          (g5a_dirD_iter_congr hO _ _ (g5a_dirD_iter_congr hO _ _ (g5a_dirD_iter_congr hO _ _ (hneg_eq r))) hz).trans
            (g5a_expInvP0_iterY_zero (-c) r _ hlen hz)
        have hPz := hDirZero (0, Pi.single 2 1) (k - r - a0 - a1)
          (hDirZero (0, Pi.single 1 1) a1 (hDirZero (0, Pi.single 0 1) a0 hYeq)) hq
        change ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ *
          f1IterP ![a0, a1, k - r - a0 - a1] (f1IterY ![a0, a1, k - r - a0 - a1]
            (f1NegMom (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) r))) q = 0
        rw [show f1IterP ![a0, a1, k - r - a0 - a1] _ q = 0 from hPz, mul_zero]
      · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    · simp [g5ExpInvP0, hd]
  have hprod : ∀ a b : ℂ, f1ZEqOn f1ConicSector (f1ZProd 0 0 (g5ExpInvP0 a) (g5ExpInvP0 b))
      (g5ExpInvP0 (a + b)) := by
    intro a b d q hq
    unfold f1ZProd f1OfDrop
    have h00 : (0 : ℤ) + 0 = 0 := zero_add 0
    rw [h00]
    split_ifs with hd
    · set k := (0 - d).toNat
      unfold f1DropProd
      have hterm : ∀ r ∈ Finset.range (k + 1),
          (∑ s ∈ Finset.range (k + 1 - r),
            f1MultiSum (k - r - s) fun α =>
              ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 a)) r) (q.1, q.2) *
                f1IterY α (f1Piece (f1ToDrop 0 (g5ExpInvP0 b)) s) (q.1, q.2)) =
          ((r.factorial : ℂ))⁻¹ * (a / q.2 0) ^ r *
            (((k - r).factorial : ℂ))⁻¹ * (b / q.2 0) ^ (k - r) := by
        intro r hr
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [Finset.sum_eq_single (k - r)]
        · have hsub0 : k - r - (k - r) = 0 := Nat.sub_self _
          rw [hsub0]
          simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop, g5ExpInvP0]
          ring
        · intro s hs hne
          have hsk : s < k - r := lt_of_le_of_ne (by
            have := Finset.mem_range.mp hs; omega) hne
          unfold f1MultiSum
          refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
          have ha0' : a0 ≤ k - r - s := by have := Finset.mem_range.mp ha0; omega
          have ha1' : a1 ≤ k - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
          have hlen : (![a0, a1, k - r - s - a0 - a1] 0) + (![a0, a1, k - r - s - a0 - a1] 1) +
              (![a0, a1, k - r - s - a0 - a1] 2) ≠ 0 := by simp; omega
          dsimp only
          rw [g5a_expInvP0_iterY_zero b s _ hlen hq, mul_zero]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      rw [Finset.sum_congr rfl hterm]
      simp only [g5ExpInvP0, hd, ↓reduceIte]
      change _ = ((k.factorial : ℂ))⁻¹ * ((a + b) / q.2 0) ^ k
      have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      apply mul_left_cancel₀ hkf
      rw [← mul_assoc, mul_inv_cancel₀ hkf, one_mul, add_div, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hch : (k.factorial : ℂ) = (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hrk).symm
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
      rw [hch]; field_simp [hrf, hkrf]
    · simp [g5ExpInvP0, hd]
  refine ⟨h0, hadj, hprod c1 c2, g5a_expInvP0_analytic c,
    ⟨(g5a_expInvP0_analytic c).1, fun q _ => by simp [g5ExpInvP0]⟩, ?_, ?_⟩
  · intro d q hq
    calc f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 c) d q.1 q.2
        = f1ZProd 0 0 (g5ExpInvP0 (-c)) (g5ExpInvP0 c) d q.1 q.2 :=
          g5a_f1ZProd_congr hO 0 0 hadj (fun _ _ _ => rfl) d q hq
      _ = g5ExpInvP0 (-c + c) d q.1 q.2 := hprod (-c) c d q hq
      _ = f1ZOne d q.1 q.2 := by rw [neg_add_cancel]; exact h0 d q hq
  · intro d q hq
    calc f1ZProd 0 0 (g5ExpInvP0 c) (f1ZAdjoint 0 (g5ExpInvP0 c)) d q.1 q.2
        = f1ZProd 0 0 (g5ExpInvP0 c) (g5ExpInvP0 (-c)) d q.1 q.2 :=
          g5a_f1ZProd_congr hO 0 0 (fun _ _ _ => rfl) hadj d q hq
      _ = g5ExpInvP0 (c + -c) d q.1 q.2 := hprod c (-c) d q hq
      _ = f1ZOne d q.1 q.2 := by rw [add_neg_cancel]; exact h0 d q hq

private theorem g5a_expInvP0_ad_y0_neg2 (c : ℂ) :
    let q0 : F1PhasePt := (0, ![1, 0, 0])
    q0 ∈ f1ConicSector ∧ g5Ad (g5ExpInvP0 c) 0 (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by
  intro q0
  have hO := g5a_conicSector_open_conic.1
  have hq0 : q0 ∈ f1ConicSector := by simp [q0, f1ConicSector]
  refine ⟨hq0, ?_⟩
  have hadj := (g5a_expInvP0_algebra c c c).2.1
  -- Compute f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) at drops 0, 1, 2 at q0 = (0, ![1,0,0]).
  -- Notice y0 = 0 at q0, and f1DY 0 (y ↦ y 0) = 1 while all other f1IterY vanish!
  have hDY_y0 : ∀ (i : Fin 3) (q : F1PhasePt),
      f1DY i (fun z : F1PhasePt => z.1 0) q = if i = 0 then 1 else 0 := by
    intro i q
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
    have hL : (fun z : F1PhasePt => z.1 0) = L := rfl
    rw [f1DY, hL, L.fderiv]
    fin_cases i <;> simp [L]
  have hIterY_y0 : ∀ (α : Fin 3 → ℕ) (q : F1PhasePt),
      f1IterY α (fun z : F1PhasePt => z.1 0) q =
        if α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 then q.1 0
        else if α 0 = 1 ∧ α 1 = 0 ∧ α 2 = 0 then 1 else 0 := by
    intro α q
    have hconst0 : ∀ (i : Fin 3) (k : ℕ) (val : ℂ) (z : F1PhasePt),
        (f1DY i)^[k] (fun _ : F1PhasePt => val) z = if k = 0 then val else 0 := by
      intro i k val
      induction k with
      | zero => intro z; simp
      | succ k ih =>
        intro z
        rw [Function.iterate_succ_apply]
        have h0 : f1DY i (fun _ : F1PhasePt => val) = fun _ => 0 := by
          funext w; unfold f1DY; rw [fderiv_const_apply]; rfl
        rw [h0]
        cases k with
        | zero => simp
        | succ k =>
          have hiter0 : ∀ (m : ℕ) (w : F1PhasePt), (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) w = 0 := by
            intro m; induction m with
            | zero => intro _; rfl
            | succ m ihm =>
              intro w; rw [Function.iterate_succ_apply']
              have hfun : (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext ihm
              rw [hfun]; unfold f1DY; rw [fderiv_const_apply]; rfl
          simp [hiter0]
    unfold f1IterY
    cases h0 : α 0 with
    | zero =>
      rw [Function.iterate_zero_apply]
      cases h1 : α 1 with
      | zero =>
        rw [Function.iterate_zero_apply]
        cases h2 : α 2 with
        | zero => simp
        | succ k2 =>
          rw [Function.iterate_succ_apply]
          have h2z : f1DY 2 (fun z : F1PhasePt => z.1 0) = fun _ => 0 := funext fun z => by simp [hDY_y0]
          rw [h2z, hconst0]; simp
      | succ k1 =>
        rw [Function.iterate_succ_apply]
        have h1z : f1DY 1 (fun z : F1PhasePt => z.1 0) = fun _ => 0 := funext fun z => by simp [hDY_y0]
        rw [h1z]
        have h10 : (f1DY 1)^[k1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h10, hconst0]; simp
    | succ k0 =>
      rw [Function.iterate_succ_apply]
      have h01 : f1DY 0 (fun z : F1PhasePt => z.1 0) = fun _ => 1 := funext fun z => by simp [hDY_y0]
      rw [h01]
      cases k0 with
      | zero =>
        rw [Function.iterate_zero_apply]
        cases h1 : α 1 with
        | zero =>
          rw [Function.iterate_zero_apply]
          cases h2 : α 2 with
          | zero => simp
          | succ k2 =>
            rw [Function.iterate_succ_apply]
            have h20 : f1DY 2 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
              funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
            rw [h20, hconst0]; simp
        | succ k1 =>
          rw [Function.iterate_succ_apply]
          have h10 : f1DY 1 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
            funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
          rw [h10]
          have h10' : (f1DY 1)^[k1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
            funext fun z => by rw [hconst0]; split_ifs <;> rfl
          rw [h10', hconst0]; simp
      | succ k0' =>
        rw [Function.iterate_succ_apply]
        have h00 : f1DY 0 (fun _ : F1PhasePt => (1 : ℂ)) = fun _ => 0 := by
          funext z; unfold f1DY; rw [fderiv_const_apply]; rfl
        rw [h00]
        have h00' : (f1DY 0)^[k0'] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h00']
        have h10' : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 :=
          funext fun z => by rw [hconst0]; split_ifs <;> rfl
        rw [h10', hconst0]; simp
  -- Compute ∂_{p0}(c / p0) = -c / p0^2 at q0.
  have hDP0_inv : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 = -c := by
    have heq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1 = fun q : F1PhasePt => c * (q.2 0)⁻¹ := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0, div_eq_mul_inv]
    rw [heq, f1DP]
    let L : F1PhasePt →L[ℂ] ℂ := (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)
    have h1 : HasFDerivAt (fun q : F1PhasePt => (L q)⁻¹) ((-(L q0 ^ 2)⁻¹) • L) q0 := by
      have hinv : HasDerivAt (fun z : ℂ => z⁻¹) (-(L q0 ^ 2)⁻¹) (L q0) :=
        hasDerivAt_inv (by simp [L, q0])
      exact hinv.comp_hasFDerivAt q0 L.hasFDerivAt
    have h2 : HasFDerivAt (fun q : F1PhasePt => c * (L q)⁻¹) (c • ((-(L q0 ^ 2)⁻¹) • L)) q0 :=
      h1.const_mul c
    change (fderiv ℂ (fun q : F1PhasePt => c * (L q)⁻¹) q0) (0, Pi.single 0 1) = -c
    rw [h2.fderiv]
    simp [L, q0]
  have hDP0_one : f1DP 0 (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 = 0 := by
    have heq : f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0 = fun _ : F1PhasePt => (1 : ℂ) := by
      funext q; simp [f1Piece, f1ToDrop, g5ExpInvP0]
    rw [heq, f1DP, fderiv_const_apply]; rfl
  -- Expand g5Ad (E c) 0 (f1ZCoordY 0) (-2) at q0: right factor is E(-c) which has zero y-derivatives!
  have hAd_eq : g5Ad (g5ExpInvP0 c) 0 (f1ZCoordY 0) (-2) q0.1 q0.2 =
      f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0)) (g5ExpInvP0 (-c)) (-2) q0.1 q0.2 :=
    g5a_f1ZProd_congr hO 0 0 (fun _ _ _ => rfl) hadj (-2) q0 hq0
  rw [hAd_eq]
  -- Evaluate outer product at d = -2 (k = 2) using zero y-derivatives of g5ExpInvP0 (-c).
  have houter : f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0)) (g5ExpInvP0 (-c)) (-2) q0.1 q0.2 =
      ∑ r ∈ Finset.range 3,
        f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-(r : ℤ)) q0.1 q0.2 *
          g5ExpInvP0 (-c) (-((2 - r : ℕ) : ℤ)) q0.1 q0.2 := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-2 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-2 : ℤ)).toNat = 2 by norm_num]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr2 : r ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Finset.sum_eq_single (2 - r)]
    · have hsub0 : 2 - r - (2 - r) = 0 := Nat.sub_self _
      rw [hsub0]
      simp [f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]
    · intro s hs hne
      have hslt : s < 2 - r := lt_of_le_of_ne (by have := Finset.mem_range.mp hs; omega) hne
      unfold f1MultiSum
      refine Finset.sum_eq_zero fun a0 ha0 => Finset.sum_eq_zero fun a1 ha1 => ?_
      have ha0' : a0 ≤ 2 - r - s := by have := Finset.mem_range.mp ha0; omega
      have ha1' : a1 ≤ 2 - r - s - a0 := by have := Finset.mem_range.mp ha1; omega
      have hlen : (![a0, a1, 2 - r - s - a0 - a1] 0) + (![a0, a1, 2 - r - s - a0 - a1] 1) +
          (![a0, a1, 2 - r - s - a0 - a1] 2) ≠ 0 := by simp; omega
      dsimp only
      rw [g5a_expInvP0_iterY_zero (-c) s _ hlen hq0, mul_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  rw [houter, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  -- Evaluate f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) at d = 0, -1, -2 at q0.
  have hY0 : ∀ α : Fin 3 → ℕ, f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) q0 = 0 := by
    intro α
    have hconst0 : ∀ (i : Fin 3) (m : ℕ) (z : F1PhasePt),
        (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) z = 0 := by
      intro i m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro z; rw [Function.iterate_succ_apply']
        have hfun : (f1DY i)^[m] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext ihm
        rw [hfun]; unfold f1DY; rw [fderiv_const_apply]; rfl
    unfold f1IterY
    have h0 : (f1DY 0)^[α 0] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext (hconst0 0 _)
    rw [h0]
    have h1 : (f1DY 1)^[α 1] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := funext (hconst0 1 _)
    rw [h1, hconst0]
  have hy0_piece0 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0 = fun z : F1PhasePt => z.1 0 := by
    funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hy0_piece1 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1 = fun _ : F1PhasePt => (0 : ℂ) := by
    funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hy0_piece2 : f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 2 = fun _ : F1PhasePt => (0 : ℂ) := by
    funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
  have hP0 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) 0 q0.1 q0.2 = 0 := by
    simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
      f1Piece, f1ToDrop, f1ZCoordY, f1DropQ0, q0]
  have hP1 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-1) q0.1 q0.2 = 0 := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-1 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-1 : ℤ)).toNat = 1 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.sub_zero, Nat.sub_self, zero_add]
    change f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) = 0
    simp only [f1MultiSum, Finset.sum_range_succ, Finset.sum_range_zero,
      hy0_piece0, hy0_piece1, hIterY_y0, hY0, f1MultiFact, f1IterP,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.iterate_zero_apply, Function.iterate_one]
    have hq0y : q0.1 0 = 0 := rfl
    rw [hq0y]; norm_num; exact hDP0_one
  have hP2 : f1ZProd 0 0 (g5ExpInvP0 c) (f1ZCoordY 0) (-2) q0.1 q0.2 = -c := by
    unfold f1ZProd f1OfDrop f1DropProd
    simp only [zero_add, show (-2 : ℤ) ≤ 0 by norm_num, ↓reduceIte,
      show (0 - (-2 : ℤ)).toNat = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.sub_zero, Nat.sub_self, zero_add]
    change (f1MultiSum 2 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) +
      f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 0) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 2) q0)) +
      (f1MultiSum 1 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 1) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 1) q0)) +
      f1MultiSum 0 (fun α => ((f1MultiFact α : ℂ))⁻¹ *
        f1IterP α (f1Piece (f1ToDrop 0 (g5ExpInvP0 c)) 2) q0 *
        f1IterY α (f1Piece (f1ToDrop 0 (f1ZCoordY 0)) 0) q0) = -c
    simp only [f1MultiSum, Finset.sum_range_succ, Finset.sum_range_zero,
      hy0_piece0, hy0_piece1, hy0_piece2, hIterY_y0, hY0, f1MultiFact, f1IterP,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Function.iterate_zero_apply, Function.iterate_one]
    have hq0y : q0.1 0 = 0 := rfl
    rw [hq0y]; norm_num; exact hDP0_inv
  have hE0 : g5ExpInvP0 (-c) 0 q0.1 q0.2 = 1 := by simp [g5ExpInvP0]
  norm_num at hP0 hP1 hP2 ⊢
  rw [hP0, hP1, hP2, hE0]
  ring

private theorem g5a_clause4_witness (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    ∃ (k : Fin 3 → F1ZSym → F1ZSym)
      (φV φU : Fin 3 → Fin 3 → F1ZSym → F1ZSym)
      (T : Fin 3 → Fin 3 → F1ZSym)
      (CU CV : Fin 3 → Fin 3 → Fin 3 → F1ZSym),
      (∀ i, f1IsLocalOpMap f1ConicSector f1ConicSector (k i) id) ∧
      (∀ i j, f1IsLocalOpMap f1ConicSector f1ConicSector (φV i j) id ∧
        f1IsLocalOpMap f1ConicSector f1ConicSector (φU i j) id ∧
        g5IsNormalizedUnitary f1ConicSector (T i j) ∧
        g5SatisfiesOpPhysicalDescent f1ConicSector f1ConicSector (k i) (k j) (φV i j) (φU i j) (T i j)) ∧
      (∀ i j k',
        g5IsNormalizedUnitary f1ConicSector (CU i j k') ∧
        g5IsNormalizedUnitary f1ConicSector (CV i j k') ∧
        (∀ m P, f1ZIsAnalytic m f1ConicSector P →
          f1ZEqOn f1ConicSector (φU i j (φU j k' P)) (g5Ad (CU i j k') m (φU i k' P)) ∧
          f1ZEqOn f1ConicSector (φV i j (φV j k' P)) (g5Ad (CV i j k') m (φV i k' P))) ∧
        g5SatisfiesBothAssocDescent f1ConicSector (k i) (φU i j)
          (T i j) (T j k') (T i k') (CU i j k') (CV i j k')) ∧
      ∃ q ∈ f1ConicSector,
        T 0 1 (-1) q.1 q.2 ≠ 0 ∧
        T 1 2 (-1) q.1 q.2 ≠ 0 ∧
        CU 0 1 2 (-1) q.1 q.2 ≠ 0 ∧
        CV 0 1 2 (-1) q.1 q.2 ≠ 0 ∧
        CU 0 1 2 (-1) q.1 q.2 ≠ CV 0 1 2 (-1) q.1 q.2 ∧
        g5Ad (T 0 1) 0 (f1ZCoordY 0) (-2) q.1 q.2 ≠ 0 := by
  have ⟨hO, hC⟩ := g5a_conicSector_open_conic
  -- Build an m-independent local op map `ψ c` equal to `g5Ad (g5ExpInvP0 c) m` on every analytic symbol.
  have hψ_ex : ∀ c : ℂ, ∃ ψ : F1ZSym → F1ZSym,
      f1IsLocalOpMap f1ConicSector f1ConicSector ψ id ∧
      ∀ m P, f1ZIsAnalytic m f1ConicSector P →
        f1ZEqOn f1ConicSector (ψ P) (g5Ad (g5ExpInvP0 c) m P) := by
    intro c
    have hE := (g5a_expInvP0_algebra c c c).2.2.2
    have hEs := g5a_normUnit_adj hF1 hE
    obtain ⟨ψ, hcong, hadd, hsmul, hana_eq⟩ := g5a_extend_analytic_op f1ConicSector hO hC
      (fun m P => g5Ad (g5ExpInvP0 c) m P)
      (fun m P P' _ _ hEq => g5a_f1ZProd_congr hO m 0
        (g5a_f1ZProd_congr hO 0 m (fun _ _ _ => rfl) hEq) (fun _ _ _ => rfl))
      (fun m m' P hle hP => by
        have hEP_sh := (hF1.2.1 f1ConicSector 0 0 m m' (g5ExpInvP0 c) P (le_refl 0) hle hE.1 hP).1
        have hEP_A : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 c) P) := by
          simpa using g5a_f1ZProd_analytic hF1 hE.1 hP
        have h1 := (hF1.2.1 f1ConicSector m m' 0 0 (f1ZProd 0 m (g5ExpInvP0 c) P)
          (f1ZAdjoint 0 (g5ExpInvP0 c)) hle (le_refl 0) hEP_A hEs.1).1
        intro d q hq
        exact (g5a_f1ZProd_congr hO m' 0 hEP_sh (fun _ _ _ => rfl) d q hq).trans (h1 d q hq))
      (fun m s P1 P2 hP1 hP2 => by
        have hlin_prod_r : ∀ (m1 m2 : ℤ) (A B1 B2 : F1ZSym),
            f1ZIsAnalytic m1 f1ConicSector A → f1ZIsAnalytic m2 f1ConicSector B1 →
            f1ZIsAnalytic m2 f1ConicSector B2 →
            f1ZEqOn f1ConicSector (f1ZProd m1 m2 A (f1ZAdd B1 B2))
              (f1ZAdd (f1ZProd m1 m2 A B1) (f1ZProd m1 m2 A B2)) ∧
            f1ZEqOn f1ConicSector (f1ZProd m1 m2 A (f1ZSmul s B1))
              (f1ZSmul s (f1ZProd m1 m2 A B1)) := by
          intro m1 m2 A B1 B2 _ hB1 hB2
          constructor
          · intro d q hq
            simp only [f1ZAdd, f1ZProd, f1OfDrop]
            split_ifs with hd
            · unfold f1DropProd
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              unfold f1MultiSum
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              have hY := g5a_f1IterY_add hO (hB1.2.2.2.1 t).1 (hB2.2.2.2.1 t).1
                ![a0, a1, (m1 + m2 - d).toNat - r - t - a0 - a1] hq
              change _ * f1IterY _ (fun z => f1Piece (f1ToDrop m2 B1) t z + f1Piece (f1ToDrop m2 B2) t z) q = _
              rw [hY]; ring
            · simp
          · intro d q hq
            simp only [f1ZSmul, f1ZProd, f1OfDrop]
            split_ifs with hd
            · unfold f1DropProd
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              unfold f1MultiSum
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              have hY := g5a_f1IterY_smul hO s (hB1.2.2.2.1 t).1
                ![a0, a1, (m1 + m2 - d).toNat - r - t - a0 - a1] hq
              change _ * f1IterY _ (fun z => s * f1Piece (f1ToDrop m2 B1) t z) q = _
              rw [hY]; ring
            · simp
        have hlin_prod_l : ∀ (m1 m2 : ℤ) (A1 A2 B : F1ZSym),
            f1ZIsAnalytic m1 f1ConicSector A1 → f1ZIsAnalytic m1 f1ConicSector A2 →
            f1ZIsAnalytic m2 f1ConicSector B →
            f1ZEqOn f1ConicSector (f1ZProd m1 m2 (f1ZAdd A1 A2) B)
              (f1ZAdd (f1ZProd m1 m2 A1 B) (f1ZProd m1 m2 A2 B)) ∧
            f1ZEqOn f1ConicSector (f1ZProd m1 m2 (f1ZSmul s A1) B)
              (f1ZSmul s (f1ZProd m1 m2 A1 B)) := by
          intro m1 m2 A1 A2 B hA1 hA2 _
          constructor
          · intro d q hq
            simp only [f1ZAdd, f1ZProd, f1OfDrop]
            split_ifs with hd
            · unfold f1DropProd
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun t _ => ?_
              unfold f1MultiSum
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              have hP := g5a_f1IterP_add hO (hA1.2.2.2.1 r).1 (hA2.2.2.2.1 r).1
                ![a0, a1, (m1 + m2 - d).toNat - r - t - a0 - a1] hq
              change _ * f1IterP _ (fun z => f1Piece (f1ToDrop m1 A1) r z + f1Piece (f1ToDrop m1 A2) r z) q * _ = _
              rw [hP]; ring
            · simp
          · intro d q hq
            simp only [f1ZSmul, f1ZProd, f1OfDrop]
            split_ifs with hd
            · unfold f1DropProd
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => ?_
              unfold f1MultiSum
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a0 _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a1 _ => ?_
              have hP := g5a_f1IterP_smul hO s (hA1.2.2.2.1 r).1
                ![a0, a1, (m1 + m2 - d).toNat - r - t - a0 - a1] hq
              change _ * f1IterP _ (fun z => s * f1Piece (f1ToDrop m1 A1) r z) q * _ = _
              rw [hP]; ring
            · simp
        have hEP1 : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 c) P1) := by
          simpa using g5a_f1ZProd_analytic hF1 hE.1 hP1
        have hEP2 : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 c) P2) := by
          simpa using g5a_f1ZProd_analytic hF1 hE.1 hP2
        constructor
        · intro d q hq
          exact (g5a_f1ZProd_congr hO m 0 (hlin_prod_r 0 m _ P1 P2 hE.1 hP1 hP2).1 (fun _ _ _ => rfl) d q hq).trans
            ((hlin_prod_l m 0 _ _ _ hEP1 hEP2 hEs.1).1 d q hq)
        · intro d q hq
          exact (g5a_f1ZProd_congr hO m 0 (hlin_prod_r 0 m _ P1 P2 hE.1 hP1 hP2).2 (fun _ _ _ => rfl) d q hq).trans
            ((hlin_prod_l m 0 _ _ _ hEP1 hEP2 hEs.1).2 d q hq))
    refine ⟨ψ, ⟨hcong, ?_, hadd, hsmul, ?_, ?_, ?_⟩, hana_eq⟩
    · intro d q hq
      have h1A := g5a_f1ZIsAnalytic_one hO hC
      exact (hana_eq 0 f1ZOne h1A d q hq).trans
        ((g5a_f1ZProd_congr hO 0 0 (g5a_f1ZProd_one_right hF1 hE.1) (fun _ _ _ => rfl) d q hq).trans
          (hE.2.2.2 d q hq))
    · intro m P hP
      have hEP : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 c) P) := by
        simpa using g5a_f1ZProd_analytic hF1 hE.1 hP
      have hAdA : f1ZIsAnalytic m f1ConicSector (g5Ad (g5ExpInvP0 c) m P) := by
        simpa [g5Ad] using g5a_f1ZProd_analytic hF1 hEP hEs.1
      have hEq := hana_eq m P hP
      refine ⟨g5a_f1ZIsAnalytic_of_eqOn hAdA (fun d q hq => (hEq d q hq).symm), fun q hq => ?_⟩
      unfold f1Principal id
      rw [hEq m q hq]
      simp [g5Ad, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
        f1Piece, f1ToDrop, hE.2.1.2 q hq, hEs.2.1.2 q hq]
    · intro m n P Q hP hQ d q hq
      have hPQ := g5a_f1ZProd_analytic hF1 hP hQ
      have hEqP := hana_eq m P hP
      have hEqQ := hana_eq n Q hQ
      have hEP : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 c) P) := by
        simpa using g5a_f1ZProd_analytic hF1 hE.1 hP
      have hEQ : f1ZIsAnalytic n f1ConicSector (f1ZProd 0 n (g5ExpInvP0 c) Q) := by
        simpa using g5a_f1ZProd_analytic hF1 hE.1 hQ
      have hAdQ : f1ZIsAnalytic n f1ConicSector (g5Ad (g5ExpInvP0 c) n Q) := by
        simpa [g5Ad] using g5a_f1ZProd_analytic hF1 hEQ hEs.1
      rw [hana_eq (m + n) (f1ZProd m n P Q) hPQ d q hq]
      calc g5Ad (g5ExpInvP0 c) (m + n) (f1ZProd m n P Q) d q.1 q.2
          = f1ZProd (m + n) 0 (f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 c) P) Q) (f1ZAdjoint 0 (g5ExpInvP0 c)) d q.1 q.2 :=
            g5a_f1ZProd_congr hO (m + n) 0 (fun e z hz => by
              simpa using (g5a_f1ZProd_assoc hF1 hE.1 hP hQ e z hz).symm) (fun _ _ _ => rfl) d q hq
        _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 c) P) (f1ZProd n 0 Q (f1ZAdjoint 0 (g5ExpInvP0 c))) d q.1 q.2 := by
            simpa using g5a_f1ZProd_assoc hF1 hEP hQ hEs.1 d q hq
        _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 c) P) (f1ZProd n 0 (f1ZProd 0 n f1ZOne Q) (f1ZAdjoint 0 (g5ExpInvP0 c))) d q.1 q.2 :=
            g5a_f1ZProd_congr hO m n (fun _ _ _ => rfl)
              (g5a_f1ZProd_congr hO n 0 (fun e z hz => (g5a_f1ZProd_one_left hF1 hQ e z hz).symm) (fun _ _ _ => rfl)) d q hq
        _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 c) P) (f1ZProd n 0 (f1ZProd 0 n (f1ZProd 0 0 (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5ExpInvP0 c)) Q) (f1ZAdjoint 0 (g5ExpInvP0 c))) d q.1 q.2 :=
            g5a_f1ZProd_congr hO m n (fun _ _ _ => rfl)
              (g5a_f1ZProd_congr hO n 0 (g5a_f1ZProd_congr hO 0 n (fun e z hz => (hE.2.2.1 e z hz).symm) (fun _ _ _ => rfl)) (fun _ _ _ => rfl)) d q hq
        _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 c) P) (f1ZProd n 0 (f1ZProd 0 n (f1ZAdjoint 0 (g5ExpInvP0 c)) (f1ZProd 0 n (g5ExpInvP0 c) Q)) (f1ZAdjoint 0 (g5ExpInvP0 c))) d q.1 q.2 :=
            g5a_f1ZProd_congr hO m n (fun _ _ _ => rfl)
              (g5a_f1ZProd_congr hO n 0 (fun e z hz => by simpa using g5a_f1ZProd_assoc hF1 hEs.1 hE.1 hQ e z hz) (fun _ _ _ => rfl)) d q hq
        _ = f1ZProd m n (f1ZProd 0 m (g5ExpInvP0 c) P) (f1ZProd 0 n (f1ZAdjoint 0 (g5ExpInvP0 c)) (g5Ad (g5ExpInvP0 c) n Q)) d q.1 q.2 :=
            g5a_f1ZProd_congr hO m n (fun _ _ _ => rfl)
              (fun e z hz => by simpa [g5Ad] using g5a_f1ZProd_assoc hF1 hEs.1 hEQ hEs.1 e z hz) d q hq
        _ = f1ZProd m n (g5Ad (g5ExpInvP0 c) m P) (g5Ad (g5ExpInvP0 c) n Q) d q.1 q.2 := by
            simpa [g5Ad] using (g5a_f1ZProd_assoc hF1 hEP hEs.1 hAdQ d q hq).symm
        _ = f1ZProd m n (ψ P) (ψ Q) d q.1 q.2 :=
            g5a_f1ZProd_congr hO m n (fun e z hz => (hEqP e z hz).symm) (fun e z hz => (hEqQ e z hz).symm) d q hq
    · intro m P hP d q hq
      have hPs := g5a_f1ZAdjoint_analytic hF1 hP
      have hEqP := hana_eq m P hP
      have hEP : f1ZIsAnalytic m f1ConicSector (f1ZProd 0 m (g5ExpInvP0 c) P) := by
        simpa using g5a_f1ZProd_analytic hF1 hE.1 hP
      rw [hana_eq m (f1ZAdjoint m P) hPs d q hq]
      calc g5Ad (g5ExpInvP0 c) m (f1ZAdjoint m P) d q.1 q.2
          = f1ZProd m 0 (f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 (g5ExpInvP0 c))) (f1ZAdjoint m P))
              (f1ZAdjoint 0 (g5ExpInvP0 c)) d q.1 q.2 :=
            g5a_f1ZProd_congr hO m 0
              (g5a_f1ZProd_congr hO 0 m (fun e z hz => (g5a_f1ZAdjoint_invol hF1 hE.1 e z hz).symm) (fun _ _ _ => rfl))
              (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 (g5ExpInvP0 c)))
              (f1ZProd m 0 (f1ZAdjoint m P) (f1ZAdjoint 0 (g5ExpInvP0 c))) d q.1 q.2 := by
            simpa using g5a_f1ZProd_assoc hF1 (g5a_f1ZAdjoint_analytic hF1 hEs.1) hPs hEs.1 d q hq
        _ = f1ZProd 0 m (f1ZAdjoint 0 (f1ZAdjoint 0 (g5ExpInvP0 c)))
              (f1ZAdjoint m (f1ZProd 0 m (g5ExpInvP0 c) P)) d q.1 q.2 :=
            g5a_f1ZProd_congr hO 0 m (fun _ _ _ => rfl)
              (fun e z hz => by simpa using (g5a_f1ZAdjoint_prod hF1 hE.1 hP e z hz).symm) d q hq
        _ = f1ZAdjoint m (g5Ad (g5ExpInvP0 c) m P) d q.1 q.2 := by
            simpa [g5Ad] using (g5a_f1ZAdjoint_prod hF1 hEP hEs.1 d q hq).symm
        _ = f1ZAdjoint m (ψ P) d q.1 q.2 :=
            g5a_f1ZAdjoint_congr hO hC m (fun e z hz => (hEqP e z hz).symm) d q hq
  classical
  let ψ : ℂ → F1ZSym → F1ZSym := fun c => Classical.choose (hψ_ex c)
  have hψ_op : ∀ c, f1IsLocalOpMap f1ConicSector f1ConicSector (ψ c) id :=
    fun c => (Classical.choose_spec (hψ_ex c)).1
  have hψ_ad : ∀ c m P, f1ZIsAnalytic m f1ConicSector P →
      f1ZEqOn f1ConicSector (ψ c P) (g5Ad (g5ExpInvP0 c) m P) :=
    fun c => (Classical.choose_spec (hψ_ex c)).2
  have hψ_comp : ∀ a b m P, f1ZIsAnalytic m f1ConicSector P →
      f1ZEqOn f1ConicSector (ψ a (ψ b P)) (g5Ad (g5ExpInvP0 (a + b)) m P) := by
    intro a b m P hP
    have hEb := (g5a_expInvP0_algebra b b b).2.2.2
    have hEa := (g5a_expInvP0_algebra a a a).2.2.2
    have hψbP := ((hψ_op b).2.2.2.2.1 m P hP).1
    intro d q hq
    calc ψ a (ψ b P) d q.1 q.2
        = g5Ad (g5ExpInvP0 a) m (ψ b P) d q.1 q.2 := hψ_ad a m (ψ b P) hψbP d q hq
      _ = g5Ad (g5ExpInvP0 a) m (g5Ad (g5ExpInvP0 b) m P) d q.1 q.2 :=
          g5a_f1ZProd_congr hO m 0 (g5a_f1ZProd_congr hO 0 m (fun _ _ _ => rfl) (hψ_ad b m P hP))
            (fun _ _ _ => rfl) d q hq
      _ = g5Ad (f1ZProd 0 0 (g5ExpInvP0 a) (g5ExpInvP0 b)) m P d q.1 q.2 :=
          g5a_ad_comp hF1 hEa hEb hP d q hq
      _ = g5Ad (g5ExpInvP0 (a + b)) m P d q.1 q.2 :=
          g5a_f1ZProd_congr hO m 0
            (g5a_f1ZProd_congr hO 0 m (g5a_expInvP0_algebra a a b).2.2.1 (fun _ _ _ => rfl))
            (g5a_f1ZAdjoint_congr hO hC 0 (g5a_expInvP0_algebra a a b).2.2.1) d q hq
  have hψ_fixE : ∀ a b : ℂ, f1ZEqOn f1ConicSector (ψ a (g5ExpInvP0 b)) (g5ExpInvP0 b) := by
    intro a b d q hq
    have hEa := (g5a_expInvP0_algebra a a a).2.2.2
    have hEb := (g5a_expInvP0_algebra b b b).2.2.2
    calc ψ a (g5ExpInvP0 b) d q.1 q.2
        = g5Ad (g5ExpInvP0 a) 0 (g5ExpInvP0 b) d q.1 q.2 := hψ_ad a 0 _ hEb.1 d q hq
      _ = f1ZProd 0 0 (g5ExpInvP0 (a + b)) (g5ExpInvP0 (-a)) d q.1 q.2 :=
          g5a_f1ZProd_congr hO 0 0 (g5a_expInvP0_algebra a a b).2.2.1
            (g5a_expInvP0_algebra a a a).2.1 d q hq
      _ = g5ExpInvP0 (a + b + -a) d q.1 q.2 := (g5a_expInvP0_algebra a (a + b) (-a)).2.2.1 d q hq
      _ = g5ExpInvP0 b d q.1 q.2 := by rw [show a + b + -a = b by ring]
  let u : Fin 3 → Fin 3 → ℂ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let t : Fin 3 → Fin 3 → ℂ := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then (1 / 2 : ℂ) else 0
  let v : Fin 3 → Fin 3 → ℂ := fun i j => t i j + u i j
  let cu : Fin 3 → Fin 3 → Fin 3 → ℂ := fun i j k' => u i j + u j k' - u i k'
  let cv : Fin 3 → Fin 3 → Fin 3 → ℂ := fun i j k' => v i j + v j k' - v i k'
  refine ⟨fun _ => id, fun i j => ψ (v i j), fun i j => ψ (u i j),
    fun i j => g5ExpInvP0 (t i j),
    fun i j k' => g5ExpInvP0 (cu i j k'), fun i j k' => g5ExpInvP0 (cv i j k'),
    ?_, ?_, ?_, ?_⟩
  · intro _
    exact ⟨fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun _ _ hP => ⟨hP, fun _ _ => rfl⟩, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  · intro i j
    refine ⟨hψ_op (v i j), hψ_op (u i j), (g5a_expInvP0_algebra (t i j) 0 0).2.2.2,
      fun m P hP d q hq => ?_⟩
    have hEt := (g5a_expInvP0_algebra (t i j) 0 0).2.2.2
    have hEu := (g5a_expInvP0_algebra (u i j) 0 0).2.2.2
    calc ψ (v i j) P d q.1 q.2
        = g5Ad (g5ExpInvP0 (t i j + u i j)) m P d q.1 q.2 := hψ_ad (v i j) m P hP d q hq
      _ = g5Ad (f1ZProd 0 0 (g5ExpInvP0 (t i j)) (g5ExpInvP0 (u i j))) m P d q.1 q.2 :=
          g5a_f1ZProd_congr hO m 0
            (g5a_f1ZProd_congr hO 0 m (fun e z hz => ((g5a_expInvP0_algebra 0 (t i j) (u i j)).2.2.1 e z hz).symm) (fun _ _ _ => rfl))
            (g5a_f1ZAdjoint_congr hO hC 0 (fun e z hz => ((g5a_expInvP0_algebra 0 (t i j) (u i j)).2.2.1 e z hz).symm)) d q hq
      _ = g5Ad (g5ExpInvP0 (t i j)) m (g5Ad (g5ExpInvP0 (u i j)) m P) d q.1 q.2 :=
          (g5a_ad_comp hF1 hEt hEu hP d q hq).symm
      _ = g5Ad (g5ExpInvP0 (t i j)) m (ψ (u i j) P) d q.1 q.2 :=
          g5a_f1ZProd_congr hO m 0
            (g5a_f1ZProd_congr hO 0 m (fun _ _ _ => rfl) (fun e z hz => (hψ_ad (u i j) m P hP e z hz).symm))
            (fun _ _ _ => rfl) d q hq
  · intro i j k'
    refine ⟨(g5a_expInvP0_algebra (cu i j k') 0 0).2.2.2, (g5a_expInvP0_algebra (cv i j k') 0 0).2.2.2,
      fun m P hP => ⟨?_, ?_⟩, ?_⟩
    · intro d q hq
      have hEcu := (g5a_expInvP0_algebra (cu i j k') 0 0).2.2.2
      have hEuik := (g5a_expInvP0_algebra (u i k') 0 0).2.2.2
      calc ψ (u i j) (ψ (u j k') P) d q.1 q.2
          = g5Ad (g5ExpInvP0 (u i j + u j k')) m P d q.1 q.2 := hψ_comp (u i j) (u j k') m P hP d q hq
        _ = g5Ad (g5ExpInvP0 (cu i j k' + u i k')) m P d q.1 q.2 := by
            rw [show cu i j k' + u i k' = u i j + u j k' by simp [cu]]
        _ = g5Ad (f1ZProd 0 0 (g5ExpInvP0 (cu i j k')) (g5ExpInvP0 (u i k'))) m P d q.1 q.2 :=
            g5a_f1ZProd_congr hO m 0
              (g5a_f1ZProd_congr hO 0 m (fun e z hz => ((g5a_expInvP0_algebra 0 (cu i j k') (u i k')).2.2.1 e z hz).symm) (fun _ _ _ => rfl))
              (g5a_f1ZAdjoint_congr hO hC 0 (fun e z hz => ((g5a_expInvP0_algebra 0 (cu i j k') (u i k')).2.2.1 e z hz).symm)) d q hq
        _ = g5Ad (g5ExpInvP0 (cu i j k')) m (g5Ad (g5ExpInvP0 (u i k')) m P) d q.1 q.2 :=
            (g5a_ad_comp hF1 hEcu hEuik hP d q hq).symm
        _ = g5Ad (g5ExpInvP0 (cu i j k')) m (ψ (u i k') P) d q.1 q.2 :=
            g5a_f1ZProd_congr hO m 0
              (g5a_f1ZProd_congr hO 0 m (fun _ _ _ => rfl) (fun e z hz => (hψ_ad (u i k') m P hP e z hz).symm))
              (fun _ _ _ => rfl) d q hq
    · intro d q hq
      have hEcv := (g5a_expInvP0_algebra (cv i j k') 0 0).2.2.2
      have hEvik := (g5a_expInvP0_algebra (v i k') 0 0).2.2.2
      calc ψ (v i j) (ψ (v j k') P) d q.1 q.2
          = g5Ad (g5ExpInvP0 (v i j + v j k')) m P d q.1 q.2 := hψ_comp (v i j) (v j k') m P hP d q hq
        _ = g5Ad (g5ExpInvP0 (cv i j k' + v i k')) m P d q.1 q.2 := by
            rw [show cv i j k' + v i k' = v i j + v j k' by simp [cv]]
        _ = g5Ad (f1ZProd 0 0 (g5ExpInvP0 (cv i j k')) (g5ExpInvP0 (v i k'))) m P d q.1 q.2 :=
            g5a_f1ZProd_congr hO m 0
              (g5a_f1ZProd_congr hO 0 m (fun e z hz => ((g5a_expInvP0_algebra 0 (cv i j k') (v i k')).2.2.1 e z hz).symm) (fun _ _ _ => rfl))
              (g5a_f1ZAdjoint_congr hO hC 0 (fun e z hz => ((g5a_expInvP0_algebra 0 (cv i j k') (v i k')).2.2.1 e z hz).symm)) d q hq
        _ = g5Ad (g5ExpInvP0 (cv i j k')) m (g5Ad (g5ExpInvP0 (v i k')) m P) d q.1 q.2 :=
            (g5a_ad_comp hF1 hEcv hEvik hP d q hq).symm
        _ = g5Ad (g5ExpInvP0 (cv i j k')) m (ψ (v i k') P) d q.1 q.2 :=
            g5a_f1ZProd_congr hO m 0
              (g5a_f1ZProd_congr hO 0 m (fun _ _ _ => rfl) (fun e z hz => (hψ_ad (v i k') m P hP e z hz).symm))
              (fun _ _ _ => rfl) d q hq
    · intro d q hq
      have hbal : t i j + t j k' + cu i j k' = cv i j k' + t i k' := by simp [cu, cv, v]; ring
      calc f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 (t i j)) (ψ (u i j) (g5ExpInvP0 (t j k')))) (g5ExpInvP0 (cu i j k')) d q.1 q.2
          = f1ZProd 0 0 (f1ZProd 0 0 (g5ExpInvP0 (t i j)) (g5ExpInvP0 (t j k'))) (g5ExpInvP0 (cu i j k')) d q.1 q.2 :=
            g5a_f1ZProd_congr hO 0 0 (g5a_f1ZProd_congr hO 0 0 (fun _ _ _ => rfl) (hψ_fixE (u i j) (t j k')))
              (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (g5ExpInvP0 (t i j + t j k')) (g5ExpInvP0 (cu i j k')) d q.1 q.2 :=
            g5a_f1ZProd_congr hO 0 0 (g5a_expInvP0_algebra 0 (t i j) (t j k')).2.2.1 (fun _ _ _ => rfl) d q hq
        _ = g5ExpInvP0 (t i j + t j k' + cu i j k') d q.1 q.2 :=
            (g5a_expInvP0_algebra 0 (t i j + t j k') (cu i j k')).2.2.1 d q hq
        _ = g5ExpInvP0 (cv i j k' + t i k') d q.1 q.2 := by rw [hbal]
        _ = f1ZProd 0 0 (g5ExpInvP0 (cv i j k')) (g5ExpInvP0 (t i k')) d q.1 q.2 :=
            ((g5a_expInvP0_algebra 0 (cv i j k') (t i k')).2.2.1 d q hq).symm
  · obtain ⟨hq0, had0⟩ := g5a_expInvP0_ad_y0_neg2 (1 / 2 : ℂ)
    refine ⟨(0, ![1, 0, 0]), hq0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [g5ExpInvP0, t]
    · simp [g5ExpInvP0, t]
    · simp [g5ExpInvP0, cu, u]
    · simp [g5ExpInvP0, cv, v, t, u]; norm_num
    · simp [g5ExpInvP0, cu, cv, v, t, u]; norm_num
    · have ht01 : t 0 1 = (1 / 2 : ℂ) := by simp [t]
      dsimp only
      rw [ht01, had0]; norm_num

/-! ### Reverse-Flow Analyticity Helper for Analytic-Guarded Reference Inverses (`g5a_revTransport_analytic`) -/

private theorem g5a_hasDerivAt_pi {f : ℂ → F1Coord} {f' : F1Coord} {t : ℂ}
    (h : ∀ i, HasDerivAt (fun τ => f τ i) (f' i) t) : HasDerivAt f f' t := by
  have hf : HasFDerivAt f (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.id ℂ ℂ).smulRight (f' i)) t :=
    hasFDerivAt_pi.mpr fun i => (h i).hasFDerivAt
  have h1 := hf.hasDerivAt
  have hEq : (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.id ℂ ℂ).smulRight (f' i)) (1 : ℂ) = f' := by
    ext i; simp
  rwa [hEq] at h1

private theorem g5a_hasDerivAt_comp_poisson
    {H : F1PhasePt → ℂ} {Φ : ℂ → F1PhasePt → F1PhasePt} {f : F1PhasePt → ℂ} {t : ℂ} {q : F1PhasePt}
    (hΦ_q : AnalyticAt ℂ (Φ t) q) (hf : AnalyticAt ℂ f (Φ t q))
    (hODE : ∀ i : Fin 3,
      HasDerivAt (fun τ => (Φ τ q).1 i) (f1Poisson H (fun w => (Φ t w).1 i) q) t ∧
      HasDerivAt (fun τ => (Φ τ q).2 i) (f1Poisson H (fun w => (Φ t w).2 i) q) t) :
    HasDerivAt (fun τ => f (Φ τ q)) (f1Poisson H (fun w => f (Φ t w)) q) t := by
  have hDecomp : ∀ (L : F1PhasePt →L[ℂ] ℂ) (u : F1PhasePt),
      L u = ∑ i : Fin 3, (u.1 i * L (Pi.single i 1, 0) + u.2 i * L (0, Pi.single i 1)) := fun L u => by
    have hu : u = ∑ i : Fin 3, (u.1 i • ((Pi.single i 1, 0) : F1PhasePt) + u.2 i • ((0, Pi.single i 1) : F1PhasePt)) := by
      apply Prod.ext <;>
        (funext j; fin_cases j <;> simp [Fin.sum_univ_three])
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_add, map_smul, map_smul]; rfl
  let u_t : F1PhasePt :=
    (fun i => f1Poisson H (fun w => (Φ t w).1 i) q, fun i => f1Poisson H (fun w => (Φ t w).2 i) q)
  have hΦ_d : HasDerivAt (fun τ => Φ τ q) u_t t :=
    (g5a_hasDerivAt_pi fun i => (hODE i).1).prodMk (g5a_hasDerivAt_pi fun i => (hODE i).2)
  have hcomp : HasDerivAt (fun τ => f (Φ τ q)) ((fderiv ℂ f (Φ t q)) u_t) t :=
    hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t hΦ_d
  convert hcomp using 1
  rw [hDecomp (fderiv ℂ f (Φ t q)) u_t]
  have hDir : ∀ v : F1PhasePt,
      fderiv ℂ (fun w => f (Φ t w)) q v =
        ∑ i : Fin 3, (fderiv ℂ (fun w => (Φ t w).1 i) q v * f1DY i f (Φ t q) +
          fderiv ℂ (fun w => (Φ t w).2 i) q v * f1DP i f (Φ t q)) := fun v => by
    have hc := (hf.differentiableAt.hasFDerivAt.comp q hΦ_q.differentiableAt.hasFDerivAt).fderiv
    change fderiv ℂ (f ∘ Φ t) q v = _; rw [hc, ContinuousLinearMap.comp_apply]
    rw [hDecomp (fderiv ℂ f (Φ t q)) (fderiv ℂ (Φ t) q v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (fderiv ℂ (Φ t) q v).1 i = fderiv ℂ (fun w => (Φ t w).1 i) q v := by
      have hp := ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).hasFDerivAt.comp q
        hΦ_q.differentiableAt.hasFDerivAt
      exact (congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hp.fderiv).symm
    have h2 : (fderiv ℂ (Φ t) q v).2 i = fderiv ℂ (fun w => (Φ t w).2 i) q v := by
      have hp := ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).hasFDerivAt.comp q
        hΦ_q.differentiableAt.hasFDerivAt
      exact (congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v) hp.fderiv).symm
    rw [h1, h2]; rfl
  unfold u_t f1Poisson f1DY f1DP
  simp only [hDir, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold f1DY f1DP; ring

private theorem g5a_revStarTimeDom_exists {D_t : Set ℂ} {t0 : ℂ}
    (hDt : f4IsStarTimeDom D_t) (ht0 : t0 ∈ D_t) :
    ∃ D_rev : Set ℂ, f4IsStarTimeDom D_rev ∧ t0 ∈ D_rev ∧ ∀ s ∈ D_rev, t0 - s ∈ D_t := by
  let K_seg : Set ℂ := (fun σ : ℝ => ((1 - σ : ℝ) : ℂ) * t0) '' Set.Icc (0 : ℝ) 1
  have hK_comp : IsCompact K_seg :=
    isCompact_Icc.image ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const)
  have hK_sub : K_seg ⊆ D_t := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact hDt.2.2 t0 ht0 (1 - σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hCover : ∀ z : K_seg, ∃ r > 0, Metric.ball z.1 (2 * r) ⊆ D_t := fun z => by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hDt.1 z.1 (hK_sub z.2)
    exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hball⟩
  choose r hr hball using hCover
  obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover (fun z : K_seg => Metric.ball z.1 (r z))
    (fun z => Metric.isOpen_ball) (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr ⟨z, hz⟩)⟩)
  have hFne : F.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp; subst hEmp
    have h0K : t0 ∈ K_seg := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have := hF h0K; simp at this
  let δ : ℝ := F.inf' hFne r
  have hδ : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun z _ => hr z
  have hBallSub : ∀ z ∈ K_seg, Metric.ball z δ ⊆ D_t := fun z hz w hw => by
    obtain ⟨u, huF, hzu⟩ := Set.mem_iUnion₂.mp (hF hz)
    have hδle : δ ≤ r u := Finset.inf'_le r huF
    refine hball u ?_
    rw [Metric.mem_ball] at hzu hw ⊢
    calc dist w u.1 ≤ dist w z + dist z u.1 := dist_triangle w z u.1
      _ < δ + r u := add_lt_add hw hzu
      _ ≤ 2 * r u := by linarith
  let D_rev : Set ℂ := {s : ℂ | ∃ σ ∈ Set.Icc (0 : ℝ) 1, ‖s - (σ : ℂ) * t0‖ < δ}
  have hDeq : D_rev = ⋃ σ : {σ : ℝ // σ ∈ Set.Icc (0 : ℝ) 1}, Metric.ball ((σ.1 : ℂ) * t0) δ := by
    ext s; simp [D_rev, Metric.mem_ball, dist_eq_norm]
  refine ⟨D_rev, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hDeq]; exact isOpen_iUnion fun _ => Metric.isOpen_ball
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hδ⟩
  · rintro s ⟨σ, hσ, hs⟩ lam hlam
    refine ⟨lam * σ, ⟨mul_nonneg hlam.1 hσ.1, by nlinarith [hlam.1, hlam.2, hσ.1, hσ.2]⟩, ?_⟩
    have hEq1 : (lam : ℂ) * s - ((lam * σ : ℝ) : ℂ) * t0 = (lam : ℂ) * (s - (σ : ℂ) * t0) := by push_cast; ring
    rw [hEq1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.1]
    calc lam * ‖s - (σ : ℂ) * t0‖ ≤ 1 * ‖s - (σ : ℂ) * t0‖ := mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)
      _ = ‖s - (σ : ℂ) * t0‖ := one_mul _
      _ < δ := hs
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hδ⟩
  · rintro s ⟨σ, hσ, hs⟩
    refine hBallSub (((1 - σ : ℝ) : ℂ) * t0) ⟨σ, hσ, rfl⟩ ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hEq1 : (t0 - s) - ((1 - σ : ℝ) : ℂ) * t0 = -(s - (σ : ℂ) * t0) := by push_cast; ring
    rw [hEq1, norm_neg]; exact hs

private theorem g5a_revTransport_analytic
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D_t : Set ℂ} {Ω_μ : Set E} {U_src_big O_mid U_V_src W_U U_U_big W_rev : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt} {B : ℂ → E → F1ZSym}
    {t0 : ℂ} {μ0 : E}
    (ht0 : t0 ∈ D_t) (hμ0 : μ0 ∈ Ω_μ)
    (hFlowMid : f4IsClassicalTubeFlow D_t Ω_μ U_src_big O_mid U_U_big H Φ Ψ)
    (hFlow_WU : f4IsClassicalTubeFlow D_t Ω_μ U_V_src W_U U_U_big H Φ Ψ)
    (hB_ana : f4FamilyIsAnalytic 1 (D_t ×ˢ Ω_μ) U_U_big (fun x : ℂ × E => B x.1 x.2))
    (hB_princ : ∀ t ∈ D_t, ∀ μ ∈ Ω_μ, ∀ q ∈ U_U_big, f1Principal 1 (B t μ) q = H t μ q)
    (hOrev : IsOpen W_rev) (hCrev : f1IsConic W_rev) (hrev_mid : W_rev ⊆ O_mid)
    (hSrcMid : ∀ τ ∈ D_t, ∀ z ∈ U_V_src, Ψ τ μ0 z ∈ O_mid)
    (hΨrev : ∀ q ∈ W_rev, Ψ t0 μ0 q ∈ W_U)
    {m : ℤ} {R : F1ZSym} (hR : f1ZIsAnalytic m W_U R) :
    f1ZIsAnalytic m W_rev
      (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ0))
        (f4RevPhi (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) t0)
        (f4RevPsi (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) t0) m R t0) := by
  obtain ⟨D_rev, hDrev, ht0_rev, hDrev_sub⟩ := g5a_revStarTimeDom_exists hFlowMid.1 ht0
  have hOmid_big : O_mid ⊆ U_U_big := hFlowMid.2.2.2.2.2.2.2.2.1
  have hWU_big : W_U ⊆ U_U_big := hFlow_WU.2.2.2.2.2.2.2.2.1
  let H_rev : ℂ → ℂ → F1PhasePt → ℂ := fun s _ q => -(H (t0 - s) μ0 q)
  let Φ_rev : ℂ → ℂ → F1PhasePt → F1PhasePt := fun s _ q =>
    f4RevPhi (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) t0 s q
  let Ψ_rev : ℂ → ℂ → F1PhasePt → F1PhasePt := fun s _ z =>
    f4RevPsi (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) t0 s z
  let B_rev : ℂ → ℂ → F1ZSym := fun s _ => f1ZSmul (-1) (B (t0 - s) μ0)
  have hRevFlow : f4IsClassicalTubeFlow D_rev (Set.univ : Set ℂ) W_U ∅ O_mid H_rev Φ_rev Ψ_rev := by
    refine ⟨hDrev, isOpen_univ, hFlow_WU.2.2.2.2.1, hFlow_WU.2.2.2.2.2.1, isOpen_empty,
      fun _ h => h.elim, hFlowMid.2.2.2.2.1, hFlowMid.2.2.2.2.2.1, Set.empty_subset _,
      ?_, ?_, ?_, ?_, fun _ _ _ _ _ h => h.elim, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hts := hDrev_sub x.1 hx.1
      have h1 := (hFlowMid.2.2.2.2.2.2.2.2.2.1 (t0 - x.1, μ0, x.2.2) ⟨hts, hμ0, hOmid_big hx.2.2⟩).comp
        (f := fun y : ℂ × ℂ × F1PhasePt => (t0 - y.1, μ0, y.2.2))
        ((analyticAt_const.sub analyticAt_fst).prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
      exact h1.neg
    · intro s hs _ _ q hq c hc
      change -(H (t0 - s) μ0 (q.1, c • q.2)) = c ^ (1 : ℤ) * -(H (t0 - s) μ0 q)
      rw [hFlowMid.2.2.2.2.2.2.2.2.2.2.1 (t0 - s) (hDrev_sub s hs) μ0 hμ0 q (hOmid_big hq) c hc]; ring
    · intro x hx
      have hts := hDrev_sub x.1 hx.1
      have hΦx := (hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - x.1) hts μ0 hμ0 x.2.2 hx.2.2).1
      have hΦa : AnalyticAt ℂ (fun y : ℂ × ℂ × F1PhasePt => Φ (t0 - y.1) μ0 y.2.2) x :=
        (hFlowMid.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - x.1, μ0, x.2.2) ⟨hts, hμ0, hOmid_big hx.2.2⟩).comp
          (f := fun y : ℂ × ℂ × F1PhasePt => (t0 - y.1, μ0, y.2.2))
          ((analyticAt_const.sub analyticAt_fst).prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
      exact (hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0, μ0, Φ (t0 - x.1) μ0 x.2.2) ⟨ht0, hμ0, hΦx⟩).comp
        (f := fun y : ℂ × ℂ × F1PhasePt => (t0, μ0, Φ (t0 - y.1) μ0 y.2.2))
        (analyticAt_const.prod (analyticAt_const.prod hΦa))
    · intro x hx
      have hts := hDrev_sub x.1 hx.1
      have hΦz := (hFlow_WU.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t0 ht0 μ0 hμ0 x.2.2 hx.2.2).1
      have hΦa : AnalyticAt ℂ (fun y : ℂ × ℂ × F1PhasePt => Φ t0 μ0 y.2.2) x :=
        (hFlow_WU.2.2.2.2.2.2.2.2.2.2.2.1 (t0, μ0, x.2.2) ⟨ht0, hμ0, hWU_big hx.2.2⟩).comp
          (f := fun y : ℂ × ℂ × F1PhasePt => (t0, μ0, y.2.2))
          (analyticAt_const.prod (analyticAt_const.prod (analyticAt_snd.comp analyticAt_snd)))
      exact (hFlow_WU.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - x.1, μ0, Φ t0 μ0 x.2.2) ⟨hts, hμ0, hΦz⟩).comp
        (f := fun y : ℂ × ℂ × F1PhasePt => (t0 - y.1, μ0, Φ t0 μ0 y.2.2))
        ((analyticAt_const.sub analyticAt_fst).prod (analyticAt_const.prod hΦa))
    · intro s hs _ _ z hz
      have hts := hDrev_sub s hs
      have hΦz := hFlow_WU.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t0 ht0 μ0 hμ0 z hz
      refine ⟨hSrcMid (t0 - s) hts (Φ t0 μ0 z) hΦz.1, ?_⟩
      unfold Φ_rev Ψ_rev f4RevPhi f4RevPsi; dsimp only
      rw [(hFlow_WU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - s) hts μ0 hμ0 (Φ t0 μ0 z) hΦz.1).2, hΦz.2]
    · intro _ _ q hq
      unfold Φ_rev f4RevPhi; rw [sub_zero]
      exact (hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t0 ht0 μ0 hμ0 q hq).2
    · intro _ _ z hz
      unfold Ψ_rev f4RevPsi; rw [sub_zero]
      exact (hFlow_WU.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t0 ht0 μ0 hμ0 z hz).2
    · intro s hs _ _ q hq c hc
      have hts := hDrev_sub s hs
      unfold Φ_rev f4RevPhi; dsimp only
      rw [hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - s) hts μ0 hμ0 q (hOmid_big hq) c hc,
        hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t0 ht0 μ0 hμ0 _
          (hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - s) hts μ0 hμ0 q hq).1 c hc]
    · intro s hs _ _ z hz c hc
      have hts := hDrev_sub s hs
      unfold Ψ_rev f4RevPsi; dsimp only
      rw [hFlow_WU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t0 ht0 μ0 hμ0 z (hWU_big hz) c hc,
        hFlow_WU.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - s) hts μ0 hμ0 _
          (hFlow_WU.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t0 ht0 μ0 hμ0 z hz).1 c hc]
    · intro s hs _ _ q hq i
      have hts := hDrev_sub s hs
      have hΦq_src := (hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - s) hts μ0 hμ0 q hq).1
      have hΦ_an_q : AnalyticAt ℂ (Φ (t0 - s) μ0) q :=
        (hFlowMid.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - s, μ0, q) ⟨hts, hμ0, hOmid_big hq⟩).comp
          (f := fun z : F1PhasePt => (t0 - s, μ0, z))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      have hΨ_an : AnalyticAt ℂ (Ψ t0 μ0) (Φ (t0 - s) μ0 q) :=
        (hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0, μ0, Φ (t0 - s) μ0 q) ⟨ht0, hμ0, hΦq_src⟩).comp
          (f := fun z : F1PhasePt => (t0, μ0, z))
          (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
      have hneg_d : HasDerivAt (fun τ : ℂ => t0 - τ) (-1) s := (hasDerivAt_id s).const_sub t0
      have hNegP : ∀ g : F1PhasePt → ℂ, f1Poisson (H_rev s 0) g q = -f1Poisson (H (t0 - s) μ0) g q := fun g => by
        unfold f1Poisson H_rev
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
        have hdp : f1DP j (fun w => -(H (t0 - s) μ0 w)) q = -f1DP j (H (t0 - s) μ0) q := by
          unfold f1DP; change (fderiv ℂ (-(H (t0 - s) μ0)) q) _ = _; rw [fderiv_neg]; rfl
        have hdy : f1DY j (fun w => -(H (t0 - s) μ0 w)) q = -f1DY j (H (t0 - s) μ0) q := by
          unfold f1DY; change (fderiv ℂ (-(H (t0 - s) μ0)) q) _ = _; rw [fderiv_neg]; rfl
        rw [hdp, hdy]; ring
      constructor
      · have hf : AnalyticAt ℂ (fun w => (Ψ t0 μ0 w).1 i) (Φ (t0 - s) μ0 q) :=
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _ |>.comp hΨ_an
        have hd1 := g5a_hasDerivAt_comp_poisson (H := H (t0 - s) μ0) (Φ := fun τ => Φ τ μ0) (t := t0 - s)
          hΦ_an_q hf (fun j => hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (t0 - s) hts μ0 hμ0 q (hOmid_big hq) j)
        have hd2 : HasDerivAt (fun τ => (Φ_rev τ 0 q).1 i)
            (f1Poisson (H (t0 - s) μ0) (fun w => (Ψ t0 μ0 (Φ (t0 - s) μ0 w)).1 i) q * -1) s := hd1.comp s hneg_d
        have hEq : f1Poisson (H_rev s 0) (fun w => (Φ_rev s 0 w).1 i) q =
            f1Poisson (H (t0 - s) μ0) (fun w => (Ψ t0 μ0 (Φ (t0 - s) μ0 w)).1 i) q * -1 := by
          rw [hNegP]; unfold Φ_rev f4RevPhi; ring
        rwa [hEq]
      · have hf : AnalyticAt ℂ (fun w => (Ψ t0 μ0 w).2 i) (Φ (t0 - s) μ0 q) :=
          ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _ |>.comp hΨ_an
        have hd1 := g5a_hasDerivAt_comp_poisson (H := H (t0 - s) μ0) (Φ := fun τ => Φ τ μ0) (t := t0 - s)
          hΦ_an_q hf (fun j => hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (t0 - s) hts μ0 hμ0 q (hOmid_big hq) j)
        have hd2 : HasDerivAt (fun τ => (Φ_rev τ 0 q).2 i)
            (f1Poisson (H (t0 - s) μ0) (fun w => (Ψ t0 μ0 (Φ (t0 - s) μ0 w)).2 i) q * -1) s := hd1.comp s hneg_d
        have hEq : f1Poisson (H_rev s 0) (fun w => (Φ_rev s 0 w).2 i) q =
            f1Poisson (H (t0 - s) μ0) (fun w => (Ψ t0 μ0 (Φ (t0 - s) μ0 w)).2 i) q * -1 := by
          rw [hNegP]; unfold Φ_rev f4RevPhi; ring
        rwa [hEq]
  have hRevLeft : ∀ s ∈ D_rev, ∀ μ ∈ (Set.univ : Set ℂ), ∀ q ∈ O_mid,
      Φ_rev s μ q ∈ W_U → Ψ_rev s μ (Φ_rev s μ q) = q := by
    intro s hs _ _ q hq _
    have hts := hDrev_sub s hs
    have hΦ_src := hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (t0 - s) hts μ0 hμ0 q hq
    unfold Ψ_rev Φ_rev f4RevPsi f4RevPhi; dsimp only
    rw [(hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t0 ht0 μ0 hμ0 _ hΦ_src.1).2, hΦ_src.2]
  have hBrev_ana : f4FamilyIsAnalytic 1 (D_rev ×ˢ (Set.univ : Set ℂ)) O_mid (fun x : ℂ × ℂ => B_rev x.1 x.2) := by
    refine ⟨⟨hDrev.1.prod isOpen_univ, hFlowMid.2.2.2.2.1, hFlowMid.2.2.2.2.2.1,
      fun x hx d hd q hq => by
        have hb0 : B (t0 - x.1) μ0 d q.1 q.2 = 0 :=
          hB_ana.1.2.2.2.1 (t0 - x.1, μ0) ⟨hDrev_sub x.1 hx.1, hμ0⟩ d hd q (hOmid_big hq)
        change (-1 : ℂ) * B (t0 - x.1) μ0 d q.1 q.2 = 0
        rw [hb0, mul_zero],
      fun r => ⟨fun x hx => by
          have h1 : AnalyticAt ℂ (fun y : (ℂ × ℂ) × F1PhasePt => B (t0 - y.1.1) μ0 (1 - (r : ℤ)) y.2.1 y.2.2) x :=
            ((hB_ana.1.2.2.2.2 r).1 ((t0 - x.1.1, μ0), x.2)
              ⟨⟨hDrev_sub x.1.1 hx.1.1, hμ0⟩, hOmid_big hx.2⟩).comp
              (f := fun y : (ℂ × ℂ) × F1PhasePt => ((t0 - y.1.1, μ0), y.2))
              (((analyticAt_const.sub (analyticAt_fst.comp analyticAt_fst)).prod analyticAt_const).prod analyticAt_snd)
          have h2 : AnalyticAt ℂ (fun y : (ℂ × ℂ) × F1PhasePt => -B (t0 - y.1.1) μ0 (1 - (r : ℤ)) y.2.1 y.2.2) x :=
            h1.neg
          simpa [f1Piece, f1ToDrop, B_rev, f1ZSmul] using h2,
        fun x hx q hq c hc => by
          have hhom : B (t0 - x.1) μ0 (1 - (r : ℤ)) q.1 (c • q.2) =
              c ^ ((1 : ℤ) - (r : ℤ)) * B (t0 - x.1) μ0 (1 - (r : ℤ)) q.1 q.2 :=
            (hB_ana.1.2.2.2.2 r).2 (t0 - x.1, μ0) ⟨hDrev_sub x.1 hx.1, hμ0⟩ q (hOmid_big hq) c hc
          change (-1 : ℂ) * B (t0 - x.1) μ0 (1 - (r : ℤ)) q.1 (c • q.2) =
            c ^ ((1 : ℤ) - (r : ℤ)) * ((-1 : ℂ) * B (t0 - x.1) μ0 (1 - (r : ℤ)) q.1 q.2)
          rw [hhom]; ring⟩⟩,
      fun S K hS hSΩ hK hKO => ?_⟩
    have hImgC : IsCompact ((fun x : ℂ × ℂ => (t0 - x.1, μ0)) '' S) :=
      hS.image ((continuous_const.sub continuous_fst).prodMk continuous_const)
    have hImgSub : (fun x : ℂ × ℂ => (t0 - x.1, μ0)) '' S ⊆ D_t ×ˢ Ω_μ := by
      rintro _ ⟨x, hxS, rfl⟩; exact ⟨hDrev_sub x.1 (hSΩ hxS).1, hμ0⟩
    obtain ⟨M, A, hM, hA, hG⟩ := hB_ana.2 _ K hImgC hImgSub hK (hKO.trans hOmid_big)
    refine ⟨M, A, hM, hA, fun x hxS => ⟨hM, hA, fun r q hq => ?_⟩⟩
    have h1 := (hG (t0 - x.1, μ0) ⟨x, hxS, rfl⟩).2.2 r q hq
    simpa [f1ToDrop, B_rev, f1ZSmul] using h1
  have hBrev_pr : ∀ s ∈ D_rev, ∀ μ ∈ (Set.univ : Set ℂ), ∀ q ∈ O_mid, f1Principal 1 (B_rev s μ) q = H_rev s μ q := by
    intro s hs _ _ q hq
    have hp := hB_princ (t0 - s) (hDrev_sub s hs) μ0 hμ0 q (hOmid_big hq)
    unfold f1Principal at hp; unfold f1Principal B_rev H_rev f1ZSmul
    rw [hp]; ring
  have hEnd := hF4.2.2.2.2.2.2.2.2 ℂ D_rev (Set.univ : Set ℂ) W_U O_mid H_rev Φ_rev Ψ_rev B_rev
    hRevFlow hRevLeft hBrev_ana hBrev_pr
  have hΦrev_t0 : ∀ q ∈ W_rev, Φ_rev t0 0 q ∈ W_U := fun q hq => by
    unfold Φ_rev f4RevPhi; dsimp only; rw [sub_self, hFlowMid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 μ0 hμ0 q (hOmid_big (hrev_mid hq))]
    exact hΨrev q hq
  exact hEnd.2.1 m t0 0 W_rev R ht0_rev (Set.mem_univ 0) hOrev hCrev hrev_mid hΦrev_t0 hR

/-! ### Main Theorem Assembly (`S_g_5a_physical_op_descent_v1_v1`) -/

theorem S_g_5a_physical_op_descent_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF4 : T_f_4_analytic_transport_and_unit_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hF6 : T_f_6_analytic_descent_v1)
    (hT83 : T_8_3_record_flow_readout_v1) :
    T_g_5a_physical_op_descent_v1 := by
  refine ⟨g5a_clause1a hT83, ?_, ?_, ?_, ?_, ?_, ?_, g5a_clause4_witness hF1⟩
  · -- Clause (1b): flat twistor matrix & unimodular affine reference lift
    refine ⟨g5a_flatTwistorMatrix_props, fun a A => ⟨?_, ?_⟩,
      fun M b U_src U_tgt hdet hOs hCs hOt hCt hΦ =>
        g5a_unimodAffineOpLift_props M b U_src U_tgt hdet hOs hCs hOt hCt hΦ⟩
    · simp [g5FlatTransMatrix, Matrix.det_fin_three]
    · rw [g5FlatSpinPlusMatrix, Matrix.det_fin_three]
      simpa [Matrix.of_apply] using FullSpinGroup.determinant_one A
  · -- Clause (2a): initialized analytic physical operator lift via Theorem F.4
    intro E _ _ _ D_t Ω_μ U_V_ref U_V_src U_U_big H Φ Ψ B k0 Φ0
      hFlow hΨΦ hB_ana hB_princ hB_skew hk0_sheaf hk0_ana hΦ0_cont hΦ0_hom Q
    refine ⟨?_, ?_, ?_⟩
    · intro t0 μ0 W_U ht0 hμ0 hOW hCW hWsub hΦW
      exact g5a_stalk_sheaf_lift hF1 hF4 hFlow hΨΦ hB_ana hB_princ hB_skew hk0_sheaf
        hΦ0_cont hΦ0_hom ht0 hμ0 hOW hCW hWsub hΦW
    · intro E' _ _ m Ω' τ g W_U P hOΩ' hτ hg hτg hOW hCW hWsub hΦW hP
      have hk0P : f4FamilyIsAnalytic m Ω_μ U_V_src (fun μ => k0 (P μ)) :=
        hk0_ana.2 E Ω_μ m P hP
      exact (hF4.2.2.2.2.2.2.2.2 E D_t Ω_μ U_V_src U_U_big H Φ Ψ B hFlow hΨΦ hB_ana hB_princ).1
        E' m Ω' τ g W_U (fun μ => k0 (P μ)) hOΩ' hτ hg hτg hOW hCW hWsub hΦW hk0P
    · intro t0 μ0 U_src_big O_mid W_U W_rev W_inv U_V_rev k0Inv Ψ0 ht0 hμ0 hFlowMid hFlow_WU _
        hOrev hCrev hrev_sub hrev_mid hSrcMid hOinv hCinv hinv_sub hOVrev hCVrev hVrev_sub
        hΨrev hΦinv hΨ0 hΦ0Ψ0 hk0Inv hk0Inv_l hk0Inv_r Qrev
      have h6e := (hF4.2.2.2.2.2.1 E D_t Ω_μ U_V_src W_U U_U_big H Φ Ψ B hFlow_WU hB_ana hB_princ).2.2.2.2.2.2.2.2
      refine ⟨?_, ?_⟩
      · intro m P hP
        have hk0P : f1ZIsAnalytic m U_V_src (k0 P) := (hk0_ana.1.2.2.2.2.1 m P hP).1
        have hleft := h6e.1 m t0 μ0 W_rev (k0 P) ht0 hμ0 hOrev hCrev hrev_sub hΨrev hk0P
        intro d q hq
        exact (hk0Inv.1 _ _ hleft d q hq).trans (hk0Inv_l m P hP d q hq)
      · intro m R hR
        set Qrev_raw := f4NormalTransportZ (fun s => f1ZSmul (-1) (B (t0 - s) μ0))
          (f4RevPhi (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) t0)
          (f4RevPsi (fun τ => Φ τ μ0) (fun τ => Ψ τ μ0) t0) m R t0
        have hQrev_ana : f1ZIsAnalytic m W_rev Qrev_raw :=
          g5a_revTransport_analytic hF4 ht0 hμ0 hFlowMid hFlow_WU hB_ana hB_princ
            hOrev hCrev hrev_mid hSrcMid hΨrev hR
        refine ⟨(hk0Inv.2.2.2.2.1 m Qrev_raw hQrev_ana).1, fun hΦ0rev => ?_⟩
        have hright := h6e.2 m t0 μ0 W_rev W_inv R ht0 hμ0 hOrev hCrev hrev_sub hOinv hCinv hinv_sub hΨrev hΦinv hR
        have hk0_eq : f1ZEqOn W_rev (k0 (k0Inv Qrev_raw)) Qrev_raw := hk0Inv_r m Qrev_raw hQrev_ana hΦ0rev
        intro d q hq
        have hcongr := g5a_f4NormalTransportZ_congr hFlow B hOrev hrev_sub ht0 hμ0 m hk0_eq
          (hFlow_WU.2.2.2.2.2.2.2.2.1 (hinv_sub hq)) (hΦinv q hq) d
        exact hcongr.trans (hright d q hq)
  · -- Clause (2b): independent internal construction amplitude evaluated at s = 1
    intro ι E_fam _ _ _ _ R_s D_eps Ω_fam isFwd U O_big O_src_big O_src O_mid O_tgt O_par O
      O3_par O3 O4 φ0 E0 H Φ Ψ hOD hOΩ hFam B_fwd φ B_act E_cl R_tr C
    have h6 := hF6.1 ι (ℂ × E_fam) R_s (D_eps ×ˢ Ω_fam) isFwd U O_big O_src_big O_src O_mid O_tgt
      O_par O O3_par O3 O4 φ0 E0 H Φ Ψ hFam
    have h1mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R_s := h6.2.2.1.1
    have hdesc := h6.2.2.1.2
    refine ⟨h1mem, hdesc, ?_, ?_, ?_⟩
    · intro i j k
      have hC_fam := (hdesc.2.2.2.2.2.2.2.2.2.1 i j k).1
      have hC_unit := (hdesc.2.2.2.2.2.2.2.2.2.1 i j k).2.1 1 h1mem
      have hslice : f4FamilyIsAnalytic 0 (D_eps ×ˢ Ω_fam) (O3 i j k) (fun μ => C i j k 1 μ) := by
        refine ⟨⟨hOD.prod hOΩ, hC_fam.1.2.1, hC_fam.1.2.2.1,
          fun μ hμ => hC_fam.1.2.2.2.1 (1, μ) ⟨h1mem, hμ⟩,
          fun r => ⟨fun x hx => ((hC_fam.1.2.2.2.2 r).1 ((1, x.1), x.2) ⟨⟨h1mem, hx.1⟩, hx.2⟩).comp
              (f := fun y : (ℂ × E_fam) × F1PhasePt => (((1 : ℂ), y.1), y.2))
              (((analyticAt_const (v := (1 : ℂ))).prod analyticAt_fst).prod analyticAt_snd),
            fun μ hμ => (hC_fam.1.2.2.2.2 r).2 (1, μ) ⟨h1mem, hμ⟩⟩⟩,
          fun S K hS hSΩ hK hKO => ?_⟩
        obtain ⟨M, A, hM, hA, hG⟩ := hC_fam.2 ({(1 : ℂ)} ×ˢ S) K (isCompact_singleton.prod hS)
          (Set.prod_mono (Set.singleton_subset_iff.mpr h1mem) hSΩ) hK hKO
        exact ⟨M, A, hM, hA, fun μ hμ => hG (1, μ) ⟨rfl, hμ⟩⟩
      refine ⟨hslice, fun μ hμ => ⟨?_, (hC_unit μ hμ).1, (hC_unit μ hμ).2.1, (hC_unit μ hμ).2.2⟩⟩
      refine ⟨hslice.1.2.2.2.1 μ hμ, hslice.1.2.1, hslice.1.2.2.1, fun r => ⟨fun q hq =>
        ((hslice.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id),
        (hslice.1.2.2.2.2 r).2 μ hμ⟩, fun K hK hKO => ?_⟩
      obtain ⟨M, A, _, _, hG⟩ := hslice.2 {μ} K isCompact_singleton
        (Set.singleton_subset_iff.mpr hμ) hK hKO
      exact ⟨M, A, hG μ rfl⟩
    · intro i j k m μ P hμ hP
      exact hdesc.2.2.2.2.2.2.2.2.2.2.1 i j k m 1 μ P h1mem hμ hP
    · intro i j k l μ hμ
      exact hdesc.2.2.2.2.2.2.2.2.2.2.2.2 i j k l 1 μ h1mem hμ
  · -- Clause (3a): sheaf-local overlap quotient + Lemma F.8 Clause (7) overlap descent T_{ij}
    refine ⟨g5a_four_map_quotient, ?_⟩
    intro E _ _ _ Ω_μ U_Vj W_ij k_i k_j φV_ij φU_ij k_jInv φU_ji
      hOΩ hOUV hCUV hOW hCW hWsect hψ_loc hψ_desc hΔ_ana ψ T_ij
    have h7 := hF8.2.2.2.2.2.2 E Ω_μ W_ij ψ hOΩ hOW hCW hWsect hψ_loc hΔ_ana
    refine ⟨h7.1, h7.2.1, fun μ hμ => ?_, h7.2.2.2.1, h7.2.2.2.2⟩
    have h7μ := h7.2.2.1 μ hμ
    have hT_ana : f1ZIsAnalytic 0 W_ij (T_ij μ) := by
      refine ⟨h7.1.1.2.2.2.1 μ hμ, hOW, hCW, fun r => ⟨fun q hq =>
        ((h7.1.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩).comp (analyticAt_const.prod analyticAt_id),
        (h7.1.1.2.2.2.2 r).2 μ hμ⟩, fun K hK hKW => ?_⟩
      obtain ⟨M, A, _, _, hG⟩ := h7.1.2 {μ} K isCompact_singleton
        (Set.singleton_subset_iff.mpr hμ) hK hKW
      exact ⟨M, A, hG μ rfl⟩
    refine ⟨⟨hT_ana, h7μ.1, h7μ.2.1, h7μ.2.2.1⟩, h7μ.2.2.2.1, ?_, h7μ.2.2.2.2.2⟩
    intro m P hP d q hq
    have h1 := (hψ_desc μ hμ m P hP).1 d q hq
    have h2 := h7μ.2.2.2.2.1 m (φU_ij μ (k_j μ P)) (hψ_desc μ hμ m P hP).2 d q hq
    exact h1.symm.trans h2
  · -- Clause (3b): triple associator coherence retaining BOTH C^U_{ijk} and C^V_{ijk}
    intro U_Vk O_Vjk O3_Vijk U_Uk W_jk W_ijk
      k_i k_j k_k φV_ij φV_jk φV_ik φU_ij φU_jk φU_ik
      Ek_i Ek_k EV_ij EV_jk EV_ik EU_ij EU_jk EU_ik
      T_ij T_jk T_ik C_U C_V
      hOW hCW hWsect hk_i hk_k hφU_ij hφU_jk hφU_ik hφV_jk hφV_ij hφV_ik
      hTij hTjk hTik hCU hCV hdi hdj hdik hCU_desc hCV_desc hcoord
    have hφU_Tjk := g5a_normUnit_localOpMap hF1 hφU_ij hTjk
    have hk_CV := g5a_normUnit_localOpMap hF1 hk_i hCV
    set L := f1ZProd 0 0 (f1ZProd 0 0 T_ij (φU_ij T_jk)) C_U
    set R := f1ZProd 0 0 (k_i C_V) T_ik
    have hL : g5IsNormalizedUnitary W_ijk L :=
      g5a_normUnit_mul hF1 (g5a_normUnit_mul hF1 hTij hφU_Tjk) hCU
    have hR : g5IsNormalizedUnitary W_ijk R :=
      g5a_normUnit_mul hF1 hk_CV hTik
    refine g5a_ad_eq_imp_unit_eq hF1 hF8 hOW hCW hWsect hL hR fun a => ?_
    obtain ⟨P_a, hPa_ana, hPa_eq⟩ := hcoord a
    have hyA := g5a_f1ZIsAnalytic_coordY a hOW hCW
    have hkk_ana := (hk_k.2.2.2.2.1 0 P_a hPa_ana).1
    have hφUjk_ana := (hφU_jk.2.2.2.2.1 0 (k_k P_a) hkk_ana).1
    have hφUik_ana := (hφU_ik.2.2.2.2.1 0 (k_k P_a) hkk_ana).1
    have hφVjk_ana := (hφV_jk.2.2.2.2.1 0 P_a hPa_ana).1
    have hφVik_ana := (hφV_ik.2.2.2.2.1 0 P_a hPa_ana).1
    have hTjk_sA := g5a_f1ZAdjoint_analytic hF1 hTjk.1
    have hCV_sA := g5a_f1ZAdjoint_analytic hF1 hCV.1
    -- Way 1: k_i (φV_ij (φV_jk P_a)) = Ad(L) y_a on W_ijk
    have hW1 : f1ZEqOn W_ijk (k_i (φV_ij (φV_jk P_a))) (g5Ad L 0 (f1ZCoordY a)) := by
      have h1 := hdi 0 (φV_jk P_a) hφVjk_ana
      have h2 := hφU_ij.1 _ _ (hdj 0 P_a hPa_ana).1
      have hTjk_prod : f1ZIsAnalytic 0 W_jk (f1ZProd 0 0 T_jk (φU_jk (k_k P_a))) := by
        simpa using g5a_f1ZProd_analytic hF1 hTjk.1 hφUjk_ana
      have h3 : f1ZEqOn W_ijk (φU_ij (g5Ad T_jk 0 (φU_jk (k_k P_a))))
          (g5Ad (φU_ij T_jk) 0 (φU_ij (φU_jk (k_k P_a)))) := by
        intro d q hq
        calc φU_ij (g5Ad T_jk 0 (φU_jk (k_k P_a))) d q.1 q.2
            = f1ZProd 0 0 (φU_ij (f1ZProd 0 0 T_jk (φU_jk (k_k P_a)))) (φU_ij (f1ZAdjoint 0 T_jk)) d q.1 q.2 :=
              hφU_ij.2.2.2.2.2.1 0 0 _ _ hTjk_prod hTjk_sA d q hq
          _ = g5Ad (φU_ij T_jk) 0 (φU_ij (φU_jk (k_k P_a))) d q.1 q.2 :=
              g5a_f1ZProd_congr hOW 0 0
                (hφU_ij.2.2.2.2.2.1 0 0 T_jk (φU_jk (k_k P_a)) hTjk.1 hφUjk_ana)
                (hφU_ij.2.2.2.2.2.2 0 T_jk hTjk.1) d q hq
      have h4 := hCU_desc 0 (k_k P_a) hkk_ana
      have hCU_y0 : f1ZIsAnalytic 0 W_ijk (f1ZProd 0 0 C_U (f1ZCoordY a)) := by
        simpa using g5a_f1ZProd_analytic hF1 hCU.1 hyA
      have hCU_yA : f1ZIsAnalytic 0 W_ijk (g5Ad C_U 0 (f1ZCoordY a)) := by
        simpa [g5Ad] using g5a_f1ZProd_analytic hF1 hCU_y0 (g5a_f1ZAdjoint_analytic hF1 hCU.1)
      intro d q hq
      calc k_i (φV_ij (φV_jk P_a)) d q.1 q.2
          = g5Ad T_ij 0 (φU_ij (k_j (φV_jk P_a))) d q.1 q.2 := h1 d q hq
        _ = g5Ad T_ij 0 (g5Ad (φU_ij T_jk) 0 (φU_ij (φU_jk (k_k P_a)))) d q.1 q.2 :=
            g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
              (fun e z hz => (h2 e z hz).trans (h3 e z hz))) (fun _ _ _ => rfl) d q hq
        _ = g5Ad T_ij 0 (g5Ad (φU_ij T_jk) 0 (g5Ad C_U 0 (f1ZCoordY a))) d q.1 q.2 :=
            g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
              (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
                (fun e z hz => (h4 e z hz).trans
                  (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl) hPa_eq)
                    (fun _ _ _ => rfl) e z hz))) (fun _ _ _ => rfl))) (fun _ _ _ => rfl) d q hq
        _ = g5Ad (f1ZProd 0 0 T_ij (φU_ij T_jk)) 0 (g5Ad C_U 0 (f1ZCoordY a)) d q.1 q.2 :=
            g5a_ad_comp hF1 hTij hφU_Tjk hCU_yA d q hq
        _ = g5Ad L 0 (f1ZCoordY a) d q.1 q.2 :=
            g5a_ad_comp hF1 (g5a_normUnit_mul hF1 hTij hφU_Tjk) hCU hyA d q hq
    -- Way 2: k_i (φV_ij (φV_jk P_a)) = Ad(R) y_a on W_ijk
    have hW2 : f1ZEqOn W_ijk (k_i (φV_ij (φV_jk P_a))) (g5Ad R 0 (f1ZCoordY a)) := by
      have h1 := hk_i.1 _ _ (hCV_desc 0 P_a hPa_ana)
      have hCV_prod : f1ZIsAnalytic 0 O3_Vijk (f1ZProd 0 0 C_V (φV_ik P_a)) := by
        simpa using g5a_f1ZProd_analytic hF1 hCV.1 hφVik_ana
      have h2 : f1ZEqOn W_ijk (k_i (g5Ad C_V 0 (φV_ik P_a)))
          (g5Ad (k_i C_V) 0 (k_i (φV_ik P_a))) := by
        intro d q hq
        calc k_i (g5Ad C_V 0 (φV_ik P_a)) d q.1 q.2
            = f1ZProd 0 0 (k_i (f1ZProd 0 0 C_V (φV_ik P_a))) (k_i (f1ZAdjoint 0 C_V)) d q.1 q.2 :=
              hk_i.2.2.2.2.2.1 0 0 _ _ hCV_prod hCV_sA d q hq
          _ = g5Ad (k_i C_V) 0 (k_i (φV_ik P_a)) d q.1 q.2 :=
              g5a_f1ZProd_congr hOW 0 0
                (hk_i.2.2.2.2.2.1 0 0 C_V (φV_ik P_a) hCV.1 hφVik_ana)
                (hk_i.2.2.2.2.2.2 0 C_V hCV.1) d q hq
      have h3 := hdik 0 P_a hPa_ana
      intro d q hq
      calc k_i (φV_ij (φV_jk P_a)) d q.1 q.2
          = g5Ad (k_i C_V) 0 (k_i (φV_ik P_a)) d q.1 q.2 := (h1 d q hq).trans (h2 d q hq)
        _ = g5Ad (k_i C_V) 0 (g5Ad T_ik 0 (f1ZCoordY a)) d q.1 q.2 :=
            g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
              (fun e z hz => (h3 e z hz).trans
                (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl) hPa_eq)
                  (fun _ _ _ => rfl) e z hz))) (fun _ _ _ => rfl) d q hq
        _ = g5Ad R 0 (f1ZCoordY a) d q.1 q.2 := g5a_ad_comp hF1 hk_CV hTik hyA d q hq
    intro d q hq
    exact (hW1 d q hq).symm.trans (hW2 d q hq)
  · -- Clause (3c): composition coherence, identity lift, and comparison groupoid coherence
    refine ⟨?_, ?_, ?_⟩
    · -- Composition coherence: T13_ij * φU_ij P_j = (P_i * k23_i T12_ij) * T23_ij
      intro U_Wj U_Vj W_ij W_j
        k12_i k12_j k23_i k23_j k13_i k13_j φW_ij φV_ij φU_ij
        Ek23_i EU_ij T12_ij T23_ij T13_ij P_i P_j
        hOW hCW hWsect hk23_i hφU_ij hT12 hT23 hT13 hPi hPj h12 h23 h13 hcoord
      have hk23_T12 := g5a_normUnit_localOpMap hF1 hk23_i hT12
      have hφU_Pj := g5a_normUnit_localOpMap hF1 hφU_ij hPj
      have hφU_Pjs := g5a_normUnit_adj hF1 hφU_Pj
      set R_full := f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 P_i (k23_i T12_ij)) T23_ij) (f1ZAdjoint 0 (φU_ij P_j))
      have hR_full : g5IsNormalizedUnitary W_ij R_full :=
        g5a_normUnit_mul hF1 (g5a_normUnit_mul hF1 (g5a_normUnit_mul hF1 hPi hk23_T12) hT23) hφU_Pjs
      have hEq1 : f1ZEqOn W_ij T13_ij R_full := by
        refine g5a_ad_eq_imp_unit_eq hF1 hF8 hOW hCW hWsect hT13 hR_full fun a => ?_
        obtain ⟨P_a, hPa_ana, hPa_eq⟩ := hcoord a
        have hyA := g5a_f1ZIsAnalytic_coordY a hOW hCW
        have h12a := h12 0 P_a hPa_ana
        have h23a := h23 0 P_a hPa_ana
        have h13a := h13 0 P_a hPa_ana
        have hT12_sA := g5a_f1ZAdjoint_analytic hF1 hT12.1
        have hPj_sA := g5a_f1ZAdjoint_analytic hF1 hPj.1
        have hφU_k23_ana := (hφU_ij.2.2.2.2.1 0 (k23_j (k12_j P_a)) h23a.2).1
        -- Express φU_ij (k23_j (k12_j P_a)) = Ad((φU_ij P_j)^*) y_a.
        have hrel_j : f1ZEqOn W_ij (φU_ij (k23_j (k12_j P_a))) (g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (f1ZCoordY a)) := by
          have hPjs_k13 : f1ZEqOn W_ij (φU_ij (k13_j P_a)) (g5Ad (φU_ij P_j) 0 (φU_ij (k23_j (k12_j P_a)))) := by
            have h1 := hφU_ij.1 _ _ h13a.2.2
            have hPj_prod : f1ZIsAnalytic 0 W_j (f1ZProd 0 0 P_j (k23_j (k12_j P_a))) := by
              simpa using g5a_f1ZProd_analytic hF1 hPj.1 h23a.2
            intro d q hq
            calc φU_ij (k13_j P_a) d q.1 q.2
                = φU_ij (g5Ad P_j 0 (k23_j (k12_j P_a))) d q.1 q.2 := h1 d q hq
              _ = f1ZProd 0 0 (φU_ij (f1ZProd 0 0 P_j (k23_j (k12_j P_a)))) (φU_ij (f1ZAdjoint 0 P_j)) d q.1 q.2 :=
                  hφU_ij.2.2.2.2.2.1 0 0 _ _ hPj_prod hPj_sA d q hq
              _ = g5Ad (φU_ij P_j) 0 (φU_ij (k23_j (k12_j P_a))) d q.1 q.2 :=
                  g5a_f1ZProd_congr hOW 0 0
                    (hφU_ij.2.2.2.2.2.1 0 0 P_j (k23_j (k12_j P_a)) hPj.1 h23a.2)
                    (hφU_ij.2.2.2.2.2.2 0 P_j hPj.1) d q hq
          intro d q hq
          calc φU_ij (k23_j (k12_j P_a)) d q.1 q.2
              = g5Ad f1ZOne 0 (φU_ij (k23_j (k12_j P_a))) d q.1 q.2 := by
                have h2 := g5a_f1ZProd_one_right hF1 hφU_k23_ana d q hq
                have h3 := g5a_f1ZAdjoint_one hF1 hOW hCW
                exact h2.symm.trans (g5a_f1ZProd_congr hOW 0 0
                  (fun e z hz => (g5a_f1ZProd_one_left hF1 hφU_k23_ana e z hz).symm)
                  (fun e z hz => (h3 e z hz).symm) d q hq)
            _ = g5Ad (f1ZProd 0 0 (f1ZAdjoint 0 (φU_ij P_j)) (φU_ij P_j)) 0 (φU_ij (k23_j (k12_j P_a))) d q.1 q.2 :=
                g5a_f1ZProd_congr hOW 0 0
                  (g5a_f1ZProd_congr hOW 0 0 (fun e z hz => (hφU_Pj.2.2.1 e z hz).symm) (fun _ _ _ => rfl))
                  (g5a_f1ZAdjoint_congr hOW hCW 0 (fun e z hz => (hφU_Pj.2.2.1 e z hz).symm)) d q hq
            _ = g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (g5Ad (φU_ij P_j) 0 (φU_ij (k23_j (k12_j P_a)))) d q.1 q.2 :=
                (g5a_ad_comp hF1 hφU_Pjs hφU_Pj hφU_k23_ana d q hq).symm
            _ = g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (f1ZCoordY a) d q.1 q.2 :=
                g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
                  (fun e z hz => (hPjs_k13 e z hz).symm.trans (hPa_eq e z hz))) (fun _ _ _ => rfl) d q hq
        -- Compare two evaluations of k13_i (φW_ij P_a).
        have hW1 : f1ZEqOn W_ij (k13_i (φW_ij P_a)) (g5Ad T13_ij 0 (f1ZCoordY a)) := fun d q hq =>
          (h13a.1 d q hq).trans
            (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl) hPa_eq) (fun _ _ _ => rfl) d q hq)
        have hk23_12 : f1ZEqOn W_ij (k23_i (k12_i (φW_ij P_a)))
            (g5Ad (k23_i T12_ij) 0 (k23_i (φV_ij (k12_j P_a)))) := by
          have h1 := hk23_i.1 _ _ h12a.1
          have hT12_prod : f1ZIsAnalytic 0 U_Vj (f1ZProd 0 0 T12_ij (φV_ij (k12_j P_a))) := by
            simpa using g5a_f1ZProd_analytic hF1 hT12.1 h12a.2.2
          intro d q hq
          calc k23_i (k12_i (φW_ij P_a)) d q.1 q.2
              = k23_i (g5Ad T12_ij 0 (φV_ij (k12_j P_a))) d q.1 q.2 := h1 d q hq
            _ = f1ZProd 0 0 (k23_i (f1ZProd 0 0 T12_ij (φV_ij (k12_j P_a)))) (k23_i (f1ZAdjoint 0 T12_ij)) d q.1 q.2 :=
                hk23_i.2.2.2.2.2.1 0 0 _ _ hT12_prod hT12_sA d q hq
            _ = g5Ad (k23_i T12_ij) 0 (k23_i (φV_ij (k12_j P_a))) d q.1 q.2 :=
                g5a_f1ZProd_congr hOW 0 0
                  (hk23_i.2.2.2.2.2.1 0 0 T12_ij (φV_ij (k12_j P_a)) hT12.1 h12a.2.2)
                  (hk23_i.2.2.2.2.2.2 0 T12_ij hT12.1) d q hq
        have hW2 : f1ZEqOn W_ij (k13_i (φW_ij P_a)) (g5Ad R_full 0 (f1ZCoordY a)) := by
          have hAdPjs_y : f1ZIsAnalytic 0 W_ij (g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (f1ZCoordY a)) := by
            simpa [g5Ad] using g5a_f1ZProd_analytic hF1
              (by simpa using g5a_f1ZProd_analytic hF1 hφU_Pjs.1 hyA)
              (g5a_f1ZAdjoint_analytic hF1 hφU_Pjs.1)
          have hT23_y0 : f1ZIsAnalytic 0 W_ij (f1ZProd 0 0 T23_ij (g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (f1ZCoordY a))) := by
            simpa using g5a_f1ZProd_analytic hF1 hT23.1 hAdPjs_y
          have hAdT23_A : f1ZIsAnalytic 0 W_ij (g5Ad T23_ij 0 (g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (f1ZCoordY a))) := by
            change f1ZIsAnalytic 0 W_ij (f1ZProd 0 0 (f1ZProd 0 0 T23_ij
              (g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (f1ZCoordY a))) (f1ZAdjoint 0 T23_ij))
            simpa using g5a_f1ZProd_analytic hF1 hT23_y0 (g5a_f1ZAdjoint_analytic hF1 hT23.1)
          intro d q hq
          calc k13_i (φW_ij P_a) d q.1 q.2
              = g5Ad P_i 0 (k23_i (k12_i (φW_ij P_a))) d q.1 q.2 := h13a.2.1 d q hq
            _ = g5Ad P_i 0 (g5Ad (k23_i T12_ij) 0 (g5Ad T23_ij 0 (g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (f1ZCoordY a)))) d q.1 q.2 :=
                g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
                  (fun e z hz => (hk23_12 e z hz).trans
                    (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
                      (fun e' z' hz' => (h23a.1 e' z' hz').trans
                        (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl) hrel_j)
                          (fun _ _ _ => rfl) e' z' hz'))) (fun _ _ _ => rfl) e z hz))) (fun _ _ _ => rfl) d q hq
            _ = g5Ad (f1ZProd 0 0 P_i (k23_i T12_ij)) 0 (g5Ad T23_ij 0 (g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (f1ZCoordY a))) d q.1 q.2 :=
                g5a_ad_comp hF1 hPi hk23_T12 hAdT23_A d q hq
            _ = g5Ad (f1ZProd 0 0 (f1ZProd 0 0 P_i (k23_i T12_ij)) T23_ij) 0 (g5Ad (f1ZAdjoint 0 (φU_ij P_j)) 0 (f1ZCoordY a)) d q.1 q.2 :=
                g5a_ad_comp hF1 (g5a_normUnit_mul hF1 hPi hk23_T12) hT23 hAdPjs_y d q hq
            _ = g5Ad R_full 0 (f1ZCoordY a) d q.1 q.2 :=
                g5a_ad_comp hF1 (g5a_normUnit_mul hF1 (g5a_normUnit_mul hF1 hPi hk23_T12) hT23) hφU_Pjs hyA d q hq
        intro d q hq
        exact (hW1 d q hq).symm.trans (hW2 d q hq)
      -- Multiply hEq1 on the right by φU_ij P_j.
      have hLHS_unit := g5a_normUnit_mul hF1 (g5a_normUnit_mul hF1 hPi hk23_T12) hT23
      intro d q hq
      calc f1ZProd 0 0 T13_ij (φU_ij P_j) d q.1 q.2
          = f1ZProd 0 0 R_full (φU_ij P_j) d q.1 q.2 :=
            g5a_f1ZProd_congr hOW 0 0 hEq1 (fun _ _ _ => rfl) d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 P_i (k23_i T12_ij)) T23_ij)
              (f1ZProd 0 0 (f1ZAdjoint 0 (φU_ij P_j)) (φU_ij P_j)) d q.1 q.2 := by
            simpa [R_full] using g5a_f1ZProd_assoc hF1 hLHS_unit.1 hφU_Pjs.1 hφU_Pj.1 d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 P_i (k23_i T12_ij)) T23_ij) f1ZOne d q.1 q.2 :=
            g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl) hφU_Pj.2.2.1 d q hq
        _ = f1ZProd 0 0 (f1ZProd 0 0 P_i (k23_i T12_ij)) T23_ij d q.1 q.2 :=
            g5a_f1ZProd_one_right hF1 hLHS_unit.1 d q hq
    · -- Identity lift has T_{ij} = 1
      intro U_j W_ij W_ijk φ_ij E_ij C_ijk hφ1 hsub hC
      have hOW3 := hC.1.2.1
      have hCW3 := hC.1.2.2.1
      refine ⟨fun m P hP d q hq => ?_, fun d q hq => ?_⟩
      · have hφP := (hφ1.2.2.2.2.1 m P hP).1
        have hOW2 := hφP.2.1
        have hCW2 := hφP.2.2.1
        calc φ_ij P d q.1 q.2
            = f1ZProd m 0 (φ_ij P) f1ZOne d q.1 q.2 := (g5a_f1ZProd_one_right hF1 hφP d q hq).symm
          _ = g5Ad f1ZOne m (φ_ij P) d q.1 q.2 :=
              g5a_f1ZProd_congr hOW2 m 0
                (fun e z hz => (g5a_f1ZProd_one_left hF1 hφP e z hz).symm)
                (fun e z hz => (g5a_f1ZAdjoint_one hF1 hOW2 hCW2 e z hz).symm) d q hq
      · have h1A := g5a_f1ZIsAnalytic_one hOW3 hCW3
        calc f1ZProd 0 0 (f1ZProd 0 0 f1ZOne (φ_ij f1ZOne)) C_ijk d q.1 q.2
            = f1ZProd 0 0 (f1ZProd 0 0 f1ZOne f1ZOne) C_ijk d q.1 q.2 :=
              g5a_f1ZProd_congr hOW3 0 0
                (g5a_f1ZProd_congr hOW3 0 0 (fun _ _ _ => rfl) (fun e z hz => hφ1.2.1 e z (hsub hz)))
                (fun _ _ _ => rfl) d q hq
          _ = f1ZProd 0 0 f1ZOne C_ijk d q.1 q.2 :=
              g5a_f1ZProd_congr hOW3 0 0 (g5a_f1ZProd_one_left hF1 h1A) (fun _ _ _ => rfl) d q hq
          _ = C_ijk d q.1 q.2 := g5a_f1ZProd_one_left hF1 hC.1 d q hq
          _ = f1ZProd 0 0 C_ijk f1ZOne d q.1 q.2 := (g5a_f1ZProd_one_right hF1 hC.1 d q hq).symm
    · -- Normalized comparison groupoid: P23 * P12 = P13 and inverse k1 = Ad(P12^*) k2
      intro U_src W_tgt k1 k2 k3 P12 P23 P13 hOW hCW hWsect hP12 hP23 hP13 hks hcoord
      have hP2312 := g5a_normUnit_mul hF1 hP23 hP12
      have hP12s := g5a_normUnit_adj hF1 hP12
      refine ⟨g5a_ad_eq_imp_unit_eq hF1 hF8 hOW hCW hWsect hP2312 hP13 fun a => ?_, ?_⟩
      · obtain ⟨P_a, hPa_ana, hPa_eq⟩ := hcoord a
        have hyA := g5a_f1ZIsAnalytic_coordY a hOW hCW
        have hk := hks 0 P_a hPa_ana
        intro d q hq
        calc g5Ad (f1ZProd 0 0 P23 P12) 0 (f1ZCoordY a) d q.1 q.2
            = g5Ad P23 0 (g5Ad P12 0 (f1ZCoordY a)) d q.1 q.2 := (g5a_ad_comp hF1 hP23 hP12 hyA d q hq).symm
          _ = g5Ad P23 0 (g5Ad P12 0 (k1 P_a)) d q.1 q.2 :=
              g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
                (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
                  (fun e z hz => (hPa_eq e z hz).symm)) (fun _ _ _ => rfl))) (fun _ _ _ => rfl) d q hq
          _ = g5Ad P23 0 (k2 P_a) d q.1 q.2 :=
              g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
                (fun e z hz => (hk.2.1 e z hz).symm)) (fun _ _ _ => rfl) d q hq
          _ = k3 P_a d q.1 q.2 := (hk.2.2.1 d q hq).symm
          _ = g5Ad P13 0 (k1 P_a) d q.1 q.2 := hk.2.2.2 d q hq
          _ = g5Ad P13 0 (f1ZCoordY a) d q.1 q.2 :=
              g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl) hPa_eq)
                (fun _ _ _ => rfl) d q hq
      · intro m P hP d q hq
        have hk := hks m P hP
        calc k1 P d q.1 q.2
            = g5Ad f1ZOne m (k1 P) d q.1 q.2 :=
              (g5a_f1ZProd_one_right hF1 hk.1 d q hq).symm.trans
                (g5a_f1ZProd_congr hOW m 0
                  (fun e z hz => (g5a_f1ZProd_one_left hF1 hk.1 e z hz).symm)
                  (fun e z hz => (g5a_f1ZAdjoint_one hF1 hOW hCW e z hz).symm) d q hq)
          _ = g5Ad (f1ZProd 0 0 (f1ZAdjoint 0 P12) P12) m (k1 P) d q.1 q.2 :=
              g5a_f1ZProd_congr hOW m 0
                (g5a_f1ZProd_congr hOW 0 m (fun e z hz => (hP12.2.2.1 e z hz).symm) (fun _ _ _ => rfl))
                (g5a_f1ZAdjoint_congr hOW hCW 0 (fun e z hz => (hP12.2.2.1 e z hz).symm)) d q hq
          _ = g5Ad (f1ZAdjoint 0 P12) m (g5Ad P12 m (k1 P)) d q.1 q.2 :=
              (g5a_ad_comp hF1 hP12s hP12 hk.1 d q hq).symm
          _ = g5Ad (f1ZAdjoint 0 P12) m (k2 P) d q.1 q.2 :=
              g5a_f1ZProd_congr hOW m 0
                (g5a_f1ZProd_congr hOW 0 m (fun _ _ _ => rfl) (fun e z hz => (hk.2.1 e z hz).symm))
                (fun _ _ _ => rfl) d q hq

end ProjectiveTwistorEinsteinGerms.Cards

end
