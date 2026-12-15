module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5a_physical_liouville_elimination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_5a_physical_triple_liouville_v1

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

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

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

/-- Factorial shift budget `(r + k)! ≤ k! * 2^(r + k) * r!`. -/
private theorem s7Fact_add_le (r k : ℕ) :
    ((r + k).factorial : ℝ) ≤ (k.factorial : ℝ) * (2 : ℝ) ^ (r + k) * (r.factorial : ℝ) := by
  have hch : (r + k).choose k ≤ 2 ^ (r + k) := by
    have hsum := Nat.sum_range_choose (r + k)
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hmul : (r + k).choose k * k.factorial * r.factorial = (r + k).factorial := by
    simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k r)
  have h1 : ((r + k).factorial : ℝ) = ((r + k).choose k : ℝ) * (k.factorial : ℝ) * (r.factorial : ℝ) := by
    exact_mod_cast hmul.symm
  have h2 : ((r + k).choose k : ℝ) ≤ (2 : ℝ) ^ (r + k) := by exact_mod_cast hch
  rw [h1]
  calc ((r + k).choose k : ℝ) * (k.factorial : ℝ) * (r.factorial : ℝ)
      ≤ (2 : ℝ) ^ (r + k) * (k.factorial : ℝ) * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
    _ = (k.factorial : ℝ) * (2 : ℝ) ^ (r + k) * (r.factorial : ℝ) := by ring


/-- Lowering the filtration order of an analytic symbol: if `P` is analytic of order `≤ M` and
vanishes above `m ≤ M` on `U`, then `P` is analytic of order `≤ m` on `U`. -/
private theorem s7ZIsAnalytic_of_filtration {U : Set F1PhasePt} {m M : ℤ} (hmM : m ≤ M)
    {P : F1ZSym} (hP : f1ZIsAnalytic M U P) (hF : f1InFiltration m U P) :
    f1ZIsAnalytic m U P := by
  set shift : ℕ := (M - m).toNat
  have hshift : M = m + (shift : ℤ) := by omega
  refine ⟨hF, hP.2.1, hP.2.2.1, fun r => ?_, fun K hK hKU => ?_⟩
  · have hEq : f1Piece (f1ToDrop m P) r = f1Piece (f1ToDrop M P) (r + shift) := by
      ext q; unfold f1Piece f1ToDrop; rw [show M - ((r + shift : ℕ) : ℤ) = m - (r : ℤ) by omega]
    rw [hEq]
    have h := hP.2.2.2.1 (r + shift)
    rw [show M - ((r + shift : ℕ) : ℤ) = m - (r : ℤ) by omega] at h
    exact h
  · obtain ⟨M0, A0, hM0, hA0, hbd⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨M0 * A0 ^ shift * (2 : ℝ) ^ shift * (shift.factorial : ℝ), 2 * A0,
      by positivity, by positivity, fun r q hq => ?_⟩
    have h1 := hbd (r + shift) q hq
    unfold f1ToDrop at h1 ⊢
    rw [show M - ((r + shift : ℕ) : ℤ) = m - (r : ℤ) by omega] at h1
    calc ‖P (m - (r : ℤ)) q.1 q.2‖
        ≤ M0 * A0 ^ (r + shift) * ((r + shift).factorial : ℝ) := h1
      _ ≤ M0 * A0 ^ (r + shift) * ((shift.factorial : ℝ) * (2 : ℝ) ^ (r + shift) * (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (s7Fact_add_le r shift) (by positivity)
      _ = (M0 * A0 ^ shift * (2 : ℝ) ^ shift * (shift.factorial : ℝ)) * (2 * A0) ^ r * (r.factorial : ℝ) := by
          rw [pow_add, pow_add, mul_pow]; ring


private theorem g5a_physical_normalized_difference
    (hF1 : T_f_1_local_model_v1) (hElim : T_g_5a_physical_liouville_elimination_v1)
    {U : Set F1PhasePt} (hO : IsOpen U) (hC : f1IsConic U) {V : F1ZSym}
    (hV : g5IsNormalizedUnitary U V) {Q : Fin 3 → F1ZSym}
    {Φ : F1PhasePt → F1PhasePt} (hQA : ∀ a, f1ZIsAnalytic 0 U (Q a))
    (hQF : ∀ (a : Fin 3) q, q ∈ U → f1Principal 0 (Q a) q = (Φ q).1 a)
    (hLi : ∀ q ∈ U, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (Φ q).2 a * fderiv ℂ (fun z => (Φ z).1 a) q v =
        ∑ a : Fin 3, q.2 a * v.1 a)
    (hc : ∀ a, f1ZEqOn U (f1ZComm 0 0 V (Q a)) f1ZZero) :
    f1ZEqOn U V f1ZOne := by
  rcases hF1 with ⟨_, _, _, _, _, _, _, _, _, hOrder, hClosure, hAlg⟩
  let D := f1ZSub V f1ZOne
  let N := f1ZSmul (-1) f1ZOne
  have hOne := hClosure.2.1 U hO hC
  have hN := hClosure.2.2.2.2.1 U 0 (-1) f1ZOne hOne
  have hDa : f1ZIsAnalytic 0 U D := hClosure.2.2.2.2.2.1 U 0 V f1ZOne hV.1 hOne
  have hDfil : f1InFiltration (-1) U D := by
    intro d hd q hq
    change V d q.1 q.2 - f1ZOne d q.1 q.2 = 0
    by_cases h0 : 0 < d
    · rw [hV.1.1 d h0 q hq, hOne.1 d h0 q hq, sub_self]
    · have hd0 : d = 0 := by omega
      subst d
      change V 0 q.1 q.2 - 1 = 0
      rw [hV.2.1.2 q hq, sub_self]
  have hDneg := s7ZIsAnalytic_of_filtration (show (-1 : ℤ) ≤ 0 by omega) hDa hDfil
  have hDN : D = f1ZAdd V N := by
    funext d y p
    simp [D, N, f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  have hComm : ∀ a, f1ZEqOn U (f1ZComm (-1) 0 D (Q a)) f1ZZero := by
    intro a e q hq
    have hlow := hOrder.1 U hO (-1) 0 0 0 (by omega) le_rfl D (Q a) hDfil (hQA a).1 e q hq
    have hlow' := hOrder.1 U hO 0 0 (-1) 0 le_rfl (by omega) (Q a) D (hQA a).1 hDfil e q hq
    have ha := hAlg.2.2.2.2.2.1 0 0 U hO V N (Q a)
      (fun r => (hV.1.2.2.2.1 r).1) (fun r => (hN.2.2.2.1 r).1) e q hq
    have hb := hAlg.2.2.2.2.2.2.1 0 0 U hO (Q a) V N
      (fun r => (hV.1.2.2.2.1 r).1) (fun r => (hN.2.2.2.1 r).1) e q hq
    have hna := hAlg.2.2.2.2.2.2.2.1 0 0 U hO (-1) f1ZOne (Q a)
      (fun r => (hOne.2.2.2.1 r).1) e q hq
    have hnb := hAlg.2.2.2.2.2.2.2.2.1 0 0 U hO (-1) (Q a) f1ZOne
      (fun r => (hOne.2.2.2.1 r).1) e q hq
    have he := hc a e q hq
    change f1ZProd 0 0 V (Q a) e q.1 q.2 - f1ZProd 0 0 (Q a) V e q.1 q.2 = 0 at he
    change f1ZProd (-1) 0 D (Q a) e q.1 q.2 - f1ZProd 0 (-1) (Q a) D e q.1 q.2 = 0
    rw [← hlow, ← hlow', hDN, ha, hb]
    simp only [f1ZAdd]
    change _ + f1ZProd 0 0 (f1ZSmul (-1) f1ZOne) (Q a) e q.1 q.2 -
      (_ + f1ZProd 0 0 (Q a) (f1ZSmul (-1) f1ZOne) e q.1 q.2) = 0
    rw [hna, hnb]
    simp only [f1ZSmul]
    rw [hAlg.2.2.2.1 U 0 (Q a) (hQA a) e q hq,
      hAlg.2.2.2.2.1 U 0 (Q a) (hQA a) e q hq, sub_eq_zero.mp he, sub_self]
  have hD0 := hElim U Φ Q D hO hC hDneg hQA hQF hLi hComm
  intro d q hq
  exact sub_eq_zero.mp (hD0 d q hq)

private theorem g5a_ad_eq_imp_unit_eq_liouville (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF1Local : T_f_1_local_model_v1)
    (hElim : T_g_5a_physical_liouville_elimination_v1)
    {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U)
    {L R : F1ZSym} (hL : g5IsNormalizedUnitary U L) (hR : g5IsNormalizedUnitary U R)
    {Q : Fin 3 → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hQA : ∀ a, f1ZIsAnalytic 0 U (Q a))
    (hQF : ∀ (a : Fin 3) q, q ∈ U → f1Principal 0 (Q a) q = (Φ q).1 a)
    (hLi : ∀ q ∈ U, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (Φ q).2 a * fderiv ℂ (fun z => (Φ z).1 a) q v =
        ∑ a : Fin 3, q.2 a * v.1 a)
    (hAd : ∀ a : Fin 3, f1ZEqOn U (g5Ad L 0 (Q a)) (g5Ad R 0 (Q a))) :
    f1ZEqOn U L R := by
  have hRs := g5a_normUnit_adj hF1 hR
  set V := f1ZProd 0 0 (f1ZAdjoint 0 R) L
  have hV : g5IsNormalizedUnitary U V := g5a_normUnit_mul hF1 hRs hL
  have hVcomm : ∀ a : Fin 3, f1ZEqOn U (f1ZComm 0 0 V (Q a)) f1ZZero := by
    intro a d q hq
    have hyA := hQA a
    have hLya : f1ZIsAnalytic 0 U (f1ZProd 0 0 L (Q a)) := by
      simpa using g5a_f1ZProd_analytic hF1 hL.1 hyA
    have hRya : f1ZIsAnalytic 0 U (f1ZProd 0 0 R (Q a)) := by
      simpa using g5a_f1ZProd_analytic hF1 hR.1 hyA
    have hAdLya : f1ZIsAnalytic 0 U (g5Ad L 0 (Q a)) := by
      simpa [g5Ad] using g5a_f1ZProd_analytic hF1 hLya (g5a_f1ZAdjoint_analytic hF1 hL.1)
    have hAdRya : f1ZIsAnalytic 0 U (g5Ad R 0 (Q a)) := by
      simpa [g5Ad] using g5a_f1ZProd_analytic hF1 hRya hRs.1
    -- R^* (L y_a L^*) L = R^* (R y_a R^*) L  =>  Q y_a = y_a Q
    have hstep1 : f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (g5Ad L 0 (Q a))) L)
        (f1ZProd 0 0 V (Q a)) := by
      intro e z hz
      calc f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (g5Ad L 0 (Q a))) L e z.1 z.2
          = f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 (g5Ad L 0 (Q a)) L) e z.1 z.2 := by
              simpa using g5a_f1ZProd_assoc hF1 hRs.1 hAdLya hL.1 e z hz
        _ = f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 (f1ZProd 0 0 L (Q a)) (f1ZProd 0 0 (f1ZAdjoint 0 L) L)) e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
                (fun e' z' hz' => by simpa [g5Ad] using g5a_f1ZProd_assoc hF1 hLya (g5a_f1ZAdjoint_analytic hF1 hL.1) hL.1 e' z' hz') e z hz
        _ = f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 (f1ZProd 0 0 L (Q a)) f1ZOne) e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl)
                (g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) hL.2.2.1) e z hz
        _ = f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 L (Q a)) e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (g5a_f1ZProd_one_right hF1 hLya) e z hz
        _ = f1ZProd 0 0 V (Q a) e z.1 z.2 := by
              simpa [V] using (g5a_f1ZProd_assoc hF1 hRs.1 hL.1 hyA e z hz).symm
    have hstep2 : f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (g5Ad R 0 (Q a))) L)
        (f1ZProd 0 0 (Q a) V) := by
      intro e z hz
      calc f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (g5Ad R 0 (Q a))) L e z.1 z.2
          = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) (f1ZProd 0 0 R (Q a))) (f1ZAdjoint 0 R)) L e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0 (fun e' z' hz' => by
                simpa [g5Ad] using (g5a_f1ZProd_assoc hF1 hRs.1 hRya hRs.1 e' z' hz').symm)
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 R) R) (Q a)) (f1ZAdjoint 0 R)) L e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0
                (g5a_f1ZProd_congr hOU 0 0
                  (fun e' z' hz' => by simpa using (g5a_f1ZProd_assoc hF1 hRs.1 hR.1 hyA e' z' hz').symm)
                  (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 f1ZOne (Q a)) (f1ZAdjoint 0 R)) L e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0
                (g5a_f1ZProd_congr hOU 0 0
                  (g5a_f1ZProd_congr hOU 0 0 hR.2.2.1 (fun _ _ _ => rfl))
                  (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd 0 0 (f1ZProd 0 0 (Q a) (f1ZAdjoint 0 R)) L e z.1 z.2 :=
              g5a_f1ZProd_congr hOU 0 0
                (g5a_f1ZProd_congr hOU 0 0 (g5a_f1ZProd_one_left hF1 hyA) (fun _ _ _ => rfl))
                (fun _ _ _ => rfl) e z hz
        _ = f1ZProd 0 0 (Q a) V e z.1 z.2 := by
              simpa [V] using g5a_f1ZProd_assoc hF1 hyA hRs.1 hL.1 e z hz
    have hmid : f1ZEqOn U (f1ZProd 0 0 V (Q a)) (f1ZProd 0 0 (Q a) V) := by
      intro e z hz
      exact (hstep1 e z hz).symm.trans
        ((g5a_f1ZProd_congr hOU 0 0
          (g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) (hAd a))
          (fun _ _ _ => rfl) e z hz).trans (hstep2 e z hz))
    simp only [f1ZComm, f1ZSub, f1ZZero]
    rw [hmid d q hq, sub_self]
  have hV1 := g5a_physical_normalized_difference hF1Local hElim hOU hCU hV hQA hQF hLi hVcomm
  intro d q hq
  calc L d q.1 q.2
      = f1ZProd 0 0 f1ZOne L d q.1 q.2 := (g5a_f1ZProd_one_left hF1 hL.1 d q hq).symm
    _ = f1ZProd 0 0 (f1ZProd 0 0 R (f1ZAdjoint 0 R)) L d q.1 q.2 :=
          g5a_f1ZProd_congr hOU 0 0 (fun e z hz => (hR.2.2.2 e z hz).symm) (fun _ _ _ => rfl) d q hq
    _ = f1ZProd 0 0 R V d q.1 q.2 := by
          simpa [V] using g5a_f1ZProd_assoc hF1 hR.1 hRs.1 hL.1 d q hq
    _ = f1ZProd 0 0 R f1ZOne d q.1 q.2 :=
          g5a_f1ZProd_congr hOU 0 0 (fun _ _ _ => rfl) hV1 d q hq
    _ = R d q.1 q.2 := g5a_f1ZProd_one_right hF1 hR.1 d q hq

theorem S_g_5a_physical_triple_liouville_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF1Local : T_f_1_local_model_v1)
    (hElim : T_g_5a_physical_liouville_elimination_v1) :
    T_g_5a_physical_triple_liouville_v1 := by
  intro U_Vk O_Vjk O3_Vijk U_Uk W_jk W_ijk
    k_i k_j k_k φV_ij φV_jk φV_ik φU_ij φU_jk φU_ik
    Ek_i Ek_k EV_ij EV_jk EV_ik EU_ij EU_jk EU_ik
    T_ij T_jk T_ik C_U C_V Φ_k Φ_Uik Φ
    hU_Vk_open hU_Vk_conic hOW hCW _hWsect hk_i hk_k hφU_ij hφU_jk hφU_ik hφV_jk hφV_ij hφV_ik
    hTij hTjk hTik hCU hCV hdi hdj hdik hCU_desc hCV_desc hΦUik hΦk_principal hΦUik_principal hLi
  have hφU_Tjk := g5a_normUnit_localOpMap hF1 hφU_ij hTjk
  have hk_CV := g5a_normUnit_localOpMap hF1 hk_i hCV
  set L := f1ZProd 0 0 (f1ZProd 0 0 T_ij (φU_ij T_jk)) C_U
  set R := f1ZProd 0 0 (k_i C_V) T_ik
  have hL : g5IsNormalizedUnitary W_ijk L :=
    g5a_normUnit_mul hF1 (g5a_normUnit_mul hF1 hTij hφU_Tjk) hCU
  have hR : g5IsNormalizedUnitary W_ijk R :=
    g5a_normUnit_mul hF1 hk_CV hTik
  let Y : Fin 3 → F1ZSym := f1ZCoordY
  let Qa : Fin 3 → F1ZSym := fun a => φU_ik (k_k (Y a))
  have hYZ : ∀ a, f1ZIsAnalytic 0 U_Vk (Y a) := by
    intro a
    exact g5a_f1ZIsAnalytic_coordY a hU_Vk_open hU_Vk_conic
  have hQaA : ∀ a, f1ZIsAnalytic 0 W_ijk (Qa a) := fun a =>
    (hφU_ik.2.2.2.2.1 0 (k_k (Y a)) (hk_k.2.2.2.2.1 0 (Y a) (hYZ a)).1).1
  have hQaF : ∀ (a : Fin 3) q, q ∈ W_ijk → f1Principal 0 (Qa a) q = (Φ q).1 a := by
    intro a q hq
    change f1Principal 0 (φU_ik (k_k (Y a))) q = _
    rw [(hφU_ik.2.2.2.2.1 0 (k_k (Y a)) (hk_k.2.2.2.2.1 0 (Y a) (hYZ a)).1).2 q hq,
      hΦUik_principal _ q hq, (hk_k.2.2.2.2.1 0 (Y a) (hYZ a)).2 _ (hΦUik hq),
      hΦk_principal _ _ (hΦUik hq)]
    rfl
  refine g5a_ad_eq_imp_unit_eq_liouville hF1 hF1Local hElim hOW hCW hL hR hQaA hQaF hLi fun a => ?_
  let P_a := Y a
  have hPa_ana := hYZ a
  have hPa_eq : f1ZEqOn W_ijk (φU_ik (k_k P_a)) (Qa a) := fun _ _ _ => rfl
  have hyA := hQaA a
  have hkk_ana := (hk_k.2.2.2.2.1 0 P_a hPa_ana).1
  have hφUjk_ana := (hφU_jk.2.2.2.2.1 0 (k_k P_a) hkk_ana).1
  have hφUik_ana := (hφU_ik.2.2.2.2.1 0 (k_k P_a) hkk_ana).1
  have hφVjk_ana := (hφV_jk.2.2.2.2.1 0 P_a hPa_ana).1
  have hφVik_ana := (hφV_ik.2.2.2.2.1 0 P_a hPa_ana).1
  have hTjk_sA := g5a_f1ZAdjoint_analytic hF1 hTjk.1
  have hCV_sA := g5a_f1ZAdjoint_analytic hF1 hCV.1
  -- Way 1: k_i (φV_ij (φV_jk P_a)) = Ad(L) y_a on W_ijk
  have hW1 : f1ZEqOn W_ijk (k_i (φV_ij (φV_jk P_a))) (g5Ad L 0 (Qa a)) := by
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
    have hCU_y0 : f1ZIsAnalytic 0 W_ijk (f1ZProd 0 0 C_U (Qa a)) := by
      simpa using g5a_f1ZProd_analytic hF1 hCU.1 hyA
    have hCU_yA : f1ZIsAnalytic 0 W_ijk (g5Ad C_U 0 (Qa a)) := by
      simpa [g5Ad] using g5a_f1ZProd_analytic hF1 hCU_y0 (g5a_f1ZAdjoint_analytic hF1 hCU.1)
    intro d q hq
    calc k_i (φV_ij (φV_jk P_a)) d q.1 q.2
        = g5Ad T_ij 0 (φU_ij (k_j (φV_jk P_a))) d q.1 q.2 := h1 d q hq
      _ = g5Ad T_ij 0 (g5Ad (φU_ij T_jk) 0 (φU_ij (φU_jk (k_k P_a)))) d q.1 q.2 :=
          g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
            (fun e z hz => (h2 e z hz).trans (h3 e z hz))) (fun _ _ _ => rfl) d q hq
      _ = g5Ad T_ij 0 (g5Ad (φU_ij T_jk) 0 (g5Ad C_U 0 (Qa a))) d q.1 q.2 :=
          g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
            (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
              (fun e z hz => (h4 e z hz).trans
                (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl) hPa_eq)
                  (fun _ _ _ => rfl) e z hz))) (fun _ _ _ => rfl))) (fun _ _ _ => rfl) d q hq
      _ = g5Ad (f1ZProd 0 0 T_ij (φU_ij T_jk)) 0 (g5Ad C_U 0 (Qa a)) d q.1 q.2 :=
          g5a_ad_comp hF1 hTij hφU_Tjk hCU_yA d q hq
      _ = g5Ad L 0 (Qa a) d q.1 q.2 :=
          g5a_ad_comp hF1 (g5a_normUnit_mul hF1 hTij hφU_Tjk) hCU hyA d q hq
  -- Way 2: k_i (φV_ij (φV_jk P_a)) = Ad(R) y_a on W_ijk
  have hW2 : f1ZEqOn W_ijk (k_i (φV_ij (φV_jk P_a))) (g5Ad R 0 (Qa a)) := by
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
      _ = g5Ad (k_i C_V) 0 (g5Ad T_ik 0 (Qa a)) d q.1 q.2 :=
          g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl)
            (fun e z hz => (h3 e z hz).trans
              (g5a_f1ZProd_congr hOW 0 0 (g5a_f1ZProd_congr hOW 0 0 (fun _ _ _ => rfl) hPa_eq)
                (fun _ _ _ => rfl) e z hz))) (fun _ _ _ => rfl) d q hq
      _ = g5Ad R 0 (Qa a) d q.1 q.2 := g5a_ad_comp hF1 hk_CV hTik hyA d q hq
  intro d q hq
  exact (hW1 d q hq).symm.trans (hW2 d q hq)

end ProjectiveTwistorEinsteinGerms.Cards

end
