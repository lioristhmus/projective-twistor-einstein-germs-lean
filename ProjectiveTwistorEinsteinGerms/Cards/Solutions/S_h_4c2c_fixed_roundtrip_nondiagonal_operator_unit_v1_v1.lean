module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_nondiagonal_operator_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h4c2cUnitSquare_f1ZEqOn_refl (U : Set F1PhasePt) (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private lemma h4c2cUnitSquare_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private lemma h4c2cUnitSquare_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4c2cUnitSquare_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private lemma h4c2cUnitSquare_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)

private lemma h4c2cUnitSquare_f1ZOne_analytic {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by simp [f1ZOne, f1OfDrop, not_le.mpr hd], hU, hUc, ?_, ?_⟩
  · intro r
    have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => if r = 0 then (1 : ℂ) else 0 := by
      funext q; simp [f1Piece, f1ZOne, h4c2cUnitSquare_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    refine ⟨analyticOnNhd_const, fun q _ c hc => ?_⟩
    by_cases hr : r = 0
    · subst hr; simp
    · simp [hr]
  · intro K _ _
    refine ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩
    have hEq : f1ToDrop 0 f1ZOne r q.1 q.2 = if r = 0 then (1 : ℂ) else 0 := by
      simp [f1ZOne, h4c2cUnitSquare_f1ToDrop_ofDrop, f1DropOne]
    rw [hEq]
    split_ifs with hr
    · subst hr; simp
    · rw [norm_zero]; positivity

private lemma h4c2cUnitSquare_f1DY_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DY i f q = f1DY i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DY, hev.fderiv_eq]

private lemma h4c2cUnitSquare_f1DP_congr {U : Set F1PhasePt} (hU : IsOpen U) (i : Fin 3)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1DP i f q = f1DP i g q := fun q hq => by
  have hev : f =ᶠ[𝓝 q] g := Filter.eventually_of_mem (hU.mem_nhds hq) hfg
  simp only [f1DP, hev.fderiv_eq]

private lemma h4c2cUnitSquare_iter_congr {U : Set F1PhasePt} (op : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (hop : ∀ f g, (∀ q ∈ U, f q = g q) → ∀ q ∈ U, op f q = op g q)
    (n : ℕ) {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, op^[n] f q = op^[n] g q := by
  induction n with
  | zero => exact hfg
  | succ k ih =>
    intro q hq
    simp only [Function.iterate_succ_apply']
    exact hop _ _ ih q hq

private lemma h4c2cUnitSquare_f1IterY_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
  refine h4c2cUnitSquare_iter_congr (f1DY 2) (fun _ _ h => h4c2cUnitSquare_f1DY_congr hU 2 h) (α 2) ?_
  refine h4c2cUnitSquare_iter_congr (f1DY 1) (fun _ _ h => h4c2cUnitSquare_f1DY_congr hU 1 h) (α 1) ?_
  exact h4c2cUnitSquare_iter_congr (f1DY 0) (fun _ _ h => h4c2cUnitSquare_f1DY_congr hU 0 h) (α 0) hfg

private lemma h4c2cUnitSquare_f1IterP_congr {U : Set F1PhasePt} (hU : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
  refine h4c2cUnitSquare_iter_congr (f1DP 2) (fun _ _ h => h4c2cUnitSquare_f1DP_congr hU 2 h) (α 2) ?_
  refine h4c2cUnitSquare_iter_congr (f1DP 1) (fun _ _ h => h4c2cUnitSquare_f1DP_congr hU 1 h) (α 1) ?_
  exact h4c2cUnitSquare_iter_congr (f1DP 0) (fun _ _ h => h4c2cUnitSquare_f1DP_congr hU 0 h) (α 0) hfg

private lemma h4c2cUnitSquare_f1ZProd_congr {U : Set F1PhasePt} (hU : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have h1 := h4c2cUnitSquare_f1IterP_congr hU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop m P1) r) (g := f1Piece (f1ToDrop m P2) r)
      (fun z hz => hP (m - r) z hz) q hq
    have h2 := h4c2cUnitSquare_f1IterY_congr hU ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (f := f1Piece (f1ToDrop n Q1) s) (g := f1Piece (f1ToDrop n Q2) s)
      (fun z hz => hQ (n - s) z hz) q hq
    exact congrArg₂ (fun x y => ((f1MultiFact _ : ℂ))⁻¹ * x * y) h1 h2
  · rfl

private lemma h4c2cUnitSquare_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZProd, h4c2cUnitSquare_f1ToDrop_ofDrop]
  exact (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne)
    hP.2 hQ.2 (h4c2cUnitSquare_f1ZOne_analytic hP.2.1 hP.2.2.1).2).2.2.2

private lemma h4c2cUnitSquare_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  have h1 := h4c2cUnitSquare_f1ZOne_analytic hP.2.1 hP.2.2.1
  have hL := (hF1.1 U m 0 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne)
    hP.2 h1.2 h1.2).1
  intro d q hq
  simp only [f1ZProd, zero_add, f1OfDrop]
  split_ifs with hd
  · have hEq : f1ToDrop 0 f1ZOne = f1DropOne := h4c2cUnitSquare_f1ToDrop_ofDrop 0 f1DropOne
    rw [hEq, hL (m - d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4c2cUnitSquare_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have hA := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R)
    hP.2 hQ.2 hR.2).2.2.1
  intro d q hq
  simp only [f1ZProd, h4c2cUnitSquare_f1ToDrop_ofDrop, f1OfDrop, add_assoc]
  split_ifs with hd
  · exact hA (m + (n + l) - d).toNat q hq
  · rfl

private lemma h4c2cUnitSquare_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd q _ => by simp [f1ZAdjoint, f1OfDrop, not_le.mpr hd], ?_⟩
  rw [f1ZAdjoint, h4c2cUnitSquare_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private lemma h4c2cUnitSquare_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have hR := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  intro d q hq
  simp only [f1ZAdjoint, f1ZProd, h4c2cUnitSquare_f1ToDrop_ofDrop, f1OfDrop, add_comm n m]
  split_ifs with hd
  · exact hR (m + n - d).toNat q hq
  · rfl

private lemma h4c2cUnitSquare_f1ZProd_firstUnit {U : Set F1PhasePt} {P Q : F1ZSym}
    (hU1 : f1FirstUnitClass U P) (hU2 : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  refine ⟨fun d hd q _ => by simp [f1ZProd, f1OfDrop, not_le.mpr hd], fun q hq => ?_⟩
  simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop,
    hU1.2 q hq, hU2.2 q hq]

private lemma h4c2cUnitSquare_f1ZProd_unitary
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {W : Set F1PhasePt} (hWo : IsOpen W)
    {A B : F1ZSym} (hAa : f1ZIsAnalytic 0 W A) (hBa : f1ZIsAnalytic 0 W B)
    (hAul : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 A) A) f1ZOne)
    (hAur : f1ZEqOn W (f1ZProd 0 0 A (f1ZAdjoint 0 A)) f1ZOne)
    (hBul : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 B) B) f1ZOne)
    (hBur : f1ZEqOn W (f1ZProd 0 0 B (f1ZAdjoint 0 B)) f1ZOne) :
    f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B)) f1ZOne ∧
    f1ZEqOn W (f1ZProd 0 0 (f1ZProd 0 0 A B) (f1ZAdjoint 0 (f1ZProd 0 0 A B))) f1ZOne := by
  have hAaa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hAa
  have hBaa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hBa
  have hAB := h4c2cUnitSquare_f1ZProd_analytic hF1 hAa hBa
  have hBaAa := h4c2cUnitSquare_f1ZProd_analytic hF1 hBaa hAaa
  constructor
  · refine h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0
      (h4c2cUnitSquare_f1ZAdjoint_prod hF1 hAa hBa) (h4c2cUnitSquare_f1ZEqOn_refl _ _)) ?_
    refine h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_assoc hF1 hBaa hAaa hAB) ?_
    have hmid : f1ZEqOn W (f1ZProd 0 0 (f1ZAdjoint 0 A) (f1ZProd 0 0 A B)) B :=
      h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZProd_assoc hF1 hAaa hAa hBa))
        (h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 hAul (h4c2cUnitSquare_f1ZEqOn_refl _ _))
          (h4c2cUnitSquare_f1ZProd_one_left hF1 hBa))
    exact h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 (h4c2cUnitSquare_f1ZEqOn_refl _ _) hmid) hBul
  · refine h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 (h4c2cUnitSquare_f1ZEqOn_refl _ _)
      (h4c2cUnitSquare_f1ZAdjoint_prod hF1 hAa hBa)) ?_
    refine h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_assoc hF1 hAa hBa hBaAa) ?_
    have hmid : f1ZEqOn W (f1ZProd 0 0 B (f1ZProd 0 0 (f1ZAdjoint 0 B) (f1ZAdjoint 0 A))) (f1ZAdjoint 0 A) :=
      h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZProd_assoc hF1 hBa hBaa hAaa))
        (h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 hBur (h4c2cUnitSquare_f1ZEqOn_refl _ _))
          (h4c2cUnitSquare_f1ZProd_one_left hF1 hAaa))
    exact h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZProd_congr hWo 0 0 (h4c2cUnitSquare_f1ZEqOn_refl _ _) hmid) hAur

private lemma h4c2cUnitSquare_f1ZAd_comp
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Vt : Set F1PhasePt} (hVto : IsOpen Vt) {m : ℤ}
    {X Y B : F1ZSym}
    (hXa : f1ZIsAnalytic 0 Vt X) (hYa : f1ZIsAnalytic 0 Vt Y) (hBa : f1ZIsAnalytic m Vt B) :
    f1ZEqOn Vt (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 X Y) B) (f1ZAdjoint 0 (f1ZProd 0 0 X Y)))
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd m 0 (f1ZProd 0 m Y B) (f1ZAdjoint 0 Y))) (f1ZAdjoint 0 X)) := by
  have hXaa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hXa
  have hYaa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hYa
  have hYB := h4c2cUnitSquare_f1ZProd_analytic hF1 hYa hBa
  have h0m : (0 : ℤ) + m = m := zero_add m
  have hm0 : m + (0 : ℤ) = m := add_zero m
  have h1 : f1ZEqOn Vt
      (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 X Y) B) (f1ZAdjoint 0 (f1ZProd 0 0 X Y)))
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZProd 0 0 (f1ZAdjoint 0 Y) (f1ZAdjoint 0 X))) := by
    have hass := h4c2cUnitSquare_f1ZProd_assoc hF1 hXa hYa hBa
    rw [zero_add, zero_add] at hass
    exact h4c2cUnitSquare_f1ZProd_congr hVto m 0 hass (h4c2cUnitSquare_f1ZAdjoint_prod hF1 hXa hYa)
  have hXYB' : f1ZIsAnalytic m Vt (f1ZProd 0 m X (f1ZProd 0 m Y B)) := by
    have h := h4c2cUnitSquare_f1ZProd_analytic hF1 hXa (by rwa [zero_add] at hYB)
    rwa [zero_add] at h
  have h2 : f1ZEqOn Vt
      (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZProd 0 0 (f1ZAdjoint 0 Y) (f1ZAdjoint 0 X)))
      (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m X (f1ZProd 0 m Y B)) (f1ZAdjoint 0 Y)) (f1ZAdjoint 0 X)) := by
    have h := h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZProd_assoc hF1 hXYB' hYaa hXaa)
    rwa [add_zero, add_zero] at h
  have h3 := h4c2cUnitSquare_f1ZProd_assoc hF1 hXa (by rwa [zero_add] at hYB) hYaa
  rw [h0m, hm0] at h3
  have h4 := h4c2cUnitSquare_f1ZProd_congr hVto m 0 h3 (h4c2cUnitSquare_f1ZEqOn_refl Vt (f1ZAdjoint 0 X))
  exact h4c2cUnitSquare_f1ZEqOn_trans h1 (h4c2cUnitSquare_f1ZEqOn_trans h2 h4)

private lemma drop_one_analytic {U : Set F1PhasePt} (ho : IsOpen U) (hc : f1IsConic U) :
    f1DropIsAnalytic 0 U f1DropOne := by
  simpa only [f1ZOne, h4c2cUnitSquare_f1ToDrop_ofDrop] using
    (h4c2cUnitSquare_f1ZOne_analytic ho hc).2

private lemma h4a_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  intro d q hq
  by_cases hd : d ≤ m
  · have hinv := (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2
      (drop_one_analytic hP.2.1 hP.2.2.1)).2.2.1 (m - d).toNat q hq
    have hPa : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) :=
      h4c2cUnitSquare_f1ToDrop_ofDrop m _
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    change (if d ≤ m then f1DropAdjoint (f1ToDrop m (f1ZAdjoint m P)) (m - d).toNat q.1 q.2 else 0) = P d q.1 q.2
    rw [hPa]
    simp only [hd, ↓reduceIte]
    rw [hinv]; simp only [f1ToDrop, hsub]
  · simp only [f1ZAdjoint, f1OfDrop, hd, ↓reduceIte]
    exact (hP.1 d (by omega) q hq).symm

private lemma h4a_f1ZAdjoint_principal (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) {q : F1PhasePt} (hq : q ∈ U) :
    f1Principal m (f1ZAdjoint m P) q = (-1 : ℂ) ^ m * f1Principal m P q := by
  have h0 := (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2
    (drop_one_analytic hP.2.1 hP.2.2.1)).2.2.2.2.1 q hq
  simpa [f1Principal, f1ZAdjoint, f1OfDrop, f1ToDrop] using h0

private lemma h4a_f1FirstUnit_adjoint (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hPa : f1ZIsAnalytic 0 U P) (hP : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) :=
  ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := by omega
      simp only [f1ZAdjoint, f1OfDrop, hnot, ↓reduceIte],
   fun q hq => by
     have hpr := h4a_f1ZAdjoint_principal hF1 hPa hq
     simp only [zpow_zero, one_mul, f1Principal] at hpr
     rw [hpr, hP.2 q hq]⟩


/-- Helper: pointwise `f1ZIsAnalytic` from `f4FamilyIsAnalytic`. -/
private theorem roundtrip_family_eval {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) {x : E} (hx : x ∈ Ω) :
    f1ZIsAnalytic m U (F x) := by
  refine ⟨hF.1.2.2.2.1 x hx, hF.1.2.1, hF.1.2.2.1,
    fun r => ⟨fun q hq => ((hF.1.2.2.2.2 r).1 (x, q) ⟨hx, hq⟩).comp
        (f := fun z : F1PhasePt => (x, z)) (analyticAt_const.prod analyticAt_id),
      (hF.1.2.2.2.2 r).2 x hx⟩,
    fun K hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hF.2 {x} K isCompact_singleton (Set.singleton_subset_iff.mpr hx) hK hKU
  exact ⟨M, A, hG.2.2 x rfl⟩

/-- Helper: constant family `fun _ => P` is `f4FamilyIsAnalytic`. -/
private theorem roundtrip_family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem restrict_roundtrip_sheaf_map {D E U V : Set F1PhasePt}
    {k : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (h : f1IsSheafLocalOpMap D E k Φ) (hU : U ⊆ D) (hV : V ⊆ E) :
    f1IsSheafLocalOpMap U V k Φ := by
  intro A B hAo hAc hAs hBo hBc hBs hM
  exact h A B hAo hAc (hAs.trans hU) hBo hBc (hBs.trans hV) hM

private theorem sheaf_map_with_identity_phase {U : Set F1PhasePt}
    {ψ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (h : f1IsSheafLocalOpMap U U ψ Φ) (hI : ∀ q ∈ U, Φ q = q) :
    f1IsSheafLocalOpMap U U ψ id := by
  intro A B hAo hAc hAs hBo hBc hBs hM
  have hPhi : Set.MapsTo Φ B A := by
    intro q hq
    rw [hI q (hBs hq)]
    exact hM hq
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h A B hAo hAc hAs hBo hBc hBs hPhi
  refine ⟨h1,h2,h3,h4,?_,h6,h7⟩
  intro m P hP
  obtain ⟨hAn,hPr⟩ := h5 m P hP
  exact ⟨hAn,fun q hq => by simpa only [hI q (hBs hq),id] using hPr q hq⟩

private theorem identity_phase_roundtrip_unit
    (hF : T_f_8_relative_normalized_inner_v1) (hLoc : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {ψ : F1ZSym → F1ZSym}
    (hU : IsOpen U) (hUc : f1IsConic U) (hSect : U ⊆ f1ConicSector)
    (hMono : ∀ (m : ℤ) (D V : Set F1PhasePt) (P : F1ZSym),
      IsOpen V → f1IsConic V → V ⊆ D → f1ZIsAnalytic m D P → f1ZIsAnalytic m V P)
    (hCoord : ∀ i : Fin 3, f1ZIsAnalytic 0 U (f1ZCoordY i))
    (hψ : f1IsSheafLocalOpMap U U ψ id) :
    ∃ P, h4IsRoundtripUnitOnV1 U ψ P := by
  have hψU := hψ U U hU hUc Subset.rfl hU hUc Subset.rfl (Set.mapsTo_id U)
  let φ := fun _ : ℂ => ψ
  have hΔ0 (i : Fin 3) : f1ZIsAnalytic 0 U (f4CoordDiff φ 0 i) := by
    have hΨ := (hψU.2.2.2.2.1 0 (f1ZCoordY i) (hCoord i)).1
    exact hLoc.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 U 0 _ _ hΨ (hCoord i)
  have hΔ (i : Fin 3) : f4FamilyIsAnalytic 0 (Set.univ : Set ℂ) U (fun a => f4CoordDiff φ a i) :=
    roundtrip_family_const isOpen_univ (hΔ0 i)
  have hI := hF.2.2.2.2.2.2 ℂ Set.univ U φ isOpen_univ hU hUc hSect
    (fun _ _ V hVU hVo hVc => hψ V V hVo hVc hVU hVo hVc hVU (Set.mapsTo_id V)) hΔ
  let P := f1EulerInnerUnit (f4CoordDiff φ 0)
  obtain ⟨hFirst,hLeft,hRight,hAdj,_,hUnique⟩ := hI.2.2.1 (0 : ℂ) trivial
  refine ⟨P,roundtrip_family_eval hI.1 trivial,roundtrip_family_eval hI.2.1 trivial,
    hFirst,hLeft,hRight,hAdj,?_,hUnique⟩
  intro V hVo hVc hVU m A hA
  have hΔV (i : Fin 3) : f4FamilyIsAnalytic 0 (Set.univ : Set ℂ) V (fun a => f4CoordDiff φ a i) :=
    roundtrip_family_const isOpen_univ (hMono 0 U V _ hVo hVc hVU (hΔ0 i))
  have hSmall := hF.2.2.2.2.2.2 ℂ Set.univ V φ isOpen_univ hVo hVc (hVU.trans hSect)
    (fun _ _ V' hV' hV'o hV'c => hψ V' V' hV'o hV'c (hV'.trans hVU)
      hV'o hV'c (hV'.trans hVU) (Set.mapsTo_id V')) hΔV
  exact (hSmall.2.2.1 (0 : ℂ) trivial).2.2.2.2.1 m A hA


private lemma adjoint_eq_on (hAlg : T_f_1_local_model_v1) {W : Set F1PhasePt}
    (ho : IsOpen W) (hc : f1IsConic W) {A B : F1ZSym} (h : f1ZEqOn W A B) :
    f1ZEqOn W (f1ZAdjoint 0 A) (f1ZAdjoint 0 B) :=
  hAlg.2.2.2.2.2.2.2.2.2.2.2.2.1 W ho hc 0 A B h

private lemma ad_input_eq {W : Set F1PhasePt} (ho : IsOpen W) (m : ℤ)
    (G : F1ZSym) {A B : F1ZSym} (h : f1ZEqOn W A B) :
    f1ZEqOn W (g5Ad G m A) (g5Ad G m B) :=
  h4c2cUnitSquare_f1ZProd_congr ho m 0
    (h4c2cUnitSquare_f1ZProd_congr ho 0 m (fun _ _ _ => rfl) h) (fun _ _ _ => rfl)

private lemma ad_unit_eq (hAlg : T_f_1_local_model_v1) {W : Set F1PhasePt}
    (ho : IsOpen W) (hc : f1IsConic W) (m : ℤ) (X : F1ZSym)
    {A B : F1ZSym} (h : f1ZEqOn W A B) :
    f1ZEqOn W (g5Ad A m X) (g5Ad B m X) :=
  h4c2cUnitSquare_f1ZProd_congr ho m 0
    (h4c2cUnitSquare_f1ZProd_congr ho 0 m h (fun _ _ _ => rfl))
    (adjoint_eq_on hAlg ho hc h)

private lemma ad_one (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    {W : Set F1PhasePt} (ho : IsOpen W) {m : ℤ} {X : F1ZSym} (hX : f1ZIsAnalytic m W X) :
    f1ZEqOn W (g5Ad f1ZOne m X) X := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hId, hStar, _⟩ := hB2.2.2.2.2
  have h := h4c2cUnitSquare_f1ZProd_congr ho m 0 (hId W m X hX.1).1
    (fun d q _ => congrFun (congrFun (congrFun hStar d) q.1) q.2)
  exact h4c2cUnitSquare_f1ZEqOn_trans h
    (hId W m X hX.1).2

private lemma normalized_restrict {A W : Set F1PhasePt} (ho : IsOpen W)
    (hc : f1IsConic W) (hsub : W ⊆ A) {P : F1ZSym} (hP : g5IsNormalizedUnitary A P) :
    g5IsNormalizedUnitary W P :=
  ⟨h4c2cUnitSquare_f1ZIsAnalytic_mono ho hc hsub hP.1,
    ⟨fun d hd q hq => hP.2.1.1 d hd q (hsub hq), fun q hq => hP.2.1.2 q (hsub hq)⟩,
    fun d q hq => hP.2.2.1 d q (hsub hq),
    fun d q hq => hP.2.2.2 d q (hsub hq)⟩

private lemma normalized_product (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {W : Set F1PhasePt} (ho : IsOpen W) {P Q : F1ZSym}
    (hP : g5IsNormalizedUnitary W P) (hQ : g5IsNormalizedUnitary W Q) :
    g5IsNormalizedUnitary W (f1ZProd 0 0 P Q) :=
  ⟨h4c2cUnitSquare_f1ZProd_analytic hF1 hP.1 hQ.1,
    h4c2cUnitSquare_f1ZProd_firstUnit hP.2.1 hQ.2.1,
    h4c2cUnitSquare_f1ZProd_unitary hF1 ho hP.1 hQ.1
      hP.2.2.1 hP.2.2.2 hQ.2.2.1 hQ.2.2.2⟩

private lemma normalized_adjoint (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {W : Set F1PhasePt} (ho : IsOpen W) {P : F1ZSym} (hP : g5IsNormalizedUnitary W P) :
    g5IsNormalizedUnitary W (f1ZAdjoint 0 P) := by
  have hinv := h4a_f1ZAdjoint_invol hF1 hP.1
  refine ⟨h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hP.1, h4a_f1FirstUnit_adjoint hF1 hP.1 hP.2.1, ?_, ?_⟩
  · exact h4c2cUnitSquare_f1ZEqOn_trans
      (h4c2cUnitSquare_f1ZProd_congr ho 0 0 hinv (fun _ _ _ => rfl)) hP.2.2.2
  · exact h4c2cUnitSquare_f1ZEqOn_trans
      (h4c2cUnitSquare_f1ZProd_congr ho 0 0 (fun _ _ _ => rfl) hinv) hP.2.2.1

private lemma normalized_image (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} (ho : IsOpen V) {K : F1ZSym → F1ZSym}
    {Φ : F1PhasePt → F1PhasePt} {P : F1ZSym}
    (hmap : MapsTo Φ V U) (hK : f1IsLocalOpMap U V K (fun f q => f (Φ q)))
    (hP : g5IsNormalizedUnitary U P) : g5IsNormalizedUnitary V (K P) := by
  obtain ⟨hCong, hOne, _, _, hAn, hProd, hStar⟩ := hK
  have hKa := hAn 0 P hP.1
  have hPa := h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hP.1
  have hStarP := h4c2cUnitSquare_f1ZEqOn_symm (hStar 0 P hP.1)
  refine ⟨hKa.1, ⟨hKa.1.1, fun q hq => (hKa.2 q hq).trans (hP.2.1.2 _ (hmap hq))⟩, ?_, ?_⟩
  · exact h4c2cUnitSquare_f1ZEqOn_trans
      (h4c2cUnitSquare_f1ZProd_congr ho 0 0 hStarP (fun _ _ _ => rfl))
      (h4c2cUnitSquare_f1ZEqOn_trans
        (h4c2cUnitSquare_f1ZEqOn_symm (hProd 0 0 (f1ZAdjoint 0 P) P hPa hP.1))
        (h4c2cUnitSquare_f1ZEqOn_trans (hCong _ _ hP.2.2.1) hOne))
  · exact h4c2cUnitSquare_f1ZEqOn_trans
      (h4c2cUnitSquare_f1ZProd_congr ho 0 0 (fun _ _ _ => rfl) hStarP)
      (h4c2cUnitSquare_f1ZEqOn_trans
        (h4c2cUnitSquare_f1ZEqOn_symm (hProd 0 0 P (f1ZAdjoint 0 P) hP.1 hPa))
        (h4c2cUnitSquare_f1ZEqOn_trans (hCong _ _ hP.2.2.2) hOne))

private lemma image_ad (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} (ho : IsOpen V)
    {K : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hK : f1IsLocalOpMap U V K (fun f q => f (Φ q)))
    {m : ℤ} {G X : F1ZSym} (hG : f1ZIsAnalytic 0 U G) (hX : f1ZIsAnalytic m U X) :
    f1ZEqOn V (K (g5Ad G m X)) (g5Ad (K G) m (K X)) := by
  obtain ⟨_, _, _, _, _, hProd, hStar⟩ := hK
  have hGX : f1ZIsAnalytic m U (f1ZProd 0 m G X) := by
    simpa only [zero_add] using h4c2cUnitSquare_f1ZProd_analytic hF1 hG hX
  exact h4c2cUnitSquare_f1ZEqOn_trans
    (hProd m 0 _ _ hGX (h4c2cUnitSquare_f1ZAdjoint_analytic hF1 hG))
    (h4c2cUnitSquare_f1ZProd_congr ho m 0 (hProd 0 m _ _ hG hX) (hStar 0 G hG))

private lemma recover_phase {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])

private lemma diagonal_acts_by_associator
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1) (hLoc : T_f_1_local_model_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {κ : Type} {Lam : ℂ} (I : IndependentOperatorTuple κ)
    (hI : IsIndependentOperatorObjectV2 Lam I) (j : κ)
    {V : Set F1PhasePt} (ho : IsOpen V) (hc : f1IsConic V) (hV : V ⊆ I.O3Op j j j) :
    let δ := f1ContactSymplect (I.phiY j j) (I.cY j j)
    (∀ q ∈ V, δ q = q) ∧ g5IsNormalizedUnitary V (I.COp j j j) ∧
    ∀ m X, f1ZIsAnalytic m V X → f1ZEqOn V (I.phiOp j j X) (g5Ad (I.COp j j j) m X) := by
  intro δ
  have hDA : V ⊆ I.OOp j j := hV.trans (hI.1.2.2.1 j j j).2.2.1
  have hUA : V ⊆ I.UOp j := hDA.trans (hI.1.2.1 j j).2.2
  have hSec := hUA.trans (hI.2.2.2.2.1 j).1
  have hCal : IsCalibratedAffineObject Lam (opToCalibratedAffine I) :=
    hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 I.UY I.OY I.phiY := hCal.1.1
  have hCon : IsHoloContact I.UY I.OY I.phiY I.alphaY I.cY := hCal.1.2.1
  have hδ : ∀ q ∈ V, δ q = q := by
    intro q hq
    have hp : f1PhaseToContact q ∈ I.UY j :=
      (hAt.2.1 j j).2 ((hI.2.2.2.2.2.1 j j).1 (hDA hq))
    dsimp only [δ, f1ContactSymplect]
    rw [(hAt.2.2.1 j).2 _ hp, hCon.1.2.1 j _ hp, inv_one, one_mul]
    exact recover_phase (hSec hq)
  have hMapδ : MapsTo δ V V := by
    intro q hq
    rw [hδ q hq]
    exact hq
  have hSheaf := restrict_roundtrip_sheaf_map (hI.2.1 j j) hUA hDA
  have hK := hSheaf V V ho hc Subset.rfl ho hc Subset.rfl hMapδ
  obtain ⟨_, _, _, _, _, _, hMono, _, hCoord, _⟩ := hB2.2.2.2.2
  obtain ⟨Z, hZ⟩ := identity_phase_roundtrip_unit hF8 hLoc ho hc hSec hMono
    (hCoord V ho hc).2.1 (sheaf_map_with_identity_phase hSheaf hδ)
  have hC : g5IsNormalizedUnitary (I.O3Op j j j) (I.COp j j j) := hI.1.2.2.2.2.2.2.2.1 j j j
  refine ⟨hδ, normalized_restrict ho hc hV hC, ?_⟩
  intro m X hX
  let B := g5Ad (f1ZAdjoint 0 Z) m X
  obtain ⟨hZa, hZsa, _, _, hZr, _, hZE, _⟩ := hZ
  -- Conjugate by the actual inverse unit using the integer order of X.
  have hAlg := hB2.2.2.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, hProd, hStar, _, _, _, _⟩ := hAlg
  have hZaX : f1ZIsAnalytic m V (f1ZProd 0 m (f1ZAdjoint 0 Z) X) := by
    simpa only [zero_add] using hProd 0 m V _ _ hZsa hX
  have hZa2 := hStar 0 V _ hZsa
  have hB : f1ZIsAnalytic m V B := by
    simpa only [B, g5Ad, add_zero] using hProd m 0 V _ _ hZaX hZa2
  have hZT := h4c2cUnitSquare_f1ZAd_comp hF1 ho hZa hZsa hX
  have hYX : f1ZEqOn V (I.phiOp j j B) X := by
    refine h4c2cUnitSquare_f1ZEqOn_trans (hZE V ho hc Subset.rfl m B hB) ?_
    refine h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZEqOn_symm hZT) ?_
    exact h4c2cUnitSquare_f1ZEqOn_trans (ad_unit_eq hLoc ho hc m X hZr) (ad_one hB2 ho hX)
  have hComp := hI.2.2.1 j j j V V ho hc hUA ho hc hV hMapδ m B hB
  exact h4c2cUnitSquare_f1ZEqOn_trans
    (h4c2cUnitSquare_f1ZEqOn_symm (hK.1 _ _ hYX))
    (h4c2cUnitSquare_f1ZEqOn_trans hComp (ad_input_eq ho m _ hYX))

/-- Use the forward overlap descent and the actual middle diagonal, and
transport their inverse correction by the given return map. -/
theorem S_h_4c2c_fixed_roundtrip_nondiagonal_operator_unit_v1_v1
    (hB2 : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hLoc : T_f_1_local_model_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1) :
    T_h_4c2c_fixed_roundtrip_nondiagonal_operator_unit_v1 := by
  intro ι κ Lam O I h g k l T hO hI hk hl hDes i b j U V W A P
    hU hUc hUi hV hVc hV3 hVov hVi _hVb hW hWc hWov hWg hWA hP hMapi _hMapb hMapg hMapO S G
  obtain ⟨hδ, hC, hCact⟩ := diagonal_acts_by_associator hB2 hLoc hF8 hF1 I hI j hV hVc hV3
  have hVj : V ⊆ I.UOp j := fun q hq => (hVi hq).1
  have hki := hk i j U V hU hUc hUi hV hVc hVi hMapi
  have hlj := hl j b V W hV hVc hVj hW hWc hWg hMapg
  have hφ := hO.2.1 b i U W hU hUc hUi hW hWc hWov hMapO
  let T₀ := T b i j j
  let C₀ := I.COp j j j
  let N := f1ZProd 0 0 T₀ C₀
  have hT₀ : g5IsNormalizedUnitary (opCompDov O I h b i j j) T₀ := by
    have hD := hDes.1 b i j j
    exact ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1⟩
  have hT := normalized_restrict hV hVc hVov hT₀
  have hN := normalized_product hF1 hV hT hC
  have hS : g5IsNormalizedUnitary V S :=
    normalized_product hF1 hV (normalized_adjoint hF1 hV hC) (normalized_adjoint hF1 hV hT)
  have hMapS := normalized_image hF1 hW hMapg hlj hS
  have hMapN := normalized_image hF1 hW hMapg hlj hN
  obtain ⟨hPa, _, hPf, hPl, hPr, _, hPact, _⟩ := hP
  have hPw : g5IsNormalizedUnitary W P := normalized_restrict hW hWc hWA ⟨hPa, hPf, hPl, hPr⟩
  refine ⟨normalized_product hF1 hW hMapS hPw, ?_⟩
  have hSN : f1ZEqOn V S (f1ZAdjoint 0 N) :=
    h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZAdjoint_prod hF1 hT.1 hC.1)
  have hLAdj := hlj.2.2.2.2.2.2 0 N hN.1
  have hLN : f1ZEqOn W (l j b S) (f1ZAdjoint 0 (l j b N)) :=
    h4c2cUnitSquare_f1ZEqOn_trans (hlj.1 _ _ hSN) hLAdj
  have hInv : f1ZEqOn W (f1ZProd 0 0 (l j b S) (l j b N)) f1ZOne :=
    h4c2cUnitSquare_f1ZEqOn_trans
      (h4c2cUnitSquare_f1ZProd_congr hW 0 0 hLN (fun _ _ _ => rfl)) hMapN.2.2.1
  intro m X hX
  have hkX := (hki.2.2.2.2.1 m X hX).1
  have hlkX := (hlj.2.2.2.2.1 m _ hkX).1
  have hφX := (hφ.2.2.2.2.1 m X hX).1
  have hDesMap : MapsTo (fun q => opCompPhaseMap O h i j
      (f1ContactSymplect (I.phiY j j) (I.cY j j) q)) V U := by
    intro q hq
    change opCompPhaseMap O h i j (f1ContactSymplect (I.phiY j j) (I.cY j j) q) ∈ U
    rw [hδ q hq]
    exact hMapi hq
  have hc1 := (hDes.1 b i j j).2.2.2.2 U V hU hUc hUi hV hVc hVov hDesMap m X hX
  have hc2 := ad_input_eq hV m T₀ (hCact m _ hkX)
  have hc3 := h4c2cUnitSquare_f1ZAd_comp hF1 hV hT.1 hC.1 hkX
  have hcN : f1ZEqOn V (k b j (O.phiOp b i X)) (g5Ad N m (k i j X)) :=
    h4c2cUnitSquare_f1ZEqOn_trans hc1
      (h4c2cUnitSquare_f1ZEqOn_trans hc2 (h4c2cUnitSquare_f1ZEqOn_symm hc3))
  have hL1 := h4c2cUnitSquare_f1ZEqOn_trans (hlj.1 _ _ hcN) (image_ad hF1 hW hlj hN.1 hkX)
  have hL2 := hPact W hW hWc hWA m (O.phiOp b i X) hφX
  have hMove : f1ZEqOn W (g5Ad (l j b N) m (l j b (k i j X)))
      (g5Ad P m (O.phiOp b i X)) :=
    h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZEqOn_symm hL1) hL2
  have hClear : f1ZEqOn W (g5Ad (l j b S) m (g5Ad (l j b N) m (l j b (k i j X))))
      (l j b (k i j X)) :=
    h4c2cUnitSquare_f1ZEqOn_trans
      (h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZAd_comp hF1 hW hMapS.1 hMapN.1 hlkX))
      (h4c2cUnitSquare_f1ZEqOn_trans (ad_unit_eq hLoc hW hWc m _ hInv) (ad_one hB2 hW hlkX))
  exact h4c2cUnitSquare_f1ZEqOn_trans (h4c2cUnitSquare_f1ZEqOn_symm hClear)
    (h4c2cUnitSquare_f1ZEqOn_trans (ad_input_eq hW m _ hMove)
      (h4c2cUnitSquare_f1ZEqOn_symm (h4c2cUnitSquare_f1ZAd_comp hF1 hW hMapS.1 hPw.1 hφX)))

end ProjectiveTwistorEinsteinGerms.Cards

end
