module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_op_composition_and_mixed_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-! ### 1. Basic `F1ZSym` and `OpModSec` Helpers -/

private lemma h4c2c_f1ZEqOn_refl {U : Set F1PhasePt} (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private lemma h4c2c_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private lemma h4c2c_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4c2c_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hUV : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hUV hq)

private lemma h4c2c_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq),
    hVo, hVc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hP.2.2.2.1 r).2 q (hVU hq) c hc⟩,
    fun K hKc hKV => hP.2.2.2.2 K hKc (hKV.trans hVU)⟩

private lemma h4c2c_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (heq : f1ZEqOn U P Q) : f1ZIsAnalytic m U Q := by
  have hUo : IsOpen U := hP.2.1
  have hUc : f1IsConic U := hP.2.2.1
  refine ⟨fun k hk q hq => by rw [← heq k q hq]; exact hP.1 k hk q hq,
    hUo, hUc, fun r => ⟨fun q hq => ((hP.2.2.2.1 r).1 q hq).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, fun x hx => heq _ x hx⟩),
      fun q hq c hc => by
        simp only [f1Piece, f1ToDrop]
        rw [← heq _ _ (hUc q hq c hc), ← heq _ _ hq]
        exact (hP.2.2.2.1 r).2 q hq c hc⟩,
    fun K hKc hKU => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hP.2.2.2.2 K hKc hKU
      refine ⟨M, A, hM, hA, fun r q hq => ?_⟩
      simp only [f1ToDrop]
      rw [← heq (m - ↑r) q (hKU hq)]
      exact hbd r q hq⟩

private lemma h4c2c_f1ZOne_analytic {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun k hk _ _ => by
      have hn : ¬ k ≤ 0 := not_le.mpr hk
      simp [f1ZOne, f1OfDrop, hn],
    hUo, hUc, fun r => ⟨by
      by_cases hr : r = 0
      · subst hr; exact analyticOnNhd_const
      · have hz : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => 0 := by
          funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
        rw [hz]; exact analyticOnNhd_const,
      fun q _ c _ => by
        by_cases hr : r = 0
        · subst hr; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
        · simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩,
    fun _ _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r _ _ => by
      by_cases hr : r = 0
      · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      · simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩⟩

private lemma h4c2c_f1FirstUnitClass_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hVU : V ⊆ U) (hP : f1FirstUnitClass U P) : f1FirstUnitClass V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hVU hq), fun q hq => hP.2 q (hVU hq)⟩

private lemma h4c2c_g5IsNormalizedUnitary_mono {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary V P :=
  ⟨h4c2c_f1ZIsAnalytic_mono hVo hVc hVU hP.1,
    h4c2c_f1FirstUnitClass_mono hVU hP.2.1,
    h4c2c_f1ZEqOn_mono hVU hP.2.2.1,
    h4c2c_f1ZEqOn_mono hVU hP.2.2.2⟩

private lemma h4c2c_f1DY_congr {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (hfg : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DY i f q = f1DY i g q := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, hfg⟩
  simp only [f1DY, hev.fderiv_eq]

private lemma h4c2c_f1DP_congr {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (hfg : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DP i f q = f1DP i g q := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, hfg⟩
  simp only [f1DP, hev.fderiv_eq]

private lemma h4c2c_f1DY_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4c2c_f1DY_iter_congr hUo i k (h4c2c_f1DY_congr hUo hfg i) q hq

private lemma h4c2c_f1DP_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4c2c_f1DP_iter_congr hUo i k (h4c2c_f1DP_congr hUo hfg i) q hq

private lemma h4c2c_f1IterY_congr {U : Set F1PhasePt} (hUo : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterY α f q = f1IterY α g q :=
  h4c2c_f1DY_iter_congr hUo 2 (α 2)
    (h4c2c_f1DY_iter_congr hUo 1 (α 1)
      (h4c2c_f1DY_iter_congr hUo 0 (α 0) hfg))

private lemma h4c2c_f1IterP_congr {U : Set F1PhasePt} (hUo : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterP α f q = f1IterP α g q :=
  h4c2c_f1DP_iter_congr hUo 2 (α 2)
    (h4c2c_f1DP_iter_congr hUo 1 (α 1)
      (h4c2c_f1DP_iter_congr hUo 0 (α 0) hfg))

private lemma h4c2c_f1ZProd_congr {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hp := h4c2c_f1IterP_congr hUo ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (fun x hx => hP (m - r) x hx) q hq
    have hq' := h4c2c_f1IterY_congr hUo ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (fun x hx => hQ (n - s) x hx) q hq
    exact congrArg₂ (· * ·) (congrArg _ hp) hq'
  · rfl

private lemma h4c2c_f1ZProd_congr_left {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (Q : F1ZSym) :
    f1ZEqOn U (f1ZProd m n P1 Q) (f1ZProd m n P2 Q) :=
  h4c2c_f1ZProd_congr hUo m n hP (h4c2c_f1ZEqOn_refl Q)

private lemma h4c2c_f1ZProd_congr_right {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    (P : F1ZSym) {Q1 Q2 : F1ZSym} (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P Q1) (f1ZProd m n P Q2) :=
  h4c2c_f1ZProd_congr hUo m n (h4c2c_f1ZEqOn_refl P) hQ

private lemma h4c2c_f1ZAdjoint_congr {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) :
    f1ZEqOn U (f1ZAdjoint m P1) (f1ZAdjoint m P2) := by
  intro d q hq
  simp only [f1ZAdjoint, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropAdjoint, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hneg : ∀ x ∈ U, f1NegMom (f1Piece (f1ToDrop m P1) r) x =
        f1NegMom (f1Piece (f1ToDrop m P2) r) x := by
      intro x hx
      have hx' : (x.1, -x.2) ∈ U := by
        simpa [neg_one_smul] using hUc x hx (-1) (by norm_num)
      exact hP (m - r) (x.1, -x.2) hx'
    have h1 := h4c2c_f1IterP_congr hUo ![a0, a1, (m - d).toNat - r - a0 - a1]
      (h4c2c_f1IterY_congr hUo ![a0, a1, (m - d).toNat - r - a0 - a1] hneg) q hq
    exact congrArg _ h1
  · rfl

private lemma h4c2c_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  simp [f1ToDrop, f1OfDrop, hle]

private lemma h4c2c_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ m + n := not_le.mpr hd
      simp [f1ZProd, f1OfDrop, hnot], ?_⟩
  rw [f1ZProd, h4c2c_f1ToDrop_ofDrop]
  exact (hF1.1 U m n m (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop m P) hP.2 hQ.2 hP.2).2.2.2

private lemma h4c2c_f1ZProd0_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q) :
    f1ZIsAnalytic 0 U (f1ZProd 0 0 P Q) := by
  simpa using h4c2c_f1ZProd_analytic hF1 hP hQ

private lemma h4c2c_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ m := not_le.mpr hd
      simp [f1ZAdjoint, f1OfDrop, hnot], ?_⟩
  rw [f1ZAdjoint, h4c2c_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private lemma h4c2c_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  intro d q hq
  have h1 := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2).2.2.1
  simp only [f1ZProd, h4c2c_f1ToDrop_ofDrop, f1OfDrop]
  have hadd : m + n + l = m + (n + l) := add_assoc m n l
  rw [hadd]
  split_ifs with hd
  · exact h1 (m + (n + l) - d).toNat q hq
  · rfl

private lemma h4c2c_f1ZProd0_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q) (hR : f1ZIsAnalytic 0 U R) :
    f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 P Q) R) (f1ZProd 0 0 P (f1ZProd 0 0 Q R)) := by
  simpa using h4c2c_f1ZProd_assoc hF1 hP hQ hR

private lemma h4c2c_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  intro d q hq
  have h1 := (hF1.1 U m m m (f1ToDrop m P) (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2 hP.2).1
  simp only [f1ZProd, f1ZOne, h4c2c_f1ToDrop_ofDrop, f1OfDrop, zero_add]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4c2c_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  have h1 := (hF1.1 U m m m (f1ToDrop m P) (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2 hP.2).2.1
  simp only [f1ZProd, f1ZOne, h4c2c_f1ToDrop_ofDrop, f1OfDrop, add_zero]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4c2c_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  intro d q hq
  have h1 := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  simp only [f1ZAdjoint, f1ZProd, h4c2c_f1ToDrop_ofDrop, f1OfDrop, add_comm n m]
  split_ifs with hd
  · exact h1 (m + n - d).toNat q hq
  · rfl

private lemma h4c2c_f1ZAdjoint_prod0 (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q) :
    f1ZEqOn U (f1ZAdjoint 0 (f1ZProd 0 0 P Q)) (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P)) := by
  simpa using h4c2c_f1ZAdjoint_prod hF1 hP hQ

private lemma h4c2c_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  intro d q hq
  have h1 := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).2.2.1
  simp only [f1ZAdjoint, h4c2c_f1ToDrop_ofDrop, f1OfDrop]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4c2c_f1FirstUnitClass_prod {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1FirstUnitClass U P) (hQ : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := by omega
      simp [f1ZProd, f1OfDrop, hnot], fun q hq => ?_⟩
  simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
    f1Piece, f1ToDrop, hP.2 q hq, hQ.2 q hq]

private lemma h4c2c_f1FirstUnitClass_adj (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym}
    (hPa : f1ZIsAnalytic 0 U P) (hP1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZAdjoint, f1OfDrop, hnot], fun q hq => ?_⟩
  have h := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hPa.2 hPa.2).2.2.2.2.1 q hq
  simpa [f1ZAdjoint, f1OfDrop, f1ToDrop, hP1.2 q hq] using h

private lemma h4c2c_unitary_mul (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : g5IsNormalizedUnitary U P) (hQ : g5IsNormalizedUnitary U Q) :
    g5IsNormalizedUnitary U (f1ZProd 0 0 P Q) := by
  have hUo : IsOpen U := hP.1.2.1
  have hPa := hP.1
  have hQa := hQ.1
  have hPsa := h4c2c_f1ZAdjoint_analytic hF1 hPa
  have hQsa := h4c2c_f1ZAdjoint_analytic hF1 hQa
  have hPQa := h4c2c_f1ZProd0_analytic hF1 hPa hQa
  refine ⟨hPQa, h4c2c_f1FirstUnitClass_prod hP.2.1 hQ.2.1, ?_, ?_⟩
  · have h1 := h4c2c_f1ZProd_congr_left hUo 0 0 (h4c2c_f1ZAdjoint_prod0 hF1 hPa hQa) (f1ZProd 0 0 P Q)
    have h2 := h4c2c_f1ZProd0_assoc hF1 hQsa hPsa hPQa
    have h3 : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 P Q)) Q :=
      h4c2c_f1ZEqOn_trans (h4c2c_f1ZEqOn_symm (h4c2c_f1ZProd0_assoc hF1 hPsa hPa hQa))
        (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_left hUo 0 0 hP.2.2.1 Q)
          (h4c2c_f1ZProd_one_left hF1 hQa))
    exact h4c2c_f1ZEqOn_trans h1
      (h4c2c_f1ZEqOn_trans h2
        (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_right hUo 0 0 (f1ZAdjoint 0 Q) h3) hQ.2.2.1))
  · have h1 := h4c2c_f1ZProd_congr_right hUo 0 0 (f1ZProd 0 0 P Q) (h4c2c_f1ZAdjoint_prod0 hF1 hPa hQa)
    have h2 := h4c2c_f1ZProd0_assoc hF1 hPa hQa (h4c2c_f1ZProd0_analytic hF1 hQsa hPsa)
    have h3 : f1ZEqOn U (f1ZProd 0 0 Q (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P))) (f1ZAdjoint 0 P) :=
      h4c2c_f1ZEqOn_trans (h4c2c_f1ZEqOn_symm (h4c2c_f1ZProd0_assoc hF1 hQa hQsa hPsa))
        (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_left hUo 0 0 hQ.2.2.2 (f1ZAdjoint 0 P))
          (h4c2c_f1ZProd_one_left hF1 hPsa))
    exact h4c2c_f1ZEqOn_trans h1
      (h4c2c_f1ZEqOn_trans h2
        (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_right hUo 0 0 P h3) hP.2.2.2))

private lemma h4c2c_unitary_adj (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary U (f1ZAdjoint 0 P) := by
  have hUo : IsOpen U := hP.1.2.1
  refine ⟨h4c2c_f1ZAdjoint_analytic hF1 hP.1,
    h4c2c_f1FirstUnitClass_adj hF1 hP.1 hP.2.1, ?_, ?_⟩
  · exact h4c2c_f1ZEqOn_trans
      (h4c2c_f1ZProd_congr_left hUo 0 0 (h4c2c_f1ZAdjoint_invol hF1 hP.1) (f1ZAdjoint 0 P))
      hP.2.2.2
  · exact h4c2c_f1ZEqOn_trans
      (h4c2c_f1ZProd_congr_right hUo 0 0 (f1ZAdjoint 0 P) (h4c2c_f1ZAdjoint_invol hF1 hP.1))
      hP.2.2.1

private lemma h4c2c_unitary_map (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt} {P : F1ZSym}
    (hLoc : f1IsLocalOpMap U V φ (fun f q => f (Φ q)))
    (hMap : Set.MapsTo Φ V U)
    (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary V (φ P) := by
  have hPa := (hLoc.2.2.2.2.1 0 P hP.1).1
  have hVo : IsOpen V := hPa.2.1
  have hPsaU := h4c2c_f1ZAdjoint_analytic hF1 hP.1
  refine ⟨hPa, ⟨hPa.1, fun q hq => by
      have h := (hLoc.2.2.2.2.1 0 P hP.1).2 q hq
      exact h.trans (hP.2.1.2 (Φ q) (hMap hq))⟩, ?_, ?_⟩
  · have h1 := h4c2c_f1ZProd_congr_left hVo 0 0
      (h4c2c_f1ZEqOn_symm (hLoc.2.2.2.2.2.2 0 P hP.1)) (φ P)
    have h2 := h4c2c_f1ZEqOn_symm (hLoc.2.2.2.2.2.1 0 0 (f1ZAdjoint 0 P) P hPsaU hP.1)
    have h3 := hLoc.1 _ _ hP.2.2.1
    exact h4c2c_f1ZEqOn_trans h1 (h4c2c_f1ZEqOn_trans h2 (h4c2c_f1ZEqOn_trans h3 hLoc.2.1))
  · have h1 := h4c2c_f1ZProd_congr_right hVo 0 0 (φ P)
      (h4c2c_f1ZEqOn_symm (hLoc.2.2.2.2.2.2 0 P hP.1))
    have h2 := h4c2c_f1ZEqOn_symm (hLoc.2.2.2.2.2.1 0 0 P (f1ZAdjoint 0 P) hP.1 hPsaU)
    have h3 := hLoc.1 _ _ hP.2.2.2
    exact h4c2c_f1ZEqOn_trans h1 (h4c2c_f1ZEqOn_trans h2 (h4c2c_f1ZEqOn_trans h3 hLoc.2.1))

private lemma h4c2c_g5Ad_congr {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {T1 T2 A1 A2 : F1ZSym}
    (hT : f1ZEqOn U T1 T2) (hA : f1ZEqOn U A1 A2) :
    f1ZEqOn U (g5Ad T1 m A1) (g5Ad T2 m A2) :=
  h4c2c_f1ZProd_congr hUo m 0 (h4c2c_f1ZProd_congr hUo 0 m hT hA)
    (h4c2c_f1ZAdjoint_congr hUo hUc 0 hT)

private lemma h4c2c_g5Ad_congr_right {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    (T : F1ZSym) (m : ℤ) {A1 A2 : F1ZSym} (hA : f1ZEqOn U A1 A2) :
    f1ZEqOn U (g5Ad T m A1) (g5Ad T m A2) :=
  h4c2c_g5Ad_congr hUo hUc m (h4c2c_f1ZEqOn_refl T) hA

private lemma h4c2c_g5Ad_congr_left {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {T1 T2 : F1ZSym} (hT : f1ZEqOn U T1 T2) (m : ℤ) (A : F1ZSym) :
    f1ZEqOn U (g5Ad T1 m A) (g5Ad T2 m A) :=
  h4c2c_g5Ad_congr hUo hUc m hT (h4c2c_f1ZEqOn_refl A)

private lemma h4c2c_g5Ad_comp (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {T1 T2 A : F1ZSym}
    (hT1 : f1ZIsAnalytic 0 U T1) (hT2 : f1ZIsAnalytic 0 U T2) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (g5Ad T1 m (g5Ad T2 m A)) (g5Ad (f1ZProd 0 0 T1 T2) m A) := by
  have hUo : IsOpen U := hT1.2.1
  have hT1s := h4c2c_f1ZAdjoint_analytic hF1 hT1
  have hT2s := h4c2c_f1ZAdjoint_analytic hF1 hT2
  have hT2A : f1ZIsAnalytic m U (f1ZProd 0 m T2 A) := by
    simpa [zero_add] using h4c2c_f1ZProd_analytic hF1 hT2 hA
  have hT12 := h4c2c_f1ZProd0_analytic hF1 hT1 hT2
  have h1 : f1ZEqOn U (f1ZProd 0 m T1 (f1ZProd m 0 (f1ZProd 0 m T2 A) (f1ZAdjoint 0 T2)))
      (f1ZProd m 0 (f1ZProd 0 m T1 (f1ZProd 0 m T2 A)) (f1ZAdjoint 0 T2)) := by
    have h := h4c2c_f1ZProd_assoc hF1 hT1 hT2A hT2s
    simpa [zero_add, add_zero] using h4c2c_f1ZEqOn_symm h
  have h2 : f1ZEqOn U (f1ZProd 0 m T1 (f1ZProd 0 m T2 A)) (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A) := by
    have h := h4c2c_f1ZProd_assoc hF1 hT1 hT2 hA
    simpa [zero_add] using h4c2c_f1ZEqOn_symm h
  have h3 := h4c2c_f1ZProd_congr_left hUo m 0
    (h4c2c_f1ZEqOn_trans h1 (h4c2c_f1ZProd_congr_left hUo m 0 h2 (f1ZAdjoint 0 T2)))
    (f1ZAdjoint 0 T1)
  have hT12A : f1ZIsAnalytic m U (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A) := by
    simpa [zero_add] using h4c2c_f1ZProd_analytic hF1 hT12 hA
  have h4 : f1ZEqOn U
      (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A) (f1ZAdjoint 0 T2)) (f1ZAdjoint 0 T1))
      (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A) (f1ZProd 0 0 (f1ZAdjoint 0 T2) (f1ZAdjoint 0 T1))) := by
    simpa [add_zero] using h4c2c_f1ZProd_assoc hF1 hT12A hT2s hT1s
  have h5 := h4c2c_f1ZProd_congr_right hUo m 0 (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A)
    (h4c2c_f1ZEqOn_symm (h4c2c_f1ZAdjoint_prod0 hF1 hT1 hT2))
  exact h4c2c_f1ZEqOn_trans h3 (h4c2c_f1ZEqOn_trans h4 h5)

private lemma h4c2c_g5Ad_map (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {m : ℤ} {T A : F1ZSym}
    (hLoc : f1IsLocalOpMap U V φ E) (hT : f1ZIsAnalytic 0 U T) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn V (φ (g5Ad T m A)) (g5Ad (φ T) m (φ A)) := by
  have hTa : f1ZIsAnalytic 0 V (φ T) := (hLoc.2.2.2.2.1 0 T hT).1
  have hVo : IsOpen V := hTa.2.1
  have hTs := h4c2c_f1ZAdjoint_analytic hF1 hT
  have hTA : f1ZIsAnalytic m U (f1ZProd 0 m T A) := by
    simpa [zero_add] using h4c2c_f1ZProd_analytic hF1 hT hA
  have h1 := hLoc.2.2.2.2.2.1 m 0 (f1ZProd 0 m T A) (f1ZAdjoint 0 T) hTA hTs
  have h2 := h4c2c_f1ZProd_congr hVo m 0
    (hLoc.2.2.2.2.2.1 0 m T A hT hA) (hLoc.2.2.2.2.2.2 0 T hT)
  exact h4c2c_f1ZEqOn_trans h1 h2

private lemma h4c2c_g5Ad_mul_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {T A : F1ZSym}
    (hT : g5IsNormalizedUnitary U T) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (f1ZProd m 0 (g5Ad T m A) T) (f1ZProd 0 m T A) := by
  have hUo : IsOpen U := hT.1.2.1
  have hTs := h4c2c_f1ZAdjoint_analytic hF1 hT.1
  have hTA : f1ZIsAnalytic m U (f1ZProd 0 m T A) := by
    simpa [zero_add] using h4c2c_f1ZProd_analytic hF1 hT.1 hA
  have h1 : f1ZEqOn U (f1ZProd m 0 (g5Ad T m A) T)
      (f1ZProd m 0 (f1ZProd 0 m T A) (f1ZProd 0 0 (f1ZAdjoint 0 T) T)) := by
    simpa [g5Ad, add_zero] using h4c2c_f1ZProd_assoc hF1 hTA hTs hT.1
  have h2 := h4c2c_f1ZProd_congr_right hUo m 0 (f1ZProd 0 m T A) hT.2.2.1
  exact h4c2c_f1ZEqOn_trans h1 (h4c2c_f1ZEqOn_trans h2 (h4c2c_f1ZProd_one_right hF1 hTA))

private lemma h4c2c_g5Ad_cancel_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {T A : F1ZSym}
    (hT : g5IsNormalizedUnitary U T) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (g5Ad (f1ZAdjoint 0 T) m (g5Ad T m A)) A := by
  have hUo : IsOpen U := hT.1.2.1
  have hUc : f1IsConic U := hT.1.2.2.1
  have hTs := h4c2c_f1ZAdjoint_analytic hF1 hT.1
  have h1 := h4c2c_g5Ad_comp hF1 hTs hT.1 hA
  have h2 := h4c2c_g5Ad_congr_left hUo hUc hT.2.2.1 m A
  have hAdjOne : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
    intro d q hq
    have hOneA : f1DropIsAnalytic 0 U f1DropOne := by
      have h := (h4c2c_f1ZOne_analytic hUo hUc).2
      simpa [f1ZOne, h4c2c_f1ToDrop_ofDrop] using h
    have h := (hF1.2.2.1 U 0 0 f1DropOne f1DropOne hOneA hOneA).2.1
    simp only [f1ZAdjoint, f1ZOne, h4c2c_f1ToDrop_ofDrop, f1OfDrop]
    split_ifs with hd
    · exact h (0 - d).toNat q hq
    · rfl
  have h3 : f1ZEqOn U (g5Ad f1ZOne m A) A := by
    unfold g5Ad
    exact h4c2c_f1ZEqOn_trans
      (h4c2c_f1ZProd_congr hUo m 0 (h4c2c_f1ZProd_one_left hF1 hA) hAdjOne)
      (h4c2c_f1ZProd_one_right hF1 hA)
  exact h4c2c_f1ZEqOn_trans h1 (h4c2c_f1ZEqOn_trans h2 h3)

private lemma h4c2c_opModEqOn_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v :=
  fun _ _ _ => rfl

private lemma h4c2c_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {v w : OpModSec}
    (h : opModEqOn W v w) : opModEqOn W w v :=
  fun d pt hpt => (h d pt hpt).symm

private lemma h4c2c_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec}
    (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w :=
  fun d pt hpt => (h1 d pt hpt).trans (h2 d pt hpt)

private lemma h4c2c_opModIsAnalytic_add {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (hm1 : opModIsAnalytic d W m1) (hm2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, hm1.1 k hk pt hpt, hm2.1 k hk pt hpt],
    hm1.2.1, hm1.2.2.1, hm1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hm1.2.2.2.2.1 r).1 qt hqt).add ((hm2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change h3ModPiece (opModToH3Form d m1) r (qt.1, s * qt.2) +
          h3ModPiece (opModToH3Form d m2) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (h3ModPiece (opModToH3Form d m1) r qt +
            h3ModPiece (opModToH3Form d m2) r qt)
        rw [(hm1.2.2.2.2.1 r).2 qt hqt s hs, (hm2.2.2.2.2.1 r).2 qt hqt s hs]; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hm1.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hm2.2.2.2.2.2 K hKc hKW
      let A := max A1 A2
      refine ⟨M1 + M2, A, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _), fun r qt hqt => ?_⟩
      change ‖opModToH3Form d m1 r qt.1 qt.2 + opModToH3Form d m2 r qt.1 qt.2‖ ≤ _
      have h1 : M1 * A1 ^ r * (r.factorial : ℝ) ≤ M1 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA1.le (le_max_left _ _) r) hM1) (Nat.cast_nonneg _)
      have h2 : M2 * A2 ^ r * (r.factorial : ℝ) ≤ M2 * A ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hA2.le (le_max_right _ _) r) hM2) (Nat.cast_nonneg _)
      calc ‖opModToH3Form d m1 r qt.1 qt.2 + opModToH3Form d m2 r qt.1 qt.2‖
          ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) :=
            add_le_add (hbd1 r qt hqt) (hbd2 r qt hqt)
        _ ≤ M1 * A ^ r * (r.factorial : ℝ) + M2 * A ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ = (M1 + M2) * A ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4c2c_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (c : ℂ) {v : OpModSec}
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

private lemma h4c2c_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (hu : opModIsAnalytic d W u) (heq : opModEqOn W u v) : opModIsAnalytic d W v := by
  refine ⟨fun k hk pt hpt => by rw [← heq k pt hpt]; exact hu.1 k hk pt hpt,
    hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hu.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hu.2.1.mem_nhds hqt,
          fun qt' hqt' => heq _ _ hqt'⟩),
      fun qt hqt s hs => by
        simp only [h3ModPiece, opModToH3Form]
        rw [← heq _ _ (hu.2.2.1 qt hqt s hs), ← heq _ _ hqt]
        exact (hu.2.2.2.2.1 r).2 qt hqt s hs⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hu.2.2.2.2.2 K hKc hKW
      refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
      simp only [opModToH3Form]
      rw [← heq _ _ (hKW hqt)]
      exact hbd r qt hqt⟩

/-! ### 2. Operator/Module Composition, `R = Q * k^b(P)`, and `Y^* P' φ^t(X)` -/

private lemma h4c2c_sheaf_comp
    {U_s U_m U_t : Set F1PhasePt} {Φ_a Φ_b : F1PhasePt → F1PhasePt} {ka kb : F1ZSym → F1ZSym}
    (hUm_o : IsOpen U_m) (hUm_c : f1IsConic U_m)
    (hMap_b : Set.MapsTo Φ_b U_t U_m)
    (hCont_a : ContinuousOn Φ_a U_m)
    (hHom_a : ∀ q ∈ U_m, ∀ c : ℂ, c ≠ 0 → Φ_a (q.1, c • q.2) = ((Φ_a q).1, c • (Φ_a q).2))
    (hka : f1IsSheafLocalOpMap U_s U_m ka Φ_a)
    (hkb : f1IsSheafLocalOpMap U_m U_t kb Φ_b) :
    f1IsSheafLocalOpMap U_s U_t (kb ∘ ka) (Φ_a ∘ Φ_b) := by
  intro V_s V_t hVso hVsc hVsU hVto hVtc hVtU hMap
  let V_m : Set F1PhasePt := U_m ∩ Φ_a ⁻¹' V_s
  have hVmo : IsOpen V_m := hCont_a.isOpen_inter_preimage hUm_o hVso
  have hVmc : f1IsConic V_m := fun q ⟨hqm, hqs⟩ c hc =>
    ⟨hUm_c q hqm c hc, by show Φ_a (q.1, c • q.2) ∈ V_s; rw [hHom_a q hqm c hc]; exact hVsc _ hqs c hc⟩
  have hLa := hka V_s V_m hVso hVsc hVsU hVmo hVmc inter_subset_left (fun _ h => h.2)
  have hLb := hkb V_m V_t hVmo hVmc inter_subset_left hVto hVtc hVtU
    (fun q hq => ⟨hMap_b (hVtU hq), hMap hq⟩)
  refine ⟨fun P Q hPQ => hLb.1 _ _ (hLa.1 P Q hPQ),
    h4c2c_f1ZEqOn_trans (hLb.1 _ _ hLa.2.1) hLb.2.1,
    fun P Q => h4c2c_f1ZEqOn_trans (hLb.1 _ _ (hLa.2.2.1 P Q)) (hLb.2.2.1 _ _),
    fun c P => h4c2c_f1ZEqOn_trans (hLb.1 _ _ (hLa.2.2.2.1 c P)) (hLb.2.2.2.1 c _),
    fun m P hP => by
      have h1 := hLa.2.2.2.2.1 m P hP
      have h2 := hLb.2.2.2.2.1 m (ka P) h1.1
      refine ⟨h2.1, fun q hq => (h2.2 q hq).trans (h1.2 (Φ_b q) ⟨hMap_b (hVtU hq), hMap hq⟩)⟩,
    fun m n P Q hP hQ =>
      h4c2c_f1ZEqOn_trans (hLb.1 _ _ (hLa.2.2.2.2.2.1 m n P Q hP hQ))
        (hLb.2.2.2.2.2.1 m n (ka P) (ka Q) (hLa.2.2.2.2.1 m P hP).1 (hLa.2.2.2.2.1 n Q hQ).1),
    fun m P hP =>
      h4c2c_f1ZEqOn_trans (hLb.1 _ _ (hLa.2.2.2.2.2.2 m P hP))
        (hLb.2.2.2.2.2.2 m (ka P) (hLa.2.2.2.2.1 m P hP).1)⟩

private lemma h4c2c_clause3a (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (U_s1 U_s2 U_m1 U_m2 U_t1 U_t2 D_ov_s D_ov_m D_ov_t D3_s D3_m D3_t : Set F1PhasePt)
    (Φ_a1 Φ_a2 Φ_b1 Φ_b2 φ_s_12 φ_m_12 φ_t_12 : F1PhasePt → F1PhasePt)
    (ka1 ka2 kb1 kb2 phiS phiM phiT : F1ZSym → F1ZSym)
    (Ua12 Ua23 Ua13 Ub12 Ub23 Ub13 Cs123 Cm123 Ct123 : F1ZSym)
    (_hUs1o : IsOpen U_s1) (_hUs1c : f1IsConic U_s1) (_hUs2o : IsOpen U_s2) (_hUs2c : f1IsConic U_s2)
    (hUm1o : IsOpen U_m1) (hUm1c : f1IsConic U_m1) (hUm2o : IsOpen U_m2) (hUm2c : f1IsConic U_m2)
    (_hUt1o : IsOpen U_t1) (_hUt1c : f1IsConic U_t1) (hUt2o : IsOpen U_t2) (hUt2c : f1IsConic U_t2)
    (_hDovso : IsOpen D_ov_s) (_hDovsc : f1IsConic D_ov_s) (hDovs_sub : D_ov_s ⊆ U_s1)
    (hDovmo : IsOpen D_ov_m) (hDovmc : f1IsConic D_ov_m) (hDovm_sub : D_ov_m ⊆ U_m1)
    (hDovto : IsOpen D_ov_t) (hDovtc : f1IsConic D_ov_t) (hDovt_sub : D_ov_t ⊆ U_t1)
    (hD3so : IsOpen D3_s) (hD3sc : f1IsConic D3_s) (hD3s_sub : D3_s ⊆ D_ov_s)
    (hD3mo : IsOpen D3_m) (hD3mc : f1IsConic D3_m) (hD3m_sub : D3_m ⊆ D_ov_m)
    (hD3to : IsOpen D3_t) (hD3tc : f1IsConic D3_t) (hD3t_sub : D3_t ⊆ D_ov_t)
    (_hMap_a1 : Set.MapsTo Φ_a1 U_m1 U_s1) (_hMap_a2 : Set.MapsTo Φ_a2 U_m2 U_s2)
    (hMap_b1 : Set.MapsTo Φ_b1 U_t1 U_m1) (hMap_b2 : Set.MapsTo Φ_b2 U_t2 U_m2)
    (_hMap_ps : Set.MapsTo φ_s_12 D_ov_s U_s2) (hMap_pm : Set.MapsTo φ_m_12 D_ov_m U_m2)
    (hMap_pt : Set.MapsTo φ_t_12 D_ov_t U_t2)
    (_hMap_a1_ov : Set.MapsTo Φ_a1 D_ov_m D_ov_s) (hMap_b1_ov : Set.MapsTo Φ_b1 D_ov_t D_ov_m)
    (hMap_a1_3 : Set.MapsTo Φ_a1 D3_m D3_s) (hMap_b1_3 : Set.MapsTo Φ_b1 D3_t D3_m)
    (hMap_pt3 : Set.MapsTo φ_t_12 D3_t U_t2) (hMap_b2pt3 : Set.MapsTo (fun q => Φ_b2 (φ_t_12 q)) D3_t U_m2)
    (hCont_a1 : ContinuousOn Φ_a1 U_m1)
    (hHom_a1 : ∀ q ∈ U_m1, ∀ c : ℂ, c ≠ 0 → Φ_a1 (q.1, c • q.2) = ((Φ_a1 q).1, c • (Φ_a1 q).2))
    (hCont_a2 : ContinuousOn Φ_a2 U_m2)
    (hHom_a2 : ∀ q ∈ U_m2, ∀ c : ℂ, c ≠ 0 → Φ_a2 (q.1, c • q.2) = ((Φ_a2 q).1, c • (Φ_a2 q).2))
    (hCont_b2 : ContinuousOn Φ_b2 U_t2)
    (hHom_b2 : ∀ q ∈ U_t2, ∀ c : ℂ, c ≠ 0 → Φ_b2 (q.1, c • q.2) = ((Φ_b2 q).1, c • (Φ_b2 q).2))
    (hCont_pm : ContinuousOn φ_m_12 D_ov_m)
    (hHom_pm : ∀ q ∈ D_ov_m, ∀ c : ℂ, c ≠ 0 → φ_m_12 (q.1, c • q.2) = ((φ_m_12 q).1, c • (φ_m_12 q).2))
    (hka1 : f1IsSheafLocalOpMap U_s1 U_m1 ka1 Φ_a1)
    (hka2 : f1IsSheafLocalOpMap U_s2 U_m2 ka2 Φ_a2)
    (hkb1 : f1IsSheafLocalOpMap U_m1 U_t1 kb1 Φ_b1)
    (hkb2 : f1IsSheafLocalOpMap U_m2 U_t2 kb2 Φ_b2)
    (_hphiS : f1IsSheafLocalOpMap U_s2 D_ov_s phiS φ_s_12)
    (hphiM : f1IsSheafLocalOpMap U_m2 D_ov_m phiM φ_m_12)
    (hphiT : f1IsSheafLocalOpMap U_t2 D_ov_t phiT φ_t_12)
    (hUa12 : g5IsNormalizedUnitary D_ov_m Ua12) (hUa23 : g5IsNormalizedUnitary U_m2 Ua23)
    (hUa13 : g5IsNormalizedUnitary D3_m Ua13)
    (hUb12 : g5IsNormalizedUnitary D_ov_t Ub12) (hUb23 : g5IsNormalizedUnitary U_t2 Ub23)
    (hUb13 : g5IsNormalizedUnitary D3_t Ub13)
    (hCs : f1ZIsAnalytic 0 D3_s Cs123) (hCm : f1ZIsAnalytic 0 D3_m Cm123)
    (hCt : f1ZIsAnalytic 0 D3_t Ct123)
    (hDesc_a : ∀ V_s V_m, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s2 →
      IsOpen V_m → f1IsConic V_m → V_m ⊆ D_ov_m →
      Set.MapsTo (fun q => Φ_a2 (φ_m_12 q)) V_m V_s →
      ∀ m P, f1ZIsAnalytic m V_s P →
        f1ZEqOn V_m (ka1 (phiS P)) (g5Ad Ua12 m (phiM (ka2 P))))
    (hDesc_b : ∀ V_m V_t, IsOpen V_m → f1IsConic V_m → V_m ⊆ U_m2 →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ D_ov_t →
      Set.MapsTo (fun q => Φ_b2 (φ_t_12 q)) V_t V_m →
      ∀ m P, f1ZIsAnalytic m V_m P →
        f1ZEqOn V_t (kb1 (phiM P)) (g5Ad Ub12 m (phiT (kb2 P))))
    (hAssoc_a : g5SatisfiesBothAssocDescent D3_m ka1 phiM Ua12 Ua23 Ua13 Cm123 Cs123)
    (hAssoc_b : g5SatisfiesBothAssocDescent D3_t kb1 phiT Ub12 Ub23 Ub13 Ct123 Cm123) :
    let kc1 := kb1 ∘ ka1
    let kc2 := kb2 ∘ ka2
    let Uc12 := f1ZProd 0 0 (kb1 Ua12) Ub12
    let Uc23 := f1ZProd 0 0 (kb2 Ua23) Ub23
    let Uc13 := f1ZProd 0 0 (kb1 Ua13) Ub13
    f1IsSheafLocalOpMap U_s1 U_t1 kc1 (Φ_a1 ∘ Φ_b1) ∧
    g5IsNormalizedUnitary D_ov_t Uc12 ∧
    (∀ V_s V_t, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s2 →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ D_ov_t →
      Set.MapsTo (fun q => Φ_a2 (Φ_b2 (φ_t_12 q))) V_t V_s →
      Set.MapsTo (fun q => Φ_b2 (φ_t_12 q)) V_t U_m2 →
      (∀ q ∈ V_t, Φ_b2 (φ_t_12 q) = φ_m_12 (Φ_b1 q)) →
      ∀ m P, f1ZIsAnalytic m V_s P →
        f1ZEqOn V_t (kc1 (phiS P)) (g5Ad Uc12 m (phiT (kc2 P)))) ∧
    g5SatisfiesBothAssocDescent D3_t kc1 phiT Uc12 Uc23 Uc13 Ct123 Cs123 := by
  dsimp only
  have hkb1_ov := hkb1 D_ov_m D_ov_t hDovmo hDovmc hDovm_sub hDovto hDovtc hDovt_sub hMap_b1_ov
  have hkb1_Ua12 : g5IsNormalizedUnitary D_ov_t (kb1 Ua12) :=
    h4c2c_unitary_map hF1 hkb1_ov hMap_b1_ov hUa12
  have hUc12 : g5IsNormalizedUnitary D_ov_t (f1ZProd 0 0 (kb1 Ua12) Ub12) :=
    h4c2c_unitary_mul hF1 hkb1_Ua12 hUb12
  refine ⟨h4c2c_sheaf_comp hUm1o hUm1c hMap_b1 hCont_a1 hHom_a1 hka1 hkb1, hUc12, ?_, ?_⟩
  · -- Pairwise overlap descent for kc1 = kb1 ∘ ka1 and Uc12 = kb1 Ua12 * Ub12
    intro V_s V_t hVso hVsc hVsU hVto hVtc hVtD hMap_c hMap_m hComm m P hP
    let V_m : Set F1PhasePt := U_m2 ∩ Φ_a2 ⁻¹' V_s
    have hVmo : IsOpen V_m := hCont_a2.isOpen_inter_preimage hUm2o hVso
    have hVmc : f1IsConic V_m := fun q ⟨hqm, hqs⟩ c hc =>
      ⟨hUm2c q hqm c hc, by show Φ_a2 (q.1, c • q.2) ∈ V_s; rw [hHom_a2 q hqm c hc]; exact hVsc _ hqs c hc⟩
    let D_m : Set F1PhasePt := D_ov_m ∩ (Φ_a2 ∘ φ_m_12) ⁻¹' V_s
    have hDmo : IsOpen D_m :=
      (hCont_a2.comp hCont_pm hMap_pm).isOpen_inter_preimage hDovmo hVso
    have hDmc : f1IsConic D_m := fun q ⟨hqd, hqs⟩ c hc =>
      ⟨hDovmc q hqd c hc, by
        show Φ_a2 (φ_m_12 (q.1, c • q.2)) ∈ V_s
        rw [hHom_pm q hqd c hc, hHom_a2 (φ_m_12 q) (hMap_pm hqd) c hc]
        exact hVsc _ hqs c hc⟩
    have hMap_b1_Vt : Set.MapsTo Φ_b1 V_t D_m := fun q hq => by
      refine ⟨hMap_b1_ov (hVtD hq), ?_⟩
      show Φ_a2 (φ_m_12 (Φ_b1 q)) ∈ V_s
      rw [← hComm q hq]; exact hMap_c hq
    have hka2_loc := hka2 V_s V_m hVso hVsc hVsU hVmo hVmc inter_subset_left (fun _ h => h.2)
    have hka2P : f1ZIsAnalytic m V_m (ka2 P) := (hka2_loc.2.2.2.2.1 m P hP).1
    have hphiM_loc := hphiM V_m D_m hVmo hVmc inter_subset_left hDmo hDmc inter_subset_left
      (fun q hq => ⟨hMap_pm hq.1, hq.2⟩)
    have hphiM_ka2P : f1ZIsAnalytic m D_m (phiM (ka2 P)) := (hphiM_loc.2.2.2.2.1 m _ hka2P).1
    have hkb1_loc := hkb1 D_m V_t hDmo hDmc (inter_subset_left.trans hDovm_sub)
      hVto hVtc (hVtD.trans hDovt_sub) hMap_b1_Vt
    have h1 : f1ZEqOn V_t (kb1 (ka1 (phiS P))) (kb1 (g5Ad Ua12 m (phiM (ka2 P)))) :=
      hkb1_loc.1 _ _ (hDesc_a V_s D_m hVso hVsc hVsU hDmo hDmc inter_subset_left (fun _ h => h.2) m P hP)
    have hUa12_Dm := h4c2c_f1ZIsAnalytic_mono hDmo hDmc inter_subset_left hUa12.1
    have h2 : f1ZEqOn V_t (kb1 (g5Ad Ua12 m (phiM (ka2 P))))
        (g5Ad (kb1 Ua12) m (kb1 (phiM (ka2 P)))) :=
      h4c2c_g5Ad_map hF1 hkb1_loc hUa12_Dm hphiM_ka2P
    have h3 : f1ZEqOn V_t (kb1 (phiM (ka2 P))) (g5Ad Ub12 m (phiT (kb2 (ka2 P)))) :=
      hDesc_b V_m V_t hVmo hVmc inter_subset_left hVto hVtc hVtD
        (fun q hq => ⟨hMap_m hq, hMap_c hq⟩) m (ka2 P) hka2P
    let V_t2 : Set F1PhasePt := U_t2 ∩ Φ_b2 ⁻¹' V_m
    have hVt2o : IsOpen V_t2 := hCont_b2.isOpen_inter_preimage hUt2o hVmo
    have hVt2c : f1IsConic V_t2 := fun q ⟨hqt, hqm⟩ c hc =>
      ⟨hUt2c q hqt c hc, by show Φ_b2 (q.1, c • q.2) ∈ V_m; rw [hHom_b2 q hqt c hc]; exact hVmc _ hqm c hc⟩
    have hkb2_loc := hkb2 V_m V_t2 hVmo hVmc inter_subset_left hVt2o hVt2c inter_subset_left (fun _ h => h.2)
    have hkc2P : f1ZIsAnalytic m V_t2 (kb2 (ka2 P)) := (hkb2_loc.2.2.2.2.1 m _ hka2P).1
    have hphiT_loc := hphiT V_t2 V_t hVt2o hVt2c inter_subset_left hVto hVtc hVtD
      (fun q hq => ⟨hMap_pt (hVtD hq), hMap_m hq, hMap_c hq⟩)
    have hphiT_kc2 : f1ZIsAnalytic m V_t (phiT (kb2 (ka2 P))) :=
      (hphiT_loc.2.2.2.2.1 m _ hkc2P).1
    have h4 := h4c2c_g5Ad_congr_right hVto hVtc (kb1 Ua12) m h3
    have h5 := h4c2c_g5Ad_comp hF1
      (h4c2c_f1ZIsAnalytic_mono hVto hVtc hVtD hkb1_Ua12.1)
      (h4c2c_f1ZIsAnalytic_mono hVto hVtc hVtD hUb12.1) hphiT_kc2
    exact h4c2c_f1ZEqOn_trans h1 (h4c2c_f1ZEqOn_trans h2 (h4c2c_f1ZEqOn_trans h4 h5))
  · -- Triple associator descent on D3_t:
    -- (Uc12 * phiT Uc23) * Ct123 = kc1 Cs123 * Uc13
    have hkb1_3 := hkb1 D3_m D3_t hD3mo hD3mc (hD3m_sub.trans hDovm_sub)
      hD3to hD3tc (hD3t_sub.trans hDovt_sub) hMap_b1_3
    have hka1_3 := hka1 D3_s D3_m hD3so hD3sc (hD3s_sub.trans hDovs_sub)
      hD3mo hD3mc (hD3m_sub.trans hDovm_sub) hMap_a1_3
    have hphiM_3 := hphiM U_m2 D3_m hUm2o hUm2c Subset.rfl hD3mo hD3mc hD3m_sub
      (fun q hq => hMap_pm (hD3m_sub hq))
    have hphiT_3 := hphiT U_t2 D3_t hUt2o hUt2c Subset.rfl hD3to hD3tc hD3t_sub hMap_pt3
    have hkb2_all := hkb2 U_m2 U_t2 hUm2o hUm2c Subset.rfl hUt2o hUt2c Subset.rfl hMap_b2
    have hkb2_Ua23 : f1ZIsAnalytic 0 U_t2 (kb2 Ua23) := (hkb2_all.2.2.2.2.1 0 Ua23 hUa23.1).1
    have hphiT_kb2_Ua23 : f1ZIsAnalytic 0 D3_t (phiT (kb2 Ua23)) :=
      (hphiT_3.2.2.2.2.1 0 _ hkb2_Ua23).1
    have hphiT_Ub23 : f1ZIsAnalytic 0 D3_t (phiT Ub23) := (hphiT_3.2.2.2.2.1 0 _ hUb23.1).1
    have hkb1_Ua12_3 : f1ZIsAnalytic 0 D3_t (kb1 Ua12) :=
      h4c2c_f1ZIsAnalytic_mono hD3to hD3tc hD3t_sub hkb1_Ua12.1
    have hUb12_3 : g5IsNormalizedUnitary D3_t Ub12 :=
      h4c2c_g5IsNormalizedUnitary_mono hD3to hD3tc hD3t_sub hUb12
    have hkb1_Ua13_3 : f1ZIsAnalytic 0 D3_t (kb1 Ua13) := (hkb1_3.2.2.2.2.1 0 _ hUa13.1).1
    have hUa12_3 : f1ZIsAnalytic 0 D3_m Ua12 :=
      h4c2c_f1ZIsAnalytic_mono hD3mo hD3mc hD3m_sub hUa12.1
    have hphiM_Ua23_3 : f1ZIsAnalytic 0 D3_m (phiM Ua23) := (hphiM_3.2.2.2.2.1 0 _ hUa23.1).1
    have hkb1_phiM_Ua23 : f1ZIsAnalytic 0 D3_t (kb1 (phiM Ua23)) :=
      (hkb1_3.2.2.2.2.1 0 _ hphiM_Ua23_3).1
    have hkb1_Cm : f1ZIsAnalytic 0 D3_t (kb1 Cm123) := (hkb1_3.2.2.2.2.1 0 _ hCm).1
    have hka1_Cs : f1ZIsAnalytic 0 D3_m (ka1 Cs123) := (hka1_3.2.2.2.2.1 0 _ hCs).1
    have hkc1_Cs : f1ZIsAnalytic 0 D3_t (kb1 (ka1 Cs123)) := (hkb1_3.2.2.2.2.1 0 _ hka1_Cs).1
    have hStep1 : f1ZEqOn D3_t (phiT (f1ZProd 0 0 (kb2 Ua23) Ub23))
        (f1ZProd 0 0 (phiT (kb2 Ua23)) (phiT Ub23)) :=
      hphiT_3.2.2.2.2.2.1 0 0 (kb2 Ua23) Ub23 hkb2_Ua23 hUb23.1
    have hDesc_Ua23 : f1ZEqOn D3_t (kb1 (phiM Ua23)) (g5Ad Ub12 0 (phiT (kb2 Ua23))) :=
      hDesc_b U_m2 D3_t hUm2o hUm2c Subset.rfl hD3to hD3tc hD3t_sub hMap_b2pt3 0 Ua23 hUa23.1
    have hStep2 : f1ZEqOn D3_t (f1ZProd 0 0 Ub12 (phiT (kb2 Ua23)))
        (f1ZProd 0 0 (kb1 (phiM Ua23)) Ub12) := by
      have h1 := h4c2c_g5Ad_mul_right hF1 hUb12_3 hphiT_kb2_Ua23
      have h2 := h4c2c_f1ZProd_congr_left hD3to 0 0 hDesc_Ua23 Ub12
      exact h4c2c_f1ZEqOn_symm (h4c2c_f1ZEqOn_trans h2 h1)
    have hA1 := h4c2c_f1ZProd0_analytic hF1 hphiT_kb2_Ua23 hphiT_Ub23
    have hA3 := h4c2c_f1ZProd0_analytic hF1 hkb1_Ua12_3 hkb1_phiM_Ua23
    have hUb12_Ub23 := h4c2c_f1ZProd0_analytic hF1 hUb12_3.1 hphiT_Ub23
    have hL1 := h4c2c_f1ZProd_congr_left hD3to 0 0
      (h4c2c_f1ZProd_congr_right hD3to 0 0 (f1ZProd 0 0 (kb1 Ua12) Ub12) hStep1) Ct123
    have hL2 : f1ZEqOn D3_t
        (f1ZProd 0 0 (f1ZProd 0 0 (kb1 Ua12) Ub12) (f1ZProd 0 0 (phiT (kb2 Ua23)) (phiT Ub23)))
        (f1ZProd 0 0 (f1ZProd 0 0 (kb1 Ua12) (kb1 (phiM Ua23))) (f1ZProd 0 0 Ub12 (phiT Ub23))) := by
      have p1 := h4c2c_f1ZProd0_assoc hF1 hkb1_Ua12_3 hUb12_3.1 hA1
      have p2 := h4c2c_f1ZEqOn_symm (h4c2c_f1ZProd0_assoc hF1 hUb12_3.1 hphiT_kb2_Ua23 hphiT_Ub23)
      have p3 := h4c2c_f1ZEqOn_trans
        (h4c2c_f1ZProd_congr_left hD3to 0 0 hStep2 (phiT Ub23))
        (h4c2c_f1ZProd0_assoc hF1 hkb1_phiM_Ua23 hUb12_3.1 hphiT_Ub23)
      have p4 := h4c2c_f1ZEqOn_symm (h4c2c_f1ZProd0_assoc hF1 hkb1_Ua12_3 hkb1_phiM_Ua23 hUb12_Ub23)
      exact h4c2c_f1ZEqOn_trans p1
        (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_right hD3to 0 0 (kb1 Ua12)
          (h4c2c_f1ZEqOn_trans p2 p3)) p4)
    have hL3 : f1ZEqOn D3_t
        (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (kb1 Ua12) (kb1 (phiM Ua23)))
          (f1ZProd 0 0 Ub12 (phiT Ub23))) Ct123)
        (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 (kb1 Ua12) (kb1 (phiM Ua23))) (kb1 Cm123)) Ub13) := by
      have q1 := h4c2c_f1ZProd0_assoc hF1 hA3 hUb12_Ub23 hCt
      have q2 := h4c2c_f1ZProd_congr_right hD3to 0 0 (f1ZProd 0 0 (kb1 Ua12) (kb1 (phiM Ua23))) hAssoc_b
      have q3 := h4c2c_f1ZEqOn_symm (h4c2c_f1ZProd0_assoc hF1 hA3 hkb1_Cm hUb13.1)
      exact h4c2c_f1ZEqOn_trans q1 (h4c2c_f1ZEqOn_trans q2 q3)
    have hL4 : f1ZEqOn D3_t
        (f1ZProd 0 0 (f1ZProd 0 0 (kb1 Ua12) (kb1 (phiM Ua23))) (kb1 Cm123))
        (f1ZProd 0 0 (kb1 (ka1 Cs123)) (kb1 Ua13)) := by
      have r1 := h4c2c_f1ZProd_congr_left hD3to 0 0
        (h4c2c_f1ZEqOn_symm (hkb1_3.2.2.2.2.2.1 0 0 Ua12 (phiM Ua23) hUa12_3 hphiM_Ua23_3))
        (kb1 Cm123)
      have r2 := h4c2c_f1ZEqOn_symm (hkb1_3.2.2.2.2.2.1 0 0 (f1ZProd 0 0 Ua12 (phiM Ua23)) Cm123
        (h4c2c_f1ZProd0_analytic hF1 hUa12_3 hphiM_Ua23_3) hCm)
      have r3 := hkb1_3.1 _ _ hAssoc_a
      have r4 := hkb1_3.2.2.2.2.2.1 0 0 (ka1 Cs123) Ua13 hka1_Cs hUa13.1
      exact h4c2c_f1ZEqOn_trans r1 (h4c2c_f1ZEqOn_trans r2 (h4c2c_f1ZEqOn_trans r3 r4))
    have hL5 := h4c2c_f1ZProd0_assoc hF1 hkc1_Cs hkb1_Ua13_3 hUb13.1
    exact h4c2c_f1ZEqOn_trans hL1
      (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_left hD3to 0 0 hL2 Ct123)
        (h4c2c_f1ZEqOn_trans hL3
          (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_left hD3to 0 0 hL4 Ub13) hL5)))

private lemma h4c2c_clause3b (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (U_s U_m U_t U_m2 U_t2 D_ov_m D_ov_t : Set F1PhasePt)
    (Φ_a Φ_b Φ_b2 φ_m φ_t : F1PhasePt → F1PhasePt)
    (ka1 ka1' kb1 kb1' kb2 phiM phiT : F1ZSym → F1ZSym)
    (Ua12 Ua12' Ub12 Ub12' P1 P2 Q1 Q2 : F1ZSym)
    (hUso : IsOpen U_s) (hUsc : f1IsConic U_s) (hUmo : IsOpen U_m) (hUmc : f1IsConic U_m)
    (hUto : IsOpen U_t) (hUtc : f1IsConic U_t)
    (hUm2o : IsOpen U_m2) (hUm2c : f1IsConic U_m2) (hUt2o : IsOpen U_t2) (hUt2c : f1IsConic U_t2)
    (hDovmo : IsOpen D_ov_m) (hDovmc : f1IsConic D_ov_m) (hDovm_sub : D_ov_m ⊆ U_m)
    (hDovto : IsOpen D_ov_t) (hDovtc : f1IsConic D_ov_t) (hDovt_sub : D_ov_t ⊆ U_t)
    (hMap_a : Set.MapsTo Φ_a U_m U_s) (hMap_b : Set.MapsTo Φ_b U_t U_m)
    (hMap_b2 : Set.MapsTo Φ_b2 U_t2 U_m2)
    (hMap_pm : Set.MapsTo φ_m D_ov_m U_m2) (hMap_pt : Set.MapsTo φ_t D_ov_t U_t2)
    (hMap_b_ov : Set.MapsTo Φ_b D_ov_t D_ov_m)
    (hka1 : f1IsSheafLocalOpMap U_s U_m ka1 Φ_a) (hka1' : f1IsSheafLocalOpMap U_s U_m ka1' Φ_a)
    (hkb1 : f1IsSheafLocalOpMap U_m U_t kb1 Φ_b) (_hkb1' : f1IsSheafLocalOpMap U_m U_t kb1' Φ_b)
    (hkb2 : f1IsSheafLocalOpMap U_m2 U_t2 kb2 Φ_b2)
    (hphiM : f1IsSheafLocalOpMap U_m2 D_ov_m phiM φ_m)
    (hphiT : f1IsSheafLocalOpMap U_t2 D_ov_t phiT φ_t)
    (hP1 : g5IsNormalizedUnitary U_m P1) (hP2 : g5IsNormalizedUnitary U_m2 P2)
    (hQ1 : g5IsNormalizedUnitary U_t Q1) (hQ2 : g5IsNormalizedUnitary U_t2 Q2)
    (hUa12 : g5IsNormalizedUnitary D_ov_m Ua12) (hUa12' : g5IsNormalizedUnitary D_ov_m Ua12')
    (hUb12 : g5IsNormalizedUnitary D_ov_t Ub12) (hUb12' : g5IsNormalizedUnitary D_ov_t Ub12')
    (hConj_a : ∀ V_s V_m, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s →
      IsOpen V_m → f1IsConic V_m → V_m ⊆ U_m → Set.MapsTo Φ_a V_m V_s →
      ∀ m A, f1ZIsAnalytic m V_s A → f1ZEqOn V_m (ka1' A) (g5Ad P1 m (ka1 A)))
    (hConj_b : ∀ V_m V_t, IsOpen V_m → f1IsConic V_m → V_m ⊆ U_m →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ U_t → Set.MapsTo Φ_b V_t V_m →
      ∀ m B, f1ZIsAnalytic m V_m B → f1ZEqOn V_t (kb1' B) (g5Ad Q1 m (kb1 B)))
    (hDesc_b : ∀ m B, f1ZIsAnalytic m U_m2 B → f1ZEqOn D_ov_t (kb1 (phiM B)) (g5Ad Ub12 m (phiT (kb2 B))))
    (hOv_a : f1ZEqOn D_ov_m (f1ZProd 0 0 Ua12' (phiM P2)) (f1ZProd 0 0 P1 Ua12))
    (hOv_b : f1ZEqOn D_ov_t (f1ZProd 0 0 Ub12' (phiT Q2)) (f1ZProd 0 0 Q1 Ub12)) :
    let R1 := f1ZProd 0 0 Q1 (kb1 P1)
    let R2 := f1ZProd 0 0 Q2 (kb2 P2)
    let Uc12 := f1ZProd 0 0 (kb1 Ua12) Ub12
    let Uc12' := f1ZProd 0 0 (kb1' Ua12') Ub12'
    g5IsNormalizedUnitary U_t R1 ∧
    (∀ m A, f1ZIsAnalytic m U_s A → f1ZEqOn U_t (kb1' (ka1' A)) (g5Ad R1 m (kb1 (ka1 A)))) ∧
    f1ZEqOn D_ov_t (f1ZProd 0 0 Uc12' (phiT R2)) (f1ZProd 0 0 R1 Uc12) := by
  dsimp only
  have hka1_all := hka1 U_s U_m hUso hUsc Subset.rfl hUmo hUmc Subset.rfl hMap_a
  have hka1'_all := hka1' U_s U_m hUso hUsc Subset.rfl hUmo hUmc Subset.rfl hMap_a
  have hkb1_all := hkb1 U_m U_t hUmo hUmc Subset.rfl hUto hUtc Subset.rfl hMap_b
  have hkb1_ov := hkb1 D_ov_m D_ov_t hDovmo hDovmc hDovm_sub hDovto hDovtc hDovt_sub hMap_b_ov
  have hkb2_all := hkb2 U_m2 U_t2 hUm2o hUm2c Subset.rfl hUt2o hUt2c Subset.rfl hMap_b2
  have hphiM_all := hphiM U_m2 D_ov_m hUm2o hUm2c Subset.rfl hDovmo hDovmc Subset.rfl hMap_pm
  have hphiT_all := hphiT U_t2 D_ov_t hUt2o hUt2c Subset.rfl hDovto hDovtc Subset.rfl hMap_pt
  have hkb1_P1 : g5IsNormalizedUnitary U_t (kb1 P1) := h4c2c_unitary_map hF1 hkb1_all hMap_b hP1
  have hR1 : g5IsNormalizedUnitary U_t (f1ZProd 0 0 Q1 (kb1 P1)) :=
    h4c2c_unitary_mul hF1 hQ1 hkb1_P1
  refine ⟨hR1, ?_, ?_⟩
  · intro m A hA
    have hka1A : f1ZIsAnalytic m U_m (ka1 A) := (hka1_all.2.2.2.2.1 m A hA).1
    have hka1'A : f1ZIsAnalytic m U_m (ka1' A) := (hka1'_all.2.2.2.2.1 m A hA).1
    have h1 := hConj_b U_m U_t hUmo hUmc Subset.rfl hUto hUtc Subset.rfl hMap_b m (ka1' A) hka1'A
    have h2 := h4c2c_g5Ad_congr_right hUto hUtc Q1 m
      (hkb1_all.1 _ _ (hConj_a U_s U_m hUso hUsc Subset.rfl hUmo hUmc Subset.rfl hMap_a m A hA))
    have h3 := h4c2c_g5Ad_congr_right hUto hUtc Q1 m
      (h4c2c_g5Ad_map hF1 hkb1_all hP1.1 hka1A)
    have h4 := h4c2c_g5Ad_comp hF1 hQ1.1 hkb1_P1.1 (hkb1_all.2.2.2.2.1 m _ hka1A).1
    exact h4c2c_f1ZEqOn_trans h1 (h4c2c_f1ZEqOn_trans h2 (h4c2c_f1ZEqOn_trans h3 h4))
  · have hQ1_ov : g5IsNormalizedUnitary D_ov_t Q1 :=
      h4c2c_g5IsNormalizedUnitary_mono hDovto hDovtc hDovt_sub hQ1
    have hkb1_P1_ov : f1ZIsAnalytic 0 D_ov_t (kb1 P1) :=
      h4c2c_f1ZIsAnalytic_mono hDovto hDovtc hDovt_sub hkb1_P1.1
    have hkb1_Ua12 : f1ZIsAnalytic 0 D_ov_t (kb1 Ua12) := (hkb1_ov.2.2.2.2.1 0 _ hUa12.1).1
    have hkb1_Ua12' : f1ZIsAnalytic 0 D_ov_t (kb1 Ua12') := (hkb1_ov.2.2.2.2.1 0 _ hUa12'.1).1
    have hkb2_P2 : f1ZIsAnalytic 0 U_t2 (kb2 P2) := (hkb2_all.2.2.2.2.1 0 _ hP2.1).1
    have hphiM_P2 : f1ZIsAnalytic 0 D_ov_m (phiM P2) := (hphiM_all.2.2.2.2.1 0 _ hP2.1).1
    have hkb1_phiM_P2 : f1ZIsAnalytic 0 D_ov_t (kb1 (phiM P2)) := (hkb1_ov.2.2.2.2.1 0 _ hphiM_P2).1
    have hphiT_Q2 : f1ZIsAnalytic 0 D_ov_t (phiT Q2) := (hphiT_all.2.2.2.2.1 0 _ hQ2.1).1
    have hphiT_kb2_P2 : f1ZIsAnalytic 0 D_ov_t (phiT (kb2 P2)) := (hphiT_all.2.2.2.2.1 0 _ hkb2_P2).1
    have hkb1'_Ua12' : f1ZEqOn D_ov_t (kb1' Ua12') (g5Ad Q1 0 (kb1 Ua12')) :=
      hConj_b D_ov_m D_ov_t hDovmo hDovmc hDovm_sub hDovto hDovtc hDovt_sub hMap_b_ov 0 Ua12' hUa12'.1
    have hphiT_R2 : f1ZEqOn D_ov_t (phiT (f1ZProd 0 0 Q2 (kb2 P2)))
        (f1ZProd 0 0 (phiT Q2) (phiT (kb2 P2))) :=
      hphiT_all.2.2.2.2.2.1 0 0 Q2 (kb2 P2) hQ2.1 hkb2_P2
    have hStep1 := h4c2c_f1ZProd_congr hDovto 0 0
      (h4c2c_f1ZProd_congr_left hDovto 0 0 hkb1'_Ua12' Ub12') hphiT_R2
    have hAdQ_ana : f1ZIsAnalytic 0 D_ov_t (g5Ad Q1 0 (kb1 Ua12')) :=
      h4c2c_f1ZProd0_analytic hF1 (h4c2c_f1ZProd0_analytic hF1 hQ1_ov.1 hkb1_Ua12')
        (h4c2c_f1ZAdjoint_analytic hF1 hQ1_ov.1)
    have hQ2P2 := h4c2c_f1ZProd0_analytic hF1 hphiT_Q2 hphiT_kb2_P2
    have hUb12P2_ana := h4c2c_f1ZProd0_analytic hF1 hUb12.1 hphiT_kb2_P2
    have hStep2 : f1ZEqOn D_ov_t
        (f1ZProd 0 0 (f1ZProd 0 0 (g5Ad Q1 0 (kb1 Ua12')) Ub12')
          (f1ZProd 0 0 (phiT Q2) (phiT (kb2 P2))))
        (f1ZProd 0 0 (f1ZProd 0 0 Q1 (kb1 Ua12')) (f1ZProd 0 0 Ub12 (phiT (kb2 P2)))) := by
      have p1 := h4c2c_f1ZProd0_assoc hF1 hAdQ_ana hUb12'.1 hQ2P2
      have p2 : f1ZEqOn D_ov_t
          (f1ZProd 0 0 Ub12' (f1ZProd 0 0 (phiT Q2) (phiT (kb2 P2))))
          (f1ZProd 0 0 Q1 (f1ZProd 0 0 Ub12 (phiT (kb2 P2)))) :=
        h4c2c_f1ZEqOn_trans
          (h4c2c_f1ZEqOn_symm (h4c2c_f1ZProd0_assoc hF1 hUb12'.1 hphiT_Q2 hphiT_kb2_P2))
          (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_left hDovto 0 0 hOv_b (phiT (kb2 P2)))
            (h4c2c_f1ZProd0_assoc hF1 hQ1_ov.1 hUb12.1 hphiT_kb2_P2))
      have p3 : f1ZEqOn D_ov_t
          (f1ZProd 0 0 (g5Ad Q1 0 (kb1 Ua12')) (f1ZProd 0 0 Q1 (f1ZProd 0 0 Ub12 (phiT (kb2 P2)))))
          (f1ZProd 0 0 (f1ZProd 0 0 Q1 (kb1 Ua12')) (f1ZProd 0 0 Ub12 (phiT (kb2 P2)))) :=
        h4c2c_f1ZEqOn_trans
          (h4c2c_f1ZEqOn_symm (h4c2c_f1ZProd0_assoc hF1 hAdQ_ana hQ1_ov.1 hUb12P2_ana))
          (h4c2c_f1ZProd_congr_left hDovto 0 0 (h4c2c_g5Ad_mul_right hF1 hQ1_ov hkb1_Ua12')
            (f1ZProd 0 0 Ub12 (phiT (kb2 P2))))
      exact h4c2c_f1ZEqOn_trans p1
        (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_right hDovto 0 0 (g5Ad Q1 0 (kb1 Ua12')) p2) p3)
    have hUb12_P2 : f1ZEqOn D_ov_t (f1ZProd 0 0 Ub12 (phiT (kb2 P2)))
        (f1ZProd 0 0 (kb1 (phiM P2)) Ub12) := by
      have h1 := h4c2c_g5Ad_mul_right hF1 hUb12 hphiT_kb2_P2
      have h2 := h4c2c_f1ZProd_congr_left hDovto 0 0 (hDesc_b 0 P2 hP2.1) Ub12
      exact h4c2c_f1ZEqOn_symm (h4c2c_f1ZEqOn_trans h2 h1)
    have hStep3 : f1ZEqOn D_ov_t
        (f1ZProd 0 0 (f1ZProd 0 0 Q1 (kb1 Ua12')) (f1ZProd 0 0 Ub12 (phiT (kb2 P2))))
        (f1ZProd 0 0 (f1ZProd 0 0 Q1 (kb1 P1)) (f1ZProd 0 0 (kb1 Ua12) Ub12)) := by
      have q1 := h4c2c_f1ZProd_congr_right hDovto 0 0 (f1ZProd 0 0 Q1 (kb1 Ua12')) hUb12_P2
      have q2 : f1ZEqOn D_ov_t
          (f1ZProd 0 0 (f1ZProd 0 0 Q1 (kb1 Ua12')) (f1ZProd 0 0 (kb1 (phiM P2)) Ub12))
          (f1ZProd 0 0 Q1 (f1ZProd 0 0 (f1ZProd 0 0 (kb1 Ua12') (kb1 (phiM P2))) Ub12)) := by
        have a1 := h4c2c_f1ZProd0_assoc hF1 hQ1_ov.1 hkb1_Ua12'
          (h4c2c_f1ZProd0_analytic hF1 hkb1_phiM_P2 hUb12.1)
        have a2 := h4c2c_f1ZEqOn_symm (h4c2c_f1ZProd0_assoc hF1 hkb1_Ua12' hkb1_phiM_P2 hUb12.1)
        exact h4c2c_f1ZEqOn_trans a1 (h4c2c_f1ZProd_congr_right hDovto 0 0 Q1 a2)
      have q3 : f1ZEqOn D_ov_t (f1ZProd 0 0 (kb1 Ua12') (kb1 (phiM P2)))
          (f1ZProd 0 0 (kb1 P1) (kb1 Ua12)) :=
        h4c2c_f1ZEqOn_trans
          (h4c2c_f1ZEqOn_symm (hkb1_ov.2.2.2.2.2.1 0 0 Ua12' (phiM P2) hUa12'.1 hphiM_P2))
          (h4c2c_f1ZEqOn_trans (hkb1_ov.1 _ _ hOv_a)
            (hkb1_ov.2.2.2.2.2.1 0 0 P1 Ua12
              (h4c2c_f1ZIsAnalytic_mono hDovmo hDovmc hDovm_sub hP1.1) hUa12.1))
      have q4 : f1ZEqOn D_ov_t
          (f1ZProd 0 0 Q1 (f1ZProd 0 0 (f1ZProd 0 0 (kb1 P1) (kb1 Ua12)) Ub12))
          (f1ZProd 0 0 (f1ZProd 0 0 Q1 (kb1 P1)) (f1ZProd 0 0 (kb1 Ua12) Ub12)) := by
        have b1 := h4c2c_f1ZProd0_assoc hF1 hkb1_P1_ov hkb1_Ua12 hUb12.1
        have b2 := h4c2c_f1ZEqOn_symm (h4c2c_f1ZProd0_assoc hF1 hQ1_ov.1 hkb1_P1_ov
          (h4c2c_f1ZProd0_analytic hF1 hkb1_Ua12 hUb12.1))
        exact h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_right hDovto 0 0 Q1 b1) b2
      exact h4c2c_f1ZEqOn_trans q1
        (h4c2c_f1ZEqOn_trans q2
          (h4c2c_f1ZEqOn_trans (h4c2c_f1ZProd_congr_right hDovto 0 0 Q1
            (h4c2c_f1ZProd_congr_left hDovto 0 0 q3 Ub12)) q4))
    exact h4c2c_f1ZEqOn_trans hStep1 (h4c2c_f1ZEqOn_trans hStep2 hStep3)

private lemma h4c2c_clause3c {ι₁ ι₂ ι₃ : Type}
    (O1 : IndependentOperatorTuple ι₁) (O2 : IndependentOperatorTuple ι₂)
    (O3 : IndependentOperatorTuple ι₃) (x1 x2 x3 : MPt)
    (i1 i2 : ι₁) (j1 j2 : ι₂) (l1 l2 : ι₃)
    (U_s U_m U_t : Set F1PhasePt) (W_s1 W_s2 W_m1 W_m2 W_t1 : Set ((ℂ × ℂ) × ℂ))
    (ka1 kb1 : F1ZSym → F1ZSym)
    (Fa1 Fa2 Fa1' Fb1 Fb2 Fb1' : OpModSec → OpModSec)
    (Ua12 Ub12 P1 Q1 : F1ZSym)
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 x2)
    (hMod3 : OpIsLocallyStandardModuleAtV2 O3 x3)
    (hLm : OpModDomLiftsInto O2 x2 j1 U_m W_m1)
    (hLt : OpModDomLiftsInto O3 x3 l1 U_t W_t1)
    (hUa12 : f1ZIsAnalytic 0 U_m Ua12) (hUb12 : f1ZIsAnalytic 0 U_t Ub12)
    (hP1 : f1ZIsAnalytic 0 U_m P1) (hQ1 : f1ZIsAnalytic 0 U_t Q1)
    (hka1_a : ∀ m A, f1ZIsAnalytic m U_s A → f1ZIsAnalytic m U_m (ka1 A))
    (hkb1_a : ∀ m A, f1ZIsAnalytic m U_m A → f1ZIsAnalytic m U_t (kb1 A))
    (hSemi_a : h4IsOpModSemiOn U_s W_s1 W_m1 (O1.modAct x1 i1) (O2.modAct x2 j1) ka1 Fa1)
    (hSemi_b : h4IsOpModSemiOn U_m W_m1 W_t1 (O2.modAct x2 j1) (O3.modAct x3 l1) kb1 Fb1)
    (hFb1'_congr : ∀ d m1 m2, opModIsAnalytic d W_m1 m1 → opModIsAnalytic d W_m1 m2 →
      opModEqOn W_m1 m1 m2 → opModEqOn W_t1 (Fb1' m1) (Fb1' m2))
    (hOv_a : ∀ d v, opModIsAnalytic d W_s2 v →
      opModIsAnalytic d W_s1 (O1.tauMod x1 i1 i2 v) ∧
      opModIsAnalytic d W_m2 (Fa2 v) ∧
      opModIsAnalytic d W_m1 (O2.tauMod x2 j1 j2 (Fa2 v)) ∧
      opModEqOn W_m1 (Fa1 (O1.tauMod x1 i1 i2 v))
        (O2.modAct x2 j1 Ua12 (O2.tauMod x2 j1 j2 (Fa2 v))))
    (hOv_b : ∀ d w, opModIsAnalytic d W_m2 w →
      opModIsAnalytic d W_t1 (O3.tauMod x3 l1 l2 (Fb2 w)) ∧
      opModEqOn W_t1 (Fb1 (O2.tauMod x2 j1 j2 w))
        (O3.modAct x3 l1 Ub12 (O3.tauMod x3 l1 l2 (Fb2 w))))
    (hEq_a : ∀ d v, opModIsAnalytic d W_s1 v →
      opModIsAnalytic d W_m1 (Fa1' v) ∧
      opModEqOn W_m1 (Fa1' v) (O2.modAct x2 j1 P1 (Fa1 v)))
    (hEq_b : ∀ d w, opModIsAnalytic d W_m1 w →
      opModEqOn W_t1 (Fb1' w) (O3.modAct x3 l1 Q1 (Fb1 w))) :
    let Uc12 := f1ZProd 0 0 (kb1 Ua12) Ub12
    let R1 := f1ZProd 0 0 Q1 (kb1 P1)
    h4IsOpModSemiOn U_s W_s1 W_t1 (O1.modAct x1 i1) (O3.modAct x3 l1) (kb1 ∘ ka1) (Fb1 ∘ Fa1) ∧
    (∀ d v, opModIsAnalytic d W_s2 v →
      opModEqOn W_t1 (Fb1 (Fa1 (O1.tauMod x1 i1 i2 v)))
        (O3.modAct x3 l1 Uc12 (O3.tauMod x3 l1 l2 (Fb2 (Fa2 v))))) ∧
    (∀ d v, opModIsAnalytic d W_s1 v →
      opModEqOn W_t1 (Fb1' (Fa1' v)) (O3.modAct x3 l1 R1 (Fb1 (Fa1 v)))) := by
  dsimp only
  rcases hMod2 with ⟨_, _, _, _, _, hMod2_an, _⟩
  rcases hMod3 with ⟨_, _, _, _, hMod3_congr, hMod3_an, _, hMod3_mul, _⟩
  refine ⟨⟨fun d m1 m2 hm1 hm2 heq =>
      hSemi_b.1 d _ _ (hSemi_a.2.2.2.1 d m1 hm1) (hSemi_a.2.2.2.1 d m2 hm2) (hSemi_a.1 d m1 m2 hm1 hm2 heq),
    fun d m1 m2 hm1 hm2 =>
      h4c2c_opModEqOn_trans
        (hSemi_b.1 d _ _ (hSemi_a.2.2.2.1 d _ (h4c2c_opModIsAnalytic_add hm1 hm2))
          (h4c2c_opModIsAnalytic_add (hSemi_a.2.2.2.1 d m1 hm1) (hSemi_a.2.2.2.1 d m2 hm2))
          (hSemi_a.2.1 d m1 m2 hm1 hm2))
        (hSemi_b.2.1 d _ _ (hSemi_a.2.2.2.1 d m1 hm1) (hSemi_a.2.2.2.1 d m2 hm2)),
    fun d c v hv =>
      h4c2c_opModEqOn_trans
        (hSemi_b.1 d _ _ (hSemi_a.2.2.2.1 d _ (h4c2c_opModIsAnalytic_smul c hv))
          (h4c2c_opModIsAnalytic_smul c (hSemi_a.2.2.2.1 d v hv))
          (hSemi_a.2.2.1 d c v hv))
        (hSemi_b.2.2.1 d c _ (hSemi_a.2.2.2.1 d v hv)),
    fun d v hv => hSemi_b.2.2.2.1 d _ (hSemi_a.2.2.2.1 d v hv),
    fun m d P v hP hv => by
      have hkaP := hka1_a m P hP
      have hFav := hSemi_a.2.2.2.1 d v hv
      have hAct2 := hMod2_an j1 U_m W_m1 m d (ka1 P) (Fa1 v) hLm hkaP hFav
      have h1 := h4c2c_opModIsAnalytic_congr hAct2 (h4c2c_opModEqOn_symm (hSemi_a.2.2.2.2 m d P v hP hv))
      exact h4c2c_opModEqOn_trans (hSemi_b.1 (m + d) _ _ h1 hAct2 (hSemi_a.2.2.2.2 m d P v hP hv))
        (hSemi_b.2.2.2.2 m d (ka1 P) (Fa1 v) hkaP hFav)⟩, ?_, ?_⟩
  · intro d v hv
    obtain ⟨hTau1, hFa2, hTau2, hOv1⟩ := hOv_a d v hv
    obtain ⟨hTau3, hOv2⟩ := hOv_b d (Fa2 v) hFa2
    have hAct2 : opModIsAnalytic d W_m1 (O2.modAct x2 j1 Ua12 (O2.tauMod x2 j1 j2 (Fa2 v))) := by
      simpa using hMod2_an j1 U_m W_m1 0 d Ua12 _ hLm hUa12 hTau2
    have hAct3 : opModIsAnalytic d W_t1 (O3.modAct x3 l1 Ub12 (O3.tauMod x3 l1 l2 (Fb2 (Fa2 v)))) := by
      simpa using hMod3_an l1 U_t W_t1 0 d Ub12 _ hLt hUb12 hTau3
    have h1 := hSemi_b.1 d _ _ (hSemi_a.2.2.2.1 d _ hTau1) hAct2 hOv1
    have h2 := hSemi_b.2.2.2.2 0 d Ua12 (O2.tauMod x2 j1 j2 (Fa2 v)) hUa12 hTau2
    have h3 := hMod3_congr l1 U_t W_t1 0 d (kb1 Ua12) (kb1 Ua12) _ _ hLt
      (hkb1_a 0 Ua12 hUa12) (hkb1_a 0 Ua12 hUa12)
      (hSemi_b.2.2.2.1 d _ hTau2) hAct3 (h4c2c_f1ZEqOn_refl (kb1 Ua12)) hOv2
    have h4 := h4c2c_opModEqOn_symm
      (hMod3_mul l1 U_t W_t1 0 0 d (kb1 Ua12) Ub12 (O3.tauMod x3 l1 l2 (Fb2 (Fa2 v)))
        hLt (hkb1_a 0 Ua12 hUa12) hUb12 hTau3)
    exact h4c2c_opModEqOn_trans h1 (h4c2c_opModEqOn_trans h2 (h4c2c_opModEqOn_trans h3 h4))
  · intro d v hv
    obtain ⟨hFa1'v, hEqa⟩ := hEq_a d v hv
    have hFav := hSemi_a.2.2.2.1 d v hv
    have hAct2 : opModIsAnalytic d W_m1 (O2.modAct x2 j1 P1 (Fa1 v)) := by
      simpa using hMod2_an j1 U_m W_m1 0 d P1 _ hLm hP1 hFav
    have hAct3 : opModIsAnalytic d W_t1 (O3.modAct x3 l1 (kb1 P1) (Fb1 (Fa1 v))) := by
      simpa using hMod3_an l1 U_t W_t1 0 d (kb1 P1) _ hLt (hkb1_a 0 P1 hP1) (hSemi_b.2.2.2.1 d _ hFav)
    have h1 := hFb1'_congr d _ _ hFa1'v hAct2 hEqa
    have h2 := hEq_b d _ hAct2
    have h3 := hMod3_congr l1 U_t W_t1 0 d Q1 Q1 _ _ hLt hQ1 hQ1
      (hSemi_b.2.2.2.1 d _ hAct2) hAct3 (h4c2c_f1ZEqOn_refl Q1)
      (hSemi_b.2.2.2.2 0 d P1 (Fa1 v) hP1 hFav)
    have h4 := h4c2c_opModEqOn_symm
      (hMod3_mul l1 U_t W_t1 0 0 d Q1 (kb1 P1) (Fb1 (Fa1 v))
        hLt hQ1 (hkb1_a 0 P1 hP1) (hSemi_b.2.2.2.1 d _ hFav))
    exact h4c2c_opModEqOn_trans h1 (h4c2c_opModEqOn_trans h2 (h4c2c_opModEqOn_trans h3 h4))

private lemma h4c2c_clause3d (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {ι₂ : Type} (O2 : IndependentOperatorTuple ι₂) (x2 : MPt) (jA jB : ι₂)
    (U_s U_A U_B : Set F1PhasePt) (W_s W_A W_B : Set ((ℂ × ℂ) × ℂ))
    (Φ_t : F1PhasePt → F1PhasePt)
    (kA kA' kB kB' phiT : F1ZSym → F1ZSym)
    (FA FA' FB FB' : OpModSec → OpModSec)
    (X Y P' : F1ZSym)
    (_hUso : IsOpen U_s) (_hUsc : f1IsConic U_s)
    (hUAo : IsOpen U_A) (hUAc : f1IsConic U_A)
    (hUBo : IsOpen U_B) (hUBc : f1IsConic U_B)
    (hMap_t : Set.MapsTo Φ_t U_B U_A)
    (hphiT : f1IsSheafLocalOpMap U_A U_B phiT Φ_t)
    (hX : g5IsNormalizedUnitary U_A X) (hY : g5IsNormalizedUnitary U_B Y)
    (hP' : g5IsNormalizedUnitary U_B P')
    (hk : ∀ m A, f1ZIsAnalytic m U_s A → f1ZIsAnalytic m U_A (kA A) ∧ f1ZIsAnalytic m U_B (kB A) ∧
      f1ZEqOn U_A (kA' A) (g5Ad X m (kA A)) ∧
      f1ZEqOn U_B (kB' A) (g5Ad Y m (kB A)) ∧
      f1ZEqOn U_B (kB' A) (g5Ad P' m (phiT (kA' A))))
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 x2)
    (hLA : OpModDomLiftsInto O2 x2 jA U_A W_A)
    (hLB : OpModDomLiftsInto O2 x2 jB U_B W_B)
    (hOv : OpModOvPair O2 x2 jB jA W_A W_B)
    (hUB_OOp : U_B ⊆ O2.OOp jB jA)
    (hMap_symp : Set.MapsTo (f1ContactSymplect (O2.phiY jB jA) (O2.cY jB jA)) U_B U_A)
    (hphiT_eq : ∀ m Q, f1ZIsAnalytic m U_A Q → f1ZEqOn U_B (phiT Q) (O2.phiOp jB jA Q))
    (hF : ∀ d v, opModIsAnalytic d W_s v →
      opModIsAnalytic d W_A (FA v) ∧ opModIsAnalytic d W_A (FA' v) ∧ opModIsAnalytic d W_B (FB v) ∧
      opModEqOn W_A (FA' v) (O2.modAct x2 jA X (FA v)) ∧
      opModEqOn W_B (FB' v) (O2.modAct x2 jB Y (FB v)) ∧
      opModEqOn W_B (FB' v) (O2.modAct x2 jB P' (O2.tauMod x2 jB jA (FA' v)))) :
    let P := f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 Y) P') (phiT X)
    g5IsNormalizedUnitary U_B P ∧
    (∀ m A, f1ZIsAnalytic m U_s A → f1ZEqOn U_B (kB A) (g5Ad P m (phiT (kA A)))) ∧
    (∀ d v, opModIsAnalytic d W_s v →
      opModEqOn W_B (FB v) (O2.modAct x2 jB P (O2.tauMod x2 jB jA (FA v)))) := by
  dsimp only
  rcases hMod2 with ⟨_, _, _, _, hMod2_congr, hMod2_an, hMod2_one, hMod2_mul,
    _, _, _, _, _, _, hMod2_tau, _, hMod2_tauSemi, _⟩
  have hphiT_all := hphiT U_A U_B hUAo hUAc Subset.rfl hUBo hUBc Subset.rfl hMap_t
  have hphiT_X : g5IsNormalizedUnitary U_B (phiT X) := h4c2c_unitary_map hF1 hphiT_all hMap_t hX
  have hYs : g5IsNormalizedUnitary U_B (f1ZAdjoint 0 Y) := h4c2c_unitary_adj hF1 hY
  have hYsP' : g5IsNormalizedUnitary U_B (f1ZProd 0 0 (f1ZAdjoint 0 Y) P') :=
    h4c2c_unitary_mul hF1 hYs hP'
  have hP : g5IsNormalizedUnitary U_B (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 Y) P') (phiT X)) :=
    h4c2c_unitary_mul hF1 hYsP' hphiT_X
  refine ⟨hP, ?_, ?_⟩
  · intro m A hA
    obtain ⟨hkA, hkB, hkA', hkB_Y, hkB_P'⟩ := hk m A hA
    have hphiT_kA : f1ZIsAnalytic m U_B (phiT (kA A)) := (hphiT_all.2.2.2.2.1 m _ hkA).1
    have h1 : f1ZEqOn U_B (g5Ad Y m (kB A)) (g5Ad P' m (g5Ad (phiT X) m (phiT (kA A)))) :=
      h4c2c_f1ZEqOn_trans (h4c2c_f1ZEqOn_symm hkB_Y)
        (h4c2c_f1ZEqOn_trans hkB_P'
          (h4c2c_g5Ad_congr_right hUBo hUBc P' m
            (h4c2c_f1ZEqOn_trans (hphiT_all.1 _ _ hkA')
              (h4c2c_g5Ad_map hF1 hphiT_all hX.1 hkA))))
    have h2 : f1ZEqOn U_B (kB A) (g5Ad (f1ZAdjoint 0 Y) m (g5Ad Y m (kB A))) :=
      h4c2c_f1ZEqOn_symm (h4c2c_g5Ad_cancel_left hF1 hY hkB)
    have h3 : f1ZEqOn U_B (g5Ad (f1ZAdjoint 0 Y) m (g5Ad P' m (g5Ad (phiT X) m (phiT (kA A)))))
        (g5Ad (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 Y) P') (phiT X)) m (phiT (kA A))) := by
      have hAdX_a : f1ZIsAnalytic m U_B (g5Ad (phiT X) m (phiT (kA A))) := by
        unfold g5Ad
        simpa [zero_add, add_zero] using h4c2c_f1ZProd_analytic hF1
          (by simpa [zero_add] using h4c2c_f1ZProd_analytic hF1 hphiT_X.1 hphiT_kA)
          (h4c2c_f1ZAdjoint_analytic hF1 hphiT_X.1)
      exact h4c2c_f1ZEqOn_trans (h4c2c_g5Ad_comp hF1 hYs.1 hP'.1 hAdX_a)
        (h4c2c_g5Ad_comp hF1 hYsP'.1 hphiT_X.1 hphiT_kA)
    exact h4c2c_f1ZEqOn_trans h2
      (h4c2c_f1ZEqOn_trans (h4c2c_g5Ad_congr_right hUBo hUBc (f1ZAdjoint 0 Y) m h1) h3)
  · intro d v hv
    obtain ⟨hFA, hFA', hFB, hEqA, hEqB_Y, hEqB_P'⟩ := hF d v hv
    have hActX : opModIsAnalytic d W_A (O2.modAct x2 jA X (FA v)) := by
      simpa using hMod2_an jA U_A W_A 0 d X (FA v) hLA hX.1 hFA
    have hTauFA : opModIsAnalytic d W_B (O2.tauMod x2 jB jA (FA v)) :=
      (hMod2_tau jB jA W_A W_B hOv).2.2.2 d _ hFA
    have hTauFA' : opModIsAnalytic d W_B (O2.tauMod x2 jB jA (FA' v)) :=
      (hMod2_tau jB jA W_A W_B hOv).2.2.2 d _ hFA'
    have hActPhiX : opModIsAnalytic d W_B (O2.modAct x2 jB (phiT X) (O2.tauMod x2 jB jA (FA v))) := by
      simpa using hMod2_an jB U_B W_B 0 d (phiT X) _ hLB hphiT_X.1 hTauFA
    have hO2PhiX_an : f1ZIsAnalytic 0 U_B (O2.phiOp jB jA X) :=
      h4c2c_f1ZIsAnalytic_congr hphiT_X.1 (hphiT_eq 0 X hX.1)
    have hTau_eq : opModEqOn W_B (O2.tauMod x2 jB jA (FA' v))
        (O2.modAct x2 jB (phiT X) (O2.tauMod x2 jB jA (FA v))) := by
      have s1 := (hMod2_tau jB jA W_A W_B hOv).1 d _ _ hFA' hActX hEqA
      have s2 := hMod2_tauSemi jB jA U_A U_B W_A W_B hOv hLA hLB hUB_OOp
        hMap_symp 0 d X (FA v) hX.1 hFA
      have s3 := hMod2_congr jB U_B W_B 0 d (O2.phiOp jB jA X) (phiT X) _ _ hLB
        hO2PhiX_an hphiT_X.1 hTauFA hTauFA
        (h4c2c_f1ZEqOn_symm (hphiT_eq 0 X hX.1)) (h4c2c_opModEqOn_refl _)
      exact h4c2c_opModEqOn_trans s1 (h4c2c_opModEqOn_trans s2 s3)
    have hYFB : opModEqOn W_B (O2.modAct x2 jB Y (FB v))
        (O2.modAct x2 jB P' (O2.modAct x2 jB (phiT X) (O2.tauMod x2 jB jA (FA v)))) :=
      h4c2c_opModEqOn_trans (h4c2c_opModEqOn_symm hEqB_Y)
        (h4c2c_opModEqOn_trans hEqB_P'
          (hMod2_congr jB U_B W_B 0 d P' P' _ _ hLB hP'.1 hP'.1 hTauFA' hActPhiX
            (h4c2c_f1ZEqOn_refl P') hTau_eq))
    have hActYFB : opModIsAnalytic d W_B (O2.modAct x2 jB Y (FB v)) := by
      simpa using hMod2_an jB U_B W_B 0 d Y (FB v) hLB hY.1 hFB
    have hActP'Phi : opModIsAnalytic d W_B
        (O2.modAct x2 jB P' (O2.modAct x2 jB (phiT X) (O2.tauMod x2 jB jA (FA v)))) := by
      simpa using hMod2_an jB U_B W_B 0 d P' _ hLB hP'.1 hActPhiX
    have hLeft : opModEqOn W_B (FB v) (O2.modAct x2 jB (f1ZAdjoint 0 Y) (O2.modAct x2 jB Y (FB v))) :=
      h4c2c_opModEqOn_trans
        (h4c2c_opModEqOn_symm (hMod2_one jB U_B W_B d (FB v) hLB hFB))
        (h4c2c_opModEqOn_trans
          (hMod2_congr jB U_B W_B 0 d f1ZOne (f1ZProd 0 0 (f1ZAdjoint 0 Y) Y) (FB v) (FB v) hLB
            (h4c2c_f1ZOne_analytic hUBo hUBc)
            (h4c2c_f1ZProd0_analytic hF1 hYs.1 hY.1)
            hFB hFB (h4c2c_f1ZEqOn_symm hY.2.2.1) (h4c2c_opModEqOn_refl (FB v)))
          (hMod2_mul jB U_B W_B 0 0 d (f1ZAdjoint 0 Y) Y (FB v) hLB hYs.1 hY.1 hFB))
    have hMid := hMod2_congr jB U_B W_B 0 d (f1ZAdjoint 0 Y) (f1ZAdjoint 0 Y) _ _ hLB
      hYs.1 hYs.1 hActYFB hActP'Phi (h4c2c_f1ZEqOn_refl (f1ZAdjoint 0 Y)) hYFB
    have hRight1 := h4c2c_opModEqOn_symm
      (hMod2_mul jB U_B W_B 0 0 d (f1ZAdjoint 0 Y) P'
        (O2.modAct x2 jB (phiT X) (O2.tauMod x2 jB jA (FA v))) hLB hYs.1 hP'.1 hActPhiX)
    have hRight2 := h4c2c_opModEqOn_symm
      (hMod2_mul jB U_B W_B 0 0 d (f1ZProd 0 0 (f1ZAdjoint 0 Y) P') (phiT X)
        (O2.tauMod x2 jB jA (FA v)) hLB hYsP'.1 hphiT_X.1 hTauFA)
    exact h4c2c_opModEqOn_trans hLeft
      (h4c2c_opModEqOn_trans hMid (h4c2c_opModEqOn_trans hRight1 hRight2))

theorem S_h_4c2c_op_composition_and_mixed_conjugation_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    T_h_4c2c_op_composition_and_mixed_conjugation_v1 :=
  ⟨h4c2c_clause3a hF1, h4c2c_clause3b hF1, @h4c2c_clause3c, @h4c2c_clause3d hF1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
