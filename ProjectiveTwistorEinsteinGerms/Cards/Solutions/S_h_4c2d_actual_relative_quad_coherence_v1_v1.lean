module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_relative_quad_coherence_v1

import Mathlib.Tactic.Positivity
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_1_microdiff_algebra_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Filter
open scoped Topology BigOperators Classical Nat
private lemma h4c1_f1ZOne_analytic {U : Set F1PhasePt} (hOU : IsOpen U) (hCU : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨fun d hd q _ => by
      dsimp only [f1ZOne, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)],
    hOU, hCU, fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
    · have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => (0 : ℂ) := by
        ext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
      rw [hEq]; exact ⟨analyticOnNhd_const, fun q _ c _ => by simp⟩
  · by_cases hr : r = 0
    · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · simp only [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, Int.zero_sub, neg_nonpos, Nat.cast_nonneg,
        ↓reduceIte, Int.sub_neg, Int.zero_add, Int.toNat_natCast, hr, norm_zero]
      positivity


private lemma h4c1_f1ToDrop_one : f1ToDrop 0 f1ZOne = f1DropOne := by
  ext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]


private lemma h4c1_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  have hDrop := (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) f1DropOne hP.2 hQ.2
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)).2.2.2
  refine ⟨fun d hd q _ => by dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)], ?_⟩
  have hEq : f1ToDrop (m + n) (f1ZProd m n P Q) = f1DropProd (f1ToDrop m P) (f1ToDrop n Q) := by
    ext r y p
    have hle : m + n - (r : ℤ) ≤ m + n := by omega
    simp [f1ToDrop, f1ZProd, f1OfDrop, hle]
  rw [hEq]; exact hDrop


private lemma h4c1_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  have hDrop := (hF1.2.2.1 U m 0 (f1ToDrop m P) f1DropOne hP.2
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)).1
  refine ⟨fun d hd q _ => by dsimp only [f1ZAdjoint, f1OfDrop]; rw [ite_eq_right (not_le.mpr hd)], ?_⟩
  have hEq : f1ToDrop m (f1ZAdjoint m P) = f1DropAdjoint (f1ToDrop m P) := by
    ext r y p
    have hle : m - (r : ℤ) ≤ m := by omega
    simp [f1ToDrop, f1ZAdjoint, f1OfDrop, hle]
  rw [hEq]; exact hDrop


private lemma h4c1_f1ZProd_assoc_unit (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P ∧
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P ∧
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have h1 := hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2
  have h1' := hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)
    (h4c1_f1ToDrop_one ▸ (h4c1_f1ZOne_analytic hP.2.1 hP.2.2.1).2)
  refine ⟨fun d q hq => ?_, fun d q hq => ?_, fun d q hq => ?_⟩
  · by_cases hd : d ≤ m
    · have hle : d ≤ 0 + m := by omega
      dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_left hle, h4c1_f1ToDrop_one]
      rw [h1'.1 _ q hq]; dsimp only [f1ToDrop]; congr 1; omega
    · push Not at hd
      have hgt : ¬ d ≤ 0 + m := by omega
      dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_right hgt]
      exact (hP.1 d hd q hq).symm
  · by_cases hd : d ≤ m
    · have hle : d ≤ m + 0 := by omega
      dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_left hle, h4c1_f1ToDrop_one]
      rw [h1'.2.1 _ q hq]; dsimp only [f1ToDrop]; congr 1; omega
    · push Not at hd
      have hgt : ¬ d ≤ m + 0 := by omega
      dsimp only [f1ZProd, f1OfDrop]; rw [ite_eq_right hgt]
      exact (hP.1 d hd q hq).symm
  · by_cases hd : d ≤ m + n + l
    · have hle1 : d ≤ m + n + l := hd
      have hle2 : d ≤ m + (n + l) := by omega
      have hToOf : ∀ (k : ℤ) (D : F1DropSym), f1ToDrop k (f1OfDrop k D) = D := fun k D => by
        ext r y p; have : k - (r : ℤ) ≤ k := by omega
        simp [f1ToDrop, f1OfDrop, this]
      dsimp only [f1ZProd, f1OfDrop]
      rw [ite_eq_left hle1, ite_eq_left hle2, hToOf, hToOf]
      have hk : (m + n + l - d).toNat = (m + (n + l) - d).toNat := by congr 1; omega
      rw [hk]; exact h1.2.2.1 _ q hq
    · have hgt1 : ¬ d ≤ m + n + l := hd
      have hgt2 : ¬ d ≤ m + (n + l) := by omega
      simp [f1ZProd, f1OfDrop, hgt1, hgt2]


private lemma h4c1_f1ZProd_congr {U : Set F1PhasePt} {m n : ℤ} {P1 P2 Q1 Q2 : F1ZSym}
    (hOU : IsOpen U) (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  have hIterY : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, f1IterY α f q = f1IterY α g q := by
    have hDY : ∀ (i : Fin 3) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
        ∀ q ∈ U, f1DY i f q = f1DY i g q := fun i f g hfg q hq => by
      dsimp only [f1DY]
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, hfg⟩)]
    have hIter : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
        ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q := by
      intro i k; induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih => intro f g hfg q hq; simp only [Function.iterate_succ_apply']; exact hDY i _ _ (ih f g hfg) q hq
    intro α f g hfg q hq
    exact hIter 2 (α 2) _ _ (hIter 1 (α 1) _ _ (hIter 0 (α 0) f g hfg)) q hq
  have hIterP : ∀ (α : Fin 3 → ℕ) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, f1IterP α f q = f1IterP α g q := by
    have hDP : ∀ (i : Fin 3) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
        ∀ q ∈ U, f1DP i f q = f1DP i g q := fun i f g hfg q hq => by
      dsimp only [f1DP]
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hOU.mem_nhds hq, hfg⟩)]
    have hIter : ∀ (i : Fin 3) (k : ℕ) (f g : F1PhasePt → ℂ), (∀ q ∈ U, f q = g q) →
        ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q := by
      intro i k; induction k with
      | zero => intro f g hfg q hq; exact hfg q hq
      | succ k ih => intro f g hfg q hq; simp only [Function.iterate_succ_apply']; exact hDP i _ _ (ih f g hfg) q hq
    intro α f g hfg q hq
    exact hIter 2 (α 2) _ _ (hIter 1 (α 1) _ _ (hIter 0 (α 0) f g hfg)) q hq
  intro d q hq
  dsimp only [f1ZProd, f1OfDrop]; split_ifs with hd
  · dsimp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    rw [hIterP _ (f1Piece (f1ToDrop m P1) r) (f1Piece (f1ToDrop m P2) r) (fun x hx => hP _ x hx) q hq,
        hIterY _ (f1Piece (f1ToDrop n Q1) s) (f1Piece (f1ToDrop n Q2) s) (fun x hx => hQ _ x hx) q hq]
  · rfl


private lemma h4c1_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have h2 := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  have hToOf : ∀ (k : ℤ) (D : F1DropSym), f1ToDrop k (f1OfDrop k D) = D := fun k D => by
    ext r y p; have : k - (r : ℤ) ≤ k := by omega
    simp [f1ToDrop, f1OfDrop, this]
  intro d q hq
  by_cases hd : d ≤ m + n
  · have hle2 : d ≤ n + m := by omega
    dsimp only [f1ZAdjoint, f1ZProd, f1OfDrop]
    rw [ite_eq_left hd, ite_eq_left hle2, hToOf, hToOf, hToOf]
    have hk : (m + n - d).toNat = (n + m - d).toNat := by congr 1; omega
    rw [hk]; exact h2 _ q hq
  · have hgt2 : ¬ d ≤ n + m := by omega
    simp [f1ZAdjoint, f1ZProd, f1OfDrop, hd, hgt2]



private def dot2336QuadAdj (C X : F1ZSym) : F1ZSym :=
  f1ZProd 0 0 (f1ZProd 0 0 C X) (f1ZAdjoint 0 C)

/-- The two literal route expansions on one actual quadruple parent.
Vd,Vb,Vc are the previously buffered source and intermediate windows.
The triangle laws are the actual local Ad actions, not the desired
quadruple action. -/
private theorem dot2336_actual_quadroute_words
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (κ : Type) (a b c d : κ)
    (opWordMap : κ → κ → F1ZSym → F1ZSym) (phaseWordMap : κ → κ → F1PhasePt → F1PhasePt)
    (U Vb Vc Vd : Set F1PhasePt)
    (COp : κ → κ → κ → F1ZSym)
    (hOU : IsOpen U)
    (hDA : f1IsLocalOpMap U Vd (opWordMap d a) (fun A q => A (phaseWordMap d a q)))
    (hCD : f1IsLocalOpMap Vd Vc (opWordMap c d) (fun A q => A (phaseWordMap c d q)))
    (hBD : f1IsLocalOpMap Vd Vb (opWordMap b d) (fun A q => A (phaseWordMap b d q)))
    (hAB : f1IsLocalOpMap Vb U (opWordMap a b) (fun A q => A (phaseWordMap a b q)))
    (hBack : ∀ X, f1ZIsAnalytic 0 U X → f1ZEqOn U (opWordMap a d (opWordMap d a X)) X)
    (hCabc : f1ZIsAnalytic 0 U (COp a b c))
    (hCacd : f1ZIsAnalytic 0 U (COp a c d))
    (hCabd : f1ZIsAnalytic 0 U (COp a b d))
    (hCbcd : f1ZIsAnalytic 0 Vb (COp b c d))
    (hABC : ∀ A, f1ZIsAnalytic 0 Vc A →
      f1ZEqOn U (opWordMap a b (opWordMap b c A)) (dot2336QuadAdj (COp a b c) (opWordMap a c A)))
    (hACD : ∀ A, f1ZIsAnalytic 0 Vd A →
      f1ZEqOn U (opWordMap a c (opWordMap c d A)) (dot2336QuadAdj (COp a c d) (opWordMap a d A)))
    (hBCD : ∀ A, f1ZIsAnalytic 0 Vd A →
      f1ZEqOn Vb (opWordMap b c (opWordMap c d A)) (dot2336QuadAdj (COp b c d) (opWordMap b d A)))
    (hABD : ∀ A, f1ZIsAnalytic 0 Vd A →
      f1ZEqOn U (opWordMap a b (opWordMap b d A)) (dot2336QuadAdj (COp a b d) (opWordMap a d A))) :
    ∀ X, f1ZIsAnalytic 0 U X →
      let word := opWordMap a b (opWordMap b c (opWordMap c d (opWordMap d a X)))
      f1ZEqOn U word (dot2336QuadAdj (f1ZProd 0 0 (COp a b c) (COp a c d)) X) ∧
      f1ZEqOn U word (dot2336QuadAdj (f1ZProd 0 0 (opWordMap a b (COp b c d)) (COp a b d)) X) := by
  have hAd_comp : ∀ (A B X : F1ZSym), f1ZIsAnalytic 0 U A → f1ZIsAnalytic 0 U B → f1ZIsAnalytic 0 U X →
      f1ZEqOn U
        (f1ZProd 0 0 (f1ZProd 0 0 A (f1ZProd 0 0 (f1ZProd 0 0 B X) (f1ZAdjoint 0 B))) (f1ZAdjoint 0 A))
        (f1ZProd 0 0 (f1ZProd 0 0 (f1ZProd 0 0 A B) X) (f1ZAdjoint 0 (f1ZProd 0 0 A B))) := by
    intro A B X hA hB hX
    have hAdjA := h4c1_f1ZAdjoint_analytic hF1 hA
    have hAdjB := h4c1_f1ZAdjoint_analytic hF1 hB
    have hAB := h4c1_f1ZProd_analytic hF1 hA hB
    have hBX := h4c1_f1ZProd_analytic hF1 hB hX
    have hBXB := h4c1_f1ZProd_analytic hF1 hBX hAdjB
    have hAss1 := (h4c1_f1ZProd_assoc_unit hF1 hA hBX hAdjB).2.2
    have hAss2 := (h4c1_f1ZProd_assoc_unit hF1 hA hB hX).2.2
    have hAss3 := (h4c1_f1ZProd_assoc_unit hF1 (h4c1_f1ZProd_analytic hF1 hAB hX) hAdjB hAdjA).2.2
    intro k q hq
    have hs1 := h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := f1ZAdjoint 0 A) (Q2 := f1ZAdjoint 0 A) hOU (fun k' z hz => (hAss1 k' z hz).symm) (fun _ _ _ => rfl) k q hq
    have hs2 := h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := f1ZAdjoint 0 A) (Q2 := f1ZAdjoint 0 A) hOU (h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := f1ZAdjoint 0 B) (Q2 := f1ZAdjoint 0 B) hOU (fun k' z hz => (hAss2 k' z hz).symm) (fun _ _ _ => rfl)) (fun _ _ _ => rfl) k q hq
    have hs3 := hAss3 k q hq
    have hs4 := h4c1_f1ZProd_congr (m := 0) (n := 0) (P1 := f1ZProd 0 0 (f1ZProd 0 0 A B) X) (P2 := f1ZProd 0 0 (f1ZProd 0 0 A B) X) hOU (fun _ _ _ => rfl) (fun k' z hz => (h4c1_f1ZAdjoint_prod hF1 hA hB k' z hz).symm) k q hq
    exact ((hs1.trans hs2).trans hs3).trans hs4
  intro X hX word
  let A := opWordMap d a X
  have hA : f1ZIsAnalytic 0 Vd A := (hDA.2.2.2.2.1 0 X hX).1
  have hAc := (hCD.2.2.2.2.1 0 A hA).1
  have hAb := (hBD.2.2.2.2.1 0 A hA).1
  have hCbcda := (hAB.2.2.2.2.1 0 _ hCbcd).1
  have hBackA := hBack X hX
  have hCong (P Y Z : F1ZSym) (h : f1ZEqOn U Y Z) :
      f1ZEqOn U (dot2336QuadAdj P Y) (dot2336QuadAdj P Z) :=
    h4c1_f1ZProd_congr hOU (h4c1_f1ZProd_congr hOU (fun _ _ _ => rfl) h)
      (fun _ _ _ => rfl)
  have hRouteL := hABC (opWordMap c d A) hAc
  have hNL := hACD A hA
  have hPathL := hCong (COp a b c) _ _ (fun m q hq =>
    (hNL m q hq).trans (hCong (COp a c d) _ _ hBackA m q hq))
  have hMapR : f1ZEqOn U word
      (dot2336QuadAdj (opWordMap a b (COp b c d)) (opWordMap a b (opWordMap b d A))) := by
    have hMid := hAB.1 _ _ (hBCD A hA)
    have hP := h4c1_f1ZProd_analytic hF1 hCbcd hAb
    have hAdj := h4c1_f1ZAdjoint_analytic hF1 hCbcd
    have hProd := hAB.2.2.2.2.2.1 0 0 _ _ hP hAdj
    have hProdL := hAB.2.2.2.2.2.1 0 0 _ _ hCbcd hAb
    have hAdjMap := hAB.2.2.2.2.2.2 0 _ hCbcd
    intro m q hq
    exact ((hMid m q hq).trans (hProd m q hq)).trans
      (h4c1_f1ZProd_congr hOU hProdL hAdjMap m q hq)
  have hNR := hABD A hA
  have hPathR := hCong (opWordMap a b (COp b c d)) _ _ (fun m q hq =>
    (hNR m q hq).trans (hCong (COp a b d) _ _ hBackA m q hq))
  exact ⟨fun m q hq => ((hRouteL m q hq).trans (hPathL m q hq)).trans
      (hAd_comp _ _ X hCabc hCacd hX m q hq),
    fun m q hq => ((hMapR m q hq).trans (hPathR m q hq)).trans
      (hAd_comp _ _ X hCbcda hCabd hX m q hq)⟩

private lemma h4c1_f1ZProd_firstUnit_unitary (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {A B : F1ZSym}
    (hA : f1ZIsAnalytic 0 U A) (hB : f1ZIsAnalytic 0 U B)
    (hFA : f1FirstUnitClass U A) (hFB : f1FirstUnitClass U B)
    (hUA : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 A) A) f1ZOne)
    (hUB : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 B) B) f1ZOne) :
    f1ZIsAnalytic 0 U (f1ZProd 0 0 A B) ∧
    f1FirstUnitClass U (f1ZProd 0 0 A B) ∧
    f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B)) f1ZOne := by
  have hAB : f1ZIsAnalytic 0 U (f1ZProd 0 0 A B) := by
    simpa only [zero_add] using h4c1_f1ZProd_analytic hF1 hA hB
  have hAdjA : f1ZIsAnalytic 0 U (f1ZAdjoint 0 A) := h4c1_f1ZAdjoint_analytic hF1 hA
  have hAdjB : f1ZIsAnalytic 0 U (f1ZAdjoint 0 B) := h4c1_f1ZAdjoint_analytic hF1 hB
  have hF : f1FirstUnitClass U (f1ZProd 0 0 A B) := by
    refine ⟨hAB.1, fun q hq => ?_⟩
    simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
      f1Piece, f1ToDrop, hFA.2 q hq, hFB.2 q hq]
  have hUnit : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 A B)) (f1ZProd 0 0 A B)) f1ZOne := by
    have hOU := hA.2.1
    have h1 := h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := f1ZProd 0 0 A B) (Q2 := f1ZProd 0 0 A B) hOU (h4c1_f1ZAdjoint_prod hF1 hA hB) (fun _ _ _ => rfl)
    have h2 := (h4c1_f1ZProd_assoc_unit hF1 hAdjB hAdjA hAB).2.2
    have h3 := h4c1_f1ZProd_congr (m := 0) (n := 0) (P1 := f1ZAdjoint 0 B) (P2 := f1ZAdjoint 0 B) hOU (fun _ _ _ => rfl) (fun d q hq => ((h4c1_f1ZProd_assoc_unit hF1 hAdjA hA hB).2.2 d q hq).symm)
    have h4 := h4c1_f1ZProd_congr (m := 0) (n := 0) (P1 := f1ZAdjoint 0 B) (P2 := f1ZAdjoint 0 B) hOU (fun _ _ _ => rfl)
      (h4c1_f1ZProd_congr (m := 0) (n := 0) (Q1 := B) (Q2 := B) hOU hUA (fun _ _ _ => rfl))
    have h5 := h4c1_f1ZProd_congr (m := 0) (n := 0) (P1 := f1ZAdjoint 0 B) (P2 := f1ZAdjoint 0 B) hOU (fun _ _ _ => rfl) (h4c1_f1ZProd_assoc_unit hF1 hB hB hB).1
    intro d q hq
    exact (((((h1 d q hq).trans (h2 d q hq)).trans (h3 d q hq)).trans (h4 d q hq)).trans (h5 d q hq)).trans (hUB d q hq)
  exact ⟨hAB, hF, hUnit⟩



private theorem literalRoundtrip_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩


/-- Same finite chart labels and the single actually composed four-letter
operator word, with its two products derived from the same guarded
H.2 local lift and the shorter triple normal actions. -/
theorem S_h_4c2d_actual_relative_quad_coherence_v1_v1 (hF1 : T_f_1_local_model_and_finite_descent_v1) (hF8 : T_h_4a_sheaf_contact_quant_v1) :
    T_h_4c2d_actual_relative_quad_coherence_v1 := by
  intro E κ _ _ _ Ω U Vb Vc Vd a b c d opWordMap phaseWordMap COp word hΩ hU hUc hUs hLocal hCoord hY hPacket
  have hId : f1IsSheafLocalOpMap U U id id := by
    intro Vs Vt hVso hVsc hVs hVto hVtc hVt hMaps
    have hSub : Vt ⊆ Vs := fun _ hz => hMaps hz
    refine ⟨fun P Q hEq d q hq => hEq d q (hSub hq),
      fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun m P hA => ⟨literalRoundtrip_analytic_mono hVto hVtc hSub hA,fun _ _ => rfl⟩,
      fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

  obtain ⟨P,_hAn,_hAnAdj,hUnique⟩ :=
    hF8.2 E Ω U U
      (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => id) word
      hΩ hU hUc hUs hU hUc hUs
      (fun _ _ => ⟨continuous_id.continuousOn,continuous_id.continuousOn,
        fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ hz => hz,fun _ hz => hz,fun _ _ => rfl,fun _ _ => rfl⟩)
      (fun _ _ => hId) (fun _ _ => hId) hLocal
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hCoord
  intro p hp
  obtain ⟨hMap,hDA,hCD,hBD,hAB,hBack,hCabc,hCacd,hCabd,hCbcd,hABC,hACD,hBCD,hABD⟩ :=
    hPacket p hp
  let D := COp b c d p
  let M := opWordMap a b p D
  have hMprop := hAB.2.2.2.2.1 0 D hCbcd.1
  have hM : f1ZIsAnalytic 0 U M := hMprop.1
  have hM1 : f1FirstUnitClass U M := by
    refine ⟨hM.1,?_⟩
    intro q hq
    exact (hMprop.2 q hq).trans (hCbcd.2.1.2 _ (hMap hq))
  have hMstar : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 M) M) f1ZOne := by
    have hA := hAB.2.2.2.2.2.2 0 D hCbcd.1
    have hP := hAB.2.2.2.2.2.1 0 0 _ _
      (h4c1_f1ZAdjoint_analytic hF1 hCbcd.1) hCbcd.1
    have hE := hAB.1 _ _ hCbcd.2.2
    intro m q hq
    exact (((h4c1_f1ZProd_congr hU (fun j z hz => (hA j z hz).symm)
      (fun _ _ _ => rfl) m q hq).trans (hP m q hq).symm).trans (hE m q hq)).trans
      (hAB.2.1 m q hq)
  have hLeft := h4c1_f1ZProd_firstUnit_unitary hF1 hCabc.1 hCacd.1
    hCabc.2.1 hCacd.2.1 hCabc.2.2 hCacd.2.2
  have hRight := h4c1_f1ZProd_firstUnit_unitary hF1 hM hCabd.1
    hM1 hCabd.2.1 hMstar hCabd.2.2
  have routes (i : Fin 3) := dot2336_actual_quadroute_words hF1 κ a b c d
    (fun a b => opWordMap a b p) (fun a b => phaseWordMap a b p) U Vb Vc Vd (fun a b c => COp a b c p)
    hU hDA hCD hBD hAB hBack hCabc.1 hCacd.1 hCabd.1 hCbcd.1
    hABC hACD hBCD hABD (f1ZCoordY i) (hY i)
  have uniq := (hUnique p hp).2.2.2.2
  have hL := uniq _ hLeft.1 hLeft.2.1 hLeft.2.2 (fun i => (routes i).1)
  have hR := uniq _ hRight.1 hRight.2.1 hRight.2.2 (fun i => (routes i).2)
  exact fun m q hq => (hL m q hq).trans (hR m q hq).symm

end ProjectiveTwistorEinsteinGerms.Cards
end
