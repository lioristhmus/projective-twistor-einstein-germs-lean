module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_structure_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Basic `F1ZSym`, `OpModSec`, and Conjugation Algebra Helpers -/

private lemma h4c2d_f1ZEqOn_refl {U : Set F1PhasePt} (P : F1ZSym) : f1ZEqOn U P P :=
  fun _ _ _ => rfl

private lemma h4c2d_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P :=
  fun d q hq => (h d q hq).symm

private lemma h4c2d_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma h4c2d_opModEqOn_refl {W : Set ((ℂ × ℂ) × ℂ)} (v : OpModSec) : opModEqOn W v v :=
  fun _ _ _ => rfl

private lemma h4c2d_opModEqOn_symm {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec} (h : opModEqOn W u v) :
    opModEqOn W v u :=
  fun d p hp => (h d p hp).symm

private lemma h4c2d_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {u v w : OpModSec}
    (h1 : opModEqOn W u v) (h2 : opModEqOn W v w) : opModEqOn W u w :=
  fun d p hp => (h1 d p hp).trans (h2 d p hp)

private lemma h4c2d_f1ToDrop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  have hle : m - (r : ℤ) ≤ m := by omega
  simp [f1ToDrop, f1OfDrop, hle]

private lemma h4c2d_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext i; simp [conjVec]

private lemma h4c2d_conjAngular_invol (q : ℂ × ℂ) : conjAngular (conjAngular q) = q := by
  ext <;> simp [conjAngular]

private lemma h4c2d_f1ZConj_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by
  funext d y p; simp [f1ZConj, h4c2d_conjVec_invol]

private lemma h4c2d_opModSecConj_invol (v : OpModSec) : opModSecConj (opModSecConj v) = v := by
  funext d q t; simp [opModSecConj, h4c2d_conjAngular_invol]

private lemma h4c2d_f1ConjPhaseSet_invol (U : Set F1PhasePt) :
    f1ConjPhaseSet (f1ConjPhaseSet U) = U := by
  ext q; simp [f1ConjPhaseSet, h4c2d_conjVec_invol]

private lemma h4c2d_opConjModDom_invol (W : Set ((ℂ × ℂ) × ℂ)) :
    opConjModDom (opConjModDom W) = W := by
  ext p; simp [opConjModDom, h4c2d_conjAngular_invol]

private lemma h4c2d_f1ZConj_one : f1ZConj f1ZOne = f1ZOne := by
  funext d y p
  simp only [f1ZConj, f1ZOne, f1OfDrop, f1DropOne]
  split_ifs <;> simp

private lemma h4c2d_f1ZConj_eqOn {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj P) (f1ZConj Q) :=
  fun d q hq => congrArg star (h d (conjVec q.1, conjVec q.2) hq)

private lemma h4c2d_opModSecConj_eqOn {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (h : opModEqOn W u v) : opModEqOn (opConjModDom W) (opModSecConj u) (opModSecConj v) :=
  fun d p hp => congrArg star (h d (conjAngular p.1, star p.2) hp)

private lemma h4c2d_opModSecConj_add (u v : OpModSec) :
    opModSecConj (opModAdd u v) = opModAdd (opModSecConj u) (opModSecConj v) := by
  funext d q t; simp [opModSecConj, opModAdd]

private lemma h4c2d_opModSecConj_smul (c : ℂ) (v : OpModSec) :
    opModSecConj (opModSmul c v) = opModSmul (star c) (opModSecConj v) := by
  funext d q t; simp [opModSecConj, opModSmul]

private lemma h4c2d_f1DY_congr {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (hfg : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DY i f q = f1DY i g q := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, hfg⟩
  simp only [f1DY, hev.fderiv_eq]

private lemma h4c2d_f1DP_congr {U : Set F1PhasePt} (hUo : IsOpen U) {f g : F1PhasePt → ℂ}
    (hfg : ∀ q ∈ U, f q = g q) (i : Fin 3) : ∀ q ∈ U, f1DP i f q = f1DP i g q := by
  intro q hq
  have hev : f =ᶠ[𝓝 q] g := Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hUo.mem_nhds hq, hfg⟩
  simp only [f1DP, hev.fderiv_eq]

private lemma h4c2d_f1DY_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DY i)^[k] f q = (f1DY i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4c2d_f1DY_iter_congr hUo i k (h4c2d_f1DY_congr hUo hfg i) q hq

private lemma h4c2d_f1DP_iter_congr {U : Set F1PhasePt} (hUo : IsOpen U) (i : Fin 3) :
    ∀ (k : ℕ) {f g : F1PhasePt → ℂ}, (∀ q ∈ U, f q = g q) →
      ∀ q ∈ U, (f1DP i)^[k] f q = (f1DP i)^[k] g q
  | 0, _, _, hfg, q, hq => hfg q hq
  | k + 1, _, _, hfg, q, hq => by
      simp only [Function.iterate_succ_apply]
      exact h4c2d_f1DP_iter_congr hUo i k (h4c2d_f1DP_congr hUo hfg i) q hq

private lemma h4c2d_f1IterY_congr {U : Set F1PhasePt} (hUo : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterY α f q = f1IterY α g q :=
  h4c2d_f1DY_iter_congr hUo 2 (α 2)
    (h4c2d_f1DY_iter_congr hUo 1 (α 1)
      (h4c2d_f1DY_iter_congr hUo 0 (α 0) hfg))

private lemma h4c2d_f1IterP_congr {U : Set F1PhasePt} (hUo : IsOpen U) (α : Fin 3 → ℕ)
    {f g : F1PhasePt → ℂ} (hfg : ∀ q ∈ U, f q = g q) :
    ∀ q ∈ U, f1IterP α f q = f1IterP α g q :=
  h4c2d_f1DP_iter_congr hUo 2 (α 2)
    (h4c2d_f1DP_iter_congr hUo 1 (α 1)
      (h4c2d_f1DP_iter_congr hUo 0 (α 0) hfg))

private lemma h4c2d_f1ZProd_congr {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  intro d q hq
  simp only [f1ZProd, f1OfDrop]
  split_ifs with hd
  · simp only [f1DropProd, f1MultiSum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hp := h4c2d_f1IterP_congr hUo ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (fun x hx => hP (m - r) x hx) q hq
    have hq' := h4c2d_f1IterY_congr hUo ![a0, a1, (m + n - d).toNat - r - s - a0 - a1]
      (fun x hx => hQ (n - s) x hx) q hq
    exact congrArg₂ (· * ·) (congrArg _ hp) hq'
  · rfl

private lemma h4c2d_f1ZProd_congr_left {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    {P1 P2 : F1ZSym} (hP : f1ZEqOn U P1 P2) (Q : F1ZSym) :
    f1ZEqOn U (f1ZProd m n P1 Q) (f1ZProd m n P2 Q) :=
  h4c2d_f1ZProd_congr hUo m n hP (h4c2d_f1ZEqOn_refl Q)

private lemma h4c2d_f1ZProd_congr_right {U : Set F1PhasePt} (hUo : IsOpen U) (m n : ℤ)
    (P : F1ZSym) {Q1 Q2 : F1ZSym} (hQ : f1ZEqOn U Q1 Q2) :
    f1ZEqOn U (f1ZProd m n P Q1) (f1ZProd m n P Q2) :=
  h4c2d_f1ZProd_congr hUo m n (h4c2d_f1ZEqOn_refl P) hQ

private lemma h4c2d_f1ZAdjoint_congr {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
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
    have h1 := h4c2d_f1IterP_congr hUo ![a0, a1, (m - d).toNat - r - a0 - a1]
      (h4c2d_f1IterY_congr hUo ![a0, a1, (m - d).toNat - r - a0 - a1] hneg) q hq
    exact congrArg _ h1
  · rfl

private lemma h4c2d_f1ZIsAnalytic_congr {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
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

private lemma h4c2d_opModIsAnalytic_congr {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (hu : opModIsAnalytic d W u) (heq : opModEqOn W u v) : opModIsAnalytic d W v := by
  have hWo : IsOpen (opModToH3Set W) := hu.2.1
  refine ⟨fun k hk p hp => by rw [← heq k p hp]; exact hu.1 k hk p hp,
    hWo, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun qt hqt => ((hu.2.2.2.2.1 r).1 qt hqt).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨opModToH3Set W, hWo.mem_nhds hqt,
          fun p hp => by
            change u (d - ↑r) (p.1 0, p.1 1) p.2 = v (d - ↑r) (p.1 0, p.1 1) p.2
            exact heq (d - ↑r) ((p.1 0, p.1 1), p.2) hp⟩),
      fun qt hqt c hc => by
        have hstep := (hu.2.2.2.2.1 r).2 qt hqt c hc
        have hcqt : (qt.1, c * qt.2) ∈ opModToH3Set W := hu.2.2.1 qt hqt c hc
        change v (d - ↑r) (qt.1 0, qt.1 1) (c * qt.2) = c ^ (d - ↑r) * v (d - ↑r) (qt.1 0, qt.1 1) qt.2
        rw [← heq (d - ↑r) ((qt.1 0, qt.1 1), c * qt.2) hcqt,
            ← heq (d - ↑r) ((qt.1 0, qt.1 1), qt.2) hqt]
        exact hstep⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hu.2.2.2.2.2 K hKc hKW
      refine ⟨M, A, hM, hA, fun r qt hqt => ?_⟩
      change ‖v (d - ↑r) (qt.1 0, qt.1 1) qt.2‖ ≤ _
      rw [← heq (d - ↑r) ((qt.1 0, qt.1 1), qt.2) (hKW hqt)]
      exact hbd r qt hqt⟩

private lemma h4c2d_f1ZOne_analytic {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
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

private lemma h4c2d_f1ZProd_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ m + n := not_le.mpr hd
      simp [f1ZProd, f1OfDrop, hnot], ?_⟩
  rw [f1ZProd, h4c2d_f1ToDrop_ofDrop]
  exact (hF1.1 U m n m (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop m P) hP.2 hQ.2 hP.2).2.2.2

private lemma h4c2d_f1ZProd0_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q) :
    f1ZIsAnalytic 0 U (f1ZProd 0 0 P Q) := by
  simpa using h4c2d_f1ZProd_analytic hF1 hP hQ

private lemma h4c2d_f1ZAdjoint_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ m := not_le.mpr hd
      simp [f1ZAdjoint, f1OfDrop, hnot], ?_⟩
  rw [f1ZAdjoint, h4c2d_f1ToDrop_ofDrop]
  exact (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).1

private lemma h4c2d_f1ZProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R)
      (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  intro d q hq
  have h1 := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2).2.2.1
  simp only [f1ZProd, h4c2d_f1ToDrop_ofDrop, f1OfDrop]
  have hadd : m + n + l = m + (n + l) := add_assoc m n l
  rw [hadd]
  split_ifs with hd
  · exact h1 (m + (n + l) - d).toNat q hq
  · rfl

private lemma h4c2d_f1ZProd0_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q) (hR : f1ZIsAnalytic 0 U R) :
    f1ZEqOn U (f1ZProd 0 0 (f1ZProd 0 0 P Q) R) (f1ZProd 0 0 P (f1ZProd 0 0 Q R)) := by
  simpa using h4c2d_f1ZProd_assoc hF1 hP hQ hR

private lemma h4c2d_f1ZProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  intro d q hq
  have h1 := (hF1.1 U m m m (f1ToDrop m P) (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2 hP.2).1
  simp only [f1ZProd, f1ZOne, h4c2d_f1ToDrop_ofDrop, f1OfDrop, zero_add]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4c2d_f1ZProd_one_right (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd m 0 P f1ZOne) P := by
  intro d q hq
  have h1 := (hF1.1 U m m m (f1ToDrop m P) (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2 hP.2).2.1
  simp only [f1ZProd, f1ZOne, h4c2d_f1ToDrop_ofDrop, f1OfDrop, add_zero]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4c2d_f1ZAdjoint_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  intro d q hq
  have h1 := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  simp only [f1ZAdjoint, f1ZProd, h4c2d_f1ToDrop_ofDrop, f1OfDrop, add_comm n m]
  split_ifs with hd
  · exact h1 (m + n - d).toNat q hq
  · rfl

private lemma h4c2d_f1ZAdjoint_prod0 (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q) :
    f1ZEqOn U (f1ZAdjoint 0 (f1ZProd 0 0 P Q)) (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P)) := by
  simpa using h4c2d_f1ZAdjoint_prod hF1 hP hQ

private lemma h4c2d_f1ZAdjoint_invol (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZAdjoint m (f1ZAdjoint m P)) P := by
  intro d q hq
  have h1 := (hF1.2.2.1 U m m (f1ToDrop m P) (f1ToDrop m P) hP.2 hP.2).2.2.1
  simp only [f1ZAdjoint, h4c2d_f1ToDrop_ofDrop, f1OfDrop]
  by_cases hd : d ≤ m
  · simp only [hd, ↓reduceIte]
    have h := h1 (m - d).toNat q hq
    have hsub : m - ((m - d).toNat : ℤ) = d := by omega
    simp only [f1ToDrop] at h
    rwa [hsub] at h
  · simp only [hd, ↓reduceIte]
    exact (hP.1 d (lt_of_not_ge hd) q hq).symm

private lemma h4c2d_f1FirstUnitClass_prod {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1FirstUnitClass U P) (hQ : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := by omega
      simp [f1ZProd, f1OfDrop, hnot], fun q hq => ?_⟩
  simp [f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY,
    f1Piece, f1ToDrop, hP.2 q hq, hQ.2 q hq]

private lemma h4c2d_f1FirstUnitClass_adj (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym}
    (hPa : f1ZIsAnalytic 0 U P) (hP1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  refine ⟨fun d hd q _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZAdjoint, f1OfDrop, hnot], fun q hq => ?_⟩
  have h := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hPa.2 hPa.2).2.2.2.2.1 q hq
  simpa [f1ZAdjoint, f1OfDrop, f1ToDrop, hP1.2 q hq] using h

private lemma h4c2d_unitary_one (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
    g5IsNormalizedUnitary U f1ZOne := by
  have h1a := h4c2d_f1ZOne_analytic hUo hUc
  have h1s : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
    intro d q hq
    have h := (hF1.2.2.1 U 0 0 (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne) h1a.2 h1a.2).2.1
    simp only [f1ZAdjoint, f1ZOne, h4c2d_f1ToDrop_ofDrop, f1OfDrop]
    split_ifs with hd
    · exact h (0 - d).toNat q hq
    · rfl
  refine ⟨h1a, ⟨h1a.1, fun _ _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
    h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_left hUo 0 0 h1s f1ZOne)
      (h4c2d_f1ZProd_one_left hF1 h1a),
    h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_right hUo 0 0 f1ZOne h1s)
      (h4c2d_f1ZProd_one_right hF1 h1a)⟩

private lemma h4c2d_unitary_mul (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : g5IsNormalizedUnitary U P) (hQ : g5IsNormalizedUnitary U Q) :
    g5IsNormalizedUnitary U (f1ZProd 0 0 P Q) := by
  have hUo : IsOpen U := hP.1.2.1
  have hPa := hP.1
  have hQa := hQ.1
  have hPsa := h4c2d_f1ZAdjoint_analytic hF1 hPa
  have hQsa := h4c2d_f1ZAdjoint_analytic hF1 hQa
  have hPQa := h4c2d_f1ZProd0_analytic hF1 hPa hQa
  refine ⟨hPQa, h4c2d_f1FirstUnitClass_prod hP.2.1 hQ.2.1, ?_, ?_⟩
  · have h1 := h4c2d_f1ZProd_congr_left hUo 0 0 (h4c2d_f1ZAdjoint_prod0 hF1 hPa hQa) (f1ZProd 0 0 P Q)
    have h2 := h4c2d_f1ZProd0_assoc hF1 hQsa hPsa hPQa
    have h3 : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 P Q)) Q :=
      h4c2d_f1ZEqOn_trans (h4c2d_f1ZEqOn_symm (h4c2d_f1ZProd0_assoc hF1 hPsa hPa hQa))
        (h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_left hUo 0 0 hP.2.2.1 Q)
          (h4c2d_f1ZProd_one_left hF1 hQa))
    exact h4c2d_f1ZEqOn_trans h1
      (h4c2d_f1ZEqOn_trans h2
        (h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_right hUo 0 0 (f1ZAdjoint 0 Q) h3) hQ.2.2.1))
  · have h1 := h4c2d_f1ZProd_congr_right hUo 0 0 (f1ZProd 0 0 P Q) (h4c2d_f1ZAdjoint_prod0 hF1 hPa hQa)
    have h2 := h4c2d_f1ZProd0_assoc hF1 hPa hQa (h4c2d_f1ZProd0_analytic hF1 hQsa hPsa)
    have h3 : f1ZEqOn U (f1ZProd 0 0 Q (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P))) (f1ZAdjoint 0 P) :=
      h4c2d_f1ZEqOn_trans (h4c2d_f1ZEqOn_symm (h4c2d_f1ZProd0_assoc hF1 hQa hQsa hPsa))
        (h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_left hUo 0 0 hQ.2.2.2 (f1ZAdjoint 0 P))
          (h4c2d_f1ZProd_one_left hF1 hPsa))
    exact h4c2d_f1ZEqOn_trans h1
      (h4c2d_f1ZEqOn_trans h2
        (h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_right hUo 0 0 P h3) hP.2.2.2))

private lemma h4c2d_unitary_adj (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary U (f1ZAdjoint 0 P) := by
  have hUo : IsOpen U := hP.1.2.1
  refine ⟨h4c2d_f1ZAdjoint_analytic hF1 hP.1,
    h4c2d_f1FirstUnitClass_adj hF1 hP.1 hP.2.1, ?_, ?_⟩
  · exact h4c2d_f1ZEqOn_trans
      (h4c2d_f1ZProd_congr_left hUo 0 0 (h4c2d_f1ZAdjoint_invol hF1 hP.1) (f1ZAdjoint 0 P))
      hP.2.2.2
  · exact h4c2d_f1ZEqOn_trans
      (h4c2d_f1ZProd_congr_right hUo 0 0 (f1ZAdjoint 0 P) (h4c2d_f1ZAdjoint_invol hF1 hP.1))
      hP.2.2.1

private lemma h4c2d_unitary_map (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt} {P : F1ZSym}
    (hLoc : f1IsLocalOpMap U V φ (fun f q => f (Φ q)))
    (hMap : Set.MapsTo Φ V U)
    (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary V (φ P) := by
  have hPa := (hLoc.2.2.2.2.1 0 P hP.1).1
  have hVo : IsOpen V := hPa.2.1
  have hPsaU := h4c2d_f1ZAdjoint_analytic hF1 hP.1
  refine ⟨hPa, ⟨hPa.1, fun q hq => by
      have h := (hLoc.2.2.2.2.1 0 P hP.1).2 q hq
      exact h.trans (hP.2.1.2 (Φ q) (hMap hq))⟩, ?_, ?_⟩
  · have h1 := h4c2d_f1ZProd_congr_left hVo 0 0
      (h4c2d_f1ZEqOn_symm (hLoc.2.2.2.2.2.2 0 P hP.1)) (φ P)
    have h2 := h4c2d_f1ZEqOn_symm (hLoc.2.2.2.2.2.1 0 0 (f1ZAdjoint 0 P) P hPsaU hP.1)
    have h3 := hLoc.1 _ _ hP.2.2.1
    exact h4c2d_f1ZEqOn_trans h1 (h4c2d_f1ZEqOn_trans h2 (h4c2d_f1ZEqOn_trans h3 hLoc.2.1))
  · have h1 := h4c2d_f1ZProd_congr_right hVo 0 0 (φ P)
      (h4c2d_f1ZEqOn_symm (hLoc.2.2.2.2.2.2 0 P hP.1))
    have h2 := h4c2d_f1ZEqOn_symm (hLoc.2.2.2.2.2.1 0 0 P (f1ZAdjoint 0 P) hP.1 hPsaU)
    have h3 := hLoc.1 _ _ hP.2.2.2
    exact h4c2d_f1ZEqOn_trans h1 (h4c2d_f1ZEqOn_trans h2 (h4c2d_f1ZEqOn_trans h3 hLoc.2.1))

private lemma h4c2d_g5Ad_analytic (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {T A : F1ZSym}
    (hT : f1ZIsAnalytic 0 U T) (hA : f1ZIsAnalytic m U A) :
    f1ZIsAnalytic m U (g5Ad T m A) := by
  have h1 : f1ZIsAnalytic m U (f1ZProd 0 m T A) := by
    simpa [zero_add] using h4c2d_f1ZProd_analytic hF1 hT hA
  unfold g5Ad
  simpa [add_zero] using h4c2d_f1ZProd_analytic hF1 h1 (h4c2d_f1ZAdjoint_analytic hF1 hT)

private lemma h4c2d_g5Ad_congr {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    (m : ℤ) {T1 T2 A1 A2 : F1ZSym}
    (hT : f1ZEqOn U T1 T2) (hA : f1ZEqOn U A1 A2) :
    f1ZEqOn U (g5Ad T1 m A1) (g5Ad T2 m A2) :=
  h4c2d_f1ZProd_congr hUo m 0 (h4c2d_f1ZProd_congr hUo 0 m hT hA)
    (h4c2d_f1ZAdjoint_congr hUo hUc 0 hT)

private lemma h4c2d_g5Ad_congr_right {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    (T : F1ZSym) (m : ℤ) {A1 A2 : F1ZSym} (hA : f1ZEqOn U A1 A2) :
    f1ZEqOn U (g5Ad T m A1) (g5Ad T m A2) :=
  h4c2d_g5Ad_congr hUo hUc m (h4c2d_f1ZEqOn_refl T) hA

private lemma h4c2d_g5Ad_congr_left {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U)
    {T1 T2 : F1ZSym} (hT : f1ZEqOn U T1 T2) (m : ℤ) (A : F1ZSym) :
    f1ZEqOn U (g5Ad T1 m A) (g5Ad T2 m A) :=
  h4c2d_g5Ad_congr hUo hUc m hT (h4c2d_f1ZEqOn_refl A)

private lemma h4c2d_g5Ad_one (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {A : F1ZSym} (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (g5Ad f1ZOne m A) A := by
  have hUo := hA.2.1
  have hUc := hA.2.2.1
  have h1a := h4c2d_f1ZOne_analytic hUo hUc
  have h1s : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
    intro d q hq
    have h := (hF1.2.2.1 U 0 0 (f1ToDrop 0 f1ZOne) (f1ToDrop 0 f1ZOne) h1a.2 h1a.2).2.1
    simp only [f1ZAdjoint, f1ZOne, h4c2d_f1ToDrop_ofDrop, f1OfDrop]
    split_ifs with hd
    · exact h (0 - d).toNat q hq
    · rfl
  exact h4c2d_f1ZEqOn_trans
    (h4c2d_f1ZProd_congr hUo m 0 (h4c2d_f1ZProd_one_left hF1 hA) h1s)
    (h4c2d_f1ZProd_one_right hF1 hA)

private lemma h4c2d_g5Ad_comp (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {T1 T2 A : F1ZSym}
    (hT1 : f1ZIsAnalytic 0 U T1) (hT2 : f1ZIsAnalytic 0 U T2) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (g5Ad T1 m (g5Ad T2 m A)) (g5Ad (f1ZProd 0 0 T1 T2) m A) := by
  have hUo : IsOpen U := hT1.2.1
  have hT1s := h4c2d_f1ZAdjoint_analytic hF1 hT1
  have hT2s := h4c2d_f1ZAdjoint_analytic hF1 hT2
  have hT2A : f1ZIsAnalytic m U (f1ZProd 0 m T2 A) := by
    simpa [zero_add] using h4c2d_f1ZProd_analytic hF1 hT2 hA
  have hT12 := h4c2d_f1ZProd0_analytic hF1 hT1 hT2
  have h1 : f1ZEqOn U (f1ZProd 0 m T1 (f1ZProd m 0 (f1ZProd 0 m T2 A) (f1ZAdjoint 0 T2)))
      (f1ZProd m 0 (f1ZProd 0 m T1 (f1ZProd 0 m T2 A)) (f1ZAdjoint 0 T2)) := by
    have h := h4c2d_f1ZProd_assoc hF1 hT1 hT2A hT2s
    simpa [zero_add, add_zero] using h4c2d_f1ZEqOn_symm h
  have h2 : f1ZEqOn U (f1ZProd 0 m T1 (f1ZProd 0 m T2 A)) (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A) := by
    have h := h4c2d_f1ZProd_assoc hF1 hT1 hT2 hA
    simpa [zero_add] using h4c2d_f1ZEqOn_symm h
  have h3 := h4c2d_f1ZProd_congr_left hUo m 0
    (h4c2d_f1ZEqOn_trans h1 (h4c2d_f1ZProd_congr_left hUo m 0 h2 (f1ZAdjoint 0 T2)))
    (f1ZAdjoint 0 T1)
  have hT12A : f1ZIsAnalytic m U (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A) := by
    simpa [zero_add] using h4c2d_f1ZProd_analytic hF1 hT12 hA
  have h4 : f1ZEqOn U
      (f1ZProd m 0 (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A) (f1ZAdjoint 0 T2)) (f1ZAdjoint 0 T1))
      (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A) (f1ZProd 0 0 (f1ZAdjoint 0 T2) (f1ZAdjoint 0 T1))) := by
    simpa [add_zero] using h4c2d_f1ZProd_assoc hF1 hT12A hT2s hT1s
  have h5 := h4c2d_f1ZProd_congr_right hUo m 0 (f1ZProd 0 m (f1ZProd 0 0 T1 T2) A)
    (h4c2d_f1ZEqOn_symm (h4c2d_f1ZAdjoint_prod0 hF1 hT1 hT2))
  exact h4c2d_f1ZEqOn_trans h3 (h4c2d_f1ZEqOn_trans h4 h5)

private lemma h4c2d_g5Ad_map (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U V : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    {m : ℤ} {T A : F1ZSym}
    (hLoc : f1IsLocalOpMap U V φ E) (hT : f1ZIsAnalytic 0 U T) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn V (φ (g5Ad T m A)) (g5Ad (φ T) m (φ A)) := by
  have hTA : f1ZIsAnalytic m U (f1ZProd 0 m T A) := by
    simpa [zero_add] using h4c2d_f1ZProd_analytic hF1 hT hA
  have hTs : f1ZIsAnalytic 0 U (f1ZAdjoint 0 T) := h4c2d_f1ZAdjoint_analytic hF1 hT
  have hVo : IsOpen V := (hLoc.2.2.2.2.1 0 T hT).1.2.1
  have h1 := hLoc.2.2.2.2.2.1 m 0 (f1ZProd 0 m T A) (f1ZAdjoint 0 T) hTA hTs
  have h2 := hLoc.2.2.2.2.2.1 0 m T A hT hA
  have h3 := hLoc.2.2.2.2.2.2 0 T hT
  exact h4c2d_f1ZEqOn_trans h1 (h4c2d_f1ZProd_congr hVo m 0 h2 h3)

/-! ### 2. Clause (1): Antilinear Conjugation Functoriality -/

private lemma h4c2d_f1ZConj_unitary (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary (f1ConjPhaseSet U) (f1ZConj P) := by
  have hPa := hC2a.2.1.1 0 U P hP.1
  have hUco : IsOpen (f1ConjPhaseSet U) := hPa.2.1
  have hPsU := h4c2d_f1ZAdjoint_analytic hF1 hP.1
  refine ⟨hPa, hC2a.2.1.2.1 U P hP.2.1, ?_, ?_⟩
  · have h1 := h4c2d_f1ZProd_congr_left hUco 0 0
      (h4c2d_f1ZEqOn_symm (hC2a.2.1.2.2.2.1 U 0 P hP.1)) (f1ZConj P)
    have h2 := h4c2d_f1ZEqOn_symm (hC2a.2.1.2.2.1 U 0 0 (f1ZAdjoint 0 P) P hPsU hP.1)
    have h3 : f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZProd 0 0 (f1ZAdjoint 0 P) P)) f1ZOne := by
      rw [← h4c2d_f1ZConj_one]; exact h4c2d_f1ZConj_eqOn hP.2.2.1
    exact h4c2d_f1ZEqOn_trans h1 (h4c2d_f1ZEqOn_trans h2 h3)
  · have h1 := h4c2d_f1ZProd_congr_right hUco 0 0 (f1ZConj P)
      (h4c2d_f1ZEqOn_symm (hC2a.2.1.2.2.2.1 U 0 P hP.1))
    have h2 := h4c2d_f1ZEqOn_symm (hC2a.2.1.2.2.1 U 0 0 P (f1ZAdjoint 0 P) hP.1 hPsU)
    have h3 : f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (f1ZProd 0 0 P (f1ZAdjoint 0 P))) f1ZOne := by
      rw [← h4c2d_f1ZConj_one]; exact h4c2d_f1ZConj_eqOn hP.2.2.2
    exact h4c2d_f1ZEqOn_trans h1 (h4c2d_f1ZEqOn_trans h2 h3)

private lemma h4c2d_f1ZConj_g5Ad (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {U : Set F1PhasePt} {m : ℤ} {T P : F1ZSym}
    (hT : f1ZIsAnalytic 0 U T) (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (g5Ad T m P)) (g5Ad (f1ZConj T) m (f1ZConj P)) := by
  have hUco : IsOpen (f1ConjPhaseSet U) := (hC2a.2.1.1 0 U T hT).2.1
  have hTP : f1ZIsAnalytic m U (f1ZProd 0 m T P) := by
    simpa [zero_add] using h4c2d_f1ZProd_analytic hF1 hT hP
  have hTs := h4c2d_f1ZAdjoint_analytic hF1 hT
  have h1 := hC2a.2.1.2.2.1 U m 0 (f1ZProd 0 m T P) (f1ZAdjoint 0 T) hTP hTs
  have h2 := hC2a.2.1.2.2.1 U 0 m T P hT hP
  have h3 := hC2a.2.1.2.2.2.1 U 0 T hT
  exact h4c2d_f1ZEqOn_trans h1 (h4c2d_f1ZProd_congr hUco m 0 h2 h3)

private def h4c2d_conjH3Pt (qt : H3ModPt) : H3ModPt :=
  (![star (qt.1 1), star (qt.1 0)], star qt.2)

private lemma h4c2d_conjH3Pt_add (a b : H3ModPt) :
    h4c2d_conjH3Pt (a + b) = h4c2d_conjH3Pt a + h4c2d_conjH3Pt b :=
  Prod.ext (funext fun j => by fin_cases j <;> simp [h4c2d_conjH3Pt]) (star_add _ _)

private lemma h4c2d_conjH3Pt_smul (s : ℂ) (a : H3ModPt) :
    h4c2d_conjH3Pt (s • a) = star s • h4c2d_conjH3Pt a :=
  Prod.ext (funext fun j => by fin_cases j <;> simp [h4c2d_conjH3Pt, star_mul']) (star_mul' _ _)

private lemma h4c2d_conjH3Pt_norm (v : H3ModPt) : ‖h4c2d_conjH3Pt v‖ = ‖v‖ := by
  have hq : ∀ w : H3ModQ, ‖(![star (w 1), star (w 0)] : H3ModQ)‖ ≤ ‖w‖ := fun w => by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j; fin_cases j
    · simpa [norm_star] using norm_le_pi_norm w 1
    · simpa [norm_star] using norm_le_pi_norm w 0
  have hq_eq : ‖(![star (v.1 1), star (v.1 0)] : H3ModQ)‖ = ‖v.1‖ :=
    le_antisymm (hq v.1) (by
      have h1 := hq ![star (v.1 1), star (v.1 0)]
      have heq : (![star ((![star (v.1 1), star (v.1 0)] : H3ModQ) 1),
          star ((![star (v.1 1), star (v.1 0)] : H3ModQ) 0)] : H3ModQ) = v.1 :=
        funext fun j => by fin_cases j <;> simp
      rwa [heq] at h1)
  rw [Prod.norm_def, Prod.norm_def]
  simp only [h4c2d_conjH3Pt, hq_eq, norm_star]

private lemma h4c2d_continuous_conjH3Pt : Continuous h4c2d_conjH3Pt :=
  (continuous_pi fun j => by
    fin_cases j
    · exact continuous_star.comp ((continuous_apply 1).comp continuous_fst)
    · exact continuous_star.comp ((continuous_apply 0).comp continuous_fst)).prodMk
    (continuous_star.comp continuous_snd)

private lemma h4c2d_conjH3_diffAt {f : H3ModPt → ℂ} {qt : H3ModPt}
    (hf : AnalyticAt ℂ f (h4c2d_conjH3Pt qt)) :
    DifferentiableAt ℂ (fun p => star (f (h4c2d_conjH3Pt p))) qt := by
  let L0 := fderiv ℂ f (h4c2d_conjH3Pt qt)
  let Lc : H3ModPt →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => star (L0 (h4c2d_conjH3Pt v))
        map_add' := fun a b => by rw [h4c2d_conjH3Pt_add, map_add, star_add]
        map_smul' := fun s a => by
          rw [h4c2d_conjH3Pt_smul, map_smul, smul_eq_mul, star_mul', star_star]; rfl }
  have hfd : HasFDerivAt (fun p => star (f (h4c2d_conjH3Pt p))) Lc qt := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.differentiableAt.hasFDerivAt
    have hzero : h4c2d_conjH3Pt 0 = 0 :=
      Prod.ext (funext fun j => by fin_cases j <;> simp [h4c2d_conjH3Pt]) (star_zero _)
    have htend : Filter.Tendsto h4c2d_conjH3Pt (𝓝 0) (𝓝 0) := by
      have h := (h4c2d_continuous_conjH3Pt.continuousAt (x := (0 : H3ModPt))).tendsto
      rwa [hzero] at h
    have h0' := h0.comp_tendsto htend
    rw [Asymptotics.isLittleO_iff] at h0' ⊢
    intro c hc
    filter_upwards [h0' hc] with h hh
    have hnorm : ‖star (f (h4c2d_conjH3Pt (qt + h))) - star (f (h4c2d_conjH3Pt qt)) - Lc h‖ =
        ‖f (h4c2d_conjH3Pt qt + h4c2d_conjH3Pt h) - f (h4c2d_conjH3Pt qt) - L0 (h4c2d_conjH3Pt h)‖ := by
      rw [h4c2d_conjH3Pt_add]
      change ‖star (f (h4c2d_conjH3Pt qt + h4c2d_conjH3Pt h)) - star (f (h4c2d_conjH3Pt qt)) -
          star (L0 (h4c2d_conjH3Pt h))‖ = _
      rw [← star_sub, ← star_sub, norm_star]
    rw [hnorm, ← h4c2d_conjH3Pt_norm h]
    exact hh
  exact hfd.differentiableAt

private lemma h4c2d_opModSecConj_analytic (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d (opConjModDom W) (opModSecConj v) := by
  have hEqH3 : opModToH3Set (opConjModDom W) = h4c2d_conjH3Pt ⁻¹' opModToH3Set W := by
    ext qt; simp [opModToH3Set, opConjModDom, conjAngular, h4c2d_conjH3Pt]
  have hWo : IsOpen (opModToH3Set (opConjModDom W)) := by
    rw [hEqH3]; exact hv.2.1.preimage h4c2d_continuous_conjH3Pt
  refine ⟨fun k hk z hz => by
      change star (v k (conjAngular z.1) (star z.2)) = 0
      rw [hv.1 k hk (conjAngular z.1, star z.2) hz]; exact star_zero _,
    hWo,
    fun qt hqt c hc => by
      rw [hEqH3] at hqt ⊢
      have h1 := hv.2.2.1 (h4c2d_conjH3Pt qt) hqt (star c) (by simpa using hc)
      simpa only [Set.mem_preimage, h4c2d_conjH3Pt, star_mul'] using h1,
    fun qt hqt => by
      rw [hEqH3] at hqt
      have h1 := hv.2.2.2.1 (h4c2d_conjH3Pt qt) hqt
      simpa [h4c2d_conjH3Pt] using h1,
    fun r => ⟨hC2a.1.1 _ _ _ hWo fun qt hqt => by
        rw [hEqH3] at hqt
        exact (h4c2d_conjH3_diffAt ((hv.2.2.2.2.1 r).1 _ hqt)).differentiableWithinAt,
      fun qt hqt c hc => by
        rw [hEqH3] at hqt
        have hstep := (hv.2.2.2.2.1 r).2 (h4c2d_conjH3Pt qt) hqt (star c) (by simpa using hc)
        change star (h3ModPiece (opModToH3Form d v) r ((h4c2d_conjH3Pt qt).1, star (c * qt.2))) = _
        rw [star_mul']
        change star (h3ModPiece (opModToH3Form d v) r ((h4c2d_conjH3Pt qt).1, star c * (h4c2d_conjH3Pt qt).2)) = _
        rw [hstep, star_mul', star_zpow₀, star_star]; rfl⟩,
    fun K hKc hKW => by
      have hKc' : IsCompact (h4c2d_conjH3Pt '' K) := hKc.image h4c2d_continuous_conjH3Pt
      have hKW' : h4c2d_conjH3Pt '' K ⊆ opModToH3Set W := by
        rintro _ ⟨qt, hqt, rfl⟩; have h1 := hKW hqt; rw [hEqH3] at h1; exact h1
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 _ hKc' hKW'
      exact ⟨M, A, hM, hA, fun r qt hqt => by
        change ‖star (opModToH3Form d v r (h4c2d_conjH3Pt qt).1 (h4c2d_conjH3Pt qt).2)‖ ≤ _
        rw [norm_star]; exact hbd r (h4c2d_conjH3Pt qt) ⟨qt, hqt, rfl⟩⟩⟩

private lemma h4c2d_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  funext idx; simp [LorentzWavePair.sigma]

private lemma h4c2d_conjOpTuple_modAct0 {ι : Type} (O : IndependentOperatorTuple ι)
    (i : ι) (P : F1ZSym) (v : OpModSec) :
    (conjOpTuple O).modAct 0 i P v =
      opModSecConj (O.modAct 0 i (f1ZConj P) (opModSecConj v)) := by
  simp [conjOpTuple, h4c2d_sigma_zero]

/-! ### 3. Clause (2): Unconditional Operator Real-Structure Transport & Overlap Descent -/

private lemma h4c2d_op_transport_square (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (U1 U1c U2 : Set F1PhasePt)
    (ΦJ1 ΦJ1c Φk ΦkInv : F1PhasePt → F1PhasePt)
    (J1 J1_c k kInv k_c k_cInv : F1ZSym → F1ZSym) (Z1 U_c V : F1ZSym)
    (hΦJ1c : Set.MapsTo ΦJ1c U1 (f1ConjPhaseSet U1c))
    (hΦk : Set.MapsTo Φk U2 U1)
    (hJ1 : f1IsLocalOpMap (f1ConjPhaseSet U1) U1c J1 (fun f q => f (ΦJ1 q)))
    (hJ1c : f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 J1_c (fun f q => f (ΦJ1c q)))
    (hk : f1IsLocalOpMap U1 U2 k (fun f q => f (Φk q)))
    (hkInv : f1IsLocalOpMap U2 U1 kInv (fun f q => f (ΦkInv q)))
    (hZ1 : g5IsNormalizedUnitary U1 Z1)
    (hUc : g5IsNormalizedUnitary U1c U_c)
    (hV : g5IsNormalizedUnitary U2 V)
    (hSq1 : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U1 P →
      f1ZEqOn U1 (J1_c (f1ZConj (J1 (f1ZConj P)))) (g5Ad Z1 m P))
    (hRTc : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U1c Q →
      f1ZEqOn U1c (k_cInv (k_c Q)) (g5Ad U_c m Q))
    (hRTk : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2 P →
      f1ZEqOn U2 (k (kInv P)) (g5Ad V m P)) :
    let J2 : F1ZSym → F1ZSym := fun P => k_c (J1 (f1ZConj (kInv (f1ZConj P))))
    let J2_c : F1ZSym → F1ZSym := fun P => k (J1_c (f1ZConj (k_cInv (f1ZConj P))))
    let Z2 : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) V
    g5IsNormalizedUnitary U2 Z2 ∧
    ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2 P →
      f1ZEqOn U2 (J2_c (f1ZConj (J2 (f1ZConj P)))) (g5Ad Z2 m P) := by
  dsimp only
  have hU2o : IsOpen U2 := hV.1.2.1
  have hU2c : f1IsConic U2 := hV.1.2.2.1
  have hUc_bar : g5IsNormalizedUnitary (f1ConjPhaseSet U1c) (f1ZConj U_c) :=
    h4c2d_f1ZConj_unitary hF1 hC2a hUc
  have hJ1c_Uc : g5IsNormalizedUnitary U1 (J1_c (f1ZConj U_c)) :=
    h4c2d_unitary_map hF1 hJ1c hΦJ1c hUc_bar
  have hk_J1c_Uc : g5IsNormalizedUnitary U2 (k (J1_c (f1ZConj U_c))) :=
    h4c2d_unitary_map hF1 hk hΦk hJ1c_Uc
  have hk_Z1 : g5IsNormalizedUnitary U2 (k Z1) :=
    h4c2d_unitary_map hF1 hk hΦk hZ1
  have hZ2_u : g5IsNormalizedUnitary U2
      (f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) V) :=
    h4c2d_unitary_mul hF1 (h4c2d_unitary_mul hF1 hk_J1c_Uc hk_Z1) hV
  refine ⟨hZ2_u, ?_⟩
  intro m P hP
  have hkInvP : f1ZIsAnalytic m U1 (kInv P) := (hkInv.2.2.2.2.1 m P hP).1
  have hbar_kInvP : f1ZIsAnalytic m (f1ConjPhaseSet U1) (f1ZConj (kInv P)) :=
    hC2a.2.1.1 m U1 _ hkInvP
  have hQ : f1ZIsAnalytic m U1c (J1 (f1ZConj (kInv P))) := (hJ1.2.2.2.2.1 m _ hbar_kInvP).1
  -- Step 1: cancel `f1ZConj (f1ZConj _)` inside `J2_c (f1ZConj (J2 (f1ZConj P)))`.
  have hStep1 : f1ZEqOn U1c
      (k_cInv (k_c (J1 (f1ZConj (kInv P)))))
      (g5Ad U_c m (J1 (f1ZConj (kInv P)))) := hRTc m _ hQ
  -- Step 2: apply `f1ZConj` on `f1ConjPhaseSet U1c`.
  have hStep2 : f1ZEqOn (f1ConjPhaseSet U1c)
      (f1ZConj (k_cInv (k_c (J1 (f1ZConj (kInv P))))))
      (g5Ad (f1ZConj U_c) m (f1ZConj (J1 (f1ZConj (kInv P))))) :=
    h4c2d_f1ZEqOn_trans (h4c2d_f1ZConj_eqOn hStep1) (h4c2d_f1ZConj_g5Ad hF1 hC2a hUc.1 hQ)
  -- Step 3: apply `J1_c` on `U1`.
  have hQbar : f1ZIsAnalytic m (f1ConjPhaseSet U1c) (f1ZConj (J1 (f1ZConj (kInv P)))) :=
    hC2a.2.1.1 m U1c _ hQ
  have hStep3a : f1ZEqOn U1
      (J1_c (f1ZConj (k_cInv (k_c (J1 (f1ZConj (kInv P)))))))
      (g5Ad (J1_c (f1ZConj U_c)) m (J1_c (f1ZConj (J1 (f1ZConj (kInv P)))))) :=
    h4c2d_f1ZEqOn_trans (hJ1c.1 _ _ hStep2) (h4c2d_g5Ad_map hF1 hJ1c hUc_bar.1 hQbar)
  have hU1o := hZ1.1.2.1
  have hU1c_con := hZ1.1.2.2.1
  have hStep3b : f1ZEqOn U1
      (g5Ad (J1_c (f1ZConj U_c)) m (J1_c (f1ZConj (J1 (f1ZConj (kInv P))))))
      (g5Ad (J1_c (f1ZConj U_c)) m (g5Ad Z1 m (kInv P))) :=
    h4c2d_g5Ad_congr_right hU1o hU1c_con _ m (hSq1 m _ hkInvP)
  have hStep3 : f1ZEqOn U1
      (J1_c (f1ZConj (k_cInv (k_c (J1 (f1ZConj (kInv P)))))))
      (g5Ad (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1) m (kInv P)) :=
    h4c2d_f1ZEqOn_trans hStep3a
      (h4c2d_f1ZEqOn_trans hStep3b (h4c2d_g5Ad_comp hF1 hJ1c_Uc.1 hZ1.1 hkInvP))
  -- Step 4: apply `k` on `U2`.
  have hStep4a : f1ZEqOn U2
      (k (J1_c (f1ZConj (k_cInv (k_c (J1 (f1ZConj (kInv P))))))))
      (g5Ad (k (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1)) m (k (kInv P))) :=
    h4c2d_f1ZEqOn_trans (hk.1 _ _ hStep3)
      (h4c2d_g5Ad_map hF1 hk (h4c2d_f1ZProd0_analytic hF1 hJ1c_Uc.1 hZ1.1) hkInvP)
  have hStep4b : f1ZEqOn U2
      (g5Ad (k (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1)) m (k (kInv P)))
      (g5Ad (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) m (g5Ad V m P)) :=
    h4c2d_g5Ad_congr hU2o hU2c m
      (hk.2.2.2.2.2.1 0 0 _ _ hJ1c_Uc.1 hZ1.1) (hRTk m P hP)
  have hStep4c : f1ZEqOn U2
      (g5Ad (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) m (g5Ad V m P))
      (g5Ad (f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) V) m P) :=
    h4c2d_g5Ad_comp hF1 (h4c2d_f1ZProd0_analytic hF1 hk_J1c_Uc.1 hk_Z1.1) hV.1 hP
  have hFinal := h4c2d_f1ZEqOn_trans hStep4a (h4c2d_f1ZEqOn_trans hStep4b hStep4c)
  -- Match double conjugations literally.
  simpa only [h4c2d_f1ZConj_invol] using hFinal

private lemma h4c2d_op_transport_literal_square (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (U1 U1c U2 U2c : Set F1PhasePt)
    (ΦJ1 ΦJ1c Φk ΦkInv Φkc : F1PhasePt → F1PhasePt)
    (J1 J1_c k kInv k_c k_cInv : F1ZSym → F1ZSym) (Z1 Z1_c : F1ZSym)
    (hΦJ1c : Set.MapsTo ΦJ1c U1 (f1ConjPhaseSet U1c))
    (hΦk : Set.MapsTo Φk U2 U1)
    (hΦkc : Set.MapsTo Φkc U2c U1c)
    (hJ1 : f1IsLocalOpMap (f1ConjPhaseSet U1) U1c J1 (fun f q => f (ΦJ1 q)))
    (hJ1c : f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 J1_c (fun f q => f (ΦJ1c q)))
    (hk : f1IsLocalOpMap U1 U2 k (fun f q => f (Φk q)))
    (hkInv : f1IsLocalOpMap U2 U1 kInv (fun f q => f (ΦkInv q)))
    (hkc : f1IsLocalOpMap U1c U2c k_c (fun f q => f (Φkc q)))
    (hSq1 : g5SatisfiesRealSquare U1 U1 U1c J1 J1_c Z1 Z1_c)
    (hRTc : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U1c Q → f1ZEqOn U1c (k_cInv (k_c Q)) Q)
    (hRTk : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2 P → f1ZEqOn U2 (k (kInv P)) P)
    (hRTkInv : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U1 Q → f1ZEqOn U1 (kInv (k Q)) Q) :
    let J2 : F1ZSym → F1ZSym := fun P => k_c (J1 (f1ZConj (kInv (f1ZConj P))))
    let J2_c : F1ZSym → F1ZSym := fun P => k (J1_c (f1ZConj (k_cInv (f1ZConj P))))
    g5SatisfiesRealSquare U2 U2 U2c J2 J2_c (k Z1) (k_c Z1_c) := by
  dsimp only
  have hkZ1 := h4c2d_unitary_map hF1 hk hΦk hSq1.1
  have hkcZ1c := h4c2d_unitary_map hF1 hkc hΦkc hSq1.2.1
  have hU1co : IsOpen U1c := hSq1.2.1.1.2.1
  have hU1cc : f1IsConic U1c := hSq1.2.1.1.2.2.1
  have hU2o : IsOpen U2 := hkZ1.1.2.1
  have hU2c : f1IsConic U2 := hkZ1.1.2.2.1
  have h1_U1c := h4c2d_unitary_one hF1 hU1co hU1cc
  have h1_U2 := h4c2d_unitary_one hF1 hU2o hU2c
  have hMain := h4c2d_op_transport_square hF1 hC2a U1 U1c U2
    ΦJ1 ΦJ1c Φk ΦkInv J1 J1_c k kInv k_c k_cInv Z1 f1ZOne f1ZOne
    hΦJ1c hΦk hJ1 hJ1c hk hkInv hSq1.1 h1_U1c h1_U2 hSq1.2.2.1
    (fun m Q hQ => h4c2d_f1ZEqOn_trans (hRTc m Q hQ) (h4c2d_f1ZEqOn_symm (h4c2d_g5Ad_one hF1 hQ)))
    (fun m P hP => h4c2d_f1ZEqOn_trans (hRTk m P hP) (h4c2d_f1ZEqOn_symm (h4c2d_g5Ad_one hF1 hP)))
  have hZ2_eq : f1ZEqOn U2
      (f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj f1ZOne))) (k Z1)) f1ZOne) (k Z1) := by
    have hJ1c_1 : f1ZEqOn U1 (J1_c (f1ZConj f1ZOne)) f1ZOne := by
      rw [h4c2d_f1ZConj_one]; exact hJ1c.2.1
    have hk_1 : f1ZEqOn U2 (k (J1_c (f1ZConj f1ZOne))) f1ZOne :=
      h4c2d_f1ZEqOn_trans (hk.1 _ _ hJ1c_1) hk.2.1
    have hLeft : f1ZEqOn U2 (f1ZProd 0 0 (k (J1_c (f1ZConj f1ZOne))) (k Z1)) (k Z1) :=
      h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_left hU2o 0 0 hk_1 (k Z1))
        (h4c2d_f1ZProd_one_left hF1 hkZ1.1)
    exact h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_left hU2o 0 0 hLeft f1ZOne)
      (h4c2d_f1ZProd_one_right hF1 hkZ1.1)
  refine ⟨hkZ1, hkcZ1c, ?_, ?_⟩
  · intro m P hP
    exact h4c2d_f1ZEqOn_trans (hMain.2 m P hP) (h4c2d_g5Ad_congr_left hU2o hU2c hZ2_eq m P)
  · have h1 : f1ZEqOn U1 (kInv (f1ZConj (f1ZConj (k Z1)))) Z1 := by
      rw [h4c2d_f1ZConj_invol]; exact hRTkInv 0 Z1 hSq1.1.1
    have h2 : f1ZEqOn (f1ConjPhaseSet U1) (f1ZConj (kInv (f1ZConj (f1ZConj (k Z1))))) (f1ZConj Z1) :=
      h4c2d_f1ZConj_eqOn h1
    have h3 : f1ZEqOn U1c (J1 (f1ZConj (kInv (f1ZConj (f1ZConj (k Z1)))))) Z1_c :=
      h4c2d_f1ZEqOn_trans (hJ1.1 _ _ h2) hSq1.2.2.2
    exact hkc.1 _ _ h3

private lemma h4c2d_op_transport_overlap (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (U2_j U1_j U1_i U1_cj U1_ci U2_cj U2_ci : Set F1PhasePt)
    (Φ_o1 Φ_o1c Φ_o2c Φ_kj Φ_J1i Φ_J1j Φ_kci Φ_kcj : F1PhasePt → F1PhasePt)
    (phi2_ij phi1_ij phi1_cicj phi2_cicj kInv_i kInv_j J1_i J1_j k_ci k_cj : F1ZSym → F1ZSym)
    (uTi uT1 uTk : F1ZSym)
    (hΦJ1i : Set.MapsTo Φ_J1i U1_ci (f1ConjPhaseSet U1_i))
    (hΦkci : Set.MapsTo Φ_kci U2_ci U1_ci)
    (hphi1 : f1IsLocalOpMap U1_j U1_i phi1_ij (fun f q => f (Φ_o1 q)))
    (hphi1c : f1IsLocalOpMap U1_cj U1_ci phi1_cicj (fun f q => f (Φ_o1c q)))
    (hphi2c : f1IsLocalOpMap U2_cj U2_ci phi2_cicj (fun f q => f (Φ_o2c q)))
    (hkj : f1IsLocalOpMap U2_j U1_j kInv_j (fun f q => f (Φ_kj q)))
    (hJ1i : f1IsLocalOpMap (f1ConjPhaseSet U1_i) U1_ci J1_i (fun f q => f (Φ_J1i q)))
    (hJ1j : f1IsLocalOpMap (f1ConjPhaseSet U1_j) U1_cj J1_j (fun f q => f (Φ_J1j q)))
    (hkci : f1IsLocalOpMap U1_ci U2_ci k_ci (fun f q => f (Φ_kci q)))
    (hkcj : f1IsLocalOpMap U1_cj U2_cj k_cj (fun f q => f (Φ_kcj q)))
    (huTi : g5IsNormalizedUnitary U1_i uTi)
    (huT1 : g5IsNormalizedUnitary U1_ci uT1)
    (huTk : g5IsNormalizedUnitary U2_ci uTk)
    (hOv_ki : ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m U2_j P →
      f1ZEqOn U1_i (kInv_i (phi2_ij P)) (g5Ad uTi m (phi1_ij (kInv_j P))))
    (hOv_J1 : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m (f1ConjPhaseSet U1_j) Q →
      f1ZEqOn U1_ci (J1_i (f1ZConj (phi1_ij (f1ZConj Q)))) (g5Ad uT1 m (phi1_cicj (J1_j Q))))
    (hOv_kc : ∀ (m : ℤ) (R : F1ZSym), f1ZIsAnalytic m U1_cj R →
      f1ZEqOn U2_ci (k_ci (phi1_cicj R)) (g5Ad uTk m (phi2_cicj (k_cj R)))) :
    let J2_i : F1ZSym → F1ZSym := fun P => k_ci (J1_i (f1ZConj (kInv_i (f1ZConj P))))
    let J2_j : F1ZSym → F1ZSym := fun P => k_cj (J1_j (f1ZConj (kInv_j (f1ZConj P))))
    let T2 : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (k_ci (J1_i (f1ZConj uTi))) (k_ci uT1)) uTk
    g5IsNormalizedUnitary U2_ci T2 ∧
    ∀ (m : ℤ) (P : F1ZSym), f1ZIsAnalytic m (f1ConjPhaseSet U2_j) P →
      f1ZEqOn U2_ci (J2_i (f1ZConj (phi2_ij (f1ZConj P)))) (g5Ad T2 m (phi2_cicj (J2_j P))) := by
  dsimp only
  have hU2cio : IsOpen U2_ci := huTk.1.2.1
  have hU2cic : f1IsConic U2_ci := huTk.1.2.2.1
  have huTi_bar : g5IsNormalizedUnitary (f1ConjPhaseSet U1_i) (f1ZConj uTi) :=
    h4c2d_f1ZConj_unitary hF1 hC2a huTi
  have hJ1i_uTi : g5IsNormalizedUnitary U1_ci (J1_i (f1ZConj uTi)) :=
    h4c2d_unitary_map hF1 hJ1i hΦJ1i huTi_bar
  have hkci_J1i_uTi : g5IsNormalizedUnitary U2_ci (k_ci (J1_i (f1ZConj uTi))) :=
    h4c2d_unitary_map hF1 hkci hΦkci hJ1i_uTi
  have hkci_uT1 : g5IsNormalizedUnitary U2_ci (k_ci uT1) :=
    h4c2d_unitary_map hF1 hkci hΦkci huT1
  have hT2_u : g5IsNormalizedUnitary U2_ci
      (f1ZProd 0 0 (f1ZProd 0 0 (k_ci (J1_i (f1ZConj uTi))) (k_ci uT1)) uTk) :=
    h4c2d_unitary_mul hF1 (h4c2d_unitary_mul hF1 hkci_J1i_uTi hkci_uT1) huTk
  refine ⟨hT2_u, ?_⟩
  intro m P hP
  have hPbar : f1ZIsAnalytic m U2_j (f1ZConj P) := by
    have h := hC2a.2.1.1 m (f1ConjPhaseSet U2_j) P hP
    rwa [h4c2d_f1ConjPhaseSet_invol] at h
  have hkj_Pbar : f1ZIsAnalytic m U1_j (kInv_j (f1ZConj P)) := (hkj.2.2.2.2.1 m _ hPbar).1
  have hphi1_kj : f1ZIsAnalytic m U1_i (phi1_ij (kInv_j (f1ZConj P))) :=
    (hphi1.2.2.2.2.1 m _ hkj_Pbar).1
  have hQ : f1ZIsAnalytic m (f1ConjPhaseSet U1_j) (f1ZConj (kInv_j (f1ZConj P))) :=
    hC2a.2.1.1 m U1_j _ hkj_Pbar
  have hR : f1ZIsAnalytic m U1_cj (J1_j (f1ZConj (kInv_j (f1ZConj P)))) :=
    (hJ1j.2.2.2.2.1 m _ hQ).1
  have hphi1c_R : f1ZIsAnalytic m U1_ci (phi1_cicj (J1_j (f1ZConj (kInv_j (f1ZConj P))))) :=
    (hphi1c.2.2.2.2.1 m _ hR).1
  have hkcj_R : f1ZIsAnalytic m U2_cj (k_cj (J1_j (f1ZConj (kInv_j (f1ZConj P))))) :=
    (hkcj.2.2.2.2.1 m _ hR).1
  have hphi2c_kcj : f1ZIsAnalytic m U2_ci (phi2_cicj (k_cj (J1_j (f1ZConj (kInv_j (f1ZConj P)))))) :=
    (hphi2c.2.2.2.2.1 m _ hkcj_R).1
  -- Step 1: `kInv_i (phi2_ij (f1ZConj P)) = Ad(uTi) (phi1_ij (kInv_j (f1ZConj P)))` on `U1_i`.
  have h1 := hOv_ki m (f1ZConj P) hPbar
  -- Step 2: apply `f1ZConj` on `f1ConjPhaseSet U1_i`.
  have h2 : f1ZEqOn (f1ConjPhaseSet U1_i)
      (f1ZConj (kInv_i (phi2_ij (f1ZConj P))))
      (g5Ad (f1ZConj uTi) m (f1ZConj (phi1_ij (kInv_j (f1ZConj P))))) :=
    h4c2d_f1ZEqOn_trans (h4c2d_f1ZConj_eqOn h1) (h4c2d_f1ZConj_g5Ad hF1 hC2a huTi.1 hphi1_kj)
  -- Step 3: apply `J1_i` on `U1_ci`, using `hOv_J1`.
  have h3a : f1ZEqOn U1_ci
      (J1_i (f1ZConj (kInv_i (phi2_ij (f1ZConj P)))))
      (g5Ad (J1_i (f1ZConj uTi)) m (J1_i (f1ZConj (phi1_ij (kInv_j (f1ZConj P)))))) :=
    h4c2d_f1ZEqOn_trans (hJ1i.1 _ _ h2)
      (h4c2d_g5Ad_map hF1 hJ1i huTi_bar.1 (hC2a.2.1.1 m U1_i _ hphi1_kj))
  have h3b : f1ZEqOn U1_ci
      (J1_i (f1ZConj (phi1_ij (kInv_j (f1ZConj P)))))
      (g5Ad uT1 m (phi1_cicj (J1_j (f1ZConj (kInv_j (f1ZConj P)))))) := by
    have h := hOv_J1 m (f1ZConj (kInv_j (f1ZConj P))) hQ
    simpa only [h4c2d_f1ZConj_invol] using h
  have hU1cio := huT1.1.2.1
  have hU1cic := huT1.1.2.2.1
  have h3 : f1ZEqOn U1_ci
      (J1_i (f1ZConj (kInv_i (phi2_ij (f1ZConj P)))))
      (g5Ad (f1ZProd 0 0 (J1_i (f1ZConj uTi)) uT1) m
        (phi1_cicj (J1_j (f1ZConj (kInv_j (f1ZConj P)))))) :=
    h4c2d_f1ZEqOn_trans h3a
      (h4c2d_f1ZEqOn_trans (h4c2d_g5Ad_congr_right hU1cio hU1cic _ m h3b)
        (h4c2d_g5Ad_comp hF1 hJ1i_uTi.1 huT1.1 hphi1c_R))
  -- Step 4: apply `k_ci` on `U2_ci`, using `hOv_kc`.
  have h4a : f1ZEqOn U2_ci
      (k_ci (J1_i (f1ZConj (kInv_i (phi2_ij (f1ZConj P))))))
      (g5Ad (k_ci (f1ZProd 0 0 (J1_i (f1ZConj uTi)) uT1)) m
        (k_ci (phi1_cicj (J1_j (f1ZConj (kInv_j (f1ZConj P))))))) :=
    h4c2d_f1ZEqOn_trans (hkci.1 _ _ h3)
      (h4c2d_g5Ad_map hF1 hkci (h4c2d_f1ZProd0_analytic hF1 hJ1i_uTi.1 huT1.1) hphi1c_R)
  have h4b : f1ZEqOn U2_ci
      (g5Ad (k_ci (f1ZProd 0 0 (J1_i (f1ZConj uTi)) uT1)) m
        (k_ci (phi1_cicj (J1_j (f1ZConj (kInv_j (f1ZConj P)))))))
      (g5Ad (f1ZProd 0 0 (k_ci (J1_i (f1ZConj uTi))) (k_ci uT1)) m
        (g5Ad uTk m (phi2_cicj (k_cj (J1_j (f1ZConj (kInv_j (f1ZConj P)))))))) :=
    h4c2d_g5Ad_congr hU2cio hU2cic m
      (hkci.2.2.2.2.2.1 0 0 _ _ hJ1i_uTi.1 huT1.1) (hOv_kc m _ hR)
  have h4c : f1ZEqOn U2_ci
      (g5Ad (f1ZProd 0 0 (k_ci (J1_i (f1ZConj uTi))) (k_ci uT1)) m
        (g5Ad uTk m (phi2_cicj (k_cj (J1_j (f1ZConj (kInv_j (f1ZConj P))))))))
      (g5Ad (f1ZProd 0 0 (f1ZProd 0 0 (k_ci (J1_i (f1ZConj uTi))) (k_ci uT1)) uTk) m
        (phi2_cicj (k_cj (J1_j (f1ZConj (kInv_j (f1ZConj P))))))) :=
    h4c2d_g5Ad_comp hF1 (h4c2d_f1ZProd0_analytic hF1 hkci_J1i_uTi.1 hkci_uT1.1) huTk.1 hphi2c_kcj
  have hFinal := h4c2d_f1ZEqOn_trans h4a (h4c2d_f1ZEqOn_trans h4b h4c)
  simpa only [h4c2d_f1ZConj_invol] using hFinal

private lemma h4c2d_opModAdd_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {u v : OpModSec}
    (hu : opModIsAnalytic d W u) (hv : opModIsAnalytic d W v) :
    opModIsAnalytic d W (opModAdd u v) := by
  refine ⟨fun k hk p hp => by simp [opModAdd, hu.1 k hk p hp, hv.1 k hk p hp],
    hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨((hu.2.2.2.2.1 r).1.add (hv.2.2.2.2.1 r).1), fun qt hqt c hc => by
      change u (d - ↑r) (qt.1 0, qt.1 1) (c * qt.2) + v (d - ↑r) (qt.1 0, qt.1 1) (c * qt.2) =
        c ^ (d - ↑r) * (u (d - ↑r) (qt.1 0, qt.1 1) qt.2 + v (d - ↑r) (qt.1 0, qt.1 1) qt.2)
      have hu' : u (d - ↑r) (qt.1 0, qt.1 1) (c * qt.2) =
          c ^ (d - ↑r) * u (d - ↑r) (qt.1 0, qt.1 1) qt.2 := (hu.2.2.2.2.1 r).2 qt hqt c hc
      have hv' : v (d - ↑r) (qt.1 0, qt.1 1) (c * qt.2) =
          c ^ (d - ↑r) * v (d - ↑r) (qt.1 0, qt.1 1) qt.2 := (hv.2.2.2.2.1 r).2 qt hqt c hc
      rw [hu', hv']; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M1, A1, hM1, hA1, hbd1⟩ := hu.2.2.2.2.2 K hKc hKW
      obtain ⟨M2, A2, hM2, hA2, hbd2⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_max_of_lt_left hA1, fun r qt hqt => ?_⟩
      change ‖u (d - ↑r) (qt.1 0, qt.1 1) qt.2 + v (d - ↑r) (qt.1 0, qt.1 1) qt.2‖ ≤ _
      have h1 := hbd1 r qt hqt
      have h2 := hbd2 r qt hqt
      have hA1' : A1 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA1.le (le_max_left _ _) r
      have hA2' : A2 ^ r ≤ (max A1 A2) ^ r := pow_le_pow_left₀ hA2.le (le_max_right _ _) r
      calc ‖u (d - ↑r) (qt.1 0, qt.1 1) qt.2 + v (d - ↑r) (qt.1 0, qt.1 1) qt.2‖
          ≤ ‖u (d - ↑r) (qt.1 0, qt.1 1) qt.2‖ + ‖v (d - ↑r) (qt.1 0, qt.1 1) qt.2‖ := norm_add_le _ _
        _ ≤ M1 * A1 ^ r * (r.factorial : ℝ) + M2 * A2 ^ r * (r.factorial : ℝ) := add_le_add h1 h2
        _ ≤ M1 * (max A1 A2) ^ r * (r.factorial : ℝ) + M2 * (max A1 A2) ^ r * (r.factorial : ℝ) :=
            add_le_add
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1' hM1) (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2' hM2) (Nat.cast_nonneg _))
        _ = (M1 + M2) * (max A1 A2) ^ r * (r.factorial : ℝ) := by ring⟩

private lemma h4c2d_opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (c : ℂ) {v : OpModSec}
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk p hp => by simp [opModSmul, hv.1 k hk p hp],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨analyticOnNhd_const.mul (hv.2.2.2.2.1 r).1, fun qt hqt s hs => by
      change c * v (d - ↑r) (qt.1 0, qt.1 1) (s * qt.2) =
        s ^ (d - ↑r) * (c * v (d - ↑r) (qt.1 0, qt.1 1) qt.2)
      have hv' : v (d - ↑r) (qt.1 0, qt.1 1) (s * qt.2) =
          s ^ (d - ↑r) * v (d - ↑r) (qt.1 0, qt.1 1) qt.2 := (hv.2.2.2.2.1 r).2 qt hqt s hs
      rw [hv']; ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * v (d - ↑r) (qt.1 0, qt.1 1) qt.2‖ ≤ _
      have h1 : ‖v (d - ↑r) (qt.1 0, qt.1 1) qt.2‖ ≤ M * A ^ r * (r.factorial : ℝ) := hbd r qt hqt
      calc ‖c * v (d - ↑r) (qt.1 0, qt.1 1) qt.2‖
          = ‖c‖ * ‖v (d - ↑r) (qt.1 0, qt.1 1) qt.2‖ := norm_mul _ _
        _ ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private def h4c2d_opModZero : OpModSec := fun _ _ _ => 0

private lemma h4c2d_opModZero_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W h4c2d_opModZero := by
  have hH3o : IsOpen (opModToH3Set W) :=
    hWo.preimage (((continuous_apply 0).comp continuous_fst).prodMk
      ((continuous_apply 1).comp continuous_fst) |>.prodMk continuous_snd)
  refine ⟨fun _ _ _ _ => rfl, hH3o, fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun _ => ⟨analyticOnNhd_const, fun _ _ _ _ => by simp [h3ModPiece, opModToH3Form, h4c2d_opModZero]⟩,
    fun _ _ _ => ⟨0, 1, le_refl 0, zero_lt_one, fun _ _ _ => by simp [opModToH3Form, h4c2d_opModZero]⟩⟩

/-! ### 4. Clause (3): Unconditional Framed Module Real-Structure Transport -/

private lemma h4c2d_mod_semi_transport (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {i ci : ι} {j cj : κ}
    {U1 U1c U2 : Set F1PhasePt}
    {W1 W1c W2 W2c : Set ((ℂ × ℂ) × ℂ)}
    {ΦJ1 ΦkInv : F1PhasePt → F1PhasePt}
    {J1 kInv k_c : F1ZSym → F1ZSym}
    {j1 FInv F_c : OpModSec → OpModSec}
    (hMod1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 0)
    (hL1 : OpModDomLiftsInto O1 0 i U1 W1)
    (hL2 : OpModDomLiftsInto O2 0 j U2 W2)
    (hJ1 : f1IsLocalOpMap (f1ConjPhaseSet U1) U1c J1 (fun f q => f (ΦJ1 q)))
    (hkInv : f1IsLocalOpMap U2 U1 kInv (fun f q => f (ΦkInv q)))
    (hj1 : h4IsOpModSemiOn (f1ConjPhaseSet U1) (opConjModDom W1) W1c
      ((conjOpTuple O1).modAct 0 i) (O1.modAct 0 ci) J1 j1)
    (hFInv : h4IsOpModSemiOn U2 W2 W1 (O2.modAct 0 j) (O1.modAct 0 i) kInv FInv)
    (hFc : h4IsOpModSemiOn U1c W1c W2c (O1.modAct 0 ci) (O2.modAct 0 cj) k_c F_c) :
    h4IsOpModSemiOn (f1ConjPhaseSet U2) (opConjModDom W2) W2c
      ((conjOpTuple O2).modAct 0 j) (O2.modAct 0 cj)
      (fun P => k_c (J1 (f1ZConj (kInv (f1ZConj P)))))
      (fun w => F_c (j1 (opModSecConj (FInv (opModSecConj w))))) := by
  have hMod1_an := hMod1.2.2.2.2.2.1
  have hMod2_an := hMod2.2.2.2.2.2.1
  have hConjW2 : ∀ d v, opModIsAnalytic d (opConjModDom W2) v → opModIsAnalytic d W2 (opModSecConj v) := by
    intro d v hv
    have h := h4c2d_opModSecConj_analytic hC2a hv
    rwa [h4c2d_opConjModDom_invol] at h
  have hConjU2 : ∀ m P, f1ZIsAnalytic m (f1ConjPhaseSet U2) P → f1ZIsAnalytic m U2 (f1ZConj P) := by
    intro m P hP
    have h := hC2a.2.1.1 m (f1ConjPhaseSet U2) P hP
    rwa [h4c2d_f1ConjPhaseSet_invol] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d m1 m2 hm1 hm2 heq
    have hm1' := hConjW2 d m1 hm1
    have hm2' := hConjW2 d m2 hm2
    have heq1 : opModEqOn W2 (opModSecConj m1) (opModSecConj m2) := by
      have h := h4c2d_opModSecConj_eqOn heq; rwa [h4c2d_opConjModDom_invol] at h
    have hF1 := hFInv.1 d _ _ hm1' hm2' heq1
    have hF1a := hFInv.2.2.2.1 d _ hm1'
    have hF2a := hFInv.2.2.2.1 d _ hm2'
    have hj1a := hj1.2.2.2.1 d _ (h4c2d_opModSecConj_analytic hC2a hF1a)
    have hj2a := hj1.2.2.2.1 d _ (h4c2d_opModSecConj_analytic hC2a hF2a)
    exact hFc.1 d _ _ hj1a hj2a
      (hj1.1 d _ _ (h4c2d_opModSecConj_analytic hC2a hF1a)
        (h4c2d_opModSecConj_analytic hC2a hF2a) (h4c2d_opModSecConj_eqOn hF1))
  · intro d m1 m2 hm1 hm2
    have hm1' := hConjW2 d m1 hm1
    have hm2' := hConjW2 d m2 hm2
    have hF1a := hFInv.2.2.2.1 d _ hm1'
    have hF2a := hFInv.2.2.2.1 d _ hm2'
    have hFadd_a := hFInv.2.2.2.1 d _ (h4c2d_opModAdd_analytic hm1' hm2')
    have hF12 := hFInv.2.1 d _ _ hm1' hm2'
    have hcb1 := h4c2d_opModSecConj_analytic hC2a hF1a
    have hcb2 := h4c2d_opModSecConj_analytic hC2a hF2a
    have hcb_add := h4c2d_opModSecConj_analytic hC2a hFadd_a
    have hEq1 : opModEqOn (opConjModDom W1)
        (opModSecConj (FInv (opModSecConj (opModAdd m1 m2))))
        (opModAdd (opModSecConj (FInv (opModSecConj m1))) (opModSecConj (FInv (opModSecConj m2)))) := by
      have h := h4c2d_opModSecConj_eqOn hF12
      rw [← h4c2d_opModSecConj_add m1 m2,
          h4c2d_opModSecConj_add (FInv (opModSecConj m1)) (FInv (opModSecConj m2))] at h
      exact h
    have hj_step : opModEqOn W1c
        (j1 (opModSecConj (FInv (opModSecConj (opModAdd m1 m2)))))
        (opModAdd (j1 (opModSecConj (FInv (opModSecConj m1))))
          (j1 (opModSecConj (FInv (opModSecConj m2))))) := by
      rw [h4c2d_opModSecConj_add] at hEq1 ⊢
      exact h4c2d_opModEqOn_trans
        (hj1.1 d _ _ hcb_add (h4c2d_opModAdd_analytic hcb1 hcb2) hEq1)
        (hj1.2.1 d _ _ hcb1 hcb2)
    have hj1a := hj1.2.2.2.1 d _ hcb1
    have hj2a := hj1.2.2.2.1 d _ hcb2
    have hj_add_a : opModIsAnalytic d W1c (j1 (opModSecConj (FInv (opModSecConj (opModAdd m1 m2))))) := by
      rw [h4c2d_opModSecConj_add]; exact hj1.2.2.2.1 d _ hcb_add
    exact h4c2d_opModEqOn_trans
      (hFc.1 d _ _ hj_add_a (h4c2d_opModAdd_analytic hj1a hj2a) hj_step)
      (hFc.2.1 d _ _ hj1a hj2a)
  · intro d c v hv
    have hv' := hConjW2 d v hv
    have hFa := hFInv.2.2.2.1 d _ hv'
    have hFs_a := hFInv.2.2.2.1 d _ (h4c2d_opModSmul_analytic (star c) hv')
    have hFs_eq := hFInv.2.2.1 d (star c) _ hv'
    have hcb := h4c2d_opModSecConj_analytic hC2a hFa
    have hcb_s := h4c2d_opModSecConj_analytic hC2a hFs_a
    have hEq1 : opModEqOn (opConjModDom W1)
        (opModSecConj (FInv (opModSecConj (opModSmul c v))))
        (opModSmul c (opModSecConj (FInv (opModSecConj v)))) := by
      rw [h4c2d_opModSecConj_smul]
      have h := h4c2d_opModSecConj_eqOn hFs_eq
      rwa [h4c2d_opModSecConj_smul, star_star] at h
    have hj_step : opModEqOn W1c
        (j1 (opModSecConj (FInv (opModSecConj (opModSmul c v)))))
        (opModSmul c (j1 (opModSecConj (FInv (opModSecConj v))))) := by
      rw [h4c2d_opModSecConj_smul] at hEq1 ⊢
      exact h4c2d_opModEqOn_trans
        (hj1.1 d _ _ hcb_s (h4c2d_opModSmul_analytic c hcb) hEq1)
        (hj1.2.2.1 d c _ hcb)
    have hja := hj1.2.2.2.1 d _ hcb
    have hj_s_a : opModIsAnalytic d W1c (j1 (opModSecConj (FInv (opModSecConj (opModSmul c v))))) := by
      rw [h4c2d_opModSecConj_smul]; exact hj1.2.2.2.1 d _ hcb_s
    exact h4c2d_opModEqOn_trans
      (hFc.1 d _ _ hj_s_a (h4c2d_opModSmul_analytic c hja) hj_step)
      (hFc.2.2.1 d c _ hja)
  · intro d v hv
    exact hFc.2.2.2.1 d _ (hj1.2.2.2.1 d _
      (h4c2d_opModSecConj_analytic hC2a (hFInv.2.2.2.1 d _ (hConjW2 d v hv))))
  · intro m d P v hP hv
    have hPb := hConjU2 m P hP
    have hvb := hConjW2 d v hv
    have hAct2_a := hMod2_an j U2 W2 m d _ _ hL2 hPb hvb
    have hFInv_v := hFInv.2.2.2.1 d _ hvb
    have hkInv_P := (hkInv.2.2.2.2.1 m _ hPb).1
    have hAct1_a := hMod1_an i U1 W1 m d _ _ hL1 hkInv_P hFInv_v
    have h1 : opModEqOn W1
        (FInv (opModSecConj ((conjOpTuple O2).modAct 0 j P v)))
        (O1.modAct 0 i (kInv (f1ZConj P)) (FInv (opModSecConj v))) := by
      rw [h4c2d_conjOpTuple_modAct0, h4c2d_opModSecConj_invol]
      exact hFInv.2.2.2.2 m d _ _ hPb hvb
    have h2 : opModEqOn (opConjModDom W1)
        (opModSecConj (FInv (opModSecConj ((conjOpTuple O2).modAct 0 j P v))))
        ((conjOpTuple O1).modAct 0 i (f1ZConj (kInv (f1ZConj P))) (opModSecConj (FInv (opModSecConj v)))) := by
      rw [h4c2d_conjOpTuple_modAct0 O1, h4c2d_f1ZConj_invol, h4c2d_opModSecConj_invol]
      exact h4c2d_opModSecConj_eqOn h1
    have h3a : opModEqOn W1c
        (j1 (opModSecConj (FInv (opModSecConj ((conjOpTuple O2).modAct 0 j P v)))))
        (j1 ((conjOpTuple O1).modAct 0 i (f1ZConj (kInv (f1ZConj P)))
          (opModSecConj (FInv (opModSecConj v))))) := by
      have hL_a : opModIsAnalytic (m + d) (opConjModDom W1)
          (opModSecConj (FInv (opModSecConj ((conjOpTuple O2).modAct 0 j P v)))) := by
        rw [h4c2d_conjOpTuple_modAct0, h4c2d_opModSecConj_invol]
        exact h4c2d_opModSecConj_analytic hC2a (hFInv.2.2.2.1 (m + d) _ hAct2_a)
      have hR_a : opModIsAnalytic (m + d) (opConjModDom W1)
          ((conjOpTuple O1).modAct 0 i (f1ZConj (kInv (f1ZConj P)))
            (opModSecConj (FInv (opModSecConj v)))) := by
        rw [h4c2d_conjOpTuple_modAct0, h4c2d_f1ZConj_invol, h4c2d_opModSecConj_invol]
        exact h4c2d_opModSecConj_analytic hC2a hAct1_a
      exact hj1.1 (m + d) _ _ hL_a hR_a h2
    have h3b : opModEqOn W1c
        (j1 ((conjOpTuple O1).modAct 0 i (f1ZConj (kInv (f1ZConj P)))
          (opModSecConj (FInv (opModSecConj v)))))
        (O1.modAct 0 ci (J1 (f1ZConj (kInv (f1ZConj P))))
          (j1 (opModSecConj (FInv (opModSecConj v))))) :=
      hj1.2.2.2.2 m d _ _ (hC2a.2.1.1 m U1 _ hkInv_P)
        (h4c2d_opModSecConj_analytic hC2a hFInv_v)
    have h3 := h4c2d_opModEqOn_trans h3a h3b
    have hL3_a : opModIsAnalytic (m + d) W1c
        (j1 (opModSecConj (FInv (opModSecConj ((conjOpTuple O2).modAct 0 j P v))))) := by
      rw [h4c2d_conjOpTuple_modAct0, h4c2d_opModSecConj_invol]
      exact hj1.2.2.2.1 (m + d) _
        (h4c2d_opModSecConj_analytic hC2a (hFInv.2.2.2.1 (m + d) _ hAct2_a))
    have hJ1P := (hJ1.2.2.2.2.1 m _ (hC2a.2.1.1 m U1 _ hkInv_P)).1
    have hj1v := hj1.2.2.2.1 d _ (h4c2d_opModSecConj_analytic hC2a hFInv_v)
    have hR3_a : opModIsAnalytic (m + d) W1c
        (O1.modAct 0 ci (J1 (f1ZConj (kInv (f1ZConj P))))
          (j1 (opModSecConj (FInv (opModSecConj v))))) :=
      h4c2d_opModIsAnalytic_congr hL3_a h3
    exact h4c2d_opModEqOn_trans (hFc.1 (m + d) _ _ hL3_a hR3_a h3)
      (hFc.2.2.2.2 m d _ _ hJ1P hj1v)

private lemma h4c2d_mod_square_transport (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {i ci : ι} {j cj : κ}
    {U1 U1c U2 U2c : Set F1PhasePt}
    {W1 W1c W2 W2c : Set ((ℂ × ℂ) × ℂ)}
    {ΦJ1c Φk : F1PhasePt → F1PhasePt}
    {J1 J1_c k kInv k_c k_cInv : F1ZSym → F1ZSym} {Z1 U_c V : F1ZSym}
    {j1 j1_c F FInv F_c F_cInv : OpModSec → OpModSec}
    (hMod1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 0)
    (hL1 : OpModDomLiftsInto O1 0 i U1 W1)
    (hL1c : OpModDomLiftsInto O1 0 ci U1c W1c)
    (hL2 : OpModDomLiftsInto O2 0 j U2 W2)
    (hJ1c : f1IsLocalOpMap (f1ConjPhaseSet U1c) U1 J1_c (fun f q => f (ΦJ1c q)))
    (hk : f1IsLocalOpMap U1 U2 k (fun f q => f (Φk q)))
    (hZ1 : g5IsNormalizedUnitary U1 Z1)
    (hUc : g5IsNormalizedUnitary U1c U_c)
    (hV : g5IsNormalizedUnitary U2 V)
    (hj1 : h4IsOpModSemiOn (f1ConjPhaseSet U1) (opConjModDom W1) W1c
      ((conjOpTuple O1).modAct 0 i) (O1.modAct 0 ci) J1 j1)
    (hj1c : h4IsOpModSemiOn (f1ConjPhaseSet U1c) (opConjModDom W1c) W1
      ((conjOpTuple O1).modAct 0 ci) (O1.modAct 0 i) J1_c j1_c)
    (hF : h4IsOpModSemiOn U1 W1 W2 (O1.modAct 0 i) (O2.modAct 0 j) k F)
    (hFInv : h4IsOpModSemiOn U2 W2 W1 (O2.modAct 0 j) (O1.modAct 0 i) kInv FInv)
    (hFc : h4IsOpModSemiOn U1c W1c W2c (O1.modAct 0 ci) (O2.modAct 0 cj) k_c F_c)
    (hFcInv : h4IsOpModSemiOn U2c W2c W1c (O2.modAct 0 cj) (O1.modAct 0 ci) k_cInv F_cInv)
    (hModSq1 : ∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d W1 v →
      opModEqOn W1 (j1_c (opModSecConj (j1 (opModSecConj v)))) (O1.modAct 0 i Z1 v))
    (hRTFc : ∀ (d : ℤ) (v : OpModSec), opModIsAnalytic d W1c v →
      opModEqOn W1c (F_cInv (F_c v)) (O1.modAct 0 ci U_c v))
    (hRTF : ∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
      opModEqOn W2 (F (FInv w)) (O2.modAct 0 j V w))
    (d : ℤ) (w : OpModSec) (hw : opModIsAnalytic d W2 w) :
    let Z2 : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) V
    let j2 : OpModSec → OpModSec := fun w => F_c (j1 (opModSecConj (FInv (opModSecConj w))))
    let j2_c : OpModSec → OpModSec := fun w => F (j1_c (opModSecConj (F_cInv (opModSecConj w))))
    opModEqOn W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) (O2.modAct 0 j Z2 w) := by
  dsimp only
  have hMod1_congr := hMod1.2.2.2.2.1
  have hMod1_an := hMod1.2.2.2.2.2.1
  have hMod1_mul := hMod1.2.2.2.2.2.2.2.1
  have hMod2_congr := hMod2.2.2.2.2.1
  have hMod2_an := hMod2.2.2.2.2.2.1
  have hMod2_mul := hMod2.2.2.2.2.2.2.2.1
  have hUc_bar : f1ZIsAnalytic 0 (f1ConjPhaseSet U1c) (f1ZConj U_c) := hC2a.2.1.1 0 U1c _ hUc.1
  have hJ1c_Uc : f1ZIsAnalytic 0 U1 (J1_c (f1ZConj U_c)) := (hJ1c.2.2.2.2.1 0 _ hUc_bar).1
  have hk_J1c_Uc : f1ZIsAnalytic 0 U2 (k (J1_c (f1ZConj U_c))) := (hk.2.2.2.2.1 0 _ hJ1c_Uc).1
  have hk_Z1 : f1ZIsAnalytic 0 U2 (k Z1) := (hk.2.2.2.2.1 0 _ hZ1.1).1
  have hProd1 : f1ZIsAnalytic 0 U1 (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1) :=
    h4c2d_f1ZProd0_analytic hF1 hJ1c_Uc hZ1.1
  have hkProd1 : f1ZIsAnalytic 0 U2 (k (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1)) :=
    (hk.2.2.2.2.1 0 _ hProd1).1
  have hProd2 : f1ZIsAnalytic 0 U2 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) :=
    h4c2d_f1ZProd0_analytic hF1 hk_J1c_Uc hk_Z1
  -- Set `v1 := FInv w` on `W1`, `v1c := j1 (opModSecConj v1)` on `W1c`.
  have hv1 : opModIsAnalytic d W1 (FInv w) := hFInv.2.2.2.1 d w hw
  have hv1c : opModIsAnalytic d W1c (j1 (opModSecConj (FInv w))) :=
    hj1.2.2.2.1 d _ (h4c2d_opModSecConj_analytic hC2a hv1)
  have hFc_v1c : opModIsAnalytic d W2c (F_c (j1 (opModSecConj (FInv w)))) := hFc.2.2.2.1 d _ hv1c
  have hFcInv_a : opModIsAnalytic d W1c (F_cInv (F_c (j1 (opModSecConj (FInv w))))) :=
    hFcInv.2.2.2.1 d _ hFc_v1c
  have hAct1c_a : opModIsAnalytic d W1c (O1.modAct 0 ci U_c (j1 (opModSecConj (FInv w)))) := by
    simpa [zero_add] using hMod1_an ci U1c W1c 0 d _ _ hL1c hUc.1 hv1c
  -- Step 1: `F_cInv (F_c v1c) = O1.modAct 0 ci U_c v1c` on `W1c`, conjugate to `opConjModDom W1c`.
  have hStep1 : opModEqOn (opConjModDom W1c)
      (opModSecConj (F_cInv (F_c (j1 (opModSecConj (FInv w))))))
      ((conjOpTuple O1).modAct 0 ci (f1ZConj U_c) (opModSecConj (j1 (opModSecConj (FInv w))))) := by
    rw [h4c2d_conjOpTuple_modAct0, h4c2d_f1ZConj_invol, h4c2d_opModSecConj_invol]
    exact h4c2d_opModSecConj_eqOn (hRTFc d _ hv1c)
  -- Step 2: apply `j1_c` on `W1`.
  have hL2_a : opModIsAnalytic d (opConjModDom W1c)
      (opModSecConj (F_cInv (F_c (j1 (opModSecConj (FInv w)))))) :=
    h4c2d_opModSecConj_analytic hC2a hFcInv_a
  have hR2_a : opModIsAnalytic d (opConjModDom W1c)
      ((conjOpTuple O1).modAct 0 ci (f1ZConj U_c) (opModSecConj (j1 (opModSecConj (FInv w))))) := by
    rw [h4c2d_conjOpTuple_modAct0, h4c2d_f1ZConj_invol, h4c2d_opModSecConj_invol]
    exact h4c2d_opModSecConj_analytic hC2a hAct1c_a
  have hStep2a := hj1c.1 d _ _ hL2_a hR2_a hStep1
  have hStep2b : opModEqOn W1
      (j1_c ((conjOpTuple O1).modAct 0 ci (f1ZConj U_c) (opModSecConj (j1 (opModSecConj (FInv w))))))
      (O1.modAct 0 i (J1_c (f1ZConj U_c)) (j1_c (opModSecConj (j1 (opModSecConj (FInv w)))))) :=
    hj1c.2.2.2.2 0 d _ _ hUc_bar (h4c2d_opModSecConj_analytic hC2a hv1c)
  have hj1c_v1c : opModIsAnalytic d W1 (j1_c (opModSecConj (j1 (opModSecConj (FInv w))))) :=
    hj1c.2.2.2.1 d _ (h4c2d_opModSecConj_analytic hC2a hv1c)
  have hZ1_v1 : opModIsAnalytic d W1 (O1.modAct 0 i Z1 (FInv w)) := by
    simpa [zero_add] using hMod1_an i U1 W1 0 d _ _ hL1 hZ1.1 hv1
  have hStep2c : opModEqOn W1
      (O1.modAct 0 i (J1_c (f1ZConj U_c)) (j1_c (opModSecConj (j1 (opModSecConj (FInv w))))))
      (O1.modAct 0 i (J1_c (f1ZConj U_c)) (O1.modAct 0 i Z1 (FInv w))) :=
    hMod1_congr i U1 W1 0 d _ _ _ _ hL1 hJ1c_Uc hJ1c_Uc hj1c_v1c hZ1_v1
      (h4c2d_f1ZEqOn_refl _) (hModSq1 d _ hv1)
  have hStep2d : opModEqOn W1
      (O1.modAct 0 i (J1_c (f1ZConj U_c)) (O1.modAct 0 i Z1 (FInv w)))
      (O1.modAct 0 i (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1) (FInv w)) :=
    h4c2d_opModEqOn_symm (hMod1_mul i U1 W1 0 0 d _ _ _ hL1 hJ1c_Uc hZ1.1 hv1)
  have hStep2 : opModEqOn W1
      (j1_c (opModSecConj (F_cInv (F_c (j1 (opModSecConj (FInv w)))))))
      (O1.modAct 0 i (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1) (FInv w)) :=
    h4c2d_opModEqOn_trans hStep2a
      (h4c2d_opModEqOn_trans hStep2b (h4c2d_opModEqOn_trans hStep2c hStep2d))
  -- Step 3: apply `F` on `W2`.
  have hL3_a : opModIsAnalytic d W1 (j1_c (opModSecConj (F_cInv (F_c (j1 (opModSecConj (FInv w))))))) :=
    hj1c.2.2.2.1 d _ hL2_a
  have hR3_a : opModIsAnalytic d W1 (O1.modAct 0 i (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1) (FInv w)) := by
    simpa [zero_add] using hMod1_an i U1 W1 0 d _ _ hL1 hProd1 hv1
  have hStep3a := hF.1 d _ _ hL3_a hR3_a hStep2
  have hStep3b : opModEqOn W2
      (F (O1.modAct 0 i (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1) (FInv w)))
      (O2.modAct 0 j (k (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1)) (F (FInv w))) :=
    hF.2.2.2.2 0 d _ _ hProd1 hv1
  have hFFInv_a : opModIsAnalytic d W2 (F (FInv w)) := hF.2.2.2.1 d _ hv1
  have hVw_a : opModIsAnalytic d W2 (O2.modAct 0 j V w) := by
    simpa [zero_add] using hMod2_an j U2 W2 0 d _ _ hL2 hV.1 hw
  have hStep3c : opModEqOn W2
      (O2.modAct 0 j (k (f1ZProd 0 0 (J1_c (f1ZConj U_c)) Z1)) (F (FInv w)))
      (O2.modAct 0 j (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) (O2.modAct 0 j V w)) :=
    hMod2_congr j U2 W2 0 d _ _ _ _ hL2 hkProd1 hProd2 hFFInv_a hVw_a
      (hk.2.2.2.2.2.1 0 0 _ _ hJ1c_Uc hZ1.1) (hRTF d w hw)
  have hStep3d : opModEqOn W2
      (O2.modAct 0 j (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) (O2.modAct 0 j V w))
      (O2.modAct 0 j (f1ZProd 0 0 (f1ZProd 0 0 (k (J1_c (f1ZConj U_c))) (k Z1)) V) w) :=
    h4c2d_opModEqOn_symm (hMod2_mul j U2 W2 0 0 d _ _ _ hL2 hProd2 hV.1 hw)
  have hFinal := h4c2d_opModEqOn_trans hStep3a
    (h4c2d_opModEqOn_trans hStep3b (h4c2d_opModEqOn_trans hStep3c hStep3d))
  simpa only [h4c2d_opModSecConj_invol] using hFinal

/-! ### 5. Clause (4): Euler-Homogeneity Normalized Unitary Uniqueness & Real-Structure Identification -/

private lemma h4c2d_f1DY_zero (i : Fin 3) :
    ∀ k : ℕ, (f1DY i)^[k] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply]
      have h0 : f1DY i (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
        funext q; simp [f1DY]
      rw [h0]; exact h4c2d_f1DY_zero i k

private lemma h4c2d_f1DP_zero (i : Fin 3) :
    ∀ k : ℕ, (f1DP i)^[k] (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply]
      have h0 : f1DP i (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
        funext q; simp [f1DP]
      rw [h0]; exact h4c2d_f1DP_zero i k

private lemma h4c2d_f1IterY_zero (α : Fin 3 → ℕ) :
    f1IterY α (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
  simp only [f1IterY, h4c2d_f1DY_zero]

private lemma h4c2d_f1IterP_zero (α : Fin 3 → ℕ) :
    f1IterP α (fun _ : F1PhasePt => (0 : ℂ)) = fun _ => 0 := by
  simp only [f1IterP, h4c2d_f1DP_zero]

private lemma h4c2d_f1ZCoordY_analytic (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) (a : Fin 3) :
    f1ZIsAnalytic 0 U (f1ZCoordY a) := by
  refine ⟨fun d hd _ _ => by
      have hnot : ¬ d ≤ 0 := not_le.mpr hd
      simp [f1ZCoordY, f1OfDrop, hnot],
    hUo, hUc, fun r => ⟨by
      by_cases hr : r = 0
      · subst hr
        have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY a)) 0 = fun q => q.1 a := by
          funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        rw [hEq]
        let L : F1PhasePt →L[ℂ] ℂ :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) a).comp
            (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
        exact hC2a.1.1 F1PhasePt U (fun q => q.1 a) hUo
          (fun q _ => (L.hasFDerivAt (x := q)).differentiableAt.differentiableWithinAt)
      · have hEq : f1Piece (f1ToDrop 0 (f1ZCoordY a)) r = fun _ => 0 := by
          funext q; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
        rw [hEq]; exact analyticOnNhd_const,
      fun q _ c _ => by
        by_cases hr : r = 0
        · subst hr; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        · simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]⟩,
    fun K hKc _ => by
      have hcont : ContinuousOn (fun q : F1PhasePt => q.1 a) K :=
        ((continuous_apply a).comp continuous_fst).continuousOn
      obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
      refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩
      by_cases hr : r = 0
      · subst hr
        have h0 : f1ToDrop 0 (f1ZCoordY a) 0 q.1 q.2 = q.1 a := by
          simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        rw [h0]
        simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
        exact (hM q hq).trans (le_max_left M 0)
      · simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
        have hne : (0 - (0 - (r : ℤ))).toNat ≠ 0 := by omega
        have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
        simp only [hle, ↓reduceIte, hne, norm_zero]
        exact mul_nonneg (mul_nonneg (le_max_right _ _) (by positivity)) (Nat.cast_nonneg _)⟩

private lemma h4c2d_f1Poisson_coordY (f : F1PhasePt → ℂ) (a : Fin 3) (q : F1PhasePt) :
    f1Poisson f (f1Principal 0 (f1ZCoordY a)) q = f1DP a f q := by
  have hP : f1Principal 0 (f1ZCoordY a) = fun x => x.1 a := by
    funext x; simp [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0]
  rw [hP]
  let L : F1PhasePt →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) a).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord)
  have hfd : fderiv ℂ (fun x : F1PhasePt => x.1 a) q = L := L.hasFDerivAt.fderiv
  have hDY : ∀ b : Fin 3, f1DY b (fun x : F1PhasePt => x.1 a) q = if a = b then 1 else 0 := by
    intro b
    rw [f1DY, hfd]
    exact Pi.single_apply (M := ℂ) b (1 : ℂ) a
  have hDP : ∀ b : Fin 3, f1DP b (fun x : F1PhasePt => x.1 a) q = 0 := by
    intro b
    rw [f1DP, hfd]
    rfl
  simp only [f1Poisson, hDY, hDP, mul_zero, sub_zero, mul_ite, mul_one]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba; simp [Ne.symm hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma h4c2d_euler_homog_dp_zero {U : Set F1PhasePt}
    {k : ℕ} (hk : 1 ≤ k) {f : F1PhasePt → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hHom : f1IsHomog (-(k : ℤ)) U f)
    (hdp : ∀ a : Fin 3, ∀ q ∈ U, f1DP a f q = 0) :
    ∀ q ∈ U, f q = 0 := by
  intro q hq
  have hcurve : HasDerivAt (fun t : ℂ => (q.1, t • q.2)) ((0 : F1Coord), q.2) 1 := by
    have h1 : HasDerivAt (fun _ : ℂ => q.1) (0 : F1Coord) 1 := hasDerivAt_const (1 : ℂ) q.1
    have h2 : HasDerivAt (fun t : ℂ => t • q.2) q.2 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).smul_const q.2
    exact h1.prodMk h2
  have hf_at : HasFDerivAt f (fderiv ℂ f q) q := (hf q hq).differentiableAt.hasFDerivAt
  have hf_at' : HasFDerivAt f (fderiv ℂ f q) (q.1, (1 : ℂ) • q.2) := by
    have hq1 : (q.1, (1 : ℂ) • q.2) = q := by simp
    rw [hq1]; exact hf_at
  have hLHS : HasDerivAt (fun t : ℂ => f (q.1, t • q.2)) (fderiv ℂ f q (0, q.2)) 1 :=
    hf_at'.comp_hasDerivAt 1 hcurve
  have hRHS : HasDerivAt (fun t : ℂ => t ^ (-(k : ℤ)) * f q) ((-(k : ℤ) : ℂ) * f q) 1 := by
    have hz := (hasDerivAt_zpow (-(k : ℤ)) (1 : ℂ) (Or.inl one_ne_zero)).mul_const (f q)
    simpa using hz
  have hev : (fun t : ℂ => f (q.1, t • q.2)) =ᶠ[𝓝 (1 : ℂ)] (fun t : ℂ => t ^ (-(k : ℤ)) * f q) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds one_ne_zero) (fun t ht => hHom q hq t ht)
  have heq : fderiv ℂ f q (0, q.2) = (-(k : ℤ) : ℂ) * f q :=
    (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
  have hvec : ((0 : F1Coord), q.2) = ∑ a : Fin 3, q.2 a • ((0 : F1Coord), Pi.single a (1 : ℂ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      funext b
      rw [Finset.sum_apply, Finset.sum_eq_single b]
      · simp
      · intro a _ hab
        simp [Pi.single_eq_of_ne (Ne.symm hab)]
      · intro hb; exact absurd (Finset.mem_univ b) hb
  have hsum : fderiv ℂ f q (0, q.2) = 0 := by
    rw [hvec, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul, smul_eq_mul]
    change q.2 a * f1DP a f q = 0
    rw [hdp a q hq, mul_zero]
  have hmul : (-(k : ℤ) : ℂ) * f q = 0 := heq.symm.trans hsum
  have hk_ne : (-(k : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (show -(k : ℤ) ≠ 0 by omega)
  exact (mul_eq_zero.mp hmul).resolve_left hk_ne

private lemma h4c2d_factorial_add_le (k r : ℕ) :
    (k + r).factorial ≤ 2 ^ (k + r) * k.factorial * r.factorial := by
  have hch : (k + r).choose k ≤ 2 ^ (k + r) := by
    have hsum := Nat.sum_range_choose (k + r)
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k r)
  simp only [Nat.add_sub_cancel_left] at hmul
  rw [← hmul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hch)

private lemma h4c2d_unitary_comm_all_eq_one (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {U : Set F1PhasePt} {W : F1ZSym}
    (hWa : f1ZIsAnalytic 0 U W) (hW1 : f1FirstUnitClass U W)
    (hComm : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U Q →
      f1ZEqOn U (f1ZProd 0 m W Q) (f1ZProd m 0 Q W)) :
    f1ZEqOn U W f1ZOne := by
  have hUo : IsOpen U := hWa.2.1
  have hUc : f1IsConic U := hWa.2.2.1
  have hNegZero : ∀ k : ℕ, 1 ≤ k → ∀ q ∈ U, W (-(k : ℤ)) q.1 q.2 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let D : F1ZSym := fun d y p => if d ≤ -(k : ℤ) then W d y p else 0
      -- `D` is analytic of order `-k` on `U`.
      have hD_ana : f1ZIsAnalytic (-(k : ℤ)) U D := by
        refine ⟨fun d hd _ _ => by
            have hnot : ¬ d ≤ -(k : ℤ) := not_le.mpr hd
            simp [D, hnot],
          hUo, hUc, fun r => ?_, fun K hKc hKU => ?_⟩
        · have hEq : f1Piece (f1ToDrop (-(k : ℤ)) D) r = f1Piece (f1ToDrop 0 W) (k + r) := by
            funext q
            have hle : -(k : ℤ) - (r : ℤ) ≤ -(k : ℤ) := by omega
            have hidx : (0 : ℤ) - ((k + r : ℕ) : ℤ) = -(k : ℤ) - (r : ℤ) := by push_cast; ring
            simp only [f1Piece, f1ToDrop, D, hle, ↓reduceIte, hidx]
          rw [hEq]
          have hWkr := hWa.2.2.2.1 (k + r)
          have hdeg : (0 : ℤ) - ((k + r : ℕ) : ℤ) = -(k : ℤ) - (r : ℤ) := by push_cast; ring
          exact ⟨hWkr.1, hdeg ▸ hWkr.2⟩
        · obtain ⟨M, A, hM, hA, hbd⟩ := hWa.2.2.2.2 K hKc hKU
          refine ⟨M * (2 * A) ^ k * (k.factorial : ℝ), 2 * A, by positivity, by positivity,
            fun r q hq => ?_⟩
          have hle : -(k : ℤ) - (r : ℤ) ≤ -(k : ℤ) := by omega
          have hidx : -(k : ℤ) - (r : ℤ) = (0 : ℤ) - ((k + r : ℕ) : ℤ) := by push_cast; ring
          have h1 : ‖f1ToDrop (-(k : ℤ)) D r q.1 q.2‖ = ‖f1ToDrop 0 W (k + r) q.1 q.2‖ := by
            simp only [f1ToDrop, D, hle, ↓reduceIte]
            rw [hidx]
          rw [h1]
          have hfact : ((k + r).factorial : ℝ) ≤
              (2 : ℝ) ^ (k + r) * (k.factorial : ℝ) * (r.factorial : ℝ) := by
            exact_mod_cast h4c2d_factorial_add_le k r
          calc ‖f1ToDrop 0 W (k + r) q.1 q.2‖
              ≤ M * A ^ (k + r) * ((k + r).factorial : ℝ) := hbd (k + r) q hq
            _ ≤ M * A ^ (k + r) * ((2 : ℝ) ^ (k + r) * (k.factorial : ℝ) * (r.factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hfact (mul_nonneg hM (pow_nonneg hA.le _))
            _ = M * (2 * A) ^ k * (k.factorial : ℝ) * (2 * A) ^ r * (r.factorial : ℝ) := by
                rw [pow_add, pow_add, mul_pow, mul_pow]; ring
      -- For every `Q` analytic of order `0`, disjoint-degree splitting gives `f1ZComm (-k) 0 D Q = 0`.
      have hCommD : ∀ (Q : F1ZSym), f1ZIsAnalytic 0 U Q →
          f1ZEqOn U (f1ZComm (-(k : ℤ)) 0 D Q) f1ZZero := by
        intro Q hQ
        have hW0 : ∀ q ∈ U, f1Piece (f1ToDrop 0 W) 0 q = f1Piece f1DropOne 0 q := by
          intro q hq; simpa [f1Piece, f1ToDrop, f1DropOne] using hW1.2 q hq
        have hWpos : ∀ r : ℕ, r ≠ 0 → ∀ q ∈ U,
            f1Piece (f1ToDrop 0 W) r q = f1Piece (f1ToDrop 0 D) r q := by
          intro r hr q hq
          simp only [f1Piece, f1ToDrop, D, zero_sub]
          by_cases hrk : r < k
          · have hnot : ¬ -(r : ℤ) ≤ -(k : ℤ) := by omega
            simp only [hnot, ↓reduceIte]
            exact ih r hrk (Nat.pos_of_ne_zero hr) q hq
          · have hle : -(r : ℤ) ≤ -(k : ℤ) := by omega
            simp only [hle, ↓reduceIte]
        have hD0 : f1Piece (f1ToDrop 0 D) 0 = fun _ => 0 := by
          funext q
          have hnot : ¬ ((0 : ℤ) - ((0 : ℕ) : ℤ) ≤ -(k : ℤ)) := by omega
          change (if (0 : ℤ) - ((0 : ℕ) : ℤ) ≤ -(k : ℤ) then W ((0 : ℤ) - ((0 : ℕ) : ℤ)) q.1 q.2 else 0) = 0
          simp only [hnot, ↓reduceIte]
        have h1pos : ∀ r : ℕ, r ≠ 0 → f1Piece f1DropOne r = fun _ => 0 := by
          intro r hr; funext q; simp [f1Piece, f1DropOne, hr]
        -- Split `f1ZProd 0 0 W Q = Q + f1ZProd 0 0 D Q` and `f1ZProd 0 0 Q W = Q + f1ZProd 0 0 Q D`.
        have hSplitL : ∀ d : ℤ, ∀ q ∈ U,
            f1ZProd 0 0 W Q d q.1 q.2 =
              f1ZProd 0 0 f1ZOne Q d q.1 q.2 + f1ZProd 0 0 D Q d q.1 q.2 := by
          intro d q hq
          simp only [f1ZProd, f1OfDrop, add_zero]
          split_ifs with hd
          · set n := (0 - d).toNat
            simp only [f1DropProd, f1ZOne, h4c2d_f1ToDrop_ofDrop]
            rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
            have h0_W : ∑ s ∈ Finset.range (n + 1 - 0),
                f1MultiSum (n - 0 - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece (f1ToDrop 0 W) 0) (q.1, q.2) *
                  f1IterY α (f1Piece (f1ToDrop 0 Q) s) (q.1, q.2)) =
                ∑ s ∈ Finset.range (n + 1 - 0),
                f1MultiSum (n - 0 - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece f1DropOne 0) (q.1, q.2) *
                  f1IterY α (f1Piece (f1ToDrop 0 Q) s) (q.1, q.2)) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              simp only [f1MultiSum]
              refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
              rw [h4c2d_f1IterP_congr hUo _ hW0 q hq]
            have h0_D : ∑ s ∈ Finset.range (n + 1 - 0),
                f1MultiSum (n - 0 - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece (f1ToDrop 0 D) 0) (q.1, q.2) *
                  f1IterY α (f1Piece (f1ToDrop 0 Q) s) (q.1, q.2)) = 0 := by
              refine Finset.sum_eq_zero fun s _ => ?_
              simp only [f1MultiSum]
              refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
              rw [hD0, h4c2d_f1IterP_zero]; simp
            have htail_1 : ∑ r ∈ Finset.range n,
                ∑ s ∈ Finset.range (n + 1 - (r + 1)),
                  f1MultiSum (n - (r + 1) - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (f1Piece f1DropOne (r + 1)) (q.1, q.2) *
                    f1IterY α (f1Piece (f1ToDrop 0 Q) s) (q.1, q.2)) = 0 := by
              refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
              simp only [f1MultiSum]
              refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
              rw [h1pos (r + 1) (Nat.succ_ne_zero r), h4c2d_f1IterP_zero]; simp
            have htail_W : ∑ r ∈ Finset.range n,
                ∑ s ∈ Finset.range (n + 1 - (r + 1)),
                  f1MultiSum (n - (r + 1) - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (f1Piece (f1ToDrop 0 W) (r + 1)) (q.1, q.2) *
                    f1IterY α (f1Piece (f1ToDrop 0 Q) s) (q.1, q.2)) =
                ∑ r ∈ Finset.range n,
                ∑ s ∈ Finset.range (n + 1 - (r + 1)),
                  f1MultiSum (n - (r + 1) - s) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                    f1IterP α (f1Piece (f1ToDrop 0 D) (r + 1)) (q.1, q.2) *
                    f1IterY α (f1Piece (f1ToDrop 0 Q) s) (q.1, q.2)) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
              simp only [f1MultiSum]
              refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
              rw [h4c2d_f1IterP_congr hUo _ (hWpos (r + 1) (Nat.succ_ne_zero r)) q hq]
            rw [h0_W, h0_D, htail_1, htail_W, zero_add, add_zero, add_comm]
          · simp
        have hSplitR : ∀ d : ℤ, ∀ q ∈ U,
            f1ZProd 0 0 Q W d q.1 q.2 =
              f1ZProd 0 0 Q f1ZOne d q.1 q.2 + f1ZProd 0 0 Q D d q.1 q.2 := by
          intro d q hq
          simp only [f1ZProd, f1OfDrop, add_zero]
          split_ifs with hd
          · set n := (0 - d).toNat
            simp only [f1DropProd, f1ZOne, h4c2d_f1ToDrop_ofDrop]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hsub_eq : n + 1 - r = (n - r) + 1 := by omega
            rw [hsub_eq, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
            have h0_W : f1MultiSum (n - r - 0) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece (f1ToDrop 0 Q) r) (q.1, q.2) *
                f1IterY α (f1Piece (f1ToDrop 0 W) 0) (q.1, q.2)) =
              f1MultiSum (n - r - 0) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece (f1ToDrop 0 Q) r) (q.1, q.2) *
                f1IterY α (f1Piece f1DropOne 0) (q.1, q.2)) := by
              simp only [f1MultiSum]
              refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
              rw [h4c2d_f1IterY_congr hUo _ hW0 q hq]
            have h0_D : f1MultiSum (n - r - 0) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                f1IterP α (f1Piece (f1ToDrop 0 Q) r) (q.1, q.2) *
                f1IterY α (f1Piece (f1ToDrop 0 D) 0) (q.1, q.2)) = 0 := by
              simp only [f1MultiSum]
              refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
              rw [hD0, h4c2d_f1IterY_zero]; simp
            have htail_1 : ∑ s ∈ Finset.range (n - r),
                f1MultiSum (n - r - (s + 1)) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece (f1ToDrop 0 Q) r) (q.1, q.2) *
                  f1IterY α (f1Piece f1DropOne (s + 1)) (q.1, q.2)) = 0 := by
              refine Finset.sum_eq_zero fun s _ => ?_
              simp only [f1MultiSum]
              refine Finset.sum_eq_zero fun a0 _ => Finset.sum_eq_zero fun a1 _ => ?_
              rw [h1pos (s + 1) (Nat.succ_ne_zero s), h4c2d_f1IterY_zero]; simp
            have htail_W : ∑ s ∈ Finset.range (n - r),
                f1MultiSum (n - r - (s + 1)) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece (f1ToDrop 0 Q) r) (q.1, q.2) *
                  f1IterY α (f1Piece (f1ToDrop 0 W) (s + 1)) (q.1, q.2)) =
              ∑ s ∈ Finset.range (n - r),
                f1MultiSum (n - r - (s + 1)) (fun α => ((f1MultiFact α : ℂ))⁻¹ *
                  f1IterP α (f1Piece (f1ToDrop 0 Q) r) (q.1, q.2) *
                  f1IterY α (f1Piece (f1ToDrop 0 D) (s + 1)) (q.1, q.2)) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              simp only [f1MultiSum]
              refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
              rw [h4c2d_f1IterY_congr hUo _ (hWpos (s + 1) (Nat.succ_ne_zero s)) q hq]
            rw [h0_W, h0_D, htail_1, htail_W, zero_add, add_zero, add_comm]
          · simp
        have hOrdL := (hF1.2.1 U (-(k : ℤ)) 0 0 0 D Q (by omega) le_rfl hD_ana hQ).1
        have hOrdR := (hF1.2.1 U 0 0 (-(k : ℤ)) 0 Q D le_rfl (by omega) hQ hD_ana).1
        intro d q hq
        have hc := hComm 0 Q hQ d q hq
        rw [hSplitL d q hq, hSplitR d q hq,
          h4c2d_f1ZProd_one_left hF1 hQ d q hq, h4c2d_f1ZProd_one_right hF1 hQ d q hq] at hc
        have hDQ : f1ZProd 0 0 D Q d q.1 q.2 = f1ZProd 0 0 Q D d q.1 q.2 := add_left_cancel hc
        rw [hOrdL d q hq, hOrdR d q hq] at hDQ
        simp only [f1ZComm, f1ZSub, f1ZZero, hDQ, sub_self]
      -- Apply `hCommD` to `Q = f1ZCoordY a` to deduce `f1DP a (W (-k)) = 0`, then apply Euler homogeneity.
      have hdp : ∀ a : Fin 3, ∀ q ∈ U, f1DP a (f1Principal (-(k : ℤ)) D) q = 0 := by
        intro a q hq
        have hQa := h4c2d_f1ZCoordY_analytic hC2a hUo hUc a
        have hP := (hF1.2.1 U (-(k : ℤ)) (-(k : ℤ)) 0 0 D (f1ZCoordY a) le_rfl le_rfl hD_ana hQa).2.2.2 q hq
        have hz : f1Principal (-(k : ℤ) + 0 - 1) (f1ZComm (-(k : ℤ)) 0 D (f1ZCoordY a)) q = 0 :=
          hCommD (f1ZCoordY a) hQa (-(k : ℤ) + 0 - 1) q hq
        rw [h4c2d_f1Poisson_coordY] at hP
        exact hP.symm.trans hz
      have hPrinEq : f1Principal (-(k : ℤ)) D = f1Piece (f1ToDrop (-(k : ℤ)) D) 0 := by
        funext q; simp [f1Principal, f1Piece, f1ToDrop]
      have hf_ana : AnalyticOnNhd ℂ (f1Principal (-(k : ℤ)) D) U :=
        hPrinEq ▸ (hD_ana.2.2.2.1 0).1
      have hf_hom : f1IsHomog (-(k : ℤ)) U (f1Principal (-(k : ℤ)) D) := by
        have h := (hD_ana.2.2.2.1 0).2
        rw [← hPrinEq] at h
        simpa using h
      intro q hq
      have h0 := h4c2d_euler_homog_dp_zero hk hf_ana hf_hom hdp q hq
      simpa [f1Principal, D] using h0
  intro d q hq
  by_cases hd_pos : 0 < d
  · have h1 := hWa.1 d hd_pos q hq
    have hnot : ¬ d ≤ 0 := not_le.mpr hd_pos
    simp [h1, f1ZOne, f1OfDrop, hnot]
  · by_cases hd_zero : d = 0
    · subst hd_zero
      simpa [f1ZOne, f1OfDrop, f1DropOne] using hW1.2 q hq
    · have hd_neg : d < 0 := lt_of_le_of_ne (le_of_not_gt hd_pos) hd_zero
      set k : ℕ := (-d).toNat
      have hk1 : 1 ≤ k := by omega
      have hdk : d = -(k : ℤ) := by omega
      have h1 := hNegZero k hk1 q hq
      rw [← hdk] at h1
      have hne : (0 - d).toNat ≠ 0 := by omega
      have hle : d ≤ 0 := le_of_lt hd_neg
      change W d q.1 q.2 = if d ≤ 0 then (if (0 - d).toNat = 0 then 1 else 0) else 0
      rw [h1]
      simp only [hle, hne, ↓reduceIte]

private lemma h4c2d_prescribed_real_uniqueness (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {κ : Type} (O2 : IndependentOperatorTuple κ) (j cj : κ)
    (U2 U2c : Set F1PhasePt) (W2 W2c : Set ((ℂ × ℂ) × ℂ))
    (ΦJ2 ΦJ2c : F1PhasePt → F1PhasePt)
    (J2 J2_c J2' J2'_c : F1ZSym → F1ZSym) (Z2 Z2' P P_c : F1ZSym)
    (j2 j2_c j2' j2'_c : OpModSec → OpModSec)
    (hMod2 : OpIsLocallyStandardModuleAtV2 O2 0)
    (hL2 : OpModDomLiftsInto O2 0 j U2 W2)
    (hL2c : OpModDomLiftsInto O2 0 cj U2c W2c)
    (hΦJ2c : Set.MapsTo ΦJ2c U2 (f1ConjPhaseSet U2c))
    (hJ2 : f1IsLocalOpMap (f1ConjPhaseSet U2) U2c J2 (fun f q => f (ΦJ2 q)))
    (hJ2c : f1IsLocalOpMap (f1ConjPhaseSet U2c) U2 J2_c (fun f q => f (ΦJ2c q)))
    (hZ2 : g5IsNormalizedUnitary U2 Z2)
    (hZ2' : g5IsNormalizedUnitary U2 Z2')
    (hP : g5IsNormalizedUnitary U2 P)
    (hPc : g5IsNormalizedUnitary U2c P_c)
    (hSq2 : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U2 Q →
      f1ZEqOn U2 (J2_c (f1ZConj (J2 (f1ZConj Q)))) (g5Ad Z2 m Q))
    (hSq2' : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U2 Q →
      f1ZEqOn U2 (J2'_c (f1ZConj (J2' (f1ZConj Q)))) (g5Ad Z2' m Q))
    (hJ2'_rel : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m (f1ConjPhaseSet U2) Q →
      f1ZEqOn U2c (J2' Q) (g5Ad P_c m (J2 Q)))
    (hJ2'c_rel : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m (f1ConjPhaseSet U2c) Q →
      f1ZEqOn U2 (J2'_c Q) (g5Ad P m (J2_c Q)))
    (hj2 : h4IsOpModSemiOn (f1ConjPhaseSet U2) (opConjModDom W2) W2c
      ((conjOpTuple O2).modAct 0 j) (O2.modAct 0 cj) J2 j2)
    (hj2c : h4IsOpModSemiOn (f1ConjPhaseSet U2c) (opConjModDom W2c) W2
      ((conjOpTuple O2).modAct 0 cj) (O2.modAct 0 j) J2_c j2_c)
    (hModSq2 : ∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
      opModEqOn W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) (O2.modAct 0 j Z2 w))
    (hj2'_rel : ∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d (opConjModDom W2) w →
      opModEqOn W2c (j2' w) (O2.modAct 0 cj P_c (j2 w)))
    (hj2'c_rel : ∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d (opConjModDom W2c) w →
      opModEqOn W2 (j2'_c w) (O2.modAct 0 j P (j2_c w))) :
    let Z_coc : F1ZSym := f1ZProd 0 0 (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) Z2
    g5IsNormalizedUnitary U2 Z_coc ∧
    f1ZEqOn U2 Z2' Z_coc ∧
    (∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
      opModEqOn W2 (j2'_c (opModSecConj (j2' (opModSecConj w)))) (O2.modAct 0 j Z2' w)) ∧
    (∀ (w : H1SymbolSection (opConjModDom W2)) (p : (ℂ × ℂ) × ℂ) (hp : p ∈ W2c)
      (hj2a : opModIsAnalytic 0 W2c (j2 w.val)) (hj2'a : opModIsAnalytic 0 W2c (j2' w.val)),
      (Quot.mk (H1RootGermRelV1 (O := O2) (x := 0) (i := cj) (p := p))
        ⟨U2c, W2c, hL2c, hp, ⟨j2' w.val, hj2'a⟩⟩ :
        H1RootGermV1 O2 0 cj p) =
        Quot.mk _ ⟨U2c, W2c, hL2c, hp, ⟨j2 w.val, hj2a⟩⟩ ∧
      opModPrincipal 0 (j2' w.val) p.1 p.2 = opModPrincipal 0 (j2 w.val) p.1 p.2) := by
  dsimp only
  have hU2o : IsOpen U2 := hZ2.1.2.1
  have hU2c_con : f1IsConic U2 := hZ2.1.2.2.1
  have hPc_bar : g5IsNormalizedUnitary (f1ConjPhaseSet U2c) (f1ZConj P_c) :=
    h4c2d_f1ZConj_unitary hF1 hC2a hPc
  have hJ2c_Pc : g5IsNormalizedUnitary U2 (J2_c (f1ZConj P_c)) :=
    h4c2d_unitary_map hF1 hJ2c hΦJ2c hPc_bar
  have hZ_coc : g5IsNormalizedUnitary U2 (f1ZProd 0 0 (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) Z2) :=
    h4c2d_unitary_mul hF1 (h4c2d_unitary_mul hF1 hP hJ2c_Pc) hZ2
  -- Show `g5Ad Z2' m Q = g5Ad Z_coc m Q` on `U2` for every analytic `Q`.
  have hAdEq : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U2 Q →
      f1ZEqOn U2 (g5Ad Z2' m Q)
        (g5Ad (f1ZProd 0 0 (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) Z2) m Q) := by
    intro m Q hQ
    have hQbar : f1ZIsAnalytic m (f1ConjPhaseSet U2) (f1ZConj Q) := hC2a.2.1.1 m U2 Q hQ
    have hJ2Q : f1ZIsAnalytic m U2c (J2 (f1ZConj Q)) := (hJ2.2.2.2.2.1 m _ hQbar).1
    have h1 : f1ZEqOn U2c (J2' (f1ZConj Q)) (g5Ad P_c m (J2 (f1ZConj Q))) :=
      hJ2'_rel m _ hQbar
    have h1a : f1ZIsAnalytic m U2c (J2' (f1ZConj Q)) :=
      h4c2d_f1ZIsAnalytic_congr (h4c2d_g5Ad_analytic hF1 hPc.1 hJ2Q) (h4c2d_f1ZEqOn_symm h1)
    have h2 : f1ZEqOn (f1ConjPhaseSet U2c)
        (f1ZConj (J2' (f1ZConj Q)))
        (g5Ad (f1ZConj P_c) m (f1ZConj (J2 (f1ZConj Q)))) :=
      h4c2d_f1ZEqOn_trans (h4c2d_f1ZConj_eqOn h1) (h4c2d_f1ZConj_g5Ad hF1 hC2a hPc.1 hJ2Q)
    have h2a : f1ZIsAnalytic m (f1ConjPhaseSet U2c) (f1ZConj (J2' (f1ZConj Q))) :=
      hC2a.2.1.1 m U2c _ h1a
    have h3a : f1ZEqOn U2 (J2'_c (f1ZConj (J2' (f1ZConj Q))))
        (g5Ad P m (J2_c (f1ZConj (J2' (f1ZConj Q))))) := hJ2'c_rel m _ h2a
    have h3b : f1ZEqOn U2 (J2_c (f1ZConj (J2' (f1ZConj Q))))
        (g5Ad (J2_c (f1ZConj P_c)) m (J2_c (f1ZConj (J2 (f1ZConj Q))))) :=
      h4c2d_f1ZEqOn_trans (hJ2c.1 _ _ h2)
        (h4c2d_g5Ad_map hF1 hJ2c hPc_bar.1 (hC2a.2.1.1 m U2c _ hJ2Q))
    have h3c : f1ZEqOn U2
        (g5Ad (J2_c (f1ZConj P_c)) m (J2_c (f1ZConj (J2 (f1ZConj Q)))))
        (g5Ad (f1ZProd 0 0 (J2_c (f1ZConj P_c)) Z2) m Q) :=
      h4c2d_f1ZEqOn_trans (h4c2d_g5Ad_congr_right hU2o hU2c_con _ m (hSq2 m Q hQ))
        (h4c2d_g5Ad_comp hF1 hJ2c_Pc.1 hZ2.1 hQ)
    have h3d : f1ZEqOn U2 (J2'_c (f1ZConj (J2' (f1ZConj Q))))
        (g5Ad (f1ZProd 0 0 P (f1ZProd 0 0 (J2_c (f1ZConj P_c)) Z2)) m Q) :=
      h4c2d_f1ZEqOn_trans h3a
        (h4c2d_f1ZEqOn_trans
          (h4c2d_g5Ad_congr_right hU2o hU2c_con P m (h4c2d_f1ZEqOn_trans h3b h3c))
          (h4c2d_g5Ad_comp hF1 hP.1 (h4c2d_f1ZProd0_analytic hF1 hJ2c_Pc.1 hZ2.1) hQ))
    have h3e := h4c2d_f1ZEqOn_trans (h4c2d_f1ZEqOn_symm (hSq2' m Q hQ)) h3d
    exact h4c2d_f1ZEqOn_trans h3e
      (h4c2d_g5Ad_congr_left hU2o hU2c_con
        (h4c2d_f1ZEqOn_symm (h4c2d_f1ZProd0_assoc hF1 hP.1 hJ2c_Pc.1 hZ2.1)) m Q)
  -- Define `W := Z_coc^* * Z2'`, show `W` commutes with all analytic `Q`, deduce `W = 1` and `Z2' = Z_coc`.
  let Z_coc := f1ZProd 0 0 (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) Z2
  let W := f1ZProd 0 0 (f1ZAdjoint 0 Z_coc) Z2'
  have hW_u : g5IsNormalizedUnitary U2 W :=
    h4c2d_unitary_mul hF1 (h4c2d_unitary_adj hF1 hZ_coc) hZ2'
  have hW_comm : ∀ (m : ℤ) (Q : F1ZSym), f1ZIsAnalytic m U2 Q →
      f1ZEqOn U2 (f1ZProd 0 m W Q) (f1ZProd m 0 Q W) := by
    intro m Q hQ
    have hZ_s := h4c2d_f1ZAdjoint_analytic hF1 hZ_coc.1
    have hAdW : f1ZEqOn U2 (g5Ad W m Q) Q := by
      have h1 : f1ZEqOn U2 (g5Ad W m Q) (g5Ad (f1ZAdjoint 0 Z_coc) m (g5Ad Z2' m Q)) :=
        h4c2d_f1ZEqOn_symm (h4c2d_g5Ad_comp hF1 hZ_s hZ2'.1 hQ)
      have h2 : f1ZEqOn U2 (g5Ad (f1ZAdjoint 0 Z_coc) m (g5Ad Z2' m Q))
          (g5Ad (f1ZAdjoint 0 Z_coc) m (g5Ad Z_coc m Q)) :=
        h4c2d_g5Ad_congr_right hU2o hU2c_con _ m (hAdEq m Q hQ)
      have h3 : f1ZEqOn U2 (g5Ad (f1ZAdjoint 0 Z_coc) m (g5Ad Z_coc m Q))
          (g5Ad (f1ZProd 0 0 (f1ZAdjoint 0 Z_coc) Z_coc) m Q) :=
        h4c2d_g5Ad_comp hF1 hZ_s hZ_coc.1 hQ
      have h4 : f1ZEqOn U2 (g5Ad (f1ZProd 0 0 (f1ZAdjoint 0 Z_coc) Z_coc) m Q) Q :=
        h4c2d_f1ZEqOn_trans (h4c2d_g5Ad_congr_left hU2o hU2c_con hZ_coc.2.2.1 m Q)
          (h4c2d_g5Ad_one hF1 hQ)
      exact h4c2d_f1ZEqOn_trans h1 (h4c2d_f1ZEqOn_trans h2 (h4c2d_f1ZEqOn_trans h3 h4))
    -- Multiply `W Q W^* = Q` on the right by `W`.
    have hWQ : f1ZIsAnalytic m U2 (f1ZProd 0 m W Q) := by
      simpa [zero_add] using h4c2d_f1ZProd_analytic hF1 hW_u.1 hQ
    have hWs := h4c2d_f1ZAdjoint_analytic hF1 hW_u.1
    have hR1 : f1ZEqOn U2 (f1ZProd m 0 (g5Ad W m Q) W) (f1ZProd m 0 Q W) :=
      h4c2d_f1ZProd_congr_left hU2o m 0 hAdW W
    have hL1 : f1ZEqOn U2 (f1ZProd m 0 (g5Ad W m Q) W)
        (f1ZProd m 0 (f1ZProd 0 m W Q) (f1ZProd 0 0 (f1ZAdjoint 0 W) W)) := by
      unfold g5Ad
      simpa [add_zero] using h4c2d_f1ZProd_assoc hF1 hWQ hWs hW_u.1
    have hL2 : f1ZEqOn U2 (f1ZProd m 0 (f1ZProd 0 m W Q) (f1ZProd 0 0 (f1ZAdjoint 0 W) W))
        (f1ZProd 0 m W Q) :=
      h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_right hU2o m 0 _ hW_u.2.2.1)
        (h4c2d_f1ZProd_one_right hF1 hWQ)
    exact h4c2d_f1ZEqOn_trans (h4c2d_f1ZEqOn_symm (h4c2d_f1ZEqOn_trans hL1 hL2)) hR1
  have hW_one : f1ZEqOn U2 W f1ZOne := h4c2d_unitary_comm_all_eq_one hF1 hC2a hW_u.1 hW_u.2.1 hW_comm
  have hZ2'_eq : f1ZEqOn U2 Z2' Z_coc := by
    have h1 : f1ZEqOn U2 (f1ZProd 0 0 Z_coc W) (f1ZProd 0 0 Z_coc f1ZOne) :=
      h4c2d_f1ZProd_congr_right hU2o 0 0 Z_coc hW_one
    have h2 : f1ZEqOn U2 (f1ZProd 0 0 Z_coc W) Z2' :=
      h4c2d_f1ZEqOn_trans
        (h4c2d_f1ZEqOn_symm (h4c2d_f1ZProd0_assoc hF1 hZ_coc.1
          (h4c2d_f1ZAdjoint_analytic hF1 hZ_coc.1) hZ2'.1))
        (h4c2d_f1ZEqOn_trans (h4c2d_f1ZProd_congr_left hU2o 0 0 hZ_coc.2.2.2 Z2')
          (h4c2d_f1ZProd_one_left hF1 hZ2'.1))
    exact h4c2d_f1ZEqOn_trans (h4c2d_f1ZEqOn_symm h2)
      (h4c2d_f1ZEqOn_trans h1 (h4c2d_f1ZProd_one_right hF1 hZ_coc.1))
  -- Module square of `j2'` matches `Z2'`.
  have hMod2_congr := hMod2.2.2.2.2.1
  have hMod2_an := hMod2.2.2.2.2.2.1
  have hMod2_mul := hMod2.2.2.2.2.2.2.2.1
  have hMod2_princ := hMod2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hModSq2' : ∀ (d : ℤ) (w : OpModSec), opModIsAnalytic d W2 w →
      opModEqOn W2 (j2'_c (opModSecConj (j2' (opModSecConj w)))) (O2.modAct 0 j Z2' w) := by
    intro d w hw
    have hwbar := h4c2d_opModSecConj_analytic hC2a hw
    have hj2w : opModIsAnalytic d W2c (j2 (opModSecConj w)) := hj2.2.2.2.1 d _ hwbar
    have hActPc_a : opModIsAnalytic d W2c (O2.modAct 0 cj P_c (j2 (opModSecConj w))) := by
      simpa [zero_add] using hMod2_an cj U2c W2c 0 d _ _ hL2c hPc.1 hj2w
    have hj2'w_eq : opModEqOn W2c (j2' (opModSecConj w)) (O2.modAct 0 cj P_c (j2 (opModSecConj w))) :=
      hj2'_rel d _ hwbar
    have hj2'w_a : opModIsAnalytic d W2c (j2' (opModSecConj w)) :=
      h4c2d_opModIsAnalytic_congr hActPc_a (h4c2d_opModEqOn_symm hj2'w_eq)
    have h1 : opModEqOn (opConjModDom W2c)
        (opModSecConj (j2' (opModSecConj w)))
        ((conjOpTuple O2).modAct 0 cj (f1ZConj P_c) (opModSecConj (j2 (opModSecConj w)))) := by
      rw [h4c2d_conjOpTuple_modAct0, h4c2d_f1ZConj_invol, h4c2d_opModSecConj_invol]
      exact h4c2d_opModSecConj_eqOn hj2'w_eq
    have h1a : opModIsAnalytic d (opConjModDom W2c) (opModSecConj (j2' (opModSecConj w))) :=
      h4c2d_opModSecConj_analytic hC2a hj2'w_a
    have h1b : opModIsAnalytic d (opConjModDom W2c)
        ((conjOpTuple O2).modAct 0 cj (f1ZConj P_c) (opModSecConj (j2 (opModSecConj w)))) := by
      rw [h4c2d_conjOpTuple_modAct0, h4c2d_f1ZConj_invol, h4c2d_opModSecConj_invol]
      exact h4c2d_opModSecConj_analytic hC2a hActPc_a
    have h2 : opModEqOn W2 (j2'_c (opModSecConj (j2' (opModSecConj w))))
        (O2.modAct 0 j P (j2_c (opModSecConj (j2' (opModSecConj w))))) :=
      hj2'c_rel d _ h1a
    have h3a : opModEqOn W2 (j2_c (opModSecConj (j2' (opModSecConj w))))
        (j2_c ((conjOpTuple O2).modAct 0 cj (f1ZConj P_c) (opModSecConj (j2 (opModSecConj w))))) :=
      hj2c.1 d _ _ h1a h1b h1
    have h3b : opModEqOn W2
        (j2_c ((conjOpTuple O2).modAct 0 cj (f1ZConj P_c) (opModSecConj (j2 (opModSecConj w)))))
        (O2.modAct 0 j (J2_c (f1ZConj P_c)) (j2_c (opModSecConj (j2 (opModSecConj w))))) :=
      hj2c.2.2.2.2 0 d _ _ hPc_bar.1 (h4c2d_opModSecConj_analytic hC2a hj2w)
    have hj2c_j2w : opModIsAnalytic d W2 (j2_c (opModSecConj (j2 (opModSecConj w)))) :=
      hj2c.2.2.2.1 d _ (h4c2d_opModSecConj_analytic hC2a hj2w)
    have hZ2w : opModIsAnalytic d W2 (O2.modAct 0 j Z2 w) := by
      simpa [zero_add] using hMod2_an j U2 W2 0 d _ _ hL2 hZ2.1 hw
    have h3c : opModEqOn W2
        (O2.modAct 0 j (J2_c (f1ZConj P_c)) (j2_c (opModSecConj (j2 (opModSecConj w)))))
        (O2.modAct 0 j (J2_c (f1ZConj P_c)) (O2.modAct 0 j Z2 w)) :=
      hMod2_congr j U2 W2 0 d _ _ _ _ hL2 hJ2c_Pc.1 hJ2c_Pc.1 hj2c_j2w hZ2w
        (h4c2d_f1ZEqOn_refl _) (hModSq2 d w hw)
    have h3 := h4c2d_opModEqOn_trans h3a (h4c2d_opModEqOn_trans h3b h3c)
    have h3L_a : opModIsAnalytic d W2 (j2_c (opModSecConj (j2' (opModSecConj w)))) :=
      hj2c.2.2.2.1 d _ h1a
    have h3R_a : opModIsAnalytic d W2 (O2.modAct 0 j (J2_c (f1ZConj P_c)) (O2.modAct 0 j Z2 w)) := by
      simpa [zero_add] using hMod2_an j U2 W2 0 d _ _ hL2 hJ2c_Pc.1 hZ2w
    have h4 : opModEqOn W2
        (O2.modAct 0 j P (j2_c (opModSecConj (j2' (opModSecConj w)))))
        (O2.modAct 0 j P (O2.modAct 0 j (J2_c (f1ZConj P_c)) (O2.modAct 0 j Z2 w))) :=
      hMod2_congr j U2 W2 0 d _ _ _ _ hL2 hP.1 hP.1 h3L_a h3R_a (h4c2d_f1ZEqOn_refl _) h3
    have h5 : opModEqOn W2
        (O2.modAct 0 j P (O2.modAct 0 j (J2_c (f1ZConj P_c)) (O2.modAct 0 j Z2 w)))
        (O2.modAct 0 j (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) (O2.modAct 0 j Z2 w)) :=
      h4c2d_opModEqOn_symm (hMod2_mul j U2 W2 0 0 d _ _ _ hL2 hP.1 hJ2c_Pc.1 hZ2w)
    have h6 : opModEqOn W2
        (O2.modAct 0 j (f1ZProd 0 0 P (J2_c (f1ZConj P_c))) (O2.modAct 0 j Z2 w))
        (O2.modAct 0 j Z_coc w) :=
      h4c2d_opModEqOn_symm
        (hMod2_mul j U2 W2 0 0 d _ _ _ hL2 (h4c2d_f1ZProd0_analytic hF1 hP.1 hJ2c_Pc.1) hZ2.1 hw)
    have h7 : opModEqOn W2 (O2.modAct 0 j Z_coc w) (O2.modAct 0 j Z2' w) :=
      hMod2_congr j U2 W2 0 d _ _ _ _ hL2 hZ_coc.1 hZ2'.1 hw hw
        (h4c2d_f1ZEqOn_symm hZ2'_eq) (h4c2d_opModEqOn_refl _)
    exact h4c2d_opModEqOn_trans h2
      (h4c2d_opModEqOn_trans h4 (h4c2d_opModEqOn_trans h5 (h4c2d_opModEqOn_trans h6 h7)))
  -- Degree-0 root-germ and principal-symbol preservation under `P_c`.
  refine ⟨hZ_coc, hZ2'_eq, hModSq2', ?_⟩
  intro w p hp hj2a hj2'a
  have hRel : opModEqOn W2c (j2' w.val) (O2.modAct 0 cj P_c (j2 w.val)) := hj2'_rel 0 w.val w.property
  refine ⟨?_, ?_⟩
  · apply Quot.sound
    refine ⟨U2c, W2c, hL2c, hp, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
      ⟨j2' w.val, hj2'a⟩, ⟨j2 w.val, hj2a⟩, h4c2d_opModEqOn_refl _, h4c2d_opModEqOn_refl _, ?_⟩
    apply Quot.sound
    have h0a : opModIsAnalytic 0 W2c h4c2d_opModZero :=
      h4c2d_opModZero_analytic hL2c.2.2.2.1 hL2c.2.2.2.2.1
    have hP0 : f1Principal 0 P_c (h1SymbolSkyLift O2 0 cj p) = 1 :=
      hPc.2.1.2 _ (hL2c.2.2.2.2.2.2 p hp).2
    exact H1SymbolFiberRel.balance P_c hPc.1 ⟨j2 w.val, hj2a⟩ ⟨h4c2d_opModZero, h0a⟩
      (fun d x hx => by simpa [opModAdd, h4c2d_opModZero] using hRel d x hx)
      (fun d x hx => by simp [opModAdd, h4c2d_opModZero, opModSmul, hP0])
  · have hEqPt : opModPrincipal 0 (j2' w.val) p.1 p.2 =
        opModPrincipal 0 (O2.modAct 0 cj P_c (j2 w.val)) p.1 p.2 := hRel 0 p hp
    exact hEqPt.trans (hMod2_princ cj U2c W2c P_c (j2 w.val) hL2c hPc.1 hPc.2.1 hj2a p hp)

/-! ### 6. Main Theorem Assembly -/

theorem S_h_4c2d_real_structure_transport_v1_v1
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2d_real_structure_transport_v1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Clause (1): Antilinear conjugation functoriality.
  · exact ⟨fun _ _ hP => h4c2d_f1ZConj_unitary hF1 hC2a hP,
      fun _ _ _ _ hT hP => h4c2d_f1ZConj_g5Ad hF1 hC2a hT hP,
      fun _ _ _ hv => h4c2d_opModSecConj_analytic hC2a hv,
      fun O i P v => h4c2d_conjOpTuple_modAct0 O i P v⟩
  -- Clause (2): Unconditional operator real-structure transport & pairwise overlap descent.
  · refine ⟨?_, ?_, ?_⟩
    · intro U1 U1c U2 ΦJ1 ΦJ1c Φk ΦkInv J1 J1_c k kInv k_c k_cInv Z1 U_c V
        hΦJ1c hΦk hJ1 hJ1c hk hkInv hZ1 hUc hV hSq1 hRTc hRTk
      exact h4c2d_op_transport_square hF1 hC2a U1 U1c U2 ΦJ1 ΦJ1c Φk ΦkInv
        J1 J1_c k kInv k_c k_cInv Z1 U_c V hΦJ1c hΦk hJ1 hJ1c hk hkInv
        hZ1 hUc hV hSq1 hRTc hRTk
    · intro U1 U1c U2 U2c ΦJ1 ΦJ1c Φk ΦkInv Φkc J1 J1_c k kInv k_c k_cInv Z1 Z1_c
        hΦJ1c hΦk hΦkc hJ1 hJ1c hk hkInv hkc hSq1 hRTc hRTk hRTkInv
      exact h4c2d_op_transport_literal_square hF1 hC2a U1 U1c U2 U2c ΦJ1 ΦJ1c Φk ΦkInv Φkc
        J1 J1_c k kInv k_c k_cInv Z1 Z1_c hΦJ1c hΦk hΦkc
        hJ1 hJ1c hk hkInv hkc hSq1 hRTc hRTk hRTkInv
    · intro U2_j U1_j U1_i U1_cj U1_ci U2_cj U2_ci
        Φ_o1 Φ_o1c Φ_o2c Φ_kj Φ_J1i Φ_J1j Φ_kci Φ_kcj
        phi2_ij phi1_ij phi1_cicj phi2_cicj kInv_i kInv_j J1_i J1_j k_ci k_cj uTi uT1 uTk
        hΦJ1i hΦkci hphi1 hphi1c hphi2c hkj hJ1i hJ1j hkci hkcj huTi huT1 huTk
        hOv_ki hOv_J1 hOv_kc
      exact h4c2d_op_transport_overlap hF1 hC2a U2_j U1_j U1_i U1_cj U1_ci U2_cj U2_ci
        Φ_o1 Φ_o1c Φ_o2c Φ_kj Φ_J1i Φ_J1j Φ_kci Φ_kcj
        phi2_ij phi1_ij phi1_cicj phi2_cicj kInv_i kInv_j J1_i J1_j k_ci k_cj uTi uT1 uTk
        hΦJ1i hΦkci hphi1 hphi1c hphi2c hkj hJ1i hJ1j hkci hkcj
        huTi huT1 huTk hOv_ki hOv_J1 hOv_kc
  -- Clause (3): Unconditional framed module real-structure transport.
  · intro ι κ O1 O2 i ci j cj U1 U1c U2 U2c W1 W1c W2 W2c
      ΦJ1 ΦJ1c Φk ΦkInv ΦkcInv J1 J1_c k kInv k_c k_cInv Z1 U_c V j1 j1_c F FInv F_c F_cInv
      hMod1 hMod2 hL1 hL1c hL2 hL2c hJ1 hJ1c hk hkInv hkcInv hZ1 hUc hV
      hj1 hj1c hF hFInv hFc hFcInv hModSq1 hRTFc hRTF
    exact ⟨h4c2d_mod_semi_transport hC2a hMod1 hMod2 hL1 hL2 hJ1 hkInv hj1 hFInv hFc,
      h4c2d_mod_semi_transport hC2a hMod1 hMod2 hL1c hL2c hJ1c hkcInv hj1c hFcInv hF,
      fun d w hw => h4c2d_mod_square_transport hF1 hC2a hMod1 hMod2 hL1 hL1c hL2 hJ1c hk
        hZ1 hUc hV hj1 hj1c hF hFInv hFc hFcInv hModSq1 hRTFc hRTF d w hw⟩
  -- Clause (4): H.4 uniqueness, prescribed real-structure identification, & real Lorentz spin.
  · refine ⟨?_, ?_⟩
    · intro κ O2 j cj U2 U2c W2 W2c ΦJ2 ΦJ2c J2 J2_c J2' J2'_c Z2 Z2' P P_c j2 j2_c j2' j2'_c
        hMod2 hL2 hL2c hΦJ2c hJ2 hJ2c hZ2 hZ2' hP hPc hSq2 hSq2' hJ2'_rel hJ2'c_rel
        hj2 hj2c hModSq2 hj2'_rel hj2'c_rel
      exact h4c2d_prescribed_real_uniqueness hF1 hC2a O2 j cj U2 U2c W2 W2c ΦJ2 ΦJ2c
        J2 J2_c J2' J2'_c Z2 Z2' P P_c j2 j2_c j2' j2'_c hMod2 hL2 hL2c hΦJ2c hJ2 hJ2c
        hZ2 hZ2' hP hPc hSq2 hSq2' hJ2'_rel hJ2'c_rel hj2 hj2c hModSq2 hj2'_rel hj2'c_rel
    · intro A
      refine ⟨⟨fun h => Prod.ext ?_ h.symm, fun h => (congrArg Prod.snd h).symm⟩, ?_, ?_, ?_⟩
      · change FullSpinLorentz.conjugateFactor A.2 = A.1
        rw [h, FullSpinLorentz.conjugateFactor_conjugateFactor]
      · exact Prod.ext (FullSpinLorentz.conjugateFactor_conjugateFactor A.1)
          (FullSpinLorentz.conjugateFactor_conjugateFactor A.2)
      · change (1 : FullSpinGroup.Factor) = FullSpinLorentz.conjugateFactor 1
        exact FullSpinLorentz.conjugateFactor_one.symm
      · change FullSpinGroup.minusIdentity =
          FullSpinLorentz.conjugateFactor FullSpinGroup.minusIdentity
        exact FullSpinLorentz.conjugateFactor_minusIdentity.symm

end ProjectiveTwistorEinsteinGerms.Cards

end

