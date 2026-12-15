module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_universal_darboux_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_designA_square_cocycle_v1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Symbol, Conjugation, Unitary, and Contact-Symplectomorphism Primitives -/

private lemma s34a1b2_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)

private lemma s34a1b2_conjSym_invol (P : F1ZSym) : f1ZConj (f1ZConj P) = P := by
  funext d y p; simp [f1ZConj, s34a1b2_conjVec_invol]

private lemma s34a1b2_conjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) :
    IsOpen (f1ConjPhaseSet U) :=
  hU.preimage ((continuous_pi fun k => continuous_star.comp (continuous_apply k)).comp continuous_fst
    |>.prodMk ((continuous_pi fun k => continuous_star.comp (continuous_apply k)).comp continuous_snd))

private lemma s34a1b2_conjPhaseSet_conic {U : Set F1PhasePt} (hU : f1IsConic U) :
    f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  have hSm : conjVec (c • q.2) = star c • conjVec q.2 := by funext k; simp [conjVec, star_mul, mul_comm]
  change (conjVec q.1, conjVec (c • q.2)) ∈ U
  rw [hSm]; exact hU _ hq (star c) (star_ne_zero.mpr hc)

private lemma s34a1b2_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm

private lemma s34a1b2_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma s34a1b2_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hSub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hSub hq)

private lemma s34a1b2_f1ZEqOn_conj {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj P) (f1ZConj Q) := fun d q hq =>
  congrArg star (h d (conjVec q.1, conjVec q.2) hq)

private lemma s34a1b2_principal_prod (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact,
    f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma s34a1b2_firstUnit_prod (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q)
    (hP1 : f1FirstUnitClass U P) (hQ1 : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  have hAn := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U 0 0 P Q hP hQ
  refine ⟨hAn.1, fun q hq => ?_⟩
  have h := s34a1b2_principal_prod 0 0 P Q q
  dsimp only [f1Principal] at h
  simp only [add_zero] at h
  rw [h, hP1.2 q hq, hQ1.2 q hq, mul_one]

private lemma s34a1b2_firstUnit_adj (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hP1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  have hAn := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 P hP
  refine ⟨hAn.1, fun q hq => ?_⟩
  have hAdj := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.2 hP.2).2.2.2.2.1 q hq
  change f1DropAdjoint (f1ToDrop 0 P) 0 q.1 q.2 = 1
  rw [hAdj]; simp [f1ToDrop, hP1.2 q hq]

private lemma s34a1b2_adj_prod (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n P Q hP hQ

private lemma s34a1b2_g5Unit_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U)
    (hP : g5IsNormalizedUnitary U P) : g5IsNormalizedUnitary V P :=
  ⟨hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U V P hVo hVc hSub hP.1,
   ⟨fun d hd q hq => hP.2.1.1 d hd q (hSub hq), fun q hq => hP.2.1.2 q (hSub hq)⟩,
   s34a1b2_f1ZEqOn_mono hSub hP.2.2.1, s34a1b2_f1ZEqOn_mono hSub hP.2.2.2⟩

private lemma s34a1b2_g5Unit_conj (hF1 : T_f_1_local_model_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {U : Set F1PhasePt} {P : F1ZSym} (hP : g5IsNormalizedUnitary U P) :
    g5IsNormalizedUnitary (f1ConjPhaseSet U) (f1ZConj P) := by
  have hOne : f1ZConj f1ZOne = f1ZOne := by
    funext d y p; simp only [f1ZConj, f1ZOne, f1OfDrop, f1DropOne]; split_ifs <;> simp
  have hAdjAn := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 P hP.1
  have hL := hC2a.2.1.2.2.1 U 0 0 (f1ZAdjoint 0 P) P hAdjAn hP.1
  have hR := hC2a.2.1.2.2.1 U 0 0 P (f1ZAdjoint 0 P) hP.1 hAdjAn
  have hAd := hC2a.2.1.2.2.2.1 U 0 P hP.1
  have hPr := hF1.2.2.2.2.2.2.2.2.2.2.2.1 (f1ConjPhaseSet U) (s34a1b2_conjPhaseSet_open hP.1.2.1)
  refine ⟨hC2a.2.1.1 0 U P hP.1, hC2a.2.1.2.1 U P hP.2.1, ?_, ?_⟩
  · refine s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (s34a1b2_f1ZEqOn_symm hAd) (fun _ _ _ => rfl))
      (s34a1b2_f1ZEqOn_trans (s34a1b2_f1ZEqOn_symm hL) ?_)
    rw [← hOne]; exact s34a1b2_f1ZEqOn_conj hP.2.2.1
  · refine s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) (s34a1b2_f1ZEqOn_symm hAd))
      (s34a1b2_f1ZEqOn_trans (s34a1b2_f1ZEqOn_symm hR) ?_)
    rw [← hOne]; exact s34a1b2_f1ZEqOn_conj hP.2.2.2

private lemma s34a1b2_g5Unit_prod (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : g5IsNormalizedUnitary U P) (hQ : g5IsNormalizedUnitary U Q) :
    g5IsNormalizedUnitary U (f1ZProd 0 0 P Q) := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hPr := hF1_7.1 U hP.1.2.1
  have hAssoc := hF1_7.2.2.1 U
  have hOneL := hF1_7.2.2.2.1 U
  have hPa_an := hF1_6.2.2.2.2.2.2.2.2.1 U 0 P hP.1
  have hQa_an := hF1_6.2.2.2.2.2.2.2.2.1 U 0 Q hQ.1
  have hPQ_an := hF1_6.2.2.2.2.2.2.2.1 U 0 0 P Q hP.1 hQ.1
  have hAdj := s34a1b2_adj_prod hF1 hP.1 hQ.1
  refine ⟨hPQ_an, s34a1b2_firstUnit_prod hF1 hP.1 hQ.1 hP.2.1 hQ.2.1, ?_, ?_⟩
  · refine s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hAdj (fun _ _ _ => rfl))
      (s34a1b2_f1ZEqOn_trans (hAssoc 0 0 0 _ _ _ hQa_an hPa_an hPQ_an) ?_)
    have hMid : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 P Q)) Q :=
      s34a1b2_f1ZEqOn_trans (s34a1b2_f1ZEqOn_symm (hAssoc 0 0 0 _ P Q hPa_an hP.1 hQ.1))
        (s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hP.2.2.1 (fun _ _ _ => rfl)) (hOneL 0 Q hQ.1))
    exact s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hMid) hQ.2.2.1
  · refine s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hAdj)
      (s34a1b2_f1ZEqOn_trans (hAssoc 0 0 0 P Q _ hP.1 hQ.1
        (hF1_6.2.2.2.2.2.2.2.1 U 0 0 _ _ hQa_an hPa_an)) ?_)
    have hMid : f1ZEqOn U (f1ZProd 0 0 Q (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P))) (f1ZAdjoint 0 P) :=
      s34a1b2_f1ZEqOn_trans (s34a1b2_f1ZEqOn_symm (hAssoc 0 0 0 Q _ _ hQ.1 hQa_an hPa_an))
        (s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hQ.2.2.2 (fun _ _ _ => rfl)) (hOneL 0 _ hPa_an))
    exact s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hMid) hP.2.2.2

private lemma s34a1b2_g5Unit_map (hF1 : T_f_1_local_model_v1)
    {V_src V_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt} {P : F1ZSym}
    (hTo : IsOpen V_tgt) (hMap : Set.MapsTo Φ V_tgt V_src)
    (hL : f1IsLocalOpMap V_src V_tgt φ (fun f q => f (Φ q)))
    (hP : g5IsNormalizedUnitary V_src P) :
    g5IsNormalizedUnitary V_tgt (φ P) := by
  have hPa_an := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 V_src 0 P hP.1
  have hφP := hL.2.2.2.2.1 0 P hP.1
  have hPr := hF1.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt hTo
  have hAd := hL.2.2.2.2.2.2 0 P hP.1
  refine ⟨hφP.1, ⟨hφP.1.1, fun q hq => by
      change f1Principal 0 (φ P) q = 1; rw [hφP.2 q hq]; exact hP.2.1.2 (Φ q) (hMap hq)⟩, ?_, ?_⟩
  · exact s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (s34a1b2_f1ZEqOn_symm hAd) (fun _ _ _ => rfl))
      (s34a1b2_f1ZEqOn_trans (s34a1b2_f1ZEqOn_symm (hL.2.2.2.2.2.1 0 0 _ _ hPa_an hP.1))
        (s34a1b2_f1ZEqOn_trans (hL.1 _ _ hP.2.2.1) hL.2.1))
  · exact s34a1b2_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) (s34a1b2_f1ZEqOn_symm hAd))
      (s34a1b2_f1ZEqOn_trans (s34a1b2_f1ZEqOn_symm (hL.2.2.2.2.2.1 0 0 _ _ hP.1 hPa_an))
        (s34a1b2_f1ZEqOn_trans (hL.1 _ _ hP.2.2.2) hL.2.1))

private lemma s34a1b2_g5Ad_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hUo : IsOpen U)
    {P : F1ZSym} {m : ℤ} {A B : F1ZSym} (hAB : f1ZEqOn U A B) :
    f1ZEqOn U (g5Ad P m A) (g5Ad P m B) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo m 0 _ _ _ _
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo 0 m P P A B (fun _ _ _ => rfl) hAB) (fun _ _ _ => rfl)

private lemma s34a1b2_g5Ad_map (hF1 : T_f_1_local_model_v1)
    {V_src V_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hTo : IsOpen V_tgt) (hL : f1IsLocalOpMap V_src V_tgt φ E)
    {P A : F1ZSym} {m : ℤ} (hP : f1ZIsAnalytic 0 V_src P) (hA : f1ZIsAnalytic m V_src A) :
    f1ZEqOn V_tgt (φ (g5Ad P m A)) (g5Ad (φ P) m (φ A)) := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hPa := hF1_6.2.2.2.2.2.2.2.2.1 V_src 0 P hP
  have hPA : f1ZIsAnalytic m V_src (f1ZProd 0 m P A) := by
    simpa only [zero_add] using hF1_6.2.2.2.2.2.2.2.1 V_src 0 m P A hP hA
  refine s34a1b2_f1ZEqOn_trans (hL.2.2.2.2.2.1 m 0 _ _ hPA hPa) ?_
  exact hF1.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt hTo m 0 _ _ _ _ (hL.2.2.2.2.2.1 0 m P A hP hA) (hL.2.2.2.2.2.2 0 P hP)

private lemma s34a1b2_g5Ad_conj (hF1 : T_f_1_local_model_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {U : Set F1PhasePt} {P A : F1ZSym} {m : ℤ}
    (hP : f1ZIsAnalytic 0 U P) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn (f1ConjPhaseSet U) (f1ZConj (g5Ad P m A)) (g5Ad (f1ZConj P) m (f1ZConj A)) := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hPa := hF1_6.2.2.2.2.2.2.2.2.1 U 0 P hP
  have hPA : f1ZIsAnalytic m U (f1ZProd 0 m P A) := by
    simpa only [zero_add] using hF1_6.2.2.2.2.2.2.2.1 U 0 m P A hP hA
  refine s34a1b2_f1ZEqOn_trans (hC2a.2.1.2.2.1 U m 0 _ _ hPA hPa) ?_
  exact hF1.2.2.2.2.2.2.2.2.2.2.2.1 (f1ConjPhaseSet U) (s34a1b2_conjPhaseSet_open hP.2.1) m 0 _ _ _ _
    (hC2a.2.1.2.2.1 U 0 m P A hP hA) (hC2a.2.1.2.2.2.1 U 0 P hP)

private lemma s34a1b2_g5Ad_comp (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {P Q A : F1ZSym} {m : ℤ}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (g5Ad P m (g5Ad Q m A)) (g5Ad (f1ZProd 0 0 P Q) m A) := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hPr := hF1_7.1 U hP.2.1
  have hAssoc := hF1_7.2.2.1 U
  have hPa := hF1_6.2.2.2.2.2.2.2.2.1 U 0 P hP
  have hQa := hF1_6.2.2.2.2.2.2.2.2.1 U 0 Q hQ
  have hQA : f1ZIsAnalytic m U (f1ZProd 0 m Q A) := by
    simpa only [zero_add] using hF1_6.2.2.2.2.2.2.2.1 U 0 m Q A hQ hA
  have hPQA : f1ZIsAnalytic m U (f1ZProd 0 m (f1ZProd 0 0 P Q) A) := by
    simpa only [zero_add] using hF1_6.2.2.2.2.2.2.2.1 U 0 m _ A
      (hF1_6.2.2.2.2.2.2.2.1 U 0 0 P Q hP hQ) hA
  have h1 : f1ZEqOn U (f1ZProd 0 m P (f1ZProd m 0 (f1ZProd 0 m Q A) (f1ZAdjoint 0 Q)))
      (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 P Q) A) (f1ZAdjoint 0 Q)) := by
    have ha1 := s34a1b2_f1ZEqOn_symm (hAssoc 0 m 0 P (f1ZProd 0 m Q A) (f1ZAdjoint 0 Q) hP hQA hQa)
    have ha2 := s34a1b2_f1ZEqOn_symm (hAssoc 0 0 m P Q A hP hQ hA)
    simp only [zero_add, add_zero] at ha1 ha2
    exact s34a1b2_f1ZEqOn_trans ha1 (hPr m 0 _ _ _ _ ha2 (fun _ _ _ => rfl))
  refine s34a1b2_f1ZEqOn_trans (hPr m 0 _ _ _ _ h1 (fun _ _ _ => rfl)) ?_
  have h2 := hAssoc m 0 0 (f1ZProd 0 m (f1ZProd 0 0 P Q) A) (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P) hPQA hQa hPa
  refine s34a1b2_f1ZEqOn_trans (by simpa only [add_zero] using h2) ?_
  exact hPr m 0 _ _ _ _ (fun _ _ _ => rfl) (s34a1b2_f1ZEqOn_symm (s34a1b2_adj_prod hF1 hP hQ))

private lemma s34a1b2_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s34a1b2_contactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) =
      ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, s34a1b2_phaseToContact_smul q ht]) (funext fun l => ?_)
  fin_cases l <;> simp [f1ContactSymplect, f1ContactToPhase, s34a1b2_phaseToContact_smul q ht] <;> ring

private lemma s34a1b2_opCompPhaseMap_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, t • q.2) =
      ((opCompPhaseMap O1 h i j q).1, t • (opCompPhaseMap O1 h i j q).2) := by
  refine Prod.ext (by simp [opCompPhaseMap, f1ContactToPhase, s34a1b2_phaseToContact_smul q ht]) (funext fun l => ?_)
  fin_cases l <;> simp [opCompPhaseMap, f1ContactToPhase, s34a1b2_phaseToContact_smul q ht] <;> ring

private lemma s34a1b2_contactSymplect_conj {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι) (q : F1PhasePt) :
    f1ContactSymplect ((conjOpTuple O).phiY i j) ((conjOpTuple O).cY i j) (conjVec q.1, conjVec q.2) =
      (conjVec (f1ContactSymplect (O.phiY i j) (O.cY i j) q).1,
       conjVec (f1ContactSymplect (O.phiY i j) (O.cY i j) q).2) := by
  have hP2C : f1PhaseToContact (conjVec q.1, conjVec q.2) = conjVec (f1PhaseToContact q) := by
    funext l; fin_cases l <;> simp [f1PhaseToContact, conjVec]
  have hPhi : (conjOpTuple O).phiY i j (conjVec (f1PhaseToContact q)) =
      conjVec (O.phiY i j (f1PhaseToContact q)) := by
    change conjVec (O.phiY i j (conjVec (conjVec (f1PhaseToContact q)))) = _
    rw [s34a1b2_conjVec_invol]
  have hC : (conjOpTuple O).cY i j (conjVec (f1PhaseToContact q)) =
      star (O.cY i j (f1PhaseToContact q)) := by
    change star (O.cY i j (conjVec (conjVec (f1PhaseToContact q)))) = _
    rw [s34a1b2_conjVec_invol]
  dsimp only [f1ContactSymplect]
  rw [hP2C, hPhi, hC]
  refine Prod.ext (funext fun l => ?_) (funext fun l => ?_)
  · fin_cases l <;> simp [f1ContactToPhase, conjVec]
  · fin_cases l <;> simp [f1ContactToPhase, conjVec, star_mul, star_inv₀] <;> ring

private lemma s34a1b2_contactSymplect_inv {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (a b : ι) {q : F1PhasePt} (hq : q ∈ O.OOp a b) :
    f1ContactSymplect (O.phiY b a) (O.cY b a) (f1ContactSymplect (O.phiY a b) (O.cY a b) q) = q := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hL : IsHoloLineBundle O.UY O.OY O.phiY O.cY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hqSec : q.2 0 ≠ 0 := (hO.2.2.2.2.1 a).1 ((hO.1.2.1 a b).2.2 hq)
  have hyO : f1PhaseToContact q ∈ O.OY a b := (hO.2.2.2.2.2.1 a b).1 hq
  have hcProd : O.cY b a (O.phiY a b (f1PhaseToContact q)) * O.cY a b (f1PhaseToContact q) = 1 := by
    have h1 := hL.2.2 a b a (f1PhaseToContact q) hyO (hA.2.2.2.2.1 a b hyO)
    rwa [hL.2.1 a _ ((hA.2.1 a b).2 hyO)] at h1
  have hc1_ne : O.cY a b (f1PhaseToContact q) ≠ 0 := right_ne_zero_of_mul_eq_one hcProd
  have hc2_inv : (O.cY b a (O.phiY a b (f1PhaseToContact q)))⁻¹ = O.cY a b (f1PhaseToContact q) :=
    inv_eq_of_mul_eq_one_right hcProd
  have ht_ne : (O.cY a b (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc1_ne) hqSec
  have hP2C : f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q) =
      O.phiY a b (f1PhaseToContact q) := by
    funext l
    fin_cases l <;> simp [f1ContactSymplect, f1PhaseToContact, f1ContactToPhase]
    all_goals exact mul_div_cancel_left₀ _ ht_ne
  have hStep : f1ContactSymplect (O.phiY b a) (O.cY b a) (f1ContactSymplect (O.phiY a b) (O.cY a b) q) =
      f1ContactToPhase (O.phiY b a (f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q)))
        ((O.cY b a (f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q)))⁻¹ *
          (f1ContactSymplect (O.phiY a b) (O.cY a b) q).2 0) := rfl
  rw [hStep, hP2C, hA.2.2.2.2.2.1 a b _ hyO,
    show (f1ContactSymplect (O.phiY a b) (O.cY a b) q).2 0 = (O.cY a b (f1PhaseToContact q))⁻¹ * q.2 0 from rfl,
    hc2_inv, mul_inv_cancel_left₀ hc1_ne]
  refine Prod.ext (funext fun l => by fin_cases l <;> rfl) (funext fun l => ?_)
  fin_cases l <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hqSec]

private lemma s34a1b2_image_open_conic
    (hS32c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (a b : ι)
    {W : Set F1PhasePt} (hWo : IsOpen W) (hWc : f1IsConic W) (hWoop : W ⊆ O.OOp a b) :
    let φ := f1ContactSymplect (O.phiY a b) (O.cY a b)
    IsOpen (φ '' W) ∧ f1IsConic (φ '' W) ∧ φ '' W ⊆ O.OOp b a := by
  dsimp only
  set φ := f1ContactSymplect (O.phiY a b) (O.cY a b)
  set φInv := f1ContactSymplect (O.phiY b a) (O.cY b a)
  have hEq : φ '' W = {z ∈ O.OOp b a | φInv z ∈ W} := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(hO.2.2.2.2.2.1 a b).2 (hWoop hw), ?_⟩
      change f1ContactSymplect (O.phiY b a) (O.cY b a) (f1ContactSymplect (O.phiY a b) (O.cY a b) w) ∈ W
      rw [s34a1b2_contactSymplect_inv hO a b (hWoop hw)]; exact hw
    · rintro ⟨hzO, hzW⟩
      exact ⟨φInv z, hzW, s34a1b2_contactSymplect_inv hO b a hzO⟩
  have hInv_an : AnalyticOnNhd ℂ φInv (O.OOp b a) :=
    hS32c1.1 (hO.1.1 a).1 (hO.1.1 a).2 (hO.1.2.1 b a).1 (hO.1.2.1 b a).2.1
      (fun q hq => (hO.1.2.1 a b).2.2 ((hO.2.2.2.2.2.1 b a).2 hq)) (hO.2.1 b a)
  rw [hEq]
  refine ⟨hInv_an.continuousOn.isOpen_inter_preimage (hO.1.2.1 b a).1 hWo,
    fun z hz c hc => ⟨(hO.1.2.1 b a).2.1 z hz.1 c hc, by
      change f1ContactSymplect (O.phiY b a) (O.cY b a) (z.1, c • z.2) ∈ W
      rw [s34a1b2_contactSymplect_smul _ _ z hc]; exact hWc _ hz.2 c hc⟩,
    fun _ h => h.1⟩

private lemma s34a1b2_conj_phiOp_SL
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (a b : ι) :
    f1IsSheafLocalOpMap ((conjOpTuple O).UOp b) ((conjOpTuple O).OOp a b)
      ((conjOpTuple O).phiOp a b)
      (f1ContactSymplect ((conjOpTuple O).phiY a b) ((conjOpTuple O).cY a b)) := by
  have hRaw := hC2a.2.1.2.2.2.2 (O.UOp b) (O.OOp a b) (O.phiOp a b)
    (f1ContactSymplect (O.phiY a b) (O.cY a b)) (hO.2.1 a b)
  have hFun : (fun q : F1PhasePt =>
      (conjVec (f1ContactSymplect (O.phiY a b) (O.cY a b) (conjVec q.1, conjVec q.2)).1,
       conjVec (f1ContactSymplect (O.phiY a b) (O.cY a b) (conjVec q.1, conjVec q.2)).2)) =
      f1ContactSymplect ((conjOpTuple O).phiY a b) ((conjOpTuple O).cY a b) := by
    funext q
    have hEq := s34a1b2_contactSymplect_conj O a b (conjVec q.1, conjVec q.2)
    rw [s34a1b2_conjVec_invol, s34a1b2_conjVec_invol] at hEq; exact hEq.symm
  rwa [hFun] at hRaw

/-- Reusable helper extracting `Φ_L = Φ_R` on `W_gl` and analyticity of `ψ₂ ∘ φ` on `W_gl`
from the gluing intertwiner `P` (used once on `W_gl` and once on `W_gl_bar`). -/
private lemma s34a1b2_gluing_phase_eq
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hS32c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    {Lam : ℂ} {ι : Type} {n₁ n₂ : ℕ}
    {O O_bar : IndependentOperatorTuple ι}
    {R₁ R₁_bar : IndependentOperatorTuple (Fin n₁)}
    {R₂ R₂_bar : IndependentOperatorTuple (Fin n₂)}
    {ref₁ ref₁_bar : Fin n₁ → ι} {ref₂ ref₂_bar : Fin n₂ → ι}
    {J_rev₁ : CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_rev₂ : CalibratedAffineHom (Fin n₂) (Fin n₂)}
    {JOp₁ : Fin n₁ → F1ZSym → F1ZSym} {JOp₂ : Fin n₂ → F1ZSym → F1ZSym}
    {i₁ j₁ : Fin n₁} {i₂ j₂ : Fin n₂}
    {W_gl : Set F1PhasePt} {P : F1ZSym}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hOb : IsIndependentOperatorObjectV2 (star Lam) O_bar)
    (hR1b : IsIndependentOperatorObjectV2 (star Lam) R₁_bar)
    (hR2b : IsIndependentOperatorObjectV2 (star Lam) R₂_bar)
    (_href2 : IsOpFiniteRefinementV2 O R₂ ref₂)
    (hJ1 : f1IsSheafLocalOpMap ((conjOpTuple R₁_bar).UOp i₁)
      (opCompDtgt (conjOpTuple R₁_bar) R₁ J_rev₁ i₁ j₁) (JOp₁ i₁)
      (opCompPhaseMap (conjOpTuple R₁_bar) J_rev₁ i₁ j₁))
    (hJ2 : f1IsSheafLocalOpMap ((conjOpTuple R₂_bar).UOp i₂)
      (opCompDtgt (conjOpTuple R₂_bar) R₂ J_rev₂ i₂ j₂) (JOp₂ i₂)
      (opCompPhaseMap (conjOpTuple R₂_bar) J_rev₂ i₂ j₂))
    (hWg_o : IsOpen W_gl) (hWg_c : f1IsConic W_gl)
    (hP_u : g5IsNormalizedUnitary W_gl P)
    (hWg_dtgt : W_gl ⊆ opCompDtgt (conjOpTuple R₁_bar) R₁ J_rev₁ i₁ j₁)
    (hWg_oop : W_gl ⊆ O.OOp (ref₁ j₁) (ref₂ j₂))
    (hWg_map2 : Set.MapsTo (f1ContactSymplect (O.phiY (ref₁ j₁) (ref₂ j₂)) (O.cY (ref₁ j₁) (ref₂ j₂)))
      W_gl (opCompDtgt (conjOpTuple R₂_bar) R₂ J_rev₂ i₂ j₂))
    (hWg_map1 : Set.MapsTo (opCompPhaseMap (conjOpTuple R₁_bar) J_rev₁ i₁ j₁)
      W_gl ((conjOpTuple O_bar).OOp (ref₁_bar i₁) (ref₂_bar i₂)))
    (hP_eq : ∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ (conjOpTuple R₂_bar).UOp i₂ →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl →
      Set.MapsTo (fun q : F1PhasePt =>
        opCompPhaseMap (conjOpTuple R₂_bar) J_rev₂ i₂ j₂
          (f1ContactSymplect (O.phiY (ref₁ j₁) (ref₂ j₂)) (O.cY (ref₁ j₁) (ref₂ j₂)) q)) V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (JOp₁ i₁ ((conjOpTuple O_bar).phiOp (ref₁_bar i₁) (ref₂_bar i₂) A))
          (g5Ad P m (O.phiOp (ref₁ j₁) (ref₂ j₂) (JOp₂ i₂ A)))) :
    let φ := f1ContactSymplect (O.phiY (ref₁ j₁) (ref₂ j₂)) (O.cY (ref₁ j₁) (ref₂ j₂))
    let ψ₁ := opCompPhaseMap (conjOpTuple R₁_bar) J_rev₁ i₁ j₁
    let ψ₂ := opCompPhaseMap (conjOpTuple R₂_bar) J_rev₂ i₂ j₂
    AnalyticOnNhd ℂ ψ₂ (φ '' W_gl) ∧
    AnalyticOnNhd ℂ (fun q => ψ₂ (φ q)) W_gl ∧
    ∀ q ∈ W_gl,
      f1ContactSymplect ((conjOpTuple O_bar).phiY (ref₁_bar i₁) (ref₂_bar i₂))
        ((conjOpTuple O_bar).cY (ref₁_bar i₁) (ref₂_bar i₂)) (ψ₁ q) = ψ₂ (φ q) := by
  dsimp only
  set Obar := conjOpTuple O_bar; set Rbar₁ := conjOpTuple R₁_bar; set Rbar₂ := conjOpTuple R₂_bar
  set a₁ := ref₁_bar i₁; set a₂ := ref₂_bar i₂; set b₁ := ref₁ j₁; set b₂ := ref₂ j₂
  set φ := f1ContactSymplect (O.phiY b₁ b₂) (O.cY b₁ b₂)
  set ψ₁ := opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁
  set ψ₂ := opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂
  have ⟨hIm_o, hIm_c, hIm_oop⟩ := s34a1b2_image_open_conic hS32c1 hO b₁ b₂ hWg_o hWg_c hWg_oop
  have hIm_dtgt : φ '' W_gl ⊆ opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂ := by
    rintro z ⟨w, hw, rfl⟩; exact hWg_map2 hw
  have hRbar2_o : IsOpen (Rbar₂.UOp i₂) := s34a1b2_conjPhaseSet_open (hR2b.1.1 i₂).1
  have hRbar2_c : f1IsConic (Rbar₂.UOp i₂) := s34a1b2_conjPhaseSet_conic (hR2b.1.1 i₂).2
  have hJ2_sub : f1IsSheafLocalOpMap (Rbar₂.UOp i₂) (φ '' W_gl) (JOp₂ i₂) ψ₂ :=
    fun Vs Vt hVso hVsc hVsSub hVto hVtc hVtSub hVmap =>
      hJ2 Vs Vt hVso hVsc hVsSub hVto hVtc (hVtSub.trans hIm_dtgt) hVmap
  have hψ2_an : AnalyticOnNhd ℂ ψ₂ (φ '' W_gl) :=
    hS32c1.1 hRbar2_o hRbar2_c hIm_o hIm_c (fun _ h => (hIm_dtgt h).2.2.2) hJ2_sub
  have hφ_an : AnalyticOnNhd ℂ φ W_gl :=
    (hS32c1.1 (hO.1.1 b₂).1 (hO.1.1 b₂).2 (hO.1.2.1 b₁ b₂).1 (hO.1.2.1 b₁ b₂).2.1
      (fun q hq => (hO.1.2.1 b₂ b₁).2.2 ((hO.2.2.2.2.2.1 b₁ b₂).2 hq)) (hO.2.1 b₁ b₂)).mono hWg_oop
  have hComp_an : AnalyticOnNhd ℂ (fun q => ψ₂ (φ q)) W_gl :=
    hψ2_an.comp hφ_an (fun q hq => ⟨q, hq, rfl⟩)
  refine ⟨hψ2_an, hComp_an, fun q hq => ?_⟩
  -- Compare principal symbols on `f1ZCoordY c` (`m = 0`) and `f1ZCoordP c` (`m = 1`).
  have hMid_o : IsOpen (Rbar₁.UOp i₁ ∩ Obar.OOp a₁ a₂) :=
    (s34a1b2_conjPhaseSet_open (hR1b.1.1 i₁).1).inter (s34a1b2_conjPhaseSet_open (hOb.1.2.1 a₁ a₂).1)
  have hMid_c : f1IsConic (Rbar₁.UOp i₁ ∩ Obar.OOp a₁ a₂) := fun x hx c hc =>
    ⟨s34a1b2_conjPhaseSet_conic (hR1b.1.1 i₁).2 x hx.1 c hc,
     s34a1b2_conjPhaseSet_conic (hOb.1.2.1 a₁ a₂).2.1 x hx.2 c hc⟩
  have hObU2_o : IsOpen (Obar.UOp a₂) := s34a1b2_conjPhaseSet_open (hOb.1.1 a₂).1
  have hObU2_c : f1IsConic (Obar.UOp a₂) := s34a1b2_conjPhaseSet_conic (hOb.1.1 a₂).2
  have hL_ob := s34a1b2_conj_phiOp_SL hC2a hOb a₁ a₂ (Obar.UOp a₂) (Rbar₁.UOp i₁ ∩ Obar.OOp a₁ a₂)
    hObU2_o hObU2_c subset_rfl hMid_o hMid_c Set.inter_subset_right
    (fun x hx => (hOb.1.2.1 a₂ a₁).2.2 (by
      have h := (hOb.2.2.2.2.2.1 a₁ a₂).2 hx.2
      have hEq : f1ContactSymplect ((conjOpTuple O_bar).phiY a₁ a₂) ((conjOpTuple O_bar).cY a₁ a₂) x =
          (conjVec (f1ContactSymplect (O_bar.phiY a₁ a₂) (O_bar.cY a₁ a₂) (conjVec x.1, conjVec x.2)).1,
           conjVec (f1ContactSymplect (O_bar.phiY a₁ a₂) (O_bar.cY a₁ a₂) (conjVec x.1, conjVec x.2)).2) := by
        have h0 := s34a1b2_contactSymplect_conj O_bar a₁ a₂ (conjVec x.1, conjVec x.2)
        simpa only [s34a1b2_conjVec_invol] using h0
      change (conjVec _, conjVec _) ∈ O_bar.OOp a₂ a₁
      rw [hEq]; simpa only [s34a1b2_conjVec_invol] using h))
  have hL_j1 := hJ1 (Rbar₁.UOp i₁ ∩ Obar.OOp a₁ a₂) W_gl hMid_o hMid_c Set.inter_subset_left
    hWg_o hWg_c hWg_dtgt (fun x hx => ⟨(hWg_dtgt hx).2.2.2, hWg_map1 hx⟩)
  have hL_j2 := hJ2_sub (Rbar₂.UOp i₂) (φ '' W_gl) hRbar2_o hRbar2_c subset_rfl hIm_o hIm_c subset_rfl
    (fun _ h => (hIm_dtgt h).2.2.2)
  have hL_op := hO.2.1 b₁ b₂ (φ '' W_gl) W_gl hIm_o hIm_c (hIm_oop.trans (hO.1.2.1 b₂ b₁).2.2)
    hWg_o hWg_c hWg_oop (fun x hx => ⟨x, hx, rfl⟩)
  have hPa_fu := s34a1b2_firstUnit_adj hF1 hP_u.1 hP_u.2.1
  have hPr : ∀ (m : ℤ) (A : F1ZSym),
      f1ZIsAnalytic m (Obar.UOp a₂) A → f1ZIsAnalytic m (Rbar₂.UOp i₂) A →
      f1Principal m A (f1ContactSymplect (Obar.phiY a₁ a₂) (Obar.cY a₁ a₂) (ψ₁ q)) =
        f1Principal m A (ψ₂ (φ q)) := fun m A hA_ob hA_r2 => by
    have hL1 := hL_ob.2.2.2.2.1 m A hA_ob
    have hL2 := hL_j1.2.2.2.2.1 m (Obar.phiOp a₁ a₂ A) hL1.1
    have hR1 := hL_j2.2.2.2.2.1 m A hA_r2
    have hR2 := hL_op.2.2.2.2.1 m (JOp₂ i₂ A) hR1.1
    have hEq := hP_eq (Rbar₂.UOp i₂) W_gl hRbar2_o hRbar2_c subset_rfl hWg_o hWg_c subset_rfl
      (fun x hx => (hWg_map2 hx).2.2.2) m A hA_r2 m q hq
    change f1Principal m (JOp₁ i₁ (Obar.phiOp a₁ a₂ A)) q =
      f1Principal m (g5Ad P m (O.phiOp b₁ b₂ (JOp₂ i₂ A))) q at hEq
    have hAdPr : f1Principal m (g5Ad P m (O.phiOp b₁ b₂ (JOp₂ i₂ A))) q =
        f1Principal m (O.phiOp b₁ b₂ (JOp₂ i₂ A)) q := by
      dsimp only [g5Ad]
      have ha1 := s34a1b2_principal_prod m 0 (f1ZProd 0 m P (O.phiOp b₁ b₂ (JOp₂ i₂ A))) (f1ZAdjoint 0 P) q
      have ha2 := s34a1b2_principal_prod 0 m P (O.phiOp b₁ b₂ (JOp₂ i₂ A)) q
      simp only [add_zero, zero_add] at ha1 ha2
      dsimp only [g5Ad, f1Principal] at ha1 ha2 ⊢
      rw [ha1, ha2, hP_u.2.1.2 q hq, hPa_fu.2 q hq, one_mul, mul_one]
    have hLHS : f1Principal m (JOp₁ i₁ (Obar.phiOp a₁ a₂ A)) q =
        f1Principal m A (f1ContactSymplect (Obar.phiY a₁ a₂) (Obar.cY a₁ a₂) (ψ₁ q)) := by
      rw [hL2.2 q hq]; exact hL1.2 (ψ₁ q) ⟨(hWg_dtgt hq).2.2.2, hWg_map1 hq⟩
    have hRHS : f1Principal m (O.phiOp b₁ b₂ (JOp₂ i₂ A)) q = f1Principal m A (ψ₂ (φ q)) := by
      rw [hR2.2 q hq]; exact hR1.2 (φ q) ⟨q, hq, rfl⟩
    rw [← hLHS, hEq, hAdPr, hRHS]
  refine Prod.ext (funext fun c => ?_) (funext fun c => ?_)
  · have h := hPr 0 (f1ZCoordY c) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hObU2_o hObU2_c).2.1 c)
      ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hRbar2_o hRbar2_c).2.1 c)
    simpa [f1Principal, f1ZCoordY, f1OfDrop, f1DropQ0] using h
  · have h := hPr 1 (f1ZCoordP c) ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hObU2_o hObU2_c).2.2 c)
      ((hB2a.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hRbar2_o hRbar2_c).2.2 c)
    simpa [f1Principal, f1ZCoordP, f1OfDrop, f1DropQ0] using h

/-! ### Section 2: Design A Paired Complex Real-Square Gluing Cocycle -/

theorem S_h_4c2d_lorentz_family_designA_square_cocycle_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    (hS32c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1) :
    T_h_4c2d_lorentz_family_designA_square_cocycle_v1 := by
  intro Lam ι n₁ n₂ O_p O_pbar ref₁ ref₁_bar ref₂ ref₂_bar
    chartSwap₁ chartSwap₁_bar chartSwap₂ chartSwap₂_bar
    R₁ R₁_bar R₂ R₂_bar J_aff₁ J_aff₁_bar J_aff₂ J_aff₂_bar
    JOp₁ JOp₁_bar JOp₂ JOp₂_bar ZOp₁ ZOp₂ j₁ j₂ W_gl W_gl_bar W_sq_loc P P_bar
  dsimp only
  intro hOp hOpb hR1 hR1b hR2 hR2b _href1 _href1b href2 href2b _hSw1 _hSw2
    hJ1 hJ1b hJ2 hJ2b hZ1_u hZ1_eq hZ2_u hZ2_eq
    hWg_o hWg_c _hWg_sec hP_u hWg_dtgt hWg_oop hWg_map2 hWg_map1 hP_eq
    hWgb_o hWgb_c _hWgb_sec hPb_u hWgb_dtgt hWgb_oop hWgb_map2 hWgb_map1 hPb_eq
    hWsq_o hWsq_c hWsq_sec hWsq_gl hWsq_dsq1 hWsq_dsq2 hWsq_bar
  set i₁ := chartSwap₁_bar j₁; set i₂ := chartSwap₂_bar j₂
  set a₁ := ref₁_bar i₁; set a₂ := ref₂_bar i₂; set b₁ := ref₁ j₁; set b₂ := ref₂ j₂
  set Obar_p := conjOpTuple O_pbar; set Obar_pbar := conjOpTuple O_p
  set Rbar₁ := conjOpTuple R₁_bar; set Rbar₂ := conjOpTuple R₂_bar
  set Rbar₁_bar := conjOpTuple R₁; set Rbar₂_bar := conjOpTuple R₂
  set J_rev₁ := conjCalibratedAffineHom J_aff₁_bar; set J_rev₂ := conjCalibratedAffineHom J_aff₂_bar
  set J_rev₁_bar := conjCalibratedAffineHom J_aff₁; set J_rev₂_bar := conjCalibratedAffineHom J_aff₂
  set Dsq₁ := opPairedRealDsqV1 R₁ R₁_bar J_aff₁ J_aff₁_bar chartSwap₁_bar j₁
  set Dsq₂ := opPairedRealDsqV1 R₂ R₂_bar J_aff₂ J_aff₂_bar chartSwap₂_bar j₂
  set ψ₁ := opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁
  set ψ₁b := opCompPhaseMap Rbar₁_bar J_rev₁_bar j₁ i₁
  set ψ₂ := opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂
  set ψ₂b := opCompPhaseMap Rbar₂_bar J_rev₂_bar j₂ i₂
  set φ := f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)
  set φ_bar := f1ContactSymplect (O_pbar.phiY a₁ a₂) (O_pbar.cY a₁ a₂)
  set Q_rhs := f1ZProd 0 0 (f1ZProd 0 0 (JOp₁ i₁ (f1ZConj P_bar)) P) (O_p.phiOp b₁ b₂ (ZOp₂ j₂))
  -- Open/conic/sector facts & Darboux extraction for `O_p.phiOp b₁ b₂ : Dsq₂ → W_sq_loc`.
  have hDsq2_o : IsOpen Dsq₂ := hZ2_u.1.2.1
  have hDsq2_c : f1IsConic Dsq₂ := hZ2_u.1.2.2.1
  have hDsq2_sub_R2 : Dsq₂ ⊆ R₂.UOp j₂ := fun _ h => (interior_subset h).1.1
  have hDsq2_sub_O2 : Dsq₂ ⊆ O_p.UOp b₂ := hDsq2_sub_R2.trans (href2.1 j₂).2.2
  have hDsq2_sec : Dsq₂ ⊆ f1ConicSector := hDsq2_sub_O2.trans (hOp.2.2.2.2.1 b₂).1
  have hOp_phiSL : f1IsSheafLocalOpMap Dsq₂ W_sq_loc (O_p.phiOp b₁ b₂) φ :=
    fun Vs Vt hVso hVsc hVsSub hVto hVtc hVtSub hVmap =>
      hOp.2.1 b₁ b₂ Vs Vt hVso hVsc (hVsSub.trans hDsq2_sub_O2) hVto hVtc
        (hVtSub.trans (hWsq_gl.trans hWg_oop)) hVmap
  have hOp_phiDarb := (hDarb.1 hDsq2_o hDsq2_c hDsq2_sec hWsq_o hWsq_c hWsq_sec hWsq_dsq2
    (fun q _ c hc => s34a1b2_contactSymplect_smul _ _ q hc) hOp_phiSL).2
  -- Normalized unitarity of `ZOp₁ j₁` and `Q_rhs` on `W_sq_loc`.
  have hZ1_sq : g5IsNormalizedUnitary W_sq_loc (ZOp₁ j₁) :=
    s34a1b2_g5Unit_mono hB2a hWsq_o hWsq_c hWsq_dsq1 hZ1_u
  have hP_sq : g5IsNormalizedUnitary W_sq_loc P :=
    s34a1b2_g5Unit_mono hB2a hWsq_o hWsq_c hWsq_gl hP_u
  have hPb_conj_u : g5IsNormalizedUnitary (f1ConjPhaseSet W_gl_bar) (f1ZConj P_bar) :=
    s34a1b2_g5Unit_conj hF1 hC2a hPb_u
  have hWgb_sub_R1b : f1ConjPhaseSet W_gl_bar ⊆ Rbar₁.UOp i₁ := fun _ h => (hWgb_dtgt h).1
  have hJ1_Pb_u : g5IsNormalizedUnitary W_sq_loc (JOp₁ i₁ (f1ZConj P_bar)) :=
    s34a1b2_g5Unit_map hF1 hWsq_o hWsq_bar
      (hJ1 (f1ConjPhaseSet W_gl_bar) W_sq_loc (s34a1b2_conjPhaseSet_open hWgb_o)
        (s34a1b2_conjPhaseSet_conic hWgb_c) hWgb_sub_R1b hWsq_o hWsq_c (hWsq_gl.trans hWg_dtgt) hWsq_bar)
      hPb_conj_u
  have hPhi_Z2_u : g5IsNormalizedUnitary W_sq_loc (O_p.phiOp b₁ b₂ (ZOp₂ j₂)) :=
    s34a1b2_g5Unit_map hF1 hWsq_o hWsq_dsq2
      (hOp_phiSL Dsq₂ W_sq_loc hDsq2_o hDsq2_c subset_rfl hWsq_o hWsq_c subset_rfl hWsq_dsq2) hZ2_u
  have hQ_u : g5IsNormalizedUnitary W_sq_loc Q_rhs :=
    s34a1b2_g5Unit_prod hF1 (s34a1b2_g5Unit_prod hF1 hJ1_Pb_u hP_sq) hPhi_Z2_u
  -- Phase-map cocycles & analyticity on `W_gl` and `W_gl_bar`.
  have ⟨_, _, hPhase_gl⟩ := s34a1b2_gluing_phase_eq hF1 hB2a hC2a hS32c1
    hOp hOpb hR1b hR2b href2 hJ1 hJ2 hWg_o hWg_c hP_u hWg_dtgt hWg_oop hWg_map2 hWg_map1 hP_eq
  have hOp_star : IsIndependentOperatorObjectV2 (star (star Lam)) O_p := by rwa [star_star]
  have hR1_star : IsIndependentOperatorObjectV2 (star (star Lam)) R₁ := by rwa [star_star]
  have hR2_star : IsIndependentOperatorObjectV2 (star (star Lam)) R₂ := by rwa [star_star]
  have ⟨hψ2b_an, hΦbarR_an, hPhase_glb⟩ := s34a1b2_gluing_phase_eq hF1 hB2a hC2a hS32c1
    hOpb hOp_star hR1_star hR2_star href2b hJ1b hJ2b hWgb_o hWgb_c hPb_u hWgb_dtgt hWgb_oop hWgb_map2 hWgb_map1 hPb_eq
  have ⟨hImb_o, hImb_c, hImb_oop⟩ := s34a1b2_image_open_conic hS32c1 hOpb a₁ a₂ hWgb_o hWgb_c hWgb_oop
  -- Apply `T_h_4c2a` Clause (5) on `(Dsq₂, W_sq_loc, φ, O_p.phiOp b₁ b₂)`.
  exact hC2a.2.2.2.2.1 Dsq₂ W_sq_loc φ (O_p.phiOp b₁ b₂) (ZOp₁ j₁) Q_rhs
    hDsq2_o hDsq2_c hDsq2_sec hWsq_o hWsq_c hWsq_sec hOp_phiDarb hOp_phiSL
    hZ1_sq.1 hZ1_sq.2.1 hZ1_sq.2.2.1 hZ1_sq.2.2.2 hQ_u.1 hQ_u.2.1 hQ_u.2.2.1
    fun V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub hVmap m B hB => by
      -- 9-step operator chain on `A := O_p.phiOp b₁ b₂ B` over `V_tgt`.
      have hVt_gl : V_tgt ⊆ W_gl := hVtSub.trans hWsq_gl
      have hVt_dsq1 : V_tgt ⊆ Dsq₁ := hVtSub.trans hWsq_dsq1
      have hVt_R1 : V_tgt ⊆ R₁.UOp j₁ := fun _ h => (interior_subset (hVt_dsq1 h)).1.1
      have hA_an : f1ZIsAnalytic m V_tgt (O_p.phiOp b₁ b₂ B) :=
        ((hOp_phiSL V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub hVmap).2.2.2.2.1 m B hB).1
      -- Step 1: `g5Ad (ZOp₁ j₁) m (O_p.phiOp b₁ b₂ B) = JOp₁ i₁ (f1ZConj (JOp₁_bar j₁ (f1ZConj (O_p.phiOp b₁ b₂ B))))`
      have hStep1 : f1ZEqOn V_tgt (g5Ad (ZOp₁ j₁) m (O_p.phiOp b₁ b₂ B))
          (JOp₁ i₁ (f1ZConj (JOp₁_bar j₁ (Obar_pbar.phiOp b₁ b₂ (f1ZConj B))))) := by
        have h := s34a1b2_f1ZEqOn_symm (hZ1_eq V_tgt V_tgt hVto hVtc hVt_R1 hVto hVtc hVt_dsq1 subset_rfl m _ hA_an)
        have hConjPhi : f1ZConj (O_p.phiOp b₁ b₂ B) = Obar_pbar.phiOp b₁ b₂ (f1ZConj B) := by
          dsimp only [Obar_pbar, conjOpTuple]; rw [s34a1b2_conjSym_invol]
        rwa [hConjPhi] at h
      -- Construct open conic `V_src_bar`, `V_tgt_bar`, `U_2b` for Steps 2–6.
      let V_src_bar : Set F1PhasePt := f1ConjPhaseSet V_src
      have hVsb_o : IsOpen V_src_bar := s34a1b2_conjPhaseSet_open hVso
      have hVsb_c : f1IsConic V_src_bar := s34a1b2_conjPhaseSet_conic hVsc
      have hVsb_sub : V_src_bar ⊆ Rbar₂_bar.UOp j₂ := fun _ h => hDsq2_sub_R2 (hVsSub h)
      let V_tgt_bar : Set F1PhasePt := {w ∈ W_gl_bar | ψ₂b (φ_bar w) ∈ V_src_bar}
      have hVtb_o : IsOpen V_tgt_bar := hΦbarR_an.continuousOn.isOpen_inter_preimage hWgb_o hVsb_o
      have hVtb_c : f1IsConic V_tgt_bar := fun w hw c hc => by
        refine ⟨hWgb_c w hw.1 c hc, ?_⟩
        dsimp only [φ_bar, ψ₂b]
        rw [s34a1b2_contactSymplect_smul _ _ w hc, s34a1b2_opCompPhaseMap_smul _ _ _ _ _ hc]
        exact hVsb_c _ hw.2 c hc
      have hψ1_map_Vtb : Set.MapsTo ψ₁ V_tgt (f1ConjPhaseSet V_tgt_bar) := fun q hq => by
        have hw_gl : (conjVec (ψ₁ q).1, conjVec (ψ₁ q).2) ∈ W_gl_bar := hWsq_bar (hVtSub hq)
        refine ⟨hw_gl, ?_⟩
        dsimp only [φ_bar, ψ₂b, Rbar₂_bar, J_rev₂_bar, a₁, a₂]
        rw [← hPhase_glb _ hw_gl]
        have hq_dsq1 := interior_subset (hVt_dsq1 hq)
        have hInv1 : ψ₁b (conjVec (ψ₁ q).1, conjVec (ψ₁ q).2) = (conjVec q.1, conjVec q.2) := hq_dsq1.2.2
        dsimp only [ψ₁b, Rbar₁_bar] at hInv1
        rw [hInv1, s34a1b2_contactSymplect_conj O_p b₁ b₂ q]
        change (conjVec (conjVec (φ q).1), conjVec (conjVec (φ q).2)) ∈ V_src
        rw [s34a1b2_conjVec_invol, s34a1b2_conjVec_invol]
        exact hVmap hq
      let U_2b : Set F1PhasePt := {z ∈ φ_bar '' W_gl_bar | ψ₂b z ∈ V_src_bar}
      have hU2b_o : IsOpen U_2b := hψ2b_an.continuousOn.isOpen_inter_preimage hImb_o hVsb_o
      have hU2b_c : f1IsConic U_2b := fun z hz c hc => by
        refine ⟨hImb_c z hz.1 c hc, ?_⟩
        dsimp only [ψ₂b]
        rw [s34a1b2_opCompPhaseMap_smul _ _ _ _ _ hc]
        exact hVsb_c _ hz.2 c hc
      have hU2b_dtgt : U_2b ⊆ opCompDtgt Rbar₂_bar R₂_bar J_rev₂_bar j₂ i₂ := by
        rintro z ⟨⟨w, hw, rfl⟩, _⟩; exact hWgb_map2 hw
      have hU2b_R2b : U_2b ⊆ R₂_bar.UOp i₂ := fun _ h => (hU2b_dtgt h).1
      have hU2b_O2b : U_2b ⊆ O_pbar.UOp a₂ := hU2b_R2b.trans (href2b.1 i₂).2.2
      have hB_conj_an : f1ZIsAnalytic m V_src_bar (f1ZConj B) := hC2a.2.1.1 m V_src B hB
      have hJ2b_an : f1ZIsAnalytic m U_2b (JOp₂_bar j₂ (f1ZConj B)) :=
        ((hJ2b V_src_bar U_2b hVsb_o hVsb_c hVsb_sub hU2b_o hU2b_c hU2b_dtgt (fun _ h => h.2)).2.2.2.2.1
          m (f1ZConj B) hB_conj_an).1
      have hPhib_J2b_an : f1ZIsAnalytic m V_tgt_bar (O_pbar.phiOp a₁ a₂ (JOp₂_bar j₂ (f1ZConj B))) :=
        ((hOpb.2.1 a₁ a₂ U_2b V_tgt_bar hU2b_o hU2b_c hU2b_O2b hVtb_o hVtb_c
          (fun _ h => hWgb_oop h.1) (fun w hw => ⟨⟨w, hw.1, rfl⟩, hw.2⟩)).2.2.2.2.1 m _ hJ2b_an).1
      have hPb_Vtb : f1ZIsAnalytic 0 V_tgt_bar P_bar :=
        hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W_gl_bar V_tgt_bar P_bar hVtb_o hVtb_c (fun _ h => h.1) hPb_u.1
      -- Step 2: Apply `P_bar` intertwining on `(V_src_bar, V_tgt_bar)`.
      have hStep2 : f1ZEqOn V_tgt_bar (JOp₁_bar j₁ (Obar_pbar.phiOp b₁ b₂ (f1ZConj B)))
          (g5Ad P_bar m (O_pbar.phiOp a₁ a₂ (JOp₂_bar j₂ (f1ZConj B)))) :=
        hPb_eq V_src_bar V_tgt_bar hVsb_o hVsb_c hVsb_sub hVtb_o hVtb_c (fun _ h => h.1)
          (fun _ h => h.2) m (f1ZConj B) hB_conj_an
      -- Step 3: Conjugate onto `f1ConjPhaseSet V_tgt_bar`.
      have hStep3 : f1ZEqOn (f1ConjPhaseSet V_tgt_bar)
          (f1ZConj (JOp₁_bar j₁ (Obar_pbar.phiOp b₁ b₂ (f1ZConj B))))
          (g5Ad (f1ZConj P_bar) m (Obar_p.phiOp a₁ a₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj B))))) := by
        have h1 := s34a1b2_f1ZEqOn_trans (s34a1b2_f1ZEqOn_conj hStep2)
          (s34a1b2_g5Ad_conj hF1 hC2a hPb_Vtb hPhib_J2b_an)
        have hConjEq : f1ZConj (O_pbar.phiOp a₁ a₂ (JOp₂_bar j₂ (f1ZConj B))) =
            Obar_p.phiOp a₁ a₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj B))) := by
          dsimp only [Obar_p, conjOpTuple]; rw [s34a1b2_conjSym_invol]
        rwa [hConjEq] at h1
      -- Step 4: Apply `JOp₁ i₁` onto `V_tgt` and distribute over `g5Ad`.
      have hL_j1_vt := hJ1 (f1ConjPhaseSet V_tgt_bar) V_tgt (s34a1b2_conjPhaseSet_open hVtb_o)
        (s34a1b2_conjPhaseSet_conic hVtb_c) (fun _ h => hWgb_sub_R1b h.1)
        hVto hVtc (hVt_gl.trans hWg_dtgt) hψ1_map_Vtb
      have hConjPhib_an : f1ZIsAnalytic m (f1ConjPhaseSet V_tgt_bar)
          (Obar_p.phiOp a₁ a₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj B)))) := by
        have h := hC2a.2.1.1 m V_tgt_bar _ hPhib_J2b_an
        have hEq : f1ZConj (O_pbar.phiOp a₁ a₂ (JOp₂_bar j₂ (f1ZConj B))) =
            Obar_p.phiOp a₁ a₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj B))) := by
          dsimp only [Obar_p, conjOpTuple]; rw [s34a1b2_conjSym_invol]
        rwa [hEq] at h
      have hStep4 : f1ZEqOn V_tgt
          (JOp₁ i₁ (f1ZConj (JOp₁_bar j₁ (Obar_pbar.phiOp b₁ b₂ (f1ZConj B)))))
          (g5Ad (JOp₁ i₁ (f1ZConj P_bar)) m (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj B)))))) :=
        s34a1b2_f1ZEqOn_trans (hL_j1_vt.1 _ _ hStep3)
          (s34a1b2_g5Ad_map hF1 hVto hL_j1_vt (hC2a.2.1.1 0 V_tgt_bar P_bar hPb_Vtb) hConjPhib_an)
      -- Step 5: Apply `P` intertwining to `C := f1ZConj (JOp₂_bar j₂ (f1ZConj B))` on `(f1ConjPhaseSet U_2b, V_tgt)`.
      have hΦR_map_U2b : Set.MapsTo (fun q => ψ₂ (φ q)) V_tgt (f1ConjPhaseSet U_2b) := fun q hq => by
        have hq_sq := hVtSub hq
        have hq_gl := hWsq_gl hq_sq
        have hPh := hPhase_gl q hq_gl
        have hw_gl : (conjVec (ψ₁ q).1, conjVec (ψ₁ q).2) ∈ W_gl_bar := hWsq_bar hq_sq
        have hConjPhi : (conjVec (ψ₂ (φ q)).1, conjVec (ψ₂ (φ q)).2) =
            φ_bar (conjVec (ψ₁ q).1, conjVec (ψ₁ q).2) := by
          dsimp only [φ, φ_bar, ψ₁, ψ₂, Rbar₁, Rbar₂, J_rev₁, J_rev₂, a₁, a₂, b₁, b₂]
          rw [← hPh]
          have hE := s34a1b2_contactSymplect_conj O_pbar a₁ a₂ (conjVec (ψ₁ q).1, conjVec (ψ₁ q).2)
          rw [s34a1b2_conjVec_invol, s34a1b2_conjVec_invol] at hE
          dsimp only [ψ₁, Rbar₁, J_rev₁, a₁, a₂] at hE
          rw [hE, s34a1b2_conjVec_invol, s34a1b2_conjVec_invol]
        refine ⟨⟨(conjVec (ψ₁ q).1, conjVec (ψ₁ q).2), hw_gl, hConjPhi.symm⟩, ?_⟩
        have hφq_dsq2 := interior_subset (hWsq_dsq2 hq_sq)
        dsimp only [ψ₂b, ψ₂, Rbar₂, Rbar₂_bar, J_rev₂, J_rev₂_bar, i₂]
        rw [hφq_dsq2.2.2]
        change (conjVec (conjVec (φ q).1), conjVec (conjVec (φ q).2)) ∈ V_src
        rw [s34a1b2_conjVec_invol, s34a1b2_conjVec_invol]
        exact hVmap hq
      have hStep5 : f1ZEqOn V_tgt
          (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj B)))))
          (g5Ad P m (O_p.phiOp b₁ b₂ (JOp₂ i₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj B)))))) :=
        hP_eq (f1ConjPhaseSet U_2b) V_tgt (s34a1b2_conjPhaseSet_open hU2b_o)
          (s34a1b2_conjPhaseSet_conic hU2b_c) (fun _ h => hU2b_R2b h)
          hVto hVtc hVt_gl hΦR_map_U2b m _ (hC2a.2.1.1 m U_2b _ hJ2b_an)
      -- Step 6: Apply `ZOp₂ j₂` square law on `(V_src, V_src)` and push forward along `O_p.phiOp b₁ b₂`.
      have hZ2_Vsrc : f1ZEqOn V_src (JOp₂ i₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj B)))) (g5Ad (ZOp₂ j₂) m B) :=
        hZ2_eq V_src V_src hVso hVsc (hVsSub.trans hDsq2_sub_R2) hVso hVsc hVsSub subset_rfl m B hB
      have hL_op_vt := hOp_phiSL V_src V_tgt hVso hVsc hVsSub hVto hVtc hVtSub hVmap
      have hZ2_an_Vsrc : f1ZIsAnalytic 0 V_src (ZOp₂ j₂) :=
        hB2a.2.2.2.2.2.2.2.2.2.2.1 0 Dsq₂ V_src (ZOp₂ j₂) hVso hVsc hVsSub hZ2_u.1
      have hStep6 : f1ZEqOn V_tgt
          (O_p.phiOp b₁ b₂ (JOp₂ i₂ (f1ZConj (JOp₂_bar j₂ (f1ZConj B)))))
          (g5Ad (O_p.phiOp b₁ b₂ (ZOp₂ j₂)) m (O_p.phiOp b₁ b₂ B)) :=
        s34a1b2_f1ZEqOn_trans (hL_op_vt.1 _ _ hZ2_Vsrc) (s34a1b2_g5Ad_map hF1 hVto hL_op_vt hZ2_an_Vsrc hB)
      -- Step 7: Combine the three nested `g5Ad`s into `g5Ad Q_rhs m (O_p.phiOp b₁ b₂ B)`.
      have hJ1Pb_vt : f1ZIsAnalytic 0 V_tgt (JOp₁ i₁ (f1ZConj P_bar)) :=
        hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W_sq_loc V_tgt _ hVto hVtc hVtSub hJ1_Pb_u.1
      have hP_vt : f1ZIsAnalytic 0 V_tgt P :=
        hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W_sq_loc V_tgt P hVto hVtc hVtSub hP_sq.1
      have hPhiZ2_vt : f1ZIsAnalytic 0 V_tgt (O_p.phiOp b₁ b₂ (ZOp₂ j₂)) :=
        hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W_sq_loc V_tgt _ hVto hVtc hVtSub hPhi_Z2_u.1
      have hComb1 : f1ZEqOn V_tgt
          (g5Ad (JOp₁ i₁ (f1ZConj P_bar)) m (g5Ad P m (g5Ad (O_p.phiOp b₁ b₂ (ZOp₂ j₂)) m (O_p.phiOp b₁ b₂ B))))
          (g5Ad (f1ZProd 0 0 (JOp₁ i₁ (f1ZConj P_bar)) P) m
            (g5Ad (O_p.phiOp b₁ b₂ (ZOp₂ j₂)) m (O_p.phiOp b₁ b₂ B))) := by
        have hInner_an : f1ZIsAnalytic m V_tgt (g5Ad (O_p.phiOp b₁ b₂ (ZOp₂ j₂)) m (O_p.phiOp b₁ b₂ B)) := by
          have h1 : f1ZIsAnalytic m V_tgt (f1ZProd 0 m (O_p.phiOp b₁ b₂ (ZOp₂ j₂)) (O_p.phiOp b₁ b₂ B)) := by
            simpa only [zero_add] using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 V_tgt 0 m _ _ hPhiZ2_vt hA_an
          have h2 := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 V_tgt 0 _ hPhiZ2_vt
          dsimp only [g5Ad]
          simpa only [add_zero] using hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 V_tgt m 0 _ _ h1 h2
        exact s34a1b2_g5Ad_comp hF1 hJ1Pb_vt hP_vt hInner_an
      have hComb2 : f1ZEqOn V_tgt
          (g5Ad (f1ZProd 0 0 (JOp₁ i₁ (f1ZConj P_bar)) P) m
            (g5Ad (O_p.phiOp b₁ b₂ (ZOp₂ j₂)) m (O_p.phiOp b₁ b₂ B)))
          (g5Ad Q_rhs m (O_p.phiOp b₁ b₂ B)) :=
        s34a1b2_g5Ad_comp hF1 (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 V_tgt 0 0 _ _ hJ1Pb_vt hP_vt) hPhiZ2_vt hA_an
      exact s34a1b2_f1ZEqOn_trans hStep1
        (s34a1b2_f1ZEqOn_trans hStep4
          (s34a1b2_f1ZEqOn_trans
            (s34a1b2_g5Ad_congr hF1 hVto (s34a1b2_f1ZEqOn_trans hStep5 (s34a1b2_g5Ad_congr hF1 hVto hStep6)))
            (s34a1b2_f1ZEqOn_trans hComb1 hComb2)))

end ProjectiveTwistorEinsteinGerms.Cards

end
