module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_contact_readout_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_conj_op_and_root_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_universal_darboux_gluing_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases

/-!
# Proof of S3.4b1a (`S_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1_v1`)

1. **Clause (1)**: Exact B5 triple-overlap associator cocycle on `W3` via `g5IsNormalizedUnitary`
   closure under `f1ZProd` and sheaf-local op-maps, triple associators on `O_p.O3Op` and
   `Obar_p.O3Op`, and Darboux normalized-unitary uniqueness (`T_h_4c2d_lorentz_family_universal_darboux_gluing_v1`).
2. **Clause (2)**: Common uniform Gevrey-1 bounds across `Fin M × Fin n` by finite summation.
3. **Clause (3)**: Uniform compactness `F.base.opParent` radius `ε_ov > 0` by contradiction using
   `F.base.labelledCore_compact`, `F.base.rootCore_covers`, `T_h_1_relative_sky_contact_readout_v1_projective_v1`,
   relative contact-overlap Hausdorffness, `IsSkyEmbedding`, and `F.base.overlap_cover`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Symbol, Unitary, and Contact-Symplectomorphism Helpers -/

private lemma s34b1_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext k; exact star_star (v k)

private lemma s34b1_conjPhaseSet_open {U : Set F1PhasePt} (hU : IsOpen U) :
    IsOpen (f1ConjPhaseSet U) :=
  hU.preimage ((continuous_pi fun k => continuous_star.comp (continuous_apply k)).comp continuous_fst
    |>.prodMk ((continuous_pi fun k => continuous_star.comp (continuous_apply k)).comp continuous_snd))

private lemma s34b1_conjPhaseSet_conic {U : Set F1PhasePt} (hU : f1IsConic U) :
    f1IsConic (f1ConjPhaseSet U) := fun q hq c hc => by
  have hSm : conjVec (c • q.2) = star c • conjVec q.2 := by funext k; simp [conjVec, star_mul, mul_comm]
  change (conjVec q.1, conjVec (c • q.2)) ∈ U
  rw [hSm]; exact hU _ hq (star c) (star_ne_zero.mpr hc)

private lemma s34b1_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm

private lemma s34b1_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma s34b1_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hSub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hSub hq)

private lemma s34b1_principal_prod (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact,
    f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma s34b1_firstUnit_prod (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q)
    (hP1 : f1FirstUnitClass U P) (hQ1 : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  have hAn := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U 0 0 P Q hP hQ
  refine ⟨hAn.1, fun q hq => ?_⟩
  have h := s34b1_principal_prod 0 0 P Q q
  dsimp only [f1Principal] at h; simp only [add_zero] at h
  rw [h, hP1.2 q hq, hQ1.2 q hq, mul_one]

private lemma s34b1_firstUnit_adj (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hP1 : f1FirstUnitClass U P) :
    f1FirstUnitClass U (f1ZAdjoint 0 P) := by
  have hAn := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 U 0 P hP
  refine ⟨hAn.1, fun q hq => ?_⟩
  have hAdj := (hF1.2.2.1 U 0 0 (f1ToDrop 0 P) (f1ToDrop 0 P) hP.2 hP.2).2.2.2.2.1 q hq
  change f1DropAdjoint (f1ToDrop 0 P) 0 q.1 q.2 = 1
  rw [hAdj]; simp [f1ToDrop, hP1.2 q hq]

private lemma s34b1_adj_prod (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n P Q hP hQ

private lemma s34b1_g5Unit_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U)
    (hP : g5IsNormalizedUnitary U P) : g5IsNormalizedUnitary V P :=
  ⟨hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U V P hVo hVc hSub hP.1,
   ⟨fun d hd q hq => hP.2.1.1 d hd q (hSub hq), fun q hq => hP.2.1.2 q (hSub hq)⟩,
   s34b1_f1ZEqOn_mono hSub hP.2.2.1, s34b1_f1ZEqOn_mono hSub hP.2.2.2⟩

private lemma s34b1_g5Unit_prod (hF1 : T_f_1_local_model_v1)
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
  have hAdj := s34b1_adj_prod hF1 hP.1 hQ.1
  refine ⟨hPQ_an, s34b1_firstUnit_prod hF1 hP.1 hQ.1 hP.2.1 hQ.2.1, ?_, ?_⟩
  · refine s34b1_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hAdj (fun _ _ _ => rfl))
      (s34b1_f1ZEqOn_trans (hAssoc 0 0 0 _ _ _ hQa_an hPa_an hPQ_an) ?_)
    have hMid : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 P Q)) Q :=
      s34b1_f1ZEqOn_trans (s34b1_f1ZEqOn_symm (hAssoc 0 0 0 _ P Q hPa_an hP.1 hQ.1))
        (s34b1_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hP.2.2.1 (fun _ _ _ => rfl)) (hOneL 0 Q hQ.1))
    exact s34b1_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hMid) hQ.2.2.1
  · refine s34b1_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hAdj)
      (s34b1_f1ZEqOn_trans (hAssoc 0 0 0 P Q _ hP.1 hQ.1
        (hF1_6.2.2.2.2.2.2.2.1 U 0 0 _ _ hQa_an hPa_an)) ?_)
    have hMid : f1ZEqOn U (f1ZProd 0 0 Q (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P))) (f1ZAdjoint 0 P) :=
      s34b1_f1ZEqOn_trans (s34b1_f1ZEqOn_symm (hAssoc 0 0 0 Q _ _ hQ.1 hQa_an hPa_an))
        (s34b1_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hQ.2.2.2 (fun _ _ _ => rfl)) (hOneL 0 _ hPa_an))
    exact s34b1_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hMid) hP.2.2.2

private lemma s34b1_g5Unit_map (hF1 : T_f_1_local_model_v1)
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
  · exact s34b1_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (s34b1_f1ZEqOn_symm hAd) (fun _ _ _ => rfl))
      (s34b1_f1ZEqOn_trans (s34b1_f1ZEqOn_symm (hL.2.2.2.2.2.1 0 0 _ _ hPa_an hP.1))
        (s34b1_f1ZEqOn_trans (hL.1 _ _ hP.2.2.1) hL.2.1))
  · exact s34b1_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) (s34b1_f1ZEqOn_symm hAd))
      (s34b1_f1ZEqOn_trans (s34b1_f1ZEqOn_symm (hL.2.2.2.2.2.1 0 0 _ _ hP.1 hPa_an))
        (s34b1_f1ZEqOn_trans (hL.1 _ _ hP.2.2.2) hL.2.1))

private lemma s34b1_g5Ad_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hUo : IsOpen U)
    {P : F1ZSym} {m : ℤ} {A B : F1ZSym} (hAB : f1ZEqOn U A B) :
    f1ZEqOn U (g5Ad P m A) (g5Ad P m B) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo m 0 _ _ _ _
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo 0 m P P A B (fun _ _ _ => rfl) hAB) (fun _ _ _ => rfl)

private lemma s34b1_g5Ad_map (hF1 : T_f_1_local_model_v1)
    {V_src V_tgt : Set F1PhasePt} {φ : F1ZSym → F1ZSym} {E : (F1PhasePt → ℂ) → (F1PhasePt → ℂ)}
    (hTo : IsOpen V_tgt) (hL : f1IsLocalOpMap V_src V_tgt φ E)
    {P A : F1ZSym} {m : ℤ} (hP : f1ZIsAnalytic 0 V_src P) (hA : f1ZIsAnalytic m V_src A) :
    f1ZEqOn V_tgt (φ (g5Ad P m A)) (g5Ad (φ P) m (φ A)) := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hPa := hF1_6.2.2.2.2.2.2.2.2.1 V_src 0 P hP
  have hPA : f1ZIsAnalytic m V_src (f1ZProd 0 m P A) := by
    simpa only [zero_add] using hF1_6.2.2.2.2.2.2.2.1 V_src 0 m P A hP hA
  refine s34b1_f1ZEqOn_trans (hL.2.2.2.2.2.1 m 0 _ _ hPA hPa) ?_
  exact hF1.2.2.2.2.2.2.2.2.2.2.2.1 V_tgt hTo m 0 _ _ _ _ (hL.2.2.2.2.2.1 0 m P A hP hA) (hL.2.2.2.2.2.2 0 P hP)

private lemma s34b1_g5Ad_comp (hF1 : T_f_1_local_model_v1)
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
    have ha1 := s34b1_f1ZEqOn_symm (hAssoc 0 m 0 P (f1ZProd 0 m Q A) (f1ZAdjoint 0 Q) hP hQA hQa)
    have ha2 := s34b1_f1ZEqOn_symm (hAssoc 0 0 m P Q A hP hQ hA)
    simp only [zero_add, add_zero] at ha1 ha2
    exact s34b1_f1ZEqOn_trans ha1 (hPr m 0 _ _ _ _ ha2 (fun _ _ _ => rfl))
  refine s34b1_f1ZEqOn_trans (hPr m 0 _ _ _ _ h1 (fun _ _ _ => rfl)) ?_
  have h2 := hAssoc m 0 0 (f1ZProd 0 m (f1ZProd 0 0 P Q) A) (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P) hPQA hQa hPa
  refine s34b1_f1ZEqOn_trans (by simpa only [add_zero] using h2) ?_
  exact hPr m 0 _ _ _ _ (fun _ _ _ => rfl) (s34b1_f1ZEqOn_symm (s34b1_adj_prod hF1 hP hQ))

private lemma s34b1_phaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma s34b1_contactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) =
      ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, s34b1_phaseToContact_smul q ht]) (funext fun l => ?_)
  fin_cases l <;> simp [f1ContactSymplect, f1ContactToPhase, s34b1_phaseToContact_smul q ht] <;> ring

private lemma s34b1_opCompPhaseMap_smul {ι κ : Type} (O1 : IndependentOperatorTuple ι)
    (h : CalibratedAffineHom ι κ) (i : ι) (j : κ) (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    opCompPhaseMap O1 h i j (q.1, t • q.2) =
      ((opCompPhaseMap O1 h i j q).1, t • (opCompPhaseMap O1 h i j q).2) := by
  refine Prod.ext (by simp [opCompPhaseMap, f1ContactToPhase, s34b1_phaseToContact_smul q ht]) (funext fun l => ?_)
  fin_cases l <;> simp [opCompPhaseMap, f1ContactToPhase, s34b1_phaseToContact_smul q ht] <;> ring

private lemma s34b1_contactSymplect_inv {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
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
  change f1ContactToPhase (O.phiY b a (f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q)))
      ((O.cY b a (f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q)))⁻¹ *
        (f1ContactSymplect (O.phiY a b) (O.cY a b) q).2 0) = q
  rw [hP2C, hA.2.2.2.2.2.1 a b _ hyO,
    show (f1ContactSymplect (O.phiY a b) (O.cY a b) q).2 0 = (O.cY a b (f1PhaseToContact q))⁻¹ * q.2 0 from rfl,
    hc2_inv, mul_inv_cancel_left₀ hc1_ne]
  refine Prod.ext (funext fun l => by fin_cases l <;> rfl) (funext fun l => ?_)
  fin_cases l <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hqSec]

private lemma s34b1_contactSymplect_comp {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (a b c : ι) {q : F1PhasePt} (hq : q ∈ O.O3Op a b c) :
    f1ContactSymplect (O.phiY b c) (O.cY b c) (f1ContactSymplect (O.phiY a b) (O.cY a b) q) =
      f1ContactSymplect (O.phiY a c) (O.cY a c) q := by
  have hA : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hL : IsHoloLineBundle O.UY O.OY O.phiY O.cY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.1.1
  have hqab : q ∈ O.OOp a b := (hO.1.2.2.1 a b c).2.2.1 hq
  have hqSec : q.2 0 ≠ 0 := (hO.2.2.2.2.1 a).1 ((hO.1.2.1 a b).2.2 hqab)
  have hyab : f1PhaseToContact q ∈ O.OY a b := (hO.2.2.2.2.2.1 a b).1 hqab
  have hc1_ne : O.cY a b (f1PhaseToContact q) ≠ 0 := by
    have h1 := hL.2.2 a b a (f1PhaseToContact q) hyab (hA.2.2.2.2.1 a b hyab)
    rw [hL.2.1 a _ ((hA.2.1 a b).2 hyab)] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have ht_ne : (O.cY a b (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc1_ne) hqSec
  have hP2C : f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q) =
      O.phiY a b (f1PhaseToContact q) := by
    funext l
    fin_cases l <;> simp [f1ContactSymplect, f1PhaseToContact, f1ContactToPhase]
    all_goals exact mul_div_cancel_left₀ _ ht_ne
  have hybc : O.phiY a b (f1PhaseToContact q) ∈ O.OY b c := by
    have h1 := (hO.2.2.2.2.2.1 b c).1 (hO.2.2.2.2.2.2.1 a b c hq)
    rwa [hP2C] at h1
  have hPhiEq := (hA.2.2.2.2.2.2.1 a b c (f1PhaseToContact q) hyab hybc).2
  have hCEq := hL.2.2 a b c (f1PhaseToContact q) hyab hybc
  change f1ContactToPhase (O.phiY b c (f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q)))
      ((O.cY b c (f1PhaseToContact (f1ContactSymplect (O.phiY a b) (O.cY a b) q)))⁻¹ *
        (f1ContactSymplect (O.phiY a b) (O.cY a b) q).2 0) =
    f1ContactToPhase (O.phiY a c (f1PhaseToContact q)) ((O.cY a c (f1PhaseToContact q))⁻¹ * q.2 0)
  rw [hP2C, hPhiEq,
    show (f1ContactSymplect (O.phiY a b) (O.cY a b) q).2 0 = (O.cY a b (f1PhaseToContact q))⁻¹ * q.2 0 from rfl,
    ← mul_assoc, ← mul_inv_rev, mul_comm (O.cY a b _), hCEq]

private lemma s34b1_image_open_conic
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
      exact ⟨(hO.2.2.2.2.2.1 a b).2 (hWoop hw), by
        dsimp only [φ, φInv]; rw [s34b1_contactSymplect_inv hO a b (hWoop hw)]; exact hw⟩
    · rintro ⟨hzO, hzW⟩; exact ⟨φInv z, hzW, s34b1_contactSymplect_inv hO b a hzO⟩
  have hInv_an : AnalyticOnNhd ℂ φInv (O.OOp b a) :=
    hS32c1.1 (hO.1.1 a).1 (hO.1.1 a).2 (hO.1.2.1 b a).1 (hO.1.2.1 b a).2.1
      (fun q hq => (hO.1.2.1 a b).2.2 ((hO.2.2.2.2.2.1 b a).2 hq)) (hO.2.1 b a)
  rw [hEq]
  refine ⟨hInv_an.continuousOn.isOpen_inter_preimage (hO.1.2.1 b a).1 hWo,
    fun z hz c hc => ⟨(hO.1.2.1 b a).2.1 z hz.1 c hc, by
      change f1ContactSymplect (O.phiY b a) (O.cY b a) (z.1, c • z.2) ∈ W
      rw [s34b1_contactSymplect_smul _ _ z hc]; exact hWc _ hz.2 c hc⟩, fun _ h => h.1⟩

private lemma s34b1_sheafLocal_mono {D_src D_tgt D_src' D_tgt' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ) (h1 : D_src' ⊆ D_src) (h2 : D_tgt' ⊆ D_tgt) :
    f1IsSheafLocalOpMap D_src' D_tgt' φ Φ :=
  fun Vs Vt hSo hSc hVs hTo hTc hVt hMap => hS Vs Vt hSo hSc (hVs.trans h1) hTo hTc (hVt.trans h2) hMap

private lemma s34b1_sheafLocal_congr {D_src D_tgt : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ₁ Φ₂ : F1PhasePt → F1PhasePt}
    (hS : f1IsSheafLocalOpMap D_src D_tgt φ Φ₁) (hEq : ∀ q ∈ D_tgt, Φ₁ q = Φ₂ q) :
    f1IsSheafLocalOpMap D_src D_tgt φ Φ₂ := by
  intro Vs Vt hSo hSc hVs hTo hTc hVt hMap2
  have hL := hS Vs Vt hSo hSc hVs hTo hTc hVt fun q hq => by rw [hEq q (hVt hq)]; exact hMap2 hq
  exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, fun m P hP => ⟨(hL.2.2.2.2.1 m P hP).1,
    fun q hq => by have h1 := (hL.2.2.2.2.1 m P hP).2 q hq; dsimp only at h1 ⊢; rw [h1, hEq q (hVt hq)]⟩,
    hL.2.2.2.2.2.1, hL.2.2.2.2.2.2⟩

private lemma s34b1_gluing_phase_eq
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hS32c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    {Lam : ℂ} {ι : Type} {n₁ n₂ : ℕ}
    {O Obar : IndependentOperatorTuple ι}
    {R₁ R₁_bar : IndependentOperatorTuple (Fin n₁)}
    {R₂ R₂_bar : IndependentOperatorTuple (Fin n₂)}
    {ref₁ ref₁_bar : Fin n₁ → ι} {ref₂ ref₂_bar : Fin n₂ → ι}
    {J_rev₁ : CalibratedAffineHom (Fin n₁) (Fin n₁)}
    {J_rev₂ : CalibratedAffineHom (Fin n₂) (Fin n₂)}
    {JOp₁ : Fin n₁ → F1ZSym → F1ZSym} {JOp₂ : Fin n₂ → F1ZSym → F1ZSym}
    {i₁ j₁ : Fin n₁} {i₂ j₂ : Fin n₂}
    {W_gl : Set F1PhasePt} {P : F1ZSym}
    (hO : IsIndependentOperatorObjectV2 Lam O)
    (hObar : IsIndependentOperatorObjectV2 Lam Obar)
    (hR1b : IsIndependentOperatorObjectV2 (star Lam) R₁_bar)
    (hR2b : IsIndependentOperatorObjectV2 (star Lam) R₂_bar)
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
      W_gl (Obar.OOp (ref₁_bar i₁) (ref₂_bar i₂)))
    (hP_eq : ∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ (conjOpTuple R₂_bar).UOp i₂ →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W_gl →
      Set.MapsTo (fun q : F1PhasePt =>
        opCompPhaseMap (conjOpTuple R₂_bar) J_rev₂ i₂ j₂
          (f1ContactSymplect (O.phiY (ref₁ j₁) (ref₂ j₂)) (O.cY (ref₁ j₁) (ref₂ j₂)) q)) V_tgt V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (JOp₁ i₁ (Obar.phiOp (ref₁_bar i₁) (ref₂_bar i₂) A))
          (g5Ad P m (O.phiOp (ref₁ j₁) (ref₂ j₂) (JOp₂ i₂ A)))) :
    ∀ q ∈ W_gl,
      f1ContactSymplect (Obar.phiY (ref₁_bar i₁) (ref₂_bar i₂))
        (Obar.cY (ref₁_bar i₁) (ref₂_bar i₂)) (opCompPhaseMap (conjOpTuple R₁_bar) J_rev₁ i₁ j₁ q) =
      opCompPhaseMap (conjOpTuple R₂_bar) J_rev₂ i₂ j₂
        (f1ContactSymplect (O.phiY (ref₁ j₁) (ref₂ j₂)) (O.cY (ref₁ j₁) (ref₂ j₂)) q) := by
  intro q hq
  set Rbar₁ := conjOpTuple R₁_bar; set Rbar₂ := conjOpTuple R₂_bar
  set a₁ := ref₁_bar i₁; set a₂ := ref₂_bar i₂; set b₁ := ref₁ j₁; set b₂ := ref₂ j₂
  set φ := f1ContactSymplect (O.phiY b₁ b₂) (O.cY b₁ b₂)
  set ψ₁ := opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁
  set ψ₂ := opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂
  have ⟨hIm_o, hIm_c, hIm_oop⟩ := s34b1_image_open_conic hS32c1 hO b₁ b₂ hWg_o hWg_c hWg_oop
  have hIm_dtgt : φ '' W_gl ⊆ opCompDtgt Rbar₂ R₂ J_rev₂ i₂ j₂ := by rintro z ⟨w, hw, rfl⟩; exact hWg_map2 hw
  have hRbar2_o : IsOpen (Rbar₂.UOp i₂) := s34b1_conjPhaseSet_open (hR2b.1.1 i₂).1
  have hRbar2_c : f1IsConic (Rbar₂.UOp i₂) := s34b1_conjPhaseSet_conic (hR2b.1.1 i₂).2
  have hMid_o : IsOpen (Rbar₁.UOp i₁ ∩ Obar.OOp a₁ a₂) :=
    (s34b1_conjPhaseSet_open (hR1b.1.1 i₁).1).inter (hObar.1.2.1 a₁ a₂).1
  have hMid_c : f1IsConic (Rbar₁.UOp i₁ ∩ Obar.OOp a₁ a₂) := fun x hx c hc =>
    ⟨s34b1_conjPhaseSet_conic (hR1b.1.1 i₁).2 x hx.1 c hc, (hObar.1.2.1 a₁ a₂).2.1 x hx.2 c hc⟩
  have hObU2_o : IsOpen (Obar.UOp a₂) := (hObar.1.1 a₂).1
  have hObU2_c : f1IsConic (Obar.UOp a₂) := (hObar.1.1 a₂).2
  have hL_ob := hObar.2.1 a₁ a₂ (Obar.UOp a₂) (Rbar₁.UOp i₁ ∩ Obar.OOp a₁ a₂)
    hObU2_o hObU2_c subset_rfl hMid_o hMid_c Set.inter_subset_right
    (fun x hx => (hObar.1.2.1 a₂ a₁).2.2 ((hObar.2.2.2.2.2.1 a₁ a₂).2 hx.2))
  have hL_j1 := hJ1 (Rbar₁.UOp i₁ ∩ Obar.OOp a₁ a₂) W_gl hMid_o hMid_c Set.inter_subset_left
    hWg_o hWg_c hWg_dtgt (fun x hx => ⟨(hWg_dtgt hx).2.2.2, hWg_map1 hx⟩)
  have hL_j2 := hJ2 (Rbar₂.UOp i₂) (φ '' W_gl) hRbar2_o hRbar2_c subset_rfl hIm_o hIm_c hIm_dtgt
    (fun _ h => (hIm_dtgt h).2.2.2)
  have hL_op := hO.2.1 b₁ b₂ (φ '' W_gl) W_gl hIm_o hIm_c (hIm_oop.trans (hO.1.2.1 b₂ b₁).2.2)
    hWg_o hWg_c hWg_oop (fun x hx => ⟨x, hx, rfl⟩)
  have hPa_fu := s34b1_firstUnit_adj hF1 hP_u.1 hP_u.2.1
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
      have ha1 := s34b1_principal_prod m 0 (f1ZProd 0 m P (O.phiOp b₁ b₂ (JOp₂ i₂ A))) (f1ZAdjoint 0 P) q
      have ha2 := s34b1_principal_prod 0 m P (O.phiOp b₁ b₂ (JOp₂ i₂ A)) q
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

private lemma s34b1_an_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : E → Fin m → ℂ} {s : Set E}
    (hf : ∀ l : Fin m, AnalyticOnNhd ℂ (fun x => f x l) s) :
    AnalyticOnNhd ℂ f s := by
  have hEq : f = fun x => ∑ l : Fin m, f x l • Pi.single l (1 : ℂ) := funext fun x => funext fun j => by
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hEq]
  exact fun x hx => Finset.analyticAt_fun_sum Finset.univ fun l _ => (hf l x hx).smul analyticAt_const

private lemma s34b1_contactToPhase_cont :
    Continuous (fun x : P9Pt × ℂ => f1ContactToPhase x.1 x.2) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 0) from (continuous_apply 0).comp continuous_fst
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 1) from (continuous_apply 1).comp continuous_fst
    · exact show Continuous (fun x : P9Pt × ℂ => x.1 4) from (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · exact show Continuous (fun x : P9Pt × ℂ => x.2) from continuous_snd
    · exact show Continuous (fun x : P9Pt × ℂ => x.2 * x.1 2) from continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · exact show Continuous (fun x : P9Pt × ℂ => x.2 * x.1 3) from continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma s34b1_p1p1Same_coord {σ τ : P1P1Chart} {q₁ q₂ : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q₁ τ.1 τ.2 q₂) : p1p1Coord σ τ q₁ = q₂ := by
  have h1 : p1FactorCoord σ.1 τ.1 q₁.1 = q₂.1 := by
    rcases h.1 with ⟨he, hq⟩ | ⟨hne, _, hinv⟩
    · simp [p1FactorCoord, he, hq]
    · simp only [p1FactorCoord, hne, ↓reduceIte, hinv]
  have h2 : p1FactorCoord σ.2 τ.2 q₁.2 = q₂.2 := by
    rcases h.2 with ⟨he, hq⟩ | ⟨hne, _, hinv⟩
    · simp [p1FactorCoord, he, hq]
    · simp only [p1FactorCoord, hne, ↓reduceIte, hinv]
  exact Prod.ext h1 h2

/-! ### Section 2: Main Proof (`S_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1_v1`) -/

set_option maxHeartbeats 800000 in
theorem S_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1_v1
    (hF1 : T_f_1_local_model_v1)
    (hReadout : T_h_1_relative_sky_contact_readout_v1_projective_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hConjOp : T_h_4c2d_conj_op_and_root_atlas_v1)
    (hS32c1 : T_h_4c2d_lorentz_family_symplectic_darboux_and_dov_v1)
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1) :
    T_h_4c2d_lorentz_family_triple_and_gevrey_v1_projective_v1 := by
  refine ⟨?_, ?_, ?_⟩
  · -- ========================================================================
    -- Clause (1): Exact B5 triple-overlap associator cocycle on `W3`
    -- ========================================================================
    intro Lam ι n₁ n₂ n₃ O_p O_pbar ref₁ ref₁_bar ref₂ ref₂_bar ref₃ ref₃_bar
      chartSwap₁ chartSwap₂ chartSwap₃ R₁ R₁_bar R₂ R₂_bar R₃ R₃_bar
      J_aff₁_bar J_aff₂_bar J_aff₃_bar JOp₁ JOp₂ JOp₃ i₁ i₂ i₃ W₁₂ W₂₃ W₁₃ P₁₂ P₂₃ P₁₃
    dsimp only
    intro hOp hOpbar hR1b hR2b hR3b _hRef1 hRef1b _hRef2 hRef2b _hRef3 hRef3b
      hJ1 hJ2 hJ3
      hW12o hW12c hW12sec hP12u hW12dtgt hW12oop hW12m2 hW12m1 hP12eq
      hW23o hW23c hW23sec hP23u hW23dtgt hW23oop hW23m2 hW23m1 hP23eq
      hW13o hW13c hW13sec hP13u hW13dtgt hW13oop hW13m2 hW13m1 hP13eq
    set Obar_p := conjOpTuple O_pbar
    set Rbar₁ := conjOpTuple R₁_bar; set Rbar₂ := conjOpTuple R₂_bar; set Rbar₃ := conjOpTuple R₃_bar
    set J_rev₁ := conjCalibratedAffineHom J_aff₁_bar
    set J_rev₂ := conjCalibratedAffineHom J_aff₂_bar
    set J_rev₃ := conjCalibratedAffineHom J_aff₃_bar
    set j₁ := chartSwap₁ i₁; set j₂ := chartSwap₂ i₂; set j₃ := chartSwap₃ i₃
    set a₁ := ref₁_bar i₁; set a₂ := ref₂_bar i₂; set a₃ := ref₃_bar i₃
    set b₁ := ref₁ j₁; set b₂ := ref₂ j₂; set b₃ := ref₃ j₃
    set φ₁₂ := f1ContactSymplect (O_p.phiY b₁ b₂) (O_p.cY b₁ b₂)
    set φ₂₃ := f1ContactSymplect (O_p.phiY b₂ b₃) (O_p.cY b₂ b₃)
    set φ₁₃ := f1ContactSymplect (O_p.phiY b₁ b₃) (O_p.cY b₁ b₃)
    set φbar₁₂ := f1ContactSymplect (Obar_p.phiY a₁ a₂) (Obar_p.cY a₁ a₂)
    set φbar₂₃ := f1ContactSymplect (Obar_p.phiY a₂ a₃) (Obar_p.cY a₂ a₃)
    set φbar₁₃ := f1ContactSymplect (Obar_p.phiY a₁ a₃) (Obar_p.cY a₁ a₃)
    set ψ₁ := opCompPhaseMap Rbar₁ J_rev₁ i₁ j₁
    set ψ₂ := opCompPhaseMap Rbar₂ J_rev₂ i₂ j₂
    set ψ₃ := opCompPhaseMap Rbar₃ J_rev₃ i₃ j₃
    set W3 : Set F1PhasePt :=
      {q : F1PhasePt | q ∈ W₁₂ ∩ W₁₃ ∩ O_p.O3Op b₁ b₂ b₃ ∧ φ₁₂ q ∈ W₂₃ ∧ ψ₁ q ∈ Obar_p.O3Op a₁ a₂ a₃}
    have hObar : IsIndependentOperatorObjectV2 Lam Obar_p := by
      have h := hConjOp.1 hOpbar; rw [star_star] at h; exact h
    have hRbar1 : IsIndependentOperatorObjectV2 Lam Rbar₁ := by
      have h := hConjOp.1 hR1b; rw [star_star] at h; exact h
    have hRbar2 : IsIndependentOperatorObjectV2 Lam Rbar₂ := by
      have h := hConjOp.1 hR2b; rw [star_star] at h; exact h
    have hRbar3 : IsIndependentOperatorObjectV2 Lam Rbar₃ := by
      have h := hConjOp.1 hR3b; rw [star_star] at h; exact h
    -- Openness & conicity of `W3`
    have hφ12_an : AnalyticOnNhd ℂ φ₁₂ (O_p.OOp b₁ b₂) :=
      hS32c1.1 (hOp.1.1 b₂).1 (hOp.1.1 b₂).2 (hOp.1.2.1 b₁ b₂).1 (hOp.1.2.1 b₁ b₂).2.1
        (fun _ h => (hOp.1.2.1 b₂ b₁).2.2 ((hOp.2.2.2.2.2.1 b₁ b₂).2 h)) (hOp.2.1 b₁ b₂)
    have hψ1_an : AnalyticOnNhd ℂ ψ₁ W₁₂ :=
      hS32c1.1 (hRbar1.1.1 i₁).1 (hRbar1.1.1 i₁).2 hW12o hW12c
        (fun _ h => (hW12dtgt h).2.2.2) (s34b1_sheafLocal_mono hJ1 subset_rfl hW12dtgt)
    have hBase_o : IsOpen (W₁₂ ∩ W₁₃ ∩ O_p.O3Op b₁ b₂ b₃) :=
      (hW12o.inter hW13o).inter (hOp.1.2.2.1 b₁ b₂ b₃).1
    have hW3o : IsOpen W3 := by
      have h1 : IsOpen {q ∈ W₁₂ ∩ W₁₃ ∩ O_p.O3Op b₁ b₂ b₃ | φ₁₂ q ∈ W₂₃} :=
        (hφ12_an.continuousOn.mono (fun _ h => hW12oop h.1.1)).isOpen_inter_preimage hBase_o hW23o
      have h2 : IsOpen {q ∈ {q ∈ W₁₂ ∩ W₁₃ ∩ O_p.O3Op b₁ b₂ b₃ | φ₁₂ q ∈ W₂₃} | ψ₁ q ∈ Obar_p.O3Op a₁ a₂ a₃} :=
        (hψ1_an.continuousOn.mono (fun _ h => h.1.1.1)).isOpen_inter_preimage h1 (hObar.1.2.2.1 a₁ a₂ a₃).1
      convert h2 using 1; ext q; simp only [W3, Set.mem_ofPred_eq, and_assoc]
    have hW3c : f1IsConic W3 := fun q hq c hc =>
      ⟨⟨⟨hW12c q hq.1.1.1 c hc, hW13c q hq.1.1.2 c hc⟩, (hOp.1.2.2.1 b₁ b₂ b₃).2.1 q hq.1.2 c hc⟩,
       by dsimp only [φ₁₂]; rw [s34b1_contactSymplect_smul _ _ q hc]; exact hW23c _ hq.2.1 c hc,
       by dsimp only [ψ₁]; rw [s34b1_opCompPhaseMap_smul _ _ _ _ q hc]
          exact (hObar.1.2.2.1 a₁ a₂ a₃).2.1 _ hq.2.2 c hc⟩
    have hW3sec : W3 ⊆ f1ConicSector := fun _ h => hW12sec h.1.1.1
    -- Phase-map identities on `W3`
    have hPh12 := s34b1_gluing_phase_eq hF1 hB2a hS32c1 hOp hObar hR1b hR2b hJ1 hJ2
      hW12o hW12c hP12u hW12dtgt hW12oop hW12m2 hW12m1 hP12eq
    have hPh23 := s34b1_gluing_phase_eq hF1 hB2a hS32c1 hOp hObar hR2b hR3b hJ2 hJ3
      hW23o hW23c hP23u hW23dtgt hW23oop hW23m2 hW23m1 hP23eq
    have hPh13 := s34b1_gluing_phase_eq hF1 hB2a hS32c1 hOp hObar hR1b hR3b hJ1 hJ3
      hW13o hW13c hP13u hW13dtgt hW13oop hW13m2 hW13m1 hP13eq
    have hPhEq : ∀ q ∈ W3, φbar₂₃ (φbar₁₂ (ψ₁ q)) = ψ₃ (φ₁₃ q) := fun q hq => by
      dsimp only [φbar₂₃, φbar₁₂, ψ₁, ψ₃, φ₁₃]
      rw [s34b1_contactSymplect_comp hObar a₁ a₂ a₃ hq.2.2, hPh13 q hq.1.1.2]
    -- Both sides `L_unit` and `R_unit` are normalized unitaries on `W3`.
    set L_unit := f1ZProd 0 0 (f1ZProd 0 0 P₁₂ (O_p.phiOp b₁ b₂ P₂₃)) (O_p.COp b₁ b₂ b₃)
    set R_unit := f1ZProd 0 0 (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₃)) P₁₃
    have hP12_W3 : g5IsNormalizedUnitary W3 P₁₂ := s34b1_g5Unit_mono hB2a hW3o hW3c (fun _ h => h.1.1.1) hP12u
    have hP13_W3 : g5IsNormalizedUnitary W3 P₁₃ := s34b1_g5Unit_mono hB2a hW3o hW3c (fun _ h => h.1.1.2) hP13u
    have hCOp_W3 : g5IsNormalizedUnitary W3 (O_p.COp b₁ b₂ b₃) :=
      s34b1_g5Unit_mono hB2a hW3o hW3c (fun _ h => h.1.2) (hOp.1.2.2.2.2.2.2.2.1 b₁ b₂ b₃)
    have hφP23_W3 : g5IsNormalizedUnitary W3 (O_p.phiOp b₁ b₂ P₂₃) :=
      s34b1_g5Unit_map hF1 hW3o (fun _ h => h.2.1)
        (hOp.2.1 b₁ b₂ W₂₃ W3 hW23o hW23c (fun _ h => (hOp.1.2.1 b₂ b₃).2.2 (hW23oop h))
          hW3o hW3c (fun _ h => hW12oop h.1.1.1) (fun _ h => h.2.1)) hP23u
    have hL_u : g5IsNormalizedUnitary W3 L_unit :=
      s34b1_g5Unit_prod hF1 (s34b1_g5Unit_prod hF1 hP12_W3 hφP23_W3) hCOp_W3
    have hO3bar_inter_o : IsOpen (Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃) :=
      (hRbar1.1.1 i₁).1.inter (hObar.1.2.2.1 a₁ a₂ a₃).1
    have hO3bar_inter_c : f1IsConic (Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃) := fun z ⟨h1, h2⟩ c hc =>
      ⟨(hRbar1.1.1 i₁).2 z h1 c hc, (hObar.1.2.2.1 a₁ a₂ a₃).2.1 z h2 c hc⟩
    have hCObar_u : g5IsNormalizedUnitary (Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃) (Obar_p.COp a₁ a₂ a₃) :=
      s34b1_g5Unit_mono hB2a hO3bar_inter_o hO3bar_inter_c Set.inter_subset_right
        (hObar.1.2.2.2.2.2.2.2.1 a₁ a₂ a₃)
    have hMaps_J1_W3 : Set.MapsTo ψ₁ W3 (Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃) :=
      fun _ h => ⟨(hW12dtgt h.1.1.1).2.2.2, h.2.2⟩
    have hJC_W3 : g5IsNormalizedUnitary W3 (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₃)) :=
      s34b1_g5Unit_map hF1 hW3o hMaps_J1_W3
        (hJ1 (Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃) W3 hO3bar_inter_o hO3bar_inter_c Set.inter_subset_left
          hW3o hW3c (fun _ h => hW12dtgt h.1.1.1) hMaps_J1_W3) hCObar_u
    have hR_u : g5IsNormalizedUnitary W3 R_unit := s34b1_g5Unit_prod hF1 hJC_W3 hP13_W3
    -- Sheaf-local op-maps on `W3` over `Φ := ψ₃ ∘ φ₁₃`
    set Φ : F1PhasePt → F1PhasePt := fun q => ψ₃ (φ₁₃ q)
    have hRbar3_sub : Rbar₃.UOp i₃ ⊆ Obar_p.UOp a₃ := fun _ h => (hRef3b.1 i₃).2.2 h
    have hIm13 := s34b1_image_open_conic hS32c1 hOp b₁ b₃ hW3o hW3c (fun _ h => hW13oop h.1.1.2)
    have hIm13_dtgt : φ₁₃ '' W3 ⊆ opCompDtgt Rbar₃ R₃ J_rev₃ i₃ j₃ := by rintro z ⟨w, hw, rfl⟩; exact hW13m2 hw.1.1.2
    have hψ3_cont : ContinuousOn ψ₃ (φ₁₃ '' W3) :=
      (hS32c1.1 (hRbar3.1.1 i₃).1 (hRbar3.1.1 i₃).2 hIm13.1 hIm13.2.1 (fun _ h => (hIm13_dtgt h).2.2.2)
        (s34b1_sheafLocal_mono hJ3 subset_rfl hIm13_dtgt)).continuousOn
    have hSL_R : f1IsSheafLocalOpMap (Rbar₃.UOp i₃) W3 (fun A => O_p.phiOp b₁ b₃ (JOp₃ i₃ A)) Φ :=
      hB2a.2.2.2.2.1 (Rbar₃.UOp i₃) (φ₁₃ '' W3) W3 (JOp₃ i₃) (O_p.phiOp b₁ b₃) ψ₃ φ₁₃ hIm13.1 hIm13.2.1
        hψ3_cont (fun z _ c hc => s34b1_opCompPhaseMap_smul _ _ _ _ z hc) (fun q hq => ⟨q, hq, rfl⟩)
        (s34b1_sheafLocal_mono hJ3 subset_rfl hIm13_dtgt)
        (s34b1_sheafLocal_mono (hOp.2.1 b₁ b₃) (hIm13.2.2.trans (hOp.1.2.1 b₃ b₁).2.2) (fun _ h => hW13oop h.1.1.2))
    have hObar23_an : AnalyticOnNhd ℂ φbar₂₃ (Obar_p.OOp a₂ a₃) :=
      hS32c1.1 (hObar.1.1 a₃).1 (hObar.1.1 a₃).2 (hObar.1.2.1 a₂ a₃).1 (hObar.1.2.1 a₂ a₃).2.1
        (fun _ h => (hObar.1.2.1 a₃ a₂).2.2 ((hObar.2.2.2.2.2.1 a₂ a₃).2 h)) (hObar.2.1 a₂ a₃)
    have hObar12_an : AnalyticOnNhd ℂ φbar₁₂ (Obar_p.OOp a₁ a₂) :=
      hS32c1.1 (hObar.1.1 a₂).1 (hObar.1.1 a₂).2 (hObar.1.2.1 a₁ a₂).1 (hObar.1.2.1 a₁ a₂).2.1
        (fun _ h => (hObar.1.2.1 a₂ a₁).2.2 ((hObar.2.2.2.2.2.1 a₁ a₂).2 h)) (hObar.2.1 a₁ a₂)
    have hSL_ob123 : f1IsSheafLocalOpMap (Rbar₃.UOp i₃) (Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃)
        (fun A => Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₃ A)) (fun z => φbar₂₃ (φbar₁₂ z)) :=
      hB2a.2.2.2.2.1 (Rbar₃.UOp i₃) (Obar_p.OOp a₂ a₃) (Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃)
        (Obar_p.phiOp a₂ a₃) (Obar_p.phiOp a₁ a₂) φbar₂₃ φbar₁₂
        (hObar.1.2.1 a₂ a₃).1 (hObar.1.2.1 a₂ a₃).2.1 hObar23_an.continuousOn
        (fun z _ c hc => s34b1_contactSymplect_smul _ _ z hc)
        (fun _ h => hObar.2.2.2.2.2.2.1 a₁ a₂ a₃ h.2)
        (s34b1_sheafLocal_mono (hObar.2.1 a₂ a₃) hRbar3_sub subset_rfl)
        (s34b1_sheafLocal_mono (hObar.2.1 a₁ a₂) (hObar.1.2.1 a₂ a₃).2.2 (fun _ h => (hObar.1.2.2.1 a₁ a₂ a₃).2.2.1 h.2))
    have hSL_L : f1IsSheafLocalOpMap (Rbar₃.UOp i₃) W3
        (fun A => JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₃ A))) Φ := by
      have hComp := hB2a.2.2.2.2.1 (Rbar₃.UOp i₃) (Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃) W3
        (fun A => Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₃ A)) (JOp₁ i₁)
        (fun z => φbar₂₃ (φbar₁₂ z)) ψ₁ hO3bar_inter_o hO3bar_inter_c
        (hObar23_an.continuousOn.comp (hObar12_an.continuousOn.mono (fun _ h => (hObar.1.2.2.1 a₁ a₂ a₃).2.2.1 h.2))
          (fun _ h => hObar.2.2.2.2.2.2.1 a₁ a₂ a₃ h.2))
        (fun z _ c hc => by dsimp only [φbar₂₃, φbar₁₂]; rw [s34b1_contactSymplect_smul _ _ z hc, s34b1_contactSymplect_smul _ _ _ hc])
        (fun _ h => ⟨(hW12dtgt h.1.1.1).2.2.2, h.2.2⟩) hSL_ob123
        (s34b1_sheafLocal_mono hJ1 Set.inter_subset_left (fun _ h => hW12dtgt h.1.1.1))
      exact s34b1_sheafLocal_congr hComp hPhEq
    -- Intertwining check for `L_unit` and `R_unit` on `W3`
    have hInt_L : ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₃.UOp i₃ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W3 →
        Set.MapsTo Φ V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₃ A)))
            (g5Ad L_unit m (O_p.phiOp b₁ b₃ (JOp₃ i₃ A))) := by
      intro Vs Vt hVso hVsc hVsSub hVto hVtc hVtSub hMap m A hA
      have hIm_b3 := s34b1_image_open_conic hS32c1 hOp b₁ b₃ hVto hVtc (fun _ h => hW13oop (hVtSub h).1.1.2)
      have hIm_b2 := s34b1_image_open_conic hS32c1 hOp b₁ b₂ hVto hVtc (fun _ h => hW12oop (hVtSub h).1.1.1)
      have hVb3_dtgt : φ₁₃ '' Vt ⊆ opCompDtgt Rbar₃ R₃ J_rev₃ i₃ j₃ := by rintro z ⟨w, hw, rfl⟩; exact hW13m2 (hVtSub hw).1.1.2
      have hVb3_map : Set.MapsTo ψ₃ (φ₁₃ '' Vt) Vs := by rintro z ⟨w, hw, rfl⟩; exact hMap hw
      have hJ3A_an : f1ZIsAnalytic m (φ₁₃ '' Vt) (JOp₃ i₃ A) :=
        ((hJ3 Vs (φ₁₃ '' Vt) hVso hVsc hVsSub hIm_b3.1 hIm_b3.2.1 hVb3_dtgt hVb3_map).2.2.2.2.1 m A hA).1
      -- Step 1: `g5Ad (O_p.COp b₁ b₂ b₃)` turns `O_p.phiOp b₁ b₃ (JOp₃ i₃ A)` into `O_p.phiOp b₁ b₂ (O_p.phiOp b₂ b₃ (JOp₃ i₃ A))`.
      have hStep1 : f1ZEqOn Vt (O_p.phiOp b₁ b₂ (O_p.phiOp b₂ b₃ (JOp₃ i₃ A)))
          (g5Ad (O_p.COp b₁ b₂ b₃) m (O_p.phiOp b₁ b₃ (JOp₃ i₃ A))) :=
        hOp.2.2.1 b₁ b₂ b₃ (φ₁₃ '' Vt) Vt hIm_b3.1 hIm_b3.2.1 (hIm_b3.2.2.trans (hOp.1.2.1 b₃ b₁).2.2)
          hVto hVtc (fun _ h => (hVtSub h).1.2) (fun q hq => ⟨q, hq, rfl⟩) m (JOp₃ i₃ A) hJ3A_an
      -- Step 2: `O_p.phiOp b₁ b₂` on `P₂₃` intertwining over `φ₁₂ '' Vt ⊆ W₂₃`.
      have hVb2_sub : φ₁₂ '' Vt ⊆ W₂₃ := by rintro z ⟨w, hw, rfl⟩; exact (hVtSub hw).2.1
      have hVb2_map : Set.MapsTo (fun z => ψ₃ (φ₂₃ z)) (φ₁₂ '' Vt) Vs := by
        rintro z ⟨w, hw, rfl⟩
        change ψ₃ (φ₂₃ (φ₁₂ w)) ∈ Vs
        dsimp only [φ₂₃, φ₁₂]; rw [s34b1_contactSymplect_comp hOp b₁ b₂ b₃ (hVtSub hw).1.2]; exact hMap hw
      have hInt23 := hP23eq Vs (φ₁₂ '' Vt) hVso hVsc hVsSub hIm_b2.1 hIm_b2.2.1 hVb2_sub hVb2_map m A hA
      have hOp12_L := hOp.2.1 b₁ b₂ (φ₁₂ '' Vt) Vt hIm_b2.1 hIm_b2.2.1 (hIm_b2.2.2.trans (hOp.1.2.1 b₂ b₁).2.2)
        hVto hVtc (fun _ h => hW12oop (hVtSub h).1.1.1) (fun q hq => ⟨q, hq, rfl⟩)
      have hOp23_an : f1ZIsAnalytic m (φ₁₂ '' Vt) (O_p.phiOp b₂ b₃ (JOp₃ i₃ A)) :=
        ((hOp.2.1 b₂ b₃ (φ₁₃ '' Vt) (φ₁₂ '' Vt) hIm_b3.1 hIm_b3.2.1 (hIm_b3.2.2.trans (hOp.1.2.1 b₃ b₁).2.2)
          hIm_b2.1 hIm_b2.2.1 (fun _ h => hW23oop (hVb2_sub h))
          (by rintro z ⟨w, hw, rfl⟩; exact ⟨w, hw, (s34b1_contactSymplect_comp hOp b₁ b₂ b₃ (hVtSub hw).1.2).symm⟩)).2.2.2.2.1
          m (JOp₃ i₃ A) hJ3A_an).1
      have hP23_an : f1ZIsAnalytic 0 (φ₁₂ '' Vt) P₂₃ :=
        hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W₂₃ (φ₁₂ '' Vt) P₂₃ hIm_b2.1 hIm_b2.2.1 hVb2_sub hP23u.1
      have hStep2 : f1ZEqOn Vt (O_p.phiOp b₁ b₂ (JOp₂ i₂ (Obar_p.phiOp a₂ a₃ A)))
          (g5Ad (O_p.phiOp b₁ b₂ P₂₃) m (O_p.phiOp b₁ b₂ (O_p.phiOp b₂ b₃ (JOp₃ i₃ A)))) :=
        s34b1_f1ZEqOn_trans (hOp12_L.1 _ _ hInt23) (s34b1_g5Ad_map hF1 hVto hOp12_L hP23_an hOp23_an)
      -- Step 3: `P₁₂` intertwining on `Vt` for `A' := Obar_p.phiOp a₂ a₃ A` on `V_a2`.
      let Va2 : Set F1PhasePt := Rbar₂.UOp i₂ ∩ Obar_p.OOp a₂ a₃ ∩ φbar₂₃ ⁻¹' Vs
      have hVa2o : IsOpen Va2 :=
        (hObar23_an.continuousOn.mono Set.inter_subset_right).isOpen_inter_preimage
          ((hRbar2.1.1 i₂).1.inter (hObar.1.2.1 a₂ a₃).1) hVso
      have hVa2c : f1IsConic Va2 := fun z ⟨⟨h1, h2⟩, h3⟩ c hc =>
        ⟨⟨(hRbar2.1.1 i₂).2 z h1 c hc, (hObar.1.2.1 a₂ a₃).2.1 z h2 c hc⟩,
         by change φbar₂₃ (z.1, c • z.2) ∈ Vs; dsimp only [φbar₂₃]; rw [s34b1_contactSymplect_smul _ _ z hc]; exact hVsc _ h3 c hc⟩
      have hVa2_an : f1ZIsAnalytic m Va2 (Obar_p.phiOp a₂ a₃ A) :=
        ((hObar.2.1 a₂ a₃ Vs Va2 hVso hVsc (hVsSub.trans hRbar3_sub) hVa2o hVa2c (fun _ h => h.1.2) (fun _ h => h.2)).2.2.2.2.1 m A hA).1
      have hVt_map_a2 : Set.MapsTo (fun q => ψ₂ (φ₁₂ q)) Vt Va2 := fun q hq =>
        ⟨⟨(hW12m2 (hVtSub hq).1.1.1).2.2.2, hW23m1 (hVtSub hq).2.1⟩, by
          change φbar₂₃ (ψ₂ (φ₁₂ q)) ∈ Vs
          dsimp only [φbar₂₃, ψ₂]
          rw [hPh23 _ (hVtSub hq).2.1, show f1ContactSymplect (O_p.phiY b₂ b₃) (O_p.cY b₂ b₃) (φ₁₂ q) = φ₁₃ q from
            s34b1_contactSymplect_comp hOp b₁ b₂ b₃ (hVtSub hq).1.2]
          exact hMap hq⟩
      have hStep3 := hP12eq Va2 Vt hVa2o hVa2c (fun _ h => h.1.1) hVto hVtc (fun _ h => (hVtSub h).1.1.1)
        hVt_map_a2 m (Obar_p.phiOp a₂ a₃ A) hVa2_an
      -- Combine Steps 1–3 via `s34b1_g5Ad_comp`.
      have hC_an := hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W3 Vt _ hVto hVtc hVtSub hCOp_W3.1
      have hφP23_an := hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W3 Vt _ hVto hVtc hVtSub hφP23_W3.1
      have hP12_an := hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W3 Vt _ hVto hVtc hVtSub hP12_W3.1
      have hP12φ_an := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 Vt 0 0 _ _ hP12_an hφP23_an
      have h13_an : f1ZIsAnalytic m Vt (O_p.phiOp b₁ b₃ (JOp₃ i₃ A)) :=
        ((hOp.2.1 b₁ b₃ (φ₁₃ '' Vt) Vt hIm_b3.1 hIm_b3.2.1 (hIm_b3.2.2.trans (hOp.1.2.1 b₃ b₁).2.2)
          hVto hVtc (fun _ h => hW13oop (hVtSub h).1.1.2) (fun q hq => ⟨q, hq, rfl⟩)).2.2.2.2.1 m (JOp₃ i₃ A) hJ3A_an).1
      have hG_C_an : f1ZIsAnalytic m Vt (g5Ad (O_p.COp b₁ b₂ b₃) m (O_p.phiOp b₁ b₃ (JOp₃ i₃ A))) := by
        have h1 := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 Vt 0 m _ _ hC_an h13_an
        simp only [zero_add] at h1
        have h2 := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 Vt m 0 _ _ h1
          (hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 Vt 0 _ hC_an)
        dsimp only [g5Ad]; simpa only [add_zero] using h2
      have h12 : f1ZEqOn Vt (g5Ad (O_p.phiOp b₁ b₂ P₂₃) m (O_p.phiOp b₁ b₂ (O_p.phiOp b₂ b₃ (JOp₃ i₃ A))))
          (g5Ad (O_p.phiOp b₁ b₂ P₂₃) m (g5Ad (O_p.COp b₁ b₂ b₃) m (O_p.phiOp b₁ b₃ (JOp₃ i₃ A)))) :=
        s34b1_g5Ad_congr hF1 hVto hStep1
      have hComb1 : f1ZEqOn Vt (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₃ A)))
          (g5Ad (f1ZProd 0 0 P₁₂ (O_p.phiOp b₁ b₂ P₂₃)) m
            (g5Ad (O_p.COp b₁ b₂ b₃) m (O_p.phiOp b₁ b₃ (JOp₃ i₃ A)))) :=
        s34b1_f1ZEqOn_trans hStep3
          (s34b1_f1ZEqOn_trans (s34b1_g5Ad_congr hF1 hVto (s34b1_f1ZEqOn_trans hStep2 h12))
            (s34b1_g5Ad_comp hF1 hP12_an hφP23_an hG_C_an))
      exact s34b1_f1ZEqOn_trans hComb1 (s34b1_g5Ad_comp hF1 hP12φ_an hC_an h13_an)
    have hInt_R : ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar₃.UOp i₃ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ W3 →
        Set.MapsTo Φ V_tgt V_src →
        ∀ m A, f1ZIsAnalytic m V_src A →
          f1ZEqOn V_tgt (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₃ A)))
            (g5Ad R_unit m (O_p.phiOp b₁ b₃ (JOp₃ i₃ A))) := by
      intro Vs Vt hVso hVsc hVsSub hVto hVtc hVtSub hMap m A hA
      -- Step 1: `Obar_p` triple associator on `Va1 := Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃ ∩ φbar₁₃ ⁻¹' Vs`.
      have hObar13_an : AnalyticOnNhd ℂ φbar₁₃ (Obar_p.OOp a₁ a₃) :=
        hS32c1.1 (hObar.1.1 a₃).1 (hObar.1.1 a₃).2 (hObar.1.2.1 a₁ a₃).1 (hObar.1.2.1 a₁ a₃).2.1
          (fun _ h => (hObar.1.2.1 a₃ a₁).2.2 ((hObar.2.2.2.2.2.1 a₁ a₃).2 h)) (hObar.2.1 a₁ a₃)
      let Va1 : Set F1PhasePt := (Rbar₁.UOp i₁ ∩ Obar_p.O3Op a₁ a₂ a₃) ∩ φbar₁₃ ⁻¹' Vs
      have hVa1o : IsOpen Va1 :=
        (hObar13_an.continuousOn.mono (fun _ h => (hObar.1.2.2.1 a₁ a₂ a₃).2.2.2 h.2)).isOpen_inter_preimage
          hO3bar_inter_o hVso
      have hVa1c : f1IsConic Va1 := fun z ⟨h1, h2⟩ c hc =>
        ⟨hO3bar_inter_c z h1 c hc,
         by change φbar₁₃ (z.1, c • z.2) ∈ Vs; dsimp only [φbar₁₃]; rw [s34b1_contactSymplect_smul _ _ z hc]; exact hVsc _ h2 c hc⟩
      have hAssocBar : f1ZEqOn Va1 (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₃ A))
          (g5Ad (Obar_p.COp a₁ a₂ a₃) m (Obar_p.phiOp a₁ a₃ A)) :=
        hObar.2.2.1 a₁ a₂ a₃ Vs Va1 hVso hVsc (hVsSub.trans hRbar3_sub) hVa1o hVa1c
          (fun _ h => h.1.2) (fun _ h => h.2) m A hA
      have hJ1_L := hJ1 Va1 Vt hVa1o hVa1c (fun _ h => h.1.1) hVto hVtc (fun _ h => hW12dtgt (hVtSub h).1.1.1)
        (fun q hq => ⟨⟨(hW12dtgt (hVtSub hq).1.1.1).2.2.2, (hVtSub hq).2.2⟩,
          by change φbar₁₃ (ψ₁ q) ∈ Vs; dsimp only [φbar₁₃, ψ₁]; rw [hPh13 q (hVtSub hq).1.1.2]; exact hMap hq⟩)
      have hCbar_an : f1ZIsAnalytic 0 Va1 (Obar_p.COp a₁ a₂ a₃) :=
        hB2a.2.2.2.2.2.2.2.2.2.2.1 0 _ Va1 _ hVa1o hVa1c (fun _ h => h.1.2) (hObar.1.2.2.2.2.2.2.2.1 a₁ a₂ a₃).1
      have hObar13A_an : f1ZIsAnalytic m Va1 (Obar_p.phiOp a₁ a₃ A) :=
        ((hObar.2.1 a₁ a₃ Vs Va1 hVso hVsc (hVsSub.trans hRbar3_sub) hVa1o hVa1c
          (fun _ h => (hObar.1.2.2.1 a₁ a₂ a₃).2.2.2 h.1.2) (fun _ h => h.2)).2.2.2.2.1 m A hA).1
      have hStep1 : f1ZEqOn Vt (JOp₁ i₁ (Obar_p.phiOp a₁ a₂ (Obar_p.phiOp a₂ a₃ A)))
          (g5Ad (JOp₁ i₁ (Obar_p.COp a₁ a₂ a₃)) m (JOp₁ i₁ (Obar_p.phiOp a₁ a₃ A))) :=
        s34b1_f1ZEqOn_trans (hJ1_L.1 _ _ hAssocBar) (s34b1_g5Ad_map hF1 hVto hJ1_L hCbar_an hObar13A_an)
      -- Step 2: `P₁₃` intertwining on `Vt`.
      have hStep2 := hP13eq Vs Vt hVso hVsc hVsSub hVto hVtc (fun _ h => (hVtSub h).1.1.2) hMap m A hA
      have hIm_b3 := s34b1_image_open_conic hS32c1 hOp b₁ b₃ hVto hVtc (fun _ h => hW13oop (hVtSub h).1.1.2)
      have hJ3A_an : f1ZIsAnalytic m (φ₁₃ '' Vt) (JOp₃ i₃ A) :=
        ((hJ3 Vs (φ₁₃ '' Vt) hVso hVsc hVsSub hIm_b3.1 hIm_b3.2.1
          (by rintro z ⟨w, hw, rfl⟩; exact hW13m2 (hVtSub hw).1.1.2)
          (by rintro z ⟨w, hw, rfl⟩; exact hMap hw)).2.2.2.2.1 m A hA).1
      have h13_an : f1ZIsAnalytic m Vt (O_p.phiOp b₁ b₃ (JOp₃ i₃ A)) :=
        ((hOp.2.1 b₁ b₃ (φ₁₃ '' Vt) Vt hIm_b3.1 hIm_b3.2.1 (hIm_b3.2.2.trans (hOp.1.2.1 b₃ b₁).2.2)
          hVto hVtc (fun _ h => hW13oop (hVtSub h).1.1.2) (fun q hq => ⟨q, hq, rfl⟩)).2.2.2.2.1 m (JOp₃ i₃ A) hJ3A_an).1
      have hJC_an := hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W3 Vt _ hVto hVtc hVtSub hJC_W3.1
      have hP13_an := hB2a.2.2.2.2.2.2.2.2.2.2.1 0 W3 Vt _ hVto hVtc hVtSub hP13_W3.1
      exact s34b1_f1ZEqOn_trans hStep1
        (s34b1_f1ZEqOn_trans (s34b1_g5Ad_congr hF1 hVto hStep2)
          (s34b1_g5Ad_comp hF1 hJC_an hP13_an h13_an))
    -- Apply Darboux normalized-unitary uniqueness (`hDarb.2.1`) on `W3`!
    obtain ⟨_, _, _, hUniq⟩ := hDarb.2.1 (hRbar3.1.1 i₃).1 (hRbar3.1.1 i₃).2 (hRbar3.2.2.2.2.1 i₃).1
      hW3o hW3c hW3sec (fun _ h => (hW13m2 h.1.1.2).2.2.2)
      (fun z _ c hc => by change ψ₃ (φ₁₃ (z.1, c • z.2)) = _; dsimp only [ψ₃, φ₁₃]; rw [s34b1_contactSymplect_smul _ _ z hc, s34b1_opCompPhaseMap_smul _ _ _ _ _ hc])
      hSL_R hSL_L
    have hL_eq := hUniq L_unit hL_u.1 hL_u.2.1 hL_u.2.2.1 hInt_L
    have hR_eq := hUniq R_unit hR_u.1 hR_u.2.1 hR_u.2.2.1 hInt_R
    exact s34b1_f1ZEqOn_trans hL_eq (s34b1_f1ZEqOn_symm hR_eq)
  · -- ========================================================================
    -- Clause (2): Common uniform Gevrey-1 bounds across `Fin M × Fin n`
    -- ========================================================================
    intro k M n Ω U_sq ZOp hAn K_p K_sq hKp hKsq
    have hEach : ∀ m : Fin M, ∀ j : Fin n, ∃ M0 A0 : ℝ,
        f1DropHasUniformGevrey (K_p m) (K_sq m j) (fun p => f1ToDrop 0 (ZOp m p j)) M0 A0 :=
      fun m j => (hAn m j).2 (K_p m) (K_sq m j) (hKp m).1 (hKp m).2 (hKsq m j).1 (hKsq m j).2
    choose M0 A0 hG using hEach
    let M_bd : ℝ := ∑ m : Fin M, ∑ j : Fin n, M0 m j
    let A_bd : ℝ := 1 + ∑ m : Fin M, ∑ j : Fin n, A0 m j
    have hM0 : 0 ≤ M_bd := Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun j _ => (hG m j).1
    have hAsum0 : 0 ≤ ∑ m : Fin M, ∑ j : Fin n, A0 m j :=
      Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun j _ => le_of_lt (hG m j).2.1
    have hA0 : 0 < A_bd := by linarith
    refine ⟨M_bd, A_bd, fun m j => ⟨hM0, hA0, fun p hp => ⟨hM0, hA0, fun r z hz => ?_⟩⟩⟩
    have hBnd := ((hG m j).2.2 p hp).2.2 r z hz
    have hM_le : M0 m j ≤ M_bd :=
      (Finset.single_le_sum (fun j' _ => (hG m j').1) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun m' _ => Finset.sum_nonneg fun j' _ => (hG m' j').1) (Finset.mem_univ m))
    have hA_le : A0 m j ≤ A_bd := by
      have h1 : A0 m j ≤ ∑ m' : Fin M, ∑ j' : Fin n, A0 m' j' :=
        (Finset.single_le_sum (fun j' _ => le_of_lt (hG m j').2.1) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun m' _ => Finset.sum_nonneg fun j' _ => le_of_lt (hG m' j').2.1) (Finset.mem_univ m))
      linarith
    calc ‖f1ToDrop 0 (ZOp m p j) r z.1 z.2‖
        ≤ M0 m j * (A0 m j) ^ r * (r.factorial : ℝ) := hBnd
      _ ≤ M_bd * A_bd ^ r * (r.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hM_le (pow_le_pow_left₀ (le_of_lt (hG m j).2.1) hA_le r)
            (pow_nonneg (le_of_lt (hG m j).2.1) r) hM0)
          (Nat.cast_nonneg _)
  · -- ========================================================================
    -- Clause (3): Uniform compactness radius `ε_ov > 0` for `F.base.opParent`
    -- ========================================================================
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F K_c Ω₀ hΩ₀o hΩ₀sub hKc hKcSub hHaus
    -- Helper: continuity of `(p, v) ↦ atlasCoord (O p).phiY ((O p).Q 0 _ _ (v 0, v 1)) i` at any `labelledCore i` point.
    have hCenterCont : ∀ (i : ι) (p₀ : H1PassiveParameterV1 k) (v₀ : H3ModQ),
        ((p₀, (0 : MPt)), v₀) ∈ F.base.labelledCore i →
        ContinuousAt (fun x : H1PassiveParameterV1 k × H3ModQ =>
          atlasCoord (O x.1.1 x.1.2).phiY
            ((O x.1.1 x.1.2).Q 0 ((O x.1.1 x.1.2).modPatch i).1 ((O x.1.1 x.1.2).modPatch i).2 (x.2 0, x.2 1)) i)
          (p₀, v₀) := by
      intro i p₀ v₀ hv₀
      obtain ⟨c₀, hc₀_idx, hc₀_mem⟩ := F.base.rootCore_covers i ((p₀, 0), v₀) hv₀
      have hc₀_in := F.base.rootCore_actual c₀ hc₀_mem
      have hRO := (hReadout a Tin Rrad D L O sites F.base).2 c₀
      have hOld_an : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ =>
          atlasCoord (O x.1.1 x.1.2).phiY
            ((O x.1.1 x.1.2).Q 0 ((O x.1.1 x.1.2).modPatch i).1 ((O x.1.1 x.1.2).modPatch i).2 (x.2 0, x.2 1)) i)
          (((fun p : H1PassiveParameterV1 k => (p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c₀) ×ˢ F.base.rootAtlas.V c₀) := by
        refine s34b1_an_pi fun l x hx => ?_
        have hg : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2)) x :=
          (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
        have hNum : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ =>
            h1CoordSymbolActionReadV2 F.base c₀ l ((y.1, (0 : MPt)), y.2)) x :=
          AnalyticAt.comp (g := h1CoordSymbolActionReadV2 F.base c₀ l)
            (f := fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2))
            (F.coord_action_an c₀ l ((x.1, 0), x.2) ⟨hx.1, hx.2⟩) hg
        have hDen : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × H3ModQ =>
            opModPrincipal 0 (F.base.rootAtlas.standard c₀ (y.1, 0) (F.base.localGenerator c₀ (y.1, 0))) (y.2 0, y.2 1) 1) x :=
          AnalyticAt.comp (g := fun z : H1PassivePointV1 k × H3ModQ =>
            opModPrincipal 0 (F.base.rootAtlas.standard c₀ z.1 (F.base.localGenerator c₀ z.1)) (z.2 0, z.2 1) 1)
            (f := fun y : H1PassiveParameterV1 k × H3ModQ => ((y.1, (0 : MPt)), y.2))
            (hRO.2.1.1 ((x.1, 0), x.2) ⟨hx.1, hx.2⟩) hg
        have hDiv := hNum.div hDen (hRO.2.1.2 ((x.1, 0), x.2) ⟨hx.1, hx.2⟩).1
        have hOpenX : IsOpen (((fun p : H1PassiveParameterV1 k => (p, (0 : MPt))) ⁻¹' F.base.rootAtlas.X c₀) ×ˢ
            F.base.rootAtlas.V c₀) :=
          ((F.base.rootAtlas.open_base c₀).preimage (continuous_id.prodMk continuous_const)).prod
            (F.base.rootAtlas.open_angle c₀)
        refine hDiv.congr (Filter.eventuallyEq_of_mem (hOpenX.mem_nhds hx) fun y hy => ?_)
        have hr := (hRO.2.1.2 ((y.1, 0), y.2) ⟨hy.1, hy.2⟩).2 l
        dsimp only [h1CoordSymbolActionReadV2]
        simpa only [hc₀_idx, Pi.div_apply] using hr
      exact (hOld_an (p₀, v₀) ⟨hc₀_in.2.1, hc₀_in.2.2⟩).continuousAt
    -- Prove existence of `ε_pair > 0` for each fixed `(a₁, a₂) : ι × ι`, then take the finite minimum!
    have hPair : ∀ a₁ a₂ : ι, ∃ ε : ℝ, 0 < ε ∧
        ∀ (p p₁ p₂ : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ) (y₁ y₂ : P9Pt),
          p ∈ Ω₀ → p₁ ∈ K_c → p₂ ∈ K_c →
          ((p₁, (0 : MPt)), v₁) ∈ F.base.labelledCore a₁ →
          ((p₂, (0 : MPt)), v₂) ∈ F.base.labelledCore a₂ →
          dist p p₁ < ε → dist p p₂ < ε →
          y₁ ∈ (O p.1 p.2).OY a₁ a₂ → (O p.1 p.2).phiY a₁ a₂ y₁ = y₂ →
          dist y₁ (atlasCoord (O p₁.1 p₁.2).phiY
            ((O p₁.1 p₁.2).Q 0 ((O p₁.1 p₁.2).modPatch a₁).1 ((O p₁.1 p₁.2).modPatch a₁).2 (v₁ 0, v₁ 1)) a₁) < ε →
          dist y₂ (atlasCoord (O p₂.1 p₂.2).phiY
            ((O p₂.1 p₂.2).Q 0 ((O p₂.1 p₂.2).modPatch a₂).1 ((O p₂.1 p₂.2).modPatch a₂).2 (v₂ 0, v₂ 1)) a₂) < ε →
          ∃ b : β, (F.base.opParent b).i = a₁ ∧ (F.base.opParent b).j = a₂ ∧
            p ∈ (F.base.opParent b).param ∧
            f1ContactToPhase y₁ 1 ∈ (F.base.opParent b).U_i ∧
            f1ContactToPhase y₂ 1 ∈ (F.base.opParent b).U_j := by
      intro a₁ a₂
      by_contra hNo
      push Not at hNo
      have hSeq : ∀ n : ℕ, ∃ (p p₁ p₂ : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ) (y₁ y₂ : P9Pt),
          p ∈ Ω₀ ∧ p₁ ∈ K_c ∧ p₂ ∈ K_c ∧
          ((p₁, (0 : MPt)), v₁) ∈ F.base.labelledCore a₁ ∧
          ((p₂, (0 : MPt)), v₂) ∈ F.base.labelledCore a₂ ∧
          dist p p₁ < (1 : ℝ) / ((n : ℝ) + 1) ∧ dist p p₂ < (1 : ℝ) / ((n : ℝ) + 1) ∧
          y₁ ∈ (O p.1 p.2).OY a₁ a₂ ∧ (O p.1 p.2).phiY a₁ a₂ y₁ = y₂ ∧
          dist y₁ (atlasCoord (O p₁.1 p₁.2).phiY
            ((O p₁.1 p₁.2).Q 0 ((O p₁.1 p₁.2).modPatch a₁).1 ((O p₁.1 p₁.2).modPatch a₁).2 (v₁ 0, v₁ 1)) a₁) <
            (1 : ℝ) / ((n : ℝ) + 1) ∧
          dist y₂ (atlasCoord (O p₂.1 p₂.2).phiY
            ((O p₂.1 p₂.2).Q 0 ((O p₂.1 p₂.2).modPatch a₂).1 ((O p₂.1 p₂.2).modPatch a₂).2 (v₂ 0, v₂ 1)) a₂) <
            (1 : ℝ) / ((n : ℝ) + 1) ∧
          ∀ b : β, (F.base.opParent b).i = a₁ → (F.base.opParent b).j = a₂ →
            p ∈ (F.base.opParent b).param →
            f1ContactToPhase y₁ 1 ∈ (F.base.opParent b).U_i →
            f1ContactToPhase y₂ 1 ∉ (F.base.opParent b).U_j := fun n =>
        hNo ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
      choose ps p1s p2s v1s v2s y1s y2s hS using hSeq
      -- Extract a common convergent subsequence on the compact product `labelledCore a₁ × labelledCore a₂`.
      have hComp : IsCompact (F.base.labelledCore a₁ ×ˢ F.base.labelledCore a₂) :=
        (F.base.labelledCore_compact a₁).prod (F.base.labelledCore_compact a₂)
      obtain ⟨⟨⟨⟨p₁_inf, x₁_inf⟩, v₁_inf⟩, ⟨⟨p₂_inf, x₂_inf⟩, v₂_inf⟩⟩, ⟨hL1_inf, hL2_inf⟩, φ, hφ_mono, hφ_lim⟩ :=
        hComp.tendsto_subseq (x := fun n => (((p1s n, (0 : MPt)), v1s n), ((p2s n, (0 : MPt)), v2s n)))
          (fun n => ⟨(hS n).2.2.2.1, (hS n).2.2.2.2.1⟩)
      have hLim1 : Tendsto (fun m => ((p1s (φ m), (0 : MPt)), v1s (φ m))) atTop (𝓝 ((p₁_inf, x₁_inf), v₁_inf)) :=
        continuous_fst.continuousAt.tendsto.comp hφ_lim
      have hLim2 : Tendsto (fun m => ((p2s (φ m), (0 : MPt)), v2s (φ m))) atTop (𝓝 ((p₂_inf, x₂_inf), v₂_inf)) :=
        continuous_snd.continuousAt.tendsto.comp hφ_lim
      have hx1_eq : x₁_inf = 0 := tendsto_nhds_unique (continuous_snd.comp continuous_fst |>.continuousAt.tendsto.comp hLim1) tendsto_const_nhds
      have hx2_eq : x₂_inf = 0 := tendsto_nhds_unique (continuous_snd.comp continuous_fst |>.continuousAt.tendsto.comp hLim2) tendsto_const_nhds
      subst hx1_eq; subst hx2_eq
      have hp1_lim : Tendsto (fun m => p1s (φ m)) atTop (𝓝 p₁_inf) :=
        (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hLim1
      have hp2_lim : Tendsto (fun m => p2s (φ m)) atTop (𝓝 p₂_inf) :=
        (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hLim2
      have hv1_lim : Tendsto (fun m => v1s (φ m)) atTop (𝓝 v₁_inf) :=
        continuous_snd.continuousAt.tendsto.comp hLim1
      have hv2_lim : Tendsto (fun m => v2s (φ m)) atTop (𝓝 v₂_inf) :=
        continuous_snd.continuousAt.tendsto.comp hLim2
      have hInv_zero : Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
      have hp_lim : Tendsto (fun m => ps (φ m)) atTop (𝓝 p₁_inf) := by
        rw [Metric.tendsto_nhds] at hp1_lim hInv_zero ⊢
        intro ε hε
        filter_upwards [hp1_lim (ε / 2) (half_pos hε), hInv_zero (ε / 2) (half_pos hε)] with m hm1 hm2
        have h2 : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := by
          have := hm2; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
        calc dist (ps (φ m)) p₁_inf ≤ dist (ps (φ m)) (p1s (φ m)) + dist (p1s (φ m)) p₁_inf := dist_triangle _ _ _
          _ < (1 : ℝ) / ((φ m : ℝ) + 1) + ε / 2 := add_lt_add (hS (φ m)).2.2.2.2.2.1 hm1
          _ < ε := by linarith
      have hp2_eq : p₂_inf = p₁_inf := by
        have hp_lim2 : Tendsto (fun m => ps (φ m)) atTop (𝓝 p₂_inf) := by
          rw [Metric.tendsto_nhds] at hp2_lim hInv_zero ⊢
          intro ε hε
          filter_upwards [hp2_lim (ε / 2) (half_pos hε), hInv_zero (ε / 2) (half_pos hε)] with m hm1 hm2
          have h2 : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := by
            have := hm2; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
          calc dist (ps (φ m)) p₂_inf ≤ dist (ps (φ m)) (p2s (φ m)) + dist (p2s (φ m)) p₂_inf := dist_triangle _ _ _
            _ < (1 : ℝ) / ((φ m : ℝ) + 1) + ε / 2 := add_lt_add (hS (φ m)).2.2.2.2.2.2.1 hm1
            _ < ε := by linarith
        exact tendsto_nhds_unique hp_lim2 hp_lim
      rw [hp2_eq] at hp2_lim hL2_inf
      have hp_Kc : p₁_inf ∈ K_c := hKc.isClosed.mem_of_tendsto hp1_lim (Eventually.of_forall fun m => (hS (φ m)).2.1)
      have hp_Ω₀ : p₁_inf ∈ Ω₀ := hKcSub hp_Kc
      -- Convergence of `y1s (φ m) → y₁_inf` and `y2s (φ m) → y₂_inf`.
      set y₁_inf : P9Pt := atlasCoord (O p₁_inf.1 p₁_inf.2).phiY
        ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1)) a₁
      set y₂_inf : P9Pt := atlasCoord (O p₁_inf.1 p₁_inf.2).phiY
        ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1)) a₂
      have hc1_lim : Tendsto (fun m => atlasCoord (O (p1s (φ m)).1 (p1s (φ m)).2).phiY
          ((O (p1s (φ m)).1 (p1s (φ m)).2).Q 0 ((O (p1s (φ m)).1 (p1s (φ m)).2).modPatch a₁).1
            ((O (p1s (φ m)).1 (p1s (φ m)).2).modPatch a₁).2 (v1s (φ m) 0, v1s (φ m) 1)) a₁) atTop (𝓝 y₁_inf) :=
        (hCenterCont a₁ p₁_inf v₁_inf hL1_inf).tendsto.comp (hp1_lim.prodMk_nhds hv1_lim)
      have hc2_lim : Tendsto (fun m => atlasCoord (O (p2s (φ m)).1 (p2s (φ m)).2).phiY
          ((O (p2s (φ m)).1 (p2s (φ m)).2).Q 0 ((O (p2s (φ m)).1 (p2s (φ m)).2).modPatch a₂).1
            ((O (p2s (φ m)).1 (p2s (φ m)).2).modPatch a₂).2 (v2s (φ m) 0, v2s (φ m) 1)) a₂) atTop (𝓝 y₂_inf) :=
        (hCenterCont a₂ p₁_inf v₂_inf hL2_inf).tendsto.comp (hp2_lim.prodMk_nhds hv2_lim)
      have hy1_lim : Tendsto (fun m => y1s (φ m)) atTop (𝓝 y₁_inf) := by
        rw [Metric.tendsto_nhds] at hc1_lim hInv_zero ⊢
        intro ε hε
        filter_upwards [hc1_lim (ε / 2) (half_pos hε), hInv_zero (ε / 2) (half_pos hε)] with m hm1 hm2
        have h2 : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := by
          have := hm2; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
        calc dist (y1s (φ m)) y₁_inf ≤ dist (y1s (φ m)) _ + dist _ y₁_inf := dist_triangle _ _ _
          _ < (1 : ℝ) / ((φ m : ℝ) + 1) + ε / 2 := add_lt_add (hS (φ m)).2.2.2.2.2.2.2.2.2.1 hm1
          _ < ε := by linarith
      have hy2_lim : Tendsto (fun m => y2s (φ m)) atTop (𝓝 y₂_inf) := by
        rw [Metric.tendsto_nhds] at hc2_lim hInv_zero ⊢
        intro ε hε
        filter_upwards [hc2_lim (ε / 2) (half_pos hε), hInv_zero (ε / 2) (half_pos hε)] with m hm1 hm2
        have h2 : (1 : ℝ) / ((φ m : ℝ) + 1) < ε / 2 := by
          have := hm2; rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this; exact this
        calc dist (y2s (φ m)) y₂_inf ≤ dist (y2s (φ m)) _ + dist _ y₂_inf := dist_triangle _ _ _
          _ < (1 : ℝ) / ((φ m : ℝ) + 1) + ε / 2 := add_lt_add (hS (φ m)).2.2.2.2.2.2.2.2.2.2.1 hm1
          _ < ε := by linarith
      -- Apply relative Hausdorffness at `p₁_inf` to show `y₁_inf ∈ (O p₁_inf).OY a₁ a₂` and `phiY a₁ a₂ y₁_inf = y₂_inf`!
      have hOp_inf := F.base.fibre p₁_inf (F.param_subset (hΩ₀sub hp_Ω₀))
      have hAO_inf : IsHoloAtlas 5 (O p₁_inf.1 p₁_inf.2).UY (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY :=
        hOp_inf.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
      have hMod_inf := F.base.locally_standard (p₁_inf, 0) (F.base.pointCore_subset (F.base.labelledCore_actual a₁ _ hL1_inf).1)
      have hIn1_inf : AtlasInChart (O p₁_inf.1 p₁_inf.2).OY
          ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1)) a₁ :=
        ((hMod_inf.2.1 a₁ (v₁_inf 0, v₁_inf 1) 1).mp (F.base.labelledCore_actual a₁ _ hL1_inf).2).2
      have hIn2_inf : AtlasInChart (O p₁_inf.1 p₁_inf.2).OY
          ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1)) a₂ :=
        ((hMod_inf.2.1 a₂ (v₂_inf 0, v₂_inf 1) 1).mp (F.base.labelledCore_actual a₂ _ hL2_inf).2).2
      have hy1_UY : y₁_inf ∈ (O p₁_inf.1 p₁_inf.2).UY a₁ := (hAO_inf.2.1 a₁ _).2 (hAO_inf.2.2.2.2.1 _ a₁ hIn1_inf)
      have hy2_UY : y₂_inf ∈ (O p₁_inf.1 p₁_inf.2).UY a₂ := (hAO_inf.2.1 a₂ _).2 (hAO_inf.2.2.2.2.1 _ a₂ hIn2_inf)
      have hOv_inf := hHaus a₁ a₂ p₁_inf hp_Ω₀ y₁_inf hy1_UY y₂_inf hy2_UY
        ⟨fun m => ps (φ m), fun m => y1s (φ m),
         fun m => ⟨(hS (φ m)).1, (hS (φ m)).2.2.2.2.2.2.2.1⟩,
         hp_lim, hy1_lim,
         by simpa only [show ∀ m, (O (ps (φ m)).1 (ps (φ m)).2).phiY a₁ a₂ (y1s (φ m)) = y2s (φ m) from
           fun m => (hS (φ m)).2.2.2.2.2.2.2.2.1] using hy2_lim⟩
      -- By `IsSkyEmbedding`, `v₁_inf` and `v₂_inf` represent the SAME sky point (`p1p1Coord = (v₂_inf 0, v₂_inf 1)`)!
      have hSame_Q : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY
          ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1))
          ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1)) := by
        have h1 : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY
            ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1))
            (a₁, y₁_inf) := ⟨hIn1_inf, rfl⟩
        have h2 : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY (a₁, y₁_inf) (a₂, y₂_inf) := hOv_inf
        have h3 : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY (a₂, y₂_inf)
            ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1)) :=
          ⟨hAO_inf.2.2.2.2.1 _ a₂ hIn2_inf, hAO_inf.2.2.2.2.2.1 _ a₂ _ hIn2_inf⟩
        have h12 : AtlasSame (O p₁_inf.1 p₁_inf.2).OY (O p₁_inf.1 p₁_inf.2).phiY
            ((O p₁_inf.1 p₁_inf.2).Q 0 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1))
            (a₂, y₂_inf) :=
          let ht := hAO_inf.2.2.2.2.2.2.1 _ a₁ a₂ _ h1.1 h2.1
          ⟨ht.1, ht.2.symm.trans h2.2⟩
        have h123 := hAO_inf.2.2.2.2.2.2.1 _ a₂ _ _ h12.1 (h12.2.symm ▸ h3.1)
        exact ⟨h123.1, h123.2.symm.trans (by rw [h12.2]; exact h3.2)⟩
      have hP1P1 : P1P1Same ((O p₁_inf.1 p₁_inf.2).modPatch a₁).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₁).2 (v₁_inf 0, v₁_inf 1)
          ((O p₁_inf.1 p₁_inf.2).modPatch a₂).1 ((O p₁_inf.1 p₁_inf.2).modPatch a₂).2 (v₂_inf 0, v₂_inf 1) :=
        hOp_inf.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hSame_Q
      have hCoordEq : (![(p1p1Coord ((O p₁_inf.1 p₁_inf.2).modPatch a₁) ((O p₁_inf.1 p₁_inf.2).modPatch a₂) (v₁_inf 0, v₁_inf 1)).1,
          (p1p1Coord ((O p₁_inf.1 p₁_inf.2).modPatch a₁) ((O p₁_inf.1 p₁_inf.2).modPatch a₂) (v₁_inf 0, v₁_inf 1)).2] : H3ModQ) = v₂_inf := by
        rw [s34b1_p1p1Same_coord hP1P1]; funext l; fin_cases l <;> rfl
      -- Apply `F.base.overlap_cover` at `(p₁_inf, 0)` and contradict for large `m`!
      obtain ⟨b, hb_i, hb_j, hb_p, hb_ci, hb_cj⟩ :=
        F.base.overlap_cover a₁ a₂ (p₁_inf, 0) v₁_inf hL1_inf (hCoordEq.symm ▸ hL2_inf) (fun h => (hP1P1.1.resolve_left (fun e => h e.1)).2.1) (fun h => (hP1P1.2.resolve_left (fun e => h e.1)).2.1)
      obtain ⟨r_b, hr_b, hBuf_i, hBuf_j⟩ := (F.base.opParent b).buffers
      have hUi_inf : f1ContactToPhase y₁_inf 1 ∈ (F.base.opParent b).U_i := hBuf_i _ hb_ci (Metric.mem_ball_self hr_b)
      have hUj_inf : f1ContactToPhase y₂_inf 1 ∈ (F.base.opParent b).U_j := by
        have hEq2 : h1SymbolSkyLift (O p₁_inf.1 p₁_inf.2) 0 a₂
            (p1p1Coord ((O p₁_inf.1 p₁_inf.2).modPatch a₁) ((O p₁_inf.1 p₁_inf.2).modPatch a₂) (v₁_inf 0, v₁_inf 1), 1) =
            f1ContactToPhase y₂_inf 1 := by
          dsimp only [h1SymbolSkyLift, y₂_inf]; rw [s34b1_p1p1Same_coord hP1P1]
        exact hBuf_j _ (hEq2 ▸ hb_cj) (Metric.mem_ball_self hr_b)
      have hEv_p : ∀ᶠ m in atTop, ps (φ m) ∈ (F.base.opParent b).param :=
        hp_lim.eventually ((F.base.opParent b).param_open.mem_nhds hb_p)
      have hEv_i : ∀ᶠ m in atTop, f1ContactToPhase (y1s (φ m)) 1 ∈ (F.base.opParent b).U_i :=
        ((s34b1_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hy1_lim).eventually
          ((F.base.opParent b).U_i_open.mem_nhds hUi_inf)
      have hEv_j : ∀ᶠ m in atTop, f1ContactToPhase (y2s (φ m)) 1 ∈ (F.base.opParent b).U_j :=
        ((s34b1_contactToPhase_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hy2_lim).eventually
          ((F.base.opParent b).U_j_open.mem_nhds hUj_inf)
      obtain ⟨m, hm_p, hm_i, hm_j⟩ := (hEv_p.and (hEv_i.and hEv_j)).exists
      exact (hS (φ m)).2.2.2.2.2.2.2.2.2.2.2 b hb_i hb_j hm_p hm_i hm_j
    choose εp hεp_pos hεp_spec using hPair
    by_cases hI : Nonempty ι
    · rcases hI with ⟨i0⟩
      let S : Finset (ι × ι) := Finset.univ
      have hSne : S.Nonempty := ⟨(i0, i0), Finset.mem_univ _⟩
      let ε_ov : ℝ := S.inf' hSne fun ab => εp ab.1 ab.2
      have hε_pos : 0 < ε_ov := (Finset.lt_inf'_iff hSne).mpr fun ab _ => hεp_pos ab.1 ab.2
      refine ⟨ε_ov, hε_pos, fun a₁ a₂ p p₁ p₂ v₁ v₂ y₁ y₂ hp hp1 hp2 hv1 hv2 hd1 hd2 hoy hphi hdy1 hdy2 => ?_⟩
      have hle : ε_ov ≤ εp a₁ a₂ := Finset.inf'_le (f := fun ab : ι × ι => εp ab.1 ab.2) (Finset.mem_univ (a₁, a₂))
      exact hεp_spec a₁ a₂ p p₁ p₂ v₁ v₂ y₁ y₂ hp hp1 hp2 hv1 hv2
        (lt_of_lt_of_le hd1 hle) (lt_of_lt_of_le hd2 hle) hoy hphi
        (lt_of_lt_of_le hdy1 hle) (lt_of_lt_of_le hdy2 hle)
    · refine ⟨1, zero_lt_one, fun a₁ => (hI ⟨a₁⟩).elim⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
