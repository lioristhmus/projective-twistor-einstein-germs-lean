module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_inverse_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_universal_darboux_gluing_v1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix


/- The diagonal calculation adapts S_h_4c2d_literal_old_roundtrip_fold_v1_v1.
Only the F.1 fields of X.Valid and the original contact seed are used.
In particular no module at a new base point is needed. -/
private lemma s34c_f1ZEqOn_symm {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm

private lemma s34c_f1ZEqOn_trans {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)

private lemma s34c_f1ZEqOn_mono {U V : Set F1PhasePt} {P Q : F1ZSym}
    (hSub : V ⊆ U) (h : f1ZEqOn U P Q) : f1ZEqOn V P Q :=
  fun d q hq => h d q (hSub hq)

private lemma s34c_principal_prod (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact,
    f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma s34c_firstUnit_prod (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hQ : f1ZIsAnalytic 0 U Q)
    (hP1 : f1FirstUnitClass U P) (hQ1 : f1FirstUnitClass U Q) :
    f1FirstUnitClass U (f1ZProd 0 0 P Q) := by
  have hAn := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 U 0 0 P Q hP hQ
  refine ⟨hAn.1, fun q hq => ?_⟩
  have h := s34c_principal_prod 0 0 P Q q
  dsimp only [f1Principal] at h
  simp only [add_zero] at h
  rw [h, hP1.2 q hq, hQ1.2 q hq, mul_one]

private lemma s34c_adj_prod (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n P Q hP hQ

private lemma s34c_g5Unit_mono (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U)
    (hP : g5IsNormalizedUnitary U P) : g5IsNormalizedUnitary V P :=
  ⟨hB2a.2.2.2.2.2.2.2.2.2.2.1 0 U V P hVo hVc hSub hP.1,
   ⟨fun d hd q hq => hP.2.1.1 d hd q (hSub hq), fun q hq => hP.2.1.2 q (hSub hq)⟩,
   s34c_f1ZEqOn_mono hSub hP.2.2.1, s34c_f1ZEqOn_mono hSub hP.2.2.2⟩

private lemma s34c_g5Unit_prod (hF1 : T_f_1_local_model_v1)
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
  have hAdj := s34c_adj_prod hF1 hP.1 hQ.1
  refine ⟨hPQ_an, s34c_firstUnit_prod hF1 hP.1 hQ.1 hP.2.1 hQ.2.1, ?_, ?_⟩
  · refine s34c_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hAdj (fun _ _ _ => rfl))
      (s34c_f1ZEqOn_trans (hAssoc 0 0 0 _ _ _ hQa_an hPa_an hPQ_an) ?_)
    have hMid : f1ZEqOn U (f1ZProd 0 0 (f1ZAdjoint 0 P) (f1ZProd 0 0 P Q)) Q :=
      s34c_f1ZEqOn_trans (s34c_f1ZEqOn_symm (hAssoc 0 0 0 _ P Q hPa_an hP.1 hQ.1))
        (s34c_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hP.2.2.1 (fun _ _ _ => rfl)) (hOneL 0 Q hQ.1))
    exact s34c_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hMid) hQ.2.2.1
  · refine s34c_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hAdj)
      (s34c_f1ZEqOn_trans (hAssoc 0 0 0 P Q _ hP.1 hQ.1
        (hF1_6.2.2.2.2.2.2.2.1 U 0 0 _ _ hQa_an hPa_an)) ?_)
    have hMid : f1ZEqOn U (f1ZProd 0 0 Q (f1ZProd 0 0 (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P))) (f1ZAdjoint 0 P) :=
      s34c_f1ZEqOn_trans (s34c_f1ZEqOn_symm (hAssoc 0 0 0 Q _ _ hQ.1 hQa_an hPa_an))
        (s34c_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hQ.2.2.2 (fun _ _ _ => rfl)) (hOneL 0 _ hPa_an))
    exact s34c_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hMid) hP.2.2.2

private lemma s34c_g5Ad_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hUo : IsOpen U)
    {P : F1ZSym} {m : ℤ} {A B : F1ZSym} (hAB : f1ZEqOn U A B) :
    f1ZEqOn U (g5Ad P m A) (g5Ad P m B) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo m 0 _ _ _ _
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo 0 m P P A B (fun _ _ _ => rfl) hAB) (fun _ _ _ => rfl)

private lemma s34c_g5Ad_comp (hF1 : T_f_1_local_model_v1)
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
    have ha1 := s34c_f1ZEqOn_symm (hAssoc 0 m 0 P (f1ZProd 0 m Q A) (f1ZAdjoint 0 Q) hP hQA hQa)
    have ha2 := s34c_f1ZEqOn_symm (hAssoc 0 0 m P Q A hP hQ hA)
    simp only [zero_add, add_zero] at ha1 ha2
    exact s34c_f1ZEqOn_trans ha1 (hPr m 0 _ _ _ _ ha2 (fun _ _ _ => rfl))
  refine s34c_f1ZEqOn_trans (hPr m 0 _ _ _ _ h1 (fun _ _ _ => rfl)) ?_
  have h2 := hAssoc m 0 0 (f1ZProd 0 m (f1ZProd 0 0 P Q) A) (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P) hPQA hQa hPa
  refine s34c_f1ZEqOn_trans (by simpa only [add_zero] using h2) ?_
  exact hPr m 0 _ _ _ _ (fun _ _ _ => rfl) (s34c_f1ZEqOn_symm (s34c_adj_prod hF1 hP hQ))

private lemma s34c_g5Ad_unit_congr (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) {m : ℤ} {P Q A : F1ZSym}
    (hPQ : f1ZEqOn U P Q) :
    f1ZEqOn U (g5Ad P m A) (g5Ad Q m A) := by
  have hPr := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo
  have hAdj := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc 0 P Q hPQ
  exact hPr m 0 _ _ _ _ (hPr 0 m _ _ _ _ hPQ (fun _ _ _ => rfl)) hAdj

private lemma s34c_SL_mono {Ds Dt Ds' Dt' : Set F1PhasePt} {φ : F1ZSym → F1ZSym}
    {Φ : F1PhasePt → F1PhasePt} (h : f1IsSheafLocalOpMap Ds Dt φ Φ) (hs : Ds' ⊆ Ds) (ht : Dt' ⊆ Dt) :
    f1IsSheafLocalOpMap Ds' Dt' φ Φ :=
  fun Vs Vt a b c d e f g => h Vs Vt a b (c.trans hs) d e (f.trans ht) g

private lemma s34c_SL_congr {Ds Dt : Set F1PhasePt} {φ : F1ZSym → F1ZSym}
    {Φ Φ' : F1PhasePt → F1PhasePt} (h : f1IsSheafLocalOpMap Ds Dt φ Φ)
    (hEq : ∀ q ∈ Dt, Φ q = Φ' q) : f1IsSheafLocalOpMap Ds Dt φ Φ' := by
  intro Vs Vt hVso hVsc hVs hVto hVtc hVt hMap
  have hMap' : Set.MapsTo Φ Vt Vs := fun q hq => by rw [hEq q (hVt hq)]; exact hMap hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h Vs Vt hVso hVsc hVs hVto hVtc hVt hMap'
  refine ⟨h1, h2, h3, h4, fun m P hP => ⟨(h5 m P hP).1, fun q hq => ?_⟩, h6, h7⟩
  have hq' := (h5 m P hP).2 q hq
  show f1Principal m (φ P) q = f1Principal m P (Φ' q)
  rw [hq']
  show f1Principal m P (Φ q) = f1Principal m P (Φ' q)
  rw [hEq q (hVt hq)]

private lemma s34c_symp_self_id {ι : Type} {s : RawCentralContactSeed ι} {X : H3InitialSimpleV4 s}
    (hO : X.Valid) (b : ι) {q : F1PhasePt} (hq : q ∈ X.OOp b b) :
    f1ContactSymplect (s.phi b b) (s.c b b) q = q := by
  have hA : IsHoloAtlas 5 s.U s.O s.phi := s.atlas
  have hL : IsHoloLineBundle s.U s.O s.phi s.c := s.contact.1
  have hy : f1PhaseToContact q ∈ s.O b b := (hO.2.2.2.2.2.1 b b).1 hq
  have hyU : f1PhaseToContact q ∈ s.U b := (hA.2.1 b b).2 hy
  have hq0 : q.2 0 ≠ 0 := (hO.2.2.2.2.1 b).1 ((hO.1.2.1 b b).2.2 hq)
  show f1ContactToPhase (s.phi b b (f1PhaseToContact q))
    ((s.c b b (f1PhaseToContact q))⁻¹ * q.2 0) = q
  rw [(hA.2.2.1 b).2 _ hyU, hL.2.1 b _ hyU, inv_one, one_mul]
  refine Prod.ext (funext fun l => by fin_cases l <;> rfl) (funext fun l => ?_)
  fin_cases l <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq0]

private lemma s34c_diag_phiOp_eq_COp (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1)
    {ι : Type} {s : RawCentralContactSeed ι} {X : H3InitialSimpleV4 s}
    (hO : X.Valid) (b : ι) :
    ∀ (V_src V_tgt : Set F1PhasePt),
      IsOpen V_src → f1IsConic V_src → V_src ⊆ X.UOp b →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ X.O3Op b b b →
      V_tgt ⊆ V_src →
      ∀ m A, f1ZIsAnalytic m V_src A →
        f1ZEqOn V_tgt (X.phiOp b b A) (g5Ad (X.COp b b b) m A) := by
  have hO3_o : IsOpen (X.O3Op b b b) := (hO.1.2.2.1 b b b).1
  have hO3_c : f1IsConic (X.O3Op b b b) := (hO.1.2.2.1 b b b).2.1
  have hO3_oop : X.O3Op b b b ⊆ X.OOp b b := (hO.1.2.2.1 b b b).2.2.1
  have hO3_uop : X.O3Op b b b ⊆ X.UOp b := hO3_oop.trans (hO.1.2.1 b b).2.2
  have hU_o : IsOpen (X.UOp b) := (hO.1.1 b).1
  have hU_c : f1IsConic (X.UOp b) := (hO.1.1 b).2
  have hU_sec : X.UOp b ⊆ f1ConicSector := (hO.2.2.2.2.1 b).1
  have hSL_id : f1IsSheafLocalOpMap (X.UOp b) (X.O3Op b b b) id id :=
    fun Vs Vt _ _ _ hVto hVtc _ hMap =>
      ⟨fun _ _ h d q hq => h d q (hMap hq), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl,
       fun _ _ _ _ _ => rfl,
       fun m P hP => ⟨hB2a.2.2.2.2.2.2.2.2.2.2.1 m Vs Vt P hVto hVtc (fun q hq => hMap hq) hP,
         fun _ _ => rfl⟩,
       fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  have hSL_phi : f1IsSheafLocalOpMap (X.UOp b) (X.O3Op b b b) (X.phiOp b b) id :=
    s34c_SL_congr (s34c_SL_mono (hO.2.1 b b) subset_rfl hO3_oop)
      (fun q hq => s34c_symp_self_id hO b (hO3_oop hq))
  have hSL_phi2 : f1IsSheafLocalOpMap (X.UOp b) (X.O3Op b b b)
      (fun A => X.phiOp b b (X.phiOp b b A)) id :=
    s34c_SL_congr (hB2a.2.2.2.2.1 (X.UOp b) (X.O3Op b b b) (X.O3Op b b b) (X.phiOp b b) (X.phiOp b b)
      id id hO3_o hO3_c continuousOn_id (fun _ _ _ _ => rfl) (fun _ hq => hq) hSL_phi
      (s34c_SL_mono hSL_phi hO3_uop subset_rfl)) (fun _ _ => rfl)
  obtain ⟨U, hU_unit, hU_eq, _⟩ := hDarb.2.1 hU_o hU_c hU_sec hO3_o hO3_c
    (hO3_uop.trans hU_sec) (fun q hq => hO3_uop hq) (fun _ _ _ _ => rfl) hSL_id hSL_phi
  have hC_unit : g5IsNormalizedUnitary (X.O3Op b b b) (X.COp b b b) :=
    ⟨(hO.1.2.2.2.2.2.2.2.1 b b b).1, (hO.1.2.2.2.2.2.2.2.1 b b b).2.1,
     (hO.1.2.2.2.2.2.2.2.1 b b b).2.2.1, (hO.1.2.2.2.2.2.2.2.1 b b b).2.2.2⟩
  have hU_eq_C : f1ZEqOn (X.O3Op b b b) U (X.COp b b b) := by
    obtain ⟨W, _, _, hW_uniq⟩ := hDarb.2.1 hU_o hU_c hU_sec hO3_o hO3_c
      (hO3_uop.trans hU_sec) (fun q hq => hO3_uop hq) (fun _ _ _ _ => rfl) hSL_id hSL_phi2
    have hUU := s34c_g5Unit_prod hF1 hU_unit hU_unit
    have hCU := s34c_g5Unit_prod hF1 hC_unit hU_unit
    have hEqProd : f1ZEqOn (X.O3Op b b b) (f1ZProd 0 0 U U) (f1ZProd 0 0 (X.COp b b b) U) := by
      refine s34c_f1ZEqOn_trans (hW_uniq _ hUU.1 hUU.2.1 hUU.2.2.1 ?_)
        (s34c_f1ZEqOn_symm (hW_uniq _ hCU.1 hCU.2.1 hCU.2.2.1 ?_))
      · intro Vs Vt hVso hVsc hVs hVto hVtc hVt hMap m A hA
        have hA_vt := hB2a.2.2.2.2.2.2.2.2.2.2.1 m Vs Vt A hVto hVtc (fun q hq => hMap hq) hA
        have hU_vt := hB2a.2.2.2.2.2.2.2.2.2.2.1 0 _ Vt U hVto hVtc hVt hU_unit.1
        have hPhiA := ((hSL_phi Vs Vt hVso hVsc hVs hVto hVtc hVt hMap).2.2.2.2.1 m A hA).1
        exact s34c_f1ZEqOn_trans
          (hU_eq Vt Vt hVto hVtc (hVt.trans hO3_uop) hVto hVtc hVt (fun q hq => hq) m _ hPhiA)
          (s34c_f1ZEqOn_trans
            (s34c_g5Ad_congr hF1 hVto (hU_eq Vs Vt hVso hVsc hVs hVto hVtc hVt hMap m A hA))
            (s34c_g5Ad_comp hF1 hU_vt hU_vt hA_vt))
      · intro Vs Vt hVso hVsc hVs hVto hVtc hVt hMap m A hA
        have hA_vt := hB2a.2.2.2.2.2.2.2.2.2.2.1 m Vs Vt A hVto hVtc (fun q hq => hMap hq) hA
        have hU_vt := hB2a.2.2.2.2.2.2.2.2.2.2.1 0 _ Vt U hVto hVtc hVt hU_unit.1
        have hC_vt := hB2a.2.2.2.2.2.2.2.2.2.2.1 0 _ Vt (X.COp b b b) hVto hVtc hVt hC_unit.1
        exact s34c_f1ZEqOn_trans
          (hO.2.2.1 b b b Vs Vt hVso hVsc hVs hVto hVtc hVt
            (fun q hq => by
              show f1ContactSymplect (s.phi b b) (s.c b b) q ∈ Vs
              rw [s34c_symp_self_id hO b (hO3_oop (hVt hq))]; exact hMap hq) m A hA)
          (s34c_f1ZEqOn_trans
            (s34c_g5Ad_congr hF1 hVto (hU_eq Vs Vt hVso hVsc hVs hVto hVtc hVt hMap m A hA))
            (s34c_g5Ad_comp hF1 hC_vt hU_vt hA_vt))
    have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
    have hPr := hF1_7.1 (X.O3Op b b b) hO3_o
    have hAssoc := hF1_7.2.2.1 (X.O3Op b b b)
    have hOneR := hF1_7.2.2.2.2.1 (X.O3Op b b b)
    have hUa := hF1.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (X.O3Op b b b) 0 U hU_unit.1
    have hL : f1ZEqOn (X.O3Op b b b) (f1ZProd 0 0 (f1ZProd 0 0 U U) (f1ZAdjoint 0 U)) U :=
      s34c_f1ZEqOn_trans (hAssoc 0 0 0 U U _ hU_unit.1 hU_unit.1 hUa)
        (s34c_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hU_unit.2.2.2) (hOneR 0 U hU_unit.1))
    have hR : f1ZEqOn (X.O3Op b b b)
        (f1ZProd 0 0 (f1ZProd 0 0 (X.COp b b b) U) (f1ZAdjoint 0 U)) (X.COp b b b) :=
      s34c_f1ZEqOn_trans (hAssoc 0 0 0 _ U _ hC_unit.1 hU_unit.1 hUa)
        (s34c_f1ZEqOn_trans (hPr 0 0 _ _ _ _ (fun _ _ _ => rfl) hU_unit.2.2.2) (hOneR 0 _ hC_unit.1))
    exact s34c_f1ZEqOn_trans (s34c_f1ZEqOn_symm hL)
      (s34c_f1ZEqOn_trans (hPr 0 0 _ _ _ _ hEqProd (fun _ _ _ => rfl)) hR)
  intro Vs Vt hVso hVsc hVs hVto hVtc hVt hSub m A hA
  exact s34c_f1ZEqOn_trans (hU_eq Vs Vt hVso hVsc hVs hVto hVtc hVt (fun q hq => hSub hq) m A hA)
    (s34c_g5Ad_unit_congr hF1 hVto hVtc (s34c_f1ZEqOn_mono hVt hU_eq_C))

private theorem oldFold
    (hF1 : T_f_1_local_model_v1)
    (hB2a : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hDarb : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1)
    {ι : Type} {s : RawCentralContactSeed ι} {X : H3InitialSimpleV4 s}
    (hO : X.Valid) (i j : ι) (W : Set F1PhasePt)
    (hWo : IsOpen W) (hWc : f1IsConic W) (hM : W ⊆ X.O3Op j i j) (hD : W ⊆ X.O3Op j j j) :
    let C := f1ZProd 0 0 (X.COp j i j) (X.COp j j j)
    g5IsNormalizedUnitary W C ∧
    ∀ m A, f1ZIsAnalytic m W A →
      f1ZEqOn W (X.phiOp j i (X.phiOp i j A)) (g5Ad C m A) := by
  intro Ctot
  have hO3 (a b c : ι) : g5IsNormalizedUnitary (X.O3Op a b c) (X.COp a b c) :=
    ⟨(hO.1.2.2.2.2.2.2.2.1 a b c).1, (hO.1.2.2.2.2.2.2.2.1 a b c).2.1,
     (hO.1.2.2.2.2.2.2.2.1 a b c).2.2.1, (hO.1.2.2.2.2.2.2.2.1 a b c).2.2.2⟩
  have hCU := s34c_g5Unit_mono hB2a hWo hWc hM (hO3 j i j)
  have hDU := s34c_g5Unit_mono hB2a hWo hWc hD (hO3 j j j)
  refine ⟨s34c_g5Unit_prod hF1 hCU hDU,?_⟩
  intro m A hA
  have hDouble : W ⊆ X.OOp j j := hD.trans (hO.1.2.2.1 j j j).2.2.1
  have hChart : W ⊆ X.UOp j := hDouble.trans (hO.1.2.1 j j).2.2
  have hSelf : MapsTo (f1ContactSymplect (s.phi j j) (s.c j j)) W W := by
    intro q hq
    rw [s34c_symp_self_id hO j (hDouble hq)]
    exact hq
  have hFold := hO.2.2.1 j i j W W hWo hWc hChart hWo hWc hM hSelf m A hA
  have hDiag := s34c_diag_phiOp_eq_COp hF1 hB2a hDarb hO j W W hWo hWc hChart
    hWo hWc hD Subset.rfl m A hA
  exact s34c_f1ZEqOn_trans hFold
    (s34c_f1ZEqOn_trans (s34c_g5Ad_congr hF1 hWo hDiag)
      (s34c_g5Ad_comp hF1 hCU.1 hDU.1 hA))

private lemma h4s_phaseToContact_contactToPhase (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4s_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  have h0 : q.2 0 ≠ 0 := hq
  apply Prod.ext
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact]
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ h0]

private lemma drop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private lemma adjoint_invol_zero (hF1 : T_f_1_local_model_v1)
    {V : Set F1PhasePt} {u : F1ZSym} (hu : f1ZIsAnalytic 0 V u) :
    f1ZEqOn V (f1ZAdjoint 0 (f1ZAdjoint 0 u)) u := by
  have hI := (hF1.2.2.1 V 0 0 (f1ToDrop 0 u) (f1ToDrop 0 u) hu.2 hu.2).2.2.1
  intro d q hq
  simp only [f1ZAdjoint,drop_ofDrop,f1OfDrop]
  split_ifs with hd
  · rw [hI (0-d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : 0 - ((0 - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hu.1 d (not_le.mp hd) q hq).symm

private lemma adjoint_first_zero (hF1 : T_f_1_local_model_v1)
    {V : Set F1PhasePt} {u : F1ZSym} (hu : f1ZIsAnalytic 0 V u)
    (hstar : f1ZIsAnalytic 0 V (f1ZAdjoint 0 u)) (hU1 : f1FirstUnitClass V u) :
    f1FirstUnitClass V (f1ZAdjoint 0 u) := by
  have hP := (hF1.2.2.1 V 0 0 (f1ToDrop 0 u) (f1ToDrop 0 u) hu.2 hu.2).2.2.2.2.1
  refine ⟨hstar.1,fun q hq => ?_⟩
  simp only [f1ZAdjoint,f1OfDrop,le_refl,↓reduceIte,sub_self,Int.toNat_zero]
  rw [hP q hq,zpow_zero,one_mul]
  simpa [f1ToDrop] using hU1.2 q hq

private lemma local_comp {A B C : Set F1PhasePt}
    {f g : F1ZSym → F1ZSym} {α β : F1PhasePt → F1PhasePt}
    (hf : f1IsLocalOpMap A B f (fun h p => h (α p)))
    (hg : f1IsLocalOpMap B C g (fun h p => h (β p)))
    (hβ : MapsTo β C B) :
    f1IsLocalOpMap A C (g ∘ f) (fun h p => h (α (β p))) := by
  refine ⟨fun P Q h => hg.1 _ _ (hf.1 P Q h),?_,?_,?_,?_,?_,?_⟩
  · exact fun d q hq => (hg.1 _ _ hf.2.1 d q hq).trans (hg.2.1 d q hq)
  · exact fun P Q d q hq =>
      (hg.1 _ _ (hf.2.2.1 P Q) d q hq).trans (hg.2.2.1 _ _ d q hq)
  · exact fun c P d q hq =>
      (hg.1 _ _ (hf.2.2.2.1 c P) d q hq).trans (hg.2.2.2.1 _ _ d q hq)
  · intro m P hP
    have hF := hf.2.2.2.2.1 m P hP
    have hG := hg.2.2.2.2.1 m (f P) hF.1
    exact ⟨hG.1,fun p hp => (hG.2 p hp).trans (hF.2 (β p) (hβ hp))⟩
  · intro m n P Q hP hQ d q hq
    exact (hg.1 _ _ (hf.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
      (hg.2.2.2.2.2.1 m n _ _ (hf.2.2.2.2.1 m P hP).1 (hf.2.2.2.2.1 n Q hQ).1 d q hq)
  · intro m P hP d q hq
    exact (hg.1 _ _ (hf.2.2.2.2.2.2 m P hP) d q hq).trans
      (hg.2.2.2.2.2.2 m _ (hf.2.2.2.2.1 m P hP).1 d q hq)

private lemma h4s_phaseToContact_scale (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem phase_scale (Phi : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt)
    {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Phi c (q.1, s • q.2) =
      ((f1ContactSymplect Phi c q).1, s • (f1ContactSymplect Phi c q).2) := by
  unfold f1ContactSymplect
  rw [h4s_phaseToContact_scale q hs]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma inversePhase {ι : Type} {s : RawCentralContactSeed ι}
    {X : H3InitialSimpleV4 s} (h : X.Valid) (i j : ι) :
    LeftInvOn (f1ContactSymplect (s.phi j i) (s.c j i))
      (f1ContactSymplect (s.phi i j) (s.c i j)) (X.OOp i j) := by
  intro q hq
  let y := f1PhaseToContact q
  have hy : y ∈ s.O i j := (h.2.2.2.2.2.1 i j).1 hq
  have hs : q ∈ f1ConicSector := (h.2.2.2.2.1 i).1 ((h.1.2.1 i j).2.2 hq)
  have hu : s.c j i (s.phi i j y) * s.c i j y = 1 :=
    (s.contact.1.2.2 i j i _ hy (s.atlas.2.2.2.2.1 i j hy)).trans
      (s.contact.1.2.1 i y ((s.atlas.2.1 i j).2 hy))
  have hn : s.c i j y ≠ 0 := by
    intro e
    rw [e,mul_zero] at hu
    exact zero_ne_one hu
  have ht : (s.c i j y)⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hn) hs
  change f1ContactSymplect (s.phi j i) (s.c j i)
    (f1ContactToPhase (s.phi i j y) ((s.c i j y)⁻¹ * q.2 0)) = q
  unfold f1ContactSymplect
  rw [h4s_phaseToContact_contactToPhase _ ht,s.atlas.2.2.2.2.2.1 i j y hy]
  change f1ContactToPhase y ((s.c j i (s.phi i j y))⁻¹ * ((s.c i j y)⁻¹ * q.2 0)) = q
  rw [← mul_assoc, ← mul_inv_rev, (mul_comm _ _).trans hu, inv_one, one_mul]
  exact h4s_contactToPhase_phaseToContact hs

private lemma repeatedOverlaps {ι : Type} {s : RawCentralContactSeed ι} {X : H3InitialSimpleV4 s}
    (h : X.Valid) (i j : ι) :
    X.OOp j i ⊆ X.O3Op j i j ∧ X.OOp j i ⊆ X.O3Op j j j := by
  suffices ∀ q ∈ X.OOp j i, q ∈ X.O3Op j i j ∧ q ∈ X.O3Op j j j from
    ⟨fun _ hq => (this _ hq).1, fun _ hq => (this _ hq).2⟩
  intro q hq
  let y := f1PhaseToContact q
  have hv : y ∈ s.O j i := (h.2.2.2.2.2.1 j i).1 hq
  have hu := (s.atlas.2.1 j i).2 hv
  have hj : y ∈ s.O j j := by rw [(s.atlas.2.2.1 j).1]; exact hu
  have hs : q ∈ f1ConicSector := (h.2.2.2.2.1 j).1 ((h.1.2.1 j i).2.2 hq)
  have hit := (h.2.2.2.2.2.2.2.2.1 (j,y) (q.2 0) hs).2.2.1
  have eq : f1ContactToPhase (atlasCoord s.phi (j,y) j) (q.2 0) = q :=
    (congrArg (fun w => f1ContactToPhase w (q.2 0)) ((s.atlas.2.2.1 j).2 _ hu)).trans
      (h4s_contactToPhase_phaseToContact hs)
  rw [← eq]
  exact ⟨hit j i j hj hv hj,hit j j j hj hj hj⟩

private lemma normalizedStar (model : T_f_1_local_model_v1)
    {V : Set F1PhasePt} {C : F1ZSym} (unit : g5IsNormalizedUnitary V C) :
    g5IsNormalizedUnitary V (f1ZAdjoint 0 C) := by
  have star := model.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 V 0 C unit.1
  have prod := model.2.2.2.2.2.2.2.2.2.2.2.1 V unit.1.2.1 0 0
  have inv := adjoint_invol_zero model unit.1
  exact ⟨star,adjoint_first_zero model unit.1 star unit.2.1,
    s34c_f1ZEqOn_trans (prod _ _ _ _ inv (fun _ _ _ => rfl)) unit.2.2.2,
    s34c_f1ZEqOn_trans (prod _ _ _ _ (fun _ _ _ => rfl) inv) unit.2.2.1⟩

/-- First compute a left inverse for every oriented overlap. Applying
the opposite left inverse to the two images under the reverse arrow
proves right cancellation on matched windows. -/
theorem S_h_3_origin_inverse_v6_v1
    (model : T_f_1_local_model_v1)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (glue : T_h_4c2d_lorentz_family_universal_darboux_gluing_v1)
    (ad : T_h_4a_closed_star_and_contracts_v1) : T_h_3_origin_inverse_v6 := by
  intro ι s X h
  let g := fun i j => f1ContactSymplect (s.phi i j) (s.c i j)
  let C := fun i j => f1ZProd 0 0 (X.COp j i j) (X.COp j j j)
  let back := fun i j => h4AdUnit (X.OOp j i) (f1ZAdjoint 0 (C i j)) ∘ X.phiOp j i
  have op (i j) : IsOpen (X.OOp i j) := (h.1.2.1 i j).1
  have cone (i j) : f1IsConic (X.OOp i j) := (h.1.2.1 i j).2.1
  have sector (i j) : X.OOp i j ⊆ f1ConicSector :=
    (h.1.2.1 i j).2.2.trans (h.2.2.2.2.1 i).1
  have loc (i j) : f1IsSheafLocalOpMap (X.OOp j i) (X.OOp i j) (X.phiOp i j) (g i j) :=
    s34c_SL_mono (h.2.1 i j) (h.1.2.1 j i).2.2 Subset.rfl
  have maps (i j) : MapsTo (g i j) (X.OOp i j) (X.OOp j i) := (h.2.2.2.2.2.1 i j).2
  have fold (i j) (V) (o : IsOpen V) (c : f1IsConic V) (sub : V ⊆ X.OOp j i) :=
    oldFold model base glue h i j V o c (sub.trans (repeatedOverlaps h i j).1)
      (sub.trans (repeatedOverlaps h i j).2)
  have unit (i j) : g5IsNormalizedUnitary (X.OOp j i) (C i j) :=
    (fold i j _ (op j i) (cone j i) Subset.rfl).1
  have inner (i j) :=
    ad.2.2.1 _ _ (op j i) (cone j i) (sector j i) (unit i j).1
      (unit i j).2.1 (unit i j).2.2.1 (unit i j).2.2.2
  have rev (i j) :=
    let u := normalizedStar model (unit i j)
    ad.2.2.1 _ _ (op j i) (cone j i) (sector j i) u.1 u.2.1 u.2.2.1 u.2.2.2
  have localBack (i j) : f1IsSheafLocalOpMap (X.OOp i j) (X.OOp j i) (back i j) (g j i) := by
    intro U V o c su p t sv m
    exact local_comp (loc j i U V o c su p t sv m)
      ((rev i j).1 V V p t sv p t sv (fun _ hv => hv)) (fun _ hv => hv)
  have left (i j) (V) (o : IsOpen V) (c : f1IsConic V) (sub : V ⊆ X.OOp j i)
      (m : ℤ) (P : F1ZSym) (ha : f1ZIsAnalytic m V P) :
      f1ZEqOn V (back i j (X.phiOp i j P)) P := by
    have f := (fold i j V o c sub).2 m P ha
    have v := (inner i j).2 V m P o c sub ha
    have w := (rev i j).1 V V o c sub o c sub (fun _ hv => hv)
    exact s34c_f1ZEqOn_trans (w.1 _ _ (s34c_f1ZEqOn_trans f (s34c_f1ZEqOn_symm v.1))) v.2.1
  intro i j _ _ _ _
  refine ⟨inversePhase h i j,?_,localBack i j,?_⟩
  · have scale : ∀ q ∈ X.OOp i j, ∀ t : ℂ, t ≠ 0 →
        g i j (q.1,t • q.2) = ((g i j q).1,t • (g i j q).2) :=
      fun q _ _ ht => phase_scale _ _ q ht
    have cont := (glue.1 (op j i) (cone j i) (sector j i) (op i j) (cone i j)
      (sector i j) (maps i j) scale (loc i j)).1.continuousOn
    exact s34c_SL_congr (base.2.2.2.2.1 _ _ _ (X.phiOp i j) (X.phiOp j i) (g i j) (g j i) (op i j) (cone i j)
      cont scale (maps j i) (loc i j) (loc j i)) (fun _ hq => inversePhase h j i hq)
  intro V o c sv
  refine ⟨(fold i j V o c sv).1,(fold i j V o c sv).2,left i j V o c sv,?_⟩
  intro U p t su b
  have raw := loc j i U V p t su o c sv b
  constructor
  · intro m Q hQ
    exact ((rev i j).2 V m _ o c sv (raw.2.2.2.2.1 m Q hQ).1).1
  intro f m Q hQ
  have a := ((localBack i j U V p t su o c sv b).2.2.2.2.1 m Q hQ).1
  have d := ((loc i j V U o c sv p t su f).2.2.2.2.1 m _ a).1
  have cmp := s34c_f1ZEqOn_trans ((fold i j V o c sv).2 m _ a)
    (s34c_f1ZEqOn_symm ((inner i j).2 V m _ o c sv a).1)
  have turn := s34c_f1ZEqOn_trans cmp ((inner i j).2 V m _ o c sv (raw.2.2.2.2.1 m Q hQ).1).2.2
  have e := (localBack j i V U o c sv p t su f).1 _ _ turn
  exact s34c_f1ZEqOn_trans (s34c_f1ZEqOn_symm (left j i U p t su m _ d))
    (s34c_f1ZEqOn_trans e (left j i U p t su m Q hQ))

end ProjectiveTwistorEinsteinGerms.Cards
end
