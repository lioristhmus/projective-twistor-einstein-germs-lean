module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_symbol_germ_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Identity phase and restriction, from the fixed H.4c2c roundtrip proof.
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

-- Local unit cancellation, from H.4c2d old edge inverse window cancellation.
private lemma reverseEq {U : Set F1PhasePt} {P Q : F1ZSym} (h : f1ZEqOn U P Q) :
    f1ZEqOn U Q P := fun d q hq => (h d q hq).symm


private lemma chain {U : Set F1PhasePt} {P Q R : F1ZSym}
    (h1 : f1ZEqOn U P Q) (h2 : f1ZEqOn U Q R) : f1ZEqOn U P R :=
  fun d q hq => (h1 d q hq).trans (h2 d q hq)


private lemma edgeCancel_adj_prod (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q))
      (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 U m n P Q hP hQ


private lemma edgeCancel_g5Ad_congr (hF1 : T_f_1_local_model_v1) {U : Set F1PhasePt} (hUo : IsOpen U)
    {P : F1ZSym} {m : ℤ} {A B : F1ZSym} (hAB : f1ZEqOn U A B) :
    f1ZEqOn U (g5Ad P m A) (g5Ad P m B) :=
  hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo m 0 _ _ _ _
    (hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo 0 m P P A B (fun _ _ _ => rfl) hAB) (fun _ _ _ => rfl)


private lemma edgeCancel_g5Ad_comp (hF1 : T_f_1_local_model_v1)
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
  have hPQ : f1ZIsAnalytic 0 U (f1ZProd 0 0 P Q) := by
    simpa only [add_zero] using hF1_6.2.2.2.2.2.2.2.1 U 0 0 P Q hP hQ
  have hPQA : f1ZIsAnalytic m U (f1ZProd 0 m (f1ZProd 0 0 P Q) A) := by
    simpa only [zero_add] using hF1_6.2.2.2.2.2.2.2.1 U 0 m _ A hPQ hA
  have h1 : f1ZEqOn U (f1ZProd 0 m P (f1ZProd m 0 (f1ZProd 0 m Q A) (f1ZAdjoint 0 Q)))
      (f1ZProd m 0 (f1ZProd 0 m (f1ZProd 0 0 P Q) A) (f1ZAdjoint 0 Q)) := by
    have ha1 := hAssoc 0 m 0 P (f1ZProd 0 m Q A) (f1ZAdjoint 0 Q) hP hQA hQa
    have ha2 := hAssoc 0 0 m P Q A hP hQ hA
    simp only [zero_add, add_zero] at ha1 ha2
    exact chain (reverseEq ha1) (hPr m 0 _ _ _ _ (reverseEq ha2) (fun _ _ _ => rfl))
  have h2 := hAssoc m 0 0 (f1ZProd 0 m (f1ZProd 0 0 P Q) A) (f1ZAdjoint 0 Q) (f1ZAdjoint 0 P) hPQA hQa hPa
  simp only [add_zero] at h2
  have hAdj := edgeCancel_adj_prod hF1 hP hQ
  exact chain (hPr m 0 _ _ _ _ h1 (fun _ _ _ => rfl))
    (chain h2 (hPr m 0 _ _ _ _ (fun _ _ _ => rfl) (reverseEq hAdj)))


private lemma edgeCancel_g5Ad_unit_congr (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) {m : ℤ} {P Q A : F1ZSym}
    (hPQ : f1ZEqOn U P Q) :
    f1ZEqOn U (g5Ad P m A) (g5Ad Q m A) := by
  have hPr := hF1.2.2.2.2.2.2.2.2.2.2.2.1 U hUo
  have hAdj := hF1.2.2.2.2.2.2.2.2.2.2.2.2.1 U hUo hUc 0 P Q hPQ
  exact hPr m 0 _ _ _ _ (hPr 0 m _ _ _ _ hPQ (fun _ _ _ => rfl)) hAdj


private lemma edgeCancel_g5Ad_inv_cancel (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} (hUc : f1IsConic U) {m : ℤ} {P A : F1ZSym}
    (hP : g5IsNormalizedUnitary U P) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (g5Ad (f1ZAdjoint 0 P) m (g5Ad P m A)) A := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hUo : IsOpen U := hA.2.1
  have hPa := hF1_6.2.2.2.2.2.2.2.2.1 U 0 P hP.1
  have hTD : f1ToDrop 0 f1ZOne = f1DropOne := by
    funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
  have hOneAdj : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
    intro d q _
    show f1OfDrop 0 (f1DropAdjoint (f1ToDrop 0 f1ZOne)) d q.1 q.2 = f1OfDrop 0 f1DropOne d q.1 q.2
    rw [hTD]; simp only [f1OfDrop]
    split_ifs
    · exact hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.2 _ q
    · rfl
  have hPr := hF1_7.1 U hUo
  have hOneL := hF1_7.2.2.2.1 U m A hA
  have hOneR := hF1_7.2.2.2.2.1 U m A hA
  exact chain (edgeCancel_g5Ad_comp hF1 hPa hP.1 hA)
    (chain (edgeCancel_g5Ad_unit_congr hF1 hUo hUc hP.2.2.1)
      (chain (hPr m 0 _ _ _ _ hOneL hOneAdj) hOneR))


private lemma edgeCancel_g5Ad_rev_cancel (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {m : ℤ} {P A : F1ZSym}
    (hP : g5IsNormalizedUnitary U P) (hA : f1ZIsAnalytic m U A) :
    f1ZEqOn U (g5Ad P m (g5Ad (f1ZAdjoint 0 P) m A)) A := by
  have hF1_6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hF1_7 := hF1.2.2.2.2.2.2.2.2.2.2.2
  have hUo : IsOpen U := hA.2.1
  have hUc : f1IsConic U := hA.2.2.1
  have hPa := hF1_6.2.2.2.2.2.2.2.2.1 U 0 P hP.1
  have hTD : f1ToDrop 0 f1ZOne = f1DropOne := by
    funext r y p; simp [f1ToDrop, f1ZOne, f1OfDrop]
  have hOneAdj : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne := by
    intro d q _
    show f1OfDrop 0 (f1DropAdjoint (f1ToDrop 0 f1ZOne)) d q.1 q.2 = f1OfDrop 0 f1DropOne d q.1 q.2
    rw [hTD]; simp only [f1OfDrop]
    split_ifs
    · exact hF1.2.2.2.2.2.2.2.2.2.1.2.2.2.2 _ q
    · rfl
  have hPr := hF1_7.1 U hUo
  have hOneL := hF1_7.2.2.2.1 U m A hA
  have hOneR := hF1_7.2.2.2.2.1 U m A hA
  exact chain (edgeCancel_g5Ad_comp hF1 hP.1 hPa hA)
    (chain (edgeCancel_g5Ad_unit_congr hF1 hUo hUc hP.2.2.2)
      (chain (hPr m 0 _ _ _ _ hOneL hOneAdj) hOneR))

private lemma edgeCancel_g5Ad_analytic (hF1 : T_f_1_local_model_v1)
    {U : Set F1PhasePt} {m : ℤ} {P A : F1ZSym}
    (hP : f1ZIsAnalytic 0 U P) (hA : f1ZIsAnalytic m U A) :
    f1ZIsAnalytic m U (g5Ad P m A) := by
  have h6 := hF1.2.2.2.2.2.2.2.2.2.2.1
  have hp := h6.2.2.2.2.2.2.2.1 U 0 m P A hP hA
  have hp' : f1ZIsAnalytic m U (f1ZProd 0 m P A) := by simpa only [zero_add] using hp
  have hs := h6.2.2.2.2.2.2.2.2.1 U 0 P hP
  simpa only [g5Ad, add_zero] using h6.2.2.2.2.2.2.2.1 U m 0 _ _ hp' hs

-- Analytic charts and scaling as in the proof of the mixed descent germ.
private lemma h4hb_uop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i : ι) :
    O.UOp i ⊆ f1ConicSector ∧ Set.MapsTo f1PhaseToContact (O.UOp i) (O.UY i) := hO.2.2.2.2.1 i

private lemma h4hb_oop {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    Set.MapsTo f1PhaseToContact (O.OOp i j) (O.OY i j) ∧
    Set.MapsTo (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) (O.OOp j i) :=
  hO.2.2.2.2.2.1 i j

private lemma h4hb_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h4hb_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h4hb_cal hO).1.1

private lemma h4hb_lb {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloLineBundle O.UY O.OY O.phiY O.cY := (h4hb_cal hO).1.2.1.1

private lemma h4hb_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact right_ne_zero_of_mul_eq_one h1

private lemma h4hb_recovers (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4hb_c2p_smul (y : P9Pt) (t c : ℂ) :
    f1ContactToPhase y (c * t) = ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) := by
  refine Prod.ext rfl (funext fun i => ?_); fin_cases i <;> simp [f1ContactToPhase, mul_assoc]

private lemma h4hb_p2c_smul {q : F1PhasePt} {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  ext i; fin_cases i <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]

private lemma h4hb_p2c_contOn : ContinuousOn f1PhaseToContact f1ConicSector := by
  refine continuousOn_pi.mpr fun i => ?_
  fin_cases i
  · exact ((continuous_apply 0).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_fst).continuousOn
  · exact ((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn (fun _ h => h)
  · exact ((continuous_apply 2).comp continuous_fst).continuousOn

private lemma h4hb_c2p_cont : Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2); exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3); exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private lemma h4hb_symp_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ) {q : F1PhasePt} {c0 : ℂ} (hc0 : c0 ≠ 0) :
    f1ContactSymplect Φ c (q.1, c0 • q.2) =
      ((f1ContactSymplect Φ c q).1, c0 • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4hb_p2c_smul hc0, Pi.smul_apply, smul_eq_mul]
  rw [← h4hb_c2p_smul]; congr 1; ring

private lemma h4hb_symp_contOn {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    ContinuousOn (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  have hAt := h4hb_at hO; have hLb := h4hb_lb hO
  have hP2C : ContinuousOn f1PhaseToContact (O.OOp i j) :=
    h4hb_p2c_contOn.mono fun q hq => (h4hb_uop hO i).1 ((hO.1.2.1 i j).2.2 hq)
  have hPhi : ContinuousOn (fun q => O.phiY i j (f1PhaseToContact q)) (O.OOp i j) :=
    (hAt.2.2.2.1 i j).continuousOn.comp hP2C (h4hb_oop hO i j).1
  have hc : ContinuousOn (fun q => (O.cY i j (f1PhaseToContact q))⁻¹) (O.OOp i j) :=
    ((hLb.1 i j).continuousOn.comp hP2C (h4hb_oop hO i j).1).inv₀
      fun q hq => h4hb_c_ne hAt hLb ((h4hb_oop hO i j).1 hq)
  have hp0 : ContinuousOn (fun q : F1PhasePt => q.2 0) (O.OOp i j) :=
    ((continuous_apply 0).comp continuous_snd).continuousOn
  exact h4hb_c2p_cont.comp_continuousOn (hPhi.prodMk (hc.mul hp0))

private lemma recover_phase {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  refine Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by
      fin_cases i
      · rfl
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq]
      · simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ hq])
private theorem legHom {ι κ : Type} {O : IndependentOperatorTuple ι}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} (q : F1PhasePt) {d : ℂ} (hd : d ≠ 0) :
    opCompPhaseMap O h i j (q.1,d • q.2) =
      ((opCompPhaseMap O h i j q).1,d • (opCompPhaseMap O h i j q).2) := by
  simp only [opCompPhaseMap,h4hb_p2c_smul hd,Pi.smul_apply,smul_eq_mul]
  rw [← h4hb_c2p_smul]
  congr 1
  ring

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

private theorem restrictedUnit {U D : Set F1PhasePt} {f : F1ZSym → F1ZSym} {P : F1ZSym}
    (h : h4IsRoundtripUnitOnV1 U f P)
    (o : IsOpen D) (c : f1IsConic D) (s : D ⊆ U) :
    g5IsNormalizedUnitary D P ∧
    ∀ m z, f1ZIsAnalytic m D z → f1ZEqOn D (f z) (g5Ad P m z) :=
  ⟨h4c2c_g5IsNormalizedUnitary_mono o c s
    ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩,h.2.2.2.2.2.2.1 D o c s⟩

private abbrev Op := F1ZSym → F1ZSym
private abbrev Cone := Set F1PhasePt

private structure SymbolPair (X Y : Cone) (f g : Op) : Prop where
  push : ∀ m z, f1ZIsAnalytic m X z → f1ZIsAnalytic m Y (f z)
  pull : ∀ m z, f1ZIsAnalytic m Y z → f1ZIsAnalytic m X (g z)
  respect : ∀ z w, f1ZEqOn X z w → f1ZEqOn Y (f z) (f w)
  left : ∀ m z, f1ZIsAnalytic m X z → f1ZEqOn X (g (f z)) z
  right : ∀ m z, f1ZIsAnalytic m Y z → f1ZEqOn Y (f (g z)) z
  read : ∀ m z w, f1ZIsAnalytic m X z → f1ZEqOn Y (f z) w → f1ZEqOn X (g w) z

private theorem meetPairs {X Y Z : Cone} {f g a b : Op}
    (h : SymbolPair X Y f g) (j : SymbolPair Y Z a b) :
    SymbolPair X Z (a ∘ f) (g ∘ b) := by
  have r (m : ℤ) (z w : F1ZSym) (hz : f1ZIsAnalytic m X z)
      (hw : f1ZEqOn Z (a (f z)) w) : f1ZEqOn X (g (b w)) z :=
    h.read m z (b w) hz (reverseEq (j.read m _ _ (h.push m _ hz) hw))
  exact ⟨fun m z hz => j.push m _ (h.push m z hz),
    fun m z hz => h.pull m _ (j.pull m z hz),
    fun z w e => j.respect _ _ (h.respect z w e),
    fun m z hz => r m z _ hz (fun _ _ _ => rfl),
    fun m z hz => chain (j.respect _ _ (h.right m _ (j.pull m z hz))) (j.right m z hz), r⟩

-- For fixed order the corrected opposite is a left inverse. The second
-- roundtrip supplies a preimage of every test, so the same formula is
-- also a right inverse. Uniqueness at the larger of two orders gives a
-- single inverse on the union of the filtration.
private theorem correctedOpposite (loc : T_f_1_local_model_v1)
    {X Y : Cone} {f g : Op} {a b : F1PhasePt → F1PhasePt} {P Q : F1ZSym}
    (hf : f1IsLocalOpMap X Y f (fun z q => z (a q)))
    (hg : f1IsLocalOpMap Y X g (fun z q => z (b q)))
    (hP : g5IsNormalizedUnitary X P) (hQ : g5IsNormalizedUnitary Y Q)
    (hl : ∀ m z, f1ZIsAnalytic m X z → f1ZEqOn X (g (f z)) (g5Ad P m z))
    (hr : ∀ m z, f1ZIsAnalytic m Y z → f1ZEqOn Y (f (g z)) (g5Ad Q m z)) :
    ∃ F : Op, SymbolPair X Y f F ∧
      ∀ m z, f1ZIsAnalytic m Y z → f1ZEqOn X (F z) (g5Ad (f1ZAdjoint 0 P) m (g z)) := by
  classical
  let R (m : ℤ) (w : F1ZSym) := g5Ad (f1ZAdjoint 0 P) m (g w)
  have alg := loc.2.2.2.2.2.2.2.2.2.2.1
  have adj := alg.2.2.2.2.2.2.2.2.1
  have liftOrder := alg.2.2.1
  have transfer := alg.2.2.2.2.2.2.2.2.2.1
  have pre (m : ℤ) (z w : F1ZSym) (hz : f1ZIsAnalytic m X z)
      (e : f1ZEqOn Y (f z) w) : f1ZEqOn X (R m w) z :=
    chain (edgeCancel_g5Ad_congr loc hz.2.1
      (chain (reverseEq (hg.1 _ _ e)) (hl m z hz)))
      (edgeCancel_g5Ad_inv_cancel loc hz.2.2.1 hP hz)
  have img (m : ℤ) (w : F1ZSym) (hw : f1ZIsAnalytic m Y w) : f1ZIsAnalytic m X (R m w) :=
    edgeCancel_g5Ad_analytic loc (adj X 0 P hP.1) (hg.2.2.2.2.1 m w hw).1
  have right (m : ℤ) (w : F1ZSym) (hw : f1ZIsAnalytic m Y w) :
      f1ZEqOn Y (f (R m w)) w := by
    let y := g5Ad (f1ZAdjoint 0 Q) m w
    have hy : f1ZIsAnalytic m Y y := edgeCancel_g5Ad_analytic loc (adj Y 0 Q hQ.1) hw
    have e := chain (hr m y hy) (edgeCancel_g5Ad_rev_cancel loc hQ hw)
    exact chain (hf.1 _ _ (pre m _ w (hg.2.2.2.2.1 m y hy).1 e)) e
  let F : Op := fun w => if h : ∃ m, f1ZIsAnalytic m Y w then R h.choose w else f1ZZero
  have value (m : ℤ) (w : F1ZSym) (hw : f1ZIsAnalytic m Y w) : f1ZEqOn X (F w) (R m w) := by
    have h : ∃ j, f1ZIsAnalytic j Y w := ⟨m,hw⟩
    dsimp only [F]
    rw [dite_eq_left h]
    exact chain (reverseEq (pre (max h.choose m) _ w
      (liftOrder X _ _ (le_max_left _ m) _ (img _ _ h.choose_spec)) (right _ _ h.choose_spec)))
      (pre (max h.choose m) _ w
        (liftOrder X _ _ (le_max_right h.choose _) _ (img _ _ hw)) (right _ _ hw))
  have read (m : ℤ) (z w : F1ZSym) (hz : f1ZIsAnalytic m X z)
      (e : f1ZEqOn Y (f z) w) : f1ZEqOn X (F w) z :=
    chain (value m w (transfer Y m _ _ (hf.2.2.2.2.1 m z hz).1 e)) (pre m z w hz e)
  exact ⟨F,⟨fun m z hz => (hf.2.2.2.2.1 m z hz).1,
    fun m w hw => transfer X m _ _ (img m w hw) (reverseEq (value m w hw)),
    hf.1,fun m z hz => read m z _ hz (fun _ _ _ => rfl),
    fun m w hw => chain (hf.1 _ _ (value m w hw)) (right m w hw),read⟩,value⟩

-- The two old phase changes cancel on the whole symmetric overlap.
private theorem oldPhase {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j : ι) :
    LeftInvOn (f1ContactSymplect (O.phiY j i) (O.cY j i))
      (f1ContactSymplect (O.phiY i j) (O.cY i j)) (O.OOp i j) := by
  intro q hq
  have hy := (h4hb_oop hO i j).1 hq
  have hs := (h4hb_uop hO i).1 ((hO.1.2.1 i j).2.2 hq)
  have at' := h4hb_at hO
  have lb := h4hb_lb hO
  have he := lb.2.2 i j i _ hy (at'.2.2.2.2.1 i j hy)
  rw [lb.2.1 i _ ((at'.2.1 i j).2 hy)] at he
  have hn : (O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 :=
    mul_ne_zero (inv_ne_zero (right_ne_zero_of_mul_eq_one he)) hs
  unfold f1ContactSymplect
  rw [h4hb_recovers _ hn, at'.2.2.2.2.2.1 i j _ hy,
    eq_inv_of_mul_eq_one_left he, inv_inv]
  change f1ContactToPhase (f1PhaseToContact q)
    (O.cY i j (f1PhaseToContact q) * ((O.cY i j (f1PhaseToContact q))⁻¹ * q.2 0)) = _
  rw [mul_inv_cancel_left₀ (right_ne_zero_of_mul_eq_one he),recover_phase hs]

-- Apply F.8 to a fixed composition of the actual old label changes.
private theorem oldRoundtrip (loc : T_f_1_local_model_v1) (inner : T_f_8_relative_normalized_inner_v1)
    (tool : T_h_4b2a_linear_and_sheaf_mod_v1) {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i j : ι) :
    ∃ P, h4IsRoundtripUnitOnV1 (O.OOp i j) (O.phiOp i j ∘ O.phiOp j i) P := by
  have h := tool.2.2.2.2
  obtain ⟨comp,_,_,_,_,_,mono,_,coords,_⟩ := h
  have hi := hO.1.2.1 i j
  have hj := hO.1.2.1 j i
  have z := comp (O.OOp i j) (O.OOp j i) (O.OOp i j) (O.phiOp j i) (O.phiOp i j) _ _
    hj.1 hj.2.1 (h4hb_symp_contOn hO j i)
    (fun q _ _ hc => h4hb_symp_smul _ _ hc) (h4hb_oop hO i j).2
    (restrict_roundtrip_sheaf_map (hO.2.1 j i) hi.2.2 Subset.rfl)
    (restrict_roundtrip_sheaf_map (hO.2.1 i j) hj.2.2 Subset.rfl)
  exact identity_phase_roundtrip_unit inner loc hi.1 hi.2.1 (hi.2.2.trans (h4hb_uop hO i).1)
    mono (coords _ hi.1 hi.2.1).2.1 (sheaf_map_with_identity_phase z (oldPhase hO i j))

-- The missing phase identity follows from cancellation on the six coordinates.
private theorem chartPair (tool : T_h_4b2a_linear_and_sheaf_mod_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    {S U V D N Y : Cone} {p : E}
    {G H : E → F1PhasePt → F1PhasePt} {A k : E → Op}
    (edge : h912InverseEdgeV1 B S U V D G H A k) (hp : p ∈ B)
    (ho : IsOpen Y) (hc : f1IsConic Y) (hy : Y ⊆ D)
    (hn : IsOpen N) (hcn : f1IsConic N) (hnv : N ⊆ V)
    (h : MapsTo (G p) Y N) (j : MapsTo (H p) N Y) :
    SymbolPair N Y (A p) (k p) ∧ LeftInvOn (G p) (H p) N := by
  have hu := hy.trans edge.innerSub
  have hs := hnv.trans edge.revSub
  have a := edge.fwd.sheaf p hp N Y hn hcn hs ho hc hu h
  have b := edge.rev.sheaf p hp Y N ho hc hu hn hcn hnv j
  have e := edge.cancelSrc p hp N Y N hn hcn hs ho hc hu hn hcn hnv Subset.rfl h j
  have e' := edge.cancelTgt p hp Y N Y ho hc hu hn hcn hnv ho hc hy Subset.rfl j h
  refine ⟨⟨fun m z hz => (a.2.2.2.2.1 m z hz).1,fun m z hz => (b.2.2.2.2.1 m z hz).1,
    a.1,e,e',fun m z w hz hw => chain (reverseEq (b.1 _ _ hw)) (e m z hz)⟩,?_⟩
  intro x hx
  have test (m : ℤ) (z : F1ZSym) (hz : f1ZIsAnalytic m N z) :
      f1Principal m z (G p (H p x)) = f1Principal m z x := by
    have y := a.2.2.2.2.1 m z hz
    have u := b.2.2.2.2.1 m _ y.1
    exact (y.2 _ (j hx)).symm.trans ((u.2 _ hx).symm.trans (e m z hz m x hx))
  obtain ⟨_,_,_,_,_,_,_,_,coords,_⟩ := tool.2.2.2.2
  exact Prod.ext (funext fun i => by
    simpa [f1Principal,f1ZCoordY,f1OfDrop,f1DropQ0] using test 0 _ ((coords N hn hcn).2.1 i))
    (funext fun i => by
      simpa [f1Principal,f1ZCoordP,f1OfDrop,f1DropQ0] using test 1 _ ((coords N hn hcn).2.2 i))

-- Recover an actual unit, its adjoint and its action. Apply the forward
-- chart, where all identities are identities of the given symbols.
private theorem unitRead (loc : T_f_1_local_model_v1) {N T : Cone} {K R : Op}
    {ξ η : F1PhasePt → F1PhasePt}
    (law : f1IsLocalOpMap N T K (fun z q => z (ξ q))) (pair : SymbolPair N T K R)
    (inv : LeftInvOn ξ η N) (back : MapsTo η N T) (U : F1ZSym) (hu : g5IsNormalizedUnitary T U) :
    g5IsNormalizedUnitary N (R U) ∧ f1ZEqOn T (K (R U)) U ∧
    f1ZEqOn N (R (f1ZAdjoint 0 U)) (f1ZAdjoint 0 (R U)) ∧
    ∀ m z, f1ZIsAnalytic m T z → f1ZEqOn N (R (g5Ad U m z)) (g5Ad (R U) m (R z)) := by
  have alg := loc.2.2.2.2.2.2.2.2.2.2.1
  have prod := alg.2.2.2.2.2.2.2.1
  have alg' := loc.2.2.2.2.2.2.2.2.2.2.2
  have pr := alg'.1 T hu.1.2.1
  have a := pair.pull 0 U hu.1
  have b := alg.2.2.2.2.2.2.2.2.1 N 0 _ a
  have e := pair.right 0 U hu.1
  have e' := chain (law.2.2.2.2.2.2 0 _ a) (alg'.2.1 T hu.1.2.1 hu.1.2.2.1 0 _ _ e)
  have cancel {z w : F1ZSym} (hz : f1ZIsAnalytic 0 N z) (hw : f1ZIsAnalytic 0 N w)
      (eq : f1ZEqOn T (f1ZProd 0 0 (K z) (K w)) f1ZOne) :
      f1ZEqOn N (f1ZProd 0 0 z w) f1ZOne := by
    have h := pair.read 0 _ _ (prod N 0 0 z w hz hw) (chain (law.2.2.2.2.2.1 0 0 z w hz hw) eq)
    exact chain (reverseEq h) (pair.read 0 _ _ (alg.2.1 N a.2.1 a.2.2.1) law.2.1)
  refine ⟨⟨a,⟨a.1,?_⟩,cancel b a (chain (pr 0 0 _ _ _ _ e' e) hu.2.2.1),
    cancel a b (chain (pr 0 0 _ _ _ _ e e') hu.2.2.2)⟩,e,pair.read 0 _ _ b e',?_⟩
  · intro q hq
    have h := (law.2.2.2.2.1 0 _ a).2 _ (back hq)
    change f1Principal 0 (K (R U)) (η q) = f1Principal 0 (R U) (ξ (η q)) at h
    rw [inv hq] at h
    exact h.symm.trans ((e 0 _ (back hq)).trans (hu.2.1.2 _ (back hq)))
  · intro m z hz
    have v := pair.pull m z hz
    have ev := pair.right m z hz
    have an : f1ZIsAnalytic m N (f1ZProd 0 m (R U) (R z)) := by
      simpa only [zero_add] using prod N 0 m _ _ a v
    have ev' := chain (law.2.2.2.2.2.1 0 m _ _ a v) (pr 0 m _ _ _ _ e ev)
    exact pair.read m _ _ (edgeCancel_g5Ad_analytic loc a v)
      (chain (law.2.2.2.2.2.1 m 0 _ _ an b) (pr m 0 _ _ _ _ ev' e'))

private theorem assocRead (loc : T_f_1_local_model_v1) {N T : Cone} {K R : Op}
    (pair : SymbolPair N T K R) {C U word : F1ZSym} (hC : f1ZIsAnalytic 0 N C)
    (hU : g5IsNormalizedUnitary T U) (e : f1ZEqOn T word (f1ZProd 0 0 (K C) U)) :
    f1ZEqOn N (R (f1ZProd 0 0 word (f1ZAdjoint 0 U))) C := by
  have alg := loc.2.2.2.2.2.2.2.2.2.2.1
  have mul := loc.2.2.2.2.2.2.2.2.2.2.2
  have c := pair.push 0 _ hC
  have a := alg.2.2.2.2.2.2.2.2.1 T 0 _ hU.1
  have pr := mul.1 T hU.1.2.1 0 0
  have tr := mul.2.2.1 T 0 0 0 _ _ _ c hU.1 a
  exact pair.read 0 C _ hC (reverseEq (chain (pr _ _ _ _ e (fun _ _ _ => rfl))
    (chain tr (chain (pr _ _ _ _ (fun _ _ _ => rfl) hU.2.2.2) (mul.2.2.2.2.1 T 0 _ c)))))

private def Pointed (X : Cone) (x : ℂ → F1PhasePt) : Prop :=
  IsOpen X ∧ f1IsConic X ∧ ∀ t : ℂ, t ≠ 0 → x t ∈ X

private theorem both {X Y : Cone} {x : ℂ → F1PhasePt}
    (a : Pointed X x) (b : Pointed Y x) : Pointed (X ∩ Y) x :=
  ⟨a.1.inter b.1,fun q h t ht => ⟨a.2.1 q h.1 t ht,b.2.1 q h.2 t ht⟩,
    fun t ht => ⟨a.2.2 t ht,b.2.2 t ht⟩⟩

private theorem cut {X Y : Cone} {x : ℂ → F1PhasePt}
    {f : F1PhasePt → F1PhasePt}
    (a : Pointed X x) (o : IsOpen Y) (c : f1IsConic Y) (cont : ContinuousOn f X)
    (hom : ∀ q ∈ X, ∀ t : ℂ, t ≠ 0 → f (q.1,t • q.2) = ((f q).1,t • (f q).2))
    (rays : ∀ t : ℂ, t ≠ 0 → f (x t) ∈ Y) : Pointed (X ∩ f ⁻¹' Y) x := by
  refine ⟨cont.isOpen_inter_preimage a.1 o,?_,fun t ht => ⟨a.2.2 t ht,rays t ht⟩⟩
  intro q h t ht
  refine ⟨a.2.1 q h.1 t ht,?_⟩
  change f (q.1,t • q.2) ∈ Y
  rw [hom q h.1 t ht]
  exact c _ h.2 t ht

-- Pull the requested tests through all three coordinate changes. Every
-- cut contains the entire corresponding punctured ray. The two supplied
-- physical cones only need to agree on the new smaller pair.
private theorem matchCones {E ι κ δ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Λ : ℂ} {O : IndependentOperatorTuple ι} {J : IndependentOperatorTuple κ}
    {I : IndependentOperatorTuple δ} {r : κ → ι}
    {c : OpPhysicalComparison κ δ} {d : OpPhysicalComparison δ κ}
    {W : κ → Set P9Pt} {Z : δ → Set P9Pt}
    {i : ι} {a : κ} {b : δ} {u v w : ℂ × ℂ}
    {B : Set E} {S U V D : Cone} {p : E}
    {G H : E → F1PhasePt → F1PhasePt} {A k : E → Op}
    (hO : IsIndependentOperatorObjectV2 Λ O)
    (label : h912ActualLabelV1 O J r i a u v)
    (phase : h912ActualPhasePairV1 J I c d W Z a b v w)
    (edge : h912InverseEdgeV1 B S U V D G H A k) (hp : p ∈ B)
    {Y₁ N₁ M₁ T₁ N₀ T₀ : Cone} :
    let l := r a
    let θ := f1ContactSymplect (O.phiY l i) (O.cY l i)
    let θ' := f1ContactSymplect (O.phiY i l) (O.cY i l)
    let Φ := opCompPhaseMap J c.affHom a b
    let Ψ := opCompPhaseMap I d.affHom b a
    let y := f1ContactToPhase (h912LegCoordV1 O i u)
    let m := f1ContactToPhase (h912LegCoordV1 J a v)
    let t := f1ContactToPhase (h912LegCoordV1 I b w)
    Pointed Y₁ y → Pointed N₁ (G p ∘ y) → Pointed M₁ m → Pointed T₁ t →
    Pointed N₀ (G p ∘ y) → Pointed T₀ t →
    Y₁ ⊆ D → Y₁ ⊆ O.OOp i l → N₁ ⊆ V → MapsTo (G p) Y₁ N₁ → M₁ ⊆ O.OOp l i →
    ∃ Y N M T : Cone, Pointed Y y ∧ Pointed N (G p ∘ y) ∧ Pointed M m ∧ Pointed T t ∧
      Y ⊆ Y₁ ∧ N ⊆ N₁ ∧ M ⊆ M₁ ∧ T ⊆ T₁ ∧ N ⊆ N₀ ∧ T ⊆ T₀ ∧
      MapsTo (G p) Y N ∧ MapsTo (H p) N Y ∧ MapsTo θ M Y ∧ MapsTo θ' Y M ∧
      MapsTo Φ T M ∧ MapsTo Ψ M T := by
  intro l θ θ' Φ Ψ y m t hy hn hm ht hn₀ ht₀ yd yo nv yn mo
  let x := h912LegCoordV1 O i u
  let z := h912LegCoordV1 J a v
  let e := c.affHom.unit a b z
  obtain ⟨_,_,ne,_,_,L,R,lo,lc,_,_,ro,rc,_,_,bc,fc,_,_,bi,fi,rr⟩ := phase
  have en : e ≠ 0 := ne
  have hr (s : ℂ) (hs : s ≠ 0) : t s ∈ R ∧ Φ (t s) = m (e * s) := by
    have h := rr (e * s) (mul_ne_zero en hs)
    change m (e * s) ∈ L ∧ t (e⁻¹ * (e * s)) ∈ R ∧
      Φ (t (e⁻¹ * (e * s))) = m (e * s) ∧ _ at h
    rw [inv_mul_cancel_left₀ en] at h
    exact ⟨h.2.1,h.2.2.1⟩
  obtain ⟨_,_,_,_,yx,xy,_,_,_,_,_,ar⟩ := label
  have cm : O.cY l i z ≠ 0 := h4hb_c_ne (h4hb_at hO) (h4hb_lb hO) xy.1
  have cy : O.cY i l x ≠ 0 := h4hb_c_ne (h4hb_at hO) (h4hb_lb hO) yx.1
  let Y₂ := Y₁ ∩ G p ⁻¹' N₀
  have y₂ : Pointed Y₂ y := cut hy hn₀.1 hn₀.2.1
    (edge.fwd.cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ h => ⟨hp,edge.innerSub (yd h)⟩))
    (fun q h => edge.fwd.homog p hp q (edge.innerSub (yd h))) hn₀.2.2
  let M₂ := (M₁ ∩ L) ∩ θ ⁻¹' Y₂
  have m₂ : Pointed M₂ m := by
    refine cut (both hm ⟨lo,lc,fun s hs => (rr s hs).1⟩) y₂.1 y₂.2.1
      ((h4hb_symp_contOn hO l i).mono (fun _ h => mo h.1))
      (fun _ _ _ h => h4hb_symp_smul _ _ h) ?_
    intro s hs
    have h : θ (m s) = y ((O.cY l i z)⁻¹ * s) := (ar s hs).2.2.2.2.2.2.1
    rw [h]
    exact y₂.2.2 _ (mul_ne_zero (inv_ne_zero cm) hs)
  let T₂ := (T₁ ∩ R) ∩ T₀
  have t₂ : Pointed T₂ t := both (both ht ⟨ro,rc,fun s hs => (hr s hs).1⟩) ht₀
  let M := M₂ ∩ Ψ ⁻¹' T₂
  let T := T₂ ∩ Φ ⁻¹' M₂
  have mm : Pointed M m := by
    refine cut m₂ t₂.1 t₂.2.1 (bc.mono (fun _ h => h.1.2)) (fun q _ _ h => legHom q h) ?_
    intro s hs
    have h : Ψ (m s) = t (e⁻¹ * s) := (rr s hs).2.2.2
    rw [h]
    exact t₂.2.2 _ (mul_ne_zero (inv_ne_zero en) hs)
  have tt : Pointed T t := by
    refine cut t₂ m₂.1 m₂.2.1 (fc.mono (fun _ h => h.1.2)) (fun q _ _ h => legHom q h) ?_
    intro s hs
    rw [(hr s hs).2]
    exact m₂.2.2 _ (mul_ne_zero en hs)
  let Y := Y₂ ∩ θ' ⁻¹' M
  have yy : Pointed Y y := by
    refine cut y₂ mm.1 mm.2.1 ((h4hb_symp_contOn hO i l).mono (fun _ h => yo h.1))
      (fun _ _ _ h => h4hb_symp_smul _ _ h) ?_
    intro s hs
    have h : θ' (y s) = m ((O.cY i l x)⁻¹ * s) := (ar s hs).2.2.2.2.2.2.2
    rw [h]
    exact mm.2.2 _ (mul_ne_zero (inv_ne_zero cy) hs)
  let N := (N₁ ∩ N₀) ∩ H p ⁻¹' Y
  have left (q : F1PhasePt) (hq : q ∈ Y₁) := edge.left p hp q (edge.innerSub (yd hq))
  have nn : Pointed N (G p ∘ y) := by
    refine cut (both hn hn₀) yy.1 yy.2.1
      (edge.rev.cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ h => ⟨hp,nv h.1⟩))
      (fun q h => edge.rev.homog p hp q (nv h.1)) ?_
    intro s hs
    rw [Function.comp_apply,left _ (hy.2.2 s hs)]
    exact yy.2.2 s hs
  refine ⟨Y,N,M,T,yy,nn,mm,tt,fun _ h => h.1.1,fun _ h => h.1.1,fun _ h => h.1.1.1,
    fun _ h => h.1.1.1,fun _ h => h.1.2,fun _ h => h.1.2,?_,fun _ h => h.2,?_,
    fun _ h => h.2,?_,?_⟩
  · intro q h
    exact ⟨⟨yn h.1.1,h.1.2⟩,show H p (G p q) ∈ Y by rw [left q h.1.1]; exact h⟩
  · intro q h
    have eq : θ' (θ q) = q := oldPhase hO l i (mo h.1.1.1)
    exact ⟨h.1.2,show θ' (θ q) ∈ M by rw [eq]; exact h⟩
  · intro q h
    have eq : Ψ (Φ q) = q := fi q h.1.1.2
    exact ⟨h.2,show Ψ (Φ q) ∈ T₂ by rw [eq]; exact h.1⟩
  · intro q h
    have eq : Φ (Ψ q) = q := bi q h.1.1.2
    exact ⟨h.2,show Φ (Ψ q) ∈ M₂ by rw [eq]; exact h.1⟩

/-- Select the domains first. Construct both inverses on just those
domains and recover the actual transition and unit using the same map. -/
theorem S_9_12_symbol_germ_v1_v1 (loc : T_f_1_local_model_v1)
    (inner : T_f_8_relative_normalized_inner_v1) (tool : T_h_4b2a_linear_and_sheaf_mod_v1) :
    T_9_12_symbol_germ_v1 := by
  intro E ι κ δ α β _ _ _ _ Λ O J I r c d rs rt Cs Ct W Z i a b u v w B S U V D p
    G H A k n R₁ R₂ cR cS UR US a₀ b₀ P Q l θ θ' Φ Ψ Source Target φ f g KOp ξ η
    hO label phase forward hP hQ edge hp reading N₀ T₀ n₀o n₀c t₀o t₀c ray
  obtain ⟨Y₁,N₁,M₁,T₁,_,_,_,_,rays,yd,yo,no,nc,nv,yn,_,mo,_,to',mp,tq,_,_,_,fi,bi,
    _,_,_,_,_,_,_,_,_,yi,ml,ma,tb,_,_,_,_,_,_,_,_,_,_,_,_,_,full,rev,_⟩ :=
    reading univ univ_mem univ univ_mem univ univ_mem
  obtain ⟨Y,N,M,T,yy,nn,mm,tt,sy,sn,sm,st,nn₀,tt₀,gn,hy,ty,ym,tm,mt⟩ :=
    matchCones hO label phase edge hp (Y₁ := Y₁) (N₁ := N₁) (M₁ := M₁) (T₁ := T₁)
      (N₀ := N₀) (T₀ := T₀)
      ⟨yi.1,yi.2.1,fun t h => (rays t h).1⟩ ⟨no,nc,fun t h => (rays t h).2.1⟩
      ⟨ma.1,ma.2.1,fun t h => (rays t h).2.2.1⟩ ⟨tb.1,tb.2.1,fun t h => (rays t h).2.2.2⟩
      ⟨n₀o,n₀c,fun t h => (ray t h).1⟩ ⟨t₀o,t₀c,fun t h => (ray t h).2⟩ yd yo nv yn mo
  have yD := sy.trans yd
  have yO := sy.trans yo
  have mO := sm.trans mo
  have nV := sn.trans nv
  have nx : MapsTo ξ T N := gn.comp (ty.comp tm)
  have nt : MapsTo η N T := mt.comp (ym.comp hy)
  obtain ⟨ca,inv⟩ := chartPair tool edge hp yy.1 yy.2.1 yD nn.1 nn.2.1 nV gn hy
  have ix : LeftInvOn η ξ T := by
    intro z hz
    have h : θ' (θ (Φ z)) = Φ z := oldPhase hO l i (mO (tm hz))
    have e := edge.left p hp _ (edge.innerSub (yD (ty (tm hz))))
    change Ψ (θ' (H p (G p (θ (Φ z))))) = z
    rw [e,h]
    exact bi (st hz)
  have iy : LeftInvOn ξ η N := by
    intro z hz
    have h : θ (θ' (H p z)) = H p z := oldPhase hO i l (yO (hy hz))
    have e : Φ (Ψ (θ' (H p z))) = θ' (H p z) := fi (sm (ym (hy hz)))
    change G p (θ (Φ (Ψ (θ' (H p z))))) = z
    rw [e,h]
    exact inv hz
  have ks : f1IsSheafLocalOpMap N T KOp ξ := restrict_roundtrip_sheaf_map full sn st
  have km := ks N T nn.1 nn.2.1 Subset.rfl tt.1 tt.2.1 Subset.rfl nx
  have fo := forward M T mm.1 mm.2.1 (sm.trans ma.2.2.1) tt.1 tt.2.1 (st.trans to') tm
  have go := rev T M tt.1 tt.2.1 st mm.1 mm.2.1 sm mt
  obtain ⟨sp,ep⟩ := restrictedUnit hP mm.1 mm.2.1 (sm.trans mp)
  obtain ⟨sq,eq⟩ := restrictedUnit hQ tt.1 tt.2.1 (st.trans tq)
  obtain ⟨F,cf,val⟩ := correctedOpposite loc fo go sp sq ep eq
  have old := hO.2.1 l i Y M yy.1 yy.2.1 (sy.trans yi.2.2.1) mm.1 mm.2.1 mO ty
  have back := hO.2.1 i l M Y mm.1 mm.2.1 (sm.trans ml.2.2.1) yy.1 yy.2.1 yO ym
  obtain ⟨_,pa⟩ := oldRoundtrip loc inner tool hO i l
  obtain ⟨_,pb⟩ := oldRoundtrip loc inner tool hO l i
  obtain ⟨ua,ea⟩ := restrictedUnit pa yy.1 yy.2.1 yO
  obtain ⟨ub,eb⟩ := restrictedUnit pb mm.1 mm.2.1 mO
  obtain ⟨L,cl,_⟩ := correctedOpposite loc old back ua ub ea eb
  let R := k p ∘ L ∘ F
  have h : SymbolPair N T KOp R := meetPairs ca (meetPairs cl cf)
  have read (m : ℤ) (z w' : F1ZSym) (hz : f1ZIsAnalytic m N z) (e : f1ZEqOn T (KOp z) w') :
      f1ZIsAnalytic m T w' ∧ f1ZEqOn N (R w') z :=
    ⟨loc.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1 T m _ _ (h.push m z hz) e,
      h.read m z w' hz e⟩
  refine ⟨Y,N,M,T,L,F,⟨yy.1,yy.2.1,yD,yO,nn.1,nn.2.1,nV,nn₀,mm.1,mm.2.1,mO,
    sm.trans mp,tt.1,tt.2.1,tt₀,st.trans tq⟩,
    fun t ht => ⟨yy.2.2 t ht,nn.2.2 t ht,mm.2.2 t ht,tt.2.2 t ht⟩,
    ⟨gn,hy,ty,ym,tm,mt,nx,nt,ix,iy,ks⟩,?_,?_,?_,?_,?_,unitRead loc km h iy nt,?_⟩
  · intro m z hz
    have e := cf.respect _ _ (cl.respect _ _ (ca.right m z hz))
    exact ⟨cl.push m z hz,cl.left m z hz,ca.pull m z hz,e,h.read m _ _ (ca.pull m z hz) e⟩
  · intro m z hz
    exact ⟨cl.pull m z hz,cl.right m z hz,cf.push m z hz,cf.left m z hz⟩
  · intro m z hz
    exact ⟨cf.pull m z hz,val m z hz,cf.right m z hz,h.pull m z hz,h.right m z hz⟩
  · intro m z hz
    exact ⟨h.push m z hz,h.left m z hz,fun w' e => read m z w' hz e⟩
  · intro m z w' hz e
    exact read m z w' (h4c2c_f1ZIsAnalytic_mono nn.1 nn.2.1 nn₀ hz) (h4c2c_f1ZEqOn_mono tt₀ e)
  · intro C U₁ word hC hU e
    exact assocRead loc h (h4c2c_f1ZIsAnalytic_mono nn.1 nn.2.1 nn₀ hC)
      (h4c2c_g5IsNormalizedUnitary_mono tt.1 tt.2.1 tt₀ hU) (h4c2c_f1ZEqOn_mono tt₀ e)

end ProjectiveTwistorEinsteinGerms.Cards
end
