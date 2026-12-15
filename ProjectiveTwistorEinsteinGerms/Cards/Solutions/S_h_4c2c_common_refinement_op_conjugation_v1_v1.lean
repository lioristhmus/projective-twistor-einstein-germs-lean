module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_op_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_cover_and_anchor_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_op_composition_and_mixed_conjugation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_and_finite_descent_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix Classical

/-! ### 1. Verified Atlas, Symplectization, Symbol-Algebra, and Module Helpers -/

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

private lemma h4hb_in_same_coord {ι : Type} {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : AtlasSame O phi p (j, atlasCoord phi p j) :=
  ⟨h, rfl⟩

private lemma h4hb_in_mem {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {j : ι} (h : AtlasInChart O p j) : p.2 ∈ U p.1 ∧ atlasCoord phi p j ∈ U j :=
  ⟨(hAt.2.1 p.1 j).2 h, (hAt.2.1 j p.1).2 (hAt.2.2.2.2.1 p.1 j h)⟩

private lemma h4hb_same_refl {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} (hp : p.2 ∈ U p.1) : AtlasSame O phi p p :=
  ⟨by rw [(hAt.2.2.1 p.1).1]; exact hp, (hAt.2.2.1 p.1).2 p.2 hp⟩

private lemma h4hb_same_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
   by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma h4hb_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) : AtlasSame O phi p r :=
  let h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma h4hb_mapsTo_congr {ι κ : Type}
    {U1 : ι → Set P9Pt} {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt1 : IsHoloAtlas 5 U1 O1 phi1) (hAt2 : IsHoloAtlas 5 U2 O2 phi2)
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt} {p p' : ι × P9Pt} {q q' : κ × P9Pt}
    (hp : AtlasSame O1 phi1 p p') (hq : AtlasSame O2 phi2 q q')
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasMapsTo O1 phi1 O2 phi2 V f p' q' :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h
  ⟨p0, h4hb_same_trans hAt1 (h4hb_same_symm hAt1 hp) hpp0, hp0V, h4hb_same_trans hAt2 hfp0q hq⟩

private lemma h4hb_mapsTo_eval {ι κ : Type}
    {O1 : ι → ι → Set P9Pt} {phi1 : ι → ι → P9Pt → P9Pt}
    {U2 : κ → Set P9Pt} {O2 : κ → κ → Set P9Pt} {phi2 : κ → κ → P9Pt → P9Pt}
    (hAt2 : IsHoloAtlas 5 U2 O2 phi2) {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hResp : ∀ p q : ι × P9Pt, p.2 ∈ V p.1 → q.2 ∈ V q.1 →
      AtlasSame O1 phi1 p q → AtlasSame O2 phi2 (f p) (f q))
    {p : ι × P9Pt} {q : κ × P9Pt} (hpV : p.2 ∈ V p.1)
    (h : AtlasMapsTo O1 phi1 O2 phi2 V f p q) : AtlasSame O2 phi2 (f p) q :=
  let ⟨p0, hpp0, hp0V, hfp0q⟩ := h; h4hb_same_trans hAt2 (hResp p p0 hpV hp0V hpp0) hfp0q

private lemma h4hb_c_ne {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} {c : ι → ι → P9Pt → ℂ}
    (hAt : IsHoloAtlas 5 U O phi) (hLB : IsHoloLineBundle U O phi c)
    {i j : ι} {y : P9Pt} (hy : y ∈ O i j) : c i j y ≠ 0 := by
  have h1 := hLB.2.2 i j i y hy (hAt.2.2.2.2.1 i j hy)
  rw [hLB.2.1 i y ((hAt.2.1 i j).2 hy)] at h1; exact right_ne_zero_of_mul_eq_one h1

private lemma h4hb_open_atlasIn {ι κ : Type}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hVo : ∀ i, IsOpen (V i))
    (hMap : IsAtlasMapOn O phi O' phi' V f) (i : ι) (j : κ) :
    IsOpen {y ∈ V i | AtlasInChart O' (f (i, y)) j} := by
  refine isOpen_iff_mem_nhds.mpr fun y ⟨hyV, hyJ⟩ => ?_
  rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
  have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
    (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEvIn.self_of_nhds))
      (h4hb_in_same_coord hyJ)).1
  filter_upwards [(hVo i).mem_nhds hyV, hEvIn,
    hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk)] with z hzV hzK hzKJ
  exact ⟨hzV, (h4hb_same_trans hAt' (h4hb_in_same_coord hzK) (h4hb_in_same_coord hzKJ)).1⟩

private lemma h4hb_diff_atlasCoord {ι κ : Type}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt}
    {U' : κ → Set P9Pt} {O' : κ → κ → Set P9Pt} {phi' : κ → κ → P9Pt → P9Pt}
    {V : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hAt' : IsHoloAtlas 5 U' O' phi') (hMap : IsAtlasMapOn O phi O' phi' V f)
    {i : ι} {j : κ} {y : P9Pt} (hyV : y ∈ V i) (hyJ : AtlasInChart O' (f (i, y)) j) :
    DifferentiableAt ℂ (fun y' => atlasCoord phi' (f (i, y')) j) y := by
  rcases hMap.2 (i, y) hyV with ⟨k, hEvIn, hDiff⟩
  have hjk : atlasCoord phi' (f (i, y)) k ∈ O' k j :=
    (h4hb_same_trans hAt' (h4hb_same_symm hAt' (h4hb_in_same_coord hEvIn.self_of_nhds))
      (h4hb_in_same_coord hyJ)).1
  have hDphi : DifferentiableAt ℂ (phi' k j) (atlasCoord phi' (f (i, y)) k) :=
    (hAt'.2.2.2.1 k j _ hjk).differentiableAt ((hAt'.2.1 k j).1.mem_nhds hjk)
  refine (hDphi.comp y hDiff).congr_of_eventuallyEq ?_
  filter_upwards [hEvIn, hDiff.continuousAt.preimage_mem_nhds ((hAt'.2.1 k j).1.mem_nhds hjk)] with z hzK hzKJ
  exact (h4hb_same_trans hAt' (h4hb_in_same_coord hzK) (h4hb_in_same_coord hzKJ)).2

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

private lemma h4hb_symp_p2c {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {q : F1PhasePt}
    (hc : c (f1PhaseToContact q) ≠ 0) (hq : q.2 0 ≠ 0) :
    f1PhaseToContact (f1ContactSymplect Φ c q) = Φ (f1PhaseToContact q) := by
  simpa [f1ContactSymplect] using h4hb_recovers (Φ (f1PhaseToContact q)) (mul_ne_zero (inv_ne_zero hc) hq)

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

private lemma h4hb_zAn_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hVo, hVc,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hSub)⟩

private lemma h4hb_zAn_empty (m : ℤ) (P : F1ZSym) : f1ZIsAnalytic m ∅ P :=
  ⟨fun _ _ _ h => h.elim, isOpen_empty, fun _ h => h.elim,
   fun _ => ⟨fun _ h => h.elim, fun _ h => h.elim⟩,
   fun _ _ hK => ⟨0, 1, le_rfl, zero_lt_one, fun _ _ h => (hK h).elim⟩⟩

private lemma h4hb_zToDrop_ofDrop (m : ℤ) (D : F1DropSym) :
    f1ToDrop m (f1OfDrop m D) = D := by
  funext r y p; simp [f1ToDrop, f1OfDrop]

private lemma h4hb_zInFilt_ofDrop (m : ℤ) (U : Set F1PhasePt) (D : F1DropSym) :
    f1InFiltration m U (f1OfDrop m D) :=
  fun d hd q _ => by simp [f1OfDrop, not_le.mpr hd]

private lemma h4hb_zEq_ofDrop {m : ℤ} {U : Set F1PhasePt} {D1 D2 : F1DropSym}
    (h : ∀ k, ∀ q ∈ U, D1 k q.1 q.2 = D2 k q.1 q.2) :
    f1ZEqOn U (f1OfDrop m D1) (f1OfDrop m D2) := by
  intro d q hq; simp only [f1OfDrop]; split_ifs
  · exact h _ q hq
  · rfl

private lemma h4hb_zOne_an {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
    f1ZIsAnalytic 0 U f1ZOne := by
  refine ⟨h4hb_zInFilt_ofDrop 0 U f1DropOne, hUo, hUc, fun r => ?_, fun K _ _ => ⟨1, 1, zero_le_one, zero_lt_one, fun r q _ => ?_⟩⟩
  · by_cases hr : r = 0
    · subst hr
      have hEq : f1Piece (f1ToDrop 0 f1ZOne) 0 = fun _ => (1 : ℂ) := by
        funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
      refine ⟨by rw [hEq]; exact analyticOnNhd_const,
        fun q _ c _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]⟩
    · have hEq : f1Piece (f1ToDrop 0 f1ZOne) r = fun _ => (0 : ℂ) := by
        funext q; simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
      refine ⟨by rw [hEq]; exact analyticOnNhd_const,
        fun q _ c _ => by simp [f1Piece, f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]⟩
  · by_cases hr : r = 0
    · subst hr; simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne]
    · have h0 : f1ToDrop 0 f1ZOne r q.1 q.2 = 0 := by simp [f1ToDrop, f1ZOne, f1OfDrop, f1DropOne, hr]
      rw [h0, norm_zero]; positivity

private lemma h4hb_unit_mono {U V : Set F1PhasePt} {T : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hSub : V ⊆ U) (hT : g5IsNormalizedUnitary U T) :
    g5IsNormalizedUnitary V T :=
  ⟨h4hb_zAn_mono hVo hVc hSub hT.1,
   ⟨fun d hd q hq => hT.2.1.1 d hd q (hSub hq), fun q hq => hT.2.1.2 q (hSub hq)⟩,
   fun d q hq => hT.2.2.1 d q (hSub hq),
   fun d q hq => hT.2.2.2 d q (hSub hq)⟩

private lemma h4hb_sheaf_mono {A A' B B' : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ : F1PhasePt → F1PhasePt}
    (hA : A' ⊆ A) (hB : B' ⊆ B) (h : f1IsSheafLocalOpMap A B φ Φ) :
    f1IsSheafLocalOpMap A' B' φ Φ :=
  fun V1 V2 h1 h2 h3 h4 h5 h6 h7 => h V1 V2 h1 h2 (h3.trans hA) h4 h5 (h6.trans hB) h7

private lemma h4hb_sheaf_congr {A B : Set F1PhasePt}
    {φ : F1ZSym → F1ZSym} {Φ Φ' : F1PhasePt → F1PhasePt}
    (hEq : ∀ q ∈ B, Φ' q = Φ q) (h : f1IsSheafLocalOpMap A B φ Φ) :
    f1IsSheafLocalOpMap A B φ Φ' := by
  intro V1 V2 h1 h2 h3 h4 h5 h6 h7
  have hMap : Set.MapsTo Φ V2 V1 := fun q hq => by rw [← hEq q (h6 hq)]; exact h7 hq
  have hl := h V1 V2 h1 h2 h3 h4 h5 h6 hMap
  exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1,
    fun m P hP => ⟨(hl.2.2.2.2.1 m P hP).1, fun q hq => by
      change f1Principal m (φ P) q = f1Principal m P (Φ' q)
      rw [hEq q (h6 hq)]; exact (hl.2.2.2.2.1 m P hP).2 q hq⟩,
    hl.2.2.2.2.2.1, hl.2.2.2.2.2.2⟩

private lemma h4hb_sheaf_comp {Us Um Ut : Set F1PhasePt}
    {Φa Φb : F1PhasePt → F1PhasePt} {ka kb : F1ZSym → F1ZSym}
    (hUmo : IsOpen Um) (hUmc : f1IsConic Um)
    (hMb : Set.MapsTo Φb Ut Um) (hCa : ContinuousOn Φa Um)
    (hSa : ∀ q ∈ Um, ∀ c : ℂ, c ≠ 0 → Φa (q.1, c • q.2) = ((Φa q).1, c • (Φa q).2))
    (hka : f1IsSheafLocalOpMap Us Um ka Φa) (hkb : f1IsSheafLocalOpMap Um Ut kb Φb) :
    f1IsSheafLocalOpMap Us Ut (kb ∘ ka) (Φa ∘ Φb) := by
  intro Vs Vt hVso hVsc hVsS hVto hVtc hVtS hM
  let Vm : Set F1PhasePt := {q ∈ Um | Φa q ∈ Vs}
  have hVmo : IsOpen Vm := hCa.isOpen_inter_preimage hUmo hVso
  have hVmc : f1IsConic Vm := fun q hq c hc =>
    ⟨hUmc q hq.1 c hc, by show Φa (q.1, c • q.2) ∈ Vs; rw [hSa q hq.1 c hc]; exact hVsc _ hq.2 c hc⟩
  have hMa : Set.MapsTo Φa Vm Vs := fun _ hq => hq.2
  have hMb' : Set.MapsTo Φb Vt Vm := fun q hq => ⟨hMb (hVtS hq), hM hq⟩
  have la := hka Vs Vm hVso hVsc hVsS hVmo hVmc (fun _ h => h.1) hMa
  have lb := hkb Vm Vt hVmo hVmc (fun _ h => h.1) hVto hVtc hVtS hMb'
  refine ⟨fun P Q hPQ => lb.1 _ _ (la.1 P Q hPQ),
    fun d q hq => by simp only [Function.comp_apply]; rw [lb.1 _ _ la.2.1 d q hq, lb.2.1 d q hq],
    fun P Q d q hq => by simp only [Function.comp_apply]; rw [lb.1 _ _ (la.2.2.1 P Q) d q hq, lb.2.2.1 _ _ d q hq],
    fun c P d q hq => by simp only [Function.comp_apply]; rw [lb.1 _ _ (la.2.2.2.1 c P) d q hq, lb.2.2.2.1 _ _ d q hq],
    fun m P hP => let ha := la.2.2.2.2.1 m P hP; let hb := lb.2.2.2.2.1 m (ka P) ha.1
      ⟨hb.1, fun q hq => by
        change f1Principal m (kb (ka P)) q = f1Principal m P (Φa (Φb q))
        rw [hb.2 q hq]; exact ha.2 (Φb q) (hMb' hq)⟩,
    fun m n P Q hP hQ d q hq => by
      simp only [Function.comp_apply]
      rw [lb.1 _ _ (la.2.2.2.2.2.1 m n P Q hP hQ) d q hq,
        lb.2.2.2.2.2.1 m n _ _ (la.2.2.2.2.1 m P hP).1 (la.2.2.2.2.1 n Q hQ).1 d q hq],
    fun m P hP d q hq => by
      simp only [Function.comp_apply]
      rw [lb.1 _ _ (la.2.2.2.2.2.2 m P hP) d q hq,
        lb.2.2.2.2.2.2 m _ (la.2.2.2.2.1 m P hP).1 d q hq]⟩

private lemma h4hb_iter_congr {V : Set F1PhasePt} (D : (F1PhasePt → ℂ) → (F1PhasePt → ℂ))
    (hD : ∀ {f g : F1PhasePt → ℂ}, Set.EqOn f g V → Set.EqOn (D f) (D g) V)
    (n : ℕ) {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g V) :
    Set.EqOn (D^[n] f) (D^[n] g) V := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih => intro q hq; simp only [Function.iterate_succ_apply]; exact ih (hD hfg) hq

private lemma h4hb_zProd_congr {V : Set F1PhasePt} (hVo : IsOpen V) (m n : ℤ)
    {P1 P2 Q1 Q2 : F1ZSym} (hP : f1ZEqOn V P1 P2) (hQ : f1ZEqOn V Q1 Q2) :
    f1ZEqOn V (f1ZProd m n P1 Q1) (f1ZProd m n P2 Q2) := by
  have hDP : ∀ (i : Fin 3) {f g : F1PhasePt → ℂ}, Set.EqOn f g V → Set.EqOn (f1DP i f) (f1DP i g) V :=
    fun i _ _ hfg q hq => congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (0, Pi.single i 1))
      (Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hVo.mem_nhds hq) hfg))
  have hDY : ∀ (i : Fin 3) {f g : F1PhasePt → ℂ}, Set.EqOn f g V → Set.EqOn (f1DY i f) (f1DY i g) V :=
    fun i _ _ hfg q hq => congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L (Pi.single i 1, 0))
      (Filter.EventuallyEq.fderiv_eq (Filter.mem_of_superset (hVo.mem_nhds hq) hfg))
  intro d q hq; simp only [f1ZProd, f1OfDrop]; split_ifs with hd
  · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    have hP' : Set.EqOn (f1Piece (f1ToDrop m P1) r) (f1Piece (f1ToDrop m P2) r) V := fun z hz => hP (m - r) z hz
    have hQ' : Set.EqOn (f1Piece (f1ToDrop n Q1) s) (f1Piece (f1ToDrop n Q2) s) V := fun z hz => hQ (n - s) z hz
    simp only [f1IterP, f1IterY]
    rw [h4hb_iter_congr (f1DP 2) (hDP 2) _ (h4hb_iter_congr (f1DP 1) (hDP 1) _ (h4hb_iter_congr (f1DP 0) (hDP 0) _ hP')) hq,
        h4hb_iter_congr (f1DY 2) (hDY 2) _ (h4hb_iter_congr (f1DY 1) (hDY 1) _ (h4hb_iter_congr (f1DY 0) (hDY 0) _ hQ')) hq]
  · rfl

private lemma h4hb_zProd_principal (m n : ℤ) (P Q : F1ZSym) (q : F1PhasePt) :
    f1Principal (m + n) (f1ZProd m n P Q) q = f1Principal m P q * f1Principal n Q q := by
  simp [f1Principal, f1ZProd, f1OfDrop, f1DropProd, f1MultiSum, f1MultiFact, f1IterP, f1IterY, f1Piece, f1ToDrop]

private lemma h4hb_zProd_an (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZIsAnalytic (m + n) U (f1ZProd m n P Q) :=
  ⟨h4hb_zInFilt_ofDrop (m + n) U _, by
    rw [f1ZProd, h4hb_zToDrop_ofDrop]
    exact (hF1.1 U m n 0 (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop 0 f1ZOne)
      hP.2 hQ.2 (h4hb_zOne_an hP.2.1 hP.2.2.1).2).2.2.2⟩

private lemma h4hb_zAdj_an (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZAdjoint m P) :=
  ⟨h4hb_zInFilt_ofDrop m U _, by
    rw [f1ZAdjoint, h4hb_zToDrop_ofDrop]
    exact (hF1.2.2.1 U m 0 (f1ToDrop m P) (f1ToDrop 0 f1ZOne) hP.2 (h4hb_zOne_an hP.2.1 hP.2.2.1).2).1⟩

private lemma h4hb_zProd_assoc (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n l : ℤ} {P Q R : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) (hR : f1ZIsAnalytic l U R) :
    f1ZEqOn U (f1ZProd (m + n) l (f1ZProd m n P Q) R) (f1ZProd m (n + l) P (f1ZProd n l Q R)) := by
  have hAs := (hF1.1 U m n l (f1ToDrop m P) (f1ToDrop n Q) (f1ToDrop l R) hP.2 hQ.2 hR.2).2.2.1
  intro d q hq; simp only [f1ZProd, h4hb_zToDrop_ofDrop, f1OfDrop, add_assoc]
  split_ifs; exact hAs _ q hq; rfl

private lemma h4hb_zProd_one_left (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U P) :
    f1ZEqOn U (f1ZProd 0 m f1ZOne P) P := by
  have h1D : f1DropIsAnalytic 0 U f1DropOne := by
    have h1 := (h4hb_zOne_an hP.2.1 hP.2.2.1).2
    rwa [f1ZOne, h4hb_zToDrop_ofDrop] at h1
  have hL := (hF1.1 U m 0 0 (f1ToDrop m P) f1DropOne f1DropOne hP.2 h1D h1D).1
  intro d q hq; simp only [f1ZProd, f1ZOne, h4hb_zToDrop_ofDrop, f1OfDrop, zero_add]
  split_ifs with hd
  · rw [hL (m - d).toNat q hq]; simp [f1ToDrop, Int.toNat_of_nonneg (sub_nonneg.mpr hd)]
  · exact (hP.1 d (not_le.mp hd) q hq).symm

private lemma h4hb_zAdj_prod (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} {m n : ℤ} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic n U Q) :
    f1ZEqOn U (f1ZAdjoint (m + n) (f1ZProd m n P Q)) (f1ZProd n m (f1ZAdjoint n Q) (f1ZAdjoint m P)) := by
  have hRev := (hF1.2.2.1 U m n (f1ToDrop m P) (f1ToDrop n Q) hP.2 hQ.2).2.2.2.1
  intro d q hq; simp only [f1ZAdjoint, f1ZProd, h4hb_zToDrop_ofDrop, f1OfDrop, add_comm m n]
  split_ifs; exact hRev _ q hq; rfl

private lemma h4hb_zOne_unit (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {U : Set F1PhasePt} (hUo : IsOpen U) (hUc : f1IsConic U) :
    g5IsNormalizedUnitary U f1ZOne := by
  have h1 := h4hb_zOne_an hUo hUc
  have h1D : f1DropIsAnalytic 0 U f1DropOne := by
    have h := h1.2; rwa [f1ZOne, h4hb_zToDrop_ofDrop] at h
  have hAdj1 : f1ZEqOn U (f1ZAdjoint 0 f1ZOne) f1ZOne :=
    h4hb_zEq_ofDrop (fun k q hq => by
      simpa [f1ZOne, h4hb_zToDrop_ofDrop] using
        (hF1.2.2.1 U 0 0 f1DropOne f1DropOne h1D h1D).2.1 k q hq)
  refine ⟨h1, ⟨h1.1, fun q _ => by simp [f1ZOne, f1OfDrop, f1DropOne]⟩,
    fun d q hq => (h4hb_zProd_congr hUo 0 0 hAdj1 (fun _ _ _ => rfl) d q hq).trans (h4hb_zProd_one_left hF1 h1 d q hq),
    fun d q hq => (h4hb_zProd_congr hUo 0 0 (fun _ _ _ => rfl) hAdj1 d q hq).trans (h4hb_zProd_one_left hF1 h1 d q hq)⟩

private lemma h4hb_unitary_comp (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {Um Ut : Set F1PhasePt} {Φb : F1PhasePt → F1PhasePt} {kb : F1ZSym → F1ZSym} {Ua Ub : F1ZSym}
    (hUmo : IsOpen Um) (hUmc : f1IsConic Um) (hUto : IsOpen Ut) (hUtc : f1IsConic Ut)
    (hMb : Set.MapsTo Φb Ut Um) (hkb : f1IsSheafLocalOpMap Um Ut kb Φb)
    (hUa : g5IsNormalizedUnitary Um Ua) (hUb : g5IsNormalizedUnitary Ut Ub) :
    g5IsNormalizedUnitary Ut (f1ZProd 0 0 (kb Ua) Ub) := by
  have lb := hkb Um Ut hUmo hUmc Subset.rfl hUto hUtc Subset.rfl hMb
  have hA := lb.2.2.2.2.1 0 Ua hUa.1
  have hA_an : f1ZIsAnalytic 0 Ut (kb Ua) := hA.1
  have hB_an : f1ZIsAnalytic 0 Ut Ub := hUb.1
  have hAa_an := h4hb_zAdj_an hF1 hA_an
  have hBa_an := h4hb_zAdj_an hF1 hB_an
  have hA_adjL : f1ZEqOn Ut (f1ZProd 0 0 (f1ZAdjoint 0 (kb Ua)) (kb Ua)) f1ZOne := fun d q hq => by
    rw [← h4hb_zProd_congr hUto 0 0 (lb.2.2.2.2.2.2 0 Ua hUa.1) (fun _ _ _ => rfl) d q hq,
      ← lb.2.2.2.2.2.1 0 0 _ _ (h4hb_zAdj_an hF1 hUa.1) hUa.1 d q hq,
      lb.1 _ _ hUa.2.2.1 d q hq, lb.2.1 d q hq]
  have hA_adjR : f1ZEqOn Ut (f1ZProd 0 0 (kb Ua) (f1ZAdjoint 0 (kb Ua))) f1ZOne := fun d q hq => by
    rw [← h4hb_zProd_congr hUto 0 0 (fun _ _ _ => rfl) (lb.2.2.2.2.2.2 0 Ua hUa.1) d q hq,
      ← lb.2.2.2.2.2.1 0 0 _ _ hUa.1 (h4hb_zAdj_an hF1 hUa.1) d q hq,
      lb.1 _ _ hUa.2.2.2 d q hq, lb.2.1 d q hq]
  have hAB_an := h4hb_zProd_an hF1 hA_an hB_an
  refine ⟨hAB_an, ⟨hAB_an.1, fun q hq => by
      change f1Principal (0 + 0) (f1ZProd 0 0 (kb Ua) Ub) q = 1
      rw [h4hb_zProd_principal 0 0, hA.2 q hq]
      change f1Principal 0 Ua (Φb q) * f1Principal 0 Ub q = 1
      dsimp only [f1Principal]
      rw [hUa.2.1.2 (Φb q) (hMb hq), hUb.2.1.2 q hq, one_mul]⟩,
    fun d q hq => ?_, fun d q hq => ?_⟩
  · calc f1ZProd 0 0 (f1ZAdjoint 0 (f1ZProd 0 0 (kb Ua) Ub)) (f1ZProd 0 0 (kb Ua) Ub) d q.1 q.2
        = f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 Ub) (f1ZAdjoint 0 (kb Ua))) (f1ZProd 0 0 (kb Ua) Ub) d q.1 q.2 :=
          h4hb_zProd_congr hUto 0 0 (h4hb_zAdj_prod hF1 hA_an hB_an) (fun _ _ _ => rfl) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 Ub) (f1ZProd 0 0 (f1ZAdjoint 0 (kb Ua)) (f1ZProd 0 0 (kb Ua) Ub)) d q.1 q.2 :=
          h4hb_zProd_assoc hF1 hBa_an hAa_an hAB_an d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 Ub) (f1ZProd 0 0 (f1ZProd 0 0 (f1ZAdjoint 0 (kb Ua)) (kb Ua)) Ub) d q.1 q.2 :=
          h4hb_zProd_congr hUto 0 0 (fun _ _ _ => rfl) (fun d' q' hq' => (h4hb_zProd_assoc hF1 hAa_an hA_an hB_an d' q' hq').symm) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 Ub) (f1ZProd 0 0 f1ZOne Ub) d q.1 q.2 :=
          h4hb_zProd_congr hUto 0 0 (fun _ _ _ => rfl) (h4hb_zProd_congr hUto 0 0 hA_adjL (fun _ _ _ => rfl)) d q hq
      _ = f1ZProd 0 0 (f1ZAdjoint 0 Ub) Ub d q.1 q.2 :=
          h4hb_zProd_congr hUto 0 0 (fun _ _ _ => rfl) (h4hb_zProd_one_left hF1 hB_an) d q hq
      _ = f1ZOne d q.1 q.2 := hUb.2.2.1 d q hq
  · calc f1ZProd 0 0 (f1ZProd 0 0 (kb Ua) Ub) (f1ZAdjoint 0 (f1ZProd 0 0 (kb Ua) Ub)) d q.1 q.2
        = f1ZProd 0 0 (f1ZProd 0 0 (kb Ua) Ub) (f1ZProd 0 0 (f1ZAdjoint 0 Ub) (f1ZAdjoint 0 (kb Ua))) d q.1 q.2 :=
          h4hb_zProd_congr hUto 0 0 (fun _ _ _ => rfl) (h4hb_zAdj_prod hF1 hA_an hB_an) d q hq
      _ = f1ZProd 0 0 (kb Ua) (f1ZProd 0 0 Ub (f1ZProd 0 0 (f1ZAdjoint 0 Ub) (f1ZAdjoint 0 (kb Ua)))) d q.1 q.2 :=
          h4hb_zProd_assoc hF1 hA_an hB_an (h4hb_zProd_an hF1 hBa_an hAa_an) d q hq
      _ = f1ZProd 0 0 (kb Ua) (f1ZProd 0 0 (f1ZProd 0 0 Ub (f1ZAdjoint 0 Ub)) (f1ZAdjoint 0 (kb Ua))) d q.1 q.2 :=
          h4hb_zProd_congr hUto 0 0 (fun _ _ _ => rfl) (fun d' q' hq' => (h4hb_zProd_assoc hF1 hB_an hBa_an hAa_an d' q' hq').symm) d q hq
      _ = f1ZProd 0 0 (kb Ua) (f1ZProd 0 0 f1ZOne (f1ZAdjoint 0 (kb Ua))) d q.1 q.2 :=
          h4hb_zProd_congr hUto 0 0 (fun _ _ _ => rfl) (h4hb_zProd_congr hUto 0 0 hUb.2.2.2 (fun _ _ _ => rfl)) d q hq
      _ = f1ZProd 0 0 (kb Ua) (f1ZAdjoint 0 (kb Ua)) d q.1 q.2 :=
          h4hb_zProd_congr hUto 0 0 (fun _ _ _ => rfl) (h4hb_zProd_one_left hF1 hAa_an) d q hq
      _ = f1ZOne d q.1 q.2 := hA_adjR d q hq

private lemma h4hb_dtgt_conic {Lam : ℂ} {ι κ : Type}
    {Oa : IndependentOperatorTuple ι} {Ob : IndependentOperatorTuple κ}
    {ha : CalibratedAffineHom ι κ}
    (hOa : IsIndependentOperatorObjectV2 Lam Oa) (hOb : IsIndependentOperatorObjectV2 Lam Ob)
    (i : ι) (j : κ) :
    f1IsConic (opCompDtgt Oa Ob ha i j) ∧
    (∀ q ∈ opCompDtgt Oa Ob ha i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap Oa ha i j (q.1, c • q.2) =
        ((opCompPhaseMap Oa ha i j q).1, c • (opCompPhaseMap Oa ha i j q).2)) := by
  have hSmul : ∀ q ∈ opCompDtgt Oa Ob ha i j, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap Oa ha i j (q.1, c • q.2) =
        ((opCompPhaseMap Oa ha i j q).1, c • (opCompPhaseMap Oa ha i j q).2) := by
    intro q _ c hc
    simp only [opCompPhaseMap, h4hb_p2c_smul hc, Pi.smul_apply, smul_eq_mul]
    rw [show ha.unit i j _ * (c * q.2 0) = c * (ha.unit i j _ * q.2 0) by ring, h4hb_c2p_smul]
  refine ⟨fun q hq c hc => ⟨(hOb.1.1 j).2 q hq.1 c hc,
    by rw [h4hb_p2c_smul hc]; exact hq.2.1,
    by rw [h4hb_p2c_smul hc]; exact hq.2.2.1,
    by rw [hSmul q hq c hc]; exact (hOa.1.1 i).2 _ hq.2.2.2 c hc⟩, hSmul⟩

private lemma h4hb_dtgtV_oc {Lam : ℂ} {ι κ : Type}
    {Oa : IndependentOperatorTuple ι} {Ob : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {ha : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hOa : IsIndependentOperatorObjectV2 Lam Oa) (hOb : IsIndependentOperatorObjectV2 Lam Ob)
    (hAa : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Oa) (opToCalibratedAffine Ob) rho E phi psi ha A)
    (i : ι) (j : κ) :
    let D := {q ∈ opCompDtgt Oa Ob ha i j | atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact q)) i ∈ ha.Vsrc i}
    IsOpen D ∧ f1IsConic D ∧ ContinuousOn (opCompPhaseMap Oa ha i j) D ∧
    (∀ q ∈ D, ∀ c : ℂ, c ≠ 0 →
      opCompPhaseMap Oa ha i j (q.1, c • q.2) = ((opCompPhaseMap Oa ha i j q).1, c • (opCompPhaseMap Oa ha i j q).2)) := by
  intro D
  have hAta := h4hb_at hOa; have hAtb := h4hb_at hOb
  have hCph : ∀ q ∈ D, ContinuousAt (opCompPhaseMap Oa ha i j) q := fun q hq => by
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hOb j).1 hq.1.1
    have hP2c : ContinuousAt f1PhaseToContact q :=
      (h4hb_p2c_contOn q hq0).continuousAt (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd) |>.mem_nhds hq0)
    have hDinv := (h4hb_diff_atlasCoord hAta hAa.2.2.2.2.2.2.2.1 hq.1.2.1 hq.1.2.2.1).continuousAt.comp hP2c
    set y1 := atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact q)) i
    have hMpI : AtlasMapsTo Ob.OY Ob.phiY Oa.OY Oa.phiY ha.Vtgt ha.fInv (j, f1PhaseToContact q) (i, y1) :=
      ⟨_, h4hb_same_refl hAtb ((hAa.2.2.2.2.2.1.1 j).2 hq.1.2.1), hq.1.2.1, h4hb_in_same_coord hq.1.2.2.1⟩
    have hSf := h4hb_mapsTo_eval hAtb hAa.2.2.2.2.2.2.1.1 hq.2 (hAa.2.2.2.2.2.2.2.2.2.1 _ _ hMpI)
    have hOpU := h4hb_open_atlasIn hAtb (fun k => (hAa.2.2.2.2.1.1 k).1) hAa.2.2.2.2.2.2.1 i j
    have hDu : ContinuousAt (ha.unit i j) y1 :=
      ((hAa.2.2.2.2.2.2.2.2.2.2.1 i j).1 y1 ⟨hq.2, hSf.1⟩).differentiableAt (hOpU.mem_nhds ⟨hq.2, hSf.1⟩) |>.continuousAt
    have hDuC : ContinuousAt (fun r => ha.unit i j (atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact r)) i)) q :=
      ContinuousAt.comp (g := ha.unit i j) (f := fun r => atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact r)) i) hDu hDinv
    exact h4hb_c2p_cont.continuousAt.comp (hDinv.prodMk (hDuC.mul ((continuous_apply 0).comp continuous_snd).continuousAt))
  have hOp : IsOpen D := isOpen_iff_mem_nhds.mpr fun q hq => by
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hOb j).1 hq.1.1
    have hP2c : ContinuousAt f1PhaseToContact q :=
      (h4hb_p2c_contOn q hq0).continuousAt (isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd) |>.mem_nhds hq0)
    have hOpI := h4hb_open_atlasIn hAta (fun k => (hAa.2.2.2.2.2.1.1 k).1) hAa.2.2.2.2.2.2.2.1 j i
    have hDinv := (h4hb_diff_atlasCoord hAta hAa.2.2.2.2.2.2.2.1 hq.1.2.1 hq.1.2.2.1).continuousAt.comp hP2c
    filter_upwards [(hOb.1.1 j).1.mem_nhds hq.1.1,
      hP2c.preimage_mem_nhds (hOpI.mem_nhds ⟨hq.1.2.1, hq.1.2.2.1⟩),
      hDinv.preimage_mem_nhds ((hAa.2.2.2.2.1.1 i).1.mem_nhds hq.2),
      (hCph q hq).preimage_mem_nhds ((hOa.1.1 i).1.mem_nhds hq.1.2.2.2)] with r hr1 hr2 hr3 hr4
    exact ⟨⟨hr1, hr2.1, hr2.2, hr4⟩, hr3⟩
  refine ⟨hOp, fun q hq c hc => ⟨(h4hb_dtgt_conic hOa hOb i j).1 q hq.1 c hc,
      by show atlasCoord Oa.phiY (ha.fInv (j, f1PhaseToContact (q.1, c • q.2))) i ∈ ha.Vsrc i
         rw [h4hb_p2c_smul hc]; exact hq.2⟩,
    fun q hq => (hCph q hq).continuousWithinAt,
    fun q hq c hc => (h4hb_dtgt_conic hOa hOb i j).2 q hq.1 c hc⟩

private lemma h4hb_opCompPhaseMap_symp {Lam : ℂ} {ι κ : Type}
    {Oa : IndependentOperatorTuple ι} {Ob : IndependentOperatorTuple κ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {ha : CalibratedAffineHom ι κ} {A : FullSpinGroup.Spin}
    (hOa : IsIndependentOperatorObjectV2 Lam Oa) (hOb : IsIndependentOperatorObjectV2 Lam Ob)
    (hAa : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine Oa) (opToCalibratedAffine Ob) rho E phi psi ha A)
    {i1 i2 : ι} {j1 j2 : κ} {q : F1PhasePt}
    (hqO2 : q ∈ Ob.OOp j1 j2)
    (hy1t : f1PhaseToContact q ∈ ha.Vtgt j1)
    (hy2t : Ob.phiY j1 j2 (f1PhaseToContact q) ∈ ha.Vtgt j2)
    (hi1 : AtlasInChart Oa.OY (ha.fInv (j1, f1PhaseToContact q)) i1)
    (hi2 : AtlasInChart Oa.OY (ha.fInv (j2, Ob.phiY j1 j2 (f1PhaseToContact q))) i2)
    (hy1s : atlasCoord Oa.phiY (ha.fInv (j1, f1PhaseToContact q)) i1 ∈ ha.Vsrc i1)
    (hy2s : atlasCoord Oa.phiY (ha.fInv (j2, Ob.phiY j1 j2 (f1PhaseToContact q))) i2 ∈ ha.Vsrc i2) :
    opCompPhaseMap Oa ha i2 j2 (f1ContactSymplect (Ob.phiY j1 j2) (Ob.cY j1 j2) q) =
      f1ContactSymplect (Oa.phiY i1 i2) (Oa.cY i1 i2) (opCompPhaseMap Oa ha i1 j1 q) := by
  have hAta := h4hb_at hOa; have hAtb := h4hb_at hOb
  have hLba := h4hb_lb hOa; have hLbb := h4hb_lb hOb
  have hq0 : q.2 0 ≠ 0 := (h4hb_uop hOb j1).1 ((hOb.1.2.1 j1 j2).2.2 hqO2)
  set y1' := f1PhaseToContact q
  set y2' := Ob.phiY j1 j2 y1'
  set y1 := atlasCoord Oa.phiY (ha.fInv (j1, y1')) i1
  set y2 := atlasCoord Oa.phiY (ha.fInv (j2, y2')) i2
  have hc2 : Ob.cY j1 j2 y1' ≠ 0 := h4hb_c_ne hAtb hLbb ((h4hb_oop hOb j1 j2).1 hqO2)
  have hP2c_symp : f1PhaseToContact (f1ContactSymplect (Ob.phiY j1 j2) (Ob.cY j1 j2) q) = y2' :=
    h4hb_symp_p2c (Φ := Ob.phiY j1 j2) hc2 hq0
  have hS12' : AtlasSame Ob.OY Ob.phiY (j1, y1') (j2, y2') := ⟨(h4hb_oop hOb j1 j2).1 hqO2, rfl⟩
  have hS12 : AtlasSame Oa.OY Oa.phiY (i1, y1) (i2, y2) :=
    h4hb_same_trans hAta (h4hb_same_symm hAta (h4hb_in_same_coord hi1))
      (h4hb_same_trans hAta (hAa.2.2.2.2.2.2.2.1.1 _ _ hy1t hy2t hS12') (h4hb_in_same_coord hi2))
  have hSf1 : AtlasSame Ob.OY Ob.phiY (ha.f (i1, y1)) (j1, y1') :=
    h4hb_mapsTo_eval hAtb hAa.2.2.2.2.2.2.1.1 hy1s
      (hAa.2.2.2.2.2.2.2.2.2.1 _ _ ⟨_, h4hb_same_refl hAtb ((hAa.2.2.2.2.2.1.1 j1).2 hy1t), hy1t, h4hb_in_same_coord hi1⟩)
  have hSf2 : AtlasSame Ob.OY Ob.phiY (ha.f (i2, y2)) (j2, y2') :=
    h4hb_mapsTo_eval hAtb hAa.2.2.2.2.2.2.1.1 hy2s
      (hAa.2.2.2.2.2.2.2.2.2.1 _ _ ⟨_, h4hb_same_refl hAtb ((hAa.2.2.2.2.2.1.1 j2).2 hy2t), hy2t, h4hb_in_same_coord hi2⟩)
  have hCoc := (hAa.2.2.2.2.2.2.2.2.2.2.2.2.1 i1 i2 j1 j2 y1 y2 hy1s hy2s hS12 hSf1.1 hSf2.1).1
  have hEq1' : atlasCoord Ob.phiY (ha.f (i1, y1)) j1 = y1' := hSf1.2
  change ha.unit i2 j2 y2 * Oa.cY i1 i2 y1 = Ob.cY j1 j2 (atlasCoord Ob.phiY (ha.f (i1, y1)) j1) * ha.unit i1 j1 y1 at hCoc
  rw [hEq1'] at hCoc
  have hu1_ne : ha.unit i1 j1 y1 ≠ 0 := (hAa.2.2.2.2.2.2.2.2.2.2.2.1 i1 y1 j1 hy1s hSf1.1).1
  have hc1 : Oa.cY i1 i2 y1 ≠ 0 := h4hb_c_ne hAta hLba hS12.1
  have hP1 : f1PhaseToContact (opCompPhaseMap Oa ha i1 j1 q) = y1 :=
    h4hb_recovers y1 (mul_ne_zero hu1_ne hq0)
  have hPhi1 : Oa.phiY i1 i2 y1 = y2 := hS12.2
  have hXi : ha.unit i2 j2 y2 * ((Ob.cY j1 j2 y1')⁻¹ * q.2 0) = (Oa.cY i1 i2 y1)⁻¹ * (ha.unit i1 j1 y1 * q.2 0) := by
    rw [← mul_assoc, ← mul_assoc]; congr 1
    field_simp [hc1, hc2]; rw [hCoc]
  dsimp only [opCompPhaseMap]
  rw [hP2c_symp]
  have hS0 : (f1ContactSymplect (Ob.phiY j1 j2) (Ob.cY j1 j2) q).2 0 = (Ob.cY j1 j2 y1')⁻¹ * q.2 0 := rfl
  rw [hS0]
  dsimp only [f1ContactSymplect]
  rw [show f1PhaseToContact (f1ContactToPhase y1 (ha.unit i1 j1 y1 * q.2 0)) = y1 from hP1, hPhi1]
  have hS1 : (f1ContactToPhase y1 (ha.unit i1 j1 y1 * q.2 0)).2 0 = ha.unit i1 j1 y1 * q.2 0 := rfl
  rw [hS1, hXi]

private lemma h4hb_zEq_g5Ad_congr {V : Set F1PhasePt} (hVo : IsOpen V) (m : ℤ)
    {T P Q : F1ZSym} (hPQ : f1ZEqOn V P Q) :
    f1ZEqOn V (g5Ad T m P) (g5Ad T m Q) :=
  h4hb_zProd_congr hVo m 0 (h4hb_zProd_congr hVo 0 m (fun _ _ _ => rfl) hPQ) (fun _ _ _ => rfl)

/-! ### 2. Clauses (1), (2), and (3): Conjugated Operator Maps, Normalized Unitary `TOp2`, and Associator Descent -/

private lemma h4hb_c2C_op_driver {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    (hB1 : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hOpComp : T_h_4c2c_op_composition_and_mixed_conjugation_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {α₂ β₂ : Type} [Fintype α₂] [Fintype β₂]
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C c2.spin)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)))
    (hO1C_ph : ∀ a, O1_C.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))))
        (O1_C.UOp a) (O1_B.UOp (p1B a)))
    (hO2C_ph : ∀ b, O2_C.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))))
        (O2_C.UOp b) (O2_B.UOp (p2B b)))
    (hO1C_o2 : ∀ a1 a2, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
      (O1_C.OOp a1 a2) (O1_B.OOp (p1B a1) (p1B a2) ∩
        O1.O3Op (r1B (p1B a1)) (r1C a1) (r1C a2) ∩ O1.O3Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
    (hO2C_o2 : ∀ b1 b2, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
        (O2_C.OOp b1 b2) (O2_B.OOp (p2B b1) (p2B b2)) ∧
      O2_C.OOp b1 b2 ⊆ O2.O3Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) ∩ O2.O3Op (r2C b1) (r2C b2) (r2B (p2B b2)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q)))
    (hgVsrc : ∀ u v y2, y2 ∈ h2C.Vtgt v → AtlasInChart O1_C.OY (h2C.fInv (v, y2)) u →
      atlasCoord O1_C.phiY (h2C.fInv (v, y2)) u ∈ h2C.Vsrc u)
    (i1 i2 i3 : Fin m) (j1 j2 j3 : Fin n)
    (U_s2 U_m2 U_t2B U_t2C D3_s D3_m D3_tB D3_tC : Set F1PhasePt)
    (dS23 dS13 T23 T13 dT23 dT13 : F1ZSym)
    (hUs2o : IsOpen U_s2) (hUs2c : f1IsConic U_s2) (hUs2S : U_s2 ⊆ O1_C.UOp i2)
    (hUm2o : IsOpen U_m2) (hUm2c : f1IsConic U_m2)
    (hUm2S : U_m2 ⊆ O1_B.UOp (p1B i2) ∩ O1.OOp (r1B (p1B i2)) (r1C i2))
    (hUm2M : Set.MapsTo (f1ContactSymplect (O1.phiY (r1B (p1B i2)) (r1C i2)) (O1.cY (r1B (p1B i2)) (r1C i2))) U_m2 U_s2)
    (hUt2Bo : IsOpen U_t2B) (hUt2Bc : f1IsConic U_t2B)
    (hUt2BS : U_t2B ⊆ {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i2) (p2B j2) |
      atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j2, f1PhaseToContact q)) (p1B i2) ∈ c2.affHom.Vsrc (p1B i2)})
    (hUt2BM : Set.MapsTo (opCompPhaseMap O1_B c2.affHom (p1B i2) (p2B j2)) U_t2B U_m2)
    (hUt2Co : IsOpen U_t2C) (hUt2Cc : f1IsConic U_t2C) (hUt2CS : U_t2C ⊆ opCompDtgt O1_C O2_C h2C i2 j2)
    (hUt2CM : Set.MapsTo (f1ContactSymplect (O2.phiY (r2C j2) (r2B (p2B j2))) (O2.cY (r2C j2) (r2B (p2B j2)))) U_t2C U_t2B)
    (hD3so : IsOpen D3_s) (hD3sc : f1IsConic D3_s) (hD3sS : D3_s ⊆ O1_C.O3Op i1 i2 i3)
    (hD3sM : Set.MapsTo (f1ContactSymplect (O1_C.phiY i1 i2) (O1_C.cY i1 i2)) D3_s U_s2)
    (hD3mo : IsOpen D3_m) (hD3mc : f1IsConic D3_m)
    (hD3mS : D3_m ⊆ O1_B.O3Op (p1B i1) (p1B i2) (p1B i3) ∩
      O1.O4Op (r1B (p1B i1)) (r1C i1) (r1C i2) (r1C i3) ∩
      O1.O4Op (r1B (p1B i1)) (r1B (p1B i2)) (r1C i2) (r1C i3) ∩
      O1.O4Op (r1B (p1B i1)) (r1B (p1B i2)) (r1B (p1B i3)) (r1C i3))
    (hD3mM : Set.MapsTo (f1ContactSymplect (O1.phiY (r1B (p1B i1)) (r1C i1)) (O1.cY (r1B (p1B i1)) (r1C i1))) D3_m D3_s)
    (hD3mM2 : Set.MapsTo (f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2))) D3_m U_m2)
    (hD3tBo : IsOpen D3_tB) (hD3tBc : f1IsConic D3_tB)
    (hD3tBS : D3_tB ⊆ opCompD3 O1_B O2_B c2.affHom (p1B i1) (p1B i2) (p1B i3) (p2B j1) (p2B j2) (p2B j3) ∩
      {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i1) (p2B j1) |
        atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j1, f1PhaseToContact q)) (p1B i1) ∈ c2.affHom.Vsrc (p1B i1)})
    (hD3tBM1 : Set.MapsTo (opCompPhaseMap O1_B c2.affHom (p1B i1) (p2B j1)) D3_tB D3_m)
    (hD3tBM2 : Set.MapsTo (f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2))) D3_tB U_t2B)
    (hD3tCo : IsOpen D3_tC) (hD3tCc : f1IsConic D3_tC)
    (hD3tCS : D3_tC ⊆ opCompD3 O1_C O2_C h2C i1 i2 i3 j1 j2 j3)
    (hD3tCM1 : Set.MapsTo (f1ContactSymplect (O2.phiY (r2C j1) (r2B (p2B j1))) (O2.cY (r2C j1) (r2B (p2B j1)))) D3_tC D3_tB)
    (hD3tCM2 : Set.MapsTo (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2)) D3_tC U_t2C)
    (hdS23 : g5IsNormalizedUnitary U_m2 dS23) (hdS13 : g5IsNormalizedUnitary D3_m dS13)
    (hT23 : g5IsNormalizedUnitary U_t2B T23) (hT13 : g5IsNormalizedUnitary D3_tB T13)
    (hdT23 : g5IsNormalizedUnitary U_t2C dT23) (hdT13 : g5IsNormalizedUnitary D3_tC dT13)
    (hAsS : g5SatisfiesBothAssocDescent D3_m (O1.phiOp (r1B (p1B i1)) (r1C i1)) (O1_B.phiOp (p1B i1) (p1B i2))
      (f1ZProd 0 0 (O1.COp (r1B (p1B i1)) (r1C i1) (r1C i2)) (f1ZAdjoint 0 (O1.COp (r1B (p1B i1)) (r1B (p1B i2)) (r1C i2))))
      dS23 dS13 (O1_B.COp (p1B i1) (p1B i2) (p1B i3)) (O1_C.COp i1 i2 i3))
    (hAsB : g5SatisfiesBothAssocDescent D3_tB (c2.kOp (p1B i1) (p2B j1)) (O2_B.phiOp (p2B j1) (p2B j2))
      (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2)) T23 T13 (O2_B.COp (p2B j1) (p2B j2) (p2B j3))
      (O1_B.COp (p1B i1) (p1B i2) (p1B i3)))
    (hAsT : g5SatisfiesBothAssocDescent D3_tC (O2.phiOp (r2C j1) (r2B (p2B j1))) (O2_C.phiOp j1 j2)
      (f1ZProd 0 0 (O2.COp (r2C j1) (r2B (p2B j1)) (r2B (p2B j2))) (f1ZAdjoint 0 (O2.COp (r2C j1) (r2C j2) (r2B (p2B j2)))))
      dT23 dT13 (O2_C.COp j1 j2 j3) (O2_B.COp (p2B j1) (p2B j2) (p2B j3))) :
    let kOp2 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b =>
      O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘ O1.phiOp (r1B (p1B a)) (r1C a)
    let dS12 := f1ZProd 0 0 (O1.COp (r1B (p1B i1)) (r1C i1) (r1C i2))
      (f1ZAdjoint 0 (O1.COp (r1B (p1B i1)) (r1B (p1B i2)) (r1C i2)))
    let dT12 := f1ZProd 0 0 (O2.COp (r2C j1) (r2B (p2B j1)) (r2B (p2B j2)))
      (f1ZAdjoint 0 (O2.COp (r2C j1) (r2C j2) (r2B (p2B j2))))
    let TOp12 := f1ZProd 0 0 (O2.phiOp (r2C j1) (r2B (p2B j1))
      (f1ZProd 0 0 (c2.kOp (p1B i1) (p2B j1) dS12) (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2)))) dT12
    let D_ov_tC := {q ∈ opCompDov O1_C O2_C h2C i1 i2 j1 j2 |
      f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q ∈ U_t2C}
    let Uc23 := f1ZProd 0 0 (O2.phiOp (r2C j2) (r2B (p2B j2)) (f1ZProd 0 0 (c2.kOp (p1B i2) (p2B j2) dS23) T23)) dT23
    let Uc13 := f1ZProd 0 0 (O2.phiOp (r2C j1) (r2B (p2B j1)) (f1ZProd 0 0 (c2.kOp (p1B i1) (p2B j1) dS13) T13)) dT13
    f1IsSheafLocalOpMap (O1_C.UOp i1) (opCompDtgt O1_C O2_C h2C i1 j1) (kOp2 i1 j1) (opCompPhaseMap O1_C h2C i1 j1) ∧
    g5IsNormalizedUnitary D_ov_tC TOp12 ∧
    (∀ V_s V_t, IsOpen V_s → f1IsConic V_s → V_s ⊆ U_s2 →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ D_ov_tC →
      Set.MapsTo (fun q => opCompPhaseMap O1_C h2C i2 j2 (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)) V_t V_s →
      ∀ m P, f1ZIsAnalytic m V_s P →
        f1ZEqOn V_t (kOp2 i1 j1 (O1_C.phiOp i1 i2 P)) (g5Ad TOp12 m (O2_C.phiOp j1 j2 (kOp2 i2 j2 P)))) ∧
    g5SatisfiesBothAssocDescent D3_tC (kOp2 i1 j1) (O2_C.phiOp j1 j2) TOp12 Uc23 Uc13
      (O2_C.COp j1 j2 j3) (O1_C.COp i1 i2 i3) := by
  intro kOp2 dS12 dT12 TOp12 D_ov_tC Uc23 Uc13
  have hAt1 := h4hb_at hO1; have hAt2 := h4hb_at hO2
  have hLb1 := h4hb_lb hO1; have hLb2 := h4hb_lb hO2
  set s1 := r1C i1; set s2 := r1C i2; set t1 := r1B (p1B i1); set t2 := r1B (p1B i2)
  set u1 := r2C j1; set u2 := r2C j2; set v1 := r2B (p2B j1); set v2 := r2B (p2B j2)
  let Φa1 := f1ContactSymplect (O1.phiY t1 s1) (O1.cY t1 s1)
  let Φa2 := f1ContactSymplect (O1.phiY t2 s2) (O1.cY t2 s2)
  let Φb1 := opCompPhaseMap O1_B c2.affHom (p1B i1) (p2B j1)
  let Φb2 := opCompPhaseMap O1_B c2.affHom (p1B i2) (p2B j2)
  let Φc1 := f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1)
  let Φc2 := f1ContactSymplect (O2.phiY u2 v2) (O2.cY u2 v2)
  let Dtgt1B := {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i1) (p2B j1) |
    atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j1, f1PhaseToContact q)) (p1B i1) ∈ c2.affHom.Vsrc (p1B i1)}
  let Dtgt1C := opCompDtgt O1_C O2_C h2C i1 j1
  have hDt1B := h4hb_dtgtV_oc hO1B hO2B hc2.1 (p1B i1) (p2B j1)
  have hDt2B := h4hb_dtgtV_oc hO1B hO2B hc2.1 (p1B i2) (p2B j2)
  have hDt1C_eq : Dtgt1C = {q ∈ opCompDtgt O1_C O2_C h2C i1 j1 |
      atlasCoord O1_C.phiY (h2C.fInv (j1, f1PhaseToContact q)) i1 ∈ h2C.Vsrc i1} :=
    Set.ext fun q => ⟨fun hq => ⟨hq, hgVsrc i1 j1 _ hq.2.1 hq.2.2.1⟩, fun hq => hq.1⟩
  have hDt2C_eq : opCompDtgt O1_C O2_C h2C i2 j2 = {q ∈ opCompDtgt O1_C O2_C h2C i2 j2 |
      atlasCoord O1_C.phiY (h2C.fInv (j2, f1PhaseToContact q)) i2 ∈ h2C.Vsrc i2} :=
    Set.ext fun q => ⟨fun hq => ⟨hq, hgVsrc i2 j2 _ hq.2.1 hq.2.2.1⟩, fun hq => hq.1⟩
  have hDt1C := h4hb_dtgtV_oc hO1C hO2C hArr2C i1 j1; rw [← hDt1C_eq] at hDt1C
  have hDt2C := h4hb_dtgtV_oc hO1C hO2C hArr2C i2 j2; rw [← hDt2C_eq] at hDt2C
  let D_ov_s := {q ∈ O1_C.OOp i1 i2 | f1ContactSymplect (O1_C.phiY i1 i2) (O1_C.cY i1 i2) q ∈ U_s2}
  let U_m1 := {q ∈ O1_B.UOp (p1B i1) ∩ O1.OOp t1 s1 | Φa1 q ∈ O1_C.UOp i1}
  let D_ov_m := {q ∈ O1_B.OOp (p1B i1) (p1B i2) ∩ U_m1 ∩ O1.O3Op t1 s1 s2 ∩ O1.O3Op t1 t2 s2 |
    Φa1 q ∈ D_ov_s ∧ f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)) q ∈ U_m2}
  let U_t1B := {q ∈ Dtgt1B | Φb1 q ∈ U_m1}
  let D_ov_tB := {q ∈ O2_B.OOp (p2B j1) (p2B j2) ∩ U_t1B |
    Φb1 q ∈ D_ov_m ∧ f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2)) q ∈ U_t2B}
  have hDovso : IsOpen D_ov_s := (h4hb_symp_contOn hO1C i1 i2).isOpen_inter_preimage (hO1C.1.2.1 i1 i2).1 hUs2o
  have hDovsc : f1IsConic D_ov_s := fun q hq c hc =>
    ⟨(hO1C.1.2.1 i1 i2).2.1 q hq.1 c hc,
     by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ U_s2; rw [h4hb_symp_smul _ _ hc]; exact hUs2c _ hq.2 c hc⟩
  have hUm1o : IsOpen U_m1 :=
    ((h4hb_symp_contOn hO1 t1 s1).mono Set.inter_subset_right).isOpen_inter_preimage
      ((hO1B.1.1 _).1.inter (hO1.1.2.1 t1 s1).1) (hO1C.1.1 i1).1
  have hUm1c : f1IsConic U_m1 := fun q hq c hc =>
    ⟨⟨(hO1B.1.1 _).2 q hq.1.1 c hc, (hO1.1.2.1 t1 s1).2.1 q hq.1.2 c hc⟩,
     by show Φa1 (q.1, c • q.2) ∈ O1_C.UOp i1; dsimp only [Φa1]; rw [h4hb_symp_smul _ _ hc]; exact (hO1C.1.1 i1).2 _ hq.2 c hc⟩
  have hDovmo : IsOpen D_ov_m := by
    have hB : IsOpen (O1_B.OOp (p1B i1) (p1B i2) ∩ U_m1 ∩ O1.O3Op t1 s1 s2 ∩ O1.O3Op t1 t2 s2) :=
      (((hO1B.1.2.1 _ _).1.inter hUm1o).inter (hO1.1.2.2.1 t1 s1 s2).1).inter (hO1.1.2.2.1 t1 t2 s2).1
    have h1 := ((h4hb_symp_contOn hO1 t1 s1).mono fun _ h => h.1.1.2.1.2).isOpen_inter_preimage hB hDovso
    have h2 := ((h4hb_symp_contOn hO1B (p1B i1) (p1B i2)).mono fun _ h => h.1.1.1.1).isOpen_inter_preimage h1 hUm2o
    convert h2 using 1; ext q; dsimp only [D_ov_m, Φa1]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
  have hDovmc : f1IsConic D_ov_m := fun q hq c hc =>
    ⟨⟨⟨⟨(hO1B.1.2.1 _ _).2.1 q hq.1.1.1.1 c hc, hUm1c q hq.1.1.1.2 c hc⟩,
      (hO1.1.2.2.1 t1 s1 s2).2.1 q hq.1.1.2 c hc⟩, (hO1.1.2.2.1 t1 t2 s2).2.1 q hq.1.2 c hc⟩,
     ⟨by show Φa1 (q.1, c • q.2) ∈ D_ov_s; dsimp only [Φa1]; rw [h4hb_symp_smul _ _ hc]; exact hDovsc _ hq.2.1 c hc,
      by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ U_m2; rw [h4hb_symp_smul _ _ hc]; exact hUm2c _ hq.2.2 c hc⟩⟩
  have hUt1Bo : IsOpen U_t1B := hDt1B.2.2.1.isOpen_inter_preimage hDt1B.1 hUm1o
  have hUt1Bc : f1IsConic U_t1B := fun q hq c hc =>
    ⟨hDt1B.2.1 q hq.1 c hc,
     by show Φb1 (q.1, c • q.2) ∈ U_m1; dsimp only [Φb1]; rw [hDt1B.2.2.2 q hq.1 c hc]; exact hUm1c _ hq.2 c hc⟩
  have hDovtBo : IsOpen D_ov_tB := by
    have h1 := (hDt1B.2.2.1.mono fun _ h => h.2.1).isOpen_inter_preimage ((hO2B.1.2.1 (p2B j1) (p2B j2)).1.inter hUt1Bo) hDovmo
    have h2 := ((h4hb_symp_contOn hO2B (p2B j1) (p2B j2)).mono fun _ h => h.1.1).isOpen_inter_preimage h1 hUt2Bo
    convert h2 using 1; ext q; dsimp only [D_ov_tB, Φb1]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
  have hDovtBc : f1IsConic D_ov_tB := fun q hq c hc =>
    ⟨⟨(hO2B.1.2.1 _ _).2.1 q hq.1.1 c hc, hUt1Bc q hq.1.2 c hc⟩,
     ⟨by show Φb1 (q.1, c • q.2) ∈ D_ov_m; dsimp only [Φb1]; rw [hDt1B.2.2.2 q hq.1.2.1 c hc]; exact hDovmc _ hq.2.1 c hc,
      by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ U_t2B; rw [h4hb_symp_smul _ _ hc]; exact hUt2Bc _ hq.2.2 c hc⟩⟩
  have hDovtB_sub : D_ov_tB ⊆ opCompDov O1_B O2_B c2.affHom (p1B i1) (p1B i2) (p2B j1) (p2B j2) := by
    intro q hq
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2B (p2B j1)).1 hq.1.2.1.1.1
    have hP2c := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j2))
      (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 hq.1.1)) hq0
    have h2 := (hUt2BS hq.2.2).1
    exact ⟨hq.1.1, hq.1.2.1.1.2.1, by rw [← hP2c]; exact h2.2.1, hq.1.2.1.1.2.2.1,
      by rw [← hP2c]; exact h2.2.2.1, hq.2.1.1.1.1.1, h2.2.2.2⟩
  have hDovC_eq : opCompDov O1_C O2_C h2C i1 i2 j1 j2 =
      {q ∈ O2_C.OOp j1 j2 ∩ Dtgt1C | opCompPhaseMap O1_C h2C i1 j1 q ∈ O1_C.OOp i1 i2 ∧
        f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q ∈ opCompDtgt O1_C O2_C h2C i2 j2} := by
    ext q; constructor
    · intro hq
      have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C j1).1 ((hO2C.1.2.1 j1 j2).2.2 hq.1)
      have hP2c := h4hb_symp_p2c (Φ := O2_C.phiY j1 j2)
        (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j1 j2).1 hq.1)) hq0
      exact ⟨⟨hq.1, (hO2C.1.2.1 j1 j2).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1C.1.2.1 i1 i2).2.2 hq.2.2.2.2.2.1⟩,
        hq.2.2.2.2.2.1, (hO2C.1.2.1 j2 j1).2.2 ((h4hb_oop hO2C j1 j2).2 hq.1),
        by rw [hP2c]; exact hq.2.2.1, by rw [hP2c]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩
    · intro ⟨⟨hqO2, hqD1⟩, hPh1, hqD2⟩
      have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C j1).1 hqD1.1
      have hP2c := h4hb_symp_p2c (Φ := O2_C.phiY j1 j2)
        (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j1 j2).1 hqO2)) hq0
      exact ⟨hqO2, hqD1.2.1, by rw [← hP2c]; exact hqD2.2.1, hqD1.2.2.1,
        by rw [← hP2c]; exact hqD2.2.2.1, hPh1, hqD2.2.2.2⟩
  have hDovCo : IsOpen (opCompDov O1_C O2_C h2C i1 i2 j1 j2) := by
    rw [hDovC_eq]
    have h1 := (hDt1C.2.2.1.mono Set.inter_subset_right).isOpen_inter_preimage ((hO2C.1.2.1 j1 j2).1.inter hDt1C.1) (hO1C.1.2.1 i1 i2).1
    have h2 := ((h4hb_symp_contOn hO2C j1 j2).mono fun _ h => h.1.1).isOpen_inter_preimage h1 hDt2C.1
    convert h2 using 1; ext q; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
  have hDovtCo : IsOpen D_ov_tC :=
    ((h4hb_symp_contOn hO2C j1 j2).mono fun _ h => h.1).isOpen_inter_preimage hDovCo hUt2Co
  have hDovtCc : f1IsConic D_ov_tC := fun q hq c hc => by
    dsimp only [D_ov_tC] at hq ⊢; rw [hDovC_eq] at hq
    refine ⟨?_, by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ U_t2C; rw [h4hb_symp_smul _ _ hc]; exact hUt2Cc _ hq.2 c hc⟩
    rw [hDovC_eq]
    exact ⟨⟨(hO2C.1.2.1 j1 j2).2.1 q hq.1.1.1 c hc, hDt1C.2.1 q hq.1.1.2 c hc⟩,
      by show opCompPhaseMap O1_C h2C i1 j1 (q.1, c • q.2) ∈ O1_C.OOp i1 i2
         rw [hDt1C.2.2.2 q hq.1.1.2 c hc]; exact (hO1C.1.2.1 i1 i2).2.1 _ hq.1.2.1 c hc,
      by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ opCompDtgt O1_C O2_C h2C i2 j2
         rw [h4hb_symp_smul _ _ hc]; exact hDt2C.2.1 _ hq.1.2.2 c hc⟩
  -- Map Φc1 : Dtgt1C → U_t1B and D_ov_tC → D_ov_tB
  have hMap_c1_Ut : Set.MapsTo Φc1 Dtgt1C U_t1B := fun q hq => by
    have hqB := (hPhase3 i1 j1).1 hq
    have hPhEq := ((hPhase3 i1 j1).2 q hq).1
    have hPh1C : opCompPhaseMap O1_C h2C i1 j1 q ∈ O1_C.UOp i1 := hq.2.2.2
    have hPh1C_0 : (opCompPhaseMap O1_C h2C i1 j1 q).2 0 ≠ 0 := (h4hb_uop hO1C i1).1 hPh1C
    have hPhB_0 : (Φb1 (Φc1 q)).2 0 ≠ 0 := (h4hb_uop hO1B (p1B i1)).1 hqB.2.2.2
    have hY1B_eq : atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j1, f1PhaseToContact (Φc1 q))) (p1B i1) =
        O1.phiY s1 t1 (f1PhaseToContact (opCompPhaseMap O1_C h2C i1 j1 q)) := by
      have h1 : f1PhaseToContact (Φb1 (Φc1 q)) =
          atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j1, f1PhaseToContact (Φc1 q))) (p1B i1) :=
        h4hb_recovers _ hPhB_0
      rw [← h1]; dsimp only [Φb1, Φc1]; rw [hPhEq]
      exact h4hb_symp_p2c (Φ := O1.phiY s1 t1) (h4hb_c_ne hAt1 hLb1 ((hO1C_sub i1).1 ((h4hb_uop hO1C i1).2 hPh1C))) hPh1C_0
    have hY1B_V : atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j1, f1PhaseToContact (Φc1 q))) (p1B i1) ∈ c2.affHom.Vsrc (p1B i1) := by
      rw [hY1B_eq]; exact ((hO1C_sub i1).2 ((h4hb_uop hO1C i1).2 hPh1C)).2
    have hInO : Φb1 (Φc1 q) ∈ O1.OOp t1 s1 := by
      dsimp only [Φb1, Φc1]; rw [hPhEq]; exact (h4hb_oop hO1 s1 t1).2 ((hO1C_ph i1).1 hPh1C)
    have hInv : Φa1 (Φb1 (Φc1 q)) = opCompPhaseMap O1_C h2C i1 j1 q := ((hPhase3 i1 j1).2 q hq).2.symm
    exact ⟨⟨hqB, hY1B_V⟩, ⟨hqB.2.2.2, hInO⟩, by rw [hInv]; exact hPh1C⟩
  -- Symplectization commutation on D_ov_m and D_ov_tC
  have hSymp1_comm : ∀ q ∈ D_ov_m, Φa2 (f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)) q) =
      f1ContactSymplect (O1_C.phiY i1 i2) (O1_C.cY i1 i2) (Φa1 q) := by
    intro q hq
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO1B (p1B i1)).1 hq.1.1.1.2.1.1
    have hq1B : f1PhaseToContact q ∈ O1_B.OY (p1B i1) (p1B i2) := (h4hb_oop hO1B _ _).1 hq.1.1.1.1
    have hR1B := hRef1B.2.2.2.2.2.2.1 (p1B i1) (p1B i2) (f1PhaseToContact q) hq1B
    have hq1C : f1PhaseToContact (Φa1 q) ∈ O1_C.OY i1 i2 := (h4hb_oop hO1C i1 i2).1 hq.2.1.1
    have hR1C := hRef1C.2.2.2.2.2.2.1 i1 i2 (f1PhaseToContact (Φa1 q)) hq1C
    have hc_t1s1 := h4hb_c_ne hAt1 hLb1 ((h4hb_oop hO1 t1 s1).1 hq.1.1.1.2.1.2)
    have hc_t1t2 := h4hb_c_ne hAt1 hLb1 ((hRef1B.2.1 _ _).1 hq1B)
    have hP2 : f1PhaseToContact (Φa1 q) = O1.phiY t1 s1 (f1PhaseToContact q) := h4hb_symp_p2c (Φ := O1.phiY t1 s1) hc_t1s1 hq0
    have hP1 : f1PhaseToContact (f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)) q) =
        O1.phiY t1 t2 (f1PhaseToContact q) := by
      have h := h4hb_symp_p2c (Φ := O1_B.phiY (p1B i1) (p1B i2)) (c := O1_B.cY (p1B i1) (p1B i2))
        (by rw [hR1B.2.1]; exact hc_t1t2) hq0
      rwa [hR1B.1] at h
    have hAt1_a := hAt1.2.2.2.2.2.2.1 t1 s1 s2 (f1PhaseToContact q) ((h4hb_oop hO1 t1 s1).1 hq.1.1.1.2.1.2)
      (by rw [← hP2]; exact (hRef1C.2.1 i1 i2).1 hq1C)
    have hIn_t2s2 : O1.phiY t1 t2 (f1PhaseToContact q) ∈ O1.OY t2 s2 := by
      have h := (h4hb_oop hO1 t2 s2).1 (hO1.2.2.2.2.2.2.1 t1 t2 s2 hq.1.2)
      rwa [h4hb_symp_p2c (Φ := O1.phiY t1 t2) hc_t1t2 hq0] at h
    have hAt1_b := hAt1.2.2.2.2.2.2.1 t1 t2 s2 (f1PhaseToContact q) ((hRef1B.2.1 _ _).1 hq1B) hIn_t2s2
    have hLb1_a := hLb1.2.2 t1 s1 s2 (f1PhaseToContact q) ((h4hb_oop hO1 t1 s1).1 hq.1.1.1.2.1.2)
      (by rw [← hP2]; exact (hRef1C.2.1 i1 i2).1 hq1C)
    have hLb1_b := hLb1.2.2 t1 t2 s2 (f1PhaseToContact q) ((hRef1B.2.1 _ _).1 hq1B) hIn_t2s2
    have hScale : (O1.cY t2 s2 (O1.phiY t1 t2 (f1PhaseToContact q)))⁻¹ * ((O1.cY t1 t2 (f1PhaseToContact q))⁻¹ * q.2 0) =
        (O1.cY s1 s2 (O1.phiY t1 s1 (f1PhaseToContact q)))⁻¹ * ((O1.cY t1 s1 (f1PhaseToContact q))⁻¹ * q.2 0) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv, hLb1_b, hLb1_a]
    have hL0 : (f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)) q).2 0 =
        (O1.cY t1 t2 (f1PhaseToContact q))⁻¹ * q.2 0 := by simp [f1ContactSymplect, f1ContactToPhase, t1, t2, hR1B.2.1]
    have hR0 : (Φa1 q).2 0 = (O1.cY t1 s1 (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
    change f1ContactToPhase (O1.phiY t2 s2 (f1PhaseToContact (f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)) q)))
        ((O1.cY t2 s2 (f1PhaseToContact (f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)) q)))⁻¹ *
          (f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)) q).2 0) =
      f1ContactToPhase (O1_C.phiY i1 i2 (f1PhaseToContact (Φa1 q)))
        ((O1_C.cY i1 i2 (f1PhaseToContact (Φa1 q)))⁻¹ * (Φa1 q).2 0)
    rw [hR1C.1, hR1C.2.1, hP1, hP2, hL0, hR0, hAt1_a.2, hAt1_b.2, hScale]
  have hSymp2_comm : ∀ q ∈ D_ov_tC, Φc2 (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q) =
      f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2)) (Φc1 q) := by
    intro q hq
    have hqO2C : q ∈ O2_C.OOp j1 j2 := hq.1.1
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C j1).1 ((hO2C.1.2.1 j1 j2).2.2 hqO2C)
    have hq2C : f1PhaseToContact q ∈ O2_C.OY j1 j2 := (h4hb_oop hO2C j1 j2).1 hqO2C
    have hR2C := hRef2C.2.2.2.2.2.2.1 j1 j2 (f1PhaseToContact q) hq2C
    have hq2B : f1PhaseToContact (Φc1 q) ∈ O2_B.OY (p2B j1) (p2B j2) := (h4hb_oop hO2B _ _).1 ((hO2C_o2 j1 j2).1 hqO2C)
    have hR2B := hRef2B.2.2.2.2.2.2.1 (p2B j1) (p2B j2) (f1PhaseToContact (Φc1 q)) hq2B
    have hc_u1v1 := h4hb_c_ne hAt2 hLb2 ((h4hb_oop hO2 u1 v1).1 ((hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 hqO2C)))
    have hc_u1u2 := h4hb_c_ne hAt2 hLb2 ((hRef2C.2.1 j1 j2).1 hq2C)
    have hP2 : f1PhaseToContact (Φc1 q) = O2.phiY u1 v1 (f1PhaseToContact q) := h4hb_symp_p2c (Φ := O2.phiY u1 v1) hc_u1v1 hq0
    have hP1 : f1PhaseToContact (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q) =
        O2.phiY u1 u2 (f1PhaseToContact q) := by
      have h := h4hb_symp_p2c (Φ := O2_C.phiY j1 j2) (c := O2_C.cY j1 j2) (by rw [hR2C.2.1]; exact hc_u1u2) hq0
      rwa [hR2C.1] at h
    have hAt2_a := hAt2.2.2.2.2.2.2.1 u1 v1 v2 (f1PhaseToContact q)
      ((h4hb_oop hO2 u1 v1).1 ((hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 hqO2C))) (by rw [← hP2]; exact (hRef2B.2.1 _ _).1 hq2B)
    have hIn_u2v2 : O2.phiY u1 u2 (f1PhaseToContact q) ∈ O2.OY u2 v2 := by
      have h := (h4hb_oop hO2 u2 v2).1 (hO2.2.2.2.2.2.2.1 u1 u2 v2 ((hO2C_o2 j1 j2).2 hqO2C).2)
      rwa [h4hb_symp_p2c (Φ := O2.phiY u1 u2) hc_u1u2 hq0] at h
    have hAt2_b := hAt2.2.2.2.2.2.2.1 u1 u2 v2 (f1PhaseToContact q) ((hRef2C.2.1 j1 j2).1 hq2C) hIn_u2v2
    have hLb2_a := hLb2.2.2 u1 v1 v2 (f1PhaseToContact q)
      ((h4hb_oop hO2 u1 v1).1 ((hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 hqO2C))) (by rw [← hP2]; exact (hRef2B.2.1 _ _).1 hq2B)
    have hLb2_b := hLb2.2.2 u1 u2 v2 (f1PhaseToContact q) ((hRef2C.2.1 j1 j2).1 hq2C) hIn_u2v2
    have hScale : (O2.cY u2 v2 (O2.phiY u1 u2 (f1PhaseToContact q)))⁻¹ * ((O2.cY u1 u2 (f1PhaseToContact q))⁻¹ * q.2 0) =
        (O2.cY v1 v2 (O2.phiY u1 v1 (f1PhaseToContact q)))⁻¹ * ((O2.cY u1 v1 (f1PhaseToContact q))⁻¹ * q.2 0) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv, hLb2_b, hLb2_a]
    have hL0 : (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q).2 0 =
        (O2.cY u1 u2 (f1PhaseToContact q))⁻¹ * q.2 0 := by simp [f1ContactSymplect, f1ContactToPhase, u1, u2, hR2C.2.1]
    have hR0 : (Φc1 q).2 0 = (O2.cY u1 v1 (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
    change f1ContactToPhase (O2.phiY u2 v2 (f1PhaseToContact (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)))
        ((O2.cY u2 v2 (f1PhaseToContact (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)))⁻¹ *
          (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q).2 0) =
      f1ContactToPhase (O2_B.phiY (p2B j1) (p2B j2) (f1PhaseToContact (Φc1 q)))
        ((O2_B.cY (p2B j1) (p2B j2) (f1PhaseToContact (Φc1 q)))⁻¹ * (Φc1 q).2 0)
    rw [hR2B.1, hR2B.2.1, hP1, hP2, hL0, hR0, hAt2_a.2, hAt2_b.2, hScale]
  have hMap_c1_Dov : Set.MapsTo Φc1 D_ov_tC D_ov_tB := fun q hq => by
    have hqD1 : q ∈ Dtgt1C := by have hq1 := hq.1; rw [hDovC_eq] at hq1; exact hq1.1.2
    have hqB_ut := hMap_c1_Ut hqD1
    have hSympB : f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2)) (Φc1 q) ∈ U_t2B := by
      rw [← hSymp2_comm q hq]; exact hUt2CM hq.2
    have hPh1C : opCompPhaseMap O1_C h2C i1 j1 q ∈ O1_C.OOp i1 i2 := hq.1.2.2.2.2.2.1
    have hPh1B_eq := ((hPhase3 i1 j1).2 q hqD1).1
    have hO1_m := hO1C_o2 i1 i2 hPh1C
    have hPh1C_symp : f1ContactSymplect (O1_C.phiY i1 i2) (O1_C.cY i1 i2) (opCompPhaseMap O1_C h2C i1 j1 q) ∈ U_s2 := by
      have h1 := h4hb_opCompPhaseMap_symp hO1C hO2C hArr2C hq.1.1 hq.1.2.1 hq.1.2.2.1 hq.1.2.2.2.1 hq.1.2.2.2.2.1
        (hgVsrc i1 j1 _ hq.1.2.1 hq.1.2.2.2.1) (hgVsrc i2 j2 _ hq.1.2.2.1 hq.1.2.2.2.2.1)
      rw [← h1]
      have h2 := ((hPhase3 i2 j2).2 _ (hUt2CS hq.2)).2
      rw [h2]; exact hUm2M (hUt2BM (hUt2CM hq.2))
    have hDovm_in : Φb1 (Φc1 q) ∈ D_ov_m := by
      refine ⟨⟨⟨⟨by dsimp only [Φb1, Φc1]; rw [hPh1B_eq]; exact hO1_m.1.1, hqB_ut.2⟩,
        by dsimp only [Φb1, Φc1]; rw [hPh1B_eq]; exact hO1_m.1.2⟩,
        by dsimp only [Φb1, Φc1]; rw [hPh1B_eq]; exact hO1_m.2⟩,
        ⟨by dsimp only [Φa1, Φb1, Φc1]; rw [← ((hPhase3 i1 j1).2 q hqD1).2]; exact ⟨hPh1C, hPh1C_symp⟩, ?_⟩⟩
      have h2 := h4hb_opCompPhaseMap_symp hO1B hO2B hc2.1 ((hO2C_o2 j1 j2).1 hq.1.1)
        hqB_ut.1.1.2.1
        (by have := (hUt2BS hSympB).1.2.1
            have hP := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j2))
              (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 ((hO2C_o2 j1 j2).1 hq.1.1)))
              ((h4hb_uop hO2B (p2B j1)).1 hqB_ut.1.1.1)
            rwa [hP] at this)
        hqB_ut.1.1.2.2.1
        (by have := (hUt2BS hSympB).1.2.2.1
            have hP := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j2))
              (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 ((hO2C_o2 j1 j2).1 hq.1.1)))
              ((h4hb_uop hO2B (p2B j1)).1 hqB_ut.1.1.1)
            rwa [hP] at this)
        hqB_ut.1.2
        (by have := (hUt2BS hSympB).2
            have hP := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j2))
              (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 ((hO2C_o2 j1 j2).1 hq.1.1)))
              ((h4hb_uop hO2B (p2B j1)).1 hqB_ut.1.1.1)
            rwa [hP] at this)
      rw [← h2]; exact hUt2BM hSympB
    exact ⟨⟨(hO2C_o2 j1 j2).1 hq.1.1, hqB_ut⟩, hDovm_in, hSympB⟩
  -- Step A: hOpComp.1 on O1_C → O1_B → O2_B
  have hD3m_sub : D3_m ⊆ D_ov_m := fun q hq => by
    have h := hD3mS hq; have hS := hD3sS (hD3mM hq)
    have hO2_1B := (hO1B.1.2.2.1 (p1B i1) (p1B i2) (p1B i3)).2.2.1 h.1.1.1
    have hO3_a := (hO1.1.2.2.2.1 t1 s1 s2 (r1C i3)).2.2.1 h.1.1.2
    have hO3_b := (hO1.1.2.2.2.1 t1 t2 s2 (r1C i3)).2.2.1 h.1.2
    have hO2_t1s1 := (hO1.1.2.2.1 t1 s1 s2).2.2.1 hO3_a
    exact ⟨⟨⟨⟨hO2_1B, ⟨(hO1B.1.2.1 _ _).2.2 hO2_1B, hO2_t1s1⟩, (hO1C.1.2.1 i1 i2).2.2 ((hO1C.1.2.2.1 i1 i2 i3).2.2.1 hS)⟩,
      hO3_a⟩, hO3_b⟩, ⟨(hO1C.1.2.2.1 i1 i2 i3).2.2.1 hS, hD3sM (hD3mM hq)⟩, hD3mM2 hq⟩
  have hD3tB_sub : D3_tB ⊆ D_ov_tB := fun q hq =>
    ⟨⟨(hO2B.1.2.2.1 (p2B j1) (p2B j2) (p2B j3)).2.2.1 (hD3tBS hq).1.1, (hD3tBS hq).2, (hD3m_sub (hD3tBM1 hq)).1.1.1.2⟩,
      hD3m_sub (hD3tBM1 hq), hD3tBM2 hq⟩
  have hD3tC_sub : D3_tC ⊆ D_ov_tC := fun q hq => by
    have h := hD3tCS hq
    refine ⟨?_, hD3tCM2 hq⟩
    rw [hDovC_eq]
    exact ⟨⟨(hO2C.1.2.2.1 j1 j2 j3).2.2.1 h.1, (hO2C.1.2.1 j1 j2).2.2 ((hO2C.1.2.2.1 j1 j2 j3).2.2.1 h.1),
      h.2.1, h.2.2.2.2.1, (hO1C.1.2.1 i1 i2).2.2 ((hO1C.1.2.2.1 i1 i2 i3).2.2.1 h.2.2.2.2.2.2.2)⟩,
      (hO1C.1.2.2.1 i1 i2 i3).2.2.1 h.2.2.2.2.2.2.2, hUt2CS (hD3tCM2 hq)⟩
  have hStepA := hOpComp.1
    (O1_C.UOp i1) U_s2 U_m1 U_m2 U_t1B U_t2B
    D_ov_s D_ov_m D_ov_tB D3_s D3_m D3_tB
    Φa1 Φa2 Φb1 Φb2
    (f1ContactSymplect (O1_C.phiY i1 i2) (O1_C.cY i1 i2))
    (f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)))
    (f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2)))
    (O1.phiOp t1 s1) (O1.phiOp t2 s2) (c2.kOp (p1B i1) (p2B j1)) (c2.kOp (p1B i2) (p2B j2))
    (O1_C.phiOp i1 i2) (O1_B.phiOp (p1B i1) (p1B i2)) (O2_B.phiOp (p2B j1) (p2B j2))
    dS12 dS23 dS13 (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2)) T23 T13
    (O1_C.COp i1 i2 i3) (O1_B.COp (p1B i1) (p1B i2) (p1B i3)) (O2_B.COp (p2B j1) (p2B j2) (p2B j3))
    (hO1C.1.1 i1).1 (hO1C.1.1 i1).2 hUs2o hUs2c hUm1o hUm1c hUm2o hUm2c hUt1Bo hUt1Bc hUt2Bo hUt2Bc
    hDovso hDovsc (fun _ h => (hO1C.1.2.1 i1 i2).2.2 h.1)
    hDovmo hDovmc (fun _ h => h.1.1.1.2)
    hDovtBo hDovtBc (fun _ h => h.1.2)
    hD3so hD3sc (fun _ h => ⟨(hO1C.1.2.2.1 i1 i2 i3).2.2.1 (hD3sS h), hD3sM h⟩)
    hD3mo hD3mc hD3m_sub hD3tBo hD3tBc hD3tB_sub
    (fun _ h => h.2) hUm2M (fun _ h => h.2) hUt2BM
    (fun _ h => h.2) (fun _ h => h.2.2) (fun _ h => h.2.2)
    (fun _ h => h.2.1) (fun _ h => h.2.1) hD3mM hD3tBM1 hD3tBM2 (fun _ h => hUt2BM (hD3tBM2 h))
    ((h4hb_symp_contOn hO1 t1 s1).mono fun _ h => h.1.2) (fun _ _ c hc => h4hb_symp_smul _ _ hc)
    ((h4hb_symp_contOn hO1 t2 s2).mono fun _ h => (hUm2S h).2) (fun _ _ c hc => h4hb_symp_smul _ _ hc)
    (hDt2B.2.2.1.mono hUt2BS) (fun q hq c hc => hDt2B.2.2.2 q (hUt2BS hq) c hc)
    ((h4hb_symp_contOn hO1B (p1B i1) (p1B i2)).mono fun _ h => h.1.1.1.1) (fun _ _ c hc => h4hb_symp_smul _ _ hc)
    (h4hb_sheaf_mono (hRef1C.1 i1).2.2 (fun _ h => h.1.2) (hO1.2.1 t1 s1))
    (h4hb_sheaf_mono (hUs2S.trans (hRef1C.1 i2).2.2) (fun _ h => (hUm2S h).2) (hO1.2.1 t2 s2))
    (h4hb_sheaf_mono (fun _ h => h.1.1) (fun _ h => h.1.1) (hc2.2.2.2.2.1 (p1B i1) (p2B j1)))
    (h4hb_sheaf_mono (fun _ h => (hUm2S h).1) (fun _ h => (hUt2BS h).1) (hc2.2.2.2.2.1 (p1B i2) (p2B j2)))
    (h4hb_sheaf_mono hUs2S (fun _ h => h.1) (hO1C.2.1 i1 i2))
    (h4hb_sheaf_mono (fun _ h => (hUm2S h).1) (fun _ h => h.1.1.1.1) (hO1B.2.1 (p1B i1) (p1B i2)))
    (h4hb_sheaf_mono (fun _ h => (hUt2BS h).1.1) (fun _ h => h.1.1) (hO2B.2.1 (p2B j1) (p2B j2)))
    (h4hb_unit_mono (U := O1.O3Op t1 s1 s2 ∩ O1.O3Op t1 t2 s2) hDovmo hDovmc (fun _ h => ⟨h.1.1.2, h.1.2⟩) (hB1.1 hO1 t1 t2 t1 s1 s2 s1).1)
    hdS23 hdS13
    (let hT := hc2.2.2.2.2.2.1 (p1B i1) (p1B i2) (p2B j1) (p2B j2)
     h4hb_unit_mono hDovtBo hDovtBc hDovtB_sub ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩)
    hT23 hT13
    (h4hb_zAn_mono hD3so hD3sc hD3sS (hO1C.1.2.2.2.2.2.2.2.1 i1 i2 i3).1)
    (h4hb_zAn_mono hD3mo hD3mc (fun _ h => (hD3mS h).1.1.1) (hO1B.1.2.2.2.2.2.2.2.1 (p1B i1) (p1B i2) (p1B i3)).1)
    (h4hb_zAn_mono hD3tBo hD3tBc (fun _ h => (hD3tBS h).1.1) (hO2B.1.2.2.2.2.2.2.2.1 (p2B j1) (p2B j2) (p2B j3)).1)
    (fun V_s V_m hVso hVsc hVsS hVmo hVmc hVmS hM m' P hP => by
      have hM_O1 : Set.MapsTo (fun q => Φa2 (f1ContactSymplect (O1.phiY t1 t2) (O1.cY t1 t2) q)) V_m V_s := fun q hq => by
        have hq1B := (h4hb_oop hO1B _ _).1 (hVmS hq).1.1.1.1
        have hR := hRef1B.2.2.2.2.2.2.1 (p1B i1) (p1B i2) (f1PhaseToContact q) hq1B
        have hEq : f1ContactSymplect (O1.phiY t1 t2) (O1.cY t1 t2) q =
            f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)) q := by
          simp only [f1ContactSymplect, t1, t2, hR.1, hR.2.1]
        dsimp only; rw [hEq]; exact hM hq
      have hBase := (hB1.1 hO1 t1 t2 t1 s1 s2 s1).2.1 V_s V_m hVso hVsc (hVsS.trans (hUs2S.trans (hRef1C.1 i2).2.2))
        hVmo hVmc (fun _ h => ⟨(hVmS h).1.1.2, (hVmS h).1.2⟩) hM_O1 m' P hP
      let V_s1 := {q ∈ O1_C.OOp i1 i2 | f1ContactSymplect (O1_C.phiY i1 i2) (O1_C.cY i1 i2) q ∈ V_s}
      have hVs1o : IsOpen V_s1 := (h4hb_symp_contOn hO1C i1 i2).isOpen_inter_preimage (hO1C.1.2.1 i1 i2).1 hVso
      have hVs1c : f1IsConic V_s1 := fun q hq c hc =>
        ⟨(hO1C.1.2.1 i1 i2).2.1 q hq.1 c hc,
         by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ V_s; rw [h4hb_symp_smul _ _ hc]; exact hVsc _ hq.2 c hc⟩
      have hEq1 : f1ZEqOn V_s1 (O1_C.phiOp i1 i2 P) (O1.phiOp s1 s2 P) :=
        hRef1C.2.2.2.2.2.2.2.2.2.1 i1 i2 V_s V_s1 m' P hVso hVsc (hVsS.trans hUs2S) hVs1o hVs1c
          (fun _ h => h.1) (fun _ h => h.2) hP
      have hMap1 : Set.MapsTo Φa1 V_m V_s1 := fun q hq =>
        ⟨(hVmS hq).2.1.1, by rw [← hSymp1_comm q (hVmS hq)]; exact hM hq⟩
      have hL1 := (hO1.2.1 t1 s1 V_s1 V_m hVs1o hVs1c (fun _ h => (hRef1C.1 i1).2.2 ((hO1C.1.2.1 i1 i2).2.2 h.1))
        hVmo hVmc (fun _ h => (hVmS h).1.1.1.2.1.2) hMap1).1 _ _ hEq1
      let V_m2 := {q ∈ U_m2 | Φa2 q ∈ V_s}
      have hVm2o : IsOpen V_m2 := ((h4hb_symp_contOn hO1 t2 s2).mono fun _ h => (hUm2S h).2).isOpen_inter_preimage hUm2o hVso
      have hVm2c : f1IsConic V_m2 := fun q hq c hc =>
        ⟨hUm2c q hq.1 c hc, by show Φa2 (q.1, c • q.2) ∈ V_s; dsimp only [Φa2]; rw [h4hb_symp_smul _ _ hc]; exact hVsc _ hq.2 c hc⟩
      have hP2_an : f1ZIsAnalytic m' V_m2 (O1.phiOp t2 s2 P) :=
        ((hO1.2.1 t2 s2 V_s V_m2 hVso hVsc (hVsS.trans (hUs2S.trans (hRef1C.1 i2).2.2))
          hVm2o hVm2c (fun _ h => (hUm2S h.1).2) (fun _ h => h.2)).2.2.2.2.1 m' P hP).1
      have hEq2 : f1ZEqOn V_m (O1_B.phiOp (p1B i1) (p1B i2) (O1.phiOp t2 s2 P)) (O1.phiOp t1 t2 (O1.phiOp t2 s2 P)) :=
        hRef1B.2.2.2.2.2.2.2.2.2.1 (p1B i1) (p1B i2) V_m2 V_m m' _ hVm2o hVm2c (fun _ h => (hUm2S h.1).1)
          hVmo hVmc (fun _ h => (hVmS h).1.1.1.1) (fun q hq => ⟨(hVmS hq).2.2, hM hq⟩) hP2_an
      intro d q hq
      rw [hL1 d q hq, hBase d q hq, h4hb_zEq_g5Ad_congr hVmo m' hEq2 d q hq])
    (fun V_m V_t hVmo hVmc hVmS hVto hVtc hVtS hM m' P hP =>
      (hc2.2.2.2.2.2.1 (p1B i1) (p1B i2) (p2B j1) (p2B j2)).2.2.2.2 V_m V_t hVmo hVmc
        (fun _ h => (hUm2S (hVmS h)).1) hVto hVtc (hVtS.trans hDovtB_sub) hM m' P hP)
    hAsS hAsB
  -- Step B: hOpComp.1 on O1_C → O2_B → O2_C
  have hStepB := hOpComp.1
    (O1_C.UOp i1) U_s2 U_t1B U_t2B Dtgt1C U_t2C
    D_ov_s D_ov_tB D_ov_tC D3_s D3_tB D3_tC
    (Φa1 ∘ Φb1) (Φa2 ∘ Φb2) Φc1 Φc2
    (f1ContactSymplect (O1_C.phiY i1 i2) (O1_C.cY i1 i2))
    (f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2)))
    (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2))
    (c2.kOp (p1B i1) (p2B j1) ∘ O1.phiOp t1 s1) (c2.kOp (p1B i2) (p2B j2) ∘ O1.phiOp t2 s2)
    (O2.phiOp u1 v1) (O2.phiOp u2 v2)
    (O1_C.phiOp i1 i2) (O2_B.phiOp (p2B j1) (p2B j2)) (O2_C.phiOp j1 j2)
    (f1ZProd 0 0 (c2.kOp (p1B i1) (p2B j1) dS12) (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2)))
    (f1ZProd 0 0 (c2.kOp (p1B i2) (p2B j2) dS23) T23)
    (f1ZProd 0 0 (c2.kOp (p1B i1) (p2B j1) dS13) T13)
    dT12 dT23 dT13
    (O1_C.COp i1 i2 i3) (O2_B.COp (p2B j1) (p2B j2) (p2B j3)) (O2_C.COp j1 j2 j3)
    (hO1C.1.1 i1).1 (hO1C.1.1 i1).2 hUs2o hUs2c hUt1Bo hUt1Bc hUt2Bo hUt2Bc hDt1C.1 hDt1C.2.1 hUt2Co hUt2Cc
    hDovso hDovsc (fun _ h => (hO1C.1.2.1 i1 i2).2.2 h.1)
    hDovtBo hDovtBc (fun _ h => h.1.2)
    hDovtCo hDovtCc (fun _ h => by have h1 := h.1; rw [hDovC_eq] at h1; exact h1.1.2)
    hD3so hD3sc (fun _ h => ⟨(hO1C.1.2.2.1 i1 i2 i3).2.2.1 (hD3sS h), hD3sM h⟩)
    hD3tBo hD3tBc hD3tB_sub hD3tCo hD3tCc hD3tC_sub
    (fun _ h => h.2.2) (fun _ h => hUm2M (hUt2BM h)) hMap_c1_Ut hUt2CM
    (fun _ h => h.2) (fun _ h => h.2.2) (fun _ h => h.2)
    (fun _ h => h.2.1.2.1) hMap_c1_Dov (fun _ h => hD3mM (hD3tBM1 h)) hD3tCM1 hD3tCM2 (fun _ h => hUt2CM (hD3tCM2 h))
    (((h4hb_symp_contOn hO1 t1 s1).mono fun _ h => h.1.2).comp (hDt1B.2.2.1.mono fun _ h => h.1) (fun _ h => h.2))
    (fun q hq c hc => by dsimp only [Function.comp_apply, Φa1, Φb1]; rw [hDt1B.2.2.2 q hq.1 c hc, h4hb_symp_smul _ _ hc])
    (((h4hb_symp_contOn hO1 t2 s2).mono fun _ h => (hUm2S h).2).comp (hDt2B.2.2.1.mono hUt2BS) hUt2BM)
    (fun q hq c hc => by dsimp only [Function.comp_apply, Φa2, Φb2]; rw [hDt2B.2.2.2 q (hUt2BS hq) c hc, h4hb_symp_smul _ _ hc])
    ((h4hb_symp_contOn hO2 u2 v2).mono fun _ h => (hO2C_ph j2).1 (hUt2CS h).1) (fun _ _ c hc => h4hb_symp_smul _ _ hc)
    ((h4hb_symp_contOn hO2B (p2B j1) (p2B j2)).mono fun _ h => h.1.1) (fun _ _ c hc => h4hb_symp_smul _ _ hc)
    hStepA.1
    (h4hb_sheaf_comp hUm2o hUm2c hUt2BM ((h4hb_symp_contOn hO1 t2 s2).mono fun _ h => (hUm2S h).2)
      (fun _ _ c hc => h4hb_symp_smul _ _ hc)
      (h4hb_sheaf_mono (hUs2S.trans (hRef1C.1 i2).2.2) (fun _ h => (hUm2S h).2) (hO1.2.1 t2 s2))
      (h4hb_sheaf_mono (fun _ h => (hUm2S h).1) (fun _ h => (hUt2BS h).1) (hc2.2.2.2.2.1 (p1B i2) (p2B j2))))
    (h4hb_sheaf_mono (fun _ h => (hRef2B.1 (p2B j1)).2.2 h.1.1.1) (fun _ h => (hO2C_ph j1).1 h.1) (hO2.2.1 u1 v1))
    (h4hb_sheaf_mono (fun _ h => (hRef2B.1 (p2B j2)).2.2 (hUt2BS h).1.1) (fun _ h => (hO2C_ph j2).1 (hUt2CS h).1) (hO2.2.1 u2 v2))
    (h4hb_sheaf_mono hUs2S (fun _ h => h.1) (hO1C.2.1 i1 i2))
    (h4hb_sheaf_mono (fun _ h => (hUt2BS h).1.1) (fun _ h => h.1.1) (hO2B.2.1 (p2B j1) (p2B j2)))
    (h4hb_sheaf_mono (fun _ h => (hUt2CS h).1) (fun _ h => h.1.1) (hO2C.2.1 j1 j2))
    hStepA.2.1
    (h4hb_unitary_comp hF1 hUm2o hUm2c hUt2Bo hUt2Bc hUt2BM
      (h4hb_sheaf_mono (fun _ h => (hUm2S h).1) (fun _ h => (hUt2BS h).1) (hc2.2.2.2.2.1 (p1B i2) (p2B j2))) hdS23 hT23)
    (h4hb_unitary_comp hF1 hD3mo hD3mc hD3tBo hD3tBc hD3tBM1
      (h4hb_sheaf_mono (fun _ h => (hO1B.1.2.1 _ _).2.2 ((hO1B.1.2.2.1 _ _ _).2.2.1 (hD3mS h).1.1.1))
        (fun _ h => (hD3tBS h).2.1) (hc2.2.2.2.2.1 (p1B i1) (p2B j1))) hdS13 hT13)
    (h4hb_unit_mono hDovtCo hDovtCc (fun _ h => (hO2C_o2 j1 j2).2 h.1.1) (hB1.1 hO2 u1 u2 u1 v1 v2 v1).1)
    hdT23 hdT13
    (h4hb_zAn_mono hD3so hD3sc hD3sS (hO1C.1.2.2.2.2.2.2.2.1 i1 i2 i3).1)
    (h4hb_zAn_mono hD3tBo hD3tBc (fun _ h => (hD3tBS h).1.1) (hO2B.1.2.2.2.2.2.2.2.1 (p2B j1) (p2B j2) (p2B j3)).1)
    (h4hb_zAn_mono hD3tCo hD3tCc (fun _ h => (hD3tCS h).1) (hO2C.1.2.2.2.2.2.2.2.1 j1 j2 j3).1)
    (fun V_s V_m hVso hVsc hVsS hVmo hVmc hVmS hM m' P hP =>
      hStepA.2.2.1 V_s V_m hVso hVsc hVsS hVmo hVmc hVmS hM (fun _ h => hUt2BM (hVmS h).2.2)
        (fun q hq => by
          have hqB := hVmS hq
          have hP2c := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j2))
            (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 hqB.1.1))
            ((h4hb_uop hO2B (p2B j1)).1 hqB.1.2.1.1.1)
          have h2 := hUt2BS hqB.2.2
          exact h4hb_opCompPhaseMap_symp hO1B hO2B hc2.1 hqB.1.1 hqB.1.2.1.1.2.1
            (by rw [← hP2c]; exact h2.1.2.1) hqB.1.2.1.1.2.2.1
            (by rw [← hP2c]; exact h2.1.2.2.1) hqB.1.2.1.2 (by rw [← hP2c]; exact h2.2)) m' P hP)
    (fun V_m V_t hVmo hVmc hVmS hVto hVtc hVtS hM m' P hP => by
      have hM_O2 : Set.MapsTo (fun q => Φc2 (f1ContactSymplect (O2.phiY u1 u2) (O2.cY u1 u2) q)) V_t V_m := fun q hq => by
        have hq2C := (h4hb_oop hO2C j1 j2).1 (hVtS hq).1.1
        have hR := hRef2C.2.2.2.2.2.2.1 j1 j2 (f1PhaseToContact q) hq2C
        have hEq : f1ContactSymplect (O2.phiY u1 u2) (O2.cY u1 u2) q =
            f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q := by
          simp only [f1ContactSymplect, u1, u2, hR.1, hR.2.1]
        dsimp only; rw [hEq]; exact hM hq
      have hBase := (hB1.1 hO2 u1 u2 u1 v1 v2 v1).2.1 V_m V_t hVmo hVmc (fun _ h => (hRef2B.1 (p2B j2)).2.2 (hUt2BS (hVmS h)).1.1)
        hVto hVtc (fun _ h => (hO2C_o2 j1 j2).2 (hVtS h).1.1) hM_O2 m' P hP
      let V_m1 := {q ∈ O2_B.OOp (p2B j1) (p2B j2) | f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2)) q ∈ V_m}
      have hVm1o : IsOpen V_m1 := (h4hb_symp_contOn hO2B (p2B j1) (p2B j2)).isOpen_inter_preimage (hO2B.1.2.1 _ _).1 hVmo
      have hVm1c : f1IsConic V_m1 := fun q hq c hc =>
        ⟨(hO2B.1.2.1 _ _).2.1 q hq.1 c hc,
         by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ V_m; rw [h4hb_symp_smul _ _ hc]; exact hVmc _ hq.2 c hc⟩
      have hEq1 : f1ZEqOn V_m1 (O2_B.phiOp (p2B j1) (p2B j2) P) (O2.phiOp v1 v2 P) :=
        hRef2B.2.2.2.2.2.2.2.2.2.1 (p2B j1) (p2B j2) V_m V_m1 m' P hVmo hVmc (fun _ h => (hUt2BS (hVmS h)).1.1)
          hVm1o hVm1c (fun _ h => h.1) (fun _ h => h.2) hP
      have hMap1 : Set.MapsTo Φc1 V_t V_m1 := fun q hq =>
        ⟨(hO2C_o2 j1 j2).1 (hVtS hq).1.1, by rw [← hSymp2_comm q (hVtS hq)]; exact hM hq⟩
      have hL1 := (hO2.2.1 u1 v1 V_m1 V_t hVm1o hVm1c (fun _ h => (hRef2B.1 (p2B j1)).2.2 ((hO2B.1.2.1 _ _).2.2 h.1))
        hVto hVtc (fun _ h => (hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 (hVtS h).1.1)) hMap1).1 _ _ hEq1
      let V_t2 := {q ∈ U_t2C | Φc2 q ∈ V_m}
      have hVt2o : IsOpen V_t2 := ((h4hb_symp_contOn hO2 u2 v2).mono fun _ h => (hO2C_ph j2).1 (hUt2CS h).1).isOpen_inter_preimage hUt2Co hVmo
      have hVt2c : f1IsConic V_t2 := fun q hq c hc =>
        ⟨hUt2Cc q hq.1 c hc, by show Φc2 (q.1, c • q.2) ∈ V_m; dsimp only [Φc2]; rw [h4hb_symp_smul _ _ hc]; exact hVmc _ hq.2 c hc⟩
      have hP2_an : f1ZIsAnalytic m' V_t2 (O2.phiOp u2 v2 P) :=
        ((hO2.2.1 u2 v2 V_m V_t2 hVmo hVmc (fun _ h => (hRef2B.1 (p2B j2)).2.2 (hUt2BS (hVmS h)).1.1)
          hVt2o hVt2c (fun _ h => (hO2C_ph j2).1 (hUt2CS h.1).1) (fun _ h => h.2)).2.2.2.2.1 m' P hP).1
      have hEq2 : f1ZEqOn V_t (O2_C.phiOp j1 j2 (O2.phiOp u2 v2 P)) (O2.phiOp u1 u2 (O2.phiOp u2 v2 P)) :=
        hRef2C.2.2.2.2.2.2.2.2.2.1 j1 j2 V_t2 V_t m' _ hVt2o hVt2c (fun _ h => (hUt2CS h.1).1)
          hVto hVtc (fun _ h => (hVtS h).1.1) (fun q hq => ⟨(hVtS hq).2, hM hq⟩) hP2_an
      intro d q hq
      rw [hL1 d q hq, hBase d q hq, h4hb_zEq_g5Ad_congr hVto m' hEq2 d q hq])
    hStepA.2.2.2 hAsT
  refine ⟨h4hb_sheaf_congr (fun q hq => ((hPhase3 i1 j1).2 q hq).2) hStepB.1,
    hStepB.2.1,
    fun V_s V_t hVso hVsc hVsS hVto hVtc hVtS hM m' P hP =>
      hStepB.2.2.1 V_s V_t hVso hVsc hVsS hVto hVtc hVtS
        (fun q hq => by
          have hq2 := hUt2CS (hVtS hq).2
          have hEq := ((hPhase3 i2 j2).2 _ hq2).2
          show Φa2 (Φb2 (Φc2 (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q))) ∈ V_s
          dsimp only [Φa2, Φb2, Φc2]; rw [← hEq]; exact hM hq)
        (fun q hq => hUt2CM (hVtS hq).2)
        (fun q hq => hSymp2_comm q (hVtS hq)) m' P hP,
    hStepB.2.2.2⟩

private lemma h4hb_c2C_op_clauses123 {Lam : ℂ} {ι κ γ δ : Type} {m n : ℕ} [Fintype γ] [Fintype δ]
    (hB1 : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hOpComp : T_h_4c2c_op_composition_and_mixed_conjugation_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1)
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {O1_B : IndependentOperatorTuple γ} {O2_B : IndependentOperatorTuple δ}
    {O1_C : IndependentOperatorTuple (Fin m)} {O2_C : IndependentOperatorTuple (Fin n)}
    {r1B : γ → ι} {r2B : δ → κ} {r1C : Fin m → ι} {r2C : Fin n → κ}
    {p1B : Fin m → γ} {p2B : Fin n → δ}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {c2 : OpPhysicalComparison γ δ} {h2C : CalibratedAffineHom (Fin m) (Fin n)}
    {bsrc : MPt → γ → H3ModQ → Prop} {btgt : MPt → δ → H3ModQ → Prop}
    {α₂ β₂ : Type} [Fintype α₂] [Fintype β₂]
    {B1 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂) (fun _ => O1_B) (fun _ => (0 : MPt)) bsrc}
    {B2 : H1SlitProjectiveCalibrationAtlasV1 (α := β₂) (fun _ => O2_B) (fun _ => c2.affHom.base 0) btgt}
    (hO1 : IsIndependentOperatorObjectV2 Lam O1) (hO2 : IsIndependentOperatorObjectV2 Lam O2)
    (hO1B : IsIndependentOperatorObjectV2 Lam O1_B) (hO2B : IsIndependentOperatorObjectV2 Lam O2_B)
    (hO1C : IsIndependentOperatorObjectV2 Lam O1_C) (hO2C : IsIndependentOperatorObjectV2 Lam O2_C)
    (hRef1B : IsOpFiniteRefinementV2 O1 O1_B r1B) (hRef2B : IsOpFiniteRefinementV2 O2 O2_B r2B)
    (hRef1C : IsOpFiniteRefinementV2 O1 O1_C r1C) (hRef2C : IsOpFiniteRefinementV2 O2 O2_C r2C)
    (hc2 : IsRootedOpPhysicalComparisonV1 O1_B O2_B rho E phi psi c2 B1 B2)
    (hArr2C : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine O1_C) (opToCalibratedAffine O2_C) rho E phi psi h2C c2.spin)
    (hO1C_sub : ∀ a, O1_C.UY a ⊆ O1.OY (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (O1.phiY (r1C a) (r1B (p1B a))) (O1_C.UY a) (O1_B.UY (p1B a) ∩ c2.affHom.Vsrc (p1B a)))
    (hO1C_ph : ∀ a, O1_C.UOp a ⊆ O1.OOp (r1C a) (r1B (p1B a)) ∧
      Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a) (r1B (p1B a))) (O1.cY (r1C a) (r1B (p1B a))))
        (O1_C.UOp a) (O1_B.UOp (p1B a)))
    (hO2C_ph : ∀ b, O2_C.UOp b ⊆ O2.OOp (r2C b) (r2B (p2B b)) ∧
      Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b) (r2B (p2B b))) (O2.cY (r2C b) (r2B (p2B b))))
        (O2_C.UOp b) (O2_B.UOp (p2B b)))
    (hO1C_o2 : ∀ a1 a2, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
      (O1_C.OOp a1 a2) (O1_B.OOp (p1B a1) (p1B a2) ∩
        O1.O3Op (r1B (p1B a1)) (r1C a1) (r1C a2) ∩ O1.O3Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
    (hO1C_o3 : ∀ a1 a2 a3, Set.MapsTo (f1ContactSymplect (O1.phiY (r1C a1) (r1B (p1B a1))) (O1.cY (r1C a1) (r1B (p1B a1))))
      (O1_C.O3Op a1 a2 a3) (O1_B.O3Op (p1B a1) (p1B a2) (p1B a3) ∩
        O1.O4Op (r1B (p1B a1)) (r1C a1) (r1C a2) (r1C a3) ∩
        O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2) (r1C a3) ∩
        O1.O4Op (r1B (p1B a1)) (r1B (p1B a2)) (r1B (p1B a3)) (r1C a3)))
    (hO2C_o2 : ∀ b1 b2, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
        (O2_C.OOp b1 b2) (O2_B.OOp (p2B b1) (p2B b2)) ∧
      O2_C.OOp b1 b2 ⊆ O2.O3Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) ∩ O2.O3Op (r2C b1) (r2C b2) (r2B (p2B b2)))
    (hO2C_o3 : ∀ b1 b2 b3, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))))
        (O2_C.O3Op b1 b2 b3) (O2_B.O3Op (p2B b1) (p2B b2) (p2B b3)) ∧
      O2_C.O3Op b1 b2 b3 ⊆ O2.O4Op (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) (r2B (p2B b3)) ∩
        O2.O4Op (r2C b1) (r2C b2) (r2B (p2B b2)) (r2B (p2B b3)) ∩
        O2.O4Op (r2C b1) (r2C b2) (r2C b3) (r2B (p2B b3)))
    (hPhase3 : ∀ u v, Set.MapsTo (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))))
        (opCompDtgt O1_C O2_C h2C u v) (opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v)) ∧
      ∀ q ∈ opCompDtgt O1_C O2_C h2C u v,
        opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
          (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q) =
          f1ContactSymplect (O1.phiY (r1C u) (r1B (p1B u))) (O1.cY (r1C u) (r1B (p1B u)))
            (opCompPhaseMap O1_C h2C u v q) ∧
        opCompPhaseMap O1_C h2C u v q =
          f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
            (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v)
              (f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q)))
    (hgVsrc : ∀ u v y2, y2 ∈ h2C.Vtgt v → AtlasInChart O1_C.OY (h2C.fInv (v, y2)) u →
      atlasCoord O1_C.phiY (h2C.fInv (v, y2)) u ∈ h2C.Vsrc u) :
    let kOp2 : Fin m → Fin n → F1ZSym → F1ZSym := fun a b =>
      O2.phiOp (r2C b) (r2B (p2B b)) ∘ c2.kOp (p1B a) (p2B b) ∘ O1.phiOp (r1B (p1B a)) (r1C a)
    let TOp2 : Fin m → Fin m → Fin n → Fin n → F1ZSym := fun a1 a2 b1 b2 =>
      let dS := f1ZProd 0 0 (O1.COp (r1B (p1B a1)) (r1C a1) (r1C a2))
        (f1ZAdjoint 0 (O1.COp (r1B (p1B a1)) (r1B (p1B a2)) (r1C a2)))
      let dT := f1ZProd 0 0 (O2.COp (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)))
        (f1ZAdjoint 0 (O2.COp (r2C b1) (r2C b2) (r2B (p2B b2))))
      f1ZProd 0 0 (O2.phiOp (r2C b1) (r2B (p2B b1)) (f1ZProd 0 0 (c2.kOp (p1B a1) (p2B b1) dS)
        (c2.TOp (p1B a1) (p1B a2) (p2B b1) (p2B b2)))) dT
    (∀ i j, f1IsSheafLocalOpMap (O1_C.UOp i) (opCompDtgt O1_C O2_C h2C i j)
      (kOp2 i j) (opCompPhaseMap O1_C h2C i j)) ∧
    (∀ i1 i2 j1 j2,
      let Dov := opCompDov O1_C O2_C h2C i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp2 i1 i2 j1 j2) ∧ f1FirstUnitClass Dov (TOp2 i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp2 i1 i2 j1 j2)) (TOp2 i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp2 i1 i2 j1 j2) (f1ZAdjoint 0 (TOp2 i1 i2 j1 j2))) f1ZOne ∧
      ∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ O1_C.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1_C h2C i2 j2
          (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (kOp2 i1 j1 (O1_C.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp2 i1 i2 j1 j2) (O2_C.phiOp j1 j2 (kOp2 i2 j2 P)))
              (f1ZAdjoint 0 (TOp2 i1 i2 j1 j2)))) ∧
    (∀ i1 i2 i3 j1 j2 j3,
      let D3 := opCompD3 O1_C O2_C h2C i1 i2 i3 j1 j2 j3
      f1ZEqOn D3 (f1ZProd 0 0 (f1ZProd 0 0 (TOp2 i1 i2 j1 j2) (O2_C.phiOp j1 j2 (TOp2 i2 i3 j2 j3)))
          (O2_C.COp j1 j2 j3))
        (f1ZProd 0 0 (kOp2 i1 j1 (O1_C.COp i1 i2 i3)) (TOp2 i1 i3 j1 j3))) := by
  intro kOp2 TOp2
  have hAt1 := h4hb_at hO1; have hLb1 := h4hb_lb hO1
  have hAt2 := h4hb_at hO2; have hLb2 := h4hb_lb hO2
  have hMapV : ∀ u v q, q ∈ opCompDtgt O1_C O2_C h2C u v →
      let qB := f1ContactSymplect (O2.phiY (r2C v) (r2B (p2B v))) (O2.cY (r2C v) (r2B (p2B v))) q
      qB ∈ {r ∈ opCompDtgt O1_B O2_B c2.affHom (p1B u) (p2B v) |
        atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, f1PhaseToContact r)) (p1B u) ∈ c2.affHom.Vsrc (p1B u)} ∧
      opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v) qB ∈ O1_B.UOp (p1B u) ∩ O1.OOp (r1B (p1B u)) (r1C u) ∧
      f1ContactSymplect (O1.phiY (r1B (p1B u)) (r1C u)) (O1.cY (r1B (p1B u)) (r1C u))
        (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v) qB) = opCompPhaseMap O1_C h2C u v q := by
    intro u v q hq qB
    have hqB := (hPhase3 u v).1 hq
    have hPh := (hPhase3 u v).2 q hq
    have h1 : f1PhaseToContact (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v) qB) =
        atlasCoord O1_B.phiY (c2.affHom.fInv (p2B v, f1PhaseToContact qB)) (p1B u) :=
      h4hb_recovers _ ((h4hb_uop hO1B (p1B u)).1 hqB.2.2.2)
    have h2 : f1PhaseToContact (opCompPhaseMap O1_B c2.affHom (p1B u) (p2B v) qB) =
        O1.phiY (r1C u) (r1B (p1B u)) (f1PhaseToContact (opCompPhaseMap O1_C h2C u v q)) := by
      rw [hPh.1]
      exact h4hb_symp_p2c (Φ := O1.phiY (r1C u) (r1B (p1B u)))
        (h4hb_c_ne hAt1 hLb1 ((hO1C_sub u).1 ((h4hb_uop hO1C u).2 hq.2.2.2))) ((h4hb_uop hO1C u).1 hq.2.2.2)
    exact ⟨⟨hqB, by rw [← h1, h2]; exact ((hO1C_sub u).2 ((h4hb_uop hO1C u).2 hq.2.2.2)).2⟩,
      ⟨hqB.2.2.2, by rw [hPh.1]; exact (h4hb_oop hO1 (r1C u) (r1B (p1B u))).2 ((hO1C_ph u).1 hq.2.2.2)⟩, hPh.2.symm⟩
  -- Call 1 helper giving Clauses (1) & (2) for any (i1, i2, j1, j2)
  have hCall1 : ∀ i1 i2 j1 j2,
      f1IsSheafLocalOpMap (O1_C.UOp i1) (opCompDtgt O1_C O2_C h2C i1 j1) (kOp2 i1 j1) (opCompPhaseMap O1_C h2C i1 j1) ∧
      g5IsNormalizedUnitary (opCompDov O1_C O2_C h2C i1 i2 j1 j2) (TOp2 i1 i2 j1 j2) ∧
      (∀ V_src V_tgt, IsOpen V_src → f1IsConic V_src → V_src ⊆ O1_C.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opCompDov O1_C O2_C h2C i1 i2 j1 j2 →
        Set.MapsTo (fun q => opCompPhaseMap O1_C h2C i2 j2
          (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (kOp2 i1 j1 (O1_C.phiOp i1 i2 P))
            (g5Ad (TOp2 i1 i2 j1 j2) m (O2_C.phiOp j1 j2 (kOp2 i2 j2 P)))) := by
    intro i1 i2 j1 j2
    set s2 := r1C i2; set t2 := r1B (p1B i2)
    let U_m2 := {q ∈ O1_B.UOp (p1B i2) ∩ O1.OOp t2 s2 | f1ContactSymplect (O1.phiY t2 s2) (O1.cY t2 s2) q ∈ O1_C.UOp i2}
    let Dtgt2B := {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i2) (p2B j2) |
      atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j2, f1PhaseToContact q)) (p1B i2) ∈ c2.affHom.Vsrc (p1B i2)}
    let U_t2B := {q ∈ Dtgt2B | opCompPhaseMap O1_B c2.affHom (p1B i2) (p2B j2) q ∈ U_m2}
    have hDt2B := h4hb_dtgtV_oc hO1B hO2B hc2.1 (p1B i2) (p2B j2)
    have hDt2C_eq : opCompDtgt O1_C O2_C h2C i2 j2 = {q ∈ opCompDtgt O1_C O2_C h2C i2 j2 |
        atlasCoord O1_C.phiY (h2C.fInv (j2, f1PhaseToContact q)) i2 ∈ h2C.Vsrc i2} :=
      Set.ext fun q => ⟨fun hq => ⟨hq, hgVsrc i2 j2 _ hq.2.1 hq.2.2.1⟩, fun hq => hq.1⟩
    have hDt2C := h4hb_dtgtV_oc hO1C hO2C hArr2C i2 j2; rw [← hDt2C_eq] at hDt2C
    have hUm2o : IsOpen U_m2 :=
      ((h4hb_symp_contOn hO1 t2 s2).mono Set.inter_subset_right).isOpen_inter_preimage
        ((hO1B.1.1 _).1.inter (hO1.1.2.1 t2 s2).1) (hO1C.1.1 i2).1
    have hUm2c : f1IsConic U_m2 := fun q hq c hc =>
      ⟨⟨(hO1B.1.1 _).2 q hq.1.1 c hc, (hO1.1.2.1 t2 s2).2.1 q hq.1.2 c hc⟩,
       by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ O1_C.UOp i2; rw [h4hb_symp_smul _ _ hc]; exact (hO1C.1.1 i2).2 _ hq.2 c hc⟩
    have hUt2Bo : IsOpen U_t2B := hDt2B.2.2.1.isOpen_inter_preimage hDt2B.1 hUm2o
    have hUt2Bc : f1IsConic U_t2B := fun q hq c hc =>
      ⟨hDt2B.2.1 q hq.1 c hc,
       by show opCompPhaseMap _ _ _ _ (q.1, c • q.2) ∈ U_m2; rw [hDt2B.2.2.2 q hq.1 c hc]; exact hUm2c _ hq.2 c hc⟩
    have hDr := h4hb_c2C_op_driver hB1 hOpComp hF1 hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
      hc2 hArr2C hO1C_sub hO1C_ph hO2C_ph hO1C_o2 hO2C_o2 hPhase3 hgVsrc
      i1 i2 i1 j1 j2 j1 (O1_C.UOp i2) U_m2 U_t2B (opCompDtgt O1_C O2_C h2C i2 j2) ∅ ∅ ∅ ∅
      f1ZOne f1ZOne f1ZOne f1ZOne f1ZOne f1ZOne
      (hO1C.1.1 i2).1 (hO1C.1.1 i2).2 Subset.rfl hUm2o hUm2c (fun _ h => h.1) (fun _ h => h.2)
      hUt2Bo hUt2Bc (fun _ h => h.1) (fun _ h => h.2) hDt2C.1 hDt2C.2.1 Subset.rfl
      (fun q hq => let h := hMapV i2 j2 q hq; ⟨h.1, h.2.1, by rw [h.2.2]; exact hq.2.2.2⟩)
      isOpen_empty (fun _ h => h.elim) (Set.empty_subset _) (fun _ h => h.elim)
      isOpen_empty (fun _ h => h.elim) (Set.empty_subset _) (fun _ h => h.elim) (fun _ h => h.elim)
      isOpen_empty (fun _ h => h.elim) (Set.empty_subset _) (fun _ h => h.elim) (fun _ h => h.elim)
      isOpen_empty (fun _ h => h.elim) (Set.empty_subset _) (fun _ h => h.elim) (fun _ h => h.elim)
      (h4hb_zOne_unit hF1 hUm2o hUm2c) (h4hb_zOne_unit hF1 isOpen_empty fun _ h => h.elim)
      (h4hb_zOne_unit hF1 hUt2Bo hUt2Bc) (h4hb_zOne_unit hF1 isOpen_empty fun _ h => h.elim)
      (h4hb_zOne_unit hF1 hDt2C.1 hDt2C.2.1) (h4hb_zOne_unit hF1 isOpen_empty fun _ h => h.elim)
      (fun _ _ h => h.elim) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
    have hDovEq : {q ∈ opCompDov O1_C O2_C h2C i1 i2 j1 j2 |
        f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q ∈ opCompDtgt O1_C O2_C h2C i2 j2} =
        opCompDov O1_C O2_C h2C i1 i2 j1 j2 := Set.ext fun q => ⟨fun h => h.1, fun hq => by
      have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C j1).1 ((hO2C.1.2.1 j1 j2).2.2 hq.1)
      have hP2c := h4hb_symp_p2c (Φ := O2_C.phiY j1 j2)
        (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j1 j2).1 hq.1)) hq0
      exact ⟨hq, (hO2C.1.2.1 j2 j1).2.2 ((h4hb_oop hO2C j1 j2).2 hq.1),
        by rw [hP2c]; exact hq.2.2.1, by rw [hP2c]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩⟩
    rw [hDovEq] at hDr
    exact ⟨hDr.1, hDr.2.1, hDr.2.2.1⟩
  refine ⟨fun i j => (hCall1 i i j j).1,
    fun i1 i2 j1 j2 => let h := hCall1 i1 i2 j1 j2; ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, h.2.1.2.2.2, h.2.2⟩,
    fun i1 i2 i3 j1 j2 j3 => ?_⟩
  -- Call 2: Triple overlap associator descent (Clause 3)
  set s1 := r1C i1; set s2 := r1C i2; set s3 := r1C i3
  set t1 := r1B (p1B i1); set t2 := r1B (p1B i2); set t3 := r1B (p1B i3)
  set u1 := r2C j1; set u2 := r2C j2; set u3 := r2C j3
  set v1 := r2B (p2B j1); set v2 := r2B (p2B j2); set v3 := r2B (p2B j3)
  let dS12 := f1ZProd 0 0 (O1.COp t1 s1 s2) (f1ZAdjoint 0 (O1.COp t1 t2 s2))
  let dS23 := f1ZProd 0 0 (O1.COp t2 s2 s3) (f1ZAdjoint 0 (O1.COp t2 t3 s3))
  let dS13 := f1ZProd 0 0 (O1.COp t1 s1 s3) (f1ZAdjoint 0 (O1.COp t1 t3 s3))
  let dT12 := f1ZProd 0 0 (O2.COp u1 v1 v2) (f1ZAdjoint 0 (O2.COp u1 u2 v2))
  let dT23 := f1ZProd 0 0 (O2.COp u2 v2 v3) (f1ZAdjoint 0 (O2.COp u2 u3 v3))
  let dT13 := f1ZProd 0 0 (O2.COp u1 v1 v3) (f1ZAdjoint 0 (O2.COp u1 u3 v3))
  let Dtgt1B := {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i1) (p2B j1) |
    atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j1, f1PhaseToContact q)) (p1B i1) ∈ c2.affHom.Vsrc (p1B i1)}
  let Dtgt2B := {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i2) (p2B j2) |
    atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j2, f1PhaseToContact q)) (p1B i2) ∈ c2.affHom.Vsrc (p1B i2)}
  let Dtgt3B := {q ∈ opCompDtgt O1_B O2_B c2.affHom (p1B i3) (p2B j3) |
    atlasCoord O1_B.phiY (c2.affHom.fInv (p2B j3, f1PhaseToContact q)) (p1B i3) ∈ c2.affHom.Vsrc (p1B i3)}
  have hDt1B := h4hb_dtgtV_oc hO1B hO2B hc2.1 (p1B i1) (p2B j1)
  have hDt2B := h4hb_dtgtV_oc hO1B hO2B hc2.1 (p1B i2) (p2B j2)
  have hDt3B := h4hb_dtgtV_oc hO1B hO2B hc2.1 (p1B i3) (p2B j3)
  have hDt1C_eq : opCompDtgt O1_C O2_C h2C i1 j1 = {q ∈ opCompDtgt O1_C O2_C h2C i1 j1 |
      atlasCoord O1_C.phiY (h2C.fInv (j1, f1PhaseToContact q)) i1 ∈ h2C.Vsrc i1} :=
    Set.ext fun q => ⟨fun hq => ⟨hq, hgVsrc i1 j1 _ hq.2.1 hq.2.2.1⟩, fun hq => hq.1⟩
  have hDt2C_eq : opCompDtgt O1_C O2_C h2C i2 j2 = {q ∈ opCompDtgt O1_C O2_C h2C i2 j2 |
      atlasCoord O1_C.phiY (h2C.fInv (j2, f1PhaseToContact q)) i2 ∈ h2C.Vsrc i2} :=
    Set.ext fun q => ⟨fun hq => ⟨hq, hgVsrc i2 j2 _ hq.2.1 hq.2.2.1⟩, fun hq => hq.1⟩
  have hDt3C_eq : opCompDtgt O1_C O2_C h2C i3 j3 = {q ∈ opCompDtgt O1_C O2_C h2C i3 j3 |
      atlasCoord O1_C.phiY (h2C.fInv (j3, f1PhaseToContact q)) i3 ∈ h2C.Vsrc i3} :=
    Set.ext fun q => ⟨fun hq => ⟨hq, hgVsrc i3 j3 _ hq.2.1 hq.2.2.1⟩, fun hq => hq.1⟩
  have hDt1C := h4hb_dtgtV_oc hO1C hO2C hArr2C i1 j1; rw [← hDt1C_eq] at hDt1C
  have hDt2C := h4hb_dtgtV_oc hO1C hO2C hArr2C i2 j2; rw [← hDt2C_eq] at hDt2C
  have hDt3C := h4hb_dtgtV_oc hO1C hO2C hArr2C i3 j3; rw [← hDt3C_eq] at hDt3C
  let U_m2 := {q ∈ O1_B.OOp (p1B i2) (p1B i3) ∩ O1.OOp t2 s2 ∩ O1.O3Op t2 s2 s3 ∩ O1.O3Op t2 t3 s3 |
    f1ContactSymplect (O1.phiY t2 s2) (O1.cY t2 s2) q ∈ O1_C.OOp i2 i3}
  let U_t2B := {q ∈ O2_B.OOp (p2B j2) (p2B j3) ∩ Dtgt2B |
    opCompPhaseMap O1_B c2.affHom (p1B i2) (p2B j2) q ∈ U_m2 ∧
    f1ContactSymplect (O2_B.phiY (p2B j2) (p2B j3)) (O2_B.cY (p2B j2) (p2B j3)) q ∈ Dtgt3B}
  let U_t2C := opCompDov O1_C O2_C h2C i2 i3 j2 j3
  let D3_m := {q ∈ O1_B.O3Op (p1B i1) (p1B i2) (p1B i3) ∩ O1.O4Op t1 s1 s2 s3 ∩ O1.O4Op t1 t2 s2 s3 ∩ O1.O4Op t1 t2 t3 s3 |
    f1ContactSymplect (O1.phiY t1 s1) (O1.cY t1 s1) q ∈ O1_C.O3Op i1 i2 i3 ∧
    f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2)) q ∈ U_m2}
  let D3_tB := {q ∈ O2_B.O3Op (p2B j1) (p2B j2) (p2B j3) ∩ Dtgt1B |
    opCompPhaseMap O1_B c2.affHom (p1B i1) (p2B j1) q ∈ D3_m ∧
    f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2)) q ∈ U_t2B ∧
    f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j3)) (O2_B.cY (p2B j1) (p2B j3)) q ∈ Dtgt3B}
  let D3_tC := opCompD3 O1_C O2_C h2C i1 i2 i3 j1 j2 j3
  -- Open + conic checks for U_m2, U_t2B, U_t2C, D3_m, D3_tB, D3_tC
  have hUm2o : IsOpen U_m2 :=
    ((h4hb_symp_contOn hO1 t2 s2).mono fun _ h => h.1.1.2).isOpen_inter_preimage
      ((((hO1B.1.2.1 _ _).1.inter (hO1.1.2.1 t2 s2).1).inter (hO1.1.2.2.1 t2 s2 s3).1).inter (hO1.1.2.2.1 t2 t3 s3).1)
      (hO1C.1.2.1 i2 i3).1
  have hUm2c : f1IsConic U_m2 := fun q hq c hc =>
    ⟨⟨⟨⟨(hO1B.1.2.1 _ _).2.1 q hq.1.1.1.1 c hc, (hO1.1.2.1 t2 s2).2.1 q hq.1.1.1.2 c hc⟩,
      (hO1.1.2.2.1 t2 s2 s3).2.1 q hq.1.1.2 c hc⟩, (hO1.1.2.2.1 t2 t3 s3).2.1 q hq.1.2 c hc⟩,
     by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ O1_C.OOp i2 i3; rw [h4hb_symp_smul _ _ hc]; exact (hO1C.1.2.1 i2 i3).2.1 _ hq.2 c hc⟩
  have hUt2Bo : IsOpen U_t2B := by
    have h1 := (hDt2B.2.2.1.mono Set.inter_subset_right).isOpen_inter_preimage ((hO2B.1.2.1 (p2B j2) (p2B j3)).1.inter hDt2B.1) hUm2o
    have h2 := ((h4hb_symp_contOn hO2B (p2B j2) (p2B j3)).mono fun _ h => h.1.1).isOpen_inter_preimage h1 hDt3B.1
    convert h2 using 1; ext q; dsimp only [U_t2B, Dtgt2B, Dtgt3B]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
  have hUt2Bc : f1IsConic U_t2B := fun q hq c hc =>
    ⟨⟨(hO2B.1.2.1 _ _).2.1 q hq.1.1 c hc, hDt2B.2.1 q hq.1.2 c hc⟩,
     by show opCompPhaseMap _ _ _ _ (q.1, c • q.2) ∈ U_m2; rw [hDt2B.2.2.2 q hq.1.2 c hc]; exact hUm2c _ hq.2.1 c hc,
     by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ Dtgt3B; rw [h4hb_symp_smul _ _ hc]; exact hDt3B.2.1 _ hq.2.2 c hc⟩
  have hUt2Co : IsOpen U_t2C := by
    have hEq : U_t2C = {q ∈ O2_C.OOp j2 j3 ∩ opCompDtgt O1_C O2_C h2C i2 j2 |
        opCompPhaseMap O1_C h2C i2 j2 q ∈ O1_C.OOp i2 i3 ∧
        f1ContactSymplect (O2_C.phiY j2 j3) (O2_C.cY j2 j3) q ∈ opCompDtgt O1_C O2_C h2C i3 j3} := by
      ext q; constructor
      · intro hq
        have hP := h4hb_symp_p2c (Φ := O2_C.phiY j2 j3)
          (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j2 j3).1 hq.1))
          ((h4hb_uop hO2C j2).1 ((hO2C.1.2.1 j2 j3).2.2 hq.1))
        exact ⟨⟨hq.1, (hO2C.1.2.1 j2 j3).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1C.1.2.1 i2 i3).2.2 hq.2.2.2.2.2.1⟩,
          hq.2.2.2.2.2.1, (hO2C.1.2.1 j3 j2).2.2 ((h4hb_oop hO2C j2 j3).2 hq.1),
          by rw [hP]; exact hq.2.2.1, by rw [hP]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩
      · intro ⟨⟨hqO2, hqD2⟩, hPh2, hqD3⟩
        have hP := h4hb_symp_p2c (Φ := O2_C.phiY j2 j3)
          (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j2 j3).1 hqO2))
          ((h4hb_uop hO2C j2).1 hqD2.1)
        exact ⟨hqO2, hqD2.2.1, by rw [← hP]; exact hqD3.2.1, hqD2.2.2.1,
          by rw [← hP]; exact hqD3.2.2.1, hPh2, hqD3.2.2.2⟩
    rw [hEq]
    have h1 := (hDt2C.2.2.1.mono Set.inter_subset_right).isOpen_inter_preimage ((hO2C.1.2.1 j2 j3).1.inter hDt2C.1) (hO1C.1.2.1 i2 i3).1
    have h2 := ((h4hb_symp_contOn hO2C j2 j3).mono fun _ h => h.1.1).isOpen_inter_preimage h1 hDt3C.1
    convert h2 using 1; ext q; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
  have hUt2Cc : f1IsConic U_t2C := fun q hq c hc =>
    ⟨(hO2C.1.2.1 j2 j3).2.1 q hq.1 c hc,
     by rw [h4hb_p2c_smul hc]; exact hq.2.1, by rw [h4hb_p2c_smul hc]; exact hq.2.2.1,
     by rw [h4hb_p2c_smul hc]; exact hq.2.2.2.1, by rw [h4hb_p2c_smul hc]; exact hq.2.2.2.2.1,
     by show opCompPhaseMap _ _ _ _ (q.1, c • q.2) ∈ O1_C.OOp i2 i3
        rw [hDt2C.2.2.2 q ⟨(hO2C.1.2.1 j2 j3).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1C.1.2.1 i2 i3).2.2 hq.2.2.2.2.2.1⟩ c hc]
        exact (hO1C.1.2.1 i2 i3).2.1 _ hq.2.2.2.2.2.1 c hc,
     by show opCompPhaseMap _ _ _ _ (f1ContactSymplect _ _ (q.1, c • q.2)) ∈ O1_C.UOp i3
        rw [h4hb_symp_smul _ _ hc]
        have hP := h4hb_symp_p2c (Φ := O2_C.phiY j2 j3)
          (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j2 j3).1 hq.1))
          ((h4hb_uop hO2C j2).1 ((hO2C.1.2.1 j2 j3).2.2 hq.1))
        rw [hDt3C.2.2.2 _ ⟨(hO2C.1.2.1 j3 j2).2.2 ((h4hb_oop hO2C j2 j3).2 hq.1),
          by rw [hP]; exact hq.2.2.1, by rw [hP]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩ c hc]
        exact (hO1C.1.1 i3).2 _ hq.2.2.2.2.2.2 c hc⟩
  have hD3mo : IsOpen D3_m := by
    have hB : IsOpen (O1_B.O3Op (p1B i1) (p1B i2) (p1B i3) ∩ O1.O4Op t1 s1 s2 s3 ∩ O1.O4Op t1 t2 s2 s3 ∩ O1.O4Op t1 t2 t3 s3) :=
      ((((hO1B.1.2.2.1 _ _ _).1.inter (hO1.1.2.2.2.1 t1 s1 s2 s3).1).inter (hO1.1.2.2.2.1 t1 t2 s2 s3).1).inter (hO1.1.2.2.2.1 t1 t2 t3 s3).1)
    have h1 := ((h4hb_symp_contOn hO1 t1 s1).mono fun _ h => (hO1.1.2.2.1 t1 s1 s2).2.2.1 ((hO1.1.2.2.2.1 t1 s1 s2 s3).2.2.1 h.1.1.2)).isOpen_inter_preimage hB (hO1C.1.2.2.1 i1 i2 i3).1
    have h2 := ((h4hb_symp_contOn hO1B (p1B i1) (p1B i2)).mono fun _ h => (hO1B.1.2.2.1 _ _ _).2.2.1 h.1.1.1.1).isOpen_inter_preimage h1 hUm2o
    convert h2 using 1; ext q; dsimp only [D3_m]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
  have hD3mc : f1IsConic D3_m := fun q hq c hc =>
    ⟨⟨⟨⟨(hO1B.1.2.2.1 _ _ _).2.1 q hq.1.1.1.1 c hc, (hO1.1.2.2.2.1 t1 s1 s2 s3).2.1 q hq.1.1.1.2 c hc⟩,
      (hO1.1.2.2.2.1 t1 t2 s2 s3).2.1 q hq.1.1.2 c hc⟩, (hO1.1.2.2.2.1 t1 t2 t3 s3).2.1 q hq.1.2 c hc⟩,
     by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ O1_C.O3Op i1 i2 i3; rw [h4hb_symp_smul _ _ hc]; exact (hO1C.1.2.2.1 i1 i2 i3).2.1 _ hq.2.1 c hc,
     by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ U_m2; rw [h4hb_symp_smul _ _ hc]; exact hUm2c _ hq.2.2 c hc⟩
  have hD3tBo : IsOpen D3_tB := by
    have h1 := (hDt1B.2.2.1.mono Set.inter_subset_right).isOpen_inter_preimage ((hO2B.1.2.2.1 (p2B j1) (p2B j2) (p2B j3)).1.inter hDt1B.1) hD3mo
    have h2 := ((h4hb_symp_contOn hO2B (p2B j1) (p2B j2)).mono fun _ h => (hO2B.1.2.2.1 _ _ _).2.2.1 h.1.1).isOpen_inter_preimage h1 hUt2Bo
    have h3 := ((h4hb_symp_contOn hO2B (p2B j1) (p2B j3)).mono fun _ h => (hO2B.1.2.2.1 _ _ _).2.2.2 h.1.1.1).isOpen_inter_preimage h2 hDt3B.1
    convert h3 using 1; ext q; dsimp only [D3_tB, Dtgt1B, Dtgt3B]; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
  have hD3tBc : f1IsConic D3_tB := fun q hq c hc =>
    ⟨⟨(hO2B.1.2.2.1 _ _ _).2.1 q hq.1.1 c hc, hDt1B.2.1 q hq.1.2 c hc⟩,
     by show opCompPhaseMap _ _ _ _ (q.1, c • q.2) ∈ D3_m; rw [hDt1B.2.2.2 q hq.1.2 c hc]; exact hD3mc _ hq.2.1 c hc,
     by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ U_t2B; rw [h4hb_symp_smul _ _ hc]; exact hUt2Bc _ hq.2.2.1 c hc,
     by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ Dtgt3B; rw [h4hb_symp_smul _ _ hc]; exact hDt3B.2.1 _ hq.2.2.2 c hc⟩
  have hD3tC_eq : D3_tC = {q ∈ O2_C.O3Op j1 j2 j3 ∩ opCompDtgt O1_C O2_C h2C i1 j1 |
      opCompPhaseMap O1_C h2C i1 j1 q ∈ O1_C.O3Op i1 i2 i3 ∧
      f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q ∈ opCompDtgt O1_C O2_C h2C i2 j2 ∧
      f1ContactSymplect (O2_C.phiY j1 j3) (O2_C.cY j1 j3) q ∈ opCompDtgt O1_C O2_C h2C i3 j3} := by
    ext q; constructor
    · intro hq
      have hO12 := (hO2C.1.2.2.1 j1 j2 j3).2.2.1 hq.1
      have hO13 := (hO2C.1.2.2.1 j1 j2 j3).2.2.2 hq.1
      have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C j1).1 ((hO2C.1.2.1 j1 j2).2.2 hO12)
      have hP12 := h4hb_symp_p2c (Φ := O2_C.phiY j1 j2) (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j1 j2).1 hO12)) hq0
      have hP13 := h4hb_symp_p2c (Φ := O2_C.phiY j1 j3) (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j1 j3).1 hO13)) hq0
      have hPh12 := h4hb_opCompPhaseMap_symp hO1C hO2C hArr2C hO12 hq.2.1 hq.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1
        (hgVsrc i1 j1 _ hq.2.1 hq.2.2.2.2.1) (hgVsrc i2 j2 _ hq.2.2.1 hq.2.2.2.2.2.1)
      have hPh13 := h4hb_opCompPhaseMap_symp hO1C hO2C hArr2C hO13 hq.2.1 hq.2.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.2.1
        (hgVsrc i1 j1 _ hq.2.1 hq.2.2.2.2.1) (hgVsrc i3 j3 _ hq.2.2.2.1 hq.2.2.2.2.2.2.1)
      exact ⟨⟨hq.1, (hO2C.1.2.1 j1 j2).2.2 hO12, hq.2.1, hq.2.2.2.2.1, (hO1C.1.2.1 i1 i2).2.2 ((hO1C.1.2.2.1 i1 i2 i3).2.2.1 hq.2.2.2.2.2.2.2)⟩,
        hq.2.2.2.2.2.2.2,
        ⟨(hO2C.1.2.1 j2 j1).2.2 ((h4hb_oop hO2C j1 j2).2 hO12), by rw [hP12]; exact hq.2.2.1,
         by rw [hP12]; exact hq.2.2.2.2.2.1, by rw [hPh12]; exact (hO1C.1.2.1 i2 i1).2.2 ((h4hb_oop hO1C i1 i2).2 ((hO1C.1.2.2.1 i1 i2 i3).2.2.1 hq.2.2.2.2.2.2.2))⟩,
        ⟨(hO2C.1.2.1 j3 j1).2.2 ((h4hb_oop hO2C j1 j3).2 hO13), by rw [hP13]; exact hq.2.2.2.1,
         by rw [hP13]; exact hq.2.2.2.2.2.2.1, by rw [hPh13]; exact (hO1C.1.2.1 i3 i1).2.2 ((h4hb_oop hO1C i1 i3).2 ((hO1C.1.2.2.1 i1 i2 i3).2.2.2 hq.2.2.2.2.2.2.2))⟩⟩
    · intro ⟨⟨hqO3, hqD1⟩, hPh1, hqD2, hqD3⟩
      have hO12 := (hO2C.1.2.2.1 j1 j2 j3).2.2.1 hqO3
      have hO13 := (hO2C.1.2.2.1 j1 j2 j3).2.2.2 hqO3
      have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C j1).1 hqD1.1
      have hP12 := h4hb_symp_p2c (Φ := O2_C.phiY j1 j2) (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j1 j2).1 hO12)) hq0
      have hP13 := h4hb_symp_p2c (Φ := O2_C.phiY j1 j3) (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j1 j3).1 hO13)) hq0
      exact ⟨hqO3, hqD1.2.1, by rw [← hP12]; exact hqD2.2.1, by rw [← hP13]; exact hqD3.2.1,
        hqD1.2.2.1, by rw [← hP12]; exact hqD2.2.2.1, by rw [← hP13]; exact hqD3.2.2.1, hPh1⟩
  have hD3tCo : IsOpen D3_tC := by
    rw [hD3tC_eq]
    have h1 := (hDt1C.2.2.1.mono Set.inter_subset_right).isOpen_inter_preimage ((hO2C.1.2.2.1 j1 j2 j3).1.inter hDt1C.1) (hO1C.1.2.2.1 i1 i2 i3).1
    have h2 := ((h4hb_symp_contOn hO2C j1 j2).mono fun _ h => (hO2C.1.2.2.1 j1 j2 j3).2.2.1 h.1.1).isOpen_inter_preimage h1 hDt2C.1
    have h3 := ((h4hb_symp_contOn hO2C j1 j3).mono fun _ h => (hO2C.1.2.2.1 j1 j2 j3).2.2.2 h.1.1.1).isOpen_inter_preimage h2 hDt3C.1
    convert h3 using 1; ext q; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]; tauto
  have hD3tCc : f1IsConic D3_tC := fun q hq c hc => by
    rw [hD3tC_eq] at hq ⊢
    exact ⟨⟨(hO2C.1.2.2.1 j1 j2 j3).2.1 q hq.1.1 c hc, hDt1C.2.1 q hq.1.2 c hc⟩,
      by show opCompPhaseMap _ _ _ _ (q.1, c • q.2) ∈ O1_C.O3Op i1 i2 i3
         rw [hDt1C.2.2.2 q hq.1.2 c hc]; exact (hO1C.1.2.2.1 i1 i2 i3).2.1 _ hq.2.1 c hc,
      by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ opCompDtgt O1_C O2_C h2C i2 j2
         rw [h4hb_symp_smul _ _ hc]; exact hDt2C.2.1 _ hq.2.2.1 c hc,
      by show f1ContactSymplect _ _ (q.1, c • q.2) ∈ opCompDtgt O1_C O2_C h2C i3 j3
         rw [h4hb_symp_smul _ _ hc]; exact hDt3C.2.1 _ hq.2.2.2 c hc⟩
  -- Key subset/mapsTo checks for Call 2
  have hUt2B_dov : U_t2B ⊆ opCompDov O1_B O2_B c2.affHom (p1B i2) (p1B i3) (p2B j2) (p2B j3) := fun q hq => by
    have hP := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j2) (p2B j3))
      (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 hq.1.1)) ((h4hb_uop hO2B (p2B j2)).1 hq.1.2.1.1)
    exact ⟨hq.1.1, hq.1.2.1.2.1, by rw [← hP]; exact hq.2.2.1.2.1, hq.1.2.1.2.2.1,
      by rw [← hP]; exact hq.2.2.1.2.2.1, hq.2.1.1.1.1.1, hq.2.2.1.2.2.2⟩
  have hD3tB_sub3 : D3_tB ⊆ opCompD3 O1_B O2_B c2.affHom (p1B i1) (p1B i2) (p1B i3) (p2B j1) (p2B j2) (p2B j3) := fun q hq => by
    have hO12 := (hO2B.1.2.2.1 (p2B j1) (p2B j2) (p2B j3)).2.2.1 hq.1.1
    have hO13 := (hO2B.1.2.2.1 (p2B j1) (p2B j2) (p2B j3)).2.2.2 hq.1.1
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2B (p2B j1)).1 hq.1.2.1.1
    have hP12 := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j2)) (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 hO12)) hq0
    have hP13 := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j3)) (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 hO13)) hq0
    exact ⟨hq.1.1, hq.1.2.1.2.1, by rw [← hP12]; exact hq.2.2.1.1.2.1.2.1, by rw [← hP13]; exact hq.2.2.2.1.2.1,
      hq.1.2.1.2.2.1, by rw [← hP12]; exact hq.2.2.1.1.2.1.2.2.1, by rw [← hP13]; exact hq.2.2.2.1.2.2.1, hq.2.1.1.1.1.1⟩
  -- General symplectization commutation on O2_C.OOp b1 b2
  have hSymp2_gen : ∀ b1 b2 q, q ∈ O2_C.OOp b1 b2 →
      f1ContactSymplect (O2.phiY (r2C b2) (r2B (p2B b2))) (O2.cY (r2C b2) (r2B (p2B b2)))
        (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) =
      f1ContactSymplect (O2_B.phiY (p2B b1) (p2B b2)) (O2_B.cY (p2B b1) (p2B b2))
        (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))) q) := by
    intro b1 b2 q hqO2C
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C b1).1 ((hO2C.1.2.1 b1 b2).2.2 hqO2C)
    have hq2C := (h4hb_oop hO2C b1 b2).1 hqO2C
    have hR2C := hRef2C.2.2.2.2.2.2.1 b1 b2 (f1PhaseToContact q) hq2C
    have hq2B := (h4hb_oop hO2B (p2B b1) (p2B b2)).1 ((hO2C_o2 b1 b2).1 hqO2C)
    have hR2B := hRef2B.2.2.2.2.2.2.1 (p2B b1) (p2B b2) _ hq2B
    have hc1 := h4hb_c_ne hAt2 hLb2 ((h4hb_oop hO2 (r2C b1) (r2B (p2B b1))).1 ((hO2C_ph b1).1 ((hO2C.1.2.1 b1 b2).2.2 hqO2C)))
    have hc2 := h4hb_c_ne hAt2 hLb2 ((hRef2C.2.1 b1 b2).1 hq2C)
    have hP2 : f1PhaseToContact (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))) q) =
        O2.phiY (r2C b1) (r2B (p2B b1)) (f1PhaseToContact q) := h4hb_symp_p2c (Φ := O2.phiY (r2C b1) (r2B (p2B b1))) hc1 hq0
    have hP1 : f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q) =
        O2.phiY (r2C b1) (r2C b2) (f1PhaseToContact q) := by
      have h := h4hb_symp_p2c (Φ := O2_C.phiY b1 b2) (c := O2_C.cY b1 b2) (by rw [hR2C.2.1]; exact hc2) hq0; rwa [hR2C.1] at h
    have hAtA := hAt2.2.2.2.2.2.2.1 (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) (f1PhaseToContact q)
      ((h4hb_oop hO2 _ _).1 ((hO2C_ph b1).1 ((hO2C.1.2.1 b1 b2).2.2 hqO2C))) (by rw [← hP2]; exact (hRef2B.2.1 _ _).1 hq2B)
    have hInB : O2.phiY (r2C b1) (r2C b2) (f1PhaseToContact q) ∈ O2.OY (r2C b2) (r2B (p2B b2)) := by
      have h := (h4hb_oop hO2 (r2C b2) (r2B (p2B b2))).1 (hO2.2.2.2.2.2.2.1 (r2C b1) (r2C b2) (r2B (p2B b2)) ((hO2C_o2 b1 b2).2 hqO2C).2)
      rwa [h4hb_symp_p2c (Φ := O2.phiY (r2C b1) (r2C b2)) hc2 hq0] at h
    have hAtB := hAt2.2.2.2.2.2.2.1 (r2C b1) (r2C b2) (r2B (p2B b2)) (f1PhaseToContact q) ((hRef2C.2.1 b1 b2).1 hq2C) hInB
    have hLbA := hLb2.2.2 (r2C b1) (r2B (p2B b1)) (r2B (p2B b2)) (f1PhaseToContact q)
      ((h4hb_oop hO2 _ _).1 ((hO2C_ph b1).1 ((hO2C.1.2.1 b1 b2).2.2 hqO2C))) (by rw [← hP2]; exact (hRef2B.2.1 _ _).1 hq2B)
    have hLbB := hLb2.2.2 (r2C b1) (r2C b2) (r2B (p2B b2)) (f1PhaseToContact q) ((hRef2C.2.1 b1 b2).1 hq2C) hInB
    have hSc : (O2.cY (r2C b2) (r2B (p2B b2)) (O2.phiY (r2C b1) (r2C b2) (f1PhaseToContact q)))⁻¹ * ((O2.cY (r2C b1) (r2C b2) (f1PhaseToContact q))⁻¹ * q.2 0) =
        (O2.cY (r2B (p2B b1)) (r2B (p2B b2)) (O2.phiY (r2C b1) (r2B (p2B b1)) (f1PhaseToContact q)))⁻¹ * ((O2.cY (r2C b1) (r2B (p2B b1)) (f1PhaseToContact q))⁻¹ * q.2 0) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_inv, ← mul_inv, hLbB, hLbA]
    have hL0 : (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q).2 0 = (O2.cY (r2C b1) (r2C b2) (f1PhaseToContact q))⁻¹ * q.2 0 := by
      simp [f1ContactSymplect, f1ContactToPhase, hR2C.2.1]
    have hR0 : (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))) q).2 0 =
        (O2.cY (r2C b1) (r2B (p2B b1)) (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
    change f1ContactToPhase (O2.phiY (r2C b2) (r2B (p2B b2)) (f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q)))
        ((O2.cY (r2C b2) (r2B (p2B b2)) (f1PhaseToContact (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q)))⁻¹ *
          (f1ContactSymplect (O2_C.phiY b1 b2) (O2_C.cY b1 b2) q).2 0) =
      f1ContactToPhase (O2_B.phiY (p2B b1) (p2B b2) (f1PhaseToContact (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))) q)))
        ((O2_B.cY (p2B b1) (p2B b2) (f1PhaseToContact (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))) q)))⁻¹ *
          (f1ContactSymplect (O2.phiY (r2C b1) (r2B (p2B b1))) (O2.cY (r2C b1) (r2B (p2B b1))) q).2 0)
    rw [hR2B.1, hR2B.2.1, hP1, hP2, hL0, hR0, hAtA.2, hAtB.2, hSc]
  have hMap_Ut2 : Set.MapsTo (f1ContactSymplect (O2.phiY u2 v2) (O2.cY u2 v2)) U_t2C U_t2B := fun q hq => by
    have hqD2 : q ∈ opCompDtgt O1_C O2_C h2C i2 j2 :=
      ⟨(hO2C.1.2.1 j2 j3).2.2 hq.1, hq.2.1, hq.2.2.2.1, (hO1C.1.2.1 i2 i3).2.2 hq.2.2.2.2.2.1⟩
    have h2 := hMapV i2 j2 q hqD2
    have hP23 := h4hb_symp_p2c (Φ := O2_C.phiY j2 j3)
      (h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j2 j3).1 hq.1)) ((h4hb_uop hO2C j2).1 hqD2.1)
    have hqD3 : f1ContactSymplect (O2_C.phiY j2 j3) (O2_C.cY j2 j3) q ∈ opCompDtgt O1_C O2_C h2C i3 j3 :=
      ⟨(hO2C.1.2.1 j3 j2).2.2 ((h4hb_oop hO2C j2 j3).2 hq.1), by rw [hP23]; exact hq.2.2.1,
       by rw [hP23]; exact hq.2.2.2.2.1, hq.2.2.2.2.2.2⟩
    have hO2m := hO1C_o2 i2 i3 hq.2.2.2.2.2.1
    refine ⟨⟨(hO2C_o2 j2 j3).1 hq.1, h2.1⟩,
      ⟨⟨⟨⟨by rw [((hPhase3 i2 j2).2 q hqD2).1]; exact hO2m.1.1, h2.2.1.2⟩,
        by rw [((hPhase3 i2 j2).2 q hqD2).1]; exact hO2m.1.2⟩,
        by rw [((hPhase3 i2 j2).2 q hqD2).1]; exact hO2m.2⟩,
       by rw [h2.2.2]; exact hq.2.2.2.2.2.1⟩,
      by rw [← hSymp2_gen j2 j3 q hq.1]; exact (hMapV i3 j3 _ hqD3).1⟩
  have hMap_D3_2 : Set.MapsTo (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2)) D3_tC U_t2C := fun q hq => by
    have hqE := hq; rw [hD3tC_eq] at hqE
    have hO12 := (hO2C.1.2.2.1 j1 j2 j3).2.2.1 hq.1
    have hO23 := hO2C.2.2.2.2.2.2.1 j1 j2 j3 hq.1
    have hPh12 := h4hb_opCompPhaseMap_symp hO1C hO2C hArr2C hO12 hq.2.1 hq.2.2.1 hq.2.2.2.2.1 hq.2.2.2.2.2.1
      (hgVsrc i1 j1 _ hq.2.1 hq.2.2.2.2.1) (hgVsrc i2 j2 _ hq.2.2.1 hq.2.2.2.2.2.1)
    have hq0 : q.2 0 ≠ 0 := (h4hb_uop hO2C j1).1 hqE.1.2.1
    have hc12 := h4hb_c_ne (h4hb_at hO2C) (h4hb_lb hO2C) ((h4hb_oop hO2C j1 j2).1 hO12)
    have hP12 := h4hb_symp_p2c (Φ := O2_C.phiY j1 j2) hc12 hq0
    have hAt123 := (h4hb_at hO2C).2.2.2.2.2.2.1 j1 j2 j3 (f1PhaseToContact q) ((h4hb_oop hO2C j1 j2).1 hO12)
      (by rw [← hP12]; exact (h4hb_oop hO2C j2 j3).1 hO23)
    have hLb123 := (h4hb_lb hO2C).2.2 j1 j2 j3 (f1PhaseToContact q) ((h4hb_oop hO2C j1 j2).1 hO12)
      (by rw [← hP12]; exact (h4hb_oop hO2C j2 j3).1 hO23)
    have hSymp13 : f1ContactSymplect (O2_C.phiY j2 j3) (O2_C.cY j2 j3) (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q) =
        f1ContactSymplect (O2_C.phiY j1 j3) (O2_C.cY j1 j3) q := by
      have hSc : (O2_C.cY j2 j3 (O2_C.phiY j1 j2 (f1PhaseToContact q)))⁻¹ * ((O2_C.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0) =
          (O2_C.cY j1 j3 (f1PhaseToContact q))⁻¹ * q.2 0 := by
        rw [← mul_assoc, ← mul_inv, hLb123]
      have hL0 : (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q).2 0 =
          (O2_C.cY j1 j2 (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
      change f1ContactToPhase (O2_C.phiY j2 j3 (f1PhaseToContact (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)))
          ((O2_C.cY j2 j3 (f1PhaseToContact (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q)))⁻¹ *
            (f1ContactSymplect (O2_C.phiY j1 j2) (O2_C.cY j1 j2) q).2 0) =
        f1ContactToPhase (O2_C.phiY j1 j3 (f1PhaseToContact q)) ((O2_C.cY j1 j3 (f1PhaseToContact q))⁻¹ * q.2 0)
      rw [hP12, hL0, hAt123.2, hSc]
    exact ⟨hO23, by rw [hP12]; exact hq.2.2.1, by rw [hP12, hAt123.2]; exact hq.2.2.2.1,
      by rw [hP12]; exact hq.2.2.2.2.2.1, by rw [hP12, hAt123.2]; exact hq.2.2.2.2.2.2.1,
      by rw [hPh12]; exact hO1C.2.2.2.2.2.2.1 i1 i2 i3 hq.2.2.2.2.2.2.2,
      by rw [hSymp13]; exact hqE.2.2.2.2.2.2⟩
  have hMap_D3_c1 : Set.MapsTo (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1)) D3_tC D3_tB := fun q hq => by
    have hqE := hq; rw [hD3tC_eq] at hqE
    have h1 := hMapV i1 j1 q hqE.1.2
    have hO3_m := hO1C_o3 i1 i2 i3 hq.2.2.2.2.2.2.2
    have hSymp12_B : f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j2)) (O2_B.cY (p2B j1) (p2B j2))
        (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q) ∈ U_t2B := by
      rw [← hSymp2_gen j1 j2 q ((hO2C.1.2.2.1 j1 j2 j3).2.2.1 hq.1)]
      exact hMap_Ut2 (hMap_D3_2 hq)
    have hSymp13_B : f1ContactSymplect (O2_B.phiY (p2B j1) (p2B j3)) (O2_B.cY (p2B j1) (p2B j3))
        (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q) ∈ Dtgt3B := by
      rw [← hSymp2_gen j1 j3 q ((hO2C.1.2.2.1 j1 j2 j3).2.2.2 hq.1)]
      exact (hMapV i3 j3 _ hqE.2.2.2).1
    have hO12B := (hO2B.1.2.2.1 (p2B j1) (p2B j2) (p2B j3)).2.2.1 ((hO2C_o3 j1 j2 j3).1 hq.1)
    have hP12B := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j2))
      (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 hO12B)) ((h4hb_uop hO2B (p2B j1)).1 h1.1.1.1)
    have hSymp1B_m : f1ContactSymplect (O1_B.phiY (p1B i1) (p1B i2)) (O1_B.cY (p1B i1) (p1B i2))
        (opCompPhaseMap O1_B c2.affHom (p1B i1) (p2B j1) (f1ContactSymplect (O2.phiY u1 v1) (O2.cY u1 v1) q)) ∈ U_m2 := by
      have hPh := h4hb_opCompPhaseMap_symp hO1B hO2B hc2.1 hO12B h1.1.1.2.1
        (by rw [← hP12B]; exact hSymp12_B.1.2.1.2.1) h1.1.1.2.2.1
        (by rw [← hP12B]; exact hSymp12_B.1.2.1.2.2.1) h1.1.2 (by rw [← hP12B]; exact hSymp12_B.1.2.2)
      rw [← hPh]; exact hSymp12_B.2.1
    refine ⟨⟨(hO2C_o3 j1 j2 j3).1 hq.1, h1.1⟩,
      ⟨⟨⟨⟨by rw [((hPhase3 i1 j1).2 q hqE.1.2).1]; exact hO3_m.1.1.1,
        by rw [((hPhase3 i1 j1).2 q hqE.1.2).1]; exact hO3_m.1.1.2⟩,
        by rw [((hPhase3 i1 j1).2 q hqE.1.2).1]; exact hO3_m.1.2⟩,
        by rw [((hPhase3 i1 j1).2 q hqE.1.2).1]; exact hO3_m.2⟩,
       by rw [h1.2.2]; exact hq.2.2.2.2.2.2.2, hSymp1B_m⟩, hSymp12_B, hSymp13_B⟩
  -- Associator descent on O1 (D3_m), c2 (D3_tB), O2 (D3_tC)
  have hAsS : g5SatisfiesBothAssocDescent D3_m (O1.phiOp t1 s1) (O1_B.phiOp (p1B i1) (p1B i2))
      dS12 dS23 dS13 (O1_B.COp (p1B i1) (p1B i2) (p1B i3)) (O1_C.COp i1 i2 i3) := by
    have hBase := (hB1.1 hO1 t1 t2 t3 s1 s2 s3).2.2
    have hEq_phi : f1ZEqOn D3_m (O1_B.phiOp (p1B i1) (p1B i2) dS23) (O1.phiOp t1 t2 dS23) :=
      hRef1B.2.2.2.2.2.2.2.2.2.1 (p1B i1) (p1B i2) U_m2 D3_m 0 dS23 hUm2o hUm2c
        (fun _ h => (hO1B.1.2.1 _ _).2.2 h.1.1.1.1) hD3mo hD3mc (fun _ h => (hO1B.1.2.2.1 _ _ _).2.2.1 h.1.1.1.1)
        (fun _ h => h.2.2) (h4hb_unit_mono (U := O1.O3Op t2 s2 s3 ∩ O1.O3Op t2 t3 s3) hUm2o hUm2c (fun _ h => ⟨h.1.1.2, h.1.2⟩) (hB1.1 hO1 t2 t3 t2 s2 s3 s2).1).1
    have hEq_C1B : f1ZEqOn D3_m (O1_B.COp (p1B i1) (p1B i2) (p1B i3)) (O1.COp t1 t2 t3) :=
      fun d q hq => hRef1B.2.2.2.2.2.2.2.2.2.2.1 (p1B i1) (p1B i2) (p1B i3) d q hq.1.1.1.1
    have hEq_C1C : f1ZEqOn D3_m (O1.phiOp t1 s1 (O1_C.COp i1 i2 i3)) (O1.phiOp t1 s1 (O1.COp s1 s2 s3)) :=
      (hO1.2.1 t1 s1 (O1_C.O3Op i1 i2 i3) D3_m (hO1C.1.2.2.1 i1 i2 i3).1 (hO1C.1.2.2.1 i1 i2 i3).2.1
        (fun _ h => (hRef1C.1 i1).2.2 ((hO1C.1.2.1 i1 i2).2.2 ((hO1C.1.2.2.1 i1 i2 i3).2.2.1 h)))
        hD3mo hD3mc (fun _ h => (hO1.1.2.2.1 t1 s1 s2).2.2.1 ((hO1.1.2.2.2.1 t1 s1 s2 s3).2.2.1 h.1.1.1.2))
        (fun _ h => h.2.1)).1 _ _ (hRef1C.2.2.2.2.2.2.2.2.2.2.1 i1 i2 i3)
    intro d q hq
    rw [h4hb_zProd_congr hD3mo 0 0 (h4hb_zProd_congr hD3mo 0 0 (fun _ _ _ => rfl) hEq_phi) hEq_C1B d q hq,
      hBase d q ⟨⟨hq.1.1.1.2, hq.1.1.2⟩, hq.1.2⟩,
      h4hb_zProd_congr hD3mo 0 0 (fun d' q' hq' => (hEq_C1C d' q' hq').symm) (fun _ _ _ => rfl) d q hq]
  have hAsB : g5SatisfiesBothAssocDescent D3_tB (c2.kOp (p1B i1) (p2B j1)) (O2_B.phiOp (p2B j1) (p2B j2))
      (c2.TOp (p1B i1) (p1B i2) (p2B j1) (p2B j2)) (c2.TOp (p1B i2) (p1B i3) (p2B j2) (p2B j3))
      (c2.TOp (p1B i1) (p1B i3) (p2B j1) (p2B j3)) (O2_B.COp (p2B j1) (p2B j2) (p2B j3))
      (O1_B.COp (p1B i1) (p1B i2) (p1B i3)) :=
    fun d q hq => hc2.2.2.2.2.2.2.1 (p1B i1) (p1B i2) (p1B i3) (p2B j1) (p2B j2) (p2B j3) d q (hD3tB_sub3 hq)
  have hAsT : g5SatisfiesBothAssocDescent D3_tC (O2.phiOp u1 v1) (O2_C.phiOp j1 j2)
      dT12 dT23 dT13 (O2_C.COp j1 j2 j3) (O2_B.COp (p2B j1) (p2B j2) (p2B j3)) := by
    have hBase := (hB1.1 hO2 u1 u2 u3 v1 v2 v3).2.2
    have hEq_phi : f1ZEqOn D3_tC (O2_C.phiOp j1 j2 dT23) (O2.phiOp u1 u2 dT23) :=
      hRef2C.2.2.2.2.2.2.2.2.2.1 j1 j2 U_t2C D3_tC 0 dT23 hUt2Co hUt2Cc
        (fun _ h => (hO2C.1.2.1 j2 j3).2.2 h.1) hD3tCo hD3tCc (fun _ h => (hO2C.1.2.2.1 j1 j2 j3).2.2.1 h.1)
        hMap_D3_2 (h4hb_unit_mono hUt2Co hUt2Cc (fun _ h => (hO2C_o2 j2 j3).2 h.1) (hB1.1 hO2 u2 u3 u2 v2 v3 v2).1).1
    have hEq_C2C : f1ZEqOn D3_tC (O2_C.COp j1 j2 j3) (O2.COp u1 u2 u3) :=
      fun d q hq => hRef2C.2.2.2.2.2.2.2.2.2.2.1 j1 j2 j3 d q hq.1
    have hEq_C2B : f1ZEqOn D3_tC (O2.phiOp u1 v1 (O2_B.COp (p2B j1) (p2B j2) (p2B j3))) (O2.phiOp u1 v1 (O2.COp v1 v2 v3)) :=
      (hO2.2.1 u1 v1 (O2_B.O3Op (p2B j1) (p2B j2) (p2B j3)) D3_tC (hO2B.1.2.2.1 _ _ _).1 (hO2B.1.2.2.1 _ _ _).2.1
        (fun _ h => (hRef2B.1 (p2B j1)).2.2 ((hO2B.1.2.1 _ _).2.2 ((hO2B.1.2.2.1 _ _ _).2.2.1 h)))
        hD3tCo hD3tCc (fun _ h => (hO2C_ph j1).1 ((hO2C.1.2.1 j1 j2).2.2 ((hO2C.1.2.2.1 j1 j2 j3).2.2.1 h.1)))
        (fun _ h => (hO2C_o3 j1 j2 j3).1 h.1)).1 _ _ (hRef2B.2.2.2.2.2.2.2.2.2.2.1 (p2B j1) (p2B j2) (p2B j3))
    intro d q hq
    have hO4 := (hO2C_o3 j1 j2 j3).2 hq.1
    rw [h4hb_zProd_congr hD3tCo 0 0 (h4hb_zProd_congr hD3tCo 0 0 (fun _ _ _ => rfl) hEq_phi) hEq_C2C d q hq,
      hBase d q ⟨⟨hO4.1.1, hO4.1.2⟩, hO4.2⟩,
      h4hb_zProd_congr hD3tCo 0 0 (fun d' q' hq' => (hEq_C2B d' q' hq').symm) (fun _ _ _ => rfl) d q hq]
  have hD3m_13 : D3_m ⊆ O1.O3Op t1 s1 s3 ∩ O1.O3Op t1 t3 s3 := fun q hq => by
    have h1 := (hO1.1.2.2.2.1 t1 s1 s2 s3).2.2.2.2 hq.1.1.1.2
    have h2 := (hO1.1.2.2.2.1 t1 t2 t3 s3).2.2.2.1 hq.1.2
    exact ⟨h1, h2⟩
  have hD3tB_13 : D3_tB ⊆ opCompDov O1_B O2_B c2.affHom (p1B i1) (p1B i3) (p2B j1) (p2B j3) := fun q hq => by
    have hO13 := (hO2B.1.2.2.1 (p2B j1) (p2B j2) (p2B j3)).2.2.2 hq.1.1
    have hP13 := h4hb_symp_p2c (Φ := O2_B.phiY (p2B j1) (p2B j3))
      (h4hb_c_ne (h4hb_at hO2B) (h4hb_lb hO2B) ((h4hb_oop hO2B _ _).1 hO13)) ((h4hb_uop hO2B (p2B j1)).1 hq.1.2.1.1)
    exact ⟨hO13, hq.1.2.1.2.1, by rw [← hP13]; exact hq.2.2.2.1.2.1, hq.1.2.1.2.2.1,
      by rw [← hP13]; exact hq.2.2.2.1.2.2.1, (hO1B.1.2.2.1 _ _ _).2.2.2 hq.2.1.1.1.1.1, hq.2.2.2.1.2.2.2⟩
  have hD3tC_13 : D3_tC ⊆ O2.O3Op u1 v1 v3 ∩ O2.O3Op u1 u3 v3 := fun q hq => by
    have hO4 := (hO2C_o3 j1 j2 j3).2 hq.1
    exact ⟨(hO2.1.2.2.2.1 u1 v1 v2 v3).2.2.2.2 hO4.1.1, (hO2.1.2.2.2.1 u1 u2 u3 v3).2.2.2.1 hO4.2⟩
  exact (h4hb_c2C_op_driver hB1 hOpComp hF1 hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C
    hc2 hArr2C hO1C_sub hO1C_ph hO2C_ph hO1C_o2 hO2C_o2 hPhase3 hgVsrc
    i1 i2 i3 j1 j2 j3 (O1_C.OOp i2 i3) U_m2 U_t2B U_t2C (O1_C.O3Op i1 i2 i3) D3_m D3_tB D3_tC
    dS23 dS13 (c2.TOp (p1B i2) (p1B i3) (p2B j2) (p2B j3)) (c2.TOp (p1B i1) (p1B i3) (p2B j1) (p2B j3)) dT23 dT13
    (hO1C.1.2.1 i2 i3).1 (hO1C.1.2.1 i2 i3).2.1 (fun _ h => (hO1C.1.2.1 i2 i3).2.2 h)
    hUm2o hUm2c (fun _ h => ⟨(hO1B.1.2.1 _ _).2.2 h.1.1.1.1, h.1.1.1.2⟩) (fun _ h => h.2)
    hUt2Bo hUt2Bc (fun _ h => h.1.2) (fun _ h => h.2.1)
    hUt2Co hUt2Cc (fun _ h => ⟨(hO2C.1.2.1 j2 j3).2.2 h.1, h.2.1, h.2.2.2.1, (hO1C.1.2.1 i2 i3).2.2 h.2.2.2.2.2.1⟩)
    hMap_Ut2
    (hO1C.1.2.2.1 i1 i2 i3).1 (hO1C.1.2.2.1 i1 i2 i3).2.1 Subset.rfl (fun _ h => hO1C.2.2.2.2.2.2.1 i1 i2 i3 h)
    hD3mo hD3mc (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)
    hD3tBo hD3tBc (fun _ h => ⟨hD3tB_sub3 h, h.1.2⟩) (fun _ h => h.2.1) (fun _ h => h.2.2.1)
    hD3tCo hD3tCc Subset.rfl hMap_D3_c1 hMap_D3_2
    (h4hb_unit_mono (U := O1.O3Op t2 s2 s3 ∩ O1.O3Op t2 t3 s3) hUm2o hUm2c (fun _ h => ⟨h.1.1.2, h.1.2⟩) (hB1.1 hO1 t2 t3 t2 s2 s3 s2).1)
    (h4hb_unit_mono hD3mo hD3mc hD3m_13 (hB1.1 hO1 t1 t3 t1 s1 s3 s1).1)
    (let hT := hc2.2.2.2.2.2.1 (p1B i2) (p1B i3) (p2B j2) (p2B j3)
     h4hb_unit_mono hUt2Bo hUt2Bc hUt2B_dov ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩)
    (let hT := hc2.2.2.2.2.2.1 (p1B i1) (p1B i3) (p2B j1) (p2B j3)
     h4hb_unit_mono hD3tBo hD3tBc hD3tB_13 ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1⟩)
    (h4hb_unit_mono hUt2Co hUt2Cc (fun _ h => (hO2C_o2 j2 j3).2 h.1) (hB1.1 hO2 u2 u3 u2 v2 v3 v2).1)
    (h4hb_unit_mono hD3tCo hD3tCc hD3tC_13 (hB1.1 hO2 u1 u3 u1 v1 v3 v1).1)
    hAsS hAsB hAsT).2.2.2

/-! ### 3. Main Proof (Helper 1D2b-b2b1) -/

theorem S_h_4c2c_common_refinement_op_conjugation_v1_v1
    (hB1 : T_h_4c2c_common_refinement_cover_and_anchor_v1)
    (hOpComp : T_h_4c2c_op_composition_and_mixed_conjugation_v1)
    (hF1 : T_f_1_local_model_and_finite_descent_v1) :
    T_h_4c2c_common_refinement_op_conjugation_v1 := by
  intro Lam ι κ γ δ m n _ _ O1 O2 O1_B O2_B O1_C O2_C r1B r2B r1C r2C p1B p2B
    rho E phi psi c2 h2C bsrc btgt α₂ β₂ _ _ B1 B2
    hO1 hO2 hO1B hO2B hO1C hO2C hRef1B hRef2B hRef1C hRef2C hc2 hArr2C
    hO1C_sub hO1C_ph hO2C_ph hO1C_o2 hO1C_o3 hO2C_o2 hO2C_o3 hPhase3 hgVsrc
  exact h4hb_c2C_op_clauses123 hB1 hOpComp hF1 hO1 hO2 hO1B hO2B hO1C hO2C
    hRef1B hRef2B hRef1C hRef2C hc2 hArr2C hO1C_sub hO1C_ph hO2C_ph
    hO1C_o2 hO1C_o3 hO2C_o2 hO2C_o3 hPhase3 hgVsrc

end ProjectiveTwistorEinsteinGerms.Cards

end
