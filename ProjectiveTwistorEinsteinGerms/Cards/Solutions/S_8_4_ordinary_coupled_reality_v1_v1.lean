module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ordinary_coupled_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_records
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ordinary_physical_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_conj_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_record_reality_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_cech_involution
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_prop84_surj_uniq
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_prop84_generation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ray_affine_reality_v1

/-!
# Proof of `T_8_4_ordinary_coupled_reality_v1` (Section 8.4 Block LR7: Coupled Lorentzian Reality `Γ ∘ 𝔠 ∘ d_rec` and Real Spin Arrows on Ordinary Objects)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Core Helpers for `recordConjFreeLists`, `ordinaryRecordInput`, and `conjInputRep` -/

private lemma lr7_recordConjFreeLists_inv
    (hConj : T_8_4_conj_holomorphic) (U : Spinor.FreeLists ℂ) :
    recordConjFreeLists (recordConjFreeLists U) = U := by
  funext r
  exact Prod.ext (hConj.2.2.2.1 r (U r).1) (hConj.2.2.1 r (U r).2)

private lemma lr7_lorentzRealFreeLists_iff_fixed
    (hConj : T_8_4_conj_holomorphic) (Λ : ℝ) (U : Spinor.FreeLists ℂ) :
    IsLorentzRealFreeLists (Λ : ℂ) U ↔ recordConjFreeLists U = U := by
  have hstar : star (Λ : ℂ) = (Λ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  constructor
  · intro hReal
    funext r
    have hm : (U r).2 = recordConjMinus r (U r).1 := hReal.2 r
    refine Prod.ext ?_ hm.symm
    change recordConjPlus r (U r).2 = (U r).1
    rw [hm]
    exact hConj.2.2.2.1 r (U r).1
  · intro hFix
    refine ⟨hstar, fun r => ?_⟩
    exact (congrArg Prod.snd (congrFun hFix r)).symm

private lemma lr7_ordinaryRecordInput_valid
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (V : Spinor.FreeLists ℂ)
    (hVp : ResidueFactorialPlus (fun r => (V r).1))
    (hVm : ResidueFactorialMinus (fun r => (V r).2)) :
    IsOriginalInput (ordinaryRecordInput V) ∧
      residueFlatRecordPlus (residueFlatContourPlus (ordinaryRecordInput V).1.2.2) =
        (fun r => (V r).1) ∧
      residueFlatRecordMinus (residueFlatContourMinus (ordinaryRecordInput V).2.2.2) =
        (fun r => (V r).2) := by
  obtain ⟨δp, ρp, hCp, _⟩ := hResCorr.1.2.2 (fun r => (V r).1) hVp
  obtain ⟨δm, ρm, hCm, _⟩ := hResCorr.2.2.2 (fun r => (V r).2) hVm
  have hexP : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderPlus (fun r => (V r).1)) :=
    ⟨(δp, ρp), hCp⟩
  have hexM : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderMinus (fun r => (V r).2)) :=
    ⟨(δm, ρm), hCm⟩
  have hEncP : ordinaryEncodePlusRep (fun r => (V r).1) =
      ((Classical.choose hexP).1, (Classical.choose hexP).2,
        residueEncoderPlus (fun r => (V r).1)) := dite_eq_left hexP
  have hEncM : ordinaryEncodeMinusRep (fun r => (V r).2) =
      ((Classical.choose hexM).1, (Classical.choose hexM).2,
        residueEncoderMinus (fun r => (V r).2)) := dite_eq_left hexM
  have hIn : IsOriginalInput (ordinaryRecordInput V) := by
    refine ⟨?_, ?_⟩
    · change IsCechClassRep (ordinaryEncodePlusRep (fun r => (V r).1))
      rw [hEncP]; exact Classical.choose_spec hexP
    · change IsCechClassRep (ordinaryEncodeMinusRep (fun r => (V r).2))
      rw [hEncM]; exact Classical.choose_spec hexM
  obtain ⟨_, _, _, _, _, hFp⟩ := hFlatRec.1 (fun r => (V r).1) hVp
  obtain ⟨_, _, _, _, _, hFm⟩ := hFlatRec.2 (fun r => (V r).2) hVm
  refine ⟨hIn, ?_, ?_⟩
  · change residueFlatRecordPlus
        (residueFlatContourPlus (ordinaryEncodePlusRep (fun r => (V r).1)).2.2) = _
    rw [hEncP]; exact funext hFp
  · change residueFlatRecordMinus
        (residueFlatContourMinus (ordinaryEncodeMinusRep (fun r => (V r).2)).2.2) = _
    rw [hEncM]; exact funext hFm

private lemma lr7_part1a_conjInputRep
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hConj : T_8_4_conj_holomorphic)
    (hRecEq : T_8_4_record_reality_equiv)
    (hCechInv : T_8_4_cech_involution) :
    (∀ a : OriginalInputRep, IsOriginalInput a →
      IsOriginalInput (conjInputRep a) ∧
      IsInputConj a (conjInputRep a) ∧
      OriginalInputEquiv (conjInputRep (conjInputRep a)) a ∧
      OriginalInputEquiv a (conjInputRep (conjInputRep a))) ∧
    (∀ a₁ a₂ : OriginalInputRep, IsOriginalInput a₁ → IsOriginalInput a₂ →
      OriginalInputEquiv a₁ a₂ →
      OriginalInputEquiv (conjInputRep a₁) (conjInputRep a₂)) ∧
    (∀ a : OriginalInputRep, IsOriginalInput a →
      (IsLorentzRealInput a ↔ OriginalInputEquiv (conjInputRep a) a)) := by
  have hMain : ∀ a : OriginalInputRep, IsOriginalInput a →
      IsOriginalInput (conjInputRep a) ∧
      IsInputConj a (conjInputRep a) ∧
      residueFlatRecordPlus (residueFlatContourPlus (conjInputRep a).1.2.2) =
        (fun r => recordConjPlus r (residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) r)) ∧
      residueFlatRecordMinus (residueFlatContourMinus (conjInputRep a).2.2.2) =
        (fun r => recordConjMinus r (residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) r)) := by
    intro a ha
    obtain ⟨b, hb⟩ := hCechInv.1 a ha
    have hb_orig : IsInputConj a b := hb
    obtain ⟨_, hb_in, Up, Um, _, _, hUp_f, hUm_f, hEnc_in, hConj_in, ha_eqv, hb_eqv⟩ := hb
    obtain ⟨_, _, _, _, _, hFp⟩ := hFlatRec.1 Up hUp_f
    obtain ⟨_, _, _, _, _, hFm⟩ := hFlatRec.2 Um hUm_f
    have hRecA := (hReg.1 a _ ha hEnc_in).mp ha_eqv
    have hAp : residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) = Up :=
      hRecA.1.trans (funext hFp)
    have hAm : residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) = Um :=
      hRecA.2.trans (funext hFm)
    have hCp_f : ResidueFactorialPlus (fun r => recordConjPlus r (Um r)) :=
      (hRecEq.2.2.2.2.2.1 Um).mp hUm_f
    have hCm_f : ResidueFactorialMinus (fun r => recordConjMinus r (Up r)) :=
      (hRecEq.2.2.2.2.1 Up).mp hUp_f
    let V : Spinor.FreeLists ℂ :=
      recordConjFreeLists fun r =>
        (residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) r,
         residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) r)
    have hVp : ResidueFactorialPlus (fun r => (V r).1) := by
      change ResidueFactorialPlus (fun r => recordConjPlus r (residueFlatRecordMinus (residueFlatContourMinus a.2.2.2) r))
      simpa only [hAm] using hCp_f
    have hVm : ResidueFactorialMinus (fun r => (V r).2) := by
      change ResidueFactorialMinus (fun r => recordConjMinus r (residueFlatRecordPlus (residueFlatContourPlus a.1.2.2) r))
      simpa only [hAp] using hCm_f
    obtain ⟨hCin, hCfp, hCfm⟩ := lr7_ordinaryRecordInput_valid hResCorr hFlatRec V hVp hVm
    obtain ⟨_, _, _, _, _, hFpC⟩ := hFlatRec.1 (fun r => recordConjPlus r (Um r)) hCp_f
    obtain ⟨_, _, _, _, _, hFmC⟩ := hFlatRec.2 (fun r => recordConjMinus r (Up r)) hCm_f
    have hRecB := (hReg.1 b _ hb_in hConj_in).mp hb_eqv
    have hEqvBC : OriginalInputEquiv b (conjInputRep a) := by
      refine (hReg.1 b (conjInputRep a) hb_in hCin).mpr ⟨?_, ?_⟩
      · rw [hRecB.1, funext hFpC]
        change (fun r => recordConjPlus r (Um r)) =
          residueFlatRecordPlus (residueFlatContourPlus (ordinaryRecordInput V).1.2.2)
        rw [hCfp]
        funext r; change recordConjPlus r (Um r) = recordConjPlus r _
        rw [← congrFun hAm r]
      · rw [hRecB.2, funext hFmC]
        change (fun r => recordConjMinus r (Up r)) =
          residueFlatRecordMinus (residueFlatContourMinus (ordinaryRecordInput V).2.2.2)
        rw [hCfm]
        funext r; change recordConjMinus r (Up r) = recordConjMinus r _
        rw [← congrFun hAp r]
    have hConjAB : IsInputConj a (conjInputRep a) :=
      hCechInv.2.2.1 a a b (conjInputRep a) ha hCin
        (hCechInv.2.2.2.2.2.2.2.1 a ha) hEqvBC hb_orig
    exact ⟨hCin, hConjAB, hCfp, hCfm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨hCin, hConjA, hFp1, hFm1⟩ := hMain a ha
    obtain ⟨hCCin, _, hFp2, hFm2⟩ := hMain (conjInputRep a) hCin
    have hCCeqA : OriginalInputEquiv (conjInputRep (conjInputRep a)) a := by
      refine (hReg.1 (conjInputRep (conjInputRep a)) a hCCin ha).mpr ⟨?_, ?_⟩
      · rw [hFp2, hFm1]
        funext r; exact hConj.2.2.2.1 r _
      · rw [hFm2, hFp1]
        funext r; exact hConj.2.2.1 r _
    exact ⟨hCin, hConjA, hCCeqA, hCechInv.2.2.2.2.2.2.2.2.1 _ _ hCCeqA⟩
  · intro a₁ a₂ ha₁ ha₂ hEqv
    obtain ⟨hC₁, _, hFp₁, hFm₁⟩ := hMain a₁ ha₁
    obtain ⟨hC₂, _, hFp₂, hFm₂⟩ := hMain a₂ ha₂
    have hRec := (hReg.1 a₁ a₂ ha₁ ha₂).mp hEqv
    refine (hReg.1 (conjInputRep a₁) (conjInputRep a₂) hC₁ hC₂).mpr ⟨?_, ?_⟩
    · rw [hFp₁, hFp₂, hRec.2]
    · rw [hFm₁, hFm₂, hRec.1]
  · intro a ha
    obtain ⟨hCin, hConjA, _, _⟩ := hMain a ha
    constructor
    · intro hReal
      have hAA : IsInputConj a a := (hCechInv.2.2.2.2.1 a).mpr hReal
      exact hCechInv.2.2.2.1 a (conjInputRep a) a hConjA hAA
    · intro hEqv
      have hAA : IsInputConj a a :=
        hCechInv.2.2.1 a a (conjInputRep a) a ha ha
          (hCechInv.2.2.2.2.2.2.2.1 a ha) hEqv hConjA
      exact (hCechInv.2.2.2.2.1 a).mp hAA

/-! ### Part 1: Coupled Reality `ordinaryCoupledReality Λ W = Γ_{star Λ}(𝔠(d_rec_Λ(W)))` -/

private lemma lr7_part1b_coupled
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hConj : T_8_4_conj_holomorphic)
    (hRecEq : T_8_4_record_reality_equiv)
    (hCechInv : T_8_4_cech_involution)
    (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι) (hW : IsOrdinaryTuple Λ W) :
    ordinaryCoupledReality Λ W =
      ordinaryRegister (star Λ) (ordinaryRecordInput (recordConjFreeLists (ordinaryRecordPair Λ W))) ∧
    IsOrdinaryTuple (star Λ) (ordinaryCoupledReality Λ W) ∧
    ordinaryRecordPair (star Λ) (ordinaryCoupledReality Λ W) =
      recordConjFreeLists (ordinaryRecordPair Λ W) ∧
    IsOriginalInput (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W)) ∧
    IsInputConj (ordinaryTupleDecodeInput Λ W)
      (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W)) ∧
    OriginalInputEquiv (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W))
      (conjInputRep (ordinaryTupleDecodeInput Λ W)) ∧
    OrdinaryTupleComparable (ordinaryCoupledReality (star Λ) (ordinaryCoupledReality Λ W)) W ∧
    OrdinaryTupleComparable W (ordinaryCoupledReality (star Λ) (ordinaryCoupledReality Λ W)) := by
  have h1a := lr7_part1a_conjInputRep hResCorr hFlatRec hReg hConj hRecEq hCechInv
  have hDec := hCounit.1 Λ ι W hW
  have haIn : IsOriginalInput (ordinaryTupleDecodeInput Λ W) := hDec.2.2.1
  have hConjRec : conjInputRep (ordinaryTupleDecodeInput Λ W) =
      ordinaryRecordInput (recordConjFreeLists (ordinaryRecordPair Λ W)) := by
    unfold conjInputRep ordinaryRecordPair
    congr 1
    funext r
    exact Prod.ext
      (congrArg (recordConjPlus r) (congrFun hDec.2.2.2.2 r))
      (congrArg (recordConjMinus r) (congrFun hDec.2.2.2.1 r))
  have hDefEq : ordinaryCoupledReality Λ W =
      ordinaryRegister (star Λ)
        (ordinaryRecordInput (recordConjFreeLists (ordinaryRecordPair Λ W))) := by
    unfold ordinaryCoupledReality
    rw [hConjRec]
  obtain ⟨hCin, hConjA, _, _⟩ := h1a.1 (ordinaryTupleDecodeInput Λ W) haIn
  have hRegC := hReg.2.1 (star Λ) (conjInputRep (ordinaryTupleDecodeInput Λ W)) hCin
  set Wc := ordinaryCoupledReality Λ W
  have hWc_ord : IsOrdinaryTuple (star Λ) Wc := hRegC.2.1
  have hWc_in : IsOriginalInput (ordinaryTupleDecodeInput (star Λ) Wc) := hRegC.2.2.2.2.2.1
  have hWc_eqv : OriginalInputEquiv (ordinaryTupleDecodeInput (star Λ) Wc)
      (conjInputRep (ordinaryTupleDecodeInput Λ W)) := hRegC.2.2.2.2.2.2.1
  have hWc_conj : IsInputConj (ordinaryTupleDecodeInput Λ W)
      (ordinaryTupleDecodeInput (star Λ) Wc) :=
    hCechInv.2.2.1 _ _ _ _ haIn hWc_in
      (hCechInv.2.2.2.2.2.2.2.1 _ haIn)
      (hCechInv.2.2.2.2.2.2.2.2.1 _ _ hWc_eqv) hConjA
  -- Compute ordinaryRecordPair (star Λ) Wc = recordConjFreeLists (ordinaryRecordPair Λ W)
  have hRecEq_c : ordinaryRecordPair (star Λ) Wc = recordConjFreeLists (ordinaryRecordPair Λ W) := by
    obtain ⟨_, _, Up, Um, _, _, hUp_f, hUm_f, hEnc_in, _, ha_eqv, _⟩ := hConjA
    obtain ⟨_, _, _, _, _, hFp⟩ := hFlatRec.1 Up hUp_f
    obtain ⟨_, _, _, _, _, hFm⟩ := hFlatRec.2 Um hUm_f
    have hArec := (hReg.1 _ _ haIn hEnc_in).mp ha_eqv
    have hUp_eq : Up = ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ :=
      (funext hFp).symm.trans (hArec.1.symm.trans hDec.2.2.2.1)
    have hUm_eq : Um = ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ :=
      (funext hFm).symm.trans (hArec.2.symm.trans hDec.2.2.2.2)
    have hCp_f : ResidueFactorialPlus (fun r => recordConjPlus r (Um r)) :=
      (hRecEq.2.2.2.2.2.1 Um).mp hUm_f
    have hCm_f : ResidueFactorialMinus (fun r => recordConjMinus r (Up r)) :=
      (hRecEq.2.2.2.2.1 Up).mp hUp_f
    have hVp : ResidueFactorialPlus (fun r => (recordConjFreeLists (ordinaryRecordPair Λ W) r).1) := by
      simpa only [recordConjFreeLists, ordinaryRecordPair, hUm_eq] using hCp_f
    have hVm : ResidueFactorialMinus (fun r => (recordConjFreeLists (ordinaryRecordPair Λ W) r).2) := by
      simpa only [recordConjFreeLists, ordinaryRecordPair, hUp_eq] using hCm_f
    obtain ⟨_, hCfp, hCfm⟩ := lr7_ordinaryRecordInput_valid hResCorr hFlatRec
      (recordConjFreeLists (ordinaryRecordPair Λ W)) hVp hVm
    funext r
    refine Prod.ext ?_ ?_
    · have h1 : ordinaryFreePlus (star Λ) Wc.U Wc.O Wc.φ Wc.ℓ Wc.lam Wc.aK Wc.τ Wc.β Wc.κ r =
          residueFlatRecordPlus (residueFlatContourPlus
            (conjInputRep (ordinaryTupleDecodeInput Λ W)).1.2.2) r :=
        congrFun hRegC.2.2.2.1 r
      change ordinaryFreePlus (star Λ) Wc.U Wc.O Wc.φ Wc.ℓ Wc.lam Wc.aK Wc.τ Wc.β Wc.κ r = _
      rw [h1, hConjRec, congrFun hCfp r]
    · have h2 : ordinaryFreeMinus (star Λ) Wc.U Wc.O Wc.φ Wc.ℓ Wc.lam Wc.aK Wc.τ Wc.β Wc.κ r =
          residueFlatRecordMinus (residueFlatContourMinus
            (conjInputRep (ordinaryTupleDecodeInput Λ W)).2.2.2) r :=
        congrFun hRegC.2.2.2.2.1 r
      change ordinaryFreeMinus (star Λ) Wc.U Wc.O Wc.φ Wc.ℓ Wc.lam Wc.aK Wc.τ Wc.β Wc.κ r = _
      rw [h2, hConjRec, congrFun hCfm r]
  -- Second application gives star (star Λ) = Λ and recordConjFreeLists² = id
  have hStarStar : star (star Λ) = Λ := star_star Λ
  have hCin2 := (h1a.1 _ hWc_in).1
  have hRegC2 := hReg.2.1 (star (star Λ)) (conjInputRep (ordinaryTupleDecodeInput (star Λ) Wc)) hCin2
  set Wcc := ordinaryCoupledReality (star Λ) Wc
  have hWcc_ord : IsOrdinaryTuple Λ Wcc := by rw [← hStarStar]; exact hRegC2.2.1
  have hWcc_eqv : OriginalInputEquiv (ordinaryTupleDecodeInput (star (star Λ)) Wcc)
      (conjInputRep (ordinaryTupleDecodeInput (star Λ) Wc)) := hRegC2.2.2.2.2.2.2.1
  have hCCeq : OriginalInputEquiv (ordinaryTupleDecodeInput Λ Wcc) (ordinaryTupleDecodeInput Λ W) := by
    have hStep1 : OriginalInputEquiv (ordinaryTupleDecodeInput Λ Wcc)
        (conjInputRep (ordinaryTupleDecodeInput (star Λ) Wc)) := by
      simpa only [hStarStar] using hWcc_eqv
    have hStep2 : OriginalInputEquiv (conjInputRep (ordinaryTupleDecodeInput (star Λ) Wc))
        (conjInputRep (conjInputRep (ordinaryTupleDecodeInput Λ W))) :=
      h1a.2.1 _ _ hWc_in hCin hWc_eqv
    have hStep3 := (h1a.1 _ haIn).2.2.1
    exact hCechInv.2.2.2.2.2.2.2.2.2 _ _ _ hStep1
      (hCechInv.2.2.2.2.2.2.2.2.2 _ _ _ hStep2 hStep3)
  have hCmp1 : OrdinaryTupleComparable Wcc W :=
    (hCounit.2.2.2.1 Λ Bool ι Wcc W hWcc_ord hW).mpr hCCeq
  have hCmp2 : OrdinaryTupleComparable W Wcc :=
    (hCounit.2.2.2.1 Λ ι Bool W Wcc hW hWcc_ord).mpr
      (hCechInv.2.2.2.2.2.2.2.2.1 _ _ hCCeq)
  exact ⟨hDefEq, hWc_ord, hRecEq_c, hWc_in, hWc_conj, hWc_eqv, hCmp1, hCmp2⟩

private lemma lr7_part1
    (hMetLvl : T_2_4_metric_level)
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hRayRec : T_4_3_ray_recognition)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hOrdPhys : T_8_3_ordinary_physical_arrows_v1)
    (hConj : T_8_4_conj_holomorphic)
    (hRecEq : T_8_4_record_reality_equiv)
    (hCechInv : T_8_4_cech_involution)
    (hRayReal : T_8_4_ray_affine_reality_v1) :
    ((∀ a : OriginalInputRep, IsOriginalInput a →
        IsOriginalInput (conjInputRep a) ∧
        IsInputConj a (conjInputRep a) ∧
        OriginalInputEquiv (conjInputRep (conjInputRep a)) a ∧
        OriginalInputEquiv a (conjInputRep (conjInputRep a))) ∧
      (∀ a₁ a₂ : OriginalInputRep, IsOriginalInput a₁ → IsOriginalInput a₂ →
        OriginalInputEquiv a₁ a₂ →
        OriginalInputEquiv (conjInputRep a₁) (conjInputRep a₂)) ∧
      (∀ a : OriginalInputRep, IsOriginalInput a →
        (IsLorentzRealInput a ↔ OriginalInputEquiv (conjInputRep a) a))) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ordinaryCoupledReality Λ W =
        ordinaryRegister (star Λ) (ordinaryRecordInput (recordConjFreeLists (ordinaryRecordPair Λ W))) ∧
      IsOrdinaryTuple (star Λ) (ordinaryCoupledReality Λ W) ∧
      ordinaryRecordPair (star Λ) (ordinaryCoupledReality Λ W) =
        recordConjFreeLists (ordinaryRecordPair Λ W) ∧
      IsOriginalInput (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W)) ∧
      IsInputConj (ordinaryTupleDecodeInput Λ W)
        (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W)) ∧
      OriginalInputEquiv (ordinaryTupleDecodeInput (star Λ) (ordinaryCoupledReality Λ W))
        (conjInputRep (ordinaryTupleDecodeInput Λ W)) ∧
      OrdinaryTupleComparable (ordinaryCoupledReality (star Λ) (ordinaryCoupledReality Λ W)) W ∧
      OrdinaryTupleComparable W (ordinaryCoupledReality (star Λ) (ordinaryCoupledReality Λ W))) ∧
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      (OrdinaryTupleComparable W₁ W₂ ↔
        OrdinaryTupleComparable (ordinaryCoupledReality Λ W₁) (ordinaryCoupledReality Λ W₂)) ∧
      (OrdinaryTupleComparable W₁ W₂ →
        OrdinaryTupleComparable (ordinaryCoupledReality Λ W₂) (ordinaryCoupledReality Λ W₁))) ∧
    (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      ∀ (gS : MetricField), RayRecoversT S gS →
        IsRayObjectT (star Λ) (conjRayTuple S) ∧
        RayRecoversT (conjRayTuple S) (conjMetric gS) ∧
        ∀ (δ₁ ρ₁ δ₂ ρ₂ : ℝ),
          IsOriginalInput (germInput Λ gS δ₁ ρ₁) →
          IsOriginalInput (germInput (star Λ) (conjMetric gS) δ₂ ρ₂) →
          OrdinaryTupleComparable
            (ordinaryRegister (star Λ) (germInput (star Λ) (conjMetric gS) δ₂ ρ₂))
            (ordinaryCoupledReality Λ (ordinaryRegister Λ (germInput Λ gS δ₁ ρ₁))) ∧
          OrdinaryTupleComparable
            (ordinaryCoupledReality Λ (ordinaryRegister Λ (germInput Λ gS δ₁ ρ₁)))
            (ordinaryRegister (star Λ) (germInput (star Λ) (conjMetric gS) δ₂ ρ₂))) := by
  have h1a := lr7_part1a_conjInputRep hResCorr hFlatRec hReg hConj hRecEq hCechInv
  have h1b := lr7_part1b_coupled hResCorr hFlatRec hReg hCounit hConj hRecEq hCechInv
  refine ⟨h1a, h1b, ?_, ?_⟩
  · -- (1c) OrdinaryTupleComparable invariance
    intro Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂
    have hc₁ := h1b Λ ι₁ W₁ hW₁
    have hc₂ := h1b Λ ι₂ W₂ hW₂
    have hIff : OrdinaryTupleComparable W₁ W₂ ↔
        OrdinaryTupleComparable (ordinaryCoupledReality Λ W₁) (ordinaryCoupledReality Λ W₂) := by
      rw [hOrdPhys.1.1 Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂,
        hOrdPhys.1.1 (star Λ) Bool Bool _ _ hc₁.2.1 hc₂.2.1,
        hc₁.2.2.1, hc₂.2.2.1]
      constructor
      · intro h; rw [h]
      · intro h
        have h2 := congrArg recordConjFreeLists h
        rwa [lr7_recordConjFreeLists_inv hConj, lr7_recordConjFreeLists_inv hConj] at h2
    refine ⟨hIff, fun hC => ?_⟩
    have hEq := (hOrdPhys.1.1 Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂).mp hC
    rw [hOrdPhys.1.1 (star Λ) Bool Bool _ _ hc₂.2.1 hc₁.2.1, hc₁.2.2.1, hc₂.2.2.1, hEq]
  · -- (1d) Intertwining Γ ∘ ℰ with conjRayTuple
    intro Λ ι hι S hS gS hgS
    have hSc : IsRayObjectT (star Λ) (conjRayTuple S) := hRayReal.2.1.1 Λ ι S hS
    have hgSc : RayRecoversT (conjRayTuple S) (conjMetric gS) := hRayReal.2.1.2.1 ι S gS hgS
    refine ⟨hSc, hgSc, ?_⟩
    intro δ₁ ρ₁ δ₂ ρ₂ hIn₁ hIn₂
    obtain ⟨⟨g₀, hg₀_rec, hg₀_ein⟩, hUniq⟩ := (hRayRec Λ ι hι S hS).1
    have hGermEq : gS =ᶠ[𝓝 (0 : Point)] g₀ := hUniq gS g₀ hgS hg₀_rec
    have hConjGermEq : conjMetric gS =ᶠ[𝓝 (0 : Point)] conjMetric g₀ := by
      have hCont : Continuous (LorentzWavePair.sigma : Point → Point) :=
        LorentzWavePair.sigmaCLM.continuous
      have hσ0 : LorentzWavePair.sigma (0 : Point) = 0 := map_zero LorentzWavePair.sigmaCLM
      have hTend : Tendsto (LorentzWavePair.sigma : Point → Point) (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        simpa only [hσ0] using (hCont.continuousAt (x := (0 : Point))).tendsto
      filter_upwards [hTend.eventually hGermEq] with x hx
      unfold conjMetric
      rw [hx]
    have hgS_rec_eq := hConj.2.2.2.2.2.2.2.2.1 Λ gS g₀ hGermEq
    have hcgS_rec_eq := hConj.2.2.2.2.2.2.2.2.1 (star Λ) (conjMetric gS) (conjMetric g₀) hConjGermEq
    have hcg₀_ein : IsMarkedEinsteinGerm (star Λ) (conjMetric g₀) :=
      hConj.2.2.2.2.2.2.1 Λ g₀ hg₀_ein
    have hFac₀ := (hMetLvl Λ).2.1 g₀ hg₀_ein
    have hFacC := (hMetLvl (star Λ)).2.1 (conjMetric g₀) hcg₀_ein
    have hgS_fp : ResidueFactorialPlus (germPlusRecord Λ gS) := by
      have hp : germPlusRecord Λ gS = germPlusRecord Λ g₀ := funext fun r => (hgS_rec_eq r).1
      rw [hp]; exact hFac₀.1
    have hgS_fm : ResidueFactorialMinus (germMinusRecord Λ gS) := by
      have hm : germMinusRecord Λ gS = germMinusRecord Λ g₀ := funext fun r => (hgS_rec_eq r).2
      rw [hm]; exact hFac₀.2.1
    have hcgS_fp : ResidueFactorialPlus (germPlusRecord (star Λ) (conjMetric gS)) := by
      have hp : germPlusRecord (star Λ) (conjMetric gS) = germPlusRecord (star Λ) (conjMetric g₀) :=
        funext fun r => (hcgS_rec_eq r).1
      rw [hp]; exact hFacC.1
    have hcgS_fm : ResidueFactorialMinus (germMinusRecord (star Λ) (conjMetric gS)) := by
      have hm : germMinusRecord (star Λ) (conjMetric gS) = germMinusRecord (star Λ) (conjMetric g₀) :=
        funext fun r => (hcgS_rec_eq r).2
      rw [hm]; exact hFacC.2.1
    have hg₀_det : (g₀ 0).det ≠ 0 := by
      rw [hg₀_ein.2.2.1]
      exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
    have hConjRec₀ := hConj.2.2.2.2.2.2.2.2.2.1 Λ g₀ hg₀_ein.1 hg₀_det
    obtain ⟨_, _, _, _, _, hFp1⟩ := hFlatRec.1 (germPlusRecord Λ gS) hgS_fp
    obtain ⟨_, _, _, _, _, hFm1⟩ := hFlatRec.2 (germMinusRecord Λ gS) hgS_fm
    obtain ⟨_, _, _, _, _, hFp2⟩ := hFlatRec.1 (germPlusRecord (star Λ) (conjMetric gS)) hcgS_fp
    obtain ⟨_, _, _, _, _, hFm2⟩ := hFlatRec.2 (germMinusRecord (star Λ) (conjMetric gS)) hcgS_fm
    have hReg₁ := hReg.2.1 Λ (germInput Λ gS δ₁ ρ₁) hIn₁
    have hReg₂ := hReg.2.1 (star Λ) (germInput (star Λ) (conjMetric gS) δ₂ ρ₂) hIn₂
    set W₁ := ordinaryRegister Λ (germInput Λ gS δ₁ ρ₁)
    set W₂ := ordinaryRegister (star Λ) (germInput (star Λ) (conjMetric gS) δ₂ ρ₂)
    have hW₁_ord : IsOrdinaryTuple Λ W₁ := hReg₁.2.1
    have hW₂_ord : IsOrdinaryTuple (star Λ) W₂ := hReg₂.2.1
    have hc₁ := h1b Λ Bool W₁ hW₁_ord
    have hRecEq : ordinaryRecordPair (star Λ) W₂ =
        ordinaryRecordPair (star Λ) (ordinaryCoupledReality Λ W₁) := by
      rw [hc₁.2.2.1]
      funext r
      refine Prod.ext ?_ ?_
      · have hp2 : ordinaryFreePlus (star Λ) W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ r =
            germPlusRecord (star Λ) (conjMetric gS) r :=
          (congrFun hReg₂.2.2.2.1 r).trans (hFp2 r)
        have hm1 : ordinaryFreeMinus Λ W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ r =
            germMinusRecord Λ gS r :=
          (congrFun hReg₁.2.2.2.2.1 r).trans (hFm1 r)
        change ordinaryFreePlus (star Λ) W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ r =
          recordConjPlus r (ordinaryFreeMinus Λ W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ r)
        rw [hp2, hm1, (hcgS_rec_eq r).1, (hConjRec₀ r).1, (hgS_rec_eq r).2]
      · have hm2 : ordinaryFreeMinus (star Λ) W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ r =
            germMinusRecord (star Λ) (conjMetric gS) r :=
          (congrFun hReg₂.2.2.2.2.1 r).trans (hFm2 r)
        have hp1 : ordinaryFreePlus Λ W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ r =
            germPlusRecord Λ gS r :=
          (congrFun hReg₁.2.2.2.1 r).trans (hFp1 r)
        change ordinaryFreeMinus (star Λ) W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ r =
          recordConjMinus r (ordinaryFreePlus Λ W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ r)
        rw [hm2, hp1, (hcgS_rec_eq r).2, (hConjRec₀ r).2, (hgS_rec_eq r).1]
    exact ⟨(hOrdPhys.1.1 (star Λ) Bool Bool W₂ _ hW₂_ord hc₁.2.1).mpr hRecEq,
      (hOrdPhys.1.1 (star Λ) Bool Bool _ W₂ hc₁.2.1 hW₂_ord).mpr hRecEq.symm⟩

/-! ### Part 2: Grand Lorentzian Reality Classification Equivalence (`Λ : ℝ`) -/

private lemma lr7_part2
    (hMetLvl : T_2_4_metric_level)
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hOrdPhys : T_8_3_ordinary_physical_arrows_v1)
    (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge)
    (hRecEq : T_8_4_record_reality_equiv)
    (hCechInv : T_8_4_cech_involution)
    (hSurjUniq : T_8_4_prop84_surj_uniq)
    (hGenReal : T_8_4_prop84_generation)
    (hRayReal : T_8_4_ray_affine_reality_v1) :
    (∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
      (IsLorentzRealFreeLists (Λ : ℂ) (ordinaryRecordPair (Λ : ℂ) W) ↔
        IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W)) ∧
      (IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W) ↔
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W) ∧
      (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        OrdinaryTupleComparable W (ordinaryCoupledReality (Λ : ℂ) W)) ∧
      (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        ∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
          ∃ g : MetricField, IsComplexificationOf g gR ∧
            germPlusRecord (Λ : ℂ) g =
              ordinaryFreePlus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
            germMinusRecord (Λ : ℂ) g =
              ordinaryFreeMinus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ)) ∧
    (∀ (P : GenerationPresentation), IsP59RepairPresentation P → HasSinglePRoundTrip P →
      ∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
        ∀ (Wc : CartanGenerationWitness 0) (B : AnalyticGenerationNormalization 0),
          IsGeneratedRayAtOne (singleGenerationInput (Λ : ℂ) (ordinaryTupleDecodeInput (Λ : ℂ) W))
            Wc B 0 →
          (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
            ∃ h : RayHom K5Chart K5Chart, IsRayRealityInvolution (B.ray 0 1) h) ∧
          (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
            RayComparableT (B.ray 0 1) (conjRayTuple (B.ray 0 1)))) ∧
    (∀ (Λ : ℝ) (gR : RealMetricField), IsMarkedRealLorentzEinsteinGerm Λ gR →
      ∃ (W : OrdinaryTuple Bool) (g : MetricField),
        IsOrdinaryTuple (Λ : ℂ) W ∧
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ∧
        OrdinaryTupleComparable W (ordinaryCoupledReality (Λ : ℂ) W) ∧
        IsComplexificationOf g gR ∧
        germRecordPair (Λ : ℂ) g = ordinaryRecordPair (Λ : ℂ) W) ∧
    (∀ (Λ : ℝ) (ι₁ ι₂ : Type) (gR₁ gR₂ : RealMetricField) (g₁ g₂ : MetricField)
        (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsMarkedRealLorentzEinsteinGerm Λ gR₁ →
      IsMarkedRealLorentzEinsteinGerm Λ gR₂ →
      IsComplexificationOf g₁ gR₁ →
      IsComplexificationOf g₂ gR₂ →
      IsOrdinaryTuple (Λ : ℂ) W₁ →
      IsOrdinaryTuple (Λ : ℂ) W₂ →
      germRecordPair (Λ : ℂ) g₁ = ordinaryRecordPair (Λ : ℂ) W₁ →
      germRecordPair (Λ : ℂ) g₂ = ordinaryRecordPair (Λ : ℂ) W₂ →
      (RealFixedMarkIsometric gR₁ gR₂ ↔ OrdinaryTupleComparable W₁ W₂)) := by
  have h1a := lr7_part1a_conjInputRep hResCorr hFlatRec hReg hConj hRecEq hCechInv
  have h1b := lr7_part1b_coupled hResCorr hFlatRec hReg hCounit hConj hRecEq hCechInv
  have hPart2a : ∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
      (IsLorentzRealFreeLists (Λ : ℂ) (ordinaryRecordPair (Λ : ℂ) W) ↔
        IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W)) ∧
      (IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W) ↔
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W) ∧
      (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        OrdinaryTupleComparable W (ordinaryCoupledReality (Λ : ℂ) W)) ∧
      (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        ∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
          ∃ g : MetricField, IsComplexificationOf g gR ∧
            germPlusRecord (Λ : ℂ) g =
              ordinaryFreePlus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
            germMinusRecord (Λ : ℂ) g =
              ordinaryFreeMinus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ) := by
    intro Λ ι W hW
    have hstar : star (Λ : ℂ) = (Λ : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hc := h1b (Λ : ℂ) ι W hW
    have hWc_ord : IsOrdinaryTuple (Λ : ℂ) (ordinaryCoupledReality (Λ : ℂ) W) := by
      simpa only [hstar] using hc.2.1
    have hWc_rec : ordinaryRecordPair (Λ : ℂ) (ordinaryCoupledReality (Λ : ℂ) W) =
        recordConjFreeLists (ordinaryRecordPair (Λ : ℂ) W) := by
      simpa only [hstar] using hc.2.2.1
    have hWc_eqv : OriginalInputEquiv (ordinaryTupleDecodeInput (Λ : ℂ) (ordinaryCoupledReality (Λ : ℂ) W))
        (conjInputRep (ordinaryTupleDecodeInput (Λ : ℂ) W)) := by
      simpa only [hstar] using hc.2.2.2.2.2.1
    have hDec := hCounit.1 (Λ : ℂ) ι W hW
    have h3 : OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        IsLorentzRealFreeLists (Λ : ℂ) (ordinaryRecordPair (Λ : ℂ) W) := by
      rw [hOrdPhys.1.1 (Λ : ℂ) Bool ι _ W hWc_ord hW, hWc_rec,
        lr7_lorentzRealFreeLists_iff_fixed hConj Λ]
    have h2 : IsLorentzRealInput (ordinaryTupleDecodeInput (Λ : ℂ) W) ↔
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W := by
      rw [h1a.2.2 _ hDec.2.2.1, hCounit.2.2.2.1 (Λ : ℂ) Bool ι _ W hWc_ord hW]
      constructor
      · intro hE
        exact hCechInv.2.2.2.2.2.2.2.2.2 _ _ _ hWc_eqv hE
      · intro hE
        exact hCechInv.2.2.2.2.2.2.2.2.2 _ _ _
          (hCechInv.2.2.2.2.2.2.2.2.1 _ _ hWc_eqv) hE
    have hSym : OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        OrdinaryTupleComparable W (ordinaryCoupledReality (Λ : ℂ) W) := by
      rw [hOrdPhys.1.1 (Λ : ℂ) Bool ι _ W hWc_ord hW,
        hOrdPhys.1.1 (Λ : ℂ) ι Bool W _ hW hWc_ord, eq_comm]
    have h4 : OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        ∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
          ∃ g : MetricField, IsComplexificationOf g gR ∧
            germPlusRecord (Λ : ℂ) g =
              ordinaryFreePlus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
            germMinusRecord (Λ : ℂ) g =
              ordinaryFreeMinus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ := by
      rw [h3]
      constructor
      · intro hReal
        obtain ⟨hM, _, _, hhM_ein, _, _, hhM_rec⟩ := hOrdPhys.1.2.2.1 (Λ : ℂ) ι W hW
        have hFac := (hMetLvl (Λ : ℂ)).2.1 hM hhM_ein
        have hUp_eq : ordinaryFreePlus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ =
            germPlusRecord (Λ : ℂ) hM := by
          funext r; exact (congrArg Prod.fst (congrFun hhM_rec r)).symm
        have hUp_fac : ResidueFactorialPlus
            (ordinaryFreePlus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ) := by
          rw [hUp_eq]; exact hFac.1
        obtain ⟨gR, g, _, hgR, _, _, hg_cpx, _, hgp, hgm, _⟩ :=
          hGenReal.1 Λ (ordinaryFreePlus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ) hUp_fac
        refine ⟨gR, hgR, g, hg_cpx, hgp, ?_⟩
        funext r
        rw [congrFun hgm r]
        exact (hReal.2 r).symm
      · rintro ⟨gR, hgR, g, hg_cpx, hgp, hgm⟩
        have hg_ein : IsMarkedEinsteinGerm (Λ : ℂ) g := hBridge.2.2.2.1 Λ g gR hgR hg_cpx
        have hPair := hConj.2.2.2.2.2.2.2.2.2.2 (Λ : ℂ) g hg_ein hg_cpx.2.1
        unfold IsLorentzRealFreeLists ordinaryRecordPair
        change IsLorentzRealRecordPair (Λ : ℂ)
          (ordinaryFreePlus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ)
          (ordinaryFreeMinus (Λ : ℂ) W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ)
        rw [← hgp, ← hgm]
        exact hPair
    exact ⟨h3.symm.trans h2.symm, h2, hSym, h4⟩
  refine ⟨hPart2a, ?_, ?_, ?_⟩
  · -- (2b) Generated ray reality involution equivalence
    intro P hP59 hPRT Λ ι W hW Wc B hGen
    obtain ⟨gW, hgW_rec, _, hgWp, hgWm, _, _⟩ :=
      ((hCounit.2.2.2.2 P hP59 hPRT).1 (Λ : ℂ) ι W hW).2 Wc B hGen
    have hRayEq := hRayReal.2.2.1 Λ K5Chart inferInstance (B.ray 0 1) hGen.1 gW hgW_rec
    have hFixedIff : OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) gW) (germMinusRecord (Λ : ℂ) gW) := by
      have hA := hPart2a Λ ι W hW
      rw [← hA.2.1, ← hA.1]
      unfold IsLorentzRealFreeLists ordinaryRecordPair
      rw [hgWp, hgWm]
    exact ⟨hFixedIff.trans (hRayEq.2.2.1.trans hRayEq.2.2.2.1), hFixedIff.trans hRayEq.2.2.1⟩
  · -- (2c-i) Surjectivity from real Lorentz Einstein germs to c-real ordinary objects
    intro Λ gR hgR
    obtain ⟨g, _, hg_cpx, _, hg_fp, hg_fm, _, δ₀, ρ₀, hg_in, _⟩ := hSurjUniq.1 Λ gR hgR
    have hRegG := hReg.2.1 (Λ : ℂ) (germInput (Λ : ℂ) g δ₀ ρ₀) hg_in
    set W := ordinaryRegister (Λ : ℂ) (germInput (Λ : ℂ) g δ₀ ρ₀)
    have hW_ord : IsOrdinaryTuple (Λ : ℂ) W := hRegG.2.1
    obtain ⟨_, _, _, _, _, hFp⟩ := hFlatRec.1 (germPlusRecord (Λ : ℂ) g) hg_fp
    obtain ⟨_, _, _, _, _, hFm⟩ := hFlatRec.2 (germMinusRecord (Λ : ℂ) g) hg_fm
    have hW_rec : germRecordPair (Λ : ℂ) g = ordinaryRecordPair (Λ : ℂ) W := by
      funext r
      refine Prod.ext ?_ ?_
      · exact ((congrFun hRegG.2.2.2.1 r).trans (hFp r)).symm
      · exact ((congrFun hRegG.2.2.2.2.1 r).trans (hFm r)).symm
    have hA := hPart2a Λ Bool W hW_ord
    have hFix : OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W :=
      hA.2.2.2.mpr ⟨gR, hgR, g, hg_cpx,
        funext fun r => congrArg Prod.fst (congrFun hW_rec r),
        funext fun r => congrArg Prod.snd (congrFun hW_rec r)⟩
    exact ⟨W, g, hW_ord, hFix, hA.2.2.1.mp hFix, hg_cpx, hW_rec⟩
  · -- (2c-ii) RealFixedMarkIsometric ↔ OrdinaryTupleComparable
    intro Λ ι₁ ι₂ gR₁ gR₂ g₁ g₂ W₁ W₂ hgR₁ hgR₂ hc₁ hc₂ hW₁ hW₂ hRec₁ hRec₂
    have hRealIso := (hSurjUniq.2 Λ gR₁ gR₂ g₁ g₂ hgR₁ hgR₂ hc₁ hc₂).1
    have hPair₁ := hConj.2.2.2.2.2.2.2.2.2.2 (Λ : ℂ) g₁
      (hBridge.2.2.2.1 Λ g₁ gR₁ hgR₁ hc₁) hc₁.2.1
    have hPair₂ := hConj.2.2.2.2.2.2.2.2.2.2 (Λ : ℂ) g₂
      (hBridge.2.2.2.1 Λ g₂ gR₂ hgR₂ hc₂) hc₂.2.1
    rw [hRealIso, hOrdPhys.1.1 (Λ : ℂ) ι₁ ι₂ W₁ W₂ hW₁ hW₂, ← hRec₁, ← hRec₂]
    constructor
    · intro hp
      funext r
      refine Prod.ext (congrFun hp r) ?_
      change germMinusRecord (Λ : ℂ) g₁ r = germMinusRecord (Λ : ℂ) g₂ r
      rw [hPair₁.2 r, hPair₂.2 r, congrFun hp r]
    · intro hEq
      funext r
      exact congrArg Prod.fst (congrFun hEq r)

/-! ### Part 3: Conjugation Equivariance, Real Locus Preservation, Real Hom Bijection, and Real Groupoid -/

private lemma lr7_part3
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hOrdPhys : T_8_3_ordinary_physical_arrows_v1)
    (hConj : T_8_4_conj_holomorphic)
    (hRecEq : T_8_4_record_reality_equiv)
    (hCechInv : T_8_4_cech_involution)
    (hRealSpin : T_8_4_real_spin_arrows_v1) :
    ((∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔
            IsOrdinaryPhysicalArrow (star Λ)
              (ordinaryCoupledReality Λ W₁) (LorentzWavePair.sigma a) (spinConj A)
              (ordinaryCoupledReality Λ W₂)) ∧
      (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          IsOrdinaryPhysicalArrow Λ W₁ a A W₂ →
          OrdinaryTupleComparable
            (ordinaryCoupledReality Λ (ordinaryPushforward Λ a A W₂))
            (ordinaryPushforward (star Λ) (LorentzWavePair.sigma a) (spinConj A)
              (ordinaryCoupledReality Λ W₂)) ∧
          OrdinaryTupleComparable
            (ordinaryPushforward (star Λ) (LorentzWavePair.sigma a) (spinConj A)
              (ordinaryCoupledReality Λ W₂))
            (ordinaryCoupledReality Λ (ordinaryPushforward Λ a A W₂)))) ∧
    ((∀ (Λ : ℝ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple (Λ : ℂ) W₁ → IsOrdinaryTuple (Λ : ℂ) W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          IsOrdinaryRealPhysicalArrow Λ W₁ a A W₂ →
          (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W₂) W₂ ↔
            OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W₁) W₁) ∧
          IsOrdinaryRealPhysicalArrow Λ W₂
            (inverseInstruction a A).1 (inverseInstruction a A).2 W₁) ∧
      (∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι),
        IsOrdinaryTuple (Λ : ℂ) W →
        OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W →
        ∀ (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
          IsMarkedNormalEinsteinOn (Λ : ℂ) h ρh →
          IsLorentzRealGerm h →
          IsRadialFrameOn h ρh Eh →
          germRecordPair (Λ : ℂ) h = ordinaryRecordPair (Λ : ℂ) W →
          ∀ a ∈ Metric.ball (0 : Point) ρh, LorentzWavePair.sigma a = a →
          ∀ A : FullSpinGroup.Spin, IsRealLorentzSpin A →
            let W_rep := ordinaryPushforward (Λ : ℂ) a A W
            IsOrdinaryTuple (Λ : ℂ) W_rep ∧
            OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W_rep) W_rep ∧
            OrdinaryTupleComparable W_rep (ordinaryCoupledReality (Λ : ℂ) W_rep) ∧
            IsOrdinaryRealPhysicalArrow Λ W_rep a A W ∧
            IsOrdinaryRealPhysicalArrow Λ W
              (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep ∧
            OrdinaryTupleComparable
              (ordinaryPushforward (Λ : ℂ) (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep)
              W ∧
            OrdinaryTupleComparable W
              (ordinaryPushforward (Λ : ℂ) (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep))) ∧
    ((∀ (Λ : ℝ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple (Λ : ℂ) W₁ → IsOrdinaryTuple (Λ : ℂ) W₂ →
        ∀ (gR₁ gR₂ : RealMetricField) (g₁ g₂ : MetricField),
          IsMarkedRealLorentzEinsteinGerm Λ gR₁ →
          IsMarkedRealLorentzEinsteinGerm Λ gR₂ →
          IsComplexificationOf g₁ gR₁ →
          IsComplexificationOf g₂ gR₂ →
          germRecordPair (Λ : ℂ) g₁ = ordinaryRecordPair (Λ : ℂ) W₁ →
          germRecordPair (Λ : ℂ) g₂ = ordinaryRecordPair (Λ : ℂ) W₂ →
          ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
            IsMarkedNormalEinsteinOn (Λ : ℂ) hN₂ ρ₂ →
            IsLorentzRealGerm hN₂ →
            IsRadialFrameOn hN₂ ρ₂ E₂ →
            AnalyticAt ℂ φ₂ 0 → φ₂ 0 = 0 → HasFDerivAt φ₂ (ContinuousLinearMap.id ℂ Point) 0 →
            AnalyticAt ℂ ψ₂ 0 → ψ₂ 0 = 0 → HasFDerivAt ψ₂ (ContinuousLinearMap.id ℂ Point) 0 →
            (fun x => ψ₂ (φ₂ x)) =ᶠ[𝓝 (0 : Point)] id →
            (fun x => φ₂ (ψ₂ x)) =ᶠ[𝓝 (0 : Point)] id →
            (∀ x ∈ Metric.ball (0 : Point) ρ₂,
              AnalyticAt ℂ φ₂ x ∧ AnalyticAt ℂ ψ₂ (φ₂ x) ∧ ψ₂ (φ₂ x) = x ∧
              ActualNonlinearMetricPullback.pullback φ₂ g₂ =ᶠ[𝓝 x] hN₂ ∧
              ActualNonlinearMetricPullback.pullback ψ₂ hN₂ =ᶠ[𝓝 (φ₂ x)] g₂ ∧
              φ₂ (LorentzWavePair.sigma x) = LorentzWavePair.sigma (φ₂ x) ∧
              E₂ (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (E₂ x)) →
            (∀ u ∈ realBall ρ₂,
              ∀ᶠ v in 𝓝 (realifyMap φ₂ u), ∀ i j,
                toPhysMetric g₂ (ofRealVec v) i j = (gR₂ v i j : ℂ)) →
            let U_hR : Set RealPoint :=
              {u : RealPoint | realifyMap ψ₂ u ∈ realBall ρ₂ ∧ realifyMap φ₂ (realifyMap ψ₂ u) = u}
            let EhR : RealPoint → Matrix (Fin 4) (Fin 4) ℝ :=
              fun u => realJacobian (realifyMap φ₂) (realifyMap ψ₂ u) *
                realFrameOfComplex (E₂ (realToPoint (realifyMap ψ₂ u)))
            let RealOrd := {p : Point × FullSpinGroup.Spin //
              p.1 ∈ Metric.ball (0 : Point) ρ₂ ∧ IsOrdinaryRealPhysicalArrow Λ W₁ p.1 p.2 W₂}
            let RealMet := {q : (RealPoint → RealPoint) × FullSpinGroup.Spin //
              IsRealPhysicalSpinIsometry gR₁ gR₂ U_hR EhR q.1 q.2}
            let QRealMet := Quot (fun q₁ q₂ : RealMet => RealPhysicalSpinArrowGermEq q₁.1 q₂.1)
            ∃ eRealOrdMet : RealOrd ≃ QRealMet,
              ∀ q : RealMet,
                (eRealOrdMet.symm (Quot.mk _ q)).1 =
                  (realToPoint (realifyMap ψ₂ (q.1.1 0)), q.1.2)) ∧
      (((0 : Point), FullSpinGroup.central) ≠ ((0 : Point), (1 : FullSpinGroup.Spin)) ∧
        ∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
          IsOrdinaryRealPhysicalArrow Λ W 0 1 W ∧
          IsOrdinaryRealPhysicalArrow Λ W 0 FullSpinGroup.central W) ∧
      (∀ (Λ : ℝ) (ι₂ ι₃ : Type) (W₂ : OrdinaryTuple ι₂) (W₃ : OrdinaryTuple ι₃),
        IsOrdinaryTuple (Λ : ℂ) W₂ → IsOrdinaryTuple (Λ : ℂ) W₃ →
        ∀ (h₃ h₂ : MetricField) (ρ₃ ρ₂ : ℝ)
          (E₃ E₂ : Point → Matrix Index Index ℂ),
          IsMarkedNormalEinsteinOn (Λ : ℂ) h₃ ρ₃ →
          IsLorentzRealGerm h₃ →
          IsRadialFrameOn h₃ ρ₃ E₃ →
          germRecordPair (Λ : ℂ) h₃ = ordinaryRecordPair (Λ : ℂ) W₃ →
          IsMarkedNormalEinsteinOn (Λ : ℂ) h₂ ρ₂ →
          IsLorentzRealGerm h₂ →
          IsRadialFrameOn h₂ ρ₂ E₂ →
          germRecordPair (Λ : ℂ) h₂ = ordinaryRecordPair (Λ : ℂ) W₂ →
          ∀ (a : Point) (A : FullSpinGroup.Spin),
            a ∈ Metric.ball (0 : Point) ρ₃ →
            IsOrdinaryRealPhysicalArrow Λ W₂ a A W₃ →
            (IsArrowComposite h₃ ρ₃ E₃ a A
                (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 ∧
              LorentzWavePair.sigma (inverseInstruction a A).1 = (inverseInstruction a A).1 ∧
              IsRealLorentzSpin (inverseInstruction a A).2) ∧
            (∃ δ > 0, δ ≤ ρ₂ ∧
              (∀ (ι₁ : Type) (W₁ : OrdinaryTuple ι₁), IsOrdinaryTuple (Λ : ℂ) W₁ →
                ∀ (b : Point) (B : FullSpinGroup.Spin),
                  b ∈ Metric.ball (0 : Point) δ →
                  IsOrdinaryRealPhysicalArrow Λ W₁ b B W₂ →
                  ∃! p : Point × FullSpinGroup.Spin,
                    IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                    p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                    IsOrdinaryRealPhysicalArrow Λ W₁ p.1 p.2 W₃) ∧
              (∀ b ∈ Metric.ball (0 : Point) δ, LorentzWavePair.sigma b = b →
                ∀ B : FullSpinGroup.Spin, IsRealLorentzSpin B →
                  ∃! p : Point × FullSpinGroup.Spin,
                    IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                    p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                    LorentzWavePair.sigma p.1 = p.1 ∧
                    IsRealLorentzSpin p.2 ∧
                    OrdinaryTupleComparable
                      (ordinaryPushforward (Λ : ℂ) b B (ordinaryPushforward (Λ : ℂ) a A W₃))
                      (ordinaryPushforward (Λ : ℂ) p.1 p.2 W₃) ∧
                    OrdinaryTupleComparable
                      (ordinaryPushforward (Λ : ℂ) p.1 p.2 W₃)
                      (ordinaryPushforward (Λ : ℂ) b B (ordinaryPushforward (Λ : ℂ) a A W₃)))) ∧
            (∀ B C : FullSpinGroup.Spin, IsRealLorentzSpin B → IsRealLorentzSpin C →
              ∃ δ > 0, δ ≤ ρ₂ ∧
                ∀ b ∈ Metric.ball (0 : Point) δ, LorentzWavePair.sigma b = b →
                ∀ c ∈ Metric.ball (0 : Point) δ, LorentzWavePair.sigma c = c →
                  ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                    IsArrowComposite h₃ ρ₃ E₃ a A b B ab AB ∧
                    IsArrowComposite h₃ ρ₃ E₃ ab AB c C dL LL ∧
                    IsArrowComposite h₂ ρ₂ E₂ b B c C bc BC ∧
                    IsArrowComposite h₃ ρ₃ E₃ a A bc BC dR LR ∧
                    LorentzWavePair.sigma ab = ab ∧ IsRealLorentzSpin AB ∧
                    LorentzWavePair.sigma bc = bc ∧ IsRealLorentzSpin BC ∧
                    LorentzWavePair.sigma dL = dL ∧ IsRealLorentzSpin LL ∧
                    dL = dR ∧ LL = LR))) := by
  have h1b := lr7_part1b_coupled hResCorr hFlatRec hReg hCounit hConj hRecEq hCechInv
  have hEquivArr : ∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔
          IsOrdinaryPhysicalArrow (star Λ)
            (ordinaryCoupledReality Λ W₁) (LorentzWavePair.sigma a) (spinConj A)
            (ordinaryCoupledReality Λ W₂) := by
    intro Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂ a A
    have hc₁ := h1b Λ ι₁ W₁ hW₁
    have hc₂ := h1b Λ ι₂ W₂ hW₂
    unfold IsOrdinaryPhysicalArrow
    rw [hc₁.2.2.1, hc₂.2.2.1]
    constructor
    · intro hArr
      exact hRealSpin.2.1.1 Λ _ _ a A hArr
    · intro hArrC
      have hBack := hRealSpin.2.1.1 (star Λ) _ _ (LorentzWavePair.sigma a) (spinConj A) hArrC
      rw [star_star Λ, LorentzWavePair.sigma_sigma a,
        hRealSpin.1.2.2.2.2.2.2.1 A,
        lr7_recordConjFreeLists_inv hConj, lr7_recordConjFreeLists_inv hConj] at hBack
      exact hBack
  have hFixIffReal : ∀ (Λ : ℝ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple (Λ : ℂ) W →
      (OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W) W ↔
        IsLorentzRealRecordPair (Λ : ℂ)
          (fun r => (ordinaryRecordPair (Λ : ℂ) W r).1)
          (fun r => (ordinaryRecordPair (Λ : ℂ) W r).2)) := by
    intro Λ ι W hW
    have hstar : star (Λ : ℂ) = (Λ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hc := h1b (Λ : ℂ) ι W hW
    have hWc_ord : IsOrdinaryTuple (Λ : ℂ) (ordinaryCoupledReality (Λ : ℂ) W) := by
      simpa only [hstar] using hc.2.1
    have hWc_rec : ordinaryRecordPair (Λ : ℂ) (ordinaryCoupledReality (Λ : ℂ) W) =
        recordConjFreeLists (ordinaryRecordPair (Λ : ℂ) W) := by
      simpa only [hstar] using hc.2.2.1
    rw [hOrdPhys.1.1 (Λ : ℂ) Bool ι _ W hWc_ord hW, hWc_rec]
    exact (lr7_lorentzRealFreeLists_iff_fixed hConj Λ (ordinaryRecordPair (Λ : ℂ) W)).symm
  refine ⟨⟨hEquivArr, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · -- (3a-ii) Representative action equivariance
    intro Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂ a A hArr
    have hc₁ := h1b Λ ι₁ W₁ hW₁
    have hc₂ := h1b Λ ι₂ W₂ hW₂
    have hPush := hOrdPhys.1.2.2.2.2.2 Λ ι₂ ι₁ W₂ W₁ hW₂ hW₁ a A hArr
    have hcPush := h1b Λ Bool (ordinaryPushforward Λ a A W₂) hPush.2.1
    have hArrC := (hEquivArr Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂ a A).mp hArr
    have hPushC := hOrdPhys.1.2.2.2.2.2 (star Λ) Bool Bool
      (ordinaryCoupledReality Λ W₂) (ordinaryCoupledReality Λ W₁) hc₂.2.1 hc₁.2.1
      (LorentzWavePair.sigma a) (spinConj A) hArrC
    have hRecEq1 : ordinaryRecordPair Λ (ordinaryPushforward Λ a A W₂) = ordinaryRecordPair Λ W₁ :=
      (hOrdPhys.1.1 Λ Bool ι₁ _ W₁ hPush.2.1 hW₁).mp hPush.2.2.2.1
    have hRecEq2 : ordinaryRecordPair (star Λ)
        (ordinaryPushforward (star Λ) (LorentzWavePair.sigma a) (spinConj A)
          (ordinaryCoupledReality Λ W₂)) =
        ordinaryRecordPair (star Λ) (ordinaryCoupledReality Λ W₁) :=
      (hOrdPhys.1.1 (star Λ) Bool Bool _ _ hPushC.2.1 hc₁.2.1).mp hPushC.2.2.2.1
    have hEqAll : ordinaryRecordPair (star Λ)
        (ordinaryCoupledReality Λ (ordinaryPushforward Λ a A W₂)) =
        ordinaryRecordPair (star Λ)
          (ordinaryPushforward (star Λ) (LorentzWavePair.sigma a) (spinConj A)
            (ordinaryCoupledReality Λ W₂)) := by
      rw [hcPush.2.2.1, hRecEq1, ← hc₁.2.2.1, hRecEq2]
    exact ⟨(hOrdPhys.1.1 (star Λ) Bool Bool _ _ hcPush.2.1 hPushC.2.1).mpr hEqAll,
      (hOrdPhys.1.1 (star Λ) Bool Bool _ _ hPushC.2.1 hcPush.2.1).mpr hEqAll.symm⟩
  · -- (3b-i) Real arrows preserve c-real locus and have real inverses
    intro Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂ a A hRealArr
    obtain ⟨hA_real, ha_real, hArr⟩ := hRealArr
    have hInvReal := hRealSpin.2.1.2.2 a A ha_real hA_real
    have hInvArr : IsOrdinaryPhysicalArrow (Λ : ℂ) W₂
        (inverseInstruction a A).1 (inverseInstruction a A).2 W₁ :=
      (hOrdPhys.2.2.1.1 (Λ : ℂ) ι₁ ι₂ W₁ W₂ hW₁ hW₂ a A).mp hArr
    refine ⟨?_, hInvReal.2, hInvReal.1, hInvArr⟩
    rw [hFixIffReal Λ ι₂ W₂ hW₂, hFixIffReal Λ ι₁ W₁ hW₁]
    constructor
    · intro h2
      exact hRealSpin.2.1.2.1 Λ _ _ a A h2 ha_real hA_real hArr
    · intro h1
      exact hRealSpin.2.1.2.1 Λ _ _ (inverseInstruction a A).1 (inverseInstruction a A).2
        h1 hInvReal.1 hInvReal.2 hInvArr
  · -- (3b-ii) Representative action Γ R_{a,A} d_rec preserves c-real locus on real ball
    intro Λ ι W hW hW_real h ρh Eh hh _ hEh hRec a ha ha_real A hA_real
    have hBall := hOrdPhys.1.2.2.2.2.1 (Λ : ℂ) ι W hW h ρh Eh hh hEh hRec a ha A
    have hInv := hOrdPhys.2.2.1.2.1 (Λ : ℂ) ι W hW h ρh Eh hh hEh hRec a ha A
    dsimp only at hBall ⊢
    set W_rep := ordinaryPushforward (Λ : ℂ) a A W
    have hWrep_ord : IsOrdinaryTuple (Λ : ℂ) W_rep := hBall.2.2.2.2.2.1
    have hArr_rep : IsOrdinaryPhysicalArrow (Λ : ℂ) W_rep a A W := hBall.2.2.2.2.2.2.2.1
    have hRealPairW : IsLorentzRealRecordPair (Λ : ℂ)
        (fun r => (ordinaryRecordPair (Λ : ℂ) W r).1)
        (fun r => (ordinaryRecordPair (Λ : ℂ) W r).2) :=
      (hFixIffReal Λ ι W hW).mp hW_real
    have hRealPairRep : IsLorentzRealRecordPair (Λ : ℂ)
        (fun r => (ordinaryRecordPair (Λ : ℂ) W_rep r).1)
        (fun r => (ordinaryRecordPair (Λ : ℂ) W_rep r).2) :=
      hRealSpin.2.1.2.1 Λ _ _ a A hRealPairW ha_real hA_real hArr_rep
    have hRep_fix1 : OrdinaryTupleComparable (ordinaryCoupledReality (Λ : ℂ) W_rep) W_rep :=
      (hFixIffReal Λ Bool W_rep hWrep_ord).mpr hRealPairRep
    have hstar : star (Λ : ℂ) = (Λ : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
    have hRep_c_ord : IsOrdinaryTuple (Λ : ℂ) (ordinaryCoupledReality (Λ : ℂ) W_rep) := by
      simpa only [hstar] using (h1b (Λ : ℂ) Bool W_rep hWrep_ord).2.1
    have hRep_fix2 : OrdinaryTupleComparable W_rep (ordinaryCoupledReality (Λ : ℂ) W_rep) :=
      (hOrdPhys.1.1 (Λ : ℂ) Bool Bool W_rep _ hWrep_ord hRep_c_ord).mpr
        ((hOrdPhys.1.1 (Λ : ℂ) Bool Bool _ W_rep hRep_c_ord hWrep_ord).mp hRep_fix1).symm
    have hInvReal := hRealSpin.2.1.2.2 a A ha_real hA_real
    exact ⟨hWrep_ord, hRep_fix1, hRep_fix2, ⟨hA_real, ha_real, hArr_rep⟩,
      ⟨hInvReal.2, hInvReal.1, hInv.2.2.2.2.2.1⟩,
      hInv.2.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2⟩
  · -- (3c-i) Real physical spin-isometry Hom bijection RealOrd ≃ QRealMet
    intro Λ ι₁ ι₂ W₁ W₂ _ _ gR₁ gR₂ g₁ g₂ hgR₁ hgR₂ hc₁ hc₂ hRec₁ hRec₂
      hN₂ ρ₂ E₂ φ₂ ψ₂ hhN₂ hhN₂_real hE₂ hφ_an hφ0 hφd hψ_an hψ0 hψd hψφ hφψ hball hrealball
    dsimp only
    obtain ⟨_, _, ⟨eRealSrcMet, heSpec⟩⟩ :=
      hRealSpin.2.2.2.1.2.1 Λ gR₁ gR₂ g₁ g₂ hgR₁ hgR₂ hc₁ hc₂
        hN₂ ρ₂ E₂ φ₂ ψ₂ hhN₂ hhN₂_real hE₂ hφ_an hφ0 hφd hψ_an hψ0 hψd hψφ hφψ hball hrealball
    let eRealOrdSrc :
        {p : Point × FullSpinGroup.Spin //
          p.1 ∈ Metric.ball (0 : Point) ρ₂ ∧ IsOrdinaryRealPhysicalArrow Λ W₁ p.1 p.2 W₂} ≃
        {p : Point × FullSpinGroup.Spin //
          p.1 ∈ Metric.ball (0 : Point) ρ₂ ∧
          LorentzWavePair.sigma p.1 = p.1 ∧
          IsRealLorentzSpin p.2 ∧
          IsSourceArrow (Λ : ℂ) (germRecordPair (Λ : ℂ) g₂) p.1 p.2 (germRecordPair (Λ : ℂ) g₁)} :=
      Equiv.subtypeEquivRight fun p => by
        unfold IsOrdinaryRealPhysicalArrow IsOrdinaryPhysicalArrow
        rw [hRec₁, hRec₂]
        tauto
    refine ⟨eRealOrdSrc.trans eRealSrcMet, fun q => ?_⟩
    change (eRealOrdSrc.symm (eRealSrcMet.symm (Quot.mk _ q))).1 = _
    exact heSpec q
  · -- (3c-ii) Nontrivial real central arrow
    refine ⟨hOrdPhys.2.1.2.2.1, ?_⟩
    intro Λ ι W hW
    have h0 := hOrdPhys.2.1.2.2.2 (Λ : ℂ) ι W hW
    have hσ0 : LorentzWavePair.sigma (0 : Point) = 0 := map_zero LorentzWavePair.sigmaCLM
    exact ⟨⟨hRealSpin.1.2.1, hσ0, h0.1⟩, ⟨hRealSpin.1.2.2.1, hσ0, h0.2.1⟩⟩
  · -- (3c-iii) Real groupoid composition, inverse, and exact SL_2 × SL_2 associativity
    intro Λ ι₂ ι₃ W₂ W₃ hW₂ hW₃ h₃ h₂ ρ₃ ρ₂ E₃ E₂ hh₃ hh₃_real hE₃ hRec₃ hh₂ hh₂_real hE₂ hRec₂
      a A ha hRealArr₂₃
    obtain ⟨hA_real, ha_real, hArr₂₃⟩ := hRealArr₂₃
    have hInvData := hOrdPhys.2.2.1.2.1 (Λ : ℂ) ι₃ W₃ hW₃ h₃ ρ₃ E₃ hh₃ hE₃ hRec₃ a ha A
    have hInvReal := hRealSpin.2.1.2.2 a A ha_real hA_real
    have hRealCl₃ := (hRealSpin.2.2.1 Λ h₃ ρ₃ E₃ hh₃ hh₃_real hE₃).2.2.2.2.2
    have hRealCl₂ := (hRealSpin.2.2.1 Λ h₂ ρ₂ E₂ hh₂ hh₂_real hE₂).2.2.2.2.2
    obtain ⟨δ, hδ_pos, hδ_le, hCompArr, hCompPush⟩ :=
      hOrdPhys.2.2.1.2.2.1 (Λ : ℂ) ι₂ ι₃ W₂ W₃ hW₂ hW₃ h₃ h₂ ρ₃ ρ₂ E₃ E₂
        hh₃ hE₃ hRec₃ hh₂ hE₂ hRec₂ a A ha hArr₂₃
    refine ⟨⟨hInvData.1, hInvReal.1, hInvReal.2⟩, ⟨δ, hδ_pos, hδ_le, ?_, ?_⟩, ?_⟩
    · intro ι₁ W₁ hW₁ b B hb hRealArr₁₂
      obtain ⟨hB_real, hb_real, hArr₁₂⟩ := hRealArr₁₂
      obtain ⟨p, ⟨hp_comp, hp_ball, hp_arr⟩, hp_uniq⟩ := hCompArr ι₁ W₁ hW₁ b B hb hArr₁₂
      have hp_real := hRealCl₃ a A b B p.1 p.2 ha_real hA_real hb_real hB_real hp_comp
      refine ⟨p, ⟨hp_comp, hp_ball, hp_real.2, hp_real.1, hp_arr⟩, ?_⟩
      rintro q ⟨hq_comp, hq_ball, _, _, hq_arr⟩
      exact hp_uniq q ⟨hq_comp, hq_ball, hq_arr⟩
    · intro b hb hb_real B hB_real
      obtain ⟨p, ⟨hp_comp, hp_ball, hp_c1, hp_c2⟩, hp_uniq⟩ := hCompPush b hb B
      have hp_real := hRealCl₃ a A b B p.1 p.2 ha_real hA_real hb_real hB_real hp_comp
      refine ⟨p, ⟨hp_comp, hp_ball, hp_real.1, hp_real.2, hp_c1, hp_c2⟩, ?_⟩
      rintro q ⟨hq_comp, hq_ball, _, _, hq_c1, hq_c2⟩
      exact hp_uniq q ⟨hq_comp, hq_ball, hq_c1, hq_c2⟩
    · intro B C hB_real hC_real
      obtain ⟨δ_a, hδ_a_pos, hδ_a_le, hAssoc, _⟩ :=
        hOrdPhys.2.2.1.2.2.2 (Λ : ℂ) ι₂ ι₃ W₂ W₃ hW₂ hW₃ h₃ h₂ ρ₃ ρ₂ E₃ E₂
          hh₃ hE₃ hRec₃ hh₂ hE₂ hRec₂ a A B C ha hArr₂₃
      refine ⟨δ_a, hδ_a_pos, hδ_a_le, ?_⟩
      intro b hb hb_real c hc hc_real
      obtain ⟨ab, bc, dL, dR, AB, BC, LL, LR, hC1, hC2, hC3, hC4, hdEq, hLEq⟩ := hAssoc b hb c hc
      have hAB_real := hRealCl₃ a A b B ab AB ha_real hA_real hb_real hB_real hC1
      have hBC_real := hRealCl₂ b B c C bc BC hb_real hB_real hc_real hC_real hC3
      have hLL_real := hRealCl₃ ab AB c C dL LL hAB_real.1 hAB_real.2 hc_real hC_real hC2
      exact ⟨ab, bc, dL, dR, AB, BC, LL, LR, hC1, hC2, hC3, hC4,
        hAB_real.1, hAB_real.2, hBC_real.1, hBC_real.2, hLL_real.1, hLL_real.2, hdEq, hLEq⟩

/-! ### Main Theorem Assembly -/

theorem S_8_4_ordinary_coupled_reality_v1_v1
    (hMetLvl : T_2_4_metric_level)
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hRayRec : T_4_3_ray_recognition)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hOrdPhys : T_8_3_ordinary_physical_arrows_v1)
    (hConj : T_8_4_conj_holomorphic)
    (hBridge : T_8_4_real_bridge)
    (hRecEq : T_8_4_record_reality_equiv)
    (hCechInv : T_8_4_cech_involution)
    (hSurjUniq : T_8_4_prop84_surj_uniq)
    (hGenReal : T_8_4_prop84_generation)
    (hRealSpin : T_8_4_real_spin_arrows_v1)
    (hRayReal : T_8_4_ray_affine_reality_v1) :
    T_8_4_ordinary_coupled_reality_v1 := by
  exact ⟨lr7_part1 hMetLvl hResCorr hFlatRec hRayRec hReg hCounit hOrdPhys hConj hRecEq hCechInv hRayReal,
    lr7_part2 hMetLvl hResCorr hFlatRec hReg hCounit hOrdPhys hConj hBridge hRecEq hCechInv
      hSurjUniq hGenReal hRayReal,
    lr7_part3 hResCorr hFlatRec hReg hCounit hOrdPhys hConj hRecEq hCechInv hRealSpin⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
