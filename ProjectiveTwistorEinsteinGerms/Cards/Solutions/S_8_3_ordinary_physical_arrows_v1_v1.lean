module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ordinary_physical_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_correspondence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_flat_contour_records
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_record_flow_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_isometry_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_arrow_groupoid_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_general_germ_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRicciCoordinateNaturality
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_8_3_ordinary_physical_arrows_v1` (Section 8.3 Block OA: Ordinary-Object Physical Spin Arrows, 4-Layer Hom Bijections, Groupoid Coherence, and Definition 2.3 Moving Calibration `j_B`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-! ### Part 0: Core Record, Encoding, and Pullback Einstein Helpers -/

private lemma oa_ordinaryRecordPair_eq_iff {ι₁ ι₂ : Type} (Λ : ℂ)
    (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂) :
    ordinaryRecordPair Λ W₁ = ordinaryRecordPair Λ W₂ ↔
      ordinaryFreePlus Λ W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ =
        ordinaryFreePlus Λ W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ ∧
      ordinaryFreeMinus Λ W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ =
        ordinaryFreeMinus Λ W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ := by
  constructor
  · intro h
    refine ⟨funext fun r => congrArg Prod.fst (congrFun h r),
      funext fun r => congrArg Prod.snd (congrFun h r)⟩
  · rintro ⟨hp, hm⟩
    funext r
    exact Prod.ext (congrFun hp r) (congrFun hm r)

private lemma oa_comparable_iff_records
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    {Λ : ℂ} {ι₁ ι₂ : Type} {W₁ : OrdinaryTuple ι₁} {W₂ : OrdinaryTuple ι₂}
    (hW₁ : IsOrdinaryTuple Λ W₁) (hW₂ : IsOrdinaryTuple Λ W₂) :
    OrdinaryTupleComparable W₁ W₂ ↔ ordinaryRecordPair Λ W₁ = ordinaryRecordPair Λ W₂ := by
  have h1 := hCounit.1 Λ ι₁ W₁ hW₁
  have h2 := hCounit.1 Λ ι₂ W₂ hW₂
  have hCmp := hCounit.2.2.2.1 Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂
  have hEqv := hReg.1 (ordinaryTupleDecodeInput Λ W₁) (ordinaryTupleDecodeInput Λ W₂)
    h1.2.2.1 h2.2.2.1
  rw [hCmp, hEqv, oa_ordinaryRecordPair_eq_iff]
  change (generationPlus (ordinaryTupleDecodeInput Λ W₁) =
      generationPlus (ordinaryTupleDecodeInput Λ W₂) ∧
    generationMinus (ordinaryTupleDecodeInput Λ W₁) =
      generationMinus (ordinaryTupleDecodeInput Λ W₂)) ↔ _
  rw [h1.2.2.2.1, h1.2.2.2.2, h2.2.2.2.1, h2.2.2.2.2]

private lemma oa_ordinaryRecordInput_valid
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
  have hSpecP : IsCechRep (Classical.choose hexP).1 (Classical.choose hexP).2
      (residueEncoderPlus (fun r => (V r).1)) := Classical.choose_spec hexP
  have hSpecM : IsCechRep (Classical.choose hexM).1 (Classical.choose hexM).2
      (residueEncoderMinus (fun r => (V r).2)) := Classical.choose_spec hexM
  have hEncP : ordinaryEncodePlusRep (fun r => (V r).1) =
      ((Classical.choose hexP).1, (Classical.choose hexP).2,
        residueEncoderPlus (fun r => (V r).1)) := dite_eq_left hexP
  have hEncM : ordinaryEncodeMinusRep (fun r => (V r).2) =
      ((Classical.choose hexM).1, (Classical.choose hexM).2,
        residueEncoderMinus (fun r => (V r).2)) := dite_eq_left hexM
  have hIn : IsOriginalInput (ordinaryRecordInput V) := by
    refine ⟨?_, ?_⟩
    · change IsCechClassRep (ordinaryEncodePlusRep (fun r => (V r).1))
      rw [hEncP]
      exact hSpecP
    · change IsCechClassRep (ordinaryEncodeMinusRep (fun r => (V r).2))
      rw [hEncM]
      exact hSpecM
  obtain ⟨_, _, _, _, _, hFp⟩ := hFlatRec.1 (fun r => (V r).1) hVp
  obtain ⟨_, _, _, _, _, hFm⟩ := hFlatRec.2 (fun r => (V r).2) hVm
  refine ⟨hIn, ?_, ?_⟩
  · change residueFlatRecordPlus
        (residueFlatContourPlus (ordinaryEncodePlusRep (fun r => (V r).1)).2.2) = _
    rw [hEncP]
    exact funext hFp
  · change residueFlatRecordMinus
        (residueFlatContourMinus (ordinaryEncodeMinusRep (fun r => (V r).2)).2.2) = _
    rw [hEncM]
    exact funext hFm

private lemma oa_exists_normal_realization
    (hMetLvl : T_2_4_metric_level)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hGenHom : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℂ} {ι : Type} {W : OrdinaryTuple ι} (hW : IsOrdinaryTuple Λ W) :
    ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
      IsMarkedEinsteinGerm Λ h ∧
      IsMarkedNormalEinsteinOn Λ h ρ ∧
      IsRadialFrameOn h ρ E ∧
      germRecordPair Λ h = ordinaryRecordPair Λ W := by
  have hDec := hCounit.1 Λ ι W hW
  obtain ⟨g, hg_ein, hg_fp, hg_fm, δ, ρg, hg_in, hg_eqv⟩ :=
    (hMetLvl Λ).1 (ordinaryTupleDecodeInput Λ W) hDec.2.2.1
  have hRecEq := (hReg.1 (germInput Λ g δ ρg) (ordinaryTupleDecodeInput Λ W)
    hg_in hDec.2.2.1).mp hg_eqv
  obtain ⟨_, _, _, _, _, hFp⟩ := hFlatRec.1 (germPlusRecord Λ g) hg_fp
  obtain ⟨_, _, _, _, _, hFm⟩ := hFlatRec.2 (germMinusRecord Λ g) hg_fm
  have hgp : germPlusRecord Λ g =
      ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ := by
    have h1 : residueFlatRecordPlus (residueFlatContourPlus (germInput Λ g δ ρg).1.2.2) =
        germPlusRecord Λ g := funext hFp
    have h2 : residueFlatRecordPlus
        (residueFlatContourPlus (ordinaryTupleDecodeInput Λ W).1.2.2) =
        ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ := hDec.2.2.2.1
    rw [← h1, hRecEq.1, h2]
  have hgm : germMinusRecord Λ g =
      ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ := by
    have h1 : residueFlatRecordMinus (residueFlatContourMinus (germInput Λ g δ ρg).2.2.2) =
        germMinusRecord Λ g := funext hFm
    have h2 : residueFlatRecordMinus
        (residueFlatContourMinus (ordinaryTupleDecodeInput Λ W).2.2.2) =
        ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ := hDec.2.2.2.2
    rw [← h1, hRecEq.2, h2]
  obtain ⟨⟨hN, ρh, Eh, φh, ψh, hhN, hEh, hφ_an, hφ0, hφd, _, _, _, _, _, hball, _, _⟩, _⟩ :=
    hGenHom.1 Λ g hg_ein
  have hhN_ein : IsMarkedEinsteinGerm Λ hN := by
    have h0b : (0 : Point) ∈ Metric.ball (0 : Point) ρh := Metric.mem_ball_self hhN.1
    refine ⟨(hhN.2.2 0 h0b).1, ?_, hhN.2.1, ?_⟩
    · filter_upwards [Metric.ball_mem_nhds (0 : Point) hhN.1] with x hx
      exact (hhN.2.2 x hx).2.2.1
    · filter_upwards [Metric.ball_mem_nhds (0 : Point) hhN.1] with x hx
      exact (hhN.2.2 x hx).2.2.2.1
  have hIso : FixedMarkIsometric hN g :=
    ⟨φh, hφ_an, hφ0, hφd, (hball 0 (Metric.mem_ball_self hhN.1)).2.2.2.1⟩
  have hRecIso := (hMetLvl Λ).2.2.2 hN g hhN_ein hg_ein hIso
  refine ⟨hN, ρh, Eh, hhN_ein, hhN, hEh, ?_⟩
  funext r
  exact Prod.ext (congrFun (hRecIso.1.trans hgp) r) (congrFun (hRecIso.2.trans hgm) r)

private lemma oa_ordinaryRecord_factorial
    (hMetLvl : T_2_4_metric_level)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hGenHom : T_8_3_general_germ_physical_hom_v1)
    {Λ : ℂ} {ι : Type} {W : OrdinaryTuple ι} (hW : IsOrdinaryTuple Λ W) :
    ResidueFactorialPlus (fun r => (ordinaryRecordPair Λ W r).1) ∧
      ResidueFactorialMinus (fun r => (ordinaryRecordPair Λ W r).2) := by
  obtain ⟨h, _, _, hh_ein, _, _, hh_rec⟩ :=
    oa_exists_normal_realization hMetLvl hFlatRec hReg hCounit hGenHom hW
  have hFac := (hMetLvl Λ).2.1 h hh_ein
  have hp : (fun r => (ordinaryRecordPair Λ W r).1) = germPlusRecord Λ h := by
    funext r; exact congrArg Prod.fst (congrFun hh_rec.symm r)
  have hm : (fun r => (ordinaryRecordPair Λ W r).2) = germMinusRecord Λ h := by
    funext r; exact congrArg Prod.snd (congrFun hh_rec.symm r)
  rw [hp, hm]
  exact ⟨hFac.1, hFac.2.1⟩

private lemma oa_pullback_exp_isMarkedEinsteinGerm
    {Λ : ℂ} {h : MetricField} {ρ : ℝ} {E : Point → Matrix Index Index ℂ}
    (hh : IsMarkedNormalEinsteinOn Λ h ρ) (hE : IsRadialFrameOn h ρ E)
    {a : Point} (ha : a ∈ Metric.ball (0 : Point) ρ) (A : FullSpinGroup.Spin)
    {Ξ : Point → Point} (hΞ : IsPhysicalExpMap h ρ E a A Ξ) :
    IsMarkedEinsteinGerm Λ (ActualNonlinearMetricPullback.pullback Ξ h) := by
  have hM : ActualNonlinearMetricPullback.jacobian Ξ 0 = E a * FullSpinGroup.vectorMatrix A := by
    unfold ActualNonlinearMetricPullback.jacobian
    rw [hΞ.2.2.1.fderiv]
    exact LinearMap.toMatrix'_toLin' (E a * FullSpinGroup.vectorMatrix A)
  have hAgram : (FullSpinGroup.vectorMatrix A)ᵀ * metric * FullSpinGroup.vectorMatrix A = metric := by
    ext i j
    have hmc := FullSpinGroup.metric_columns_preserved A i j
    change (∑ x : Index, (∑ k : Index, FullSpinGroup.vectorMatrix A k i * metric k x) *
      FullSpinGroup.vectorMatrix A x j) = metric i j
    rw [← hmc]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hG0 : ActualNonlinearMetricPullback.pullback Ξ h 0 = metric := by
    change (ActualNonlinearMetricPullback.jacobian Ξ 0)ᵀ * h (Ξ 0) *
      ActualNonlinearMetricPullback.jacobian Ξ 0 = metric
    rw [hM, hΞ.2.1, Matrix.transpose_mul]
    calc
      (FullSpinGroup.vectorMatrix A)ᵀ * (E a)ᵀ * h a * (E a * FullSpinGroup.vectorMatrix A)
          = (FullSpinGroup.vectorMatrix A)ᵀ * ((E a)ᵀ * h a * E a) *
              FullSpinGroup.vectorMatrix A := by
            simp only [Matrix.mul_assoc]
      _ = (FullSpinGroup.vectorMatrix A)ᵀ * metric * FullSpinGroup.vectorMatrix A := by
            rw [(hE.2 a ha).2.1]
      _ = metric := hAgram
  have hdp : (ActualNonlinearMetricPullback.pullback Ξ h 0).det ≠ 0 := by
    rw [hG0]
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)
  have hsym_a : ∀ᶠ y in 𝓝 a, ∀ p q, h y p q = h y q p := by
    filter_upwards [Metric.isOpen_ball.mem_nhds ha] with y hy
    exact (hh.2.2 y hy).2.2.1
  have hP_an := ActualNonlinearMetricPullback.pullback_analytic Ξ hΞ.1 h a hΞ.2.1
    (hh.2.2 a ha).1
  have hP_sym := ActualNonlinearMetricPullback.pullback_symmetric_germ Ξ hΞ.1 h a hΞ.2.1 hsym_a
  have hT : Tendsto Ξ (𝓝 (0 : Point)) (𝓝 a) := by
    simpa only [hΞ.2.1] using hΞ.1.continuousAt.tendsto
  have hha : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (Ξ 0) := by
    rw [hΞ.2.1]; exact (hh.2.2 a ha).1
  have hsym' : ∀ᶠ y in 𝓝 (Ξ 0), ∀ p q, h y p q = h y q p := by
    rw [hΞ.2.1]; exact hsym_a
  refine ⟨hP_an, hP_sym, hG0, ?_⟩
  filter_upwards [ActualDoubleCovariantNaturality.coordinate_hypotheses Ξ h 0 hΞ.1 hha hsym' hdp,
    hT.eventually (Metric.isOpen_ball.mem_nhds ha)] with y hy hyb
  intro b c
  exact ActualRicciCoordinateNaturality.einstein_pullback Ξ h y
    hy.1 hy.2.1 hy.2.2.1 hy.2.2.2 Λ (hh.2.2 (Ξ y) hyb).2.2.2.1 b c

private lemma oa_ordinarySourceTarget_eq
    (hReadout : T_8_3_record_flow_readout_v1)
    {Λ : ℂ} {U V : Spinor.FreeLists ℂ} {a : Point} {A : FullSpinGroup.Spin}
    (hArr : IsSourceArrow Λ U a A V) :
    ordinarySourceTarget Λ U a A = V := by
  have hex : ∃ V' : Spinor.FreeLists ℂ, IsSourceArrow Λ U a A V' := ⟨V, hArr⟩
  have hEq : ordinarySourceTarget Λ U a A = Classical.choose hex := dite_eq_left hex
  rw [hEq]
  exact hReadout.2.1 Λ U a A (Classical.choose hex) V (Classical.choose_spec hex) hArr

/-! ### Part 1: Independent Admissibility, `OrdinaryTupleComparable` Invariance, and Representative Action -/

private lemma oa_rep_action_of_factorial
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hReadout : T_8_3_record_flow_readout_v1)
    {Λ : ℂ} {ι : Type} {W : OrdinaryTuple ι} (_hW : IsOrdinaryTuple Λ W)
    {a : Point} {A : FullSpinGroup.Spin} {V : Spinor.FreeLists ℂ}
    (hSrc : IsSourceArrow Λ (ordinaryRecordPair Λ W) a A V)
    (hVp : ResidueFactorialPlus (fun r => (V r).1))
    (hVm : ResidueFactorialMinus (fun r => (V r).2)) :
    let W_rep := ordinaryRegister Λ (ordinaryRecordInput V)
    W_rep = ordinaryPushforward Λ a A W ∧
    IsOriginalInput (ordinaryRecordInput V) ∧
    IsOrdinaryTuple Λ W_rep ∧
    ordinaryRecordPair Λ W_rep = V ∧
    IsOrdinaryPhysicalArrow Λ W_rep a A W ∧
    IsOrdinaryRepresentativeAction Λ W a A W_rep ∧
    ∀ (ι' : Type) (W' : OrdinaryTuple ι'), IsOrdinaryTuple Λ W' →
      (IsOrdinaryPhysicalArrow Λ W' a A W ↔ OrdinaryTupleComparable W' W_rep) ∧
      (OrdinaryTupleComparable W' W_rep ↔ OrdinaryTupleComparable W_rep W') ∧
      (IsOrdinaryPhysicalArrow Λ W' a A W ↔ IsOrdinaryRepresentativeAction Λ W a A W') := by
  dsimp only
  have hTgt : ordinarySourceTarget Λ (ordinaryRecordPair Λ W) a A = V :=
    oa_ordinarySourceTarget_eq hReadout hSrc
  have hPushEq : ordinaryRegister Λ (ordinaryRecordInput V) = ordinaryPushforward Λ a A W := by
    unfold ordinaryPushforward
    rw [hTgt]
  obtain ⟨hVin, hVfp, hVfm⟩ := oa_ordinaryRecordInput_valid hResCorr hFlatRec V hVp hVm
  have hRegV := hReg.2.1 Λ (ordinaryRecordInput V) hVin
  set W_rep := ordinaryRegister Λ (ordinaryRecordInput V)
  have hWrep_ord : IsOrdinaryTuple Λ W_rep := hRegV.2.1
  have hWrep_rec : ordinaryRecordPair Λ W_rep = V := by
    funext r
    have hp : ordinaryFreePlus Λ W_rep.U W_rep.O W_rep.φ W_rep.ℓ W_rep.lam W_rep.aK W_rep.τ
        W_rep.β W_rep.κ r = (V r).1 := by
      rw [congrFun hRegV.2.2.2.1 r, congrFun hVfp r]
    have hm : ordinaryFreeMinus Λ W_rep.U W_rep.O W_rep.φ W_rep.ℓ W_rep.lam W_rep.aK W_rep.τ
        W_rep.β W_rep.κ r = (V r).2 := by
      rw [congrFun hRegV.2.2.2.2.1 r, congrFun hVfm r]
    exact Prod.ext hp hm
  have hArr_rep : IsOrdinaryPhysicalArrow Λ W_rep a A W := by
    unfold IsOrdinaryPhysicalArrow
    rw [hWrep_rec]
    exact hSrc
  have hRefl_rep : OrdinaryTupleComparable W_rep W_rep :=
    (oa_comparable_iff_records hReg hCounit hWrep_ord hWrep_ord).mpr rfl
  have hAct_rep : IsOrdinaryRepresentativeAction Λ W a A W_rep := ⟨V, hSrc, hRefl_rep⟩
  refine ⟨hPushEq, hVin, hWrep_ord, hWrep_rec, hArr_rep, hAct_rep, ?_⟩
  intro ι' W' hW'
  have hCmpIff : OrdinaryTupleComparable W' W_rep ↔ ordinaryRecordPair Λ W' = V := by
    rw [oa_comparable_iff_records hReg hCounit hW' hWrep_ord, hWrep_rec]
  have hSymIff : OrdinaryTupleComparable W' W_rep ↔ OrdinaryTupleComparable W_rep W' := by
    rw [oa_comparable_iff_records hReg hCounit hW' hWrep_ord,
      oa_comparable_iff_records hReg hCounit hWrep_ord hW', eq_comm]
  have hArrIff : IsOrdinaryPhysicalArrow Λ W' a A W ↔ OrdinaryTupleComparable W' W_rep := by
    rw [hCmpIff]
    constructor
    · intro hA
      exact hReadout.2.1 Λ (ordinaryRecordPair Λ W) a A (ordinaryRecordPair Λ W') V hA hSrc
    · intro hEq
      unfold IsOrdinaryPhysicalArrow
      rw [hEq]
      exact hSrc
  have hActIff : IsOrdinaryPhysicalArrow Λ W' a A W ↔ IsOrdinaryRepresentativeAction Λ W a A W' := by
    rw [hArrIff]
    constructor
    · intro hC
      exact ⟨V, hSrc, hC⟩
    · rintro ⟨V', hSrc', hC'⟩
      have hVV' : V' = V := hReadout.2.1 Λ (ordinaryRecordPair Λ W) a A V' V hSrc' hSrc
      rwa [hVV'] at hC'
  exact ⟨hArrIff, hSymIff, hActIff⟩

private lemma oa_part1
    (hMetLvl : T_2_4_metric_level)
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hReadout : T_8_3_record_flow_readout_v1)
    (hPhysHom : T_8_3_physical_isometry_hom_v1)
    (hGenHom : T_8_3_general_germ_physical_hom_v1) :
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      (OrdinaryTupleComparable W₁ W₂ ↔ ordinaryRecordPair Λ W₁ = ordinaryRecordPair Λ W₂)) ∧
    (∀ (Λ : ℂ) (ι₁ ι₁' ι₂ ι₂' : Type)
        (W₁ : OrdinaryTuple ι₁) (W₁' : OrdinaryTuple ι₁')
        (W₂ : OrdinaryTuple ι₂) (W₂' : OrdinaryTuple ι₂'),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₁' →
      IsOrdinaryTuple Λ W₂ → IsOrdinaryTuple Λ W₂' →
      OrdinaryTupleComparable W₁ W₁' → OrdinaryTupleComparable W₂ W₂' →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔ IsOrdinaryPhysicalArrow Λ W₁' a A W₂') ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
        IsMarkedEinsteinGerm Λ h ∧
        IsMarkedNormalEinsteinOn Λ h ρ ∧
        IsRadialFrameOn h ρ E ∧
        germRecordPair Λ h = ordinaryRecordPair Λ W) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∀ (a : Point) (A : FullSpinGroup.Spin) (V : Spinor.FreeLists ℂ),
        IsSourceArrow Λ (ordinaryRecordPair Λ W) a A V →
        ResidueFactorialPlus (fun r => (V r).1) →
        ResidueFactorialMinus (fun r => (V r).2) →
        let W_rep := ordinaryRegister Λ (ordinaryRecordInput V)
        W_rep = ordinaryPushforward Λ a A W ∧
        IsOriginalInput (ordinaryRecordInput V) ∧
        IsOrdinaryTuple Λ W_rep ∧
        ordinaryRecordPair Λ W_rep = V ∧
        IsOrdinaryPhysicalArrow Λ W_rep a A W ∧
        IsOrdinaryRepresentativeAction Λ W a A W_rep ∧
        ∀ (ι' : Type) (W' : OrdinaryTuple ι'), IsOrdinaryTuple Λ W' →
          (IsOrdinaryPhysicalArrow Λ W' a A W ↔ OrdinaryTupleComparable W' W_rep) ∧
          (OrdinaryTupleComparable W' W_rep ↔ OrdinaryTupleComparable W_rep W') ∧
          (IsOrdinaryPhysicalArrow Λ W' a A W ↔ IsOrdinaryRepresentativeAction Λ W a A W')) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∀ (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h ρh →
        IsRadialFrameOn h ρh Eh →
        germRecordPair Λ h = ordinaryRecordPair Λ W →
        ∀ a ∈ Metric.ball (0 : Point) ρh, ∀ A : FullSpinGroup.Spin,
          let V := ordinarySourceTarget Λ (ordinaryRecordPair Λ W) a A
          let W_rep := ordinaryPushforward Λ a A W
          IsSourceArrow Λ (ordinaryRecordPair Λ W) a A V ∧
          V = germRecordPairAt Λ h Eh a A ∧
          ResidueFactorialPlus (fun r => (V r).1) ∧
          ResidueFactorialMinus (fun r => (V r).2) ∧
          IsOriginalInput (ordinaryRecordInput V) ∧
          IsOrdinaryTuple Λ W_rep ∧
          ordinaryRecordPair Λ W_rep = V ∧
          IsOrdinaryPhysicalArrow Λ W_rep a A W ∧
          IsOrdinaryRepresentativeAction Λ W a A W_rep ∧
          ∀ (ι' : Type) (W' : OrdinaryTuple ι'), IsOrdinaryTuple Λ W' →
            (IsOrdinaryPhysicalArrow Λ W' a A W ↔ OrdinaryTupleComparable W' W_rep) ∧
            (OrdinaryTupleComparable W' W_rep ↔ OrdinaryTupleComparable W_rep W') ∧
            (IsOrdinaryPhysicalArrow Λ W' a A W ↔ IsOrdinaryRepresentativeAction Λ W a A W')) ∧
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W : OrdinaryTuple ι₁) (W' : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W → IsOrdinaryTuple Λ W' →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W' a A W →
        IsOriginalInput (ordinaryRecordInput (ordinaryRecordPair Λ W')) ∧
        IsOrdinaryTuple Λ (ordinaryPushforward Λ a A W) ∧
        OrdinaryTupleComparable W' (ordinaryPushforward Λ a A W) ∧
        OrdinaryTupleComparable (ordinaryPushforward Λ a A W) W' ∧
        IsOrdinaryRepresentativeAction Λ W a A W') := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂
    exact oa_comparable_iff_records hReg hCounit hW₁ hW₂
  · intro Λ ι₁ ι₁' ι₂ ι₂' W₁ W₁' W₂ W₂' hW₁ hW₁' hW₂ hW₂' hC₁ hC₂ a A
    have hEq₁ := (oa_comparable_iff_records hReg hCounit hW₁ hW₁').mp hC₁
    have hEq₂ := (oa_comparable_iff_records hReg hCounit hW₂ hW₂').mp hC₂
    unfold IsOrdinaryPhysicalArrow
    rw [hEq₁, hEq₂]
  · intro Λ ι W hW
    exact oa_exists_normal_realization hMetLvl hFlatRec hReg hCounit hGenHom hW
  · intro Λ ι W hW a A V hSrc hVp hVm
    exact oa_rep_action_of_factorial hResCorr hFlatRec hReg hCounit hReadout hW hSrc hVp hVm
  · intro Λ ι W hW h ρh Eh hh hEh hRec a ha A
    have hSrc0 : IsSourceArrow Λ (germRecordPair Λ h) a A (germRecordPairAt Λ h Eh a A) :=
      ((hReadout.2.2.2.2.2.2.2.2.2.1 Λ h ρh Eh hh hEh a ha).2 A (germRecordPairAt Λ h Eh a A)).mpr rfl
    have hSrc : IsSourceArrow Λ (ordinaryRecordPair Λ W) a A (germRecordPairAt Λ h Eh a A) := by
      rwa [← hRec]
    have hTgt : ordinarySourceTarget Λ (ordinaryRecordPair Λ W) a A =
        germRecordPairAt Λ h Eh a A := oa_ordinarySourceTarget_eq hReadout hSrc
    obtain ⟨⟨Ξ, _, hΞ, _, _, _, _, _⟩, _⟩ := hPhysHom.1 Λ h ρh Eh hh hEh a ha A
    have hg_ein := oa_pullback_exp_isMarkedEinsteinGerm hh hEh ha A hΞ
    have hg_rec : germRecordPair Λ (ActualNonlinearMetricPullback.pullback Ξ h) =
        germRecordPairAt Λ h Eh a A :=
      (hReadout.2.2.2.2.2.2.2.2.1 Λ h ρh Eh hh hEh).2.2 a A Ξ ha hΞ.1 hΞ.2.1 hΞ.2.2.1
    have hFac := (hMetLvl Λ).2.1 (ActualNonlinearMetricPullback.pullback Ξ h) hg_ein
    have hVp : ResidueFactorialPlus (fun r => (germRecordPairAt Λ h Eh a A r).1) := by
      have hp : (fun r => (germRecordPairAt Λ h Eh a A r).1) =
          germPlusRecord Λ (ActualNonlinearMetricPullback.pullback Ξ h) := by
        funext r; exact congrArg Prod.fst (congrFun hg_rec.symm r)
      rw [hp]; exact hFac.1
    have hVm : ResidueFactorialMinus (fun r => (germRecordPairAt Λ h Eh a A r).2) := by
      have hm : (fun r => (germRecordPairAt Λ h Eh a A r).2) =
          germMinusRecord Λ (ActualNonlinearMetricPullback.pullback Ξ h) := by
        funext r; exact congrArg Prod.snd (congrFun hg_rec.symm r)
      rw [hm]; exact hFac.2.1
    have hRep := oa_rep_action_of_factorial hResCorr hFlatRec hReg hCounit hReadout hW hSrc hVp hVm
    dsimp only at hRep ⊢
    rw [hTgt]
    refine ⟨hSrc, rfl, hVp, hVm, hRep.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hRep.1]; exact hRep.2.2.1
    · rw [← hRep.1]; exact hRep.2.2.2.1
    · rw [← hRep.1]; exact hRep.2.2.2.2.1
    · rw [← hRep.1]; exact hRep.2.2.2.2.2.1
    · intro ι' W' hW'
      rw [← hRep.1]
      exact hRep.2.2.2.2.2.2 ι' W' hW'
  · intro Λ ι₁ ι₂ W W' hW hW' a A hArr
    obtain ⟨hVp, hVm⟩ := oa_ordinaryRecord_factorial hMetLvl hFlatRec hReg hCounit hGenHom hW'
    have hRep := oa_rep_action_of_factorial hResCorr hFlatRec hReg hCounit hReadout hW hArr hVp hVm
    dsimp only at hRep
    have hIff := hRep.2.2.2.2.2.2 ι₂ W' hW'
    have hCmp1 : OrdinaryTupleComparable W' (ordinaryRegister Λ (ordinaryRecordInput (ordinaryRecordPair Λ W'))) :=
      hIff.1.mp hArr
    have hCmp2 := hIff.2.1.mp hCmp1
    have hAct := hIff.2.2.mp hArr
    rw [hRep.1] at hCmp1 hCmp2
    refine ⟨hRep.2.1, ?_, hCmp1, hCmp2, hAct⟩
    rw [← hRep.1]; exact hRep.2.2.1

/-! ### Part 2: 4-Layer Physical Spin-Isometry Hom Bijections (`Equiv`) and Central Spin Arrow -/

private lemma oa_part2_general_equiv
    (hRayHom : T_8_3_ray_affine_physical_hom_v1)
    (Λ : ℂ) (ιW₁ ιW₂ ιS₁ ιS₂ : Type) (hιS₁ : Fintype ιS₁) (hιS₂ : Fintype ιS₂)
    (W₁ : OrdinaryTuple ιW₁) (W₂ : OrdinaryTuple ιW₂)
    (_hW₁ : IsOrdinaryTuple Λ W₁) (_hW₂ : IsOrdinaryTuple Λ W₂)
    (S₁ : RayTuple ιS₁) (S₂ : RayTuple ιS₂)
    (hS₁ : IsRayObjectT Λ S₁) (hS₂ : IsRayObjectT Λ S₂)
    (g₁ g₂ : MetricField)
    (hg₁ : RayRecoversT S₁ g₁) (hg₂ : RayRecoversT S₂ g₂)
    (hRec₁ : germRecordPair Λ g₁ = ordinaryRecordPair Λ W₁)
    (hRec₂ : germRecordPair Λ g₂ = ordinaryRecordPair Λ W₂)
    (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
    (hAdm : IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)
    (ρ' : ℝ) (hρ'pos : 0 < ρ') (hρ'le : ρ' ≤ ρ₂) :
    let Ord := {p : Point × FullSpinGroup.Spin //
      p.1 ∈ Metric.ball (0 : Point) ρ' ∧ IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₂}
    let Src := {p : Point × FullSpinGroup.Spin //
      p.1 ∈ Metric.ball (0 : Point) ρ' ∧
      IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)}
    let Met := {q : (Point → Point) × FullSpinGroup.Spin //
      IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
    let Ray := {q : RayHom ιS₁ ιS₂ × FullSpinGroup.Spin //
      IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
    let Aff := {D : AffinePhysicalArrowData ιS₁ ιS₂ //
      IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D}
    let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
    let QRay := Quot (fun q₁ q₂ : Ray => RayPhysicalComparisonGermEq S₁ S₂ q₁.1 q₂.1)
    let QAff := Quot (fun D₁ D₂ : Aff => AffinePhysicalArrowGermEq S₁ S₂ D₁.1 D₂.1)
    ∃ (eOrdSrc : Ord ≃ Src) (eOrdMet : Ord ≃ QMet)
      (eOrdRay : Ord ≃ QRay) (eOrdAff : Ord ≃ QAff)
      (eMetRay : QMet ≃ QRay) (eRayAff : QRay ≃ QAff),
      (∀ p : Ord, (eOrdSrc p).1 = p.1) ∧
      (∀ q : Met, (eOrdMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
      (∀ q : Ray, (eOrdRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
      (∀ D : Aff, (eOrdAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
      (∀ D : Aff, eRayAff.symm (Quot.mk _ D) =
        Quot.mk _ ⟨(D.1.rayHom, D.1.spin), D.2.1⟩) ∧
      (∀ p : Ord, eMetRay (eOrdMet p) = eOrdRay p) ∧
      (∀ p : Ord, eRayAff (eOrdRay p) = eOrdAff p) := by
  dsimp only
  have hBlock := (hRayHom.2.2.2.1 Λ ιS₂ hιS₂ S₂ hS₂ g₂ hg₂ hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm).1
    ιS₁ hιS₁ S₁ hS₁ g₁ hg₁ ρ' hρ'pos hρ'le
  obtain ⟨eSrcMet, eSrcRay, eSrcAff, eMetRay, eRayAff,
      hSM, hSR, hSA, hRA, hComm1, hComm2⟩ := hBlock.2.2.2.2
  let eOrdSrc :
      {p : Point × FullSpinGroup.Spin //
        p.1 ∈ Metric.ball (0 : Point) ρ' ∧ IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₂} ≃
      {p : Point × FullSpinGroup.Spin //
        p.1 ∈ Metric.ball (0 : Point) ρ' ∧
        IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)} :=
    Equiv.subtypeEquivRight fun p => by
      unfold IsOrdinaryPhysicalArrow
      rw [hRec₁, hRec₂]
  refine ⟨eOrdSrc, eOrdSrc.trans eSrcMet, eOrdSrc.trans eSrcRay, eOrdSrc.trans eSrcAff,
    eMetRay, eRayAff, ?_, ?_, ?_, ?_, hRA, ?_, ?_⟩
  · intro p; rfl
  · intro q
    change (eOrdSrc.symm (eSrcMet.symm (Quot.mk _ q))).1 = _
    exact hSM q
  · intro q
    change (eOrdSrc.symm (eSrcRay.symm (Quot.mk _ q))).1 = _
    exact hSR q
  · intro D
    change (eOrdSrc.symm (eSrcAff.symm (Quot.mk _ D))).1 = _
    exact hSA D
  · intro p
    exact hComm1 (eOrdSrc p)
  · intro p
    exact hComm2 (eOrdSrc p)

private lemma oa_exists_generated_ray_from_unified
    {P : GenerationPresentation} {Λ : ℂ} {a : OriginalInputRep}
    (hGen : HasSinglePUnifiedGeneration P (singleGenerationInput Λ a)) :
    ∃ (Wc : CartanGenerationWitness 0) (B : AnalyticGenerationNormalization 0),
      IsGeneratedRayAtOne (singleGenerationInput Λ a) Wc B 0 := by
  obtain ⟨_, _, _, _, _, _, _, hT⟩ := hGen
  have h234 := hT 2 3 4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Wc, hWc⟩ := h234.1
  obtain ⟨B, _, _, _, _, _, _, _, _, hSix, hAtOne⟩ := h234.2 Wc hWc
  obtain ⟨U_B, _, _, _, hRetSub, hSubNearby, _⟩ := hSix.1
  have h0_mem : (0 : GenerationParam 0) ∈ B.nearby :=
    hSubNearby (hRetSub (Set.mem_singleton (0 : GenerationParam 0)))
  exact ⟨Wc, B, (hAtOne 0 h0_mem).1⟩

private lemma oa_part2_single_P
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hRayHom : T_8_3_ray_affine_physical_hom_v1)
    (P : GenerationPresentation) (hP59 : IsP59RepairPresentation P) (hPRT : HasSinglePRoundTrip P)
    (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂)
    (hW₁ : IsOrdinaryTuple Λ W₁) (hW₂ : IsOrdinaryTuple Λ W₂) :
    (∃ (Wc₁ : CartanGenerationWitness 0) (B₁ : AnalyticGenerationNormalization 0),
      IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₁)) Wc₁ B₁ 0) ∧
    (∃ (Wc₂ : CartanGenerationWitness 0) (B₂ : AnalyticGenerationNormalization 0),
      IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₂)) Wc₂ B₂ 0) ∧
    ∀ (Wc₁ Wc₂ : CartanGenerationWitness 0)
      (B₁ B₂ : AnalyticGenerationNormalization 0),
      IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₁)) Wc₁ B₁ 0 →
      IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₂)) Wc₂ B₂ 0 →
      ∃ (g₁ g₂ hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
        RayRecoversT (B₁.ray 0 1) g₁ ∧
        RayRecoversT (B₂.ray 0 1) g₂ ∧
        germRecordPair Λ g₁ = ordinaryRecordPair Λ W₁ ∧
        germRecordPair Λ g₂ = ordinaryRecordPair Λ W₂ ∧
        IsRayPullbackAdmissible Λ (B₂.ray 0 1) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ ∧
        ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂ →
          let Ord := {p : Point × FullSpinGroup.Spin //
            p.1 ∈ Metric.ball (0 : Point) ρ' ∧ IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₂}
          let Met := {q : (Point → Point) × FullSpinGroup.Spin //
            IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
          let Ray := {q : RayHom K5Chart K5Chart × FullSpinGroup.Spin //
            IsRayPhysicalComparison (B₁.ray 0 1) (B₂.ray 0 1) ρ' E₂ φ₂ ψ₂ q.1 q.2}
          let Aff := {D : AffinePhysicalArrowData K5Chart K5Chart //
            IsAffinePhysicalSpinArrow (B₁.ray 0 1) (B₂.ray 0 1) ρ' E₂ φ₂ ψ₂ D}
          let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
          let QRay := Quot (fun q₁ q₂ : Ray =>
            RayPhysicalComparisonGermEq (B₁.ray 0 1) (B₂.ray 0 1) q₁.1 q₂.1)
          let QAff := Quot (fun D₁ D₂ : Aff =>
            AffinePhysicalArrowGermEq (B₁.ray 0 1) (B₂.ray 0 1) D₁.1 D₂.1)
          ∃ (eOrdMet : Ord ≃ QMet) (eOrdRay : Ord ≃ QRay) (eOrdAff : Ord ≃ QAff)
            (eMetRay : QMet ≃ QRay) (eRayAff : QRay ≃ QAff),
            (∀ q : Met, (eOrdMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
            (∀ q : Ray, (eOrdRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
            (∀ D : Aff, (eOrdAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
            (∀ p : Ord, eMetRay (eOrdMet p) = eOrdRay p) ∧
            (∀ p : Ord, eRayAff (eOrdRay p) = eOrdAff p) := by
  have h3a := (hCounit.2.2.2.2 P hP59 hPRT).1
  have h1 := h3a Λ ι₁ W₁ hW₁
  have h2 := h3a Λ ι₂ W₂ hW₂
  refine ⟨oa_exists_generated_ray_from_unified h1.1,
    oa_exists_generated_ray_from_unified h2.1, ?_⟩
  intro Wc₁ Wc₂ B₁ B₂ hG₁ hG₂
  obtain ⟨g₁, hg₁_rec, _, hg₁p, hg₁m, _, _⟩ := h1.2 Wc₁ B₁ hG₁
  obtain ⟨g₂, hg₂_rec, _, hg₂p, hg₂m, _, _⟩ := h2.2 Wc₂ B₂ hG₂
  have hS₁ : IsRayObjectT Λ (B₁.ray 0 1) := hG₁.1
  have hS₂ : IsRayObjectT Λ (B₂.ray 0 1) := hG₂.1
  have hRec₁ : germRecordPair Λ g₁ = ordinaryRecordPair Λ W₁ := by
    funext r; exact Prod.ext (congrFun hg₁p r) (congrFun hg₁m r)
  have hRec₂ : germRecordPair Λ g₂ = ordinaryRecordPair Λ W₂ := by
    funext r; exact Prod.ext (congrFun hg₂p r) (congrFun hg₂m r)
  obtain ⟨hN₂, ρ₂, E₂, φ₂, ψ₂, hAdm⟩ :=
    (hRayHom.2.1 Λ K5Chart inferInstance (B₂.ray 0 1) hS₂ g₂ hg₂_rec).1
  refine ⟨g₁, g₂, hN₂, ρ₂, E₂, φ₂, ψ₂, hg₁_rec, hg₂_rec, hRec₁, hRec₂, hAdm, ?_⟩
  intro ρ' hρ'pos hρ'le
  obtain ⟨_, eOrdMet, eOrdRay, eOrdAff, eMetRay, eRayAff, _, hOM, hOR, hOA, _, hC1, hC2⟩ :=
    oa_part2_general_equiv hRayHom Λ ι₁ ι₂ K5Chart K5Chart inferInstance inferInstance
      W₁ W₂ hW₁ hW₂ (B₁.ray 0 1) (B₂.ray 0 1) hS₁ hS₂ g₁ g₂ hg₁_rec hg₂_rec hRec₁ hRec₂
      hN₂ ρ₂ E₂ φ₂ ψ₂ hAdm ρ' hρ'pos hρ'le
  exact ⟨eOrdMet, eOrdRay, eOrdAff, eMetRay, eRayAff, hOM, hOR, hOA, hC1, hC2⟩

/-! ### Part 3: Source-Dependent Groupoid Composition, Inverse, and Exact `SL_2 × SL_2` Associativity -/

private lemma oa_part3
    (hMetLvl : T_2_4_metric_level)
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hSpinTr : T_8_3_spin_transport_and_lift_v1)
    (hReadout : T_8_3_record_flow_readout_v1)
    (hPhysHom : T_8_3_physical_isometry_hom_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hGenHom : T_8_3_general_germ_physical_hom_v1) :
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔
          IsOrdinaryPhysicalArrow Λ W₂ (inverseInstruction a A).1 (inverseInstruction a A).2 W₁) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∀ (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h ρh →
        IsRadialFrameOn h ρh Eh →
        germRecordPair Λ h = ordinaryRecordPair Λ W →
        ∀ a ∈ Metric.ball (0 : Point) ρh, ∀ A : FullSpinGroup.Spin,
          IsArrowComposite h ρh Eh a A (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 ∧
          IsArrowComposite h ρh Eh a A 0 1 a A ∧
          IsArrowComposite h ρh Eh a A 0 FullSpinGroup.central a (A * FullSpinGroup.central) ∧
          IsArrowComposite h ρh Eh 0 1 a A a A ∧
          IsArrowComposite h ρh Eh 0 FullSpinGroup.central a A a (FullSpinGroup.central * A) ∧
          IsOrdinaryPhysicalArrow Λ W
            (inverseInstruction a A).1 (inverseInstruction a A).2
            (ordinaryPushforward Λ a A W) ∧
          OrdinaryTupleComparable
            (ordinaryPushforward Λ (inverseInstruction a A).1 (inverseInstruction a A).2
              (ordinaryPushforward Λ a A W)) W ∧
          OrdinaryTupleComparable W
            (ordinaryPushforward Λ (inverseInstruction a A).1 (inverseInstruction a A).2
              (ordinaryPushforward Λ a A W))) ∧
    (∀ (Λ : ℂ) (ι₂ ι₃ : Type) (W₂ : OrdinaryTuple ι₂) (W₃ : OrdinaryTuple ι₃),
      IsOrdinaryTuple Λ W₂ → IsOrdinaryTuple Λ W₃ →
      ∀ (h₃ h₂ : MetricField) (ρ₃ ρ₂ : ℝ)
        (E₃ E₂ : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h₃ ρ₃ →
        IsRadialFrameOn h₃ ρ₃ E₃ →
        germRecordPair Λ h₃ = ordinaryRecordPair Λ W₃ →
        IsMarkedNormalEinsteinOn Λ h₂ ρ₂ →
        IsRadialFrameOn h₂ ρ₂ E₂ →
        germRecordPair Λ h₂ = ordinaryRecordPair Λ W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          a ∈ Metric.ball (0 : Point) ρ₃ →
          IsOrdinaryPhysicalArrow Λ W₂ a A W₃ →
          ∃ δ > 0, δ ≤ ρ₂ ∧
            (∀ (ι₁ : Type) (W₁ : OrdinaryTuple ι₁), IsOrdinaryTuple Λ W₁ →
              ∀ (b : Point) (B : FullSpinGroup.Spin),
                b ∈ Metric.ball (0 : Point) δ →
                IsOrdinaryPhysicalArrow Λ W₁ b B W₂ →
                ∃! p : Point × FullSpinGroup.Spin,
                  IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                  p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                  IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₃) ∧
            (∀ b ∈ Metric.ball (0 : Point) δ, ∀ B : FullSpinGroup.Spin,
              ∃! p : Point × FullSpinGroup.Spin,
                IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                OrdinaryTupleComparable
                  (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃))
                  (ordinaryPushforward Λ p.1 p.2 W₃) ∧
                OrdinaryTupleComparable
                  (ordinaryPushforward Λ p.1 p.2 W₃)
                  (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃)))) ∧
    (∀ (Λ : ℂ) (ι₂ ι₃ : Type) (W₂ : OrdinaryTuple ι₂) (W₃ : OrdinaryTuple ι₃),
      IsOrdinaryTuple Λ W₂ → IsOrdinaryTuple Λ W₃ →
      ∀ (h₃ h₂ : MetricField) (ρ₃ ρ₂ : ℝ)
        (E₃ E₂ : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h₃ ρ₃ →
        IsRadialFrameOn h₃ ρ₃ E₃ →
        germRecordPair Λ h₃ = ordinaryRecordPair Λ W₃ →
        IsMarkedNormalEinsteinOn Λ h₂ ρ₂ →
        IsRadialFrameOn h₂ ρ₂ E₂ →
        germRecordPair Λ h₂ = ordinaryRecordPair Λ W₂ →
        ∀ (a : Point) (A B C : FullSpinGroup.Spin),
          a ∈ Metric.ball (0 : Point) ρ₃ →
          IsOrdinaryPhysicalArrow Λ W₂ a A W₃ →
          ∃ δ > 0, δ ≤ ρ₂ ∧
            (∀ b ∈ Metric.ball (0 : Point) δ, ∀ c ∈ Metric.ball (0 : Point) δ,
              ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                IsArrowComposite h₃ ρ₃ E₃ a A b B ab AB ∧
                IsArrowComposite h₃ ρ₃ E₃ ab AB c C dL LL ∧
                IsArrowComposite h₂ ρ₂ E₂ b B c C bc BC ∧
                IsArrowComposite h₃ ρ₃ E₃ a A bc BC dR LR ∧
                dL = dR ∧ LL = LR) ∧
            (∀ (ι₁ : Type) (W₁ : OrdinaryTuple ι₁), IsOrdinaryTuple Λ W₁ →
              ∀ (h₁ : MetricField) (ρ₁ : ℝ) (E₁ : Point → Matrix Index Index ℂ),
                IsMarkedNormalEinsteinOn Λ h₁ ρ₁ →
                IsRadialFrameOn h₁ ρ₁ E₁ →
                germRecordPair Λ h₁ = ordinaryRecordPair Λ W₁ →
                ∀ b ∈ Metric.ball (0 : Point) δ,
                  IsOrdinaryPhysicalArrow Λ W₁ b B W₂ →
                  ∃ δ₂ > 0, δ₂ ≤ min δ ρ₁ ∧
                    ∀ c ∈ Metric.ball (0 : Point) δ₂,
                      ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                        IsArrowComposite h₃ ρ₃ E₃ a A b B ab AB ∧
                        IsArrowComposite h₃ ρ₃ E₃ ab AB c C dL LL ∧
                        IsArrowComposite h₂ ρ₂ E₂ b B c C bc BC ∧
                        IsArrowComposite h₃ ρ₃ E₃ a A bc BC dR LR ∧
                        dL = dR ∧ LL = LR ∧
                        dL ∈ Metric.ball (0 : Point) ρ₃ ∧
                        OrdinaryTupleComparable
                          (ordinaryPushforward Λ c C
                            (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃)))
                          (ordinaryPushforward Λ dL LL W₃) ∧
                        OrdinaryTupleComparable
                          (ordinaryPushforward Λ dL LL W₃)
                          (ordinaryPushforward Λ c C
                            (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃))))) := by
  have hP1 := oa_part1 hMetLvl hResCorr hFlatRec hReg hCounit hReadout hPhysHom hGenHom
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (3a-i) Unconditional record/ordinary inverse
    intro Λ ι₁ ι₂ W₁ W₂ _ _ a A
    constructor
    · intro hArr
      exact hReadout.2.2.2.2.2.2.1 Λ (ordinaryRecordPair Λ W₂) (ordinaryRecordPair Λ W₁) a A hArr
    · intro hInv
      have hBack := hReadout.2.2.2.2.2.2.1 Λ (ordinaryRecordPair Λ W₁) (ordinaryRecordPair Λ W₂)
        (inverseInstruction a A).1 (inverseInstruction a A).2 hInv
      have hInvInv := hSpinTr.2.2.2.2.2.2.2.2.2.2.2 a A
      have h1 : (inverseInstruction (inverseInstruction a A).1 (inverseInstruction a A).2).1 = a :=
        congrArg Prod.fst hInvInv
      have h2 : (inverseInstruction (inverseInstruction a A).1 (inverseInstruction a A).2).2 = A :=
        congrArg Prod.snd hInvInv
      unfold IsOrdinaryPhysicalArrow
      rwa [h1, h2] at hBack
  · -- (3a-ii) Double-shift inverse, unit/central laws, and counit inverse diagram
    intro Λ ι W hW h ρh Eh hh hEh hRec a ha A
    have hUnit := (hGrp.1 Λ h ρh Eh hh hEh).2 a ha A
    have hInvComp := hGrp.2.2.2.1 Λ h ρh Eh hh hEh a ha A
    have hBall := hP1.2.2.2.2.1 Λ ι W hW h ρh Eh hh hEh hRec a ha A
    dsimp only at hBall
    set W_rep := ordinaryPushforward Λ a A W
    have hWrep_ord : IsOrdinaryTuple Λ W_rep := hBall.2.2.2.2.2.1
    have hArr_rep : IsOrdinaryPhysicalArrow Λ W_rep a A W := hBall.2.2.2.2.2.2.2.1
    have hInvArr : IsOrdinaryPhysicalArrow Λ W
        (inverseInstruction a A).1 (inverseInstruction a A).2 W_rep :=
      hReadout.2.2.2.2.2.2.1 Λ (ordinaryRecordPair Λ W) (ordinaryRecordPair Λ W_rep) a A hArr_rep
    have hBack := hP1.2.2.2.2.2 Λ Bool ι W_rep W hWrep_ord hW
      (inverseInstruction a A).1 (inverseInstruction a A).2 hInvArr
    exact ⟨hInvComp, hUnit.1, hUnit.2.1, hUnit.2.2.1, hUnit.2.2.2,
      hInvArr, hBack.2.2.2.1, hBack.2.2.1⟩
  · -- (3b) Source-dependent composition & counit commutation
    intro Λ ι₂ ι₃ W₂ W₃ hW₂ hW₃ h₃ h₂ ρ₃ ρ₂ E₃ E₂ hh₃ hE₃ hRec₃ hh₂ hE₂ hRec₂ a A ha hArr₂₃
    have hSrc₂₃ : IsSourceArrow Λ (germRecordPair Λ h₃) a A (germRecordPair Λ h₂) := by
      rw [hRec₃, hRec₂]; exact hArr₂₃
    obtain ⟨Ξ₁, hΞ₁_iso, hΞ₁_0, _⟩ :=
      (hPhysHom.2.2.2.2.1 Λ h₂ h₃ ρ₂ ρ₃ E₃ hh₂ hh₃ hE₃).1 (a, A) ha hSrc₂₃
    obtain ⟨δ, hδ_pos, hδ_le, hComp⟩ :=
      hGrp.2.2.1 Λ h₃ h₂ ρ₃ ρ₂ E₃ E₂ Ξ₁ A hh₃ hE₃ hh₂ hE₂ hΞ₁_iso
    refine ⟨δ, hδ_pos, hδ_le, ?_, ?_⟩
    · intro ι₁ W₁ hW₁ b B hb hArr₁₂
      obtain ⟨h₁, ρ₁, E₁, _, hh₁, _, hRec₁⟩ := hP1.2.2.1 Λ ι₁ W₁ hW₁
      have hb₂ : b ∈ Metric.ball (0 : Point) ρ₂ :=
        Metric.ball_subset_ball hδ_le hb
      have hSrc₁₂ : IsSourceArrow Λ (germRecordPair Λ h₂) b B (germRecordPair Λ h₁) := by
        rw [hRec₂, hRec₁]; exact hArr₁₂
      obtain ⟨Ξ₂, hΞ₂_iso, hΞ₂_0, _⟩ :=
        (hPhysHom.2.2.2.2.1 Λ h₁ h₂ ρ₁ ρ₂ E₂ hh₁ hh₂ hE₂).1 (b, B) hb₂ hSrc₁₂
      have hΞ₂_ball : Ξ₂ 0 ∈ Metric.ball (0 : Point) δ := by rwa [hΞ₂_0]
      obtain ⟨p, ⟨hp_comp, hp_eq, hp_iso, hp_src⟩, _⟩ := hComp h₁ ρ₁ Ξ₂ B hh₁ hΞ₂_iso hΞ₂_ball
      rw [hΞ₁_0, hΞ₂_0] at hp_comp
      have hp_ball : p.1 ∈ Metric.ball (0 : Point) ρ₃ := by
        rw [hp_eq]; exact hp_iso.2.1
      have hp_arr : IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₃ := by
        unfold IsOrdinaryPhysicalArrow; rw [← hRec₃, ← hRec₁]; exact hp_src
      refine ⟨p, ⟨hp_comp, hp_ball, hp_arr⟩, ?_⟩
      rintro q ⟨hq_comp, _, _⟩
      have hEq := (hGrp.1 Λ h₃ ρ₃ E₃ hh₃ hE₃).1 a A b B q.1 q.2 p.1 p.2 hq_comp hp_comp
      exact Prod.ext hEq.1 hEq.2
    · intro b hb B
      have hb₂ : b ∈ Metric.ball (0 : Point) ρ₂ := Metric.ball_subset_ball hδ_le hb
      have hBall₂ := hP1.2.2.2.2.1 Λ ι₂ W₂ hW₂ h₂ ρ₂ E₂ hh₂ hE₂ hRec₂ b hb₂ B
      dsimp only at hBall₂
      set W₁ := ordinaryPushforward Λ b B W₂
      have hW₁_ord : IsOrdinaryTuple Λ W₁ := hBall₂.2.2.2.2.2.1
      have hArr₁₂ : IsOrdinaryPhysicalArrow Λ W₁ b B W₂ := hBall₂.2.2.2.2.2.2.2.1
      obtain ⟨h₁, ρ₁, E₁, _, hh₁, _, hRec₁⟩ := hP1.2.2.1 Λ Bool W₁ hW₁_ord
      have hSrc₁₂ : IsSourceArrow Λ (germRecordPair Λ h₂) b B (germRecordPair Λ h₁) := by
        rw [hRec₂, hRec₁]; exact hArr₁₂
      obtain ⟨Ξ₂, hΞ₂_iso, hΞ₂_0, _⟩ :=
        (hPhysHom.2.2.2.2.1 Λ h₁ h₂ ρ₁ ρ₂ E₂ hh₁ hh₂ hE₂).1 (b, B) hb₂ hSrc₁₂
      have hΞ₂_ball : Ξ₂ 0 ∈ Metric.ball (0 : Point) δ := by rwa [hΞ₂_0]
      obtain ⟨p, ⟨hp_comp, hp_eq, hp_iso, hp_src⟩, _⟩ := hComp h₁ ρ₁ Ξ₂ B hh₁ hΞ₂_iso hΞ₂_ball
      rw [hΞ₁_0, hΞ₂_0] at hp_comp
      have hp_ball : p.1 ∈ Metric.ball (0 : Point) ρ₃ := by
        rw [hp_eq]; exact hp_iso.2.1
      have hp_arr : IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₃ := by
        unfold IsOrdinaryPhysicalArrow; rw [← hRec₃, ← hRec₁]; exact hp_src
      have hW₂_push := hP1.2.2.2.2.2 Λ ι₃ ι₂ W₃ W₂ hW₃ hW₂ a A hArr₂₃
      have hW₂_rec_eq : ordinaryRecordPair Λ (ordinaryPushforward Λ a A W₃) =
          ordinaryRecordPair Λ W₂ :=
        (hP1.1 Λ Bool ι₂ (ordinaryPushforward Λ a A W₃) W₂ hW₂_push.2.1 hW₂).mp hW₂_push.2.2.2.1
      have hPushEq : ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃) = W₁ := by
        change ordinaryRegister Λ
            (ordinaryRecordInput
              (ordinarySourceTarget Λ (ordinaryRecordPair Λ (ordinaryPushforward Λ a A W₃)) b B)) =
          ordinaryRegister Λ
            (ordinaryRecordInput (ordinarySourceTarget Λ (ordinaryRecordPair Λ W₂) b B))
        rw [hW₂_rec_eq]
      have hW₁_push := hP1.2.2.2.2.2 Λ ι₃ Bool W₃ W₁ hW₃ hW₁_ord p.1 p.2 hp_arr
      refine ⟨p, ⟨hp_comp, hp_ball, ?_, ?_⟩, ?_⟩
      · rw [hPushEq]; exact hW₁_push.2.2.1
      · rw [hPushEq]; exact hW₁_push.2.2.2.1
      · rintro q ⟨hq_comp, _, _, _⟩
        have hEq := (hGrp.1 Λ h₃ ρ₃ E₃ hh₃ hE₃).1 a A b B q.1 q.2 p.1 p.2 hq_comp hp_comp
        exact Prod.ext hEq.1 hEq.2
  · -- (3c) Exact SL_2 × SL_2 associativity
    intro Λ ι₂ ι₃ W₂ W₃ hW₂ hW₃ h₃ h₂ ρ₃ ρ₂ E₃ E₂ hh₃ hE₃ hRec₃ hh₂ hE₂ hRec₂ a A B C ha hArr₂₃
    have hSrc₂₃ : IsSourceArrow Λ (germRecordPair Λ h₃) a A (germRecordPair Λ h₂) := by
      rw [hRec₃, hRec₂]; exact hArr₂₃
    obtain ⟨Ξ₁, hΞ₁_iso, hΞ₁_0, _⟩ :=
      (hPhysHom.2.2.2.2.1 Λ h₂ h₃ ρ₂ ρ₃ E₃ hh₂ hh₃ hE₃).1 (a, A) ha hSrc₂₃
    obtain ⟨δ_comp, hδ_comp_pos, _, hComp₁⟩ :=
      hGrp.2.2.1 Λ h₃ h₂ ρ₃ ρ₂ E₃ E₂ Ξ₁ A hh₃ hE₃ hh₂ hE₂ hΞ₁_iso
    obtain ⟨δ_assoc, hδ_assoc_pos, hδ_assoc_le, hAssoc⟩ :=
      hGrp.2.2.2.2.2.1 Λ h₃ h₂ ρ₃ ρ₂ E₃ E₂ Ξ₁ A B C hh₃ hE₃ hh₂ hE₂ hΞ₁_iso
    have h0_mem : (0 : Point) ∈ Metric.ball (0 : Point) ρ₂ := Metric.mem_ball_self hh₂.1
    obtain ⟨δ_ds, hMap₂, KMap₂, hδ_ds_pos, _, hMap₂_an, _, _, hMap₂_ds⟩ :=
      (hSpinTr.2.2.2.2.2.1 Λ h₂ ρ₂ E₂ hh₂ hE₂).2 0 h0_mem
    have hDS0 : IsDoubleShift h₂ ρ₂ E₂ 0 0 0 1 :=
      (hSpinTr.2.2.2.2.1 Λ h₂ ρ₂ E₂ 0 hh₂ hE₂ h0_mem).2.2.2.2.2.2.2
    have hMap₂_0 : hMap₂ (0, 0) = 0 :=
      ((hSpinTr.2.2.2.2.2.1 Λ h₂ ρ₂ E₂ hh₂ hE₂).1 0 0 (hMap₂ (0, 0)) 0 (KMap₂ (0, 0)) 1
        (hMap₂_ds 0 (Metric.mem_ball_self hδ_ds_pos) 0 (Metric.mem_ball_self hδ_ds_pos)) hDS0).1
    have hMap₂_cont : ContinuousAt (fun p : Point × Point =>
        hMap₂ (p.1, FullSpinGroup.vectorAction B p.2)) (0, 0) := by
      have hAn0 : AnalyticAt ℂ hMap₂ (0, 0) :=
        hMap₂_an (0, 0) ⟨Metric.mem_ball_self hδ_ds_pos, Metric.mem_ball_self hδ_ds_pos⟩
      let L : Point × Point → Point × Point := fun p => (p.1, FullSpinGroup.vectorAction B p.2)
      have hLin : Continuous L :=
        continuous_fst.prodMk
          (((FullSpinGroup.vectorAction B).toLinearMap.toContinuousLinearMap).continuous.comp
            continuous_snd)
      have hAn0' : ContinuousAt hMap₂ (L ((0 : Point), (0 : Point))) := by
        have hL0 : L ((0 : Point), (0 : Point)) = ((0 : Point), (0 : Point)) :=
          Prod.ext rfl (map_zero _)
        rw [hL0]
        exact hAn0.continuousAt
      exact hAn0'.comp (hLin.continuousAt (x := ((0 : Point), (0 : Point))))
    have hTend : Tendsto (fun p : Point × Point =>
        hMap₂ (p.1, FullSpinGroup.vectorAction B p.2))
        (𝓝 ((0 : Point), (0 : Point))) (𝓝 (0 : Point)) := by
      have h0eq : hMap₂ (0, FullSpinGroup.vectorAction B 0) = 0 := by
        simpa only [map_zero] using hMap₂_0
      simpa only [h0eq] using hMap₂_cont.tendsto
    have hEvBall : ∀ᶠ p : Point × Point in 𝓝 ((0 : Point), (0 : Point)),
        p.1 ∈ Metric.ball (0 : Point) δ_ds ∧
        FullSpinGroup.vectorAction B p.2 ∈ Metric.ball (0 : Point) δ_ds ∧
        hMap₂ (p.1, FullSpinGroup.vectorAction B p.2) ∈ Metric.ball (0 : Point) δ_comp := by
      have h1 : ∀ᶠ p : Point × Point in 𝓝 ((0 : Point), (0 : Point)),
          p.1 ∈ Metric.ball (0 : Point) δ_ds :=
        continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds 0 hδ_ds_pos)
      have h2 : ∀ᶠ p : Point × Point in 𝓝 ((0 : Point), (0 : Point)),
          FullSpinGroup.vectorAction B p.2 ∈ Metric.ball (0 : Point) δ_ds := by
        have hL : Continuous (fun p : Point × Point => FullSpinGroup.vectorAction B p.2) :=
          ((FullSpinGroup.vectorAction B).toLinearMap.toContinuousLinearMap).continuous.comp
            continuous_snd
        have hL0 : FullSpinGroup.vectorAction B 0 = 0 := map_zero _
        exact hL.continuousAt.eventually (by dsimp only; rw [hL0]; exact Metric.ball_mem_nhds 0 hδ_ds_pos)
      have h3 : ∀ᶠ p : Point × Point in 𝓝 ((0 : Point), (0 : Point)),
          hMap₂ (p.1, FullSpinGroup.vectorAction B p.2) ∈ Metric.ball (0 : Point) δ_comp :=
        hTend.eventually (Metric.ball_mem_nhds 0 hδ_comp_pos)
      filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
      exact ⟨hp1, hp2, hp3⟩
    rw [Metric.eventually_nhds_iff] at hEvBall
    obtain ⟨δ_cont, hδ_cont_pos, hδ_cont_spec⟩ := hEvBall
    let δ : ℝ := min δ_assoc (min δ_comp δ_cont)
    have hδ_pos : 0 < δ := lt_min hδ_assoc_pos (lt_min hδ_comp_pos hδ_cont_pos)
    have hδ_le_assoc : δ ≤ δ_assoc := min_le_left _ _
    have hδ_le_cont : δ ≤ δ_cont := (min_le_right _ _).trans (min_le_right _ _)
    have hδ_le : δ ≤ ρ₂ := hδ_le_assoc.trans hδ_assoc_le
    refine ⟨δ, hδ_pos, hδ_le, ?_, ?_⟩
    · intro b hb c hc
      have hAs := hAssoc b (Metric.ball_subset_ball hδ_le_assoc hb)
        c (Metric.ball_subset_ball hδ_le_assoc hc)
      rwa [hΞ₁_0] at hAs
    · intro ι₁ W₁ hW₁ h₁ ρ₁ E₁ hh₁ hE₁ hRec₁ b hb hArr₁₂
      have hb₂ : b ∈ Metric.ball (0 : Point) ρ₂ := Metric.ball_subset_ball hδ_le hb
      have hSrc₁₂ : IsSourceArrow Λ (germRecordPair Λ h₂) b B (germRecordPair Λ h₁) := by
        rw [hRec₂, hRec₁]; exact hArr₁₂
      obtain ⟨Ξ₂, hΞ₂_iso, hΞ₂_0, _⟩ :=
        (hPhysHom.2.2.2.2.1 Λ h₁ h₂ ρ₁ ρ₂ E₂ hh₁ hh₂ hE₂).1 (b, B) hb₂ hSrc₁₂
      obtain ⟨δ₂', hδ₂'_pos, hδ₂'_le, hComp₂⟩ :=
        hGrp.2.2.1 Λ h₂ h₁ ρ₂ ρ₁ E₂ E₁ Ξ₂ B hh₂ hE₂ hh₁ hE₁ hΞ₂_iso
      let δ₂ : ℝ := min δ δ₂'
      have hδ₂_pos : 0 < δ₂ := lt_min hδ_pos hδ₂'_pos
      have hδ₂_le : δ₂ ≤ min δ ρ₁ := min_le_min le_rfl hδ₂'_le
      refine ⟨δ₂, hδ₂_pos, hδ₂_le, ?_⟩
      intro c hc
      have hc_δ : c ∈ Metric.ball (0 : Point) δ := Metric.ball_subset_ball (min_le_left _ _) hc
      have hc_δ₂' : c ∈ Metric.ball (0 : Point) δ₂' := Metric.ball_subset_ball (min_le_right _ _) hc
      have hc_ρ₁ : c ∈ Metric.ball (0 : Point) ρ₁ := Metric.ball_subset_ball hδ₂'_le hc_δ₂'
      obtain ⟨ab, bc, dL, dR, AB, BC, LL, LR, hC1, hC2, hC3, hC4, hdEq, hLEq⟩ := by
        have hAs := hAssoc b (Metric.ball_subset_ball hδ_le_assoc hb)
          c (Metric.ball_subset_ball hδ_le_assoc hc_δ)
        rwa [hΞ₁_0] at hAs
      -- Realize W₀ := ordinaryPushforward Λ c C W₁ by a marked normal metric h₀
      have hBall₁ := hP1.2.2.2.2.1 Λ ι₁ W₁ hW₁ h₁ ρ₁ E₁ hh₁ hE₁ hRec₁ c hc_ρ₁ C
      dsimp only at hBall₁
      set W₀ := ordinaryPushforward Λ c C W₁
      have hW₀_ord : IsOrdinaryTuple Λ W₀ := hBall₁.2.2.2.2.2.1
      have hArr₀₁ : IsOrdinaryPhysicalArrow Λ W₀ c C W₁ := hBall₁.2.2.2.2.2.2.2.1
      obtain ⟨h₀, ρ₀, _, _, hh₀, _, hRec₀⟩ := hP1.2.2.1 Λ Bool W₀ hW₀_ord
      have hSrc₀₁ : IsSourceArrow Λ (germRecordPair Λ h₁) c C (germRecordPair Λ h₀) := by
        rw [hRec₁, hRec₀]; exact hArr₀₁
      obtain ⟨Ξ₃, hΞ₃_iso, hΞ₃_0, _⟩ :=
        (hPhysHom.2.2.2.2.1 Λ h₀ h₁ ρ₀ ρ₁ E₁ hh₀ hh₁ hE₁).1 (c, C) hc_ρ₁ hSrc₀₁
      have hΞ₃_ball : Ξ₃ 0 ∈ Metric.ball (0 : Point) δ₂' := by rwa [hΞ₃_0]
      obtain ⟨p₂, ⟨hp₂_comp, hp₂_eq, hp₂_iso, _⟩, _⟩ := hComp₂ h₀ ρ₀ Ξ₃ C hh₀ hΞ₃_iso hΞ₃_ball
      rw [hΞ₂_0, hΞ₃_0] at hp₂_comp
      have hp₂_eq_bc : p₂.1 = bc ∧ p₂.2 = BC :=
        (hGrp.1 Λ h₂ ρ₂ E₂ hh₂ hE₂).1 b B c C p₂.1 p₂.2 bc BC hp₂_comp hC3
      have hbc_in_comp : bc ∈ Metric.ball (0 : Point) δ_comp := by
        have hdist : dist ((b, c) : Point × Point) ((0 : Point), (0 : Point)) < δ_cont := by
          rw [Prod.dist_eq]
          exact max_lt (Metric.mem_ball.mp (Metric.ball_subset_ball hδ_le_cont hb))
            (Metric.mem_ball.mp (Metric.ball_subset_ball hδ_le_cont hc_δ))
        obtain ⟨hb_ds, hBc_ds, hMap_ball⟩ := hδ_cont_spec hdist
        obtain ⟨K₃, hDS₃, _⟩ := hC3
        have hEq_map := ((hSpinTr.2.2.2.2.2.1 Λ h₂ ρ₂ E₂ hh₂ hE₂).1 b
          (FullSpinGroup.vectorAction B c) bc (hMap₂ (b, FullSpinGroup.vectorAction B c))
          K₃ (KMap₂ (b, FullSpinGroup.vectorAction B c))
          hDS₃ (hMap₂_ds b hb_ds (FullSpinGroup.vectorAction B c) hBc_ds)).1
        rwa [hEq_map]
      have hΞ₂₃_ball : (fun y => Ξ₂ (Ξ₃ y)) 0 ∈ Metric.ball (0 : Point) δ_comp := by
        change Ξ₂ (Ξ₃ 0) ∈ Metric.ball (0 : Point) δ_comp
        rw [← hp₂_eq, hp₂_eq_bc.1]
        exact hbc_in_comp
      obtain ⟨p₃, ⟨hp₃_comp, hp₃_eq, hp₃_iso, hp₃_src⟩, _⟩ :=
        hComp₁ h₀ ρ₀ (fun y => Ξ₂ (Ξ₃ y)) p₂.2 hh₀ hp₂_iso hΞ₂₃_ball
      have hΞ₂₃_0 : Ξ₂ (Ξ₃ 0) = bc := hp₂_eq.symm.trans hp₂_eq_bc.1
      rw [hΞ₁_0, hΞ₂₃_0, hp₂_eq_bc.2] at hp₃_comp
      have hp₃_eq_dR : p₃.1 = dR ∧ p₃.2 = LR :=
        (hGrp.1 Λ h₃ ρ₃ E₃ hh₃ hE₃).1 a A bc BC p₃.1 p₃.2 dR LR hp₃_comp hC4
      have hdL_ball : dL ∈ Metric.ball (0 : Point) ρ₃ := by
        rw [hdEq, ← hp₃_eq_dR.1, hp₃_eq]
        exact hp₃_iso.2.1
      have hArr₀₃ : IsOrdinaryPhysicalArrow Λ W₀ dL LL W₃ := by
        unfold IsOrdinaryPhysicalArrow
        rw [hdEq, hLEq, ← hp₃_eq_dR.1, ← hp₃_eq_dR.2, ← hRec₃, ← hRec₀]
        exact hp₃_src
      -- Rewrite iterated ordinaryPushforward to W₀ using OrdinaryTupleComparable invariance
      have hW₂_push := hP1.2.2.2.2.2 Λ ι₃ ι₂ W₃ W₂ hW₃ hW₂ a A hArr₂₃
      have hW₂_rec_eq : ordinaryRecordPair Λ (ordinaryPushforward Λ a A W₃) =
          ordinaryRecordPair Λ W₂ :=
        (hP1.1 Λ Bool ι₂ (ordinaryPushforward Λ a A W₃) W₂ hW₂_push.2.1 hW₂).mp hW₂_push.2.2.2.1
      have hW₁_push := hP1.2.2.2.2.2 Λ ι₂ ι₁ W₂ W₁ hW₂ hW₁ b B hArr₁₂
      have hW₁_rec_eq : ordinaryRecordPair Λ (ordinaryPushforward Λ b B W₂) =
          ordinaryRecordPair Λ W₁ :=
        (hP1.1 Λ Bool ι₁ (ordinaryPushforward Λ b B W₂) W₁ hW₁_push.2.1 hW₁).mp hW₁_push.2.2.2.1
      have hIter_eq : ordinaryPushforward Λ c C
          (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃)) = W₀ := by
        have hStep1 : ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃) =
            ordinaryPushforward Λ b B W₂ := by
          change ordinaryRegister Λ
              (ordinaryRecordInput
                (ordinarySourceTarget Λ (ordinaryRecordPair Λ (ordinaryPushforward Λ a A W₃)) b B)) =
            ordinaryRegister Λ
              (ordinaryRecordInput (ordinarySourceTarget Λ (ordinaryRecordPair Λ W₂) b B))
          rw [hW₂_rec_eq]
        rw [hStep1]
        change ordinaryRegister Λ
            (ordinaryRecordInput
              (ordinarySourceTarget Λ (ordinaryRecordPair Λ (ordinaryPushforward Λ b B W₂)) c C)) =
          ordinaryRegister Λ
            (ordinaryRecordInput (ordinarySourceTarget Λ (ordinaryRecordPair Λ W₁) c C))
        rw [hW₁_rec_eq]
      have hW₀_push := hP1.2.2.2.2.2 Λ ι₃ Bool W₃ W₀ hW₃ hW₀_ord dL LL hArr₀₃
      refine ⟨ab, bc, dL, dR, AB, BC, LL, LR, hC1, hC2, hC3, hC4, hdEq, hLEq, hdL_ball, ?_, ?_⟩
      · rw [hIter_eq]; exact hW₀_push.2.2.1
      · rw [hIter_eq]; exact hW₀_push.2.2.2.1

/-! ### Part 4: Definition 2.3 Moving Calibration `j_B : 𝒪_s(1) → 𝒪_t(1)` and Sign Uniqueness -/

private lemma oa_alphaPiUp_eval (a : Bool) (ζ : ℂ) :
    (alphaPiUp a ζ 0 = if a then -1 else -ζ) ∧
    (alphaPiUp a ζ 1 = if a then ζ else 1) := by
  cases a <;>
    simp [alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two]

private lemma oa_mulVec_alphaPiUp_eq_chart (B : SpinConnectionAlgebra.SpinMatrix)
    (a b : Bool) (ζ : ℂ) (hμ : spinMobiusChartMult B a b ζ ≠ 0) :
    B.mulVec (alphaPiUp a ζ) =
      spinMobiusChartMult B a b ζ • alphaPiUp b (spinMobiusChartCoord B a b ζ) := by
  funext k
  have hPi := oa_alphaPiUp_eval b (spinMobiusChartCoord B a b ζ)
  fin_cases k
  · change B.mulVec (alphaPiUp a ζ) 0 =
      spinMobiusChartMult B a b ζ * alphaPiUp b (spinMobiusChartCoord B a b ζ) 0
    rw [hPi.1]
    cases b <;> simp only [spinMobiusChartMult, spinMobiusChartCoord, Bool.false_eq_true, ↓reduceIte] at hμ ⊢
    · field_simp [hμ]
    · ring
  · change B.mulVec (alphaPiUp a ζ) 1 =
      spinMobiusChartMult B a b ζ * alphaPiUp b (spinMobiusChartCoord B a b ζ) 1
    rw [hPi.2]
    cases b <;> simp only [spinMobiusChartMult, spinMobiusChartCoord, Bool.false_eq_true, ↓reduceIte] at hμ ⊢
    · ring
    · have hμ' : B.mulVec (alphaPiUp a ζ) 0 ≠ 0 := neg_ne_zero.mp hμ
      field_simp [hμ']

private lemma oa_part4a_algebra :
    (∀ (B : SpinConnectionAlgebra.SpinMatrix) (a : Bool) (ζ c : ℂ),
      spinMobiusChartMult B a a ζ = spinMobiusMult B a ζ ∧
      spinMobiusChartCoord B a a ζ = spinMobius B a ζ ∧
      ordinaryDegOneMap B a a ζ c = ordinaryDegOneMapSame B a ζ c) ∧
    (∀ (a : Bool) (ζ c : ℂ),
      spinMobiusChartMult (1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = 1 ∧
      spinMobiusChartCoord (1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = ζ ∧
      ordinaryDegOneMap (1 : SpinConnectionAlgebra.SpinMatrix) a a ζ c = c) ∧
    (∀ (a : Bool) (ζ c : ℂ),
      spinMobiusChartMult (-1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = -1 ∧
      spinMobiusChartCoord (-1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = ζ ∧
      ordinaryDegOneMap (-1 : SpinConnectionAlgebra.SpinMatrix) a a ζ c = -c) ∧
    (∀ (B : SpinConnectionAlgebra.SpinMatrix) (a b : Bool) (ζ c : ℂ),
      spinMobiusChartMult (-B) a b ζ = -spinMobiusChartMult B a b ζ ∧
      spinMobiusChartCoord (-B) a b ζ = spinMobiusChartCoord B a b ζ ∧
      ordinaryDegOneMap (-B) a b ζ c = -ordinaryDegOneMap B a b ζ c) ∧
    (∀ (B₁ B₂ : SpinConnectionAlgebra.SpinMatrix) (a b d : Bool) (ζ c : ℂ),
      spinMobiusChartMult B₂ a b ζ ≠ 0 →
      spinMobiusChartMult B₁ b d (spinMobiusChartCoord B₂ a b ζ) ≠ 0 →
      spinMobiusChartMult (B₁ * B₂) a d ζ =
        spinMobiusChartMult B₁ b d (spinMobiusChartCoord B₂ a b ζ) *
          spinMobiusChartMult B₂ a b ζ ∧
      spinMobiusChartCoord (B₁ * B₂) a d ζ =
        spinMobiusChartCoord B₁ b d (spinMobiusChartCoord B₂ a b ζ) ∧
      ordinaryDegOneMap (B₁ * B₂) a d ζ c =
        ordinaryDegOneMap B₁ b d (spinMobiusChartCoord B₂ a b ζ)
          (ordinaryDegOneMap B₂ a b ζ c)) ∧
    (∀ (B : SpinConnectionAlgebra.SpinMatrix), B.det = 1 →
      ∀ (a : Bool) (ζ : ℂ), ∃ b : Bool, spinMobiusChartMult B a b ζ ≠ 0) := by
  have hSame : ∀ (B : SpinConnectionAlgebra.SpinMatrix) (a : Bool) (ζ c : ℂ),
      spinMobiusChartMult B a a ζ = spinMobiusMult B a ζ ∧
      spinMobiusChartCoord B a a ζ = spinMobius B a ζ ∧
      ordinaryDegOneMap B a a ζ c = ordinaryDegOneMapSame B a ζ c := by
    intro B a ζ c
    have hM : spinMobiusChartMult B a a ζ = spinMobiusMult B a ζ := by
      cases a <;>
        simp only [spinMobiusChartMult, spinMobiusMult, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          (oa_alphaPiUp_eval _ ζ).1, (oa_alphaPiUp_eval _ ζ).2, Bool.false_eq_true, ↓reduceIte] <;>
        ring
    have hC : spinMobiusChartCoord B a a ζ = spinMobius B a ζ := by
      unfold spinMobiusChartCoord spinMobius
      rw [hM]
      congr 1
      cases a <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          (oa_alphaPiUp_eval _ ζ).1, (oa_alphaPiUp_eval _ ζ).2, Bool.false_eq_true, ↓reduceIte] <;>
        ring
    refine ⟨hM, hC, ?_⟩
    unfold ordinaryDegOneMap ordinaryDegOneMapSame
    rw [hM]
  refine ⟨hSame, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ζ c
    have hs := hSame 1 a ζ c
    have hm1 : spinMobiusMult (1 : SpinConnectionAlgebra.SpinMatrix) a ζ = 1 := by
      cases a <;> simp [spinMobiusMult]
    have hc1 : spinMobius (1 : SpinConnectionAlgebra.SpinMatrix) a ζ = ζ := by
      cases a <;> simp [spinMobius, spinMobiusMult]
    rw [hs.1, hs.2.1, hs.2.2, hm1, hc1]
    simp [ordinaryDegOneMapSame, hm1]
  · intro a ζ c
    have hs := hSame (-1) a ζ c
    have hm1 : spinMobiusMult (-1 : SpinConnectionAlgebra.SpinMatrix) a ζ = -1 := by
      cases a <;> simp [spinMobiusMult]
    have hc1 : spinMobius (-1 : SpinConnectionAlgebra.SpinMatrix) a ζ = ζ := by
      cases a <;> simp [spinMobius, spinMobiusMult]
    rw [hs.1, hs.2.1, hs.2.2, hm1, hc1]
    simp [ordinaryDegOneMapSame, hm1]
  · intro B a b ζ c
    have hNegVec : (-B).mulVec (alphaPiUp a ζ) = -(B.mulVec (alphaPiUp a ζ)) := by
      funext k; simp [Matrix.neg_mulVec]
    have hM : spinMobiusChartMult (-B) a b ζ = -spinMobiusChartMult B a b ζ := by
      unfold spinMobiusChartMult; rw [hNegVec]; cases b <;> simp
    have hC : spinMobiusChartCoord (-B) a b ζ = spinMobiusChartCoord B a b ζ := by
      unfold spinMobiusChartCoord; rw [hNegVec, hM]; cases b <;> simp [div_neg, neg_div]
    refine ⟨hM, hC, ?_⟩
    unfold ordinaryDegOneMap
    rw [hM, inv_neg, neg_mul]
  · intro B₁ B₂ a b d ζ c hμ₂ hμ₁
    have hVec : (B₁ * B₂).mulVec (alphaPiUp a ζ) =
        (spinMobiusChartMult B₁ b d (spinMobiusChartCoord B₂ a b ζ) *
          spinMobiusChartMult B₂ a b ζ) •
          alphaPiUp d (spinMobiusChartCoord B₁ b d (spinMobiusChartCoord B₂ a b ζ)) := by
      rw [← Matrix.mulVec_mulVec, oa_mulVec_alphaPiUp_eq_chart B₂ a b ζ hμ₂,
        Matrix.mulVec_smul, oa_mulVec_alphaPiUp_eq_chart B₁ b d _ hμ₁, smul_smul, mul_comm]
    have hPi := oa_alphaPiUp_eval d (spinMobiusChartCoord B₁ b d (spinMobiusChartCoord B₂ a b ζ))
    have hM : spinMobiusChartMult (B₁ * B₂) a d ζ =
        spinMobiusChartMult B₁ b d (spinMobiusChartCoord B₂ a b ζ) *
          spinMobiusChartMult B₂ a b ζ := by
      change (if d then -((B₁ * B₂).mulVec (alphaPiUp a ζ) 0) else (B₁ * B₂).mulVec (alphaPiUp a ζ) 1) = _
      rw [hVec]
      cases d <;> simp [hPi.1, hPi.2]
    have hC : spinMobiusChartCoord (B₁ * B₂) a d ζ =
        spinMobiusChartCoord B₁ b d (spinMobiusChartCoord B₂ a b ζ) := by
      change (if d then (B₁ * B₂).mulVec (alphaPiUp a ζ) 1 else -((B₁ * B₂).mulVec (alphaPiUp a ζ) 0)) /
          spinMobiusChartMult (B₁ * B₂) a d ζ = _
      rw [hVec, hM]
      cases d <;> simp only [Pi.smul_apply, smul_eq_mul, hPi.1, hPi.2, Bool.false_eq_true, ↓reduceIte]
      · rw [mul_neg, neg_neg, mul_div_cancel_left₀ _ (mul_ne_zero hμ₁ hμ₂)]
      · rw [mul_div_cancel_left₀ _ (mul_ne_zero hμ₁ hμ₂)]
    refine ⟨hM, hC, ?_⟩
    unfold ordinaryDegOneMap
    rw [hM, mul_inv, mul_assoc]
  · intro B hdet a ζ
    by_contra hAll
    push Not at hAll
    have h0 : B.mulVec (alphaPiUp a ζ) 0 = 0 := by
      have ht := hAll true
      simp only [spinMobiusChartMult, ↓reduceIte, neg_eq_zero] at ht
      exact ht
    have h1 : B.mulVec (alphaPiUp a ζ) 1 = 0 := by
      have hf := hAll false
      simp only [spinMobiusChartMult, Bool.false_eq_true, ↓reduceIte] at hf
      exact hf
    have hVec0 : B.mulVec (alphaPiUp a ζ) = 0 := by
      funext k; fin_cases k
      · exact h0
      · exact h1
    have hInv : B⁻¹ * B = 1 :=
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr (by rw [hdet]; exact one_ne_zero))
    have hPi0 : alphaPiUp a ζ = 0 := by
      calc alphaPiUp a ζ = (1 : SpinConnectionAlgebra.SpinMatrix).mulVec (alphaPiUp a ζ) :=
            (Matrix.one_mulVec _).symm
        _ = (B⁻¹ * B).mulVec (alphaPiUp a ζ) := by rw [hInv]
        _ = B⁻¹.mulVec (B.mulVec (alphaPiUp a ζ)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = B⁻¹.mulVec 0 := by rw [hVec0]
        _ = 0 := Matrix.mulVec_zero _
    have hEv := oa_alphaPiUp_eval a ζ
    cases a
    · have h1eq := congrFun hPi0 1
      simp only [hEv.2, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply] at h1eq
      exact one_ne_zero h1eq
    · have h0eq := congrFun hPi0 0
      simp only [hEv.1, ↓reduceIte, Pi.zero_apply, neg_eq_zero] at h0eq
      exact one_ne_zero h0eq

private lemma oa_holoAtlas_same_symm {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hA : IsHoloAtlas n U O φ)
    {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1
  · rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1

private lemma oa_holoAtlas_same_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hA : IsHoloAtlas n U O φ)
    {p q r : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have hc := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  refine ⟨hc.1, ?_⟩
  rw [← hc.2, hpq.2, hqr.2]

private lemma oa_holoAtlas_same_inChart {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} (hA : IsHoloAtlas n U O φ)
    {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) {j : ι}
    (hq : AtlasInChart O q j) :
    AtlasInChart O p j ∧ atlasCoord φ p j = atlasCoord φ q j := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 j := by rw [hpq.2]; exact hq
  have hc := hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 hpq.1 h1
  exact ⟨hc.1, by unfold atlasCoord; rw [← hc.2, hpq.2]⟩

private lemma oa_holoAtlas_ell0_in_own_chart {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (hD : IsOrdinaryDataPartial U O φ ℓ lam aK τ β κ) (a : Bool) (ζ : ℂ) :
    AtlasInChart O (ℓ 0 a ζ) (ℓ 0 a ζ).1 ∧
    atlasCoord φ (ℓ 0 a ζ) (ℓ 0 a ζ).1 = (ℓ 0 a ζ).2 ∧
    (ℓ 0 a ζ).2 ∈ U (ℓ 0 a ζ).1 := by
  obtain ⟨W, hW_nhds, hHol⟩ := hD.2.2.1
  have h0W : (0 : MPt) ∈ W := mem_of_mem_nhds hW_nhds
  obtain ⟨j, hj_ev, _⟩ := hHol a ((0 : MPt), ζ) ⟨h0W, Set.mem_univ ζ⟩
  have hj : AtlasInChart O (ℓ 0 a ζ) j := hj_ev.self_of_nhds
  have hU : (ℓ 0 a ζ).2 ∈ U (ℓ 0 a ζ).1 := (hD.1.2.1 (ℓ 0 a ζ).1 j).2 hj
  have hOii : (ℓ 0 a ζ).2 ∈ O (ℓ 0 a ζ).1 (ℓ 0 a ζ).1 := by
    rw [(hD.1.2.2.1 (ℓ 0 a ζ).1).1]; exact hU
  exact ⟨hOii, (hD.1.2.2.1 (ℓ 0 a ζ).1).2 _ hU, hU⟩

private lemma oa_lam_ne_zero {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    {lam : ι → ι → (Fin n → ℂ) → ℂ}
    (hA : IsHoloAtlas n U O φ) (hL : IsHoloLineBundle U O φ lam)
    {i j : ι} {y : Fin n → ℂ} (hy : y ∈ O i j) : lam i j y ≠ 0 := by
  have hyU : y ∈ U i := (hA.2.1 i j).2 hy
  have hφy : φ i j y ∈ O j i := hA.2.2.2.2.1 i j hy
  have hcoc := hL.2.2 i j i y hy hφy
  rw [hL.2.1 i y hyU] at hcoc
  exact right_ne_zero_of_mul_eq_one hcoc

private lemma oa_part4b_central_auto
    (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι) (hW : IsOrdinaryTuple Λ W) :
    let E_neg : ι → ι → (Fin 3 → ℂ) → ℂ := fun i i' y => -W.lam i i' y
    let b_id : ι → ι → (Fin 3 → ℂ) → ℂ := fun i i' y => -W.β i i' y
    (∀ i, ∀ y ∈ W.U i, E_neg i i y = -1 ∧ W.lam i i y = 1) ∧
    (∀ i i', DifferentiableOn ℂ (fun y => E_neg i i' y)
      {y | y ∈ W.U i ∧ AtlasInChart W.O (id (i, y)) i'}) ∧
    (∀ i i₂ i' i₂' y y₂, y ∈ W.U i → y₂ ∈ W.U i₂ →
      AtlasSame W.O W.φ (i, y) (i₂, y₂) →
      AtlasInChart W.O (id (i, y)) i' →
      AtlasInChart W.O (id (i₂, y₂)) i₂' →
      E_neg i₂ i₂' y₂ * W.lam i i₂ y =
        W.lam i' i₂' (atlasCoord W.φ (id (i, y)) i') * E_neg i i' y) ∧
    (∀ i i' y, y ∈ W.U i → AtlasInChart W.O (id (i, y)) i' →
      E_neg i i' y ≠ 0 ∧
      W.aK i' (atlasCoord W.φ (id (i, y)) i') *
          (transJac (fun y' => atlasCoord W.φ (id (i, y')) i') y).det =
        E_neg i i' y ^ 4 * W.aK i y ∧
      ∀ w, W.τ i' (atlasCoord W.φ (id (i, y)) i')
          (fderiv ℂ (fun y' => atlasCoord W.φ (id (i, y')) i') y w) =
        E_neg i i' y ^ 2 * W.τ i y w) ∧
    (∀ i j i' j' y, y ∈ W.O i j → y ∈ W.U i → W.φ i j y ∈ W.U j →
      AtlasInChart W.O (id (i, y)) i' → AtlasInChart W.O (id (j, W.φ i j y)) j' →
      W.β i j y - E_neg i i' y ^ 6 * W.β i' j' (atlasCoord W.φ (id (i, y)) i') =
        W.lam i j y ^ 6 * b_id j j' (W.φ i j y) - b_id i i' y) ∧
    IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id E_neg
      (-1 : SpinConnectionAlgebra.SpinMatrix) ∧
    IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id E_neg
      FullSpinGroup.central.2.val ∧
    IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id W.lam
      (1 : SpinConnectionAlgebra.SpinMatrix) ∧
    ¬ IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id E_neg
      (1 : SpinConnectionAlgebra.SpinMatrix) ∧
    ¬ IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id W.lam
      (-1 : SpinConnectionAlgebra.SpinMatrix) := by
  dsimp only
  have hD := hW.1.1
  have hA := hD.1
  have hL := hD.2.1
  have hLine0 : IsLineEmbedding W.O W.φ (W.ℓ 0) := (hD.2.2.2.1.self_of_nhds).1
  have haK_tr := hD.2.2.2.2.2.2.1
  have hτ_tr := hD.2.2.2.2.2.2.2.2.1
  have hβ_coc := hD.2.2.2.2.2.2.2.2.2.2.1
  have hκ_tr := hD.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hκ_p1 := hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hκ_nz := hD.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Auxiliary: W.lam satisfies moving calibration for B = 1
  have hCal_pos : IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id W.lam
      (1 : SpinConnectionAlgebra.SpinMatrix) := by
    intro a b ζ i i' hμ hi _ hi' hi'2
    have hPi := oa_alphaPiUp_eval a ζ
    have hP1 : P1Same a ζ b (spinMobiusChartCoord 1 a b ζ) ∧
        W.κ b (spinMobiusChartCoord 1 a b ζ) i = ordinaryDegOneMap 1 a b ζ (W.κ a ζ i) := by
      cases a <;> cases b
      · have hAlg := oa_part4a_algebra.2.1 false ζ (W.κ false ζ i)
        rw [hAlg.2.1, hAlg.2.2]
        exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      · have hμ_eq : spinMobiusChartMult (1 : SpinConnectionAlgebra.SpinMatrix) false true ζ = ζ := by
          simp [spinMobiusChartMult, Matrix.one_mulVec, hPi.1]
        have hζ0 : ζ ≠ 0 := by rwa [hμ_eq] at hμ
        have hC_eq : spinMobiusChartCoord (1 : SpinConnectionAlgebra.SpinMatrix) false true ζ = ζ⁻¹ := by
          simp [spinMobiusChartCoord, hμ_eq, Matrix.one_mulVec, hPi.2]
        have hSame := hLine0.1 false ζ true ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
        have hi_tr : AtlasInChart W.O (W.ℓ 0 true ζ⁻¹) i :=
          (oa_holoAtlas_same_inChart hA (oa_holoAtlas_same_symm hA hSame) hi).1
        have hk := hκ_p1 ζ i hζ0 hi hi_tr
        rw [hC_eq]
        refine ⟨Or.inr ⟨by decide, hζ0, rfl⟩, ?_⟩
        unfold ordinaryDegOneMap
        rw [hμ_eq, hk, inv_mul_cancel_left₀ hζ0]
      · have hμ_eq : spinMobiusChartMult (1 : SpinConnectionAlgebra.SpinMatrix) true false ζ = ζ := by
          simp [spinMobiusChartMult, Matrix.one_mulVec, hPi.2]
        have hζ0 : ζ ≠ 0 := by rwa [hμ_eq] at hμ
        have hC_eq : spinMobiusChartCoord (1 : SpinConnectionAlgebra.SpinMatrix) true false ζ = ζ⁻¹ := by
          simp [spinMobiusChartCoord, hμ_eq, Matrix.one_mulVec, hPi.1]
        have hSame := hLine0.1 true ζ false ζ⁻¹ (Or.inr ⟨by decide, hζ0, rfl⟩)
        have hi_tr : AtlasInChart W.O (W.ℓ 0 false ζ⁻¹) i :=
          (oa_holoAtlas_same_inChart hA (oa_holoAtlas_same_symm hA hSame) hi).1
        have hk := hκ_p1 ζ⁻¹ i (inv_ne_zero hζ0) hi_tr (by simpa only [inv_inv] using hi)
        rw [inv_inv] at hk
        rw [hC_eq]
        refine ⟨Or.inr ⟨by decide, hζ0, rfl⟩, ?_⟩
        unfold ordinaryDegOneMap
        rw [hμ_eq, hk]
      · have hAlg := oa_part4a_algebra.2.1 true ζ (W.κ true ζ i)
        rw [hAlg.2.1, hAlg.2.2]
        exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    have hSame := hLine0.1 a ζ b (spinMobiusChartCoord 1 a b ζ) hP1.1
    have hIn_i := (oa_holoAtlas_same_inChart hA (oa_holoAtlas_same_symm hA hSame) hi).1
    have hCoord_i : atlasCoord W.φ (W.ℓ 0 a ζ) i =
        atlasCoord W.φ (W.ℓ 0 b (spinMobiusChartCoord 1 a b ζ)) i :=
      (oa_holoAtlas_same_inChart hA hSame hIn_i).2
    have hTr := hκ_tr b (spinMobiusChartCoord 1 a b ζ) i i' hIn_i hi'2
    rw [← hCoord_i] at hTr
    have hlam_nz : W.lam i i' (atlasCoord W.φ (W.ℓ 0 a ζ) i) ≠ 0 :=
      oa_lam_ne_zero hA hL hi'
    rw [hTr, mul_inv_cancel_left₀ hlam_nz, hP1.2]
  have hCal_neg : IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id
      (fun i i' y => -W.lam i i' y) (-1 : SpinConnectionAlgebra.SpinMatrix) := by
    intro a b ζ i i' hμ hi hV hi' hi'2
    have hNeg := oa_part4a_algebra.2.2.2.1 (1 : SpinConnectionAlgebra.SpinMatrix) a b ζ (W.κ a ζ i)
    have hμ1 : spinMobiusChartMult (1 : SpinConnectionAlgebra.SpinMatrix) a b ζ ≠ 0 := by
      intro h0; exact hμ (by rw [hNeg.1, h0, neg_zero])
    rw [hNeg.2.1, hNeg.2.2]
    rw [hNeg.2.1] at hi'2
    have hPos := hCal_pos a b ζ i i' hμ1 hi hV hi' hi'2
    simp only [neg_mul, hPos]
  have hCentralEq : FullSpinGroup.central.2.val = (-1 : SpinConnectionAlgebra.SpinMatrix) := rfl
  have hNotPos : ¬ IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id
      (fun i i' y => -W.lam i i' y) (1 : SpinConnectionAlgebra.SpinMatrix) := by
    intro hBad
    obtain ⟨hIn, hCoord, hMemU⟩ := oa_holoAtlas_ell0_in_own_chart hD false 0
    set i := (W.ℓ 0 false 0).1
    have hμ1 : spinMobiusChartMult (1 : SpinConnectionAlgebra.SpinMatrix) false false 0 ≠ 0 := by
      rw [(oa_part4a_algebra.2.1 false 0 0).1]; exact one_ne_zero
    have hC1 : spinMobiusChartCoord (1 : SpinConnectionAlgebra.SpinMatrix) false false 0 = 0 :=
      (oa_part4a_algebra.2.1 false 0 0).2.1
    have hO1 : ordinaryDegOneMap (1 : SpinConnectionAlgebra.SpinMatrix) false false 0 (W.κ false 0 i) =
        W.κ false 0 i := (oa_part4a_algebra.2.1 false 0 _).2.2
    have hEq := hBad false false 0 i i hμ1 hIn (by rw [hCoord]; exact hMemU)
      (by change atlasCoord W.φ (W.ℓ 0 false 0) i ∈ W.O i i; rw [hCoord, (hA.2.2.1 i).1]; exact hMemU)
      (by rw [hC1]; exact hIn)
    dsimp only at hEq
    rw [hC1, hO1, hCoord, hL.2.1 i _ hMemU] at hEq
    have hκ0 : W.κ false 0 i ≠ 0 := hκ_nz false 0 i hIn
    have hTwo : (2 : ℂ) * W.κ false 0 i = 0 := by linear_combination -hEq
    exact mul_ne_zero two_ne_zero hκ0 hTwo
  have hNotNeg : ¬ IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id
      W.lam (-1 : SpinConnectionAlgebra.SpinMatrix) := by
    intro hBad
    obtain ⟨hIn, hCoord, hMemU⟩ := oa_holoAtlas_ell0_in_own_chart hD false 0
    set i := (W.ℓ 0 false 0).1
    have hμ1 : spinMobiusChartMult (-1 : SpinConnectionAlgebra.SpinMatrix) false false 0 ≠ 0 := by
      rw [(oa_part4a_algebra.2.2.1 false 0 0).1]; exact neg_ne_zero.mpr one_ne_zero
    have hC1 : spinMobiusChartCoord (-1 : SpinConnectionAlgebra.SpinMatrix) false false 0 = 0 :=
      (oa_part4a_algebra.2.2.1 false 0 0).2.1
    have hO1 : ordinaryDegOneMap (-1 : SpinConnectionAlgebra.SpinMatrix) false false 0 (W.κ false 0 i) =
        -W.κ false 0 i := (oa_part4a_algebra.2.2.1 false 0 _).2.2
    have hEq := hBad false false 0 i i hμ1 hIn (by rw [hCoord]; exact hMemU)
      (by change atlasCoord W.φ (W.ℓ 0 false 0) i ∈ W.O i i; rw [hCoord, (hA.2.2.1 i).1]; exact hMemU)
      (by rw [hC1]; exact hIn)
    rw [hC1, hO1, hCoord, hL.2.1 i _ hMemU] at hEq
    have hκ0 : W.κ false 0 i ≠ 0 := hκ_nz false 0 i hIn
    have hTwo : (2 : ℂ) * W.κ false 0 i = 0 := by linear_combination hEq
    exact mul_ne_zero two_ne_zero hκ0 hTwo
  refine ⟨?_, ?_, ?_, ?_, ?_, hCal_neg, by rw [hCentralEq]; exact hCal_neg,
    hCal_pos, hNotPos, hNotNeg⟩
  · intro i y hy
    rw [hL.2.1 i y hy]; exact ⟨rfl, rfl⟩
  · intro i i'
    exact (hL.1 i i').neg.mono fun y hy => hy.2
  · intro i i₂ i' i₂' y y₂ _ _ hSame hi' hi₂'
    have h1 : W.φ i i₂ y ∈ W.O i₂ i₂' := by rw [hSame.2]; exact hi₂'
    have h2 : W.φ i i' y ∈ W.O i' i₂' := by
      have hc := hA.2.2.2.2.2.2.1 i i₂ i₂' y hSame.1 h1
      have hsym := hA.2.2.2.2.1 i i' hi'
      have hback : W.φ i' i (W.φ i i' y) = y := hA.2.2.2.2.2.1 i i' y hi'
      have hc2 := hA.2.2.2.2.2.2.1 i' i i₂' (W.φ i i' y) hsym (by rw [hback]; exact hc.1)
      exact hc2.1
    have hc1 := hL.2.2 i i₂ i₂' y hSame.1 h1
    have hc2 := hL.2.2 i i' i₂' y hi' h2
    rw [hSame.2] at hc1
    change -W.lam i₂ i₂' y₂ * W.lam i i₂ y = W.lam i' i₂' (W.φ i i' y) * (-W.lam i i' y)
    rw [neg_mul, mul_neg, hc1, hc2]
  · intro i i' y _ hi'
    have hnz : -W.lam i i' y ≠ 0 := neg_ne_zero.mpr (oa_lam_ne_zero hA hL hi')
    have hPow4 : (-W.lam i i' y) ^ 4 = W.lam i i' y ^ 4 := by ring
    have hPow2 : (-W.lam i i' y) ^ 2 = W.lam i i' y ^ 2 := by ring
    refine ⟨hnz, ?_, ?_⟩
    · rw [hPow4]; exact haK_tr i i' y hi'
    · intro w; rw [hPow2]; exact hτ_tr i i' y hi' w
  · intro i j i' j' y hij _ _ hi' hj'
    have hPow6 : (-W.lam i i' y) ^ 6 = W.lam i i' y ^ 6 := by ring
    rw [hPow6]
    have h1 : W.φ i j y ∈ W.O j j' := hj'
    have hc_ijj' := hβ_coc i j j' y hij h1
    have h2 : W.φ i i' y ∈ W.O i' j' := by
      have hc := hA.2.2.2.2.2.2.1 i j j' y hij h1
      have hsym := hA.2.2.2.2.1 i i' hi'
      have hback := hA.2.2.2.2.2.1 i i' y hi'
      exact (hA.2.2.2.2.2.2.1 i' i j' (W.φ i i' y) hsym (by rw [hback]; exact hc.1)).1
    have hc_ii'j' := hβ_coc i i' j' y hi' h2
    change W.β i j y - W.lam i i' y ^ 6 * W.β i' j' (W.φ i i' y) =
      W.lam i j y ^ 6 * (-W.β j j' (W.φ i j y)) - (-W.β i i' y)
    linear_combination hc_ii'j' - hc_ijj'

private lemma oa_fourth_root_eq_one {z : ℂ} (hz4 : z ^ 4 = 1) (hnear : ‖z - 1‖ < 1) : z = 1 := by
  have hfac : (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I) = 0 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (z - 1) * (z + 1) * (z - Complex.I) * (z + Complex.I)
        = (z ^ 2 - 1) * (z ^ 2 - Complex.I ^ 2) := by ring
      _ = (z ^ 2 - 1) * (z ^ 2 + 1) := by rw [hI2]; ring
      _ = z ^ 4 - 1 := by ring
      _ = 0 := by rw [hz4, sub_self]
  rcases mul_eq_zero.mp hfac with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact sub_eq_zero.mp h1
      · have hz : z = -1 := by linear_combination h2
        rw [hz] at hnear
        have hnorm : ‖(-1 : ℂ) - 1‖ = 2 := by
          have : (-1 : ℂ) - 1 = -(2 : ℂ) := by ring
          rw [this, norm_neg, Complex.norm_ofNat]
        linarith
    · have hz : z = Complex.I := sub_eq_zero.mp h3
      rw [hz] at hnear
      have hge : (1 : ℝ) ≤ ‖Complex.I - 1‖ := by
        have hre : |(Complex.I - 1).re| ≤ ‖Complex.I - 1‖ := Complex.abs_re_le_norm _
        have hre1 : (Complex.I - 1).re = -1 := by simp
        rw [hre1, abs_neg, abs_one] at hre
        exact hre
      linarith
  · have hz : z = -Complex.I := by linear_combination h4
    rw [hz] at hnear
    have hge : (1 : ℝ) ≤ ‖-Complex.I - 1‖ := by
      have hre : |(-Complex.I - 1).re| ≤ ‖-Complex.I - 1‖ := Complex.abs_re_le_norm _
      have hre1 : (-Complex.I - 1).re = -1 := by simp
      rw [hre1, abs_neg, abs_one] at hre
      exact hre
    linarith

private lemma oa_part4c_sign_uniqueness
    (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂)
    (hD₁ : IsOrdinaryDataPartial W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ)
    (hD₂ : IsOrdinaryDataPartial W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ)
    (B : SpinConnectionAlgebra.SpinMatrix) (hBdet : B.det = 1)
    (V : ι₁ → Set (Fin 3 → ℂ)) (f : ι₁ × (Fin 3 → ℂ) → ι₂ × (Fin 3 → ℂ))
    (_hV : IsAtlasNbhd W₁.U W₁.O W₁.φ V {p | ∃ a ζ, p = W₁.ℓ 0 a ζ})
    (hf : IsAtlasMapOn W₁.O W₁.φ W₂.O W₂.φ V f)
    (hfLine : ∀ (a b : Bool) (ζ : ℂ), spinMobiusChartMult B a b ζ ≠ 0 →
      AtlasMapsTo W₁.O W₁.φ W₂.O W₂.φ V f (W₁.ℓ 0 a ζ)
        (W₂.ℓ 0 b (spinMobiusChartCoord B a b ζ))) :
    (∀ (W₁' W₂' : ι₁ → Set (Fin 3 → ℂ)) (E₁ E₂ : ι₁ → ι₂ → (Fin 3 → ℂ) → ℂ),
      IsAtlasNbhd W₁.U W₁.O W₁.φ W₁' {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
      IsAtlasNbhd W₁.U W₁.O W₁.φ W₂' {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
      (∀ i, W₁' i ⊆ V i) → (∀ i, W₂' i ⊆ V i) →
      (∀ i i', DifferentiableOn ℂ (E₁ i i')
        {y | y ∈ W₁' i ∧ AtlasInChart W₂.O (f (i, y)) i'}) →
      (∀ i i', DifferentiableOn ℂ (E₂ i i')
        {y | y ∈ W₂' i ∧ AtlasInChart W₂.O (f (i, y)) i'}) →
      (∀ i i₂ i' i₂' y y₂, y ∈ W₁' i → y₂ ∈ W₁' i₂ →
        AtlasSame W₁.O W₁.φ (i, y) (i₂, y₂) →
        AtlasInChart W₂.O (f (i, y)) i' → AtlasInChart W₂.O (f (i₂, y₂)) i₂' →
        E₁ i₂ i₂' y₂ * W₁.lam i i₂ y =
          W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₁ i i' y) →
      (∀ i i₂ i' i₂' y y₂, y ∈ W₂' i → y₂ ∈ W₂' i₂ →
        AtlasSame W₁.O W₁.φ (i, y) (i₂, y₂) →
        AtlasInChart W₂.O (f (i, y)) i' → AtlasInChart W₂.O (f (i₂, y₂)) i₂' →
        E₂ i₂ i₂' y₂ * W₁.lam i i₂ y =
          W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₂ i i' y) →
      (∀ i i' y, y ∈ W₁' i → AtlasInChart W₂.O (f (i, y)) i' →
        E₁ i i' y ≠ 0 ∧
        W₂.aK i' (atlasCoord W₂.φ (f (i, y)) i') *
            (transJac (fun y' => atlasCoord W₂.φ (f (i, y')) i') y).det =
          E₁ i i' y ^ 4 * W₁.aK i y) →
      (∀ i i' y, y ∈ W₂' i → AtlasInChart W₂.O (f (i, y)) i' →
        E₂ i i' y ≠ 0 ∧
        W₂.aK i' (atlasCoord W₂.φ (f (i, y)) i') *
            (transJac (fun y' => atlasCoord W₂.φ (f (i, y')) i') y).det =
          E₂ i i' y ^ 4 * W₁.aK i y) →
      IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f E₁ B →
      IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₂' f E₂ B →
      ∃ W₀ : ι₁ → Set (Fin 3 → ℂ),
        IsAtlasNbhd W₁.U W₁.O W₁.φ W₀ {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} ∧
        (∀ i, W₀ i ⊆ W₁' i) ∧
        ∀ i i₂ i' i₂' y y₂, y ∈ W₁' i → y₂ ∈ W₂' i₂ →
          AtlasIn W₁.O W₁.φ W₀ (i, y) → AtlasSame W₁.O W₁.φ (i, y) (i₂, y₂) →
          AtlasInChart W₂.O (f (i, y)) i' → AtlasInChart W₂.O (f (i₂, y₂)) i₂' →
          E₂ i₂ i₂' y₂ * W₁.lam i i₂ y =
            W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₁ i i' y) ∧
    (∀ (W₁' : ι₁ → Set (Fin 3 → ℂ)) (E : ι₁ → ι₂ → (Fin 3 → ℂ) → ℂ),
      IsAtlasNbhd W₁.U W₁.O W₁.φ W₁' {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
      (∀ i, W₁' i ⊆ V i) →
      IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f E B →
      IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f
        (fun i i' y => -E i i' y) (-B) ∧
      ¬ IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f
        (fun i i' y => -E i i' y) B) := by
  have hA₁ := hD₁.1
  have hL₁ := hD₁.2.1
  have haK₁_nz := hD₁.2.2.2.2.2.1
  have haK₁_tr := hD₁.2.2.2.2.2.2.1
  have hκ₁_tr := hD₁.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hκ₁_nz := hD₁.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hA₂ := hD₂.1
  have hL₂ := hD₂.2.1
  have hκ₂_nz := hD₂.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Helper: f(i, y) is differentiable in chart i' on an open nbhd whenever AtlasInChart holds
  have hf_chart_open : ∀ (i : ι₁) (i' : ι₂) (y₀ : Fin 3 → ℂ),
      y₀ ∈ V i → AtlasInChart W₂.O (f (i, y₀)) i' →
      (∀ᶠ y in 𝓝 y₀, AtlasInChart W₂.O (f (i, y)) i') ∧
      DifferentiableAt ℂ (fun y => atlasCoord W₂.φ (f (i, y)) i') y₀ := by
    intro i i' y₀ hyV hi'
    obtain ⟨j₀, hj₀_ev, hj₀_diff⟩ := hf.2 (i, y₀) hyV
    have hj₀ : AtlasInChart W₂.O (f (i, y₀)) j₀ := hj₀_ev.self_of_nhds
    have hInO : atlasCoord W₂.φ (f (i, y₀)) j₀ ∈ W₂.O j₀ i' := by
      have hsym := hA₂.2.2.2.2.1 (f (i, y₀)).1 j₀ hj₀
      have hback := hA₂.2.2.2.2.2.1 (f (i, y₀)).1 j₀ (f (i, y₀)).2 hj₀
      exact (hA₂.2.2.2.2.2.2.1 j₀ (f (i, y₀)).1 i' _ hsym (by rw [hback]; exact hi')).1
    have hEvO : ∀ᶠ y in 𝓝 y₀, atlasCoord W₂.φ (f (i, y)) j₀ ∈ W₂.O j₀ i' :=
      hj₀_diff.continuousAt.eventually ((hA₂.2.1 j₀ i').1.mem_nhds hInO)
    have hEvIn : ∀ᶠ y in 𝓝 y₀, AtlasInChart W₂.O (f (i, y)) i' ∧
        atlasCoord W₂.φ (f (i, y)) i' = W₂.φ j₀ i' (atlasCoord W₂.φ (f (i, y)) j₀) := by
      filter_upwards [hj₀_ev, hEvO] with y hyj hyO
      have hc := hA₂.2.2.2.2.2.2.1 (f (i, y)).1 j₀ i' (f (i, y)).2 hyj hyO
      exact ⟨hc.1, hc.2.symm⟩
    refine ⟨hEvIn.mono fun _ h => h.1, ?_⟩
    have hDiffφ : DifferentiableAt ℂ (W₂.φ j₀ i') (atlasCoord W₂.φ (f (i, y₀)) j₀) :=
      (hA₂.2.2.2.1 j₀ i').differentiableAt ((hA₂.2.1 j₀ i').1.mem_nhds hInO)
    exact (hDiffφ.comp y₀ hj₀_diff).congr_of_eventuallyEq (hEvIn.mono fun _ h => h.2)
  refine ⟨?_, ?_⟩
  · intro W₁' W₂' E₁ E₂ hW₁' hW₂' hSub₁ hSub₂ hDiff₁ hDiff₂ hTr₁ hTr₂ haK₁ haK₂ hCal₁ hCal₂
    let W₀ : ι₁ → Set (Fin 3 → ℂ) := fun i =>
      {y ∈ W₁' i | ∃ (i₂ : ι₁) (i' : ι₂),
        y ∈ W₁.O i i₂ ∧ W₁.φ i i₂ y ∈ W₂' i₂ ∧
        AtlasInChart W₂.O (f (i, y)) i' ∧
        E₂ i₂ i' (W₁.φ i i₂ y) * W₁.lam i i₂ y = E₁ i i' y}
    have hW₀_sub : ∀ i, W₀ i ⊆ W₁' i := fun _ _ hy => hy.1
    -- Show W₀ i is open
    have hW₀_open : ∀ i, IsOpen (W₀ i) := by
      intro i
      rw [isOpen_iff_mem_nhds]
      rintro y₀ ⟨hy₀W₁, i₂, i', hy₀O, hφy₀W₂, hi'₀, hEq₀⟩
      have hEv₁ : ∀ᶠ y in 𝓝 y₀, y ∈ W₁' i := (hW₁'.1 i).1.mem_nhds hy₀W₁
      have hEvO : ∀ᶠ y in 𝓝 y₀, y ∈ W₁.O i i₂ := (hA₁.2.1 i i₂).1.mem_nhds hy₀O
      have hφ_diff : DifferentiableAt ℂ (W₁.φ i i₂) y₀ :=
        (hA₁.2.2.2.1 i i₂).differentiableAt ((hA₁.2.1 i i₂).1.mem_nhds hy₀O)
      have hEv₂ : ∀ᶠ y in 𝓝 y₀, W₁.φ i i₂ y ∈ W₂' i₂ :=
        hφ_diff.continuousAt.eventually ((hW₂'.1 i₂).1.mem_nhds hφy₀W₂)
      obtain ⟨hEvIn, _⟩ := hf_chart_open i i' y₀ (hSub₁ i hy₀W₁) hi'₀
      have hSame₀ : AtlasSame W₁.O W₁.φ (i, y₀) (i₂, W₁.φ i i₂ y₀) := ⟨hy₀O, rfl⟩
      have hSame_f₀ : AtlasSame W₂.O W₂.φ (f (i, y₀)) (f (i₂, W₁.φ i i₂ y₀)) :=
        hf.1 (i, y₀) (i₂, W₁.φ i i₂ y₀) (hSub₁ i hy₀W₁) (hSub₂ i₂ hφy₀W₂) hSame₀
      have hi'₂₀ : AtlasInChart W₂.O (f (i₂, W₁.φ i i₂ y₀)) i' :=
        (oa_holoAtlas_same_inChart hA₂ (oa_holoAtlas_same_symm hA₂ hSame_f₀) hi'₀).1
      obtain ⟨hEvIn₂, _⟩ := hf_chart_open i₂ i' (W₁.φ i i₂ y₀) (hSub₂ i₂ hφy₀W₂) hi'₂₀
      -- Continuity of ratio q(y) = (E₂ i₂ i' (φ₁ i i₂ y) * lam₁ i i₂ y) / E₁ i i' y at y₀
      have hE₁_diff : DifferentiableAt ℂ (E₁ i i') y₀ := by
        apply (hDiff₁ i i').differentiableAt
        filter_upwards [hEv₁, hEvIn] with y hy1 hy2
        exact ⟨hy1, hy2⟩
      have hE₂_diff : DifferentiableAt ℂ (E₂ i₂ i') (W₁.φ i i₂ y₀) := by
        apply (hDiff₂ i₂ i').differentiableAt
        filter_upwards [(hW₂'.1 i₂).1.mem_nhds hφy₀W₂, hEvIn₂] with z hz1 hz2
        exact ⟨hz1, hz2⟩
      have hlam_diff : DifferentiableAt ℂ (W₁.lam i i₂) y₀ :=
        (hL₁.1 i i₂).differentiableAt ((hA₁.2.1 i i₂).1.mem_nhds hy₀O)
      let q : (Fin 3 → ℂ) → ℂ := fun y => (E₂ i₂ i' (W₁.φ i i₂ y) * W₁.lam i i₂ y) / E₁ i i' y
      have hE₁_nz₀ : E₁ i i' y₀ ≠ 0 := (haK₁ i i' y₀ hy₀W₁ hi'₀).1
      have hq_cont : ContinuousAt q y₀ :=
        ((hE₂_diff.comp y₀ hφ_diff).mul hlam_diff).continuousAt.div hE₁_diff.continuousAt hE₁_nz₀
      have hq₀ : q y₀ = 1 := div_eq_one_iff_eq hE₁_nz₀ |>.mpr hEq₀
      have hEvNear : ∀ᶠ y in 𝓝 y₀, ‖q y - 1‖ < 1 := by
        have hOpen : {z : ℂ | ‖z - 1‖ < 1} ∈ 𝓝 (1 : ℂ) := by
          simpa only [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (1 : ℂ) one_pos
        exact hq_cont.eventually (by rw [hq₀]; exact hOpen)
      -- Eventually g₁(y) = g₂(φ₁ i i₂ y) and both are differentiable, so (q y)^4 = 1
      have hEvSame_g : ∀ᶠ y in 𝓝 y₀,
          y ∈ W₁' i ∧ y ∈ W₁.O i i₂ ∧ W₁.φ i i₂ y ∈ W₂' i₂ ∧
          AtlasInChart W₂.O (f (i, y)) i' ∧
          AtlasInChart W₂.O (f (i₂, W₁.φ i i₂ y)) i' ∧
          atlasCoord W₂.φ (f (i, y)) i' = atlasCoord W₂.φ (f (i₂, W₁.φ i i₂ y)) i' := by
        filter_upwards [hEv₁, hEvO, hEv₂, hEvIn] with y hy1 hyO hy2 hyIn
        have hSf := hf.1 (i, y) (i₂, W₁.φ i i₂ y) (hSub₁ i hy1) (hSub₂ i₂ hy2) ⟨hyO, rfl⟩
        have hIn2 := oa_holoAtlas_same_inChart hA₂ (oa_holoAtlas_same_symm hA₂ hSf) hyIn
        exact ⟨hy1, hyO, hy2, hyIn, hIn2.1, hIn2.2.symm⟩
      filter_upwards [hEvSame_g, hEvSame_g.eventually_nhds, hEvNear] with y hy hy_nhds hnear
      obtain ⟨hy1, hyO, hy2, hyIn, hyIn2, hgEq⟩ := hy
      have hφ_dy : DifferentiableAt ℂ (W₁.φ i i₂) y :=
        (hA₁.2.2.2.1 i i₂).differentiableAt ((hA₁.2.1 i i₂).1.mem_nhds hyO)
      have hg₂_dy : DifferentiableAt ℂ (fun z => atlasCoord W₂.φ (f (i₂, z)) i') (W₁.φ i i₂ y) :=
        (hf_chart_open i₂ i' (W₁.φ i i₂ y) (hSub₂ i₂ hy2) hyIn2).2
      have hComp_fderiv : fderiv ℂ (fun y' => atlasCoord W₂.φ (f (i, y')) i') y =
          (fderiv ℂ (fun z => atlasCoord W₂.φ (f (i₂, z)) i') (W₁.φ i i₂ y)).comp
            (fderiv ℂ (W₁.φ i i₂) y) := by
        have hEqEv : (fun y' => atlasCoord W₂.φ (f (i, y')) i') =ᶠ[𝓝 y]
            (fun y' => atlasCoord W₂.φ (f (i₂, W₁.φ i i₂ y')) i') :=
          hy_nhds.mono fun z hz => hz.2.2.2.2.2
        rw [Filter.EventuallyEq.fderiv_eq hEqEv]
        exact (hg₂_dy.hasFDerivAt.comp y hφ_dy.hasFDerivAt).fderiv
      have hDet : (transJac (fun y' => atlasCoord W₂.φ (f (i, y')) i') y).det =
          (transJac (fun z => atlasCoord W₂.φ (f (i₂, z)) i') (W₁.φ i i₂ y)).det *
            (transJac (W₁.φ i i₂) y).det := by
        unfold transJac
        rw [hComp_fderiv]
        have hM := LinearMap.toMatrix'_comp
          (fderiv ℂ (fun z => atlasCoord W₂.φ (f (i₂, z)) i') (W₁.φ i i₂ y)).toLinearMap
          (fderiv ℂ (W₁.φ i i₂) y).toLinearMap
        change (LinearMap.toMatrix'
          ((fderiv ℂ (fun z => atlasCoord W₂.φ (f (i₂, z)) i') (W₁.φ i i₂ y)).toLinearMap.comp
            (fderiv ℂ (W₁.φ i i₂) y).toLinearMap)).det = _
        rw [hM, Matrix.det_mul]
      have hK1 := (haK₁ i i' y hy1 hyIn).2
      have hK2 := (haK₂ i₂ i' (W₁.φ i i₂ y) hy2 hyIn2).2
      have hKtr := haK₁_tr i i₂ y hyO
      have hPowEq : (E₂ i₂ i' (W₁.φ i i₂ y) * W₁.lam i i₂ y) ^ 4 * W₁.aK i y =
          E₁ i i' y ^ 4 * W₁.aK i y := by
        calc (E₂ i₂ i' (W₁.φ i i₂ y) * W₁.lam i i₂ y) ^ 4 * W₁.aK i y
            = E₂ i₂ i' (W₁.φ i i₂ y) ^ 4 * (W₁.lam i i₂ y ^ 4 * W₁.aK i y) := by ring
          _ = E₂ i₂ i' (W₁.φ i i₂ y) ^ 4 *
                (W₁.aK i₂ (W₁.φ i i₂ y) * (transJac (W₁.φ i i₂) y).det) := by rw [← hKtr]
          _ = (E₂ i₂ i' (W₁.φ i i₂ y) ^ 4 * W₁.aK i₂ (W₁.φ i i₂ y)) *
                (transJac (W₁.φ i i₂) y).det := by ring
          _ = (W₂.aK i' (atlasCoord W₂.φ (f (i₂, W₁.φ i i₂ y)) i') *
                (transJac (fun z => atlasCoord W₂.φ (f (i₂, z)) i') (W₁.φ i i₂ y)).det) *
                (transJac (W₁.φ i i₂) y).det := by rw [← hK2]
          _ = W₂.aK i' (atlasCoord W₂.φ (f (i, y)) i') *
                (transJac (fun y' => atlasCoord W₂.φ (f (i, y')) i') y).det := by
                rw [← hgEq, hDet, mul_assoc]
          _ = E₁ i i' y ^ 4 * W₁.aK i y := hK1
      have haK_y_nz : W₁.aK i y ≠ 0 := (haK₁_nz i).2 y ((hW₁'.1 i).2 hy1)
      have hE₁_y_nz : E₁ i i' y ≠ 0 := (haK₁ i i' y hy1 hyIn).1
      have hq4 : q y ^ 4 = 1 := by
        dsimp only [q]
        rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 4 hE₁_y_nz)]
        exact mul_right_cancel₀ haK_y_nz hPowEq
      have hq1 : q y = 1 := oa_fourth_root_eq_one hq4 hnear
      have hEqy : E₂ i₂ i' (W₁.φ i i₂ y) * W₁.lam i i₂ y = E₁ i i' y :=
        (div_eq_one_iff_eq hE₁_y_nz).mp hq1
      exact ⟨hy1, i₂, i', hyO, hy2, hyIn, hEqy⟩
    -- Show W₀ covers ℓ₁ 0
    have hW₀_nbhd : IsAtlasNbhd W₁.U W₁.O W₁.φ W₀ {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} := by
      refine ⟨fun i => ⟨hW₀_open i, (hW₀_sub i).trans (hW₁'.1 i).2⟩, ?_⟩
      rintro p ⟨a, ζ, rfl⟩
      obtain ⟨⟨i₁, y₁⟩, hS₁, hy₁⟩ := hW₁'.2 (W₁.ℓ 0 a ζ) ⟨a, ζ, rfl⟩
      obtain ⟨⟨i₂, y₂⟩, hS₂, hy₂⟩ := hW₂'.2 (W₁.ℓ 0 a ζ) ⟨a, ζ, rfl⟩
      have hS₁₂ : AtlasSame W₁.O W₁.φ (i₁, y₁) (i₂, y₂) :=
        oa_holoAtlas_same_trans hA₁ (oa_holoAtlas_same_symm hA₁ hS₁) hS₂
      obtain ⟨b, hμ⟩ := oa_part4a_algebra.2.2.2.2.2 B hBdet a ζ
      set w := spinMobiusChartCoord B a b ζ
      obtain ⟨p₀, hp₀_s, hp₀_V, hfp₀⟩ := hfLine a b ζ hμ
      have hS₁p₀ : AtlasSame W₁.O W₁.φ (i₁, y₁) p₀ :=
        oa_holoAtlas_same_trans hA₁ (oa_holoAtlas_same_symm hA₁ hS₁) hp₀_s
      have hSf₁ : AtlasSame W₂.O W₂.φ (f (i₁, y₁)) (W₂.ℓ 0 b w) :=
        oa_holoAtlas_same_trans hA₂ (hf.1 (i₁, y₁) p₀ (hSub₁ i₁ hy₁) hp₀_V hS₁p₀) hfp₀
      have hSf₂ : AtlasSame W₂.O W₂.φ (f (i₂, y₂)) (W₂.ℓ 0 b w) :=
        oa_holoAtlas_same_trans hA₂
          (hf.1 (i₂, y₂) (i₁, y₁) (hSub₂ i₂ hy₂) (hSub₁ i₁ hy₁)
            (oa_holoAtlas_same_symm hA₁ hS₁₂)) hSf₁
      obtain ⟨hi'₂, _, _⟩ := oa_holoAtlas_ell0_in_own_chart hD₂ b w
      set i' := (W₂.ℓ 0 b w).1
      have hi'_f₁ : AtlasInChart W₂.O (f (i₁, y₁)) i' :=
        (oa_holoAtlas_same_inChart hA₂ hSf₁ hi'₂).1
      have hi'_f₂ : AtlasInChart W₂.O (f (i₂, y₂)) i' :=
        (oa_holoAtlas_same_inChart hA₂ hSf₂ hi'₂).1
      have hC₁ := hCal₁ a b ζ i₁ i' hμ hS₁.1 (by change W₁.φ _ i₁ _ ∈ W₁' i₁; rw [hS₁.2]; exact hy₁)
        (by change AtlasInChart W₂.O (f (i₁, W₁.φ _ i₁ _)) i'; rw [hS₁.2]; exact hi'_f₁) hi'₂
      have hC₂ := hCal₂ a b ζ i₂ i' hμ hS₂.1 (by change W₁.φ _ i₂ _ ∈ W₂' i₂; rw [hS₂.2]; exact hy₂)
        (by change AtlasInChart W₂.O (f (i₂, W₁.φ _ i₂ _)) i'; rw [hS₂.2]; exact hi'_f₂) hi'₂
      change E₁ i₁ i' (W₁.φ _ i₁ _) * W₂.κ b w i' = ordinaryDegOneMap B a b ζ (W₁.κ a ζ i₁) at hC₁
      change E₂ i₂ i' (W₁.φ _ i₂ _) * W₂.κ b w i' = ordinaryDegOneMap B a b ζ (W₁.κ a ζ i₂) at hC₂
      rw [hS₁.2] at hC₁
      rw [hS₂.2] at hC₂
      have hκTr := hκ₁_tr a ζ i₁ i₂ hS₁.1 hS₂.1
      change W₁.κ a ζ i₂ = (W₁.lam i₁ i₂ (W₁.φ _ i₁ _))⁻¹ * W₁.κ a ζ i₁ at hκTr
      rw [hS₁.2] at hκTr
      have hlam_nz : W₁.lam i₁ i₂ y₁ ≠ 0 := oa_lam_ne_zero hA₁ hL₁ hS₁₂.1
      have hMul : E₂ i₂ i' y₂ * W₁.lam i₁ i₂ y₁ * W₂.κ b w i' = E₁ i₁ i' y₁ * W₂.κ b w i' := by
        calc E₂ i₂ i' y₂ * W₁.lam i₁ i₂ y₁ * W₂.κ b w i'
            = W₁.lam i₁ i₂ y₁ * (E₂ i₂ i' y₂ * W₂.κ b w i') := by ring
          _ = W₁.lam i₁ i₂ y₁ * ordinaryDegOneMap B a b ζ (W₁.κ a ζ i₂) := by rw [hC₂]
          _ = W₁.lam i₁ i₂ y₁ * ((spinMobiusChartMult B a b ζ)⁻¹ *
                ((W₁.lam i₁ i₂ y₁)⁻¹ * W₁.κ a ζ i₁)) := by rw [hκTr]; rfl
          _ = (spinMobiusChartMult B a b ζ)⁻¹ * W₁.κ a ζ i₁ := by
                field_simp [hlam_nz]
          _ = E₁ i₁ i' y₁ * W₂.κ b w i' := hC₁.symm
      have hEq : E₂ i₂ i' y₂ * W₁.lam i₁ i₂ y₁ = E₁ i₁ i' y₁ :=
        mul_right_cancel₀ (hκ₂_nz b w i' hi'₂) hMul
      exact ⟨(i₁, y₁), hS₁, hy₁, i₂, i', hS₁₂.1, by rw [hS₁₂.2]; exact hy₂, hi'_f₁,
        by rw [hS₁₂.2]; exact hEq⟩
    -- Prove global transition agreement on W₀
    refine ⟨W₀, hW₀_nbhd, hW₀_sub, ?_⟩
    intro i i₂ i' i₂' y y₂ hy₁ hy₂ hInW₀ hSame hi' hi₂'
    obtain ⟨⟨j, z⟩, hS_iz, hzW₁, j₂, j', hzO, hφzW₂, hfj', hEq_j⟩ := hInW₀
    have hS_zj₂ : AtlasSame W₁.O W₁.φ (j, z) (j₂, W₁.φ j j₂ z) := ⟨hzO, rfl⟩
    have hS_j₂i₂ : AtlasSame W₁.O W₁.φ (j₂, W₁.φ j j₂ z) (i₂, y₂) :=
      oa_holoAtlas_same_trans hA₁ (oa_holoAtlas_same_symm hA₁ hS_zj₂)
        (oa_holoAtlas_same_trans hA₁ (oa_holoAtlas_same_symm hA₁ hS_iz) hSame)
    have hSf_iz : AtlasSame W₂.O W₂.φ (f (i, y)) (f (j, z)) :=
      hf.1 (i, y) (j, z) (hSub₁ i hy₁) (hSub₁ j hzW₁) hS_iz
    have hSf_zj₂ : AtlasSame W₂.O W₂.φ (f (j, z)) (f (j₂, W₁.φ j j₂ z)) :=
      hf.1 (j, z) (j₂, W₁.φ j j₂ z) (hSub₁ j hzW₁) (hSub₂ j₂ hφzW₂) hS_zj₂
    have hfj'_2 : AtlasInChart W₂.O (f (j₂, W₁.φ j j₂ z)) j' :=
      (oa_holoAtlas_same_inChart hA₂ (oa_holoAtlas_same_symm hA₂ hSf_zj₂) hfj').1
    have hCoord_f_j : atlasCoord W₂.φ (f (j₂, W₁.φ j j₂ z)) j' = atlasCoord W₂.φ (f (j, z)) j' :=
      (oa_holoAtlas_same_inChart hA₂ (oa_holoAtlas_same_symm hA₂ hSf_zj₂) hfj').2
    have hT₁ := hTr₁ i j i' j' y z hy₁ hzW₁ hS_iz hi' hfj'
    have hT₂ := hTr₂ j₂ i₂ j' i₂' (W₁.φ j j₂ z) y₂ hφzW₂ hy₂ hS_j₂i₂ hfj'_2 hi₂'
    rw [hCoord_f_j] at hT₂
    -- Relate W₁.lam along i -> j -> j₂ -> i₂ and W₂.lam along i' -> j' -> i₂'
    have hS_ji₂ : AtlasSame W₁.O W₁.φ (j, z) (i₂, y₂) :=
      oa_holoAtlas_same_trans hA₁ (oa_holoAtlas_same_symm hA₁ hS_iz) hSame
    have hLam1_a : W₁.lam j₂ i₂ (W₁.φ j j₂ z) * W₁.lam j j₂ z = W₁.lam j i₂ z :=
      hL₁.2.2 j j₂ i₂ z hzO hS_j₂i₂.1
    have hLam1_b : W₁.lam j i₂ z * W₁.lam i j y = W₁.lam i i₂ y := by
      have hc := hL₁.2.2 i j i₂ y hS_iz.1 (by rw [hS_iz.2]; exact hS_ji₂.1)
      rwa [hS_iz.2] at hc
    have hCoord_f_ij' : atlasCoord W₂.φ (f (i, y)) j' = atlasCoord W₂.φ (f (j, z)) j' :=
      (oa_holoAtlas_same_inChart hA₂ hSf_iz hfj').2
    have hLam2 : W₂.lam j' i₂' (atlasCoord W₂.φ (f (j, z)) j') *
        W₂.lam i' j' (atlasCoord W₂.φ (f (i, y)) i') =
        W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') := by
      have hi'j' : atlasCoord W₂.φ (f (i, y)) i' ∈ W₂.O i' j' := by
        have hsym := hA₂.2.2.2.2.1 (f (i, y)).1 i' hi'
        have hback := hA₂.2.2.2.2.2.1 (f (i, y)).1 i' (f (i, y)).2 hi'
        have hfi_j' := (oa_holoAtlas_same_inChart hA₂ hSf_iz hfj').1
        exact (hA₂.2.2.2.2.2.2.1 i' (f (i, y)).1 j' _ hsym (by rw [hback]; exact hfi_j')).1
      have hφ_i'j' : W₂.φ i' j' (atlasCoord W₂.φ (f (i, y)) i') =
          atlasCoord W₂.φ (f (j, z)) j' := by
        have hsym := hA₂.2.2.2.2.1 (f (i, y)).1 i' hi'
        have hback := hA₂.2.2.2.2.2.1 (f (i, y)).1 i' (f (i, y)).2 hi'
        have hfi_j' := (oa_holoAtlas_same_inChart hA₂ hSf_iz hfj').1
        have hc := (hA₂.2.2.2.2.2.2.1 i' (f (i, y)).1 j' _ hsym (by rw [hback]; exact hfi_j')).2
        change W₂.φ i' j' (W₂.φ (f (i, y)).1 i' (f (i, y)).2) = _
        rw [← hc, hback]
        exact hCoord_f_ij'
      have hj'i₂' : atlasCoord W₂.φ (f (j, z)) j' ∈ W₂.O j' i₂' := by
        have hSf_ji₂ : AtlasSame W₂.O W₂.φ (f (j, z)) (f (i₂, y₂)) :=
          hf.1 (j, z) (i₂, y₂) (hSub₁ j hzW₁) (hSub₂ i₂ hy₂) hS_ji₂
        have hfj_i₂' := (oa_holoAtlas_same_inChart hA₂ hSf_ji₂ hi₂').1
        have hsym := hA₂.2.2.2.2.1 (f (j, z)).1 j' hfj'
        have hback := hA₂.2.2.2.2.2.1 (f (j, z)).1 j' (f (j, z)).2 hfj'
        exact (hA₂.2.2.2.2.2.2.1 j' (f (j, z)).1 i₂' _ hsym (by rw [hback]; exact hfj_i₂')).1
      have hc := hL₂.2.2 i' j' i₂' (atlasCoord W₂.φ (f (i, y)) i') hi'j'
        (by rw [hφ_i'j']; exact hj'i₂')
      rwa [hφ_i'j'] at hc
    calc E₂ i₂ i₂' y₂ * W₁.lam i i₂ y
        = E₂ i₂ i₂' y₂ * (W₁.lam j₂ i₂ (W₁.φ j j₂ z) * W₁.lam j j₂ z * W₁.lam i j y) := by
            rw [hLam1_a, hLam1_b]
      _ = (E₂ i₂ i₂' y₂ * W₁.lam j₂ i₂ (W₁.φ j j₂ z)) * W₁.lam j j₂ z * W₁.lam i j y := by ring
      _ = (W₂.lam j' i₂' (atlasCoord W₂.φ (f (j, z)) j') * E₂ j₂ j' (W₁.φ j j₂ z)) *
            W₁.lam j j₂ z * W₁.lam i j y := by rw [hT₂]
      _ = W₂.lam j' i₂' (atlasCoord W₂.φ (f (j, z)) j') *
            (E₂ j₂ j' (W₁.φ j j₂ z) * W₁.lam j j₂ z) * W₁.lam i j y := by ring
      _ = W₂.lam j' i₂' (atlasCoord W₂.φ (f (j, z)) j') * (E₁ j j' z * W₁.lam i j y) := by
            rw [hEq_j, mul_assoc]
      _ = W₂.lam j' i₂' (atlasCoord W₂.φ (f (j, z)) j') *
            (W₂.lam i' j' (atlasCoord W₂.φ (f (i, y)) i') * E₁ i i' y) := by rw [hT₁]
      _ = (W₂.lam j' i₂' (atlasCoord W₂.φ (f (j, z)) j') *
            W₂.lam i' j' (atlasCoord W₂.φ (f (i, y)) i')) * E₁ i i' y := by ring
      _ = W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₁ i i' y := by rw [hLam2]
  · -- Opposite sign B ↦ -B flips E ↦ -E and is strictly separated from B
    intro W₁' E hW₁' hSub₁ hCal
    refine ⟨?_, ?_⟩
    · intro a b ζ i i' hμ hi hV hi' hi'2
      have hNeg := oa_part4a_algebra.2.2.2.1 B a b ζ (W₁.κ a ζ i)
      have hμ' : spinMobiusChartMult B a b ζ ≠ 0 := by
        intro h0; exact hμ (by rw [hNeg.1, h0, neg_zero])
      rw [hNeg.2.1, hNeg.2.2]
      rw [hNeg.2.1] at hi'2
      have hEq := hCal a b ζ i i' hμ' hi hV hi' hi'2
      simp only [neg_mul, hEq]
    · intro hBad
      obtain ⟨b, hμ⟩ := oa_part4a_algebra.2.2.2.2.2 B hBdet false 0
      set w := spinMobiusChartCoord B false b 0
      obtain ⟨⟨i, y⟩, hS, hy⟩ := hW₁'.2 (W₁.ℓ 0 false 0) ⟨false, 0, rfl⟩
      obtain ⟨p₀, hp₀_s, hp₀_V, hfp₀⟩ := hfLine false b 0 hμ
      have hSp₀ : AtlasSame W₁.O W₁.φ (i, y) p₀ :=
        oa_holoAtlas_same_trans hA₁ (oa_holoAtlas_same_symm hA₁ hS) hp₀_s
      have hSf : AtlasSame W₂.O W₂.φ (f (i, y)) (W₂.ℓ 0 b w) :=
        oa_holoAtlas_same_trans hA₂ (hf.1 (i, y) p₀ (hSub₁ i hy) hp₀_V hSp₀) hfp₀
      obtain ⟨hi'₂, _, _⟩ := oa_holoAtlas_ell0_in_own_chart hD₂ b w
      set i' := (W₂.ℓ 0 b w).1
      have hi'_f : AtlasInChart W₂.O (f (i, y)) i' :=
        (oa_holoAtlas_same_inChart hA₂ hSf hi'₂).1
      have hEq1 := hCal false b 0 i i' hμ hS.1
        (by change W₁.φ _ i _ ∈ W₁' i; rw [hS.2]; exact hy)
        (by change AtlasInChart W₂.O (f (i, W₁.φ _ i _)) i'; rw [hS.2]; exact hi'_f) hi'₂
      have hEq2 := hBad false b 0 i i' hμ hS.1
        (by change W₁.φ _ i _ ∈ W₁' i; rw [hS.2]; exact hy)
        (by change AtlasInChart W₂.O (f (i, W₁.φ _ i _)) i'; rw [hS.2]; exact hi'_f) hi'₂
      have hTwo : (2 : ℂ) * ordinaryDegOneMap B false b 0 (W₁.κ false 0 i) = 0 := by
        linear_combination -hEq1 - hEq2
      have hNZ : ordinaryDegOneMap B false b 0 (W₁.κ false 0 i) ≠ 0 :=
        mul_ne_zero (inv_ne_zero hμ) (hκ₁_nz false 0 i hS.1)
      exact mul_ne_zero two_ne_zero hNZ hTwo

/-! ### Main Theorem Assembly -/

theorem S_8_3_ordinary_physical_arrows_v1_v1
    (hMetLvl : T_2_4_metric_level)
    (hResCorr : T_3_1_residue_correspondence)
    (hFlatRec : T_3_1_residue_flat_contour_records)
    (hReg : T_7_3_ordinary_registration)
    (hCounit : T_7_4_ordinary_counits_and_cross_inverses)
    (hSpinTr : T_8_3_spin_transport_and_lift_v1)
    (hReadout : T_8_3_record_flow_readout_v1)
    (hPhysHom : T_8_3_physical_isometry_hom_v1)
    (hGrp : T_8_3_physical_arrow_groupoid_v1)
    (hGenHom : T_8_3_general_germ_physical_hom_v1)
    (hRayHom : T_8_3_ray_affine_physical_hom_v1) :
    T_8_3_ordinary_physical_arrows_v1 := by
  have hP1 := oa_part1 hMetLvl hResCorr hFlatRec hReg hCounit hReadout hPhysHom hGenHom
  refine ⟨hP1, ⟨oa_part2_general_equiv hRayHom, oa_part2_single_P hCounit hRayHom, ?_⟩,
    oa_part3 hMetLvl hResCorr hFlatRec hReg hCounit hSpinTr hReadout hPhysHom hGrp hGenHom,
    ⟨oa_part4a_algebra, oa_part4b_central_auto, oa_part4c_sign_uniqueness⟩⟩
  refine ⟨hGrp.2.2.2.2.2.2.1, ?_⟩
  intro Λ ι W hW
  have h0 := hReadout.2.2.2.1 Λ (ordinaryRecordPair Λ W)
  have hId := hP1.2.2.2.2.2 Λ ι ι W W hW hW 0 1 h0.1
  have hCen := hP1.2.2.2.2.2 Λ ι ι W W hW hW 0 FullSpinGroup.central h0.2
  exact ⟨h0.1, h0.2, hId.2.2.2.1, hId.2.2.1, hCen.2.2.2.1, hCen.2.2.1⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
