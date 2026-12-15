module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_chosen_straightening_generator_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

private theorem h4c2_opModEqOn_trans {W : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (hab : opModEqOn W a b) (hbc : opModEqOn W b c) : opModEqOn W a c :=
  fun d p hp => (hab d p hp).trans (hbc d p hp)

private lemma h4c2_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hV, hVc, ?_, ?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩
  · intro K hKc hKV
    exact hP.2.2.2.2 K hKc (hKV.trans hsub)


private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private lemma h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private lemma h4c2_h3ToOpPt_symm_apply (pt : (ℂ × ℂ) × ℂ) :
    h4c2_h3ToOpPt.symm pt = (![pt.1.1, pt.1.2], pt.2) := by
  change (![pt.1.1, pt.1.2], pt.2) = _; rfl

private lemma h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]


private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have h1 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have h2 : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} :=
    hVo.preimage (continuous_pi fun j => by
      fin_cases j
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have h3 : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    isOpen_Iio.preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have h4 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have h5 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh} :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage
      h1 isOpen_Iio
  have hEq : h3Tube V rZ rTh = ({q | q.2 0 ≠ 0} ∩ {q | h3BaseQ q ∈ V}) ∩
      ({q | ‖q.1 0‖ < rZ} ∩ ({q | q.2 0 ≠ 0 ∧ ‖q.2 1 / q.2 0‖ < rTh} ∩
        {q | q.2 0 ≠ 0 ∧ ‖q.2 2 / q.2 0‖ < rTh})) := by
    ext q; simp [h3Tube]; tauto
  rw [hEq]; exact (h1.inter h2).inter (h3.inter (h4.inter h5))

private lemma h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private lemma h4c2_h3Act_eq_g1Act : h3Act = g1Act := by
  have h1 : h3SymTaylorCoeff = g1SymTaylorCoeff := rfl
  have h2 : h3WeylZ = g1WeylZ := rfl
  have h3 : h3ModIterQ = g1ModIterQ := rfl
  have h4 : h3ModPiece = g1ModPiece := rfl
  funext m P f r q t
  simp only [h3Act, g1Act, h1, h2, h3, h4]

private lemma h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
    (hWo : IsOpen W)
    (hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) :
    opModIsAnalytic 0 W opModGen0 := by
  refine ⟨fun d hd _ _ => by simp [opModGen0, ne_of_gt hd],
    by rw [h4c2_opModToH3Set_eq]; exact hWo.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => (hWc _ hqt).2 c hc,
    fun qt hqt => (hWc _ hqt).1,
    fun r => ?_, fun K _ _ => ⟨1, 1, by norm_num, by norm_num, fun r qt _ => ?_⟩⟩
  · refine ⟨?_, fun qt _ c hc => ?_⟩
    · by_cases hr : r = 0
      · subst hr
        have hEq : h3ModPiece (opModToH3Form 0 opModGen0) 0 = fun _ => (1 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0]
        rw [hEq]; exact fun _ _ => analyticAt_const
      · have hEq : h3ModPiece (opModToH3Form 0 opModGen0) r = fun _ => (0 : ℂ) := by
          funext qt; simp [h3ModPiece, opModToH3Form, opModGen0, hr]
        rw [hEq]; exact fun _ _ => analyticAt_const
    · by_cases hr : r = 0
      · subst hr; simp [h3ModPiece, opModToH3Form, opModGen0]
      · simp [h3ModPiece, opModToH3Form, opModGen0, hr]
  · by_cases hr : r = 0
    · subst hr; simp [opModToH3Form, opModGen0]
    · simp only [opModToH3Form, opModGen0, zero_sub, neg_eq_zero, Nat.cast_eq_zero, hr,
        ↓reduceIte, norm_zero, one_mul, one_pow]
      positivity

private lemma h4c2_opModIsAnalytic_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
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


private theorem chosen_mod_sym_congr (hG1 : T_g_1_local_model_v1)
    {V : Set H3ModQ} {rz rθ : ℝ} (hV : IsOpen V) (hz : 0 < rz) (hθ : 0 < rθ)
    {m d : ℤ} {P Q : F1ZSym} {v w : OpModSec}
    (hPQ : f1ZEqOn (h3Tube V rz rθ) P Q) (hvw : opModEqOn (h1SymbolCone V) v w) :
    opModEqOn (h1SymbolCone V) (opStdModAct m d P v) (opStdModAct m d Q w) := by
  have hForm : g1ModEqOn (g1ConeDom V) (opModToH3Form d v) (opModToH3Form d w) := by
    intro r qt hqt
    have he : (![qt.1 0, qt.1 1] : H3ModQ) = qt.1 := funext fun j => by fin_cases j <;> rfl
    exact hvw (d - r) ((qt.1 0, qt.1 1), qt.2) ⟨by rw [he]; exact hqt.1, hqt.2⟩
  have hG := (hG1.2.2.2.1 V rz rθ hV hz hθ).2.1 m P Q _ _ hPQ hForm
  intro k pt hpt
  by_cases hk : k ≤ m + d
  · simp only [opStdModAct, opModOfH3Form, h4c2_h3Act_eq_g1Act, ite_eq_left hk]
    exact hG (m + d - k).toNat (![pt.1.1, pt.1.2], pt.2) hpt
  · simp [opStdModAct, opModOfH3Form, hk]

private theorem chosen_mod_Dq (hG1 : T_g_1_local_model_v1)
    {V : Set H3ModQ} (hV : IsOpen V) (i : Fin 2) :
    opModEqOn (h1SymbolCone V) (opStdModAct 1 0 (g1OpDq i) opModGen0) (fun _ _ _ => 0) := by
  have hA := (hG1.1.2.1 V hV).2.2.1 i
  have hGen : opModToH3Form 0 opModGen0 = g1ModGen := by
    funext r q t
    simp [opModToH3Form, opModGen0, g1ModGen]
  intro k pt hpt
  by_cases hk : k ≤ (1 : ℤ)
  · simp only [opStdModAct, add_zero, opModOfH3Form, h4c2_h3Act_eq_g1Act, hGen, ite_eq_left hk]
    exact hA (1 - k).toNat (![pt.1.1, pt.1.2], pt.2) hpt
  · simp [opStdModAct, opModOfH3Form, hk]

private theorem chosen_mod_zero_smul (v : OpModSec) : opModSmul 0 v = fun _ _ _ => 0 := by
  funext d q t
  simp [opModSmul]

theorem S_h_1_chosen_straightening_generator_v1_v1
    (hG1 : T_g_1_local_model_v1) : T_h_1_chosen_straightening_generator_v1 := by
  intro ι O x i q0 Vs Vt rs rθs rt rθt phiS phiT stS stT isoS isoSInv isoT isoTInv
    hStd hS hT S s V U rs' rθs' rt' rθt' hVo hVs hVt hUo hUc hUs hrs' hrs'_le hrθs' hrθs'_le
    hrt' hrt'_le hrθt' hrθt'_le hMapsS hMapsT W hLift e g
  obtain ⟨hVso, _, _, _, _, hDomS, _, _, _, _, _, _, hSmod⟩ := hS
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hTopT, hTmod⟩ := hT
  have heqW : W = {pt ∈ O.modDom x i | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V} := by
    ext pt
    constructor
    · intro hp
      exact ⟨hDomS _ (hVs hp.1) pt.2 hp.2, hp.1⟩
    · rintro ⟨hp, hq⟩
      exact ⟨hq, ((hStd.1 i).2 pt hp).1⟩
  have hs := hSmod V hVo hVs
  have ht := hTmod V hVo hVt
  rw [← heqW] at hs ht
  have hgen := h4c2_opModGen0_analytic (W := W) (h4c2_isOpen_opCone hVo)
    (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
  have he : opModIsAnalytic 0 W e := (hs.2.2.2.1 0 opModGen0 hgen).2
  have hg : opModIsAnalytic 0 W g := (ht.2.2.2.1 0 e he).1
  refine ⟨he, hg, ?_⟩
  intro k R B
  have hDT : h3Tube Vs rs rθs ⊆ f1ConicSector := fun _ hp => hp.1
  have hDq := h4c2_f1ZIsAnalytic_mono (h4c2_isOpen_h3Tube hVso rs rθs)
    (h4c2_isConic_h3Tube Vs rs rθs) hDT ((hG1.1.2.2).2.1 k)
  have hR : f1ZIsAnalytic 1 U R := (s.backward (h3Tube Vs rs rθs) U
    (h4c2_isOpen_h3Tube hVso rs rθs) (h4c2_isConic_h3Tube Vs rs rθs) (fun _ h => h)
    hUo hUc hUs (fun _ hz => S.into_tube (hUs hz))).2.2.2.2.1 1 _ hDq |>.1
  have hTsub : h3Tube V rt' rθt' ⊆ h3Tube Vt rt rθt :=
    fun _ hp => ⟨hp.1, hVt hp.2.1, hp.2.2.1.trans_le hrt'_le,
      hp.2.2.2.1.trans_le hrθt'_le, hp.2.2.2.2.trans_le hrθt'_le⟩
  have hB : f1ZIsAnalytic 1 (h3Tube V rt' rθt') B :=
    (hTopT U _ hUo hUc hLift.2.2.1 (h4c2_isOpen_h3Tube hVo rt' rθt')
      (h4c2_isConic_h3Tube V rt' rθt') hTsub hMapsT).2.2.2.2.1 1 R hR |>.1
  have hSsub : h3Tube V rs' rθs' ⊆ h3Tube Vs rs rθs :=
    fun _ hp => ⟨hp.1, hVs hp.2.1, hp.2.2.1.trans_le hrs'_le,
      hp.2.2.2.1.trans_le hrθs'_le, hp.2.2.2.2.trans_le hrθs'_le⟩
  have hDinv := s.right_inv _ (h4c2_isOpen_h3Tube hVo rs' rθs')
    (h4c2_isConic_h3Tube V rs' rθs') hSsub 1 _
    (h4c2_f1ZIsAnalytic_mono (h4c2_isOpen_h3Tube hVo rs' rθs')
      (h4c2_isConic_h3Tube V rs' rθs') hSsub hDq)
  have hGenInv : opModEqOn W (isoS e) opModGen0 := (hs.2.2.2.2.1 0 opModGen0 hgen).2
  let y := O.modAct x i R e
  have hy : opModIsAnalytic 1 W y := hStd.2.2.2.2.2.1 i U W 1 0 R e hLift hR he
  have hSy := hs.2.2.2.2.2 U rs' rθs' hrs' hrs'_le hrθs' hrθs'_le hUo hUc hLift.2.2.1 hMapsS 1 0 R e hR he
  have hSZero : opModEqOn W (isoS y) (fun _ _ _ => 0) := h4c2_opModEqOn_trans hSy
    (h4c2_opModEqOn_trans (chosen_mod_sym_congr hG1 hVo hrs' hrθs' hDinv hGenInv) (chosen_mod_Dq hG1 hVo k))
  have hSyAn := (hs.2.2.2.1 1 y hy).1
  have hZeroAn := h4c2_opModIsAnalytic_smul 0 hSyAn
  have hsyRel : opModEqOn W (isoS y) (opModSmul 0 (isoS y)) := by
    rwa [chosen_mod_zero_smul]
  have hInvEq := (hs.1 1 _ _ hSyAn hZeroAn hsyRel).2
  have hInvSmul := (hs.2.2.1 1 0 (isoS y) hSyAn).2
  have hLeft := (hs.2.2.2.2.1 1 y hy).1
  have hyZero : opModEqOn W y (fun _ _ _ => 0) := by
    intro d p hp
    exact (hLeft d p hp).symm.trans ((hInvEq d p hp).trans (by simpa [opModSmul] using hInvSmul d p hp))
  have hTLabel := ht.2.2.2.2.2 U rt' rθt' hrt' hrt'_le hrθt' hrθt'_le hUo hUc hLift.2.2.1 hMapsT 1 0 R e hR he
  have hyRel : opModEqOn W y (opModSmul 0 y) := by rwa [chosen_mod_zero_smul]
  have ht0 := (ht.1 1 y _ hy (h4c2_opModIsAnalytic_smul 0 hy) hyRel).1
  have ht1 := (ht.2.2.1 1 0 y hy).1
  refine ⟨hR, hB, hyZero, ?_⟩
  intro d p hp
  exact (hTLabel d p hp).symm.trans ((ht0 d p hp).trans (by simpa [opModSmul] using ht1 d p hp))

end ProjectiveTwistorEinsteinGerms.Cards

end
