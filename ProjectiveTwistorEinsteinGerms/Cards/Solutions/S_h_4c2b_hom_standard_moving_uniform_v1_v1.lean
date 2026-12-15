module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_hom_standard_moving_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b1_norm_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_family_act_uniform_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-- The actual cyclic lift of a standard module representative to a symbol. -/
private def h4HomModuleLiftV1 (v : OpModSec) : F1ZSym :=
  fun k y p => v k (y 1, y 2) (p 0)

private theorem h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem h4c2_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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

private theorem h4c2_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private def h4c2_h3ToOpPt : H3ModPt ≃L[ℂ] ((ℂ × ℂ) × ℂ) :=
  let e : H3ModPt ≃ₗ[ℂ] ((ℂ × ℂ) × ℂ) :=
    { toFun := fun qt => ((qt.1 0, qt.1 1), qt.2)
      invFun := fun pt => (![pt.1.1, pt.1.2], pt.2)
      left_inv := fun qt => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  e.toContinuousLinearEquiv

private theorem h4c2_h3ToOpPt_apply (qt : H3ModPt) :
    h4c2_h3ToOpPt qt = ((qt.1 0, qt.1 1), qt.2) := by
  change ((qt.1 0, qt.1 1), qt.2) = _; rfl

private theorem h4c2_opModToH3Set_eq (W : Set ((ℂ × ℂ) × ℂ)) :
    opModToH3Set W = h4c2_h3ToOpPt ⁻¹' W := by
  ext qt; simp [opModToH3Set, h4c2_h3ToOpPt_apply]

private theorem h4c2_opModGen0_analytic {W : Set ((ℂ × ℂ) × ℂ)}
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

private theorem h4c2_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma h4b2_g1Act_eq_h3Act (m : ℤ) (P : F1ZSym) (f : H3ModForm) :
    g1Act m P f = h3Act m P f := by
  funext r q t
  unfold g1Act h3Act
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  rfl

private def opModProjCLM : F1PhasePt →L[ℂ] H3ModPt :=
  (ContinuousLinearMap.pi fun i : Fin 2 =>
    (ContinuousLinearMap.proj (R := ℂ) i.succ).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).prod
  ((ContinuousLinearMap.proj (R := ℂ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord))

private lemma opModProjCLM_apply (p : F1PhasePt) :
    opModProjCLM p = (h3BaseQ p, p.2 0) := by
  apply Prod.ext
  · funext j
    fin_cases j <;> rfl
  · rfl

private lemma h4b2_opModToSym_eq_g1FormToSym
    {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set ((ℂ × ℂ) × ℂ)} {d : ℤ} {v : OpModSec}
    (hWeq : W = {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0})
    (hv : opModIsAnalytic d W v) :
    f1ZEqOn (h3Tube V rZ rTh) (h4HomModuleLiftV1 v) (g1FormToSym d (opModToH3Form d v)) := by
  intro deg q hq
  have hmem : ((q.1 1, q.1 2), q.2 0) ∈ W := by
    rw [hWeq]; exact ⟨hq.2.1, hq.1⟩
  simp only [h4HomModuleLiftV1, g1FormToSym, f1OfDrop, opModToH3Form]
  split_ifs with hle
  · have hdeg : d - ((d - deg).toNat : ℤ) = deg := by omega
    rw [hdeg]; rfl
  · exact hv.1 deg (by omega) _ hmem

private theorem h4HomFamily_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {d : ℤ} {P : E → F1ZSym}
    (hP : h2FamilyIsAnalytic d Ω U P) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic d U (P μ) := by
  refine ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1, ?_, ?_⟩
  · intro r
    refine ⟨fun q hq => ?_, (hP.1.2.2.2.2 r).2 μ hμ⟩
    have h := (hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩
    exact h.comp_of_eq (f := fun x : F1PhasePt => (μ, x)) (analyticAt_const.prod analyticAt_id) rfl
  · intro K hK hKU
    obtain ⟨M, A, _, _, hG⟩ :=
      hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
    exact ⟨M, A, hG μ (Set.mem_singleton _)⟩

private theorem h4Hom_cyclic_lift (hG1 : T_g_1_local_model_v1) (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} {rZ rTh : ℝ} {d : ℤ} {v : OpModSec}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hv : opModIsAnalytic d (h1SymbolCone V) v)
    (hP : f1ZIsAnalytic d (h3Tube V rZ rTh) (h4HomModuleLiftV1 v)) :
    opModEqOn (h1SymbolCone V) (h4GermStdModAct (h4HomModuleLiftV1 v) opModGen0) v := by
  let W := h1SymbolCone V
  have hWo : IsOpen W := h4c2_isOpen_opCone hV
  have hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W :=
    fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
  have hAct := hA.1.2.2 V rZ rTh W d 0 (h4HomModuleLiftV1 v) opModGen0 hV hrZ hrTh hWo
    (fun p hp => ⟨hp.2, hp.1⟩) hP (h4c2_opModGen0_analytic hWo hWc)
  have hEq := h4b2_opModToSym_eq_g1FormToSym (rZ := rZ) (rTh := rTh) (W := W) rfl hv
  have hDiv := hG1.2.2.1 V rZ rTh d _ hV hrZ hrTh hP
  have hGen := hDiv.2.2.2.2.2.2.1 (opModToH3Form d v)
    (by
      have hset : opModToH3Set W = h3ConeDom V := by
        ext q
        change ((![q.1 0, q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
        rw [h4c2_vec2_eta]
      change h3ModIsAnalytic d (h3ConeDom V) (opModToH3Form d v)
      rw [← hset]
      exact hv.2)
  have hGcongr := (hG1.2.2.2.1 V rZ rTh hV hrZ hrTh).2.1 d
    (h4HomModuleLiftV1 v) (g1FormToSym d (opModToH3Form d v)) g1ModGen g1ModGen hEq (fun _ _ _ => rfl)
  intro k pt hpt
  rw [hAct k pt hpt]
  have hgen : opModToH3Form 0 opModGen0 = g1ModGen := by
    funext r q t
    simp only [opModToH3Form, opModGen0, g1ModGen, zero_sub, neg_eq_zero, Nat.cast_eq_zero]
  simp only [opStdModAct, opModOfH3Form, add_zero, hgen]
  split_ifs with hle
  · have hqt : ((![pt.1.1, pt.1.2] : H3ModQ), pt.2) ∈ g1ConeDom V := ⟨hpt.1, hpt.2⟩
    have hact := (hGcongr (d - k).toNat _ hqt).trans (hGen.2 (d - k).toNat _ hqt)
    have hk : d - ((d - k).toNat : ℤ) = k := by omega
    rw [← h4b2_g1Act_eq_h3Act]
    simpa only [opModToH3Form, Matrix.cons_val_zero, Matrix.cons_val_one, hk] using hact
  · exact (hv.1 k (by omega) pt hpt).symm

theorem S_h_4c2b_hom_standard_moving_uniform_v1_v1
    (hG1 : T_g_1_local_model_v1) (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1) (hU : T_g_1_family_act_uniform_v1) : T_h_4c2b_hom_standard_moving_uniform_v1 := by
  intro E _ _ Ω V_s V_t rZ_s rTh_s rZ_t rTh_t ψ τ d v U_s U_t W_s W_t P u hΩ hVs hVt hrs hs hrt ht
    hSemi hψ hv hJoint hGev hu huGev
  have hProj : ∀ p ∈ U_s, opModProjCLM p ∈ h3ConeDom V_s := fun p hp => by
    rw [opModProjCLM_apply]
    exact ⟨hp.2.1, hp.1⟩
  have hProj' : ∀ p ∈ U_s, opModProjCLM p ∈ opModToH3Set W_s := fun p hp => by
    rw [opModProjCLM_apply]
    exact ⟨hp.2.1, hp.1⟩
  have hMem : ∀ p ∈ U_s, ((p.1 1, p.1 2), p.2 0) ∈ W_s := fun _ hp => ⟨hp.2.1, hp.1⟩
  have hLift : h2FamilyIsAnalytic d Ω U_s P := by
    refine ⟨⟨hΩ, h4c2_isOpen_h3Tube hVs _ _, h4c2_isConic_h3Tube _ _ _,
      fun μ hμ k hk p hp => (hv μ hμ).1 k hk _ (hMem p hp), ?_⟩, ?_⟩
    · intro r
      constructor
      · intro x hx
        have hmap : AnalyticAt ℂ (fun y : E × F1PhasePt => (y.1, opModProjCLM y.2)) x :=
          analyticAt_fst.prod ((opModProjCLM.analyticAt x.2).comp analyticAt_snd)
        have h := ((hJoint r) (x.1, opModProjCLM x.2) ⟨hx.1, hProj x.2 hx.2⟩).comp_of_eq hmap rfl
        simpa [P, Function.comp_def, opModProjCLM_apply, h3BaseQ, opModToH3Form] using h
      · intro μ hμ p hp c hc
        have he := ((hv μ hμ).2.2.2.2.1 r).2 (opModProjCLM p) (hProj' p hp) c hc
        simpa [P, f1ZPiece, h4HomModuleLiftV1, h3ModPiece, opModToH3Form,
          opModProjCLM_apply, h3BaseQ, Pi.smul_apply, smul_eq_mul] using he
    · intro K A hK hKΩ hA hAs
      obtain ⟨M, C, hM, hC, hb⟩ := hGev K (opModProjCLM '' A) hK hKΩ
        (hA.image opModProjCLM.continuous) (fun _ ⟨p, hp, he⟩ => he ▸ hProj p (hAs hp))
      refine ⟨M, C, hM, hC, fun μ hμ => ⟨hM, hC, fun r p hp => ?_⟩⟩
      simpa [P, opModProjCLM_apply, h3BaseQ, f1ToDrop, opModToH3Form] using
        (hb μ hμ).2.2 r (opModProjCLM p) ⟨p, hp, rfl⟩
  have hψP := hψ d P hLift
  have hGen : opModIsAnalytic 0 W_s opModGen0 :=
    h4c2_opModGen0_analytic (h4c2_isOpen_opCone hVs)
      (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
  have huAn : ∀ μ ∈ Ω, opModIsAnalytic 0 W_t (u μ) :=
    fun μ hμ => (hSemi μ hμ).2.2.2.1 0 opModGen0 hGen
  have hEq : ∀ μ ∈ Ω, opModEqOn W_t (τ μ (v μ)) (h4GermStdModAct (ψ μ (P μ)) (u μ)) := by
    intro μ hμ
    have hPa := h4HomFamily_pointwise hLift hμ
    have hCyc := h4Hom_cyclic_lift hG1 hA hVs hrs hs (hv μ hμ) hPa
    have hMod := hA.2.2.1 U_s W_s (h4c2_isOpen_h3Tube hVs _ _) (h4c2_isConic_h3Tube _ _ _)
      (h4c2_isOpen_opCone hVs) (fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩)
      (fun _ hp => ⟨hp.2, hp.1, by simp [hrs], by simp [hs], by simp [hs]⟩)
    have hVal : opModIsAnalytic d W_s (h4GermStdModAct (P μ) opModGen0) := by
      simpa only [add_zero] using hMod.2.1 d 0 (P μ) opModGen0 hPa hGen
    have hm1 := (hSemi μ hμ).1 d _ _ hVal (hv μ hμ) hCyc
    have hm2 := (hSemi μ hμ).2.2.2.2 d 0 (P μ) opModGen0 hPa hGen
    exact fun k pt hp => (hm1 k pt hp).symm.trans (hm2 k pt hp)
  have hWtO := h4c2_isOpen_opCone hVt
  have hDomain : IsOpen (h3ConeDom V_t) :=
    (hVt.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hOutput : ∀ μ ∈ Ω, ∀ x ∈ h3ConeDom V_t, ∀ r,
      opModToH3Form d (τ μ (v μ)) r x.1 x.2 =
        g1Act d (ψ μ (P μ)) (opModToH3Form 0 (u μ)) r x.1 x.2 := by
    intro μ hμ x hx r
    let q : (ℂ × ℂ) × ℂ := ((x.1 0, x.1 1), x.2)
    have hq : q ∈ W_t := ⟨by
      change ![x.1 0, x.1 1] ∈ V_t
      rw [h4c2_vec2_eta]
      exact hx.1, hx.2⟩
    have hEval := hA.1.2.2 V_t rZ_t rTh_t W_t d 0 (ψ μ (P μ)) (u μ) hVt hrt ht hWtO
      (fun p hp => ⟨hp.2, hp.1⟩) (h4HomFamily_pointwise hψP hμ) (huAn μ hμ)
      (d - (r : ℤ)) q hq
    have hStd : opStdModAct d 0 (ψ μ (P μ)) (u μ) (d - (r : ℤ)) q.1 q.2 =
        g1Act d (ψ μ (P μ)) (opModToH3Form 0 (u μ)) r x.1 x.2 := by
      simp only [opStdModAct, opModOfH3Form, add_zero, show d - (r : ℤ) ≤ d by omega,
        ↓reduceIte, sub_sub_cancel, Int.toNat_natCast, q, h4c2_vec2_eta, h4b2_g1Act_eq_h3Act]
    exact (((hEq μ hμ) (d - (r : ℤ)) q hq).trans hEval).trans hStd
  refine ⟨hLift, hEq, ?_, ?_⟩
  · intro r x hx
    have ha := hB1.2.1 E Ω V_t rZ_t rTh_t d (fun μ => ψ μ (P μ)) (fun μ => opModToH3Form 0 (u μ))
      hΩ hVt hrt ht (fun l => (hψP.1.2.2.2.2 l).1) hu r
    exact (ha x hx).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω ×ˢ h3ConeDom V_t, (hΩ.prod hDomain).mem_nhds hx, fun y hy => (hOutput y.1 hy.1 y.2 hy.2 r).symm⟩)
  · intro K W hK hKs hW hWs
    have hSet : opModToH3Set W_t = h3ConeDom V_t := by
      ext q
      change ((![q.1 0, q.1 1] : H3ModQ) ∈ V_t ∧ q.2 ≠ 0) ↔ q.1 ∈ V_t ∧ q.2 ≠ 0
      rw [h4c2_vec2_eta]
    obtain ⟨M, A, hM, hA, hb⟩ := hU E K V_t rZ_t rTh_t d 0
      (fun μ => ψ μ (P μ)) (fun μ => opModToH3Form 0 (u μ)) hVt hrt ht
      (fun μ hμ => h4HomFamily_pointwise hψP (hKs hμ))
      (fun μ hμ => by
        change h3ModIsAnalytic 0 (h3ConeDom V_t) (opModToH3Form 0 (u μ))
        rw [← hSet]
        exact (huAn μ (hKs hμ)).2)
      (fun D hD hDs => hψP.2 K D hK hKs hD hDs)
      (fun A hA hAs => huGev K A hK hKs hA hAs) W hW hWs
    refine ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r qt hqt => ?_⟩⟩
    change ‖opModToH3Form d (τ μ (v μ)) r qt.1 qt.2‖ ≤ _
    rw [hOutput μ (hKs hμ) qt (hWs hqt) r]
    exact (hb μ hμ).2.2 r qt hqt

end ProjectiveTwistorEinsteinGerms.Cards

end
