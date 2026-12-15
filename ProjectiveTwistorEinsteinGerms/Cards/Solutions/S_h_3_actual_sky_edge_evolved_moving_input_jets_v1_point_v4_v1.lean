module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_sky_edge_evolved_moving_input_jets_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_sky_quantized_local_operator_path_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_sky_initial_module_local_action_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_sky_edge_tangent_flow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_initial_module_edge_evolution_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_2_tangent_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2b1_norm_gen_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_family_act_uniform_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_g_1_local_model_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric FixedTangent PlaneWaves CoordinateFields
open scoped Topology Matrix BigOperators Classical

private theorem marked_axis_eq : h1ChosenStraighteningAxisV1 0 1 = h4ReferenceSkyPhaseV1 0 1 := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k <;> rfl
  · fin_cases k <;> simp [h1ChosenStraighteningAxisV1,h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt]

private theorem ray_contains_axis {V : Set F1PhasePt} (hVc : f1IsConic V) {t : ℂ}
    (ht : t ≠ 0) (hp : h4ReferenceSkyPhaseV1 0 t ∈ V) : h1ChosenStraighteningAxisV1 0 1 ∈ V := by
  have hs : (((h4ReferenceSkyPhaseV1 0 t).1,t⁻¹ • (h4ReferenceSkyPhaseV1 0 t).2) : F1PhasePt) =
      h4ReferenceSkyPhaseV1 0 1 := by
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k <;> simp [h4ReferenceSkyPhaseV1,f1ContactToPhase,h2ToP9Pt,Pi.smul_apply,smul_eq_mul,ht]
  rw [marked_axis_eq, ← hs]
  exact hVc _ hp t⁻¹ (inv_ne_zero ht)

private lemma isOpen_tube {V : Set G1Q} {rZ rTh : ℝ} (hOV : IsOpen V) :
    IsOpen (g1Tube V rZ rTh) := by
  have h1 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply (0 : Fin 3)).comp continuous_snd)
  have h2 : IsOpen {pt : F1PhasePt | g1BaseQ pt ∈ V} :=
    hOV.preimage (continuous_pi fun i => by
      fin_cases i
      · exact (continuous_apply (1 : Fin 3)).comp continuous_fst
      · exact (continuous_apply (2 : Fin 3)).comp continuous_fst)
  have h3 : IsOpen {pt : F1PhasePt | ‖pt.1 0‖ < rZ} :=
    isOpen_lt ((continuous_apply (0 : Fin 3)).comp continuous_fst).norm continuous_const
  have h4 : IsOpen {pt : F1PhasePt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := by
    refine isOpen_iff_mem_nhds.mpr fun pt hpt => ?_
    have hc1 : ContinuousAt (fun w : F1PhasePt => ‖w.2 1 / w.2 0‖) pt :=
      (((continuous_apply (1 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hpt.1).norm
    have hc2 : ContinuousAt (fun w : F1PhasePt => ‖w.2 2 / w.2 0‖) pt :=
      (((continuous_apply (2 : Fin 3)).comp continuous_snd).continuousAt.div
        ((continuous_apply (0 : Fin 3)).comp continuous_snd).continuousAt hpt.1).norm
    filter_upwards [h1.mem_nhds hpt.1, hc1.preimage_mem_nhds (Iio_mem_nhds hpt.2.1),
      hc2.preimage_mem_nhds (Iio_mem_nhds hpt.2.2)] with w hw1 hw2 hw3
    exact ⟨hw1, hw2, hw3⟩
  have heq : g1Tube V rZ rTh = {pt | g1BaseQ pt ∈ V} ∩ {pt | ‖pt.1 0‖ < rZ} ∩
      {pt | pt.2 0 ≠ 0 ∧ ‖pt.2 1 / pt.2 0‖ < rTh ∧ ‖pt.2 2 / pt.2 0‖ < rTh} := by
    ext pt; simp [g1Tube]; tauto
  rw [heq]; exact (h2.inter h3).inter h4

private lemma isConic_tube (V : Set G1Q) (rZ rTh : ℝ) :
    f1IsConic (g1Tube V rZ rTh) := fun pt hpt c hc =>
  ⟨mul_ne_zero hc hpt.1, hpt.2.1, hpt.2.2.1,
    by simpa [mul_div_mul_left _ _ hc] using hpt.2.2.2.1,
    by simpa [mul_div_mul_left _ _ hc] using hpt.2.2.2.2⟩

private theorem restrict_symbol {U V : Set F1PhasePt} {m : ℤ} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hV : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U) :
    f1ZIsAnalytic m V P := by
  refine ⟨fun d hd q hq => hP.1 d hd q (hVU hq),hV,hVc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hVU,fun q hq => (hP.2.2.2.1 r).2 q (hVU hq)⟩,
    fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hVU)⟩

private theorem swap_time_and_parameter {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {F : (ℂ × MPt) × Z → ℂ} {A D : Set ℂ} {Ω Ω' : Set MPt} {W W' : Set Z}
    (hF : AnalyticOnNhd ℂ F ((A ×ˢ Ω) ×ˢ W)) (hDA : D ⊆ A) (hΩ' : Ω' ⊆ Ω) (hWW : W' ⊆ W) :
    AnalyticOnNhd ℂ (fun x : (MPt × ℂ) × Z => F ((x.1.2,x.1.1),x.2)) ((Ω' ×ˢ D) ×ˢ W') := by
  intro x hx
  let swap := fun y : (MPt × ℂ) × Z => ((y.1.2,y.1.1),y.2)
  have hSwap : AnalyticAt ℂ swap x :=
    ((analyticAt_snd.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_fst)).prod analyticAt_snd
  exact AnalyticAt.comp (f := swap) (g := F) (hF _ ⟨⟨hDA hx.1.2,hΩ' hx.1.1⟩,hWW hx.2⟩) hSwap


private theorem constant_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem eval_symbol_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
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

private lemma angular_eta (q : G1Q) : (![q 0,q 1] : G1Q) = q := by
  funext i
  fin_cases i <;> rfl

private lemma model_cone (V : Set G1Q) (p : G1ModPt) :
    ((p.1 0,p.1 1),p.2) ∈ h1SymbolCone V ↔ p ∈ g1ConeDom V := by
  simp [h1SymbolCone,g1ConeDom,angular_eta]

private lemma initial_form_analytic {d : ℤ} {V : Set G1Q} {v : OpModSec}
    (h : opModIsAnalytic d (h1SymbolCone V) v) :
    g1ModIsAnalytic d (g1ConeDom V) (opModToH3Form d v) := by
  have hd : opModToH3Set (h1SymbolCone V) = g1ConeDom V := by
    ext ⟨q,t⟩
    exact model_cone V (q,t)
  have h' := h.2
  rw [hd] at h'
  exact h'

/-- A compact time set in a ball can be enlarged to contain all radial iterates. -/
private lemma compact_radial_hull {r : ℝ} {K : Set ℂ}
    (hK : IsCompact K) (hKr : K ⊆ ball (0 : ℂ) r) :
    ∃ C : Set ℂ, IsCompact C ∧ K ⊆ C ∧ C ⊆ ball (0 : ℂ) r ∧
      ∀ a ∈ C, ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * a ∈ C := by
  let radial := fun p : ℝ × ℂ => (p.1 : ℂ) * p.2
  let C := radial '' (Icc (0 : ℝ) 1 ×ˢ K)
  refine ⟨C,(isCompact_Icc.prod hK).image ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd),?_,?_,?_⟩
  · intro a ha
    exact ⟨(1,a),⟨⟨zero_le_one,le_rfl⟩,ha⟩,by simp [radial]⟩
  · rintro a ⟨⟨s,b⟩,⟨hs,hb⟩,rfl⟩
    have hb' : ‖b‖ < r := by simpa [mem_ball,dist_zero_right] using hKr hb
    have hs' : ‖(s : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact hs.2
    rw [mem_ball,dist_zero_right]
    change ‖(s : ℂ) * b‖ < r
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans_lt hb'
  · rintro a ⟨⟨s,b⟩,⟨hs,hb⟩,rfl⟩ u hu
    refine ⟨(u*s,b),⟨⟨mul_nonneg hu.1 hs.1,(mul_le_of_le_one_left hs.1 hu.2).trans hs.2⟩,hb⟩,?_⟩
    simp [radial,mul_assoc]

private lemma h2_family_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : h2FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) :
    f1ZIsAnalytic m U (P μ) := by
  refine ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1, fun r => ⟨?_, (hP.1.2.2.2.2 r).2 μ hμ⟩,
    fun K hK hKU => ?_⟩
  · intro q hq
    exact AnalyticAt.comp (f := fun x : F1PhasePt => (μ, x))
      ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩)
      (analyticAt_const.prod (analyticAt_id (𝕜 := ℂ)))
  · obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
    exact ⟨M, A, hG μ rfl⟩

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

private theorem h4c2_vec2_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma h4b2_g1Act_eq_h3Act (m : ℤ) (P : F1ZSym) (f : H3ModForm) :
    g1Act m P f = h3Act m P f := by
  funext r q t
  unfold g1Act h3Act
  refine Finset.sum_congr rfl fun r0 _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b0 _ => ?_
  rfl

private theorem h4c2_opModIsAnalytic_mono {d : ℤ} {B : Set H3ModQ} {W2 : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec}
    (h1o : IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0})
    (hsub : {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} ⊆ W2)
    (hv : opModIsAnalytic d W2 v) :
    opModIsAnalytic d {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0} v := by
  let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B ∧ pt.2 ≠ 0}
  have hsub' : opModToH3Set W1 ⊆ opModToH3Set W2 := fun _ h => hsub h
  refine ⟨fun k hk pt hpt => hv.1 k hk pt (hsub hpt),
    by rw [h4c2_opModToH3Set_eq]; exact h1o.preimage h4c2_h3ToOpPt.continuous,
    fun qt hqt c hc => ⟨hqt.1, mul_ne_zero hc hqt.2⟩,
    fun qt hqt => hqt.2,
    fun r => ⟨(hv.2.2.2.2.1 r).1.mono hsub', fun qt hqt c hc => (hv.2.2.2.2.1 r).2 qt (hsub' hqt) c hc⟩,
    fun K hKc hKW => hv.2.2.2.2.2 K hKc (hKW.trans hsub')⟩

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

private lemma h4b2b_fam_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω Ω' : Set E} {U U' : Set F1PhasePt} {m : ℤ} {P : E → F1ZSym}
    (hOΩ' : IsOpen Ω') (hΩ' : Ω' ⊆ Ω) (hOU' : IsOpen U') (hCU' : f1IsConic U') (hU' : U' ⊆ U)
    (hP : h2FamilyIsAnalytic m Ω U P) :
    h2FamilyIsAnalytic m Ω' U' P :=
  ⟨⟨hOΩ', hOU', hCU',
    fun μ hμ d hd q hq => hP.1.2.2.2.1 μ (hΩ' hμ) d hd q (hU' hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hΩ' hU'),
      fun μ hμ q hq c hc => (hP.1.2.2.2.2 r).2 μ (hΩ' hμ) q (hU' hq) c hc⟩⟩,
   fun S K hS hSs hK hKs => hP.2 S K hS (hSs.trans hΩ') hK (hKs.trans hU')⟩

private theorem standard_action_family
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    (hU : T_g_1_family_act_uniform_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V : Set H3ModQ} {rZ rTh : ℝ} {m : ℤ}
    {P : E → F1ZSym} {u : E → OpModSec}
    (hΩ : IsOpen Ω) (hV : IsOpen V) (hZ : 0 < rZ) (hTh : 0 < rTh)
    (hP : h2FamilyIsAnalytic m Ω (h3Tube V rZ rTh) P)
    (hu : h4JointModuleFamilyV1 Ω V 0 u) :
    h4JointModuleFamilyV1 Ω V m (fun μ => h4GermStdModAct (P μ) (u μ)) := by
  let W := h1SymbolCone V
  have hWo : IsOpen W := h4c2_isOpen_opCone hV
  have hWc : ∀ p ∈ W, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1,c*p.2) ∈ W :=
    fun p hp => ⟨hp.2, fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩
  have hLift : ∀ pt ∈ W, ((![0,pt.1.1,pt.1.2],![pt.2,0,0]) : F1PhasePt) ∈ h3Tube V rZ rTh :=
    fun _ hp => ⟨hp.2,hp.1,by simpa using hZ,by simpa using hTh,by simpa using hTh⟩
  have hAct := hA.2.2.1 _ W (h4c2_isOpen_h3Tube hV _ _) (h4c2_isConic_h3Tube _ _ _) hWo hWc hLift
  have hDomain : IsOpen (h3ConeDom V) :=
    (hV.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have he (μ : E) (hμ : μ ∈ Ω) (p : H3ModPt) (hp : p ∈ h3ConeDom V) (r : ℕ) :
      opModToH3Form m (h4GermStdModAct (P μ) (u μ)) r p.1 p.2 =
        g1Act m (P μ) (opModToH3Form 0 (u μ)) r p.1 p.2 := by
    let p' : (ℂ × ℂ) × ℂ := ((p.1 0,p.1 1),p.2)
    have hp' : p' ∈ W := by
      change (![p.1 0,p.1 1] : H3ModQ) ∈ V ∧ p.2 ≠ 0
      rw [h4c2_vec2_eta]
      exact hp
    have h := hA.1.2.2 V rZ rTh W m 0 (P μ) (u μ) hV hZ hTh hWo
      (fun _ hp₀ => ⟨hp₀.2,hp₀.1⟩) (h2_family_pointwise hP hμ) (hu.1 μ hμ)
      (m - (r : ℤ)) p' hp'
    change h4GermStdModAct (P μ) (u μ) (m - (r : ℤ)) p'.1 p'.2 = _
    exact h.trans (by
      simp only [opStdModAct,opModOfH3Form,add_zero,show m - (r : ℤ) ≤ m by omega,
        ↓reduceIte,sub_sub_cancel,Int.toNat_natCast,p',h4c2_vec2_eta,h4b2_g1Act_eq_h3Act])
  refine ⟨fun μ hμ => by
    simpa using hAct.2.1 m 0 (P μ) (u μ) (h2_family_pointwise hP hμ) (hu.1 μ hμ), ?_, ?_⟩
  · intro r x hx
    have ha := hB1.2.1 E Ω V rZ rTh m P (fun μ => opModToH3Form 0 (u μ))
      hΩ hV hZ hTh (fun l => (hP.1.2.2.2.2 l).1) hu.2.1 r
    exact (ha x hx).congr (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Ω ×ˢ h3ConeDom V,(hΩ.prod hDomain).mem_nhds hx,fun y hy =>
        (he y.1 hy.1 y.2 hy.2 r).symm⟩)
  · intro K K' hK hKs hK' hK's
    have hSet : opModToH3Set W = h3ConeDom V := by
      ext q
      change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
      rw [h4c2_vec2_eta]
    obtain ⟨M,B,hM,hB,hBd⟩ := hU E K V rZ rTh m 0 P (fun μ => opModToH3Form 0 (u μ)) hV hZ hTh
      (fun μ hμ => h2_family_pointwise hP (hKs hμ))
      (fun μ hμ => by
        have h := (hu.1 μ (hKs hμ)).2
        rw [hSet] at h
        exact h)
      (fun J hJ hJs => hP.2 K J hK hKs hJ hJs)
      (fun J hJ hJs => hu.2.2 K J hK hKs hJ hJs) K' hK' hK's
    refine ⟨M,B,hM,hB,fun μ hμ => ⟨hM,hB,fun r p hp => ?_⟩⟩
    change ‖opModToH3Form m (h4GermStdModAct (P μ) (u μ)) r p.1 p.2‖ ≤ _
    rw [he μ (hKs hμ) p (hK's hp) r]
    simpa using (hBd μ hμ).2.2 r p hp

private theorem module_family_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {V V' : Set H3ModQ} {d : ℤ} {u : E → OpModSec}
    (hV' : IsOpen V') (hVV : V' ⊆ V) (hu : h4JointModuleFamilyV1 Ω V d u) :
    h4JointModuleFamilyV1 Ω V' d u := by
  have hCone : h3ConeDom V' ⊆ h3ConeDom V :=
    fun _ hx => ⟨hVV hx.1,hx.2⟩
  have hStep : h1SymbolCone V' ⊆ h1SymbolCone V :=
    fun _ hx => ⟨hVV hx.1,hx.2⟩
  exact ⟨fun μ hμ => h4c2_opModIsAnalytic_mono (h4c2_isOpen_opCone hV') hStep (hu.1 μ hμ),
    fun r => (hu.2.1 r).mono (Set.prod_mono Subset.rfl hCone),
    fun K W hK hKs hW hWs => hu.2.2 K W hK hKs hW (hWs.trans hCone)⟩

private theorem cyclic_lift_family_on_actual_parent
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {V : Set H3ModQ} {d : ℤ} {v : E → OpModSec}
    (hΩ : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U)
    (hProj : Set.MapsTo (fun p : F1PhasePt => (h3BaseQ p,p.2 0)) U (h3ConeDom V))
    (hv : h4JointModuleFamilyV1 Ω V d v) :
    h2FamilyIsAnalytic d Ω U (fun μ => h4CyclicModuleSymbolV1 (v μ)) := by
  have hProj' : ∀ p ∈ U, opModProjCLM p ∈ h3ConeDom V := fun p hp => by
    rw [opModProjCLM_apply]
    exact hProj hp
  have hMod : ∀ p ∈ U, ((p.1 1,p.1 2),p.2 0) ∈ h1SymbolCone V := fun p hp =>
    ⟨(hProj hp).1,(hProj hp).2⟩
  have hProjMod : ∀ p ∈ U, opModProjCLM p ∈ opModToH3Set (h1SymbolCone V) := fun p hp => by
    rw [opModProjCLM_apply]
    exact hMod p hp
  refine ⟨⟨hΩ,hUo,hUc,fun μ hμ k hk p hp => (hv.1 μ hμ).1 k hk _ (hMod p hp),?_⟩,?_⟩
  · intro r
    constructor
    · intro x hx
      have hmap : AnalyticAt ℂ (fun y : E × F1PhasePt => (y.1,opModProjCLM y.2)) x :=
        analyticAt_fst.prod ((opModProjCLM.analyticAt x.2).comp analyticAt_snd)
      have h := (hv.2.1 r (x.1,opModProjCLM x.2) ⟨hx.1,hProj' x.2 hx.2⟩).comp_of_eq hmap rfl
      simpa [Function.comp_def,opModProjCLM_apply,h3BaseQ,opModToH3Form,h4CyclicModuleSymbolV1] using h
    · intro μ hμ p hp c hc
      have h := ((hv.1 μ hμ).2.2.2.2.1 r).2 (opModProjCLM p) (hProjMod p hp) c hc
      simpa [f1ZPiece,h4CyclicModuleSymbolV1,h3ModPiece,opModToH3Form,
        opModProjCLM_apply,h3BaseQ,Pi.smul_apply,smul_eq_mul] using h
  · intro K W hK hKΩ hW hWs
    obtain ⟨M,B,hM,hB,hBd⟩ := hv.2.2 K (opModProjCLM '' W) hK hKΩ
      (hW.image opModProjCLM.continuous)
      (fun _ ⟨p,hp,he⟩ => he ▸ hProj' p (hWs hp))
    refine ⟨M,B,hM,hB,fun μ hμ => ⟨hM,hB,fun r p hp => ?_⟩⟩
    simpa [h4CyclicModuleSymbolV1,opModProjCLM_apply,h3BaseQ,f1ToDrop,opModToH3Form] using
      (hBd μ hμ).2.2 r (opModProjCLM p) ⟨p,hp,rfl⟩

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

private lemma h4b2_opModToSym_eq_g1FormToSym
    {V : Set H3ModQ} {rZ rTh : ℝ} {W : Set ((ℂ × ℂ) × ℂ)} {d : ℤ} {v : OpModSec}
    (hWeq : W = {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0})
    (hv : opModIsAnalytic d W v) :
    f1ZEqOn (h3Tube V rZ rTh) (h4CyclicModuleSymbolV1 v) (g1FormToSym d (opModToH3Form d v)) := by
  intro deg q hq
  have hmem : ((q.1 1, q.1 2), q.2 0) ∈ W := by
    rw [hWeq]; exact ⟨hq.2.1, hq.1⟩
  simp only [h4CyclicModuleSymbolV1, g1FormToSym, f1OfDrop, opModToH3Form]
  split_ifs with hle
  · have hdeg : d - ((d - deg).toNat : ℤ) = deg := by omega
    rw [hdeg]; rfl
  · exact hv.1 deg (by omega) _ hmem

private theorem h4Hom_cyclic_lift (hG1 : T_g_1_local_model_v1) (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} {rZ rTh : ℝ} {d : ℤ} {v : OpModSec}
    (hV : IsOpen V) (hrZ : 0 < rZ) (hrTh : 0 < rTh)
    (hv : opModIsAnalytic d (h1SymbolCone V) v)
    (hP : f1ZIsAnalytic d (h3Tube V rZ rTh) (h4CyclicModuleSymbolV1 v)) :
    opModEqOn (h1SymbolCone V) (h4GermStdModAct (h4CyclicModuleSymbolV1 v) opModGen0) v := by
  let W := h1SymbolCone V
  have hWo : IsOpen W := h4c2_isOpen_opCone hV
  have hWc : ∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W :=
    fun p hp => ⟨hp.2, fun c hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩
  have hAct := hA.1.2.2 V rZ rTh W d 0 (h4CyclicModuleSymbolV1 v) opModGen0 hV hrZ hrTh hWo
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
    (h4CyclicModuleSymbolV1 v) (g1FormToSym d (opModToH3Form d v)) g1ModGen g1ModGen hEq (fun _ _ _ => rfl)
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


private theorem pad_time {D : Set ℂ} {Ω : Set MPt} {U : Set F1PhasePt}
    {d : ℤ} {P : MPt → F1ZSym} (hD : IsOpen D)
    (hP : h2FamilyIsAnalytic d Ω U P) :
    f4FamilyIsAnalytic d (D ×ˢ Ω) U (fun p => P p.2) := by
  refine ⟨⟨hD.prod hP.1.1,hP.1.2.1,hP.1.2.2.1,
    fun p hp => hP.1.2.2.2.1 p.2 hp.2,?_⟩,?_⟩
  · intro j
    refine ⟨fun p hp => ?_,fun p hp => (hP.1.2.2.2.2 j).2 p.2 hp.2⟩
    exact ((hP.1.2.2.2.2 j).1 (p.1.2,p.2) ⟨hp.1.2,hp.2⟩).comp
      (f := fun q : (ℂ × MPt) × F1PhasePt => (q.1.2,q.2))
      ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  · intro K C hK hKD hC hCU
    obtain ⟨M,A,hM,hA,hest⟩ := hP.2 (Prod.snd '' K) C (hK.image continuous_snd)
      (fun _ ⟨p,hp,he⟩ => he ▸ (hKD hp).2) hC hCU
    exact ⟨M,A,hM,hA,fun p hp => hest p.2 ⟨p,hp,rfl⟩⟩

private theorem slice_time {D : Set ℂ} {Ω : Set MPt} {U : Set F1PhasePt}
    {d : ℤ} {P : ℂ × MPt → F1ZSym} {a : ℂ} (ha : a ∈ D) (hΩ : IsOpen Ω)
    (hP : f4FamilyIsAnalytic d (D ×ˢ Ω) U P) :
    h2FamilyIsAnalytic d Ω U (fun μ => P (a,μ)) := by
  refine ⟨⟨hΩ,hP.1.2.1,hP.1.2.2.1,
    fun μ hμ => hP.1.2.2.2.1 (a,μ) ⟨ha,hμ⟩,?_⟩,?_⟩
  · intro j
    refine ⟨fun p hp => ?_,fun μ hμ => (hP.1.2.2.2.2 j).2 (a,μ) ⟨ha,hμ⟩⟩
    exact ((hP.1.2.2.2.2 j).1 ((a,p.1),p.2) ⟨⟨ha,hp.1⟩,hp.2⟩).comp
      (f := fun q : MPt × F1PhasePt => ((a,q.1),q.2))
      ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)
  · intro K C hK hKΩ hC hCU
    let embed := fun μ : MPt => (a,μ)
    obtain ⟨M,A,hM,hA,hest⟩ := hP.2 (embed '' K) C (hK.image (continuous_const.prodMk continuous_id))
      (fun _ ⟨μ,hμ,he⟩ => he ▸ ⟨ha,hKΩ hμ⟩) hC hCU
    exact ⟨M,A,hM,hA,fun μ hμ => hest (a,μ) ⟨μ,hμ,rfl⟩⟩

private theorem constant_module_family {Ω : Set MPt} {V : Set G1Q} {d : ℤ}
    {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone V) v) :
    h4JointModuleFamilyV1 Ω V d (fun _ => v) := by
  have h := initial_form_analytic hv
  refine ⟨fun _ _ => hv,fun j p hp => ((h.2.2.2.1 j).1 p.2 hp.2).comp
    ((ContinuousLinearMap.snd ℂ MPt G1ModPt).analyticAt p),?_⟩
  intro K C _ _ hC hCV
  obtain ⟨M,A,hest⟩ := h.2.2.2.2 C hC hCV
  exact ⟨M,A,hest.1,hest.2.1,fun _ _ => hest⟩

theorem S_h_3_actual_sky_edge_evolved_moving_input_jets_v1_point_v4_v1
    (hPath : T_h_4c2c_actual_sky_quantized_local_operator_path_v1_point_v4)
    (hInitial : T_h_4c2c_actual_sky_initial_module_local_action_v1_point_v4)
    (hCone : T_h_4c2c_fixed_sky_edge_tangent_flow_v1)
    (hEvolve : T_g_2_initial_module_edge_evolution_v1)
    (hTransport : T_g_2_tangent_transport_v1)
    (hA : T_h_4b2a_linear_and_sheaf_mod_v1)
    (hB1 : T_h_4b2b1_norm_gen_v1)
    (hUniform : T_g_1_family_act_uniform_v1)
    (hG1 : T_g_1_local_model_v1) :
    T_h_3_actual_sky_edge_evolved_moving_input_jets_v1_point_v4 := by
  classical
  intro ι Lam O hO
  obtain ⟨Us,hUs,hUso,hOn⟩ := hPath ι Lam O hO
  have hSky := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Uhol,hUhol,hHol⟩ := hSky.2.2.1
  have hAtSky := hSky.2.2.2
  obtain ⟨Ucov,hUcov,_hUcovo,hCov⟩ := hO.2.2.2.2.2.2.2.2.1
  obtain ⟨Umod,hUmod,_hUmodo,hMod,_⟩ := hO.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨N,hN,hNo,hN0⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hUhol (inter_mem hAtSky (inter_mem hUcov hUmod)))
  have hLocalAt (x : MPt) (hx : x ∈ N) (hInit : OpIsLocallyStandardModuleAtV2 O x) : h3PointSkyDataV4 O x := by
    refine ⟨N,hNo.mem_nhds hx,hNo,?_,?_⟩
    · intro a b y hy
      exact hHol a b y ⟨(hN hy.1).1,hy.2⟩
    · intro y hy
      have hyAll := hN hy
      exact ⟨hyAll.2.1,hCov y hyAll.2.2.1,hInit,hMod y hyAll.2.2.2⟩
  refine ⟨Us ∩ N,inter_mem hUs (hNo.mem_nhds hN0),hUso.inter hNo,?_⟩
  intro x₀ hx₀ hInit₀ b₁ b₂ u₀ i j hi hj R hR
  obtain ⟨G,K,U,V,X,Y,Qi,Qj,Ω,Yj,Xj,Xi,W,Li,Kj,hΩ,h₀Ω,hOpen,
    hp₀,hΦp₀,hWU,_,hXjV,_,_,_,_,_,_,_,_,hφE,hψE,hDE,_,_,hPsi,hDeriv,hΦcomp,hRay,_,hLocal⟩ :=
    hOn x₀ hx₀.1 b₁ b₂ u₀ i j hi hj R (zero_lt_one.trans hR)
  have hOpen' : ∀ P ∈ ({U,V,X,Y} : Set (Set F1PhasePt)), IsOpen P ∧ f1IsConic P := by
    intro P hP
    have h := hOpen P (by
      simp only [mem_insert_iff,mem_singleton_iff] at hP ⊢
      rcases hP with rfl | rfl | rfl | rfl <;> simp)
    exact ⟨h.1,h.2.1⟩
  obtain ⟨t,ht,hRay⟩ := hRay
  have hMark : h1ChosenStraighteningAxisV1 0 1 ∈ U ∩ V := by
    refine ⟨marked_axis_eq.symm ▸ hWU hp₀.1,?_⟩
    apply ray_contains_axis (hOpen' V (by simp)).2 ht
    rw [← hRay]
    exact hXjV hΦp₀.1
  refine ⟨G,K,U,V,X,Y,Qi,Qj,Ω,Yj,Xj,Xi,W,Li,Kj,hΩ,h₀Ω,hOpen,hp₀,hΦp₀,hDE,hPsi,hDeriv,hΦcomp,⟨t,ht,hRay⟩,?_⟩
  intro hi₁ hi₂ hj₁ hj₂ gOld gInv χold z₀ Vi Vj zi θi zj θj si sj sti stj isoi isoiInv isoj isojInv hSi hSj
  have hM := hInitial hO (hLocalAt x₀ hx₀.2 hInit₀) (b₁,b₂) u₀ i j G K U V X Y Qi Qj
    hOpen' hMark hi₁ hi₂ hj₁ hj₂ Vi Vj zi θi zj θj si sj sti stj isoi isoiInv isoj isojInv hSi hSj
  obtain ⟨A,Si,Sj,Ci,Cj,Di,Dj,τi,τiInv,τj,τjInv,τoldInv,hAo,hA0,hSio,hSjo,hSiEq,hSjEq,
    hCS,hCi,hCj,hDi,hDj,hai,haiInv,haj,hajInv,hg,hgInv,hAxes,hMarks,hOv,hOvInv,hLi,hLj,
    hFi,hFiInv,hFj,hFjInv,hSemi,hMInv,hMLeft,hMRight,hLocalM,hRoot,hNsemi⟩ := hM
  refine ⟨A,Si,Sj,Ci,Cj,Di,Dj,τi,τiInv,τj,τjInv,τoldInv,hAo,hA0,hSio,hSjo,hSiEq,hSjEq,
    hCS,hCi,hCj,hDi,hDj,hai,haiInv,haj,hajInv,hg,hgInv,hAxes,hMarks,hOv,hOvInv,
    ⟨hLi,hLj,hFi,hFiInv,hFj,hFjInv,hSemi,hMInv,hMLeft,hMRight,hLocalM,hRoot⟩,?_⟩
  intro N hNo hNc hN0
  have hpN : h4ReferenceSkyPhaseV1 0 t ∈ N := by
    rw [← hRay]
    exact hN0
  obtain ⟨A',hA'o,hA'0,hA'A,hA'N⟩ := hNsemi N hNo hNc (ray_contains_axis hNc ht hpN)
  obtain ⟨Ω',W',hΩ'o,hΩ'0,hΩ'Ω,hW'o,hW'c,hW'0,hW'W,hW'N,hLop,hRun⟩ := hLocal N hNo hNc hN0
  refine ⟨Ω',W',A',hΩ'o,hΩ'0,hΩ'Ω,hW'o,hW'c,hW'0,hW'W,hW'N,hA'o,hA'0,hA'A,hA'N,hLop,hRun,?_⟩
  let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
  let ψ := fun a μ => Li a μ ∘ φ ∘ Kj a μ
  let Bi := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 G.contracted (a,μ,q))
  let Bj := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 K.contracted (a,μ,q))
  let B := fun a μ => f1ZSub (Bi a μ) (ψ a μ (Bj a μ))
  let M := (τi ∘ isoi) ∘ O.tauMod x₀ i j ∘ (isojInv ∘ τjInv)
  let MInv := (τj ∘ isoj) ∘ τoldInv ∘ (isoiInv ∘ τiInv)
  have hNaxis : h4ReferenceSkyPhaseV1 0 1 ∈ N := by
    rw [← marked_axis_eq]
    exact ray_contains_axis hNc ht hpN
  have hXi := hOpen Xi (by simp)
  have hXj := hOpen Xj (by simp)
  have hpXj : h4ReferenceSkyPhaseV1 0 1 ∈ Xj := by
    rw [← marked_axis_eq]
    apply ray_contains_axis hXj.2.1 ht
    rw [← hRay]
    exact hΦp₀.1
  let Nsrc := N ∩ Xj
  have hNsrco : IsOpen Nsrc := hNo.inter hXj.1
  have hNsrcc : f1IsConic Nsrc := fun p hp c hc =>
    ⟨hNc p hp.1 c hc,hXj.2.1 p hp.2 c hc⟩
  have hpNsrc : h4ReferenceSkyPhaseV1 0 t ∈ Nsrc := by
    rw [← hRay]
    exact ⟨hN0,hΦp₀.1⟩
  obtain ⟨Aₛ,hAₛo,hAₛ0,_hAₛA,hAₛsemi⟩ := hNsemi Nsrc hNsrco hNsrcc
    (ray_contains_axis hNsrcc ht hpNsrc)
  let Wkeep := (W' ∩ N) ∩ (Xi ∩ Xj)
  have hKeepO : IsOpen Wkeep := (hW'o.inter hNo).inter (hXi.1.inter hXj.1)
  have hKeepC : f1IsConic Wkeep := fun p hp c hc =>
    ⟨⟨hW'c p hp.1.1 c hc,hNc p hp.1.2 c hc⟩,hXi.2.1 p hp.2.1 c hc,hXj.2.1 p hp.2.2 c hc⟩
  have hYj := hOpen Yj (by simp)
  have hW := hOpen W (by simp)
  obtain ⟨r,Ω'',r₀,r₁,r₂,rB,s₀,s₁,s₂,χ,η,lam,J,hr,hrR,hΩ''o,hΩ''0,hΩ''Ω,hΩ''Ω',
    hs₀,hs₀₁,hs₁₂,hs₂₀,hr₀₁,hr₁₂,hr₂B,hTubeAll,hVBboth,hχa,hLama,hJa,hWide,hSmall,hCollar,hRead⟩ :=
    hCone G K R Ω Ω' Yj W Wkeep (A' ∩ Aₛ) ψ B hR hΩ h₀Ω hΩ'o hΩ'0 hYj.1 hYj.2.1 hW.1 hW.2.1
      hKeepO hKeepC ⟨⟨hW'0,hNaxis⟩,hp₀.2,hpXj⟩
      (inter_subset_left.trans (inter_subset_left.trans hW'W)) (hA'o.inter hAₛo) ⟨hA'0,hAₛ0⟩
      (fun m P hP => hψE m (fun _ => P) (constant_family (isOpen_ball.prod hΩ) hP)) hDeriv hPsi
  let D' := Metric.ball (0 : ℂ) r
  let V₀ := Metric.ball (0 : G1Q) r₀
  let V₁ := Metric.ball (0 : G1Q) r₁
  let V₂ := Metric.ball (0 : G1Q) r₂
  let V_B := Metric.ball (0 : G1Q) rB
  let L₀ := Metric.ball (0 : G1Q) s₀
  let L₁ := Metric.ball (0 : G1Q) s₁
  let L₂ := Metric.ball (0 : G1Q) s₂
  let U_B := g1Tube V_B rB rB
  have hTubeKeep : U_B ⊆ W' ∩ N := hTubeAll.trans inter_subset_left
  have hTubeXiXj : U_B ⊆ Xi ∩ Xj := hTubeAll.trans inter_subset_right
  have hVBA' : V_B ⊆ A' := hVBboth.trans inter_subset_left
  let U₁ := g1Tube L₁ rB rB
  let U₂ := g1Tube L₂ rB rB
  let B' := fun μ a => B a μ
  have hD'R : D' ⊆ Metric.ball (0 : ℂ) R := ball_subset_ball hrR.le
  have hs₂₂ := hs₂₀.trans (hr₀₁.trans hr₁₂)
  have hs₂B := hs₂₂.trans hr₂B
  have hrB := hs₀.trans (hs₀₁.trans (hs₁₂.trans hs₂B))
  have h₂B : L₂ ⊆ V_B := ball_subset_ball hs₂B.le
  have h₁B : L₁ ⊆ V_B := (ball_subset_ball hs₁₂.le).trans h₂B
  have h₀B : L₀ ⊆ V_B := (ball_subset_ball hs₀₁.le).trans h₁B
  have hTube : U_B ⊆ W := hTubeKeep.trans (inter_subset_left.trans hW'W)
  have hU₂ : U₂ ⊆ U_B := fun _ hp => ⟨hp.1,h₂B hp.2.1,hp.2.2⟩
  have hU₁ : U₁ ⊆ U_B := fun _ hp => ⟨hp.1,h₁B hp.2.1,hp.2.2⟩
  have hU₂N : U₂ ⊆ N := hU₂.trans (hTubeKeep.trans inter_subset_right)
  have hU₂W' : U₂ ⊆ W' := hU₂.trans (hTubeKeep.trans inter_subset_left)
  have hU₁W' : U₁ ⊆ W' := hU₁.trans (hTubeKeep.trans inter_subset_left)
  have hSkew (μ : MPt) (hμ : μ ∈ Ω'') (a : ℂ) (ha : a ∈ D') :
      g2IsTangentSkewOp U_B (B' μ a) := by
    have h := (hPsi a (hD'R ha) μ (hΩ''Ω hμ)).2.1
    exact ⟨restrict_symbol h.1 (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hTube,
      fun d q hq => h.2.1 d q (hTube hq),fun q hq => h.2.2 q ⟨hTube hq.1,hq.2⟩⟩
  have hDE' : f4FamilyIsAnalytic 1 (ball 0 R ×ˢ Ω) W (fun p : ℂ × MPt => B p.1 p.2) := hDE
  have hBHol (l : ℕ) : AnalyticOnNhd ℂ
      (fun p : (MPt × ℂ) × F1PhasePt => B' p.1.1 p.1.2 (1 - (l : ℤ)) p.2.1 p.2.2)
      ((Ω'' ×ˢ D') ×ˢ U_B) :=
    swap_time_and_parameter (hDE'.1.2.2.2.2 l).1 hD'R hΩ''Ω hTube
  have hBGe (Kμ : Set MPt) (Ka : Set ℂ) (KU : Set F1PhasePt)
      (hKμ : IsCompact Kμ) (hKμ' : Kμ ⊆ Ω'') (hKa : IsCompact Ka) (hKa' : Ka ⊆ D')
      (hKU : IsCompact KU) (hKU' : KU ⊆ U_B) :
      ∃ C A' : ℝ, f1DropHasUniformGevrey (Kμ ×ˢ Ka) KU
        (fun p => f1ToDrop 1 (B' p.1 p.2)) C A' := by
    let swap := fun p : MPt × ℂ => (p.2,p.1)
    have hC : IsCompact (swap '' (Kμ ×ˢ Ka)) :=
      (hKμ.prod hKa).image (continuous_snd.prodMk continuous_fst)
    have hC' : swap '' (Kμ ×ˢ Ka) ⊆ ball (0 : ℂ) R ×ˢ Ω := by
      rintro _ ⟨p,hp,rfl⟩
      exact ⟨hD'R (hKa' hp.2),hΩ''Ω (hKμ' hp.1)⟩
    obtain ⟨C,A',hM,hA',hG⟩ := hDE'.2 _ KU hC hC' hKU (hKU'.trans hTube)
    exact ⟨C,A',hM,hA',fun p hp => hG (swap p) (mem_image_of_mem swap hp)⟩
  have hMR (L : Set G1Q) (hL : L ∈ ({L₀,L₁,L₂} : Set (Set G1Q))) :
      IsOpen L ∧ L ⊆ A := by
    have hA : V_B ⊆ A := hVBA'.trans hA'A
    simp only [mem_insert_iff,mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl
    · exact ⟨isOpen_ball,h₀B.trans hA⟩
    · exact ⟨isOpen_ball,h₁B.trans hA⟩
    · exact ⟨isOpen_ball,h₂B.trans hA⟩
  have hRun' (μ : MPt) (hμ : μ ∈ Ω'') (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m N P) :
      f1ZIsAnalytic m U₂ (φ P) ∧ f1ZIsAnalytic m U₂ (ψ 0 μ P) ∧
      f1ZEqOn U₂ (ψ 0 μ P) (φ P) ∧
      (∀ a ∈ D', f1ZIsAnalytic m U₁ (ψ a μ P)) ∧
      (∀ l : ℕ, AnalyticOnNhd ℂ
        (fun p : ℂ × F1PhasePt => ψ p.1 μ P (m - (l : ℤ)) p.2.1 p.2.2) (D' ×ˢ U₁)) ∧
      (∀ a ∈ D', ∀ l : ℕ, ∀ pt ∈ U₁,
        deriv (fun u => ψ u μ P (m - (l : ℤ)) pt.1 pt.2) a =
          f1ZComm 1 m (B' μ a) (ψ a μ P) (m - (l : ℤ)) pt.1 pt.2) := by
    obtain ⟨hφ,hEq,hFam,hDiff⟩ := hRun μ (hΩ''Ω' hμ) m P hP
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (zero_lt_one.trans hR)
    exact ⟨restrict_symbol hφ (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hU₂W',
      restrict_symbol (eval_symbol_family hFam h0) (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hU₂W',
      fun d p hp => hEq d p (hU₂W' hp),
      fun a ha => restrict_symbol (eval_symbol_family hFam (hD'R ha))
        (isOpen_tube isOpen_ball) (isConic_tube _ _ _) hU₁W',
      fun l => ((hFam.1.2.2.2.2 l).1).mono (prod_mono hD'R hU₁W'),
      fun a ha l p hp => (hDiff a (hD'R ha) p (hU₁W' hp) (m-(l : ℤ))).deriv⟩
  obtain ⟨F,H,hActual,hZero,hLead,hSem⟩ := hEvolve MPt Ω'' D' L₀ L₁ L₂ V₀ V₁ V₂ V_B rB rB B'
    (fun μ a => χ a μ) (fun μ a => η a μ) (fun μ a => lam a μ) (fun μ a => J a μ)
    hΩ''o (convex_ball (0 : ℂ) r) hrB hrB hSkew hBHol hBGe hSmall
    (fun c => swap_time_and_parameter (hχa c).1 Subset.rfl Subset.rfl Subset.rfl)
    (fun c => swap_time_and_parameter (hχa c).2 Subset.rfl Subset.rfl Subset.rfl)
    (swap_time_and_parameter hLama Subset.rfl Subset.rfl Subset.rfl)
    (swap_time_and_parameter hJa Subset.rfl Subset.rfl Subset.rfl)
    hWide (ball_subset_ball hs₂₂.le) (fun μ hμ a ha => hCollar a ha μ hμ)
    N φ ψ M MInv hU₂N (hA'N L₂ isOpen_ball (h₂B.trans hVBA'))
    (fun L hL => hLocalM L (hMR L hL).1 (hMR L hL).2) hRun'
  refine ⟨r,Ω'',rB,s₀,s₁,s₂,χ,η,lam,J,F,H,hr,hrR,hΩ''o,hΩ''0,hΩ''Ω',
    hs₀,hs₀₁,hs₁₂,hs₂B,hVBA',hTubeKeep,hTubeXiXj,hSmall,hRead,hActual,hZero,hLead,hSem,?_⟩
  have hG2 := hTransport.2.2.1 MPt Ω'' D' L₀ L₁ L₂ V_B rB rB B'
    (fun μ a => χ a μ) (fun μ a => η a μ) (fun μ a => lam a μ) (fun μ a => J a μ)
    hΩ''o (convex_ball (0 : ℂ) r) hrB hrB hSkew hBHol hBGe hSmall
    (fun c => swap_time_and_parameter (hχa c).1 Subset.rfl Subset.rfl Subset.rfl)
    (fun c => swap_time_and_parameter (hχa c).2 Subset.rfl Subset.rfl Subset.rfl)
    (swap_time_and_parameter hLama Subset.rfl Subset.rfl Subset.rfl)
    (swap_time_and_parameter hJa Subset.rfl Subset.rfl Subset.rfl)
  dsimp only
  intro Vsrc hProj d v hv
  let τ := fun μ a => F μ a ∘ M
  let S := fun μ a m => g2TangentEvol (B' μ) (fun b => χ b μ) (fun b => η b μ)
    (fun b => lam b μ) (fun b => J b μ) m a
  let P := fun μ => h4CyclicModuleSymbolV1 (v μ)
  have hU₂Xi : U₂ ⊆ Xi := hU₂.trans (hTubeXiXj.trans inter_subset_left)
  have hU₂Xj : U₂ ⊆ Xj := hU₂.trans (hTubeXiXj.trans inter_subset_right)
  have hL₂Vsrc : L₂ ⊆ Vsrc := by
    intro q hq
    let p : F1PhasePt := (![0,q 0,q 1],![1,0,0])
    have hp : p ∈ U₂ := by
      refine ⟨by simp [p],?_,by simpa [p] using hrB,by simpa [p] using hrB,by simpa [p] using hrB⟩
      simpa [p,g1BaseQ,angular_eta] using hq
    have h := (hProj (hU₂Xj hp)).1
    simpa [p,h3BaseQ,angular_eta] using h
  have hv₂ := module_family_mono isOpen_ball hL₂Vsrc hv
  have hP := cyclic_lift_family_on_actual_parent hΩ''o hXj.1 hXj.2.1 hProj hv
  have hPTube := h4b2b_fam_mono hΩ''o Subset.rfl (isOpen_tube (rZ := rB) (rTh := rB) isOpen_ball)
    (isConic_tube L₂ rB rB) hU₂Xj hP
  have hPSrc := h4b2b_fam_mono hΩ''o Subset.rfl hNsrco hNsrcc inter_subset_right hP
  have hφPTime := hφE (D' ×ˢ Ω'') d (fun x => P x.2) (pad_time isOpen_ball hP)
  have hφPSlice := slice_time (mem_ball_self (zero_lt_one.trans hr) : (0 : ℂ) ∈ D') hΩ''o hφPTime
  have hφPTube := h4b2b_fam_mono hΩ''o Subset.rfl (isOpen_tube (rZ := rB) (rTh := rB) isOpen_ball)
    (isConic_tube L₂ rB rB) hU₂Xi hφPSlice
  have hSemi : h4IsOpModSemiOn Nsrc (h1SymbolCone L₂) (h1SymbolCone L₂)
      h4GermStdModAct h4GermStdModAct φ M :=
    hAₛsemi L₂ isOpen_ball (h₂B.trans (hVBboth.trans inter_subset_right))
  have hGen : opModIsAnalytic 0 (h1SymbolCone L₂) opModGen0 :=
    h4c2_opModGen0_analytic (h4c2_isOpen_opCone isOpen_ball)
      (fun _ hp => ⟨hp.2,fun c hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩)
  have hMG : opModIsAnalytic 0 (h1SymbolCone L₂) (M opModGen0) := hSemi.2.2.2.1 0 _ hGen
  have hInputAct := standard_action_family hA hB1 hUniform hΩ''o isOpen_ball hrB hrB
    hPTube (constant_module_family hGen (Ω := Ω''))
  have hOutAct := standard_action_family hA hB1 hUniform hΩ''o isOpen_ball hrB hrB
    hφPTube (constant_module_family hMG (Ω := Ω''))
  have hMact (μ : MPt) (hμ : μ ∈ Ω'') :
      opModEqOn (h1SymbolCone L₂) (M (v μ)) (h4GermStdModAct (φ (P μ)) (M opModGen0)) := by
    have hCyc := h4Hom_cyclic_lift hG1 hA isOpen_ball hrB hrB (hv₂.1 μ hμ)
      (h2_family_pointwise hPTube hμ)
    have hLoc := hSemi.1 d _ _ (hInputAct.1 μ hμ) (hv₂.1 μ hμ) hCyc
    have hS := hSemi.2.2.2.2 d 0 (P μ) opModGen0 (h2_family_pointwise hPSrc hμ) hGen
    exact fun k pt hp => (hLoc k pt hp).symm.trans (hS k pt hp)
  let m := fun μ => opModToH3Form d (M (v μ))
  have hMdrop (μ : MPt) (hμ : μ ∈ Ω'') (j : ℕ) (qt : G1ModPt) (hqt : qt ∈ g1ConeDom L₂) :
      m μ j qt.1 qt.2 =
        opModToH3Form d (h4GermStdModAct (φ (P μ)) (M opModGen0)) j qt.1 qt.2 :=
    hMact μ hμ (d - (j : ℤ)) ((qt.1 0,qt.1 1),qt.2) ((model_cone L₂ qt).mpr hqt)
  have hm : h4JointModuleFamilyV1 Ω'' L₂ d (fun μ => M (v μ)) := by
    refine ⟨fun μ hμ => hSemi.2.2.2.1 d _ (hv₂.1 μ hμ),?_,?_⟩
    · intro j
      exact (hOutAct.2.1 j).congr (hΩ''o.prod (isOpen_ball.prod isOpen_ne))
        (fun p hp => (hMdrop p.1 hp.1 j p.2 hp.2).symm)
    · intro Kμ Kqt hKμ hKμ' hKqt hKqt'
      obtain ⟨C,A,hC,hA',hest⟩ := hOutAct.2.2 Kμ Kqt hKμ hKμ' hKqt hKqt'
      refine ⟨C,A,hC,hA',fun μ hμ => ⟨hC,hA',?_⟩⟩
      intro j qt hqt
      change ‖m μ j qt.1 qt.2‖ ≤ _
      rw [hMdrop μ (hKμ' hμ) j qt (hKqt' hqt)]
      exact (hest μ hμ).2.2 j qt hqt
  obtain ⟨hSHol,hSGe⟩ := hG2.2.2.1 d m
    (fun μ hμ => initial_form_analytic (hm.1 μ hμ)) hm.2.1 hm.2.2
  let E := (MPt × ℂ) × G1ModPt
  let Q := (Ω'' ×ˢ D') ×ˢ g1ConeDom L₁
  let f (k : ℤ) (p : E) := τ p.1.1 p.1.2 (v p.1.1) k (p.2.1 0,p.2.1 1) p.2.2
  let g (k : ℤ) (p : E) :=
    opModOfH3Form d (S p.1.1 p.1.2 (m p.1.1)) k (p.2.1 0,p.2.1 1) p.2.2
  have hQo : IsOpen Q := (hΩ''o.prod isOpen_ball).prod (isOpen_ball.prod isOpen_ne)
  have hEq (k : ℤ) : EqOn (f k) (g k) Q := by
    intro p hp
    have h := (hActual p.1.1 hp.1.1 p.1.2 hp.1.2 d (v p.1.1) (hv₂.1 p.1.1 hp.1.1)).2.2.1
    exact h k ((p.2.1 0,p.2.1 1),p.2.2) ((model_cone L₁ p.2).mpr hp.2)
  refine ⟨hm,?_,?_,?_⟩
  · intro k
    have hg : AnalyticOnNhd ℂ (g k) Q := by
      by_cases hk : k ≤ d
      · simpa [g,opModOfH3Form,hk,angular_eta,S] using hSHol (d-k).toNat
      · simpa [g,opModOfH3Form,hk] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) Q)
    exact hg.congr hQo (hEq k).symm
  · intro Kμ Ka Kqt hKμ hKμ' hKa hKa' hKqt hKqt'
    obtain ⟨Ctime,hCtime,hKaC,hCtime',hRadial⟩ := compact_radial_hull hKa hKa'
    obtain ⟨C,A,hC,hA,hBounds⟩ := hSGe Kμ Ctime Kqt hKμ hKμ' hCtime hCtime' hRadial hKqt hKqt'
    refine ⟨C,A,hC,hA,fun p hp => ⟨hC,hA,?_⟩⟩
    intro j qt hqt
    have h := hEq (d-(j : ℤ)) (show (p,qt) ∈ Q from ⟨⟨hKμ' hp.1,hKa' hp.2⟩,hKqt' hqt⟩)
    have hdrop : (opModToH3Form d (τ p.1 p.2 (v p.1))) j qt.1 qt.2 = S p.1 p.2 (m p.1) j qt.1 qt.2 := by
      simpa [f,g,opModToH3Form,opModOfH3Form,angular_eta,
        show d - (j : ℤ) ≤ d by omega,
        show (d - (d - (j : ℤ))).toNat = j by omega] using h
    change ‖opModToH3Form d (τ p.1 p.2 (v p.1)) j qt.1 qt.2‖ ≤ _
    rw [hdrop]
    exact (hBounds p ⟨hp.1,hKaC hp.2⟩).2.2 j qt hqt
  · intro k p hp _ n _
    have he : f k =ᶠ[𝓝 p] g k := by
      filter_upwards [hQo.mem_nhds hp] with q hq
      exact hEq k hq
    exact ⟨(he.iteratedFDeriv ℂ n).eq_of_nhds,(he.iteratedFDeriv ℝ n).eq_of_nhds⟩

end ProjectiveTwistorEinsteinGerms.Cards
