module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_marked_germ_triple_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2b_invert_chosen_straight_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_actual_tau_germ_triple_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section GermShrink

open Set

private def T_h_3_given_germ_chart_shrink_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {V : Set H3ModQ} {rZ rθ : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (p : (ℂ × ℂ) × ℂ) (D : Set F1PhasePt) (E : Set ((ℂ × ℂ) × ℂ)),
    OpIsLocallyStandardModuleAtV2 O x →
    H1ChosenStraighteningV1 O x i p.1 V rZ rθ phase st iso isoInv →
    ∀ (P : H1ChosenStraighteningPhaseInverseV1 V rZ rθ phase)
      (K : H1ChosenStraighteningOperatorInverseV1 P st),
    OpModDomLiftsInto O x i P.U (h1SymbolCone V) → p ∈ h1SymbolCone V →
    IsOpen D → f1IsConic D → h1SymbolSkyLift O x i p ∈ D →
    IsOpen E → (∀ w ∈ E, w.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (w.1,c*w.2) ∈ E) → p ∈ E →
    ∃ (B : Set H3ModQ) (r : ℝ) (U : Set F1PhasePt),
      ∃ (A : H1SymbolStdChart O x i U (h1SymbolCone B) p)
        (S : H1ChosenStraighteningPhaseInverseV1 A.V A.rZ A.rTheta A.phase)
        (s : H1ChosenStraighteningOperatorInverseV1 S A.straight),
      A.V = B ∧ A.rZ = r ∧ A.rTheta = r ∧ A.phase = phase ∧ A.straight = st ∧
      A.iso = iso ∧ A.inv = isoInv ∧ S.U = U ∧ S.inv = P.inv ∧ s.inv = K.inv ∧
      H1ChosenStraighteningV1 O x i p.1 A.V A.rZ A.rTheta A.phase A.straight A.iso A.inv ∧
      U ⊆ P.U ∧ U ⊆ D ∧ h1SymbolCone B ⊆ E ∧
      OpModDomLiftsInto O x i U (h1SymbolCone B) ∧ p ∈ h1SymbolCone B

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

private lemma shrink_chosen_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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

private lemma shrink_chosen_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem shrink_chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem shrink_chosen_cone_module_eq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) :
    h1SymbolCone V = {p ∈ O.modDom x i | (![p.1.1, p.1.2] : H3ModQ) ∈ V} := by
  ext p
  constructor
  · intro hp
    exact ⟨hDom _ hp.1 p.2 hp.2, hp.1⟩
  · rintro ⟨hp, hq⟩
    exact ⟨hq, ((hStd.1 i).2 p hp).1⟩

private theorem shrink_chosen_contact_scale (y : P9Pt) (s t : ℂ) :
    ((f1ContactToPhase y s).1, t • (f1ContactToPhase y s).2) = f1ContactToPhase y (t * s) := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [f1ContactToPhase]; all_goals ring

private lemma h4c2_isOpen_opCone {V : Set H3ModQ} (hVo : IsOpen V) :
    IsOpen {pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V ∧ pt.2 ≠ 0} :=
  (hVo.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem chosen_small_tube {D : Set F1PhasePt} {V : Set H3ModQ}
    (hDo : IsOpen D) (hDc : f1IsConic D) (hVo : IsOpen V) {q : H3ModQ}
    (hVq : q ∈ V) (hq : h1ChosenStraighteningAxisV1 q 1 ∈ D) :
    ∃ r > 0, Metric.ball q r ⊆ V ∧ h3Tube (Metric.ball q r) r r ⊆ D := by
  obtain ⟨rD, hrD, hD⟩ := Metric.isOpen_iff.mp hDo _ hq
  obtain ⟨rV, hrV, hV⟩ := Metric.isOpen_iff.mp hVo _ hVq
  let r := min rD rV
  have hr : 0 < r := lt_min hrD hrV
  refine ⟨r, hr, (Metric.ball_subset_ball (min_le_right _ _)).trans hV, ?_⟩
  intro p hp
  have hdist : dist (p.1, (p.2 0)⁻¹ • p.2) (h1ChosenStraighteningAxisV1 q 1) < rD := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simpa [h1ChosenStraighteningAxisV1] using hp.2.2.1.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 0).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
      · have h := (norm_le_pi_norm (h3BaseQ p - q) 1).trans_lt
          (by simpa [Metric.mem_ball, dist_eq_norm] using hp.2.1)
        simpa [h3BaseQ, h1ChosenStraighteningAxisV1] using h.trans_le (min_le_left _ _)
    · rw [dist_eq_norm, pi_norm_lt_iff hrD]
      intro k
      fin_cases k
      · simp [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp.1, hrD]
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.1.trans_le (min_le_left _ _)
      · simpa [h1ChosenStraighteningAxisV1, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div] using
          hp.2.2.2.2.trans_le (min_le_left _ _)
  have hnorm := hD hdist
  have hscaled := hDc _ hnorm (p.2 0) hp.1
  change (p.1, p.2 0 • ((p.2 0)⁻¹ • p.2)) ∈ D at hscaled
  rwa [smul_smul, mul_inv_cancel₀ hp.1, one_smul] at hscaled

private def chosen_model_chart
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {q₀ : ℂ × ℂ} {V : Set H3ModQ} {rZ rΘ : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso inv : OpModSec → OpModSec}
    (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hChosen : H1ChosenStraighteningV1 O x i q₀ V rZ rΘ phase st iso inv)
    (S : H1ChosenStraighteningPhaseInverseV1 V rZ rΘ phase)
    (hL : OpModDomLiftsInto O x i S.U (h1SymbolCone V))
    (p : (ℂ × ℂ) × ℂ) (hp : p ∈ h1SymbolCone V) :
    H1SymbolStdChart O x i S.U (h1SymbolCone V) p := by
  obtain ⟨hV,_,_,hrZ,hrΘ,hDom,_,_,_,_,hAxis,hOp,hLoc⟩ := hChosen
  have hLaws := hLoc V hV Subset.rfl
  rw [← shrink_chosen_cone_module_eq hStd hDom] at hLaws
  refine ⟨V,rZ,rΘ,phase,st,iso,inv,hV,hrZ,hrΘ,hp,Subset.rfl,S.into_U,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q hq
    simpa [h1SymbolAxis,h1ChosenStraighteningAxisV1,h1SymbolSkyLift,h3BaseQ] using
      hAxis (h1ChosenStraighteningAxisV1 q 1) (shrink_chosen_axis_mem hq hrZ hrΘ one_ne_zero)
  · exact hOp S.U _ S.open_U S.conic_U hL.2.2.1
      (shrink_chosen_isOpen_h3Tube hV rZ rΘ) (shrink_chosen_isConic_h3Tube V rZ rΘ) Subset.rfl S.into_U
  · exact fun d a b ha hb he => (hLaws.1 d a b ha hb he).1
  · exact fun d a b ha hb => (hLaws.2.1 d a b ha hb).1
  · exact fun d c a ha => (hLaws.2.2.1 d c a ha).1
  · exact hLaws.2.2.2.1
  · exact hLaws.2.2.2.2.1
  · exact hLaws.2.2.2.2.2 S.U rZ rΘ hrZ le_rfl hrΘ le_rfl S.open_U S.conic_U hL.2.2.1 S.into_U

private theorem given_germ_chart_shrink_v1 : T_h_3_given_germ_chart_shrink_v1 := by
  intro ι O x i V rZ rθ phase st iso isoInv p D₀ E hStd hChosen S s hLift hp hD₀ hD₀c hRay₀ hE hEc hpE
  let q : H3ModQ := ![p.1.1, p.1.2]
  let W := h1SymbolCone V
  let D := h3Tube V rZ rθ ∩ phase ⁻¹' D₀
  have hCopy := hChosen
  obtain ⟨hV, _, _, hrZ, hrθ, hDom, hφA, hφInto, hφHom, hφL, hφAxis, hSt, hIso⟩ := hCopy
  have hTubeO := shrink_chosen_isOpen_h3Tube hV rZ rθ
  have hTubeC := shrink_chosen_isConic_h3Tube V rZ rθ
  have hDo : IsOpen D := hφA.continuousOn.isOpen_inter_preimage hTubeO hD₀
  have hDc : f1IsConic D := by
    intro z hz c hc
    refine ⟨hTubeC _ hz.1 c hc, ?_⟩
    change phase (z.1, c • z.2) ∈ D₀
    rw [hφHom z hz.1 c hc]
    exact hD₀c _ hz.2 c hc
  have hAxis := shrink_chosen_axis_mem hp.1 hrZ hrθ (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨t', ht', hφEq⟩ := hφAxis (h1ChosenStraighteningAxisV1 q 1) hAxis
  have hRay : h1ChosenStraighteningAxisV1 q 1 ∈ D := by
    refine ⟨hAxis.1, ?_⟩
    change phase (h1ChosenStraighteningAxisV1 q 1) ∈ D₀
    rw [hφEq]
    have hy : f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch i).1 (O.modPatch i).2 p.1) i) p.2 ∈ D₀ := hRay₀
    have h := hD₀c _ hy (t' / p.2) (div_ne_zero ht' hp.2)
    rw [shrink_chosen_contact_scale, div_mul_cancel₀ _ hp.2] at h
    exact h
  obtain ⟨r0, hr0, hB0, hD0⟩ := chosen_small_tube hDo hDc hV hp.1 hRay
  let Wang : Set H3ModQ := {u | ((u 0, u 1), p.2) ∈ E}
  have hWC : Continuous (fun u : H3ModQ => ((u 0, u 1), p.2)) :=
    ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk continuous_const
  have hWO : IsOpen Wang := hE.preimage hWC
  have hWq : q ∈ Wang := hpE
  obtain ⟨rW, hrW, hBW⟩ := Metric.isOpen_iff.mp hWO q hWq
  let r := min (min r0 rW) (min rZ rθ)
  have hr : 0 < r := lt_min (lt_min hr0 hrW) (lt_min hrZ hrθ)
  have hr0_le : r ≤ r0 := (min_le_left _ _).trans (min_le_left _ _)
  have hrW_le : r ≤ rW := (min_le_left _ _).trans (min_le_right _ _)
  have hRZ : r ≤ rZ := (min_le_right _ _).trans (min_le_left _ _)
  have hRθ : r ≤ rθ := (min_le_right _ _).trans (min_le_right _ _)
  let B := Metric.ball q r
  let W' := h1SymbolCone B
  let tube := h3Tube B r r
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBV : B ⊆ V := (Metric.ball_subset_ball hr0_le).trans hB0
  have hTD : tube ⊆ D := fun z hz => hD0
    ⟨hz.1, Metric.ball_subset_ball hr0_le hz.2.1, hz.2.2.1.trans_le hr0_le,
      hz.2.2.2.1.trans_le hr0_le, hz.2.2.2.2.trans_le hr0_le⟩
  have hTV : tube ⊆ h3Tube V rZ rθ := hTD.trans inter_subset_left
  have hTO := shrink_chosen_isOpen_h3Tube hBo r r
  have hTC := shrink_chosen_isConic_h3Tube B r r
  have hWD : W' ⊆ W := fun _ h => ⟨hBV h.1, h.2⟩
  have hWp : p ∈ W' := ⟨Metric.mem_ball_self hr, hp.2⟩
  have hWW : W' ⊆ E := by
    intro y hy
    let u : H3ModQ := ![y.1.1,y.1.2]
    have hW : u ∈ Wang := hBW (Metric.ball_subset_ball hrW_le hy.1)
    have hScale := (hEc ((y.1.1, y.1.2), p.2) hW).2
      (y.2 / p.2) (div_ne_zero hy.2 hp.2)
    rw [div_mul_cancel₀ _ hp.2] at hScale
    exact hScale
  let U' := S.U ∩ S.inv ⁻¹' tube
  have hUo : IsOpen U' := S.analytic.continuousOn.isOpen_inter_preimage S.open_U hTO
  have hUc : f1IsConic U' := by
    intro y hy c hc
    refine ⟨S.conic_U _ hy.1 c hc, ?_⟩
    change S.inv (y.1, c • y.2) ∈ tube
    rw [S.homogeneous _ hy.1 c hc]
    exact hTC _ hy.2 c hc
  have hUsub : U' ⊆ D₀ := by
    intro y hy
    rw [← S.right_inv y hy.1]
    exact (hTD hy.2).2
  let S' : H1ChosenStraighteningPhaseInverseV1 B r r phase :=
    ⟨U', S.inv, hUo, hUc, S.analytic.mono inter_subset_left,
      fun z hz => ⟨S.into_U (hTV hz), by change S.inv (phase z) ∈ tube; rw [S.left_inv z (hTV hz)]; exact hz⟩,
      fun _ hy => hy.2, fun z hz => S.left_inv z (hTV hz),
      fun z hz => S.right_inv z hz.1, fun z hz => S.homogeneous z hz.1⟩
  let s' : H1ChosenStraighteningOperatorInverseV1 S' st := {
    inv := s.inv
    forward := fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hMap =>
      s.forward U1 U2 hU1o hU1c (hU1s.trans inter_subset_left) hU2o hU2c (hU2s.trans hTV) hMap
    backward := fun U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hMap =>
      s.backward U1 U2 hU1o hU1c (hU1s.trans hTV) hU2o hU2c (hU2s.trans inter_subset_left) hMap
    left_inv := fun U1 hU1o hU1c hU1s => s.left_inv U1 hU1o hU1c (hU1s.trans inter_subset_left)
    right_inv := fun U2 hU2o hU2c hU2s => s.right_inv U2 hU2o hU2c (hU2s.trans hTV) }
  have hChosen' : H1ChosenStraighteningV1 O x i p.1 B r r phase st iso isoInv := by
    refine ⟨hBo, (convex_ball q r).isPreconnected, Metric.mem_ball_self hr, hr, hr,
      fun u hu => hDom u (hBV hu), hφA.mono hTV, fun z hz => hφInto (hTV hz),
      fun z hz => hφHom z (hTV hz), fun z hz => hφL z (hTV hz),
      fun z hz => hφAxis z ⟨hTV hz.1, hz.2⟩, ?_, ?_⟩
    · intro U1 U2 hU1o hU1c hU1s hU2o hU2c hU2s hMap
      exact hSt U1 U2 hU1o hU1c hU1s hU2o hU2c (hU2s.trans hTV) hMap
    · intro A hAo hAB
      have hOld := hIso A hAo (hAB.trans hBV)
      refine ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1, ?_⟩
      intro U r1 r2 hr1 hR1 hr2 hR2 hUo hUc hUst hMap
      exact hOld.2.2.2.2.2 U r1 r2 hr1 (hR1.trans hRZ) hr2 (hR2.trans hRθ)
        hUo hUc hUst hMap
  have hW'o : IsOpen W' := h4c2_isOpen_opCone hBo
  have hW'c : ∀ y ∈ W', y.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (y.1, c * y.2) ∈ W' :=
    fun _ h => ⟨h.2, fun c hc => ⟨h.1, mul_ne_zero hc h.2⟩⟩
  have hLift' : OpModDomLiftsInto O x i U' W' := by
    refine ⟨hUo, hUc, inter_subset_left.trans hLift.2.2.1, hW'o, hW'c,
      hWD.trans hLift.2.2.2.2.2.1, ?_⟩
    intro y hy
    let k : H3ModQ := ![y.1.1,y.1.2]
    have hChart := (hLift.2.2.2.2.2.2 y (hWD hy)).1
    refine ⟨hChart, ?_⟩
    have h := shrink_chosen_axis_mem hy.1 hr hr hy.2
    obtain ⟨u, hu, heq⟩ := hφAxis (h1ChosenStraighteningAxisV1 k y.2) ⟨hTV h.1, h.2⟩
    have hIn := S'.into_U h.1
    rw [heq] at hIn
    have hScale := hUc _ hIn (y.2 / u) (div_ne_zero hy.2 hu)
    rw [shrink_chosen_contact_scale, div_mul_cancel₀ _ hu] at hScale
    exact hScale

  let A := chosen_model_chart hStd hChosen' S' hLift' p hWp
  exact ⟨B,r,U',A,S',s',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hChosen',
    inter_subset_left,hUsub,hWW,hLift',hWp⟩

end GermShrink

section MarkedGermTriple

open Set Filter Metric
open scoped Topology Matrix

private abbrev contactProjection (q : F1PhasePt) : H2ContactPt :=
  p9ToH2Pt (f1PhaseToContact q)

private abbrev contactScale (y : H2ContactPt) (t : ℂ) : F1PhasePt :=
  f1ContactToPhase (h2ToP9Pt y) t

private def phaseWindow (D : Set H2ContactPt) : Set F1PhasePt :=
  f1ConicSector ∩ contactProjection ⁻¹' D

private def contactFoot (U : Set F1PhasePt) : Set H2ContactPt :=
  (fun y => contactScale y 1) ⁻¹' U

private theorem contact_contact_inverse (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (funext k; fin_cases k <;> rfl)

private theorem p9_contact_inverse (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  funext i
  fin_cases i <;> rfl

private theorem contact_phase_inverse (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private theorem phase_reconstruct (q : F1PhasePt) (hq : q ∈ f1ConicSector) :
    contactScale (contactProjection q) (q.2 0) = q := by
  simp only [contactScale, contactProjection, p9_contact_inverse]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k <;> rfl
  · have ht : q.2 0 ≠ 0 := hq
    fin_cases k <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ ht]

private theorem continuous_h2_p9 : Continuous h2ToP9Pt := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_fst
  · exact (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
  · exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
  · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)

private theorem continuous_p9_h2 : Continuous p9ToH2Pt :=
  (continuous_apply 0).prodMk
    ((continuous_pi fun k => by fin_cases k <;> exact continuous_apply _).prodMk
      (continuous_pi fun k => by fin_cases k <;> exact continuous_apply _))

private theorem continuous_contact_scale (t : ℂ) : Continuous (fun y => contactScale y t) := by
  have h (k : Fin 5) : Continuous (fun y => h2ToP9Pt y k) :=
    (continuous_apply k).comp continuous_h2_p9
  apply Continuous.prodMk
  · apply continuous_pi
    intro k
    fin_cases k
    · exact h 0
    · exact h 1
    · exact h 4
  · exact continuous_pi fun k => by
      fin_cases k
      · exact continuous_const
      · exact continuous_const.mul (h 2)
      · exact continuous_const.mul (h 3)

private theorem projection_continuous {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    ContinuousAt contactProjection q := by
  have hy (k : Fin 3) : ContinuousAt (fun w : F1PhasePt => w.1 k) q :=
    ((continuous_apply k).comp continuous_fst).continuousAt
  have hp (k : Fin 3) : ContinuousAt (fun w : F1PhasePt => w.2 k) q :=
    ((continuous_apply k).comp continuous_snd).continuousAt
  have h : ContinuousAt f1PhaseToContact q := by
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact hy 0
    · exact hy 1
    · exact (hp 1).div (hp 0) hq
    · exact (hp 2).div (hp 0) hq
    · exact hy 2
  exact continuous_p9_h2.continuousAt.comp h

private theorem phase_window_spec {D : Set H2ContactPt} (hD : IsOpen D) :
    IsOpen (phaseWindow D) ∧ f1IsConic (phaseWindow D) ∧ phaseWindow D ⊆ f1ConicSector := by
  have hs : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hπ : ContinuousOn contactProjection f1ConicSector := fun _ hq =>
    (projection_continuous hq).continuousWithinAt
  exact ⟨hπ.isOpen_inter_preimage hs hD, by
      intro q hq c hc
      refine ⟨mul_ne_zero hc hq.1,?_⟩
      have he : f1PhaseToContact (q.1,c • q.2) = f1PhaseToContact q := by
        funext k
        fin_cases k <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
      change p9ToH2Pt (f1PhaseToContact (q.1,c • q.2)) ∈ D
      rw [he]
      exact hq.2, fun _ hq => hq.1⟩

private theorem footprint_open {U : Set F1PhasePt} (hU : IsOpen U) : IsOpen (contactFoot U) :=
  hU.preimage (continuous_contact_scale 1)

private theorem lift_eval (J : H2ContactPt → H2ContactPt) (d : H2ContactPt → ℂ)
    (y : H2ContactPt) {t : ℂ} (ht : t ≠ 0) :
    h4CentralContactLiftV1 J d (contactScale y t) = contactScale (J y) ((d y)⁻¹*t) := by
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,
    contact_phase_inverse _ ht,contact_contact_inverse]
  rfl

private theorem lift_left {A : Set H2ContactPt} {J Inv : H2ContactPt → H2ContactPt}
    {d e : H2ContactPt → ℂ} (hI : LeftInvOn Inv J A) (hd : ∀ y ∈ A, d y ≠ 0)
    (hm : ∀ y ∈ A, e (J y) * d y = 1) :
    LeftInvOn (h4CentralContactLiftV1 Inv e) (h4CentralContactLiftV1 J d) (phaseWindow A) := by
  intro p hp
  have hp' := phase_reconstruct p hp.1
  have hdn := hd _ hp.2
  have hs := mul_ne_zero (inv_ne_zero hdn) (show p.2 0 ≠ 0 from hp.1)
  have he : e (J (contactProjection p)) ≠ 0 := by
    intro hzero
    have h := hm (contactProjection p) hp.2
    rw [hzero,zero_mul] at h
    exact zero_ne_one h
  have h := hm (contactProjection p) hp.2
  have hmul : (e (J (contactProjection p)))⁻¹ * ((d (contactProjection p))⁻¹*p.2 0) = p.2 0 := by
    field_simp [he,hdn]
    rw [h,one_mul]
  calc
    _ = h4CentralContactLiftV1 Inv e (h4CentralContactLiftV1 J d (contactScale (contactProjection p) (p.2 0))) :=
      congrArg (fun z => h4CentralContactLiftV1 Inv e (h4CentralContactLiftV1 J d z)) hp'.symm
    _ = _ := by rw [lift_eval J d _ hp.1,lift_eval Inv e _ hs,hI hp.2,hmul,hp']

private theorem lift_preimage {A : Set H2ContactPt} {B : Set F1PhasePt}
    {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hA : IsOpen A) (hB : IsOpen B) (hcB : f1IsConic B)
    (hJ : ContinuousOn J A) (hd : ContinuousOn d A) (hn : ∀ y ∈ A, d y ≠ 0) :
    IsOpen (phaseWindow A ∩ h4CentralContactLiftV1 J d ⁻¹' B) ∧
      f1IsConic (phaseWindow A ∩ h4CentralContactLiftV1 J d ⁻¹' B) := by
  have hWindow := phase_window_spec hA
  have hCont : ContinuousOn (h4CentralContactLiftV1 J d) (phaseWindow A) := by
    intro p hp
    have hJn : ContinuousAt J (contactProjection p) :=
      (hJ _ hp.2).continuousAt (hA.mem_nhds hp.2)
    have hdn : ContinuousAt d (contactProjection p) :=
      (hd _ hp.2).continuousAt (hA.mem_nhds hp.2)
    have h := (continuous_h2_p9.continuousAt.comp (hJn.comp (projection_continuous hp.1)))
    have ht : ContinuousAt (fun w : F1PhasePt => ((d (contactProjection w))⁻¹ * w.2 0)) p :=
      ((hdn.comp (projection_continuous hp.1)).inv₀ (hn _ hp.2)).mul
        (((continuous_apply 0).comp continuous_snd).continuousAt)
    have hy (k : Fin 5) : ContinuousAt (fun w : F1PhasePt => h2ToP9Pt (J (contactProjection w)) k) p :=
      ((continuous_apply k).continuousAt.comp h)
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro k
      fin_cases k
      · exact hy 0
      · exact hy 1
      · exact hy 4
    · exact continuousAt_pi.mpr fun k => by
        fin_cases k
        · exact ht
        · exact ht.mul (hy 2)
        · exact ht.mul (hy 3)
  refine ⟨hCont.isOpen_inter_preimage hWindow.1 hB,?_⟩
  intro p hp c hc
  have hs : f1PhaseToContact (p.1,c • p.2) = f1PhaseToContact p := by
    funext k
    fin_cases k <;> simp [f1PhaseToContact,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ hc]
  have he : h4CentralContactLiftV1 J d (p.1,c • p.2) =
      ((h4CentralContactLiftV1 J d p).1,c • (h4CentralContactLiftV1 J d p).2) := by
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp only [h4CentralContactLiftV1,f1ContactSymplect,hs]
      rfl
    · fin_cases k <;>
        simp [h4CentralContactLiftV1,f1ContactSymplect,hs,f1ContactToPhase,Pi.smul_apply,smul_eq_mul] <;> ring
  refine ⟨hWindow.2.1 _ hp.1 c hc,?_⟩
  change h4CentralContactLiftV1 J d (p.1,c • p.2) ∈ B
  rw [he]
  exact hcB _ hp.2 c hc

private theorem overlap_coords {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private theorem actual_edge_properties {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    let w := contactFoot (O.OOp i j)
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let b := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
    let c := O.cY i j ∘ h2ToP9Pt
    let e := O.cY j i ∘ h2ToP9Pt
    IsOpen w ∧ ContinuousOn g w ∧ ContinuousOn c w ∧ LeftInvOn b g w ∧
      ∀ y ∈ w, c y ≠ 0 ∧ e (g y) * c y = 1 := by
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  let w := contactFoot (O.OOp i j)
  have hW : IsOpen w := footprint_open (hO.1.2.1 i j).1
  have hMap : MapsTo h2ToP9Pt w (O.OY i j) := by
    intro y hy
    have hm := (hO.2.2.2.2.2.1 i j).1 hy
    rwa [contact_phase_inverse _ one_ne_zero] at hm
  have hC1 : ContinuousOn (O.phiY i j) (O.OY i j) := (hAt.2.2.2.1 i j).continuousOn
  have hC2 : ContinuousOn (O.cY i j) (O.OY i j) := (hC.1.1 i j).continuousOn
  refine ⟨hW,continuous_p9_h2.continuousOn.comp (hC1.comp continuous_h2_p9.continuousOn hMap)
    (mapsTo_univ _ _),hC2.comp continuous_h2_p9.continuousOn hMap,?_,?_⟩
  · intro y hy
    have h := hAt.2.2.2.2.2.1 i j _ (hMap hy)
    simp only [p9_contact_inverse,h,contact_contact_inverse]
  · intro y hy
    have h := hC.1.2.2 i j i _ (hMap hy) (hAt.2.2.2.2.1 i j (hMap hy))
    rw [hC.1.2.1 i _ ((hAt.2.1 i j).2 (hMap hy))] at h
    refine ⟨?_,by simpa only [Function.comp_apply,p9_contact_inverse] using h⟩
    intro hn
    change O.cY i j (h2ToP9Pt y) = 0 at hn
    rw [hn,mul_zero] at h
    exact zero_ne_one h

private theorem actual_edge_lift {ι : Type} (O : IndependentOperatorTuple ι) (i j : ι) :
    h4CentralContactLiftV1 (fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))) (O.cY i j ∘ h2ToP9Pt) =
      f1ContactSymplect (O.phiY i j) (O.cY i j) := by
  funext p
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,p9_contact_inverse]

private theorem central_lift_axis (J : H2ContactPt → H2ContactPt) (d : H2ContactPt → ℂ)
    (q : H3ModQ) (t : ℂ) (_ht : t ≠ 0) :
    h4CentralContactLiftV1 J d (h1ChosenStraighteningAxisV1 q t) =
      f1ContactToPhase (h2ToP9Pt (J (0,q,0))) ((d (0,q,0))⁻¹*t) := by
  have hContact :
      p9ToH2Pt (f1PhaseToContact (h1ChosenStraighteningAxisV1 q t)) = (0,q,0) := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · fin_cases i <;> rfl
    · fin_cases i <;> simp [h1ChosenStraighteningAxisV1,p9ToH2Pt,f1PhaseToContact]
  simp only [h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,hContact]
  rfl

private theorem conic_inter {A B : Set F1PhasePt} (ha : f1IsConic A) (hb : f1IsConic B) :
    f1IsConic (A ∩ B) := fun p hp c hc => ⟨ha p hp.1 c hc,hb p hp.2 c hc⟩

private theorem restrict_pair_shape {A E B : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    (hE : E ⊆ A) (ho : IsOpen E) (hc : f1IsConic E)
    (h : IsOpen (A ∩ f ⁻¹' B) ∧ f1IsConic (A ∩ f ⁻¹' B)) :
    IsOpen (E ∩ f ⁻¹' B) ∧ f1IsConic (E ∩ f ⁻¹' B) := by
  have he : E ∩ f ⁻¹' B = E ∩ (A ∩ f ⁻¹' B) := by
    ext p
    exact ⟨fun hp => ⟨hp.1,hE hp.1,hp.2⟩,fun hp => ⟨hp.1,hp.2.2⟩⟩
  rw [he]
  exact ⟨ho.inter h.1,conic_inter hc h.2⟩

private theorem footprint_contains {E : Set F1PhasePt}
    (hE : f1IsConic E) (hS : E ⊆ f1ConicSector) : E ⊆ phaseWindow (contactFoot E) := by
  intro p hp
  have hn := hS hp
  have hr := phase_reconstruct p hn
  have h := hE p hp (p.2 0)⁻¹ (inv_ne_zero hn)
  have he (y : H2ContactPt) (t c : ℂ) :
      ((contactScale y t).1, c • (contactScale y t).2) = contactScale y (c*t) := by
    refine Prod.ext rfl (funext ?_)
    intro k
    fin_cases k <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have hscale : (p.1,(p.2 0)⁻¹ • p.2) = contactScale (contactProjection p) 1 := by
    calc
      _ = ((contactScale (contactProjection p) (p.2 0)).1,
          (p.2 0)⁻¹ • (contactScale (contactProjection p) (p.2 0)).2) :=
        congrArg (fun q : F1PhasePt => (q.1,(p.2 0)⁻¹ • q.2)) hr.symm
      _ = contactScale (contactProjection p) ((p.2 0)⁻¹ * p.2 0) := he _ _ _
      _ = _ := congrArg (contactScale (contactProjection p)) (inv_mul_cancel₀ hn)
  rw [hscale] at h
  exact ⟨hn,h⟩

private theorem actual_edge_window {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    (hO : IsIndependentOperatorObjectV2 Lam O) (i j : ι) :
    let g := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let e := f1ContactSymplect (O.phiY j i) (O.cY j i)
    LeftInvOn e g (O.OOp i j) ∧
    ∀ (D B : Set F1PhasePt), D ⊆ O.OOp i j → IsOpen D → f1IsConic D →
      IsOpen B → f1IsConic B → IsOpen (D ∩ g ⁻¹' B) ∧ f1IsConic (D ∩ g ⁻¹' B) := by
  have hSect : O.OOp i j ⊆ f1ConicSector := (hO.1.2.1 i j).2.2.trans (hO.2.2.2.2.1 i).1
  have hFoot := footprint_contains (hO.1.2.1 i j).2.1 hSect
  obtain ⟨ho,hg,hc,hinv,hm⟩ := actual_edge_properties hO i j
  have hl := lift_left hinv (fun y hy => (hm y hy).1) (fun y hy => (hm y hy).2)
  rw [actual_edge_lift O i j,actual_edge_lift O j i] at hl
  refine ⟨fun p hp => hl (hFoot hp),?_⟩
  intro D B hD hoD hcD hoB hcB
  have h := lift_preimage ho hoB hcB hg hc (fun y hy => (hm y hy).1)
  rw [actual_edge_lift O i j] at h
  exact restrict_pair_shape (hD.trans hFoot) hoD hcD h

private theorem old_center_hits_other_ray {ι : Type} {O : IndependentOperatorTuple ι} {Lam : ℂ}
    {x : MPt} {b₁ b₂ : Bool} {u : H3ModQ} {i j : ι} (hO : IsIndependentOperatorObjectV2 Lam O)
    (G : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u i)
    (K : H4CentralLabelledSkyGraphV1 O x b₁ b₂ u j)
    {D : Set F1PhasePt} (hDc : f1IsConic D)
    (hD : h4CentralContactLiftV1 K.J K.d (h1ChosenStraighteningAxisV1 0 1) ∈ D) :
    f1ContactSymplect (O.phiY i j) (O.cY i j)
      (h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 0 1)) ∈ D := by
  let p := O.Q x b₁ b₂ (u 0,u 1)
  let yi := atlasCoord O.phiY p i
  let yj := atlasCoord O.phiY p j
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hC : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  obtain ⟨hyi,hyij⟩ := overlap_coords hAt
    (G.visible x G.center_W u G.center_old).1 (K.visible x K.center_W u K.center_old).1
  have hCne : O.cY i j yi ≠ 0 := by
    have hh := hC.1.2.2 i j i yi hyi (hAt.2.2.2.2.1 i j hyi)
    rw [hC.1.2.1 i _ ((hAt.2.1 i j).2 hyi)] at hh
    intro hzero
    rw [hzero,mul_zero] at hh
    exact zero_ne_one hh
  have hGne := (G.contact _ G.contact_center_new).1
  have hKne := (K.contact _ K.contact_center_new).1
  have hGJ : h2ToP9Pt (G.J (0 : H2ContactPt)) = yi := by rw [G.at_center,p9_contact_inverse]
  have hKJ : h2ToP9Pt (K.J (0 : H2ContactPt)) = yj := by rw [K.at_center,p9_contact_inverse]
  have hi : h4CentralContactLiftV1 G.J G.d (h1ChosenStraighteningAxisV1 0 1) =
      f1ContactToPhase yi ((G.d 0)⁻¹) := by
    have h := central_lift_axis G.J G.d 0 1 one_ne_zero
    change _ = f1ContactToPhase (h2ToP9Pt (G.J (0 : H2ContactPt))) ((G.d 0)⁻¹ * 1) at h
    simpa only [mul_one,hGJ] using h
  have hj : h4CentralContactLiftV1 K.J K.d (h1ChosenStraighteningAxisV1 0 1) =
      f1ContactToPhase yj ((K.d 0)⁻¹) := by
    have h := central_lift_axis K.J K.d 0 1 one_ne_zero
    change _ = f1ContactToPhase (h2ToP9Pt (K.J (0 : H2ContactPt))) ((K.d 0)⁻¹ * 1) at h
    simpa only [mul_one,hKJ] using h
  let t := (O.cY i j yi)⁻¹ * (G.d 0)⁻¹
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hCne) (inv_ne_zero hGne)
  rw [hi]
  have hE : f1ContactSymplect (O.phiY i j) (O.cY i j) (f1ContactToPhase yi ((G.d 0)⁻¹)) =
      f1ContactToPhase yj t := by
    simp only [f1ContactSymplect,contact_phase_inverse _ (inv_ne_zero hGne)]
    change f1ContactToPhase (O.phiY i j yi) ((O.cY i j yi)⁻¹ * (G.d 0)⁻¹) = f1ContactToPhase yj t
    have hh : O.phiY i j yi = yj := hyij
    rw [hh]
  rw [hE]
  have hh := hDc _ hD (t * K.d 0) (mul_ne_zero ht hKne)
  rw [hj] at hh
  have hs : ((f1ContactToPhase yj ((K.d 0)⁻¹)).1,
      (t * K.d 0) • (f1ContactToPhase yj ((K.d 0)⁻¹)).2) =
      f1ContactToPhase yj t := by
    refine Prod.ext rfl (funext ?_)
    intro k
    have hscalar : (t * K.d 0) * (K.d 0)⁻¹ = t := by rw [mul_assoc,mul_inv_cancel₀ hKne,mul_one]
    fin_cases k <;> simp [f1ContactToPhase,Pi.smul_apply,smul_eq_mul,← mul_assoc,hscalar]
  rwa [hs] at hh

private lemma chosen_isOpen_h3Tube {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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

private lemma chosen_isConic_h3Tube (V : Set H3ModQ) (rZ rTh : ℝ) :
    f1IsConic (h3Tube V rZ rTh) := fun _ hq c hc =>
  ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.1,
    by simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]; exact hq.2.2.2.2⟩

private theorem chosen_axis_mem {V : Set H3ModQ} {r rθ : ℝ} {q : H3ModQ} {t : ℂ}
    (hq : q ∈ V) (hr : 0 < r) (hrθ : 0 < rθ) (ht : t ≠ 0) :
    h1ChosenStraighteningAxisV1 q t ∈ h3Tube V r rθ ∩ h3Lambda0Set := by
  have hη : (![q 0, q 1] : H3ModQ) = q := funext fun j => by fin_cases j <;> rfl
  refine ⟨⟨ht, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, rfl, ht⟩⟩
  · change (![q 0, q 1] : H3ModQ) ∈ V
    simpa only [hη] using hq
  · change ‖(0 : ℂ)‖ < r
    simpa using hr
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ
  · change ‖(0 : ℂ) / t‖ < rθ
    simpa using hrθ

private theorem chosen_cone_module_eq {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i : ι} {V : Set H3ModQ} (hStd : OpIsLocallyStandardModuleAtV2 O x)
    (hDom : ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O.modDom x i) :
    h1SymbolCone V = {p ∈ O.modDom x i | (![p.1.1, p.1.2] : H3ModQ) ∈ V} := by
  ext p
  constructor
  · intro hp
    exact ⟨hDom _ hp.1 p.2 hp.2, hp.1⟩
  · rintro ⟨hp, hq⟩
    exact ⟨hq, ((hStd.1 i).2 p hp).1⟩

private theorem chosen_contact_scale (y : P9Pt) (s t : ℂ) :
    ((f1ContactToPhase y s).1, t • (f1ContactToPhase y s).2) = f1ContactToPhase y (t * s) := by
  refine Prod.ext rfl (funext ?_)
  intro j
  fin_cases j <;> simp [f1ContactToPhase]; all_goals ring

private theorem restrict_chosen
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι} {q₀ : ℂ × ℂ}
    {V V' : Set H3ModQ} {rZ rΘ rZ' rΘ' : ℝ}
    {phase : F1PhasePt → F1PhasePt} {st : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (h : H1ChosenStraighteningV1 O x i q₀ V rZ rΘ phase st iso isoInv)
    (hVs : V' ⊆ V) (hZs : rZ' ≤ rZ) (hΘs : rΘ' ≤ rΘ)
    (hVo : IsOpen V') (hVc : IsPreconnected V') (hV₀ : (![q₀.1,q₀.2] : H3ModQ) ∈ V')
    (hZ : 0 < rZ') (hΘ : 0 < rΘ') :
    H1ChosenStraighteningV1 O x i q₀ V' rZ' rΘ' phase st iso isoInv := by
  obtain ⟨_,_,_,_,_,hDom,hAna,hInto,hHom,hLiou,hAxis,hOp,hLaws⟩ := h
  have hTube : h3Tube V' rZ' rΘ' ⊆ h3Tube V rZ rΘ := fun _ hp =>
    ⟨hp.1,hVs hp.2.1,hp.2.2.1.trans_le hZs,hp.2.2.2.1.trans_le hΘs,hp.2.2.2.2.trans_le hΘs⟩
  refine ⟨hVo,hVc,hV₀,hZ,hΘ,(fun q hq => hDom q (hVs hq)),hAna.mono hTube,hInto.mono_left hTube,
    (fun p hp => hHom p (hTube hp)),(fun p hp => hLiou p (hTube hp)),
    (fun p hp => hAxis p ⟨hTube hp.1,hp.2⟩),?_,?_⟩
  · intro U W hUo hUc hU hWo hWc hW hMap
    exact hOp U W hUo hUc hU hWo hWc (hW.trans hTube) hMap
  · intro A hAo hAV
    have hA := hLaws A hAo (hAV.trans hVs)
    refine ⟨hA.1,hA.2.1,hA.2.2.1,hA.2.2.2.1,hA.2.2.2.2.1,?_⟩
    intro U r s hr hrs hs hss hUo hUc hU hMap
    exact hA.2.2.2.2.2 U r s hr (hrs.trans hZs) hs (hss.trans hΘs) hUo hUc hU hMap

private theorem map_angular_continuous {σ τ : P1P1Chart} {w : (ℂ × ℂ) × ℂ}
    (h1 : σ.1 ≠ τ.1 → w.1.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → w.1.2 ≠ 0) :
    ContinuousAt (fun p : (ℂ × ℂ) × ℂ => (p1p1Coord σ τ p.1,p.2)) w := by
  have hfst : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => p.1.1) w :=
    (continuous_fst.comp continuous_fst).continuousAt
  have hsnd : ContinuousAt (fun p : (ℂ × ℂ) × ℂ => p.1.2) w :=
    (continuous_snd.comp continuous_fst).continuousAt
  refine ContinuousAt.prodMk (ContinuousAt.prodMk ?_ ?_) continuous_snd.continuousAt
  · change ContinuousAt (fun p => if σ.1 = τ.1 then p.1.1 else (p.1.1)⁻¹) w
    by_cases he : σ.1 = τ.1
    · simpa [he] using hfst
    · simp only [he,ite_false]
      exact (continuousAt_inv₀ (h1 he)).comp (f := fun p : (ℂ × ℂ) × ℂ => p.1.1) hfst
  · change ContinuousAt (fun p => if σ.2 = τ.2 then p.1.2 else (p.1.2)⁻¹) w
    by_cases he : σ.2 = τ.2
    · simpa [he] using hsnd
    · simp only [he,ite_false]
      exact (continuousAt_inv₀ (h2 he)).comp (f := fun p : (ℂ × ℂ) × ℂ => p.1.2) hsnd

private theorem phase_ray_scaling (y : P9Pt) (z s : ℂ) :
    ((f1ContactToPhase y z).1,s • (f1ContactToPhase y z).2) = f1ContactToPhase y (s*z) :=
  chosen_contact_scale y z s

theorem S_h_3_actual_marked_germ_triple_v1_v1
    (hInvert : T_h_4c2b_invert_chosen_straight_v1)
    (hTriple : T_h_1_actual_tau_germ_triple_v1) :
    T_h_3_actual_marked_germ_triple_v1 := by
  have hShrink : T_h_3_given_germ_chart_shrink_v1 := given_germ_chart_shrink_v1
  classical
  intro ι Lam O x I D S p V rZ rΘ phase st iso isoInv hO hStd hA edge Φ ang hP hD3 hS3 hS2
  let ray := fun a => h1SymbolSkyLift O x (I a) (p a)
  have hRay (a) : ray a ∈ D a := ((hA a).1.2.2.2.2.2.2 _ (hA a).2.1).2
  have hpne (a) : (p a).2 ≠ 0 := ((hA a).1.2.2.2.2.1 _ (hA a).2.1).1
  let Rad := fun W : Set ((ℂ × ℂ) × ℂ) =>
    ∀ w ∈ W, w.2 ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → (w.1,z*w.2) ∈ W
  have hPick (a) (U₀ : Set F1PhasePt) (W₀ : Set ((ℂ × ℂ) × ℂ))
      (hUo : IsOpen U₀) (hUc : f1IsConic U₀) (hU0 : ray a ∈ U₀)
      (hWo : IsOpen W₀) (hWc : Rad W₀) (hW0 : p a ∈ W₀) :
      ∃ U W, U ⊆ U₀ ∧ W ⊆ W₀ ∧ OpModDomLiftsInto O x (I a) U W ∧ p a ∈ W ∧
        ∃ (A : H1SymbolStdChart O x (I a) U W (p a))
          (P : H1ChosenStraighteningPhaseInverseV1 A.V A.rZ A.rTheta A.phase)
          (_op : H1ChosenStraighteningOperatorInverseV1 P A.straight),
          H1ChosenStraighteningV1 O x (I a) (p a).1 A.V A.rZ A.rTheta A.phase A.straight A.iso A.inv ∧
          P.U = U ∧ h1SymbolCone A.V = W := by
    obtain ⟨V',r',θ',U',pInv,sInv,hVs,hRs,hΘs,hVo,hVc,hV0,hr',hθ',_,hU'o,hU'c,_,hLift,_,hPana,
      hPf,hPb,hPL,hPR,_,hPH,_,_,hSF,hSB,hSL,hSR,_⟩ :=
      hInvert (fun i => (hO.2.2.2.2.1 i).1) hStd (I a) (p a).1 (V a) (rZ a) (rΘ a) (phase a) (st a)
        (iso a) (isoInv a) (hA a).2.2
    let P : H1ChosenStraighteningPhaseInverseV1 V' r' θ' (phase a) :=
      ⟨U',pInv,hU'o,hU'c,hPana,hPf,hPb,hPL,hPR,hPH⟩
    let K : H1ChosenStraighteningOperatorInverseV1 P (st a) := ⟨sInv,hSF,hSB,hSL,hSR⟩
    have hS := restrict_chosen (hA a).2.2 hVs hRs hΘs hVo hVc hV0 hr' hθ'
    obtain ⟨B,_,U,A,R,J,hAB,_,_,_,_,_,_,hRU,_,_,hAST,_,hUU,hWW,hL,hp⟩ :=
      hShrink (p a) U₀ W₀ hStd hS P K hLift ⟨hV0,hpne a⟩ hUo hUc hU0 hWo hWc hW0
    exact ⟨U,h1SymbolCone B,hUU,hWW,hL,hp,A,R,J,hAST,hRU,congrArg h1SymbolCone hAB⟩
  have hNarrow (a b) (hab : edge a b) {Ta Tb : Set F1PhasePt} {Wa Wb : Set ((ℂ × ℂ) × ℂ)}
      (hTa : IsOpen Ta) (hTac : f1IsConic Ta) (hTaD : Ta ⊆ D a) (hTap : ray a ∈ Ta)
      (hTbo : IsOpen Tb) (hTbc : f1IsConic Tb) (hTbp : ray b ∈ Tb)
      (hWao : IsOpen Wa) (hWac : Rad Wa) (hWaS : Wa ⊆ S a) (hWap : p a ∈ Wa)
      (hWbo : IsOpen Wb) (hWbc : Rad Wb) (hWbp : p b ∈ Wb) :
      IsOpen (Ta ∩ Φ a b ⁻¹' Tb) ∧ f1IsConic (Ta ∩ Φ a b ⁻¹' Tb) ∧
      ray a ∈ Ta ∩ Φ a b ⁻¹' Tb ∧
      IsOpen (Wa ∩ ang a b ⁻¹' Wb) ∧ Rad (Wa ∩ ang a b ⁻¹' Wb) ∧
      p a ∈ Wa ∩ ang a b ⁻¹' Wb := by
    have h := hP a b hab
    have hp := (actual_edge_window hO (I a) (I b)).2 Ta Tb
      (hTaD.trans h.2.1) hTa hTac hTbo hTbc
    have hang : ContinuousOn (ang a b) Wa := by
      intro q hq
      have hq' := h.1.2.2.2.2.2.1 (hWaS hq)
      exact (map_angular_continuous hq'.2.1 hq'.2.2.1).continuousWithinAt
    refine ⟨hp.1,hp.2,⟨hTap,?_⟩,hang.isOpen_inter_preimage hWao hWbo,?_,⟨hWap,?_⟩⟩
    · obtain ⟨c,hc,he⟩ := h.2.2.2
      have hr := hTbc (ray b) hTbp (c / (p b).2) (div_ne_zero hc (hpne b))
      change Φ a b (ray a) ∈ Tb
      rw [he]
      change ((f1ContactToPhase _ (p b).2).1,(c/(p b).2) • (f1ContactToPhase _ (p b).2).2) ∈ Tb at hr
      rw [phase_ray_scaling,div_mul_cancel₀ _ (hpne b)] at hr
      exact hr
    · intro q hq
      refine ⟨(hWac _ hq.1).1,fun c hc => ⟨(hWac _ hq.1).2 c hc,?_⟩⟩
      exact (hWbc _ hq.2).2 c hc
    · change ang a b (p a) ∈ Wb
      exact h.2.2.1.symm ▸ hWbp
  have hAo (a) := (hA a).1.1
  have hAc (a) := (hA a).1.2.1
  have hSo (a) := (hA a).1.2.2.2.1
  have hSc (a) := (hA a).1.2.2.2.2.1
  have hSp (a) := (hA a).2.1
  obtain ⟨U₂,W₂,hU₂,hW₂,hL₂,hp₂,hA₂⟩ := hPick 2 (D 2) (S 2) (hAo 2) (hAc 2)
    (hRay 2) (hSo 2) (hSc 2) (hSp 2)
  let T₁ := D 1 ∩ Φ 1 2 ⁻¹' U₂
  let B₁ := S 1 ∩ ang 1 2 ⁻¹' W₂
  obtain ⟨hT₁,hT₁c,hT₁p,hB₁,hB₁c,hB₁p⟩ := hNarrow 1 2 (by decide) (hAo 1) (hAc 1)
    Subset.rfl (hRay 1) hL₂.1 hL₂.2.1 (hL₂.2.2.2.2.2.2 _ hp₂).2
    (hSo 1) (hSc 1) Subset.rfl (hSp 1) hL₂.2.2.2.1 hL₂.2.2.2.2.1 hp₂
  obtain ⟨U₁,W₁,hU₁,hW₁,hL₁,hp₁,hA₁⟩ := hPick 1 T₁ B₁ hT₁ hT₁c hT₁p hB₁ hB₁c hB₁p
  let T₀ := D 0 ∩ Φ 0 1 ⁻¹' U₁
  let B₀ := S 0 ∩ ang 0 1 ⁻¹' W₁
  obtain ⟨hT₀,hT₀c,hT₀p,hB₀,hB₀c,hB₀p⟩ := hNarrow 0 1 (by decide) (hAo 0) (hAc 0)
    Subset.rfl (hRay 0) hL₁.1 hL₁.2.1 (hL₁.2.2.2.2.2.2 _ hp₁).2
    (hSo 0) (hSc 0) Subset.rfl (hSp 0) hL₁.2.2.2.1 hL₁.2.2.2.2.1 hp₁
  let T₀' := T₀ ∩ Φ 0 2 ⁻¹' U₂
  let B₀' := B₀ ∩ ang 0 2 ⁻¹' W₂
  obtain ⟨hT₀',hT₀'c,hT₀'p,hB₀',hB₀'c,hB₀'p⟩ := hNarrow 0 2 (by decide) hT₀ hT₀c
    inter_subset_left hT₀p hL₂.1 hL₂.2.1 (hL₂.2.2.2.2.2.2 _ hp₂).2
    hB₀ hB₀c inter_subset_left hB₀p hL₂.2.2.2.1 hL₂.2.2.2.2.1 hp₂
  obtain ⟨U₀,W₀,hU₀,hW₀,hL₀,hp₀,hA₀⟩ := hPick 0 T₀' B₀' hT₀' hT₀'c hT₀'p hB₀' hB₀'c hB₀'p
  let U : Fin 3 → Set F1PhasePt := ![U₀,U₁,U₂]
  let W : Fin 3 → Set ((ℂ × ℂ) × ℂ) := ![W₀,W₁,W₂]
  have hD (a) : U a ⊆ D a := by
    fin_cases a
    · exact hU₀.trans (inter_subset_left.trans inter_subset_left)
    · exact hU₁.trans inter_subset_left
    · exact hU₂
  have hS (a) : W a ⊆ S a := by
    fin_cases a
    · exact hW₀.trans (inter_subset_left.trans inter_subset_left)
    · exact hW₁.trans inter_subset_left
    · exact hW₂
  have hL (a) : OpModDomLiftsInto O x (I a) (U a) (W a) := by
    fin_cases a
    · exact hL₀
    · exact hL₁
    · exact hL₂
  have hp (a) : p a ∈ W a := by
    fin_cases a
    · exact hp₀
    · exact hp₁
    · exact hp₂
  have hC (a) : ∃ (A : H1SymbolStdChart O x (I a) (U a) (W a) (p a))
      (P : H1ChosenStraighteningPhaseInverseV1 A.V A.rZ A.rTheta A.phase)
      (_op : H1ChosenStraighteningOperatorInverseV1 P A.straight),
      H1ChosenStraighteningV1 O x (I a) (p a).1 A.V A.rZ A.rTheta A.phase A.straight A.iso A.inv ∧
      P.U = U a ∧ h1SymbolCone A.V = W a := by
    fin_cases a
    · exact hA₀
    · exact hA₁
    · exact hA₂
  have hUMap (a b) (hab : edge a b) : MapsTo (Φ a b) (U a) (U b) := by
    have hh : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2 := by dsimp [edge] at hab; omega
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun _ h => (hU₀ h).1.2
    · exact fun _ h => (hU₀ h).2
    · exact fun _ h => (hU₁ h).2
  have hWMap (a b) (hab : edge a b) : MapsTo (ang a b) (W a) (W b) := by
    have hh : a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 2 := by dsimp [edge] at hab; omega
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun _ h => (hW₀ h).1.2
    · exact fun _ h => (hW₀ h).2
    · exact fun _ h => (hW₁ h).2
  have hPair (a b) (hab : edge a b) :
      OpModOvPair O x (I a) (I b) (W b) (W a) := by
    have h := (hP a b hab).1
    exact ⟨(hL b).2.2.2.1,(hL b).2.2.2.2.1,(hS b).trans h.2.2.1,
      (hL a).2.2.2.1,(hL a).2.2.2.2.1,(hS a).trans h.2.2.2.2.2.1,
      fun _ hp => hWMap a b hab hp⟩
  exact ⟨U,W,(fun a => ⟨hD a,hS a,hL a,hp a⟩),
    hTriple I U W p hO hStd hL hp hC
      (fun a b hab => ⟨hPair a b hab,(hD a).trans (hP a b hab).2.1,hUMap a b hab,(hP a b hab).2.2.2⟩)
      ((hD 0).trans hD3) ((hS 0).trans hS3) ((hS 2).trans hS2)⟩

end MarkedGermTriple

end ProjectiveTwistorEinsteinGerms.Cards
