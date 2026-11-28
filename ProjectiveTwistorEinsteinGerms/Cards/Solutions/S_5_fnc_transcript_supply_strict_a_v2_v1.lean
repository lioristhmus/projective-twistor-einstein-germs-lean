module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_fnc_transcript_supply_strict_a_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_v2_flat_base_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_strict_contact_multiplier_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_4_strict_step_tractor_affine_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_base_stage_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_fixed_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_light_stage_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_moser_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s1_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s4_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s5_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_s6_unconditional_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_tractor_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_trial_schouten_zero_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft3_trial_schouten_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft5_nine_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_fnc_transcript_supply_strict_a_v2` (Section 5, v2)
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Metric Matrix Filter
open scoped Topology BigOperators

private class SupplyHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_4_strict_v2_flat_base_v1 [h : SupplyHyp T_5_4_strict_v2_flat_base_v1] : T_5_4_strict_v2_flat_base_v1 := h.out
private abbrev C_5_7_strict_contact_multiplier_v1 [h : SupplyHyp T_5_7_strict_contact_multiplier_v1] : T_5_7_strict_contact_multiplier_v1 := h.out
private abbrev C_5_4_strict_step_tractor_affine_v2 [h : SupplyHyp T_5_4_strict_step_tractor_affine_v2] : T_5_4_strict_step_tractor_affine_v2 := h.out
private abbrev C_5_ft14_base_stage_v1 [h : SupplyHyp T_5_ft14_base_stage_v1] : T_5_ft14_base_stage_v1 := h.out
private abbrev C_5_ft14_fixed_presentation_v1 [h : SupplyHyp T_5_ft14_fixed_presentation_v1] : T_5_ft14_fixed_presentation_v1 := h.out
private abbrev C_5_ft14_light_stage_readout_v1 [h : SupplyHyp T_5_ft14_light_stage_readout_v1] : T_5_ft14_light_stage_readout_v1 := h.out
private abbrev C_5_ft14_step_jet_calculus_v1 [h : SupplyHyp T_5_ft14_step_jet_calculus_v1] : T_5_ft14_step_jet_calculus_v1 := h.out
private abbrev C_5_ft14_step_moser_graph_v1 [h : SupplyHyp T_5_ft14_step_moser_graph_v1] : T_5_ft14_step_moser_graph_v1 := h.out
private abbrev C_5_ft14_step_s1_unconditional_v1 [h : SupplyHyp T_5_ft14_step_s1_unconditional_v1] : T_5_ft14_step_s1_unconditional_v1 := h.out
private abbrev C_5_ft14_step_s4_unconditional_v1 [h : SupplyHyp T_5_ft14_step_s4_unconditional_v1] : T_5_ft14_step_s4_unconditional_v1 := h.out
private abbrev C_5_ft14_step_s5_unconditional_v1 [h : SupplyHyp T_5_ft14_step_s5_unconditional_v1] : T_5_ft14_step_s5_unconditional_v1 := h.out
private abbrev C_5_ft14_step_s6_unconditional_v1 [h : SupplyHyp T_5_ft14_step_s6_unconditional_v1] : T_5_ft14_step_s6_unconditional_v1 := h.out
private abbrev C_5_ft14_step_tractor_affine_v1 [h : SupplyHyp T_5_ft14_step_tractor_affine_v1] : T_5_ft14_step_tractor_affine_v1 := h.out
private abbrev C_5_ft14_trial_schouten_zero_v1 [h : SupplyHyp T_5_ft14_trial_schouten_zero_v1] : T_5_ft14_trial_schouten_zero_v1 := h.out
private abbrev C_5_ft3_trial_schouten_v1 [h : SupplyHyp T_5_ft3_trial_schouten_v1] : T_5_ft3_trial_schouten_v1 := h.out
private abbrev C_5_ft5_nine_density_v1 [h : SupplyHyp T_5_ft5_nine_density_v1] : T_5_ft5_nine_density_v1 := h.out
private abbrev C_5_ideal_calculus [h : SupplyHyp T_5_ideal_calculus] : T_5_ideal_calculus := h.out
private abbrev C_5_jet_coeff_basic [h : SupplyHyp T_5_jet_coeff_basic] : T_5_jet_coeff_basic := h.out
private abbrev C_5_jet_lift [h : SupplyHyp T_5_jet_lift] : T_5_jet_lift := h.out
private abbrev C_6_jet_trunc_lift [h : SupplyHyp T_6_jet_trunc_lift] : T_6_jet_trunc_lift := h.out
private abbrev C_6_jet_trunc_residue [h : SupplyHyp T_6_jet_trunc_residue] : T_6_jet_trunc_residue := h.out
private abbrev C_6_jet_trunc_truncate [h : SupplyHyp T_6_jet_trunc_truncate] : T_6_jet_trunc_truncate := h.out
private abbrev C_holo_osgood [h : SupplyHyp T_holo_osgood] : T_holo_osgood := h.out

/-! ### Section 1: Stage-shrinking, jet-algebra, and density-perturbation helpers -/

private theorem sft_lightConstBundle_analytic {M : ℕ} (C : GenerationStage M) :
    FT14LightBundleAnalytic C ft14LightConstBundle :=
  ⟨fun _ _ _ _ => ⟨analyticAt_const, fun _ _ => analyticAt_const⟩,
   fun _ _ _ _ => ⟨fun _ => analyticAt_const, analyticAt_const, analyticAt_const, analyticAt_const⟩⟩

private theorem sft_cubicGauge_mono [SupplyHyp T_5_ideal_calculus] {U V : Set P9Pt} (hU : IsOpen U) (hV : IsOpen V)
    (hsub : V ⊆ U) {f : P9Pt → ℂ} (hf : f ∈ k5CubicGauge U) :
    f ∈ k5CubicGauge V :=
  (C_5_ideal_calculus 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.1 3 f V hV hsub hf

private theorem sft_tube_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂) :
    k5Tube δ₁ r₁ ⊆ k5Tube δ₂ r₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hr, hz.2.2.2.2.trans_le hr⟩

private theorem sft_overlap_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂)
    (i j : K5Chart) :
    supplementTubeOverlap δ₁ r₁ i j ⊆ supplementTubeOverlap δ₂ r₂ i j := fun _ hz =>
  ⟨sft_tube_sub hδ hr hz.1, hz.2.1, sft_tube_sub hδ hr hz.2.2⟩

private theorem sft_stepRepair_shrink_next [SupplyHyp T_5_ideal_calculus] {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N}
    {O O' : Sec5StepOutput N}
    (h1 : Sec5StepRepair P a p previous O)
    (hzero : O'.zeroLift = O.zeroLift)
    (htrial : O'.trial = O.trial)
    (hdef : O'.next.trialDefect = O.next.trialDefect)
    (hopen_prev : ∀ i j, IsOpen (O.next.overlap i j))
    (hopen_new : ∀ i j, IsOpen (O'.next.overlap i j))
    (hch_sub : ∀ i, O'.next.chart i ⊆ O.next.chart i)
    (hov_sub : ∀ i j, O'.next.overlap i j ⊆ O.next.overlap i j) :
    Sec5StepRepair P a p previous O' := by
  obtain ⟨hunrep, hfin_t, hov_t, hrep_cg, hrep_coc, hlog_t, hpt_t, hch_t, hov_p, hch_p, hN0⟩ := h1
  obtain ⟨hu_sub, hu_log, hu_N0, hu_ind, hu_inv, hu_def⟩ := hunrep
  refine ⟨⟨fun i j => (hov_sub i j).trans (hzero ▸ hu_sub i j),
    fun i j hij z hz => hzero ▸ hu_log i j hij z (hov_sub j i hz),
    fun h0 => ⟨fun z hz => hzero ▸ (hu_N0 h0).1 z (hov_sub _ _ hz),
      fun z hz => hzero ▸ (hu_N0 h0).2 z (hov_sub _ _ hz)⟩,
    fun i j hij z hz q => hzero ▸ hu_ind i j hij z (hov_sub i j hz) q,
    fun i j z hz q => hzero ▸ hu_inv i j z (hov_sub i j hz) q,
    fun i j l x hx1 hx2 hx3 => by
      rw [hdef, hzero]
      exact hu_def i j l x (hov_sub i j hx1) (hov_sub i l hx2) (hov_sub j l hx3)⟩,
    htrial ▸ hfin_t,
    fun i j => (hov_sub i j).trans (htrial ▸ hov_t i j),
    fun i j => by
      rw [hdef]
      exact sft_cubicGauge_mono (hopen_prev j i) (hopen_new j i) (hov_sub j i) (hrep_cg i j),
    fun i j l z hz1 hz2 hw => by
      rw [hdef]
      exact hrep_coc i j l z (hov_sub i j hz1) (hov_sub i l hz2) (hov_sub j l hw),
    fun i j hij z hz => by
      rw [htrial, hzero, hdef]
      exact hlog_t i j hij z (hov_sub j i hz),
    fun i j hij z hz q => by
      rw [htrial] at hz ⊢
      exact hpt_t i j hij z hz q,
    fun i => (hch_sub i).trans (htrial ▸ hch_t i),
    fun i j => (hov_sub i j).trans (hov_p i j),
    fun i => (hch_sub i).trans (hch_p i),
    fun h0 i j hij => by
      rw [hzero]
      exact sft_cubicGauge_mono (hopen_prev j i) (hopen_new j i) (hov_sub j i)
        (hN0 h0 i j hij)⟩

private theorem sft_stepRepair_shrink_trial [SupplyHyp T_5_ideal_calculus] {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N}
    {zeroLift trial0 : GenerationStage (N + 1)}
    {D_trial : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    {chart' : K5Chart → Set P9Pt} {overlap' : K5Chart → K5Chart → Set P9Pt}
    {g' : K5Chart → MPt → K5Dir → JetAlgebra (N + 1)}
    (h1 : Sec5StepRepair P a p previous
      ⟨{ trial0 with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial0,
        sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hfin' : IsFiniteContactStage { trial0 with chart := chart', overlap := overlap', graph := g' })
    (hch_sub : ∀ i, chart' i ⊆ trial0.chart i)
    (hov_sub : ∀ i j, overlap' i j ⊆ trial0.overlap i j) :
    let trial' : GenerationStage (N + 1) :=
      { trial0 with chart := chart', overlap := overlap', graph := g' }
    Sec5StepRepair P a p previous
      ⟨{ trial' with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial',
        sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩ := by
  intro trial'
  obtain ⟨hunrep, hfin0, -, hrep_cg, hrep_coc, hlog_t, hpt_t, -, hov_p, hch_p, hN0⟩ := h1
  obtain ⟨hu_sub, hu_log, hu_N0, hu_ind, hu_inv, hu_def⟩ := hunrep
  refine ⟨⟨fun i j => (hov_sub i j).trans (hu_sub i j),
    fun i j hij z hz => hu_log i j hij z (hov_sub j i hz),
    fun h0 => ⟨fun z hz => (hu_N0 h0).1 z (hov_sub _ _ hz),
      fun z hz => (hu_N0 h0).2 z (hov_sub _ _ hz)⟩,
    fun i j hij z hz q => hu_ind i j hij z (hov_sub i j hz) q,
    fun i j z hz q => hu_inv i j z (hov_sub i j hz) q,
    fun i j l x hx1 hx2 hx3 => hu_def i j l x (hov_sub i j hx1) (hov_sub i l hx2) (hov_sub j l hx3)⟩,
    hfin',
    fun _ _ => Set.Subset.rfl,
    fun i j => sft_cubicGauge_mono (hfin0.2.1 j i).1 (hfin'.2.1 j i).1 (hov_sub j i) (hrep_cg i j),
    fun i j l z hz1 hz2 hw => hrep_coc i j l z (hov_sub i j hz1) (hov_sub i l hz2) (hov_sub j l hw),
    fun i j hij z hz => hlog_t i j hij z (hov_sub j i hz),
    fun i j hij z hz q => hpt_t i j hij z (hov_sub i j hz) q,
    fun _ => Set.Subset.rfl,
    fun i j => (hov_sub i j).trans (hov_p i j),
    fun i => (hch_sub i).trans (hch_p i),
    fun h0 i j hij =>
      sft_cubicGauge_mono (hfin0.2.1 j i).1 (hfin'.2.1 j i).1 (hov_sub j i) (hN0 h0 i j hij)⟩

private theorem sft_correctedAtlas_shrink_next [SupplyHyp T_5_ideal_calculus] {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {p : GenerationParam k} {N : ℕ} {previous : GenerationStage N}
    {zeroLift trial next0 : GenerationStage (N + 1)}
    {sch : (m : ℕ) → d5SymTF (m - 2)} {rec : (m : ℕ) → D5W m}
    {chart' : K5Chart → Set P9Pt} {overlap' : K5Chart → K5Chart → Set P9Pt}
    {g' : K5Chart → MPt → K5Dir → JetAlgebra (N + 1)}
    (h4 : Sec5StepCorrectedAtlasCore P a p previous
      ⟨{ next0 with trialSchouten := sch, trialRecord := rec },
        sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
        sec5JunkStage (N + 1), sec5JunkReadout⟩)
    (hfin' : IsFiniteContactStage { next0 with chart := chart', overlap := overlap', graph := g' })
    (hov_sub : ∀ i j, overlap' i j ⊆ next0.overlap i j) :
    let next' : GenerationStage (N + 1) :=
      { next0 with chart := chart', overlap := overlap', graph := g' }
    Sec5StepCorrectedAtlasCore P a p previous
      ⟨{ next' with trialSchouten := sch, trialRecord := rec },
        sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
        sec5JunkStage (N + 1), sec5JunkReadout⟩ := by
  intro next'
  obtain ⟨hsum, hlow, hfin0, hpt, hcg, hseed⟩ := h4
  refine ⟨fun i j hij z hz => hsum i j hij z (hov_sub j i hz),
    fun i j hij z hz n hn => hlow i j hij z (hov_sub j i hz) n hn,
    hfin',
    fun i j hij z hz q => hpt i j hij z (hov_sub i j hz) q,
    fun i j n => sft_cubicGauge_mono (hfin0.2.1 j i).1 (hfin'.2.1 j i).1 (hov_sub j i) (hcg i j n),
    fun h0 => ⟨fun z hz => (hseed h0).1 z (hov_sub _ _ hz),
      fun z hz => (hseed h0).2 z (hov_sub _ _ hz)⟩⟩

private theorem sft_jetLift_eq_sum [SupplyHyp T_5_jet_coeff_basic] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (C_5_jet_coeff_basic M).2.2.1 a k hk

private theorem sft_residue_jetCoeffLift (N : ℕ) (a : JetAlgebra N) :
    residue (N + 1) (jetCoeffLift N a) = residue N a := by
  unfold jetCoeffLift
  rw [residue_mk]
  have h := congrArg (residue N) (coefficientPolynomial_represents N a)
  rw [residue_mk] at h
  exact h

private theorem sft_jetCoeffLift_one [SupplyHyp T_5_jet_coeff_basic] [SupplyHyp T_5_jet_lift] (N : ℕ) :
    jetCoeffLift N (1 : JetAlgebra N) = 1 := by
  apply (C_5_jet_coeff_basic (N + 1)).2.2.2.2.2
  intro k _
  rw [(C_5_jet_lift N).2.1]
  have h1N : (1 : JetAlgebra N) = algebraMap ℂ (JetAlgebra N) 1 := (map_one _).symm
  have h1S : (1 : JetAlgebra (N + 1)) = algebraMap ℂ (JetAlgebra (N + 1)) 1 := (map_one _).symm
  rw [h1N, h1S, (C_5_jet_coeff_basic N).2.2.2.1, (C_5_jet_coeff_basic (N + 1)).2.2.2.1]

private theorem sft_jetTrunc_lift_succ_eq_restriction [SupplyHyp T_6_jet_trunc_lift] [SupplyHyp T_6_jet_trunc_truncate] (N : ℕ) (a : JetAlgebra (N + 1)) :
    jetTrunc N (fun ε => jetLift (N + 1) a ε) = restriction N a := by
  rw [← C_6_jet_trunc_truncate N (N + 1) (Nat.le_succ N),
    show (fun ε => jetLift (N + 1) a ε) = jetLift (N + 1) a from rfl,
    C_6_jet_trunc_lift (N + 1) a]

private theorem sft_residue_highestGenerator (N : ℕ) :
    residue (N + 1) (highestGenerator N) = 0 := by
  rw [highestGenerator, map_pow, residue_parameter, zero_pow (Nat.succ_ne_zero N)]

private theorem sft_density_zero_ne_zero_of_readout [SupplyHyp T_6_jet_trunc_residue] {M : ℕ} {C : GenerationStage M}
    {R : SourceStageReadout} (hSR : IsSourceStageReadout C R)
    {x : MPt} (hx : x ∈ ball (0 : MPt) R.pointRadius) : R.lift.density 0 x ≠ 0 := by
  obtain ⟨-, -, hRaw, -, -⟩ := hSR
  obtain ⟨-, hAux, -, hDen, -⟩ := hRaw
  have hDet : (R.lift.auxMetric 0 x).det ≠ 0 := (hAux x hx).1
  intro hd0
  have hzero : R.lift.auxMetric 0 x = 0 := by
    ext a b
    have hEq := congrArg (residue M) ((hDen x hx).2 a b)
    rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hd0] at hEq
    simpa using hEq
  rw [hzero] at hDet
  exact hDet Matrix.det_zero

private theorem sft_polyLift_analyticAt [SupplyHyp T_5_jet_coeff_basic] [SupplyHyp T_holo_osgood] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (0, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => sft_jetLift_eq_sum M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (f := fun l (p : ℂ × E) => jetCoeff M (f p.2) l * p.1 ^ l)
    (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    C_holo_osgood E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  have h1 : AnalyticAt ℂ (fun p : ℂ × E => jetCoeff M (f p.2) l) (0, z) :=
    AnalyticAt.comp (g := fun w : E => jetCoeff M (f w) l) (f := Prod.snd) hc analyticAt_snd
  exact h1.fun_mul (analyticAt_fst.pow l)

private theorem sft_grid_norm_le_one (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
    fin_cases j <;> fin_cases m <;> norm_num [nineDirectionGrid]

private theorem sft_trialDensityHyp [SupplyHyp T_5_ft14_step_jet_calculus_v1] [SupplyHyp T_5_ft5_nine_density_v1] [SupplyHyp T_6_jet_trunc_residue] {N : ℕ} (C : GenerationStage N) (R : SourceStageReadout)
    (trial : GenerationStage (N + 1)) {r_pt : ℝ}
    (hSR : IsSourceStageReadout C R) (hle : r_pt ≤ R.pointRadius) :
    FT14LightStageDensityHyp { trial with density := fun x => jetCoeffLift N (C.density x) }
      r_pt (ft4LiftedDensity C) := by
  intro x hx
  have hxR : x ∈ ball (0 : MPt) R.pointRadius := ball_subset_ball hle hx
  obtain ⟨hdA, hdT⟩ := C_5_ft5_nine_density_v1.2.2.2.2 hSR x hxR
  have hd0 : ft4LiftedDensity C 0 x = R.lift.density 0 x := by
    show jetLift (N + 1) (jetCoeffLift N (C.density x)) 0 = R.lift.density 0 x
    rw [C_5_ft14_step_jet_calculus_v1.1.1, sft_residue_jetCoeffLift]
    have hden := (hSR.2.2.1.2.2.2.1 x hxR).1
    have hres := congrArg (residue N) hden
    rwa [C_6_jet_trunc_residue] at hres
  refine ⟨hdA, ?_, hdT.symm⟩
  rw [hd0]
  exact sft_density_zero_ne_zero_of_readout hSR hxR

private theorem sft_jetTrunc_highest_mul [SupplyHyp T_5_ft14_step_jet_calculus_v1] [SupplyHyp T_5_jet_coeff_basic] [SupplyHyp T_6_jet_trunc_lift] (N : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    jetTrunc (N + 1) (fun ε => ε ^ (N + 1) * g ε) =
      highestGenerator N * algebraMap ℂ (JetAlgebra (N + 1)) (g 0) := by
  have hpow_lift : jetTrunc (N + 1) (fun ε : ℂ => ε ^ (N + 1)) = highestGenerator N := by
    have hlift : jetLift (N + 1) (highestGenerator N) = fun ε : ℂ => ε ^ (N + 1) := by
      funext ε
      rw [sft_jetLift_eq_sum]
      have hc : ∀ l : ℕ, jetCoeff (N + 1) (highestGenerator N) l = if l = N + 1 then 1 else 0 :=
        fun l => by
          rw [highestGenerator]
          exact (C_5_jet_coeff_basic (N + 1)).2.2.2.2.1 (N + 1) l le_rfl
      simp_rw [hc]
      rw [Finset.sum_eq_single (N + 1)]
      · simp
      · intro l _ hl; simp [hl]
      · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self (N + 1))) hm
    rw [← hlift, C_6_jet_trunc_lift]
  have hkill : highestGenerator N * parameter (N + 1) = 0 := by
    show parameter (N + 1) ^ (N + 1) * parameter (N + 1) = 0
    rw [← pow_succ]
    exact parameter_pow_succ (N + 1)
  have hpowA : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
  have hmul := C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.2.1 (N + 1) hpowA hg
  rw [hmul, hpow_lift]
  have hg_exp : jetTrunc (N + 1) g =
      ∑ l ∈ Finset.range (N + 2),
        algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g l) * parameter (N + 1) ^ l := by
    unfold jetTrunc jetTruncPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rfl
  rw [hg_exp, Finset.mul_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range (N + 1),
      highestGenerator N *
        (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
          parameter (N + 1) ^ (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      calc highestGenerator N *
            (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ (k + 1))
          = (algebraMap ℂ (JetAlgebra (N + 1)) (ampTaylorCoeff g (k + 1)) *
              parameter (N + 1) ^ k) * (highestGenerator N * parameter (N + 1)) := by
              rw [pow_succ]; ring
        _ = 0 := by rw [hkill, mul_zero]
  rw [hrest, zero_add, pow_zero, mul_one]
  simp [ampTaylorCoeff]

private theorem sft_metricPair_line (x₀ k : MPt) (t : ℂ) :
    metricPair FixedTangent.metric (x₀ + t • k) (x₀ + t • k) =
      metricPair FixedTangent.metric x₀ x₀ +
        2 * metricPair FixedTangent.metric x₀ k * t +
        metricPair FixedTangent.metric k k * t ^ 2 := by
  have heq : ∀ u v : MPt, metricPair FixedTangent.metric u v =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * u a * v b := fun u v => by
    simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [heq, heq, heq, heq]
  have hsplit : ∀ a b : Index,
      FixedTangent.metric a b * (x₀ + t • k) a * (x₀ + t • k) b =
        FixedTangent.metric a b * x₀ a * x₀ b +
          (FixedTangent.metric a b * x₀ a * k b + FixedTangent.metric a b * k a * x₀ b) * t +
          FixedTangent.metric a b * k a * k b * t ^ 2 := fun a b => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsym : (∑ a : Index, ∑ b : Index, FixedTangent.metric a b * k a * x₀ b) =
      ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * x₀ a * k b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [FixedTangent.metric_symmetric b a]; ring
  simp_rw [Finset.sum_add_distrib]
  rw [hsym]
  ring

private theorem sft_metricPair_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E → MPt} {p : E} (hx : ∀ a : Index, AnalyticAt ℂ (fun v => x v a) p) :
    AnalyticAt ℂ (fun v => metricPair FixedTangent.metric (x v) (x v)) p := by
  have heq : (fun v => metricPair FixedTangent.metric (x v) (x v)) =
      fun v => ∑ a : Index, ∑ b : Index, FixedTangent.metric a b * x v a * x v b := funext fun v => by
    simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [heq]
  exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ fun b _ =>
      (analyticAt_const.fun_mul (hx a)).fun_mul (hx b)

private theorem sft_nextDensityHyp [SupplyHyp T_5_ft14_step_jet_calculus_v1] [SupplyHyp T_5_jet_coeff_basic] [SupplyHyp T_6_jet_trunc_lift] {N : ℕ} (next : GenerationStage (N + 1))
    {r_pt : ℝ} (den_pre : MPt → JetAlgebra (N + 1)) (d_pre : ℂ → MPt → ℂ) (c_corr : ℂ)
    (hPre : FT14LightStageDensityHyp { next with density := den_pre } r_pt d_pre) :
    FT14LightStageDensityHyp
      { next with
        density := fun x =>
          den_pre x + highestGenerator N * algebraMap ℂ _
            (c_corr * metricPair FixedTangent.metric x x) }
      r_pt
      (fun ε x => d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)) := by
  intro x hx
  obtain ⟨hdA, hd0, hdT⟩ := hPre x hx
  have hquadA : AnalyticAt ℂ (fun p : ℂ × MPt => c_corr * metricPair FixedTangent.metric p.2 p.2)
      (0, x) :=
    analyticAt_const.fun_mul (sft_metricPair_analyticAt fun b =>
      AnalyticAt.comp (g := fun y : MPt => y b) (f := Prod.snd)
        ((ContinuousLinearMap.proj b : MPt →L[ℂ] ℂ).analyticAt x) analyticAt_snd)
  have htermA : AnalyticAt ℂ (fun p : ℂ × MPt =>
      p.1 ^ (N + 1) * (c_corr * metricPair FixedTangent.metric p.2 p.2)) (0, x) :=
    (analyticAt_fst.pow (N + 1)).fun_mul hquadA
  refine ⟨hdA.fun_add htermA, ?_, ?_⟩
  · simp only [zero_pow (Nat.succ_ne_zero N), zero_mul, add_zero]
    exact hd0
  · have h1 : AnalyticAt ℂ (fun ε => d_pre ε x) 0 :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun ε : ℂ => (ε, x)) hdA
        (analyticAt_id.prod analyticAt_const)
    have h2 : AnalyticAt ℂ (fun ε =>
        ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)) 0 :=
      (analyticAt_id.pow (N + 1)).fun_mul analyticAt_const
    show den_pre x + highestGenerator N * algebraMap ℂ _
        (c_corr * metricPair FixedTangent.metric x x) =
      jetTrunc (N + 1) (fun ε => d_pre ε x +
        ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x))
    rw [C_5_ft14_step_jet_calculus_v1.1.2.2.2.2.2.1 (N + 1) h1 h2,
      sft_jetTrunc_highest_mul N (g := fun _ => c_corr * metricPair FixedTangent.metric x x)
        analyticAt_const,
      ← hdT]

private theorem sft_canonicalReadout_change_density [SupplyHyp T_5_ft14_step_jet_calculus_v1] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (den_pre den_next : MPt → JetAlgebra (N + 1))
    (d_pre d_next : ℂ → MPt → ℂ) (B : FT14LightRawBundle) (R_base : SourceStageReadout)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hDen_pre : FT14LightStageDensityHyp { next with density := den_pre } r_pt d_pre)
    (hCan : FT14CanonicalReadoutData { next with density := den_next } r_pt r_dir ρ₀ d_next B R_base) :
    let before0 : GenerationStage (N + 1) := { next with density := den_pre }
    let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
    let K_base : SourceStageReadout :=
      { R_base with lift := { R_base.lift with density := d_pre, rawMetric := g_pre } }
    FT14CanonicalReadoutData before0 r_pt r_dir ρ₀ d_pre B K_base := by
  intro before0 g_pre K_base
  have hJC := C_5_ft14_step_jet_calculus_v1
  have hCan0 := hCan
  obtain ⟨hpr, hdr, hdom, hgr, _, haux, _, hraw, hrd, hSR, hAn, _, _, hhit0, hpt0, hfun⟩ := hCan
  obtain ⟨hr_pos, hd_gt, hInc, hAnRaw, hPt⟩ := hSR
  obtain ⟨hG, hNine, hAct, _, _, hRay⟩ := hInc
  obtain ⟨hAnG, hAnProj, hAnAux, hAnRay, hAnBase, hAnOv, hAnCh⟩ := hAn
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  refine ⟨hpr, hdr, hdom, hgr, rfl, haux, rfl, hraw, hrd, ?_, ?_, ?_, ?_, hhit0, hpt0, hfun⟩
  · refine ⟨hr_pos, hd_gt, ⟨hG, hNine, hAct, ?_, fun _ _ _ _ => rfl, hRay⟩, ?_, hPt⟩
    · intro x hx
      rw [hpr] at hx
      obtain ⟨hdA, hd0, hdT⟩ := hDen_pre x hx
      refine ⟨hdT, fun a b => ?_⟩
      have hd_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), d_pre ε x ≠ 0 :=
        (AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun ε : ℂ => (ε, x)) hdA
          (analyticAt_id.prod analyticAt_const)).continuousAt.eventually_ne hd0
      refine hJC.1.2.1 (N + 1) (hd_ev.mono fun ε hε => ?_)
      show R_base.lift.auxMetric ε x a b = d_pre ε x ^ 2 * g_pre ε x a b
      rw [haux]
      dsimp only [g_pre, ft5RawOfAux, Matrix.smul_apply, smul_eq_mul]
      field_simp [hε]
    · intro x hx
      rw [hpr] at hx
      obtain ⟨hdA, hd0, _⟩ := hDen_pre x hx
      refine ⟨hdA, fun a b => ?_⟩
      have hauxA : AnalyticAt ℂ (fun p : ℂ × MPt =>
          trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) p.1 p.2 a b)
          (0, x) := by
        rw [← haux]
        exact hAnAux x (by rw [hpr]; exact hx) a b
      exact ((hdA.pow 2).fun_inv (pow_ne_zero 2 hd0)).fun_mul hauxA
  · refine ⟨hAnG, hAnProj, hAnAux, hAnRay, fun i z hz => ⟨(hAnBase i z hz).1, ?_⟩, hAnOv, hAnCh⟩
    have hz_ch : z ∈ next.chart i := by
      rcases hz with (h1 | h1) | h2
      · exact h1
      · rw [Set.mem_iUnion] at h1
        obtain ⟨j, hj⟩ := h1
        exact (hGraph.1.2.1 i j).2 hj
      · rw [Set.mem_iUnion] at h2
        obtain ⟨j, w, hw, heq⟩ := h2
        rw [hraw] at heq
        have heq' : z = k5Transition j i w := heq.trans (hres_pt.2 j i w hw)
        have hres_w : (fun q => residue (N + 1) (next.point j i w q)) = k5Transition j i w := by
          rw [← hres_pt.2 j i w hw]
          funext q
          exact (hJC.1.1 (N + 1) _).symm
        have hmem : k5Transition j i w ∈ next.overlap i j := by
          rw [← hres_w]
          exact (hGraph.1.2.2.2.2.2.1 j i w hw).1
        rw [heq']
        exact (hGraph.1.2.1 i j).2 hmem
    have hpt_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt := by
      rw [hpt0 i z hz_ch]
      have hbd := (hGraph.2.2.2.2.2.2.2.2.2.2.1 i z hz_ch).2.2
      rw [mem_ball_zero_iff]
      have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
      nlinarith [norm_nonneg (ft2RayDir i z)]
    exact (hDen_pre _ hpt_in).1
  · intro ε x a b
    dsimp only [K_base, g_pre, ft5RawOfAux, Matrix.smul_apply, smul_eq_mul]
    rw [hJC.2.2.1]
  · intro x hx hd1
    dsimp only [K_base, g_pre, ft5RawOfAux]
    rw [hd1, inv_one, one_smul, ← haux]
    exact hJC.2.2.2.2.2.2.1 { next with density := den_next } d_next B R_base hGraph hCan0 hx

private theorem sft_defect_invariant_etaQuad [SupplyHyp T_5_ft14_step_jet_calculus_v1] [SupplyHyp T_5_jet_coeff_basic] [SupplyHyp T_6_jet_trunc_lift] [SupplyHyp T_6_jet_trunc_residue] {N : ℕ} {P : GenerationPresentation}
    (next : GenerationStage (N + 1)) {r_pt r_dir ρ₀ : ℝ}
    (den_pre den_next : MPt → JetAlgebra (N + 1))
    (d_pre : ℂ → MPt → ℂ) (c_corr : ℂ)
    (R_base : SourceStageReadout)
    (B_pre B_next : FT14LightRawBundle)
    (hP : IsGenerationPresentation P)
    (hGraph : FT14LightStageGraphHyp P next r_pt r_dir ρ₀)
    (hDen_pre : FT14LightStageDensityHyp { next with density := den_pre } r_pt d_pre)
    (hCan : FT14CanonicalReadoutData { next with density := den_next } r_pt r_dir ρ₀
      (fun ε x => d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x))
      ft14LightConstBundle R_base)
    (hc_eq : B_next.c = B_pre.c)
    (hc_ana : ∀ i j, ∀ z ∈ next.overlap i j,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => B_pre.c v.1 i j v.2) (0, z) ∧
      B_pre.c 0 i j z = k5Multiplier i j z)
    (hDef_pre :
      let K_base : SourceStageReadout :=
        { R_base with lift := { R_base.lift with
            density := d_pre,
            rawMetric := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre } }
      let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
      ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
        jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) = 0) :
    let R_next := ft14LightRebundle B_next (ft4PolyTransition next.point) R_base
    ∀ i j, ∀ z ∈ next.overlap i j, ∀ q : Fin 2,
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect R_next.lift ε i j z q) = 0 := by
  intro R_next i j z hz q
  have hJC := C_5_ft14_step_jet_calculus_v1
  let d_next : ℂ → MPt → ℂ := fun ε x =>
    d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)
  let K_base : SourceStageReadout :=
    { R_base with lift := { R_base.lift with
        density := d_pre,
        rawMetric := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre } }
  let K := ft14LightRebundle B_pre (ft4PolyTransition next.point) K_base
  have hρ₀ : 0 < ρ₀ := hGraph.2.2.2.2.2.2.2.2.2.1
  have hz_ch : z ∈ next.chart i := (hGraph.1.2.1 i j).2 hz
  have hres_pt := hJC.2.2.2.1 next hP hGraph.1 hGraph.2.1 hGraph.2.2.2.1 hGraph.2.2.2.2.2.1
  have hw_k5 : z ∈ k5Overlap i j := hres_pt.1 i j z hz
  have hφ0 : ft4PolyTransition next.point 0 i j z = k5Transition i j z := hres_pt.2 i j z hz
  have hw_ch : k5Transition i j z ∈ next.chart j := by
    have hres_w : (fun m => residue (N + 1) (next.point i j z m)) = k5Transition i j z := by
      rw [← hφ0]
      funext m
      exact (hJC.1.1 (N + 1) _).symm
    have hmem : k5Transition i j z ∈ next.overlap j i := by
      rw [← hres_w]
      exact (hGraph.1.2.2.2.2.2.1 i j z hz).1
    exact (hGraph.1.2.1 j i).2 hmem
  have hw_base : ft4PolyTransition next.point 0 i j z ∈ readoutRayBase next R_base j := by
    right; rw [Set.mem_iUnion]; refine ⟨i, ?_⟩
    show ∃ w ∈ next.overlap i j, ft4PolyTransition next.point 0 i j z =
      match R_base.lift.raw 0 with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j w
    refine ⟨z, hz, ?_⟩
    simp only [hCan.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
  have hφA : AnalyticAt ℂ (fun ε => ft4PolyTransition next.point ε i j z) 0 :=
    AnalyticAt.pi fun m => by
      have hpt := hCan.2.2.2.2.2.2.2.2.2.1.2.2.2.2 i j z hz m
      rw [hCan.2.2.2.2.2.2.2.1] at hpt
      exact AnalyticAt.comp (g := fun p : ℂ × P9Pt => ft4PolyTransition next.point p.1 i j p.2 m)
        (f := fun ε : ℂ => (ε, z)) hpt.1 (analyticAt_id.prod analyticAt_const)
  have hxiA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ => R_base.lift.rayPoint v.1 i z v.2 a) (0, 0) :=
    fun a => (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) 0
      (by rw [hCan.2.2.1]; exact mem_ball_self hρ₀)).1 a
  have hxjA : ∀ a : Index, AnalyticAt ℂ (fun v : ℂ × ℂ =>
      R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2 a) (0, 0) := fun a =>
    AnalyticAt.comp (g := fun u : ℂ × P9Pt × ℂ => R_base.lift.rayPoint u.1 j u.2.1 u.2.2 a)
      (f := fun v : ℂ × ℂ => (v.1, ft4PolyTransition next.point v.1 i j z, v.2))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 j _ hw_base).1 a)
      (analyticAt_fst.prod ((AnalyticAt.comp (g := fun ε => ft4PolyTransition next.point ε i j z)
        (f := Prod.fst) hφA analyticAt_fst).prod analyticAt_snd))
  have hτA : AnalyticAt ℂ (fun ε => R_base.lift.hitTime ε i j z) 0 :=
    (hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 i j z hz).1
  have hτ0 : R_base.lift.hitTime 0 i j z = ft2HitTime i j z :=
    hCan.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i j z hz
  have hτ0_in : R_base.lift.hitTime 0 i j z ∈ ball (0 : ℂ) ρ₀ := by
    rw [hτ0, mem_ball_zero_iff]; exact hGraph.2.2.2.2.2.2.2.2.2.2.2 i j z hz
  have hFA : ∀ r s : Fin 2, AnalyticAt ℂ
      (fun ε => R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z r s) 0 := fun r s =>
    AnalyticAt.comp (g := fun v : ℂ × ℂ => R_base.lift.fundamental v.1 i v.2 z r s)
      (f := fun ε => (ε, R_base.lift.hitTime ε i j z))
      ((hCan.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 i z (Or.inl hz_ch) _
        (by rw [hCan.2.2.1]; exact hτ0_in)).2.2.1 r s) (analyticAt_id.prod hτA)
  have hcA : AnalyticAt ℂ (fun ε => B_pre.c ε i j z) 0 :=
    AnalyticAt.comp (g := fun v : ℂ × P9Pt => B_pre.c v.1 i j v.2) (f := fun ε : ℂ => (ε, z))
      (hc_ana i j z hz).1 (analyticAt_id.prod analyticAt_const)
  let f : MPt → ℂ := fun x => c_corr * metricPair FixedTangent.metric x x
  let L_f : RawSourceOpticalLift := { K.lift with density := fun _ x => f x }
  have hdef_split : (fun ε => finiteSourceOpticalDefect R_next.lift ε i j z q) =ᶠ[𝓝 (0 : ℂ)]
      fun ε => finiteSourceOpticalDefect K.lift ε i j z q +
        ε ^ (N + 1) * finiteSourceOpticalDefect L_f ε i j z q := by
    have hx0_i_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt :=
      (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hz_ch (mem_ball_self hρ₀)).2
    have hx0_j_in : R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt := by
      rw [hφ0]
      exact (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hw_ch (mem_ball_self hρ₀)).2
    have hxi_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (R_base.lift.rayPoint ε i z) 0 :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (AnalyticAt.pi hxiA).eventually_analyticAt).mono fun ε hε =>
        AnalyticAt.comp (g := fun v : ℂ × ℂ => R_base.lift.rayPoint v.1 i z v.2)
          (f := fun t : ℂ => (ε, t)) hε (analyticAt_const.prod analyticAt_id)
    have hxj_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ
        (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z)) 0 :=
      ((continuousAt_id.prodMk (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 0)).eventually
        (AnalyticAt.pi hxjA).eventually_analyticAt).mono fun ε hε =>
        AnalyticAt.comp (g := fun v : ℂ × ℂ =>
            R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)
          (f := fun t : ℂ => (ε, t)) hε (analyticAt_const.prod analyticAt_id)
    have hxi0_A : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε i z 0) 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ => R_base.lift.rayPoint v.1 i z v.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) (AnalyticAt.pi hxiA) (analyticAt_id.prod analyticAt_const)
    have hxj0_A : AnalyticAt ℂ (fun ε => R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) 0 :=
      AnalyticAt.comp (g := fun v : ℂ × ℂ =>
          R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)
        (f := fun ε : ℂ => (ε, (0 : ℂ))) (AnalyticAt.pi hxjA) (analyticAt_id.prod analyticAt_const)
    have hdi_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (d_pre ε) (R_base.lift.rayPoint ε i z 0) :=
      ((continuousAt_id.prodMk hxi0_A.continuousAt).eventually
        (hDen_pre _ hx0_i_in).1.eventually_analyticAt).mono fun ε hε =>
        AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun u : MPt => (ε, u)) hε
          (analyticAt_const.prod analyticAt_id)
    have hdj_ev : ∀ᶠ ε in 𝓝 (0 : ℂ), AnalyticAt ℂ (d_pre ε)
        (R_base.lift.rayPoint ε j (ft4PolyTransition next.point ε i j z) 0) :=
      ((continuousAt_id.prodMk hxj0_A.continuousAt).eventually
        (hDen_pre _ hx0_j_in).1.eventually_analyticAt).mono fun ε hε =>
        AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2) (f := fun u : MPt => (ε, u)) hε
          (analyticAt_const.prod analyticAt_id)
    filter_upwards [hxi_ev, hxj_ev, hdi_ev, hdj_ev] with ε hxiε hxjε hdiε hdjε
    have hf_diff : ∀ y : MPt, DifferentiableAt ℂ f y := fun y =>
      (analyticAt_const.fun_mul
        (sft_metricPair_analyticAt (fun a => (ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).analyticAt y))).differentiableAt
    have hst_split : ∀ (m : K5Chart) (w : P9Pt),
        DifferentiableAt ℂ (R_base.lift.rayPoint ε m w) 0 →
        DifferentiableAt ℂ (d_pre ε) (R_base.lift.rayPoint ε m w 0) →
        ∀ r : Fin 2, finiteSourceState R_next.lift ε m w r =
          finiteSourceState K.lift ε m w r + ε ^ (N + 1) * finiteSourceState L_f ε m w r := by
      intro m w hxw hdw r
      fin_cases r
      · change R_base.lift.density ε (R_base.lift.rayPoint ε m w 0) =
          d_pre ε (R_base.lift.rayPoint ε m w 0) + ε ^ (N + 1) * f (R_base.lift.rayPoint ε m w 0)
        rw [hCan.2.2.2.2.1]
      · change deriv (fun t => R_base.lift.density ε (R_base.lift.rayPoint ε m w t)) 0 =
          deriv (fun t => d_pre ε (R_base.lift.rayPoint ε m w t)) 0 +
          ε ^ (N + 1) * deriv (fun t => f (R_base.lift.rayPoint ε m w t)) 0
        have heq : (fun t => R_base.lift.density ε (R_base.lift.rayPoint ε m w t)) =
            fun t => d_pre ε (R_base.lift.rayPoint ε m w t) +
              ε ^ (N + 1) * f (R_base.lift.rayPoint ε m w t) := funext fun t => by
          rw [hCan.2.2.2.2.1]
        rw [heq]
        have hd1 : DifferentiableAt ℂ (fun t => d_pre ε (R_base.lift.rayPoint ε m w t)) 0 :=
          hdw.comp 0 hxw
        have hd2 : DifferentiableAt ℂ (fun t => f (R_base.lift.rayPoint ε m w t)) 0 :=
          (hf_diff _).comp 0 hxw
        have hda : HasDerivAt (fun t => d_pre ε (R_base.lift.rayPoint ε m w t) +
              ε ^ (N + 1) * f (R_base.lift.rayPoint ε m w t))
            (deriv (fun t => d_pre ε (R_base.lift.rayPoint ε m w t)) 0 +
              ε ^ (N + 1) * deriv (fun t => f (R_base.lift.rayPoint ε m w t)) 0) 0 :=
          hd1.hasDerivAt.add (hd2.hasDerivAt.const_mul (ε ^ (N + 1)))
        exact hda.deriv
    have hsi := hst_split i z hxiε.differentiableAt hdiε.differentiableAt
    have hsj := hst_split j (ft4PolyTransition next.point ε i j z) hxjε.differentiableAt hdjε.differentiableAt
    have hM_eq : finiteSourceOpticalMatrix R_next.lift ε i j z =
        finiteSourceOpticalMatrix K.lift ε i j z := by
      unfold finiteSourceOpticalMatrix
      change !![1, 0; 0, B_next.c ε i j z] *
          R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z =
        !![1, 0; 0, B_pre.c ε i j z] *
          R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z
      rw [hc_eq]
    have hML_eq : finiteSourceOpticalMatrix L_f ε i j z =
        finiteSourceOpticalMatrix K.lift ε i j z := rfl
    show finiteSourceState R_next.lift ε j (ft4PolyTransition next.point ε i j z) q -
        ((finiteSourceOpticalMatrix R_next.lift ε i j z).mulVec
          (finiteSourceState R_next.lift ε i z)) q =
      (finiteSourceState K.lift ε j (ft4PolyTransition next.point ε i j z) q -
        ((finiteSourceOpticalMatrix K.lift ε i j z).mulVec
          (finiteSourceState K.lift ε i z)) q) +
      ε ^ (N + 1) * (finiteSourceState L_f ε j (ft4PolyTransition next.point ε i j z) q -
        ((finiteSourceOpticalMatrix L_f ε i j z).mulVec
          (finiteSourceState L_f ε i z)) q)
    rw [hM_eq, hML_eq, hsj q]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsi 0, hsi 1]
    ring
  have hK_defA : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect K.lift ε i j z q) 0 := by
    have hx0_i_in : R_base.lift.rayPoint 0 i z 0 ∈ ball (0 : MPt) r_pt :=
      (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hz_ch (mem_ball_self hρ₀)).2
    have hx0_j_in : R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 ∈ ball (0 : MPt) r_pt := by
      rw [hφ0]
      exact (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hw_ch (mem_ball_self hρ₀)).2
    have hdi2 : AnalyticAt ℂ (fun v : ℂ × ℂ => d_pre v.1 (R_base.lift.rayPoint v.1 i z v.2)) (0, 0) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2)
        (f := fun v : ℂ × ℂ => (v.1, R_base.lift.rayPoint v.1 i z v.2))
        (hDen_pre _ hx0_i_in).1 (analyticAt_fst.prod (AnalyticAt.pi hxiA))
    have hdj2 : AnalyticAt ℂ (fun v : ℂ × ℂ =>
        d_pre v.1 (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)) (0, 0) :=
      AnalyticAt.comp (g := fun p : ℂ × MPt => d_pre p.1 p.2)
        (f := fun v : ℂ × ℂ => (v.1, R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2))
        (hDen_pre _ hx0_j_in).1 (analyticAt_fst.prod (AnalyticAt.pi hxjA))
    have hsiA : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState K.lift ε i z r) 0 := fun r => by
      fin_cases r
      · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => d_pre v.1 (R_base.lift.rayPoint v.1 i z v.2))
          (f := fun ε : ℂ => (ε, (0 : ℂ))) hdi2 (analyticAt_id.prod analyticAt_const)
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => deriv (fun t => d_pre v.1 (R_base.lift.rayPoint v.1 i z t)) v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hJC.2.1.2.1 hdi2)
          (analyticAt_id.prod analyticAt_const)
    have hsjA : ∀ r : Fin 2, AnalyticAt ℂ
        (fun ε => finiteSourceState K.lift ε j (ft4PolyTransition next.point ε i j z) r) 0 := fun r => by
      fin_cases r
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => d_pre v.1 (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2))
          (f := fun ε : ℂ => (ε, (0 : ℂ))) hdj2 (analyticAt_id.prod analyticAt_const)
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => deriv (fun t =>
            d_pre v.1 (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) t)) v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hJC.2.1.2.1 hdj2)
          (analyticAt_id.prod analyticAt_const)
    show AnalyticAt ℂ (fun ε => finiteSourceState K.lift ε j (ft4PolyTransition next.point ε i j z) q -
      ((!![1, 0; 0, B_pre.c ε i j z] * R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z).mulVec
        (finiteSourceState K.lift ε i z)) q) 0
    have hMA : ∀ r s : Fin 2, AnalyticAt ℂ
        (fun ε => (!![1, 0; 0, B_pre.c ε i j z] *
          R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z) r s) 0 := fun r s => by
      fin_cases r <;> fin_cases s
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 0)
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 1)
    exact (hsjA q).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun s _ =>
      (hMA q s).fun_mul (hsiA s))
  have hLf_defA : AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect L_f ε i j z q) 0 := by
    have hfi2 : AnalyticAt ℂ (fun v : ℂ × ℂ => f (R_base.lift.rayPoint v.1 i z v.2)) (0, 0) :=
      analyticAt_const.fun_mul (sft_metricPair_analyticAt hxiA)
    have hfj2 : AnalyticAt ℂ (fun v : ℂ × ℂ =>
        f (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2)) (0, 0) :=
      analyticAt_const.fun_mul (sft_metricPair_analyticAt hxjA)
    have hsiA : ∀ r : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceState L_f ε i z r) 0 := fun r => by
      fin_cases r
      · exact AnalyticAt.comp (g := fun v : ℂ × ℂ => f (R_base.lift.rayPoint v.1 i z v.2))
          (f := fun ε : ℂ => (ε, (0 : ℂ))) hfi2 (analyticAt_id.prod analyticAt_const)
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => deriv (fun t => f (R_base.lift.rayPoint v.1 i z t)) v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hJC.2.1.2.1 hfi2)
          (analyticAt_id.prod analyticAt_const)
    have hsjA : ∀ r : Fin 2, AnalyticAt ℂ
        (fun ε => finiteSourceState L_f ε j (ft4PolyTransition next.point ε i j z) r) 0 := fun r => by
      fin_cases r
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => f (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) v.2))
          (f := fun ε : ℂ => (ε, (0 : ℂ))) hfj2 (analyticAt_id.prod analyticAt_const)
      · exact AnalyticAt.comp
          (g := fun v : ℂ × ℂ => deriv (fun t =>
            f (R_base.lift.rayPoint v.1 j (ft4PolyTransition next.point v.1 i j z) t)) v.2)
          (f := fun ε : ℂ => (ε, (0 : ℂ))) (hJC.2.1.2.1 hfj2)
          (analyticAt_id.prod analyticAt_const)
    have hMA : ∀ r s : Fin 2, AnalyticAt ℂ
        (fun ε => (!![1, 0; 0, B_pre.c ε i j z] *
          R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z) r s) 0 := fun r s => by
      fin_cases r <;> fin_cases s
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 0
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hFA 0 1
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 0)
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using hcA.fun_mul (hFA 1 1)
    show AnalyticAt ℂ (fun ε => finiteSourceState L_f ε j (ft4PolyTransition next.point ε i j z) q -
      ((!![1, 0; 0, B_pre.c ε i j z] * R_base.lift.fundamental ε i (R_base.lift.hitTime ε i j z) z).mulVec
        (finiteSourceState L_f ε i z)) q) 0
    exact (hsjA q).fun_sub (Finset.analyticAt_fun_sum Finset.univ fun s _ =>
      (hMA q s).fun_mul (hsiA s))
  have hLf_zero : finiteSourceOpticalDefect L_f 0 i j z q = 0 := by
    let x₀ : MPt := ft2RayBase i z
    let k : MPt := ft2RayDir i z
    let τ₀ : ℂ := ft2HitTime i j z
    have hnull : metricPair FixedTangent.metric k k = 0 := hJC.2.2.2.2.1 i z
    let A0 : ℂ := c_corr * metricPair FixedTangent.metric x₀ x₀
    let B0 : ℂ := 2 * c_corr * metricPair FixedTangent.metric x₀ k
    have hf_line : ∀ t : ℂ, f (x₀ + t • k) = A0 + B0 * t := fun t => by
      dsimp only [f, A0, B0]
      rw [sft_metricPair_line x₀ k t, hnull, zero_mul, add_zero]
      ring
    have hray_i_ev : (fun t => f (R_base.lift.rayPoint 0 i z t)) =ᶠ[𝓝 (0 : ℂ)] fun t => A0 + B0 * t :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun t ht => by
        dsimp only
        rw [(hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
          hGraph hCan hz_ch ht).1]
        exact hf_line t
    have hland0 : ft2RayBase j (k5Transition i j z) = x₀ + τ₀ • k := by
      have hl := (hCan.2.2.2.2.2.2.2.2.2.1.2.2.1.2.2.2.2.2 i j z hz).2.2.2.2.1
      funext a
      have hr := congrArg (residue (N + 1)) (hl a)
      rw [C_6_jet_trunc_residue, C_6_jet_trunc_residue, hCan.2.2.2.2.2.2.2.1] at hr
      have hL := (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hz_ch hτ0_in).1
      have hR := (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
        hGraph hCan hw_ch (mem_ball_self hρ₀)).1
      change R_base.lift.rayPoint 0 i z (R_base.lift.hitTime 0 i j z) a =
        R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0 a at hr
      rw [hφ0, hR, hL, hτ0] at hr
      simpa [ft2RayPoint, x₀, k, τ₀] using hr.symm
    have hdir_mul : ft2RayDir j (k5Transition i j z) = k5Multiplier i j z • k :=
      hJC.2.2.2.2.2.1 i j z hw_k5
    have hray_j_ev : (fun t => f (R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) t)) =ᶠ[𝓝 (0 : ℂ)]
        fun t => A0 + B0 * (τ₀ + k5Multiplier i j z * t) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun t ht => by
        dsimp only
        rw [hφ0, (hJC.2.2.2.2.2.2.2.2.1 { next with density := den_next } d_next ft14LightConstBundle R_base
          hGraph hCan hw_ch ht).1]
        have hpt_eq : ft2RayPoint j (k5Transition i j z) t =
            x₀ + (τ₀ + k5Multiplier i j z * t) • k := by
          unfold ft2RayPoint
          rw [hland0, hdir_mul, smul_smul, add_assoc, ← add_smul, mul_comm]
        rw [hpt_eq]
        exact hf_line _
    have hF0 : R_base.lift.fundamental 0 i (R_base.lift.hitTime 0 i j z) z = !![1, τ₀; 0, 1] := by
      have h := hJC.2.2.2.2.2.2.2.2.2.2.2 { next with density := den_next } d_next
        ft14LightConstBundle R_base hGraph hCan hz_ch hτ0_in
      dsimp only [τ₀]
      rw [hτ0] at h ⊢
      exact h
    have hsi0 : finiteSourceState L_f 0 i z 0 = A0 := by
      show f (R_base.lift.rayPoint 0 i z 0) = A0
      have h := hray_i_ev.self_of_nhds
      simpa using h
    have hsi1 : finiteSourceState L_f 0 i z 1 = B0 := by
      show deriv (fun t => f (R_base.lift.rayPoint 0 i z t)) 0 = B0
      rw [hray_i_ev.deriv_eq]
      have hd : HasDerivAt (fun t : ℂ => A0 + B0 * t) B0 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul B0).const_add A0
      exact hd.deriv
    have hsj0 : finiteSourceState L_f 0 j (ft4PolyTransition next.point 0 i j z) 0 = A0 + B0 * τ₀ := by
      show f (R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) 0) = A0 + B0 * τ₀
      have h := hray_j_ev.self_of_nhds
      simpa using h
    have hsj1 : finiteSourceState L_f 0 j (ft4PolyTransition next.point 0 i j z) 1 =
        k5Multiplier i j z * B0 := by
      show deriv (fun t => f (R_base.lift.rayPoint 0 j (ft4PolyTransition next.point 0 i j z) t)) 0 = _
      rw [hray_j_ev.deriv_eq]
      have hd : HasDerivAt (fun t : ℂ => A0 + B0 * (τ₀ + k5Multiplier i j z * t))
          (B0 * k5Multiplier i j z) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℂ)).const_mul (k5Multiplier i j z)).const_add τ₀
        simpa using (h1.const_mul B0).const_add A0
      rw [hd.deriv, mul_comm]
    show finiteSourceState L_f 0 j (ft4PolyTransition next.point 0 i j z) q -
      ((!![1, 0; 0, B_pre.c 0 i j z] * R_base.lift.fundamental 0 i (R_base.lift.hitTime 0 i j z) z).mulVec
        (finiteSourceState L_f 0 i z)) q = 0
    rw [hF0, (hc_ana i j z hz).2]
    fin_cases q
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hsj0, hsi0, hsi1,
        mul_comm B0 τ₀]
    · simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hsj1, hsi0, hsi1]
  have hpowA : AnalyticAt ℂ (fun ε : ℂ => ε ^ (N + 1)) 0 := analyticAt_id.pow (N + 1)
  rw [hJC.1.2.1 (N + 1) hdef_split,
    hJC.1.2.2.2.2.2.1 (N + 1) hK_defA (hpowA.fun_mul hLf_defA),
    hDef_pre i j z hz q, zero_add, sft_jetTrunc_highest_mul N hLf_defA, hLf_zero, map_zero,
    mul_zero]

/-! ### Section 2: Strict execution transcript from step parts (V2) -/

/-- V2 strict counterpart of `ft14_transcript_exists_of_step_parts`: produces a
`Sec5ExecutionTranscript` satisfying `HasStrictSec5ExecutionTranscriptV2` (closing all audit
findings on M1 and M2: ray-ball inclusion, `j`-independent `IsSourceRayTractorTransportV2`,
`k5Overlap`/`k5Transition` binding on `beforeConstant`, and `beforeConstant.chart/overlap` binding
to `stage (N + 1)`). -/
private theorem strict_ft14_transcript_exists_of_step_parts_v2 [SupplyHyp T_5_4_strict_v2_flat_base_v1] [SupplyHyp T_5_7_strict_contact_multiplier_v1] [SupplyHyp T_5_4_strict_step_tractor_affine_v2] [SupplyHyp T_5_ft14_base_stage_v1] [SupplyHyp T_5_ft14_light_stage_readout_v1] [SupplyHyp T_5_ft14_step_jet_calculus_v1] [SupplyHyp T_5_ft14_step_moser_graph_v1] [SupplyHyp T_5_ft14_step_tractor_affine_v1] [SupplyHyp T_5_ft14_trial_schouten_zero_v1] [SupplyHyp T_5_ft3_trial_schouten_v1] [SupplyHyp T_5_ft5_nine_density_v1] [SupplyHyp T_5_ideal_calculus] [SupplyHyp T_5_jet_coeff_basic] [SupplyHyp T_5_jet_lift] [SupplyHyp T_6_jet_trunc_lift] [SupplyHyp T_6_jet_trunc_residue] [SupplyHyp T_6_jet_trunc_truncate] [SupplyHyp T_holo_osgood] {k : ℕ}
    (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (R_guard : ℝ) (a : GenerationInput k)
    (hS1 : FT14StepS1Supply P R_guard a)
    (hS4 : FT14StepS4Supply P R_guard a)
    (hS5 : FT14StepS5Supply P R_guard a)
    (hS6 : FT14StepS6MetricSupply P R_guard a) :
    ∃ E : Sec5ExecutionTranscript k,
      HasStrictSec5ExecutionTranscriptV2 P a E ∧
      HasAnalyticSec5Readouts a E ∧
      HasMarkedReadoutMetrics a E ∧
      HasSec5TranscriptSupplementCore P a E := by
  classical
  have hSch : FT3TrialSchoutenSupply := C_5_ft3_trial_schouten_v1
  have hSchouten : FT14TrialSchoutenZeroSpec := C_5_ft14_trial_schouten_zero_v1
  have hRead : FT14LightStageReadoutSpec := C_5_ft14_light_stage_readout_v1.1
  have hMoser : FT14StepMoserGraphSupply P := C_5_ft14_step_moser_graph_v1 P hP
  have hJC := C_5_ft14_step_jet_calculus_v1
  let J : (N : ℕ) → (GenerationParam k → GenerationStage N × SourceStageReadout) → Prop :=
    fun N S => ∀ p ∈ a.base,
      (∀ i j, ∀ z ∈ (S p).1.overlap i j,
        (fun q => residue N ((S p).1.point i j z q)) = k5Transition i j z) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), residue N ((S p).1.density x) = 1) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
        residue N ((S p).1.graph i x q) = ft2FlatScalar i x q) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
        (S p).1.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
      IsAnalyticSourceReadout (S p).1 (S p).2 ∧
      IsSec5ReadoutMarked N (S p).2 ∧
      IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) (S p).1 (S p).2
  let Q : (N : ℕ) → GenerationParam k → GenerationStage N → SourceStageReadout →
      Sec5StepOutput N → Prop :=
    fun _ _ _ _ O =>
      IsAnalyticSourceReadout O.trial O.trialReadout ∧
      IsAnalyticSourceReadout O.beforeConstant O.beforeConstantReadout ∧
      IsStrictSourceContactMultiplierV2 O.beforeConstant O.beforeConstantReadout ∧
      (∀ i, O.beforeConstant.chart i = O.next.chart i) ∧
      (∀ i j, O.beforeConstant.overlap i j = O.next.overlap i j)
  have hBase : ∃ S : GenerationParam k → GenerationStage 0 × SourceStageReadout,
      (∀ p ∈ a.base, IsSec5BaseStage P a p (S p).1 (S p).2) ∧ J 0 S := by
    have hex0 : ∀ p : GenerationParam k, ∃ pair : GenerationStage 0 × SourceStageReadout,
        IsSec5BaseStage P a p pair.1 pair.2 ∧
        IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) pair.1 pair.2 ∧
        IsAnalyticSourceReadout pair.1 pair.2 ∧
        IsSec5ReadoutMarked 0 pair.2 ∧
        (∀ i j, ∀ z ∈ pair.1.overlap i j,
          (fun q => residue 0 (pair.1.point i j z q)) = k5Transition i j z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), residue 0 (pair.1.density x) = 1) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
          residue 0 (pair.1.graph i x q) = ft2FlatScalar i x q) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
          pair.1.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) := fun p => by
      obtain ⟨C₀, R₀, h⟩ := C_5_4_strict_v2_flat_base_v1.2.2.2.2.2.2.2 P a p
      exact ⟨(C₀, R₀), h⟩
    choose S hS using hex0
    exact ⟨S, fun p _ => (hS p).1, fun p _ =>
      ⟨(hS p).2.2.2.2.1, (hS p).2.2.2.2.2.1, (hS p).2.2.2.2.2.2.1, (hS p).2.2.2.2.2.2.2,
       (hS p).2.2.1, (hS p).2.2.2.1, (hS p).2.1⟩⟩
  have hInd : ∀ (N : ℕ) (S : GenerationParam k → GenerationStage N × SourceStageReadout),
      (∀ p ∈ a.base, IsSec5StageInvariant P a p (S p).1 (S p).2) → J N S →
      ∃ O : GenerationParam k → Sec5StepOutput N,
        (∀ p ∈ a.base, IsSec5Step P a p (S p).1 (O p) ∧ Q N p (S p).1 (S p).2 (O p)) ∧
        J (N + 1) (fun p => ((O p).next, (O p).nextReadout)) := by
    intro N S hInvAll hJAll
    have hex : ∀ p : GenerationParam k, ∃ O : Sec5StepOutput N, p ∈ a.base →
        IsSec5Step P a p (S p).1 O ∧
        Q N p (S p).1 (S p).2 O ∧
        (∀ i j, ∀ z ∈ O.next.overlap i j,
          (fun q => residue (N + 1) (O.next.point i j z q)) = k5Transition i j z) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (O.next.density x) = 1) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
          residue (N + 1) (O.next.graph i x q) = ft2FlatScalar i x q) ∧
        (∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
          O.next.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
            algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
        IsAnalyticSourceReadout O.next O.nextReadout ∧
        IsSec5ReadoutMarked (N + 1) O.nextReadout ∧
        IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) O.next O.nextReadout := by
      intro p
      by_cases hp : p ∈ a.base
      · let C : GenerationStage N := (S p).1
        let R : SourceStageReadout := (S p).2
        have hInvP : IsSec5StageInvariant P a p C R := hInvAll p hp
        obtain ⟨hFlatPtC, hFlatDenC, hFlatGC_all, hNorm4C, hAnC, hMkC, -⟩ := hJAll p hp
        have hFullInv : IsFT14MoserStageInvariant P a p C R :=
          ⟨hInvP, hFlatPtC, hFlatDenC, hFlatGC_all, hNorm4C, hAnC, hMkC⟩
        have hrR : 0 < R.pointRadius := hInvP.1.1.1
        -- Step 1: S-1 repair + trial atlas on paired tube `(δ, r)`
        obtain ⟨δ, r, zeroLift, trial0, D_trial, hδ, hr1, hrG, hTrChart0, hTrOv0, hTrCG0, hD0, hRep0⟩ :=
          hS1 p hp N C R hFullInv
        have hRep0_save := hRep0
        obtain ⟨-, hfin_t0, -, -, -, hlog_t0, hpt_t0, -, hov_t0_prev, -, -⟩ := hRep0
        -- Step 2: Moser graph on `trial0`
        obtain ⟨δ', r_t, g_trial_fin, r_pt_t, r_dir_t, ρ₀_t, hδ', hδ'_le, hr_t1, hr_t_le, hle_t,
            hGraph_t, hRestr_t, hNorm4_t⟩ :=
          hMoser C R R.pointRadius hrR hInvP.1.1 hAnC hInvP.2.1 hInvP.2.2.1 hFlatPtC hFlatGC_all hNorm4C
            δ r trial0 hδ hr1 hTrChart0 hTrOv0 hov_t0_prev hfin_t0 hpt_t0
            (fun i j hij z hz t ht => (hlog_t0 i j hij z hz).2 t ht) hTrCG0
        let trial : GenerationStage (N + 1) :=
          { trial0 with
            chart := fun _ => k5Tube δ' r_t
            overlap := supplementTubeOverlap δ' r_t
            graph := g_trial_fin }
        have hTrCh_sub : ∀ i, trial.chart i ⊆ trial0.chart i := fun i => by
          show k5Tube δ' r_t ⊆ trial0.chart i
          rw [hTrChart0]
          exact sft_tube_sub hδ'_le hr_t_le
        have hTrOv_sub : ∀ i j, trial.overlap i j ⊆ trial0.overlap i j := fun i j => by
          show supplementTubeOverlap δ' r_t i j ⊆ trial0.overlap i j
          rw [hTrOv0]
          exact sft_overlap_sub hδ'_le hr_t_le i j
        have hTrCG : ∀ i j m, trial.logCoeff i j m ∈ k5CubicGauge (trial.overlap j i) :=
          fun i j m => sft_cubicGauge_mono (hfin_t0.2.1 j i).1 (hGraph_t.1.2.1 j i).1
            (hTrOv_sub j i) (hTrCG0 i j m)
        have hRep_trial : Sec5StepRepair P a p C
            ⟨{ trial with trialDefect := D_trial }, sec5JunkReadout, zeroLift, trial,
              sec5JunkReadout, sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
          sft_stepRepair_shrink_trial hRep0_save hGraph_t.1 hTrCh_sub hTrOv_sub
        have hr_tG : r_t < R_guard := hr_t_le.trans_lt hrG
        have hov_t_prev : ∀ i j, trial.overlap i j ⊆ C.overlap i j :=
          fun i j => (hTrOv_sub i j).trans (hov_t0_prev i j)
        -- Step 3: Canonical trial readout `T` and trial Schouten data
        let trial0d : GenerationStage (N + 1) :=
          { trial with density := fun x => jetCoeffLift N (C.density x) }
        have hDen_t : FT14LightStageDensityHyp trial0d r_pt_t (ft4LiftedDensity C) :=
          sft_trialDensityHyp C R trial hInvP.1.1 hle_t
        obtain ⟨T, hT_can⟩ := hRead trial0d (ft4LiftedDensity C) ft14LightConstBundle hP hGraph_t
          hDen_t (sft_lightConstBundle_analytic trial0d)
        let g_trial := ft5RawOfAux (fun e => ft4GraphLift trial.graph e (false, false))
          (ft4LiftedDensity C)
        have hT_raw : T.lift.rawMetric = g_trial := hT_can.2.2.2.2.2.2.1
        have hT_sr : IsSourceStageReadout
            { trial0d with cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState T.lift ε i z q) }
            T := hT_can.2.2.2.2.2.2.2.2.2.1
        have hT_an : IsAnalyticSourceReadout trial0d T := hT_can.2.2.2.2.2.2.2.2.2.2.1
        have hT_sym : ∀ ε x a₁ b₁, T.lift.rawMetric ε x a₁ b₁ = T.lift.rawMetric ε x b₁ a₁ :=
          hT_can.2.2.2.2.2.2.2.2.2.2.2.1
        have hT_flat : ∀ x ∈ ball (0 : MPt) r_pt_t, ft4LiftedDensity C 0 x ^ 2 = 1 →
            T.lift.rawMetric 0 x = FixedTangent.metric := hT_can.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hTrialSchoutenZero_g : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
            jetTrunc N (fun ε => generationTraceFreeSchouten (g_trial ε) x a₁ b₁) = 0 := by
          have hr_pt_t : 0 < r_pt_t := hGraph_t.2.2.1
          have hr_dir_t : 1 < r_dir_t := hGraph_t.2.2.2.1
          have hhol_t := hGraph_t.2.2.2.2.2.2.1 (false, false)
          have hfA : ∀ j : Fin 9, AnalyticAt ℂ (fun q : ℂ × MPt =>
              ft4GraphLift trial.graph q.1 (false, false) q.2
                ![(nineDirectionGrid (K := ℂ) j).1,
                  (nineDirectionGrid (K := ℂ) j).2]) (0, 0) := by
            intro j
            let qj : K5Dir :=
              ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]
            have hqj : qj ∈ ball (0 : K5Dir) r_dir_t :=
              mem_ball_zero_iff.2 ((sft_grid_norm_le_one j).trans_lt hr_dir_t)
            have hfull : AnalyticAt ℂ (fun v : ℂ × MPt × K5Dir =>
                jetLift (N + 1) (trial.graph (false, false) v.2.1 v.2.2) v.1) (0, (0, qj)) :=
              sft_polyLift_analyticAt (isOpen_ball.prod isOpen_ball)
                (fun u : MPt × K5Dir => trial.graph (false, false) u.1 u.2) hhol_t
                (Set.mk_mem_prod (mem_ball_self hr_pt_t) hqj)
            exact AnalyticAt.comp
              (g := fun v : ℂ × MPt × K5Dir =>
                jetLift (N + 1) (trial.graph (false, false) v.2.1 v.2.2) v.1)
              (f := fun q : ℂ × MPt => (q.1, (q.2, qj))) hfull
              (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
          have hLiftTrunc : ∀ᶠ x in 𝓝 (0 : MPt), ∀ j : Fin 9,
              jetTrunc N (fun ε => ft4GraphLift trial.graph ε (false, false) x
                ![(nineDirectionGrid (K := ℂ) j).1,
                  (nineDirectionGrid (K := ℂ) j).2]) =
              C.graph (false, false) x
                ![(nineDirectionGrid (K := ℂ) j).1,
                  (nineDirectionGrid (K := ℂ) j).2] := by
            refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr_pt_t)) fun x hx j => ?_
            have hqj : (![(nineDirectionGrid (K := ℂ) j).1,
                (nineDirectionGrid (K := ℂ) j).2] : K5Dir) ∈ ball (0 : K5Dir) r_dir_t :=
              mem_ball_zero_iff.2 ((sft_grid_norm_le_one j).trans_lt hr_dir_t)
            show jetTrunc N (fun ε => jetLift (N + 1) (trial.graph (false, false) x _) ε) = _
            rw [sft_jetTrunc_lift_succ_eq_restriction]
            exact hRestr_t x hx (false, false) _ hqj
          have hFlatGC_ff : ∀ᶠ x in 𝓝 (0 : MPt), ∀ q : K5Dir,
              residue N (C.graph (false, false) x q) = ft2FlatScalar (false, false) x q :=
            hFlatGC_all.mono fun x hx q => hx (false, false) q
          exact hSchouten (a.label p) (a.input p) C R
            (fun e => ft4GraphLift trial.graph e (false, false))
            hInvP.1 hAnC hMkC.1 hFlatDenC hFlatGC_ff hfA hLiftTrunc
        have hTrialSchoutenZero : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Index,
            jetTrunc N (fun ε => generationTraceFreeSchouten (T.lift.rawMetric ε) x a₁ b₁) = 0 := by
          rw [hT_raw]; exact hTrialSchoutenZero_g
        have hTrialFlat : ∀ᶠ x in 𝓝 (0 : MPt), T.lift.rawMetric 0 x = FixedTangent.metric := by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hGraph_t.2.2.1), hFlatDenC] with
            x hx hres1
          refine hT_flat x hx ?_
          show jetLift (N + 1) (jetCoeffLift N (C.density x)) 0 ^ 2 = 1
          rw [hJC.1.1, sft_residue_jetCoeffLift, hres1, one_pow]
        let trial1 : GenerationStage (N + 1) :=
          { trial0d with
            cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState T.lift ε i z q) }
        have hTrialSchouten : ∀ m, 2 ≤ m →
            ft3TrialSchoutenReadout N g_trial m (ft3TrialSchoutenOf N g_trial m) ∧
            d5SymbolD m (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial m) : D5Q m) = 0 := by
          have h := hSch N trial1 T hT_sr hTrialSchoutenZero
            (Filter.Eventually.of_forall fun q a₁ b₁ => hT_sym q.1 q.2 a₁ b₁) hTrialFlat
          rwa [hT_raw] at h
        have hTrialFlatPt : ∀ i j, ∀ w ∈ supplementTubeOverlap δ' r_t i j,
            (fun q => residue (N + 1) (trial.point i j w q)) = k5Transition i j w := by
          have hres := (hJC.2.2.2.1 trial hP hGraph_t.1 hGraph_t.2.1 hGraph_t.2.2.2.1
            hGraph_t.2.2.2.2.2.1).2
          intro i j w hw
          rw [← hres i j w hw]
          funext q
          exact (hJC.1.1 (N + 1) _).symm
        -- Step 4: S-4 corrected atlas on shrunk paired tube `(e, r_t)`
        obtain ⟨e, next0, H, he, he_le, hNextChart0, hNextOv0, hdef_eq, hH_cg0, hH_pt0, hH_sum0, hS4_core0⟩ :=
          hS4 p hp N C R hFullInv δ' r_t zeroLift trial D_trial r_pt_t r_dir_t ρ₀_t T
            hδ' hr_t1 hr_tG rfl rfl hTrCG hD0 hRep_trial hGraph_t hRestr_t hNorm4_t hTrialFlatPt
            hT_can hTrialSchoutenZero_g hTrialSchouten
        have hch_sub0 : ∀ i, next0.chart i ⊆ trial.chart i := fun i z hz => by
          rw [hNextChart0] at hz
          exact sft_tube_sub he_le le_rfl hz
        have hov_sub0 : ∀ i j, next0.overlap i j ⊆ trial.overlap i j := fun i j z hz => by
          rw [hNextOv0] at hz
          exact sft_overlap_sub he_le le_rfl i j hz
        have hov_n0_prev : ∀ i j, next0.overlap i j ⊆ C.overlap i j :=
          fun i j => (hov_sub0 i j).trans (hov_t_prev i j)
        have hS4_core0_save := hS4_core0
        obtain ⟨-, hlog_n0, hfin_n0, hpt_n0, hcg_n0, -⟩ := hS4_core0
        -- Step 5: Moser graph on `next0`
        obtain ⟨e', r_n, g_next_fin, r_pt_n, r_dir_n, ρ₀_n, he', he'_le, hr_n1, hr_n_le, hle_n,
            hGraph_n, hRestr_n, hNorm4_n⟩ :=
          hMoser C R r_pt_t hGraph_t.2.2.1 hInvP.1.1 hAnC hInvP.2.1 hInvP.2.2.1 hFlatPtC hFlatGC_all hNorm4C
            e r_t next0 he hr_t1 hNextChart0 hNextOv0 hov_n0_prev hfin_n0 hpt_n0 hlog_n0 hcg_n0
        let next : GenerationStage (N + 1) :=
          { next0 with
            chart := fun _ => k5Tube e' r_n
            overlap := supplementTubeOverlap e' r_n
            graph := g_next_fin }
        have hNextCh_sub0 : ∀ i, next.chart i ⊆ next0.chart i := fun i => by
          show k5Tube e' r_n ⊆ next0.chart i
          rw [hNextChart0]
          exact sft_tube_sub he'_le hr_n_le
        have hNextOv_sub0 : ∀ i j, next.overlap i j ⊆ next0.overlap i j := fun i j => by
          show supplementTubeOverlap e' r_n i j ⊆ next0.overlap i j
          rw [hNextOv0]
          exact sft_overlap_sub he'_le hr_n_le i j
        have hch_sub : ∀ i, next.chart i ⊆ trial.chart i :=
          fun i => (hNextCh_sub0 i).trans (hch_sub0 i)
        have hov_sub : ∀ i j, next.overlap i j ⊆ trial.overlap i j :=
          fun i j => (hNextOv_sub0 i j).trans (hov_sub0 i j)
        have he'_le_δ' : e' ≤ δ' := he'_le.trans he_le
        have hNextCG : ∀ i j m, next.logCoeff i j m ∈ k5CubicGauge (next.overlap j i) :=
          fun i j m => sft_cubicGauge_mono (hfin_n0.2.1 j i).1 (hGraph_n.1.2.1 j i).1
            (hNextOv_sub0 j i) (hcg_n0 i j m)
        have hH_cg : ∀ i j, H i j ∈ k5CubicGauge (next.overlap j i) := fun i j =>
          sft_cubicGauge_mono (hfin_n0.2.1 j i).1 (hGraph_n.1.2.1 j i).1
            (hNextOv_sub0 j i) (hH_cg0 i j)
        have hH_pt : ∀ i j, ∀ z ∈ next.overlap i j, ∀ d : Fin 5,
            next.point i j z d - trial.point i j z d =
              -(p81ContactVector (H i j) (k5Transition i j z) d) • highestGenerator N :=
          fun i j z hz d => hH_pt0 i j z (hNextOv_sub0 i j hz) d
        have hH_sum : ∀ i j, ∀ w ∈ next.overlap j i,
            H i j w = ∑' m : ℕ, P.liftCorrection (m + 2)
              (-d5L (m + 2) (Submodule.Quotient.mk (ft3TrialSchoutenOf N g_trial (m + 2)) : D5Q (m + 2)) +
                d5Iota (m + 2)
                  ((if N = 0 then
                    (generationPlus (a.input p) (m + 2 - 2), generationMinus (a.input p) (m + 2 - 2))
                    else 0) - trialCoefficientRecord g_trial (N + 1) (m + 2 - 2))) i j w :=
          fun i j w hw => hH_sum0 i j w (hNextOv_sub0 j i hw)
        have hS4_core : Sec5StepCorrectedAtlasCore P a p C
            ⟨{ next with
                trialSchouten := ft3TrialSchoutenOf N g_trial,
                trialRecord := fun m => trialCoefficientRecord g_trial (N + 1) (m - 2) },
              sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
              sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
          sft_correctedAtlas_shrink_next hS4_core0_save hGraph_n.1 hNextOv_sub0
        have hRep_next : Sec5StepRepair P a p C
            ⟨next, sec5JunkReadout, zeroLift, trial, sec5JunkReadout,
              sec5JunkStage (N + 1), sec5JunkReadout⟩ :=
          sft_stepRepair_shrink_next hRep_trial rfl rfl hdef_eq
            (fun i j => (hGraph_t.1.2.1 i j).1) (fun i j => (hGraph_n.1.2.1 i j).1) hch_sub hov_sub
        -- Step 6: S-5 pre-constant density and Schouten vanishing
        obtain ⟨den_pre, d_pre, hDen_pre, hFlatDen_pre, hRestrDen_pre, hSchouten_pre, hDenPre0,
            hGradPre, hS5_def⟩ :=
          hS5 p hp N C R hFullInv δ' e' r_t r_n zeroLift trial next H r_pt_t r_dir_t ρ₀_t
            r_pt_n r_dir_n ρ₀_n T he' he'_le_δ' hr_n1 hr_n_le hr_tG hle_t hle_n rfl rfl rfl rfl
            hRep_next hGraph_t hRestr_t hNorm4_t hT_can hTrialSchoutenZero_g hTrialSchouten
            hH_cg hH_pt hH_sum hS4_core hGraph_n hRestr_n hNorm4_n
        -- Step 7: S-6 pure metric (Einstein + free records + marked Gram)
        obtain ⟨hRic_next, hRec_next, hGram_next⟩ :=
          hS6 p hp N C R hFullInv δ' e' r_t r_n zeroLift trial next H r_pt_t r_dir_t ρ₀_t
            r_pt_n r_dir_n ρ₀_n T den_pre d_pre he' he'_le_δ' hr_n1 hr_n_le hr_tG hle_t hle_n
            rfl rfl rfl rfl hRep_next hGraph_t hRestr_t hNorm4_t hT_can hTrialSchoutenZero_g
            hTrialSchouten hH_cg hH_pt hH_sum hS4_core hGraph_n hRestr_n hNorm4_n hDen_pre
            hFlatDen_pre hRestrDen_pre hSchouten_pre hDenPre0 hGradPre hS5_def
        -- Step 8: Pre-constant canonical readout `K` with Stage 2 strict contact multiplier
        let before0 : GenerationStage (N + 1) := { next with density := den_pre }
        obtain ⟨K0, hK0⟩ := hRead before0 d_pre ft14LightConstBundle hP hGraph_n hDen_pre
          (sft_lightConstBundle_analytic before0)
        obtain ⟨hc_pre, hStrictMult_K, hK_def⟩ :=
          C_5_7_strict_contact_multiplier_v1.2.2.2.2 next den_pre d_pre hP hGraph_n hNextCG
            hDen_pre hSchouten_pre K0 hK0
        let c_pre := strictContactMultiplier next
        let B_pre : FT14LightRawBundle := { ft14LightConstBundle with c := c_pre }
        have hBun_pre : FT14LightBundleAnalytic next B_pre :=
          ⟨fun i j z hz => ⟨(hc_pre i j z hz).1, fun _ _ => analyticAt_const⟩,
           (sft_lightConstBundle_analytic next).2⟩
        let K : SourceStageReadout := ft14LightRebundle B_pre (ft4PolyTransition next.point) K0
        let before1 : GenerationStage (N + 1) :=
          { before0 with
            cauchy := fun i z q => jetTrunc (N + 1) (fun ε => finiteSourceState K.lift ε i z q) }
        have hK0_phi : ∀ ε i j z,
            (match K0.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ i j z) =
              ft4PolyTransition next.point ε i j z := by
          intro ε i j z
          simp only [hK0.2.2.2.2.2.2.2.1, ft14LightBundleRaw]
          rfl
        have hK_reb := C_5_ft14_step_tractor_affine_v1.1 before1 K0 B_pre (ft4PolyTransition next.point)
          hK0.2.2.2.2.2.2.2.2.2.1 hK0.2.2.2.2.2.2.2.2.2.2.1 hK0_phi hBun_pre
        have hK_raw : K.lift.rawMetric =
            ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre :=
          hK0.2.2.2.2.2.2.1
        -- Step 9: Corrected next canonical readout `R_next` with Stage 2 + Stage 3B strict tractor bundle
        let g_pre := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_pre
        let c_corr : ℂ :=
          ((if N = 0 then a.label p else 0) -
            ampTaylorCoeff (fun ε => generationEinsteinTrace (g_pre ε) 0) (N + 1)) / 12
        let den_next : MPt → JetAlgebra (N + 1) := fun x =>
          den_pre x + highestGenerator N * algebraMap ℂ _
            (c_corr * metricPair FixedTangent.metric x x)
        let d_next : ℂ → MPt → ℂ := fun ε x =>
          d_pre ε x + ε ^ (N + 1) * (c_corr * metricPair FixedTangent.metric x x)
        let g_next := ft5RawOfAux (fun e => ft4GraphLift next.graph e (false, false)) d_next
        let next0d : GenerationStage (N + 1) := { next with density := den_next }
        have hDen_next : FT14LightStageDensityHyp next0d r_pt_n d_next :=
          sft_nextDensityHyp next den_pre d_pre c_corr hDen_pre
        obtain ⟨R0, hR0⟩ := hRead next0d d_next ft14LightConstBundle hP hGraph_n hDen_next
          (sft_lightConstBundle_analytic next0d)
        let K_base : SourceStageReadout :=
          { R0 with lift := { R0.lift with density := d_pre, rawMetric := g_pre } }
        have hKb_can : FT14CanonicalReadoutData before0 r_pt_n r_dir_n ρ₀_n d_pre
            ft14LightConstBundle K_base :=
          sft_canonicalReadout_change_density next den_pre den_next d_pre d_next
            ft14LightConstBundle R0 hP hGraph_n hDen_pre hR0
        obtain ⟨hc_pre2, _, hKb_def⟩ :=
          C_5_7_strict_contact_multiplier_v1.2.2.2.2 next den_pre d_pre hP hGraph_n hNextCG
            hDen_pre hSchouten_pre K_base hKb_can
        let B_pre2 : FT14LightRawBundle := { ft14LightConstBundle with c := strictContactMultiplier next }
        have hres_n := hJC.2.2.2.1 next hP hGraph_n.1 hGraph_n.2.1 hGraph_n.2.2.2.1
          hGraph_n.2.2.2.2.2.1
        have hRic_R0 : ∀ x ∈ ball (0 : MPt) r_pt_n, ∀ b c' : Index,
            jetTrunc (N + 1) (fun ε => generationRicci (R0.lift.rawMetric ε) x b c') =
            jetTrunc (N + 1) (fun ε => (ε * a.label p) * R0.lift.rawMetric ε x b c') := by
          intro x hx b c'; rw [hR0.2.2.2.2.2.2.1]; exact hRic_next x hx b c'
        obtain ⟨B_next, hBc, -, hRn_sr, hRn_an, hRn_strictMult2, hRn_strictTr2, hRn_strictAff2⟩ :=
          C_5_4_strict_step_tractor_affine_v2 (a.label p) next0d d_next R0 hP hGraph_n hNextCG hDen_next hR0
            hRic_R0
        have hRn_def := sft_defect_invariant_etaQuad next den_pre den_next d_pre c_corr R0
          B_pre2 B_next hP hGraph_n hDen_pre hR0 hBc hc_pre2 hKb_def
        let R_next : SourceStageReadout :=
          ft14LightRebundle B_next (ft4PolyTransition next.point) R0
        let next1 : GenerationStage (N + 1) :=
          { next0d with
            cauchy := fun i z q =>
              jetTrunc (N + 1) (fun ε => finiteSourceState R_next.lift ε i z q) }
        have hRn_pr : R_next.pointRadius = r_pt_n := hR0.1
        have hRn_den : R_next.lift.density = d_next := hR0.2.2.2.2.1
        have hRn_raw : R_next.lift.rawMetric = g_next := hR0.2.2.2.2.2.2.1
        have hRn_sym : ∀ ε x a₁ b₁, R_next.lift.rawMetric ε x a₁ b₁ =
            R_next.lift.rawMetric ε x b₁ a₁ := hR0.2.2.2.2.2.2.2.2.2.2.2.1
        -- Step 10: Propagate Moser-normalized + strict V2 invariants and assemble full §5 step
        have hDenNext0 : den_next 0 = 1 := by
          have hm0 : metricPair FixedTangent.metric 0 0 = 0 := by simp [metricPair]
          have hC0 : C.density 0 = 1 := hInvP.1.2.2.2.2.1
          dsimp only [den_next]
          rw [hm0, mul_zero, map_zero, mul_zero, add_zero, hDenPre0, hC0, sft_jetCoeffLift_one]
        have hDNext0Trunc : jetTrunc (N + 1) (fun ε => R_next.lift.density ε 0) = 1 := by
          rw [hRn_den, ← (hDen_next 0 (mem_ball_self hGraph_n.2.2.1)).2.2]
          exact hDenNext0
        have hFlatPtNext : ∀ i j, ∀ z ∈ next1.overlap i j,
            (fun q => residue (N + 1) (next1.point i j z q)) = k5Transition i j z := by
          intro i j z hz
          rw [← hres_n.2 i j z hz]
          funext q
          exact (hJC.1.1 (N + 1) _).symm
        have hFlatDenNext : ∀ᶠ x in 𝓝 (0 : MPt), residue (N + 1) (den_next x) = 1 := by
          filter_upwards [hFlatDen_pre] with x hx
          dsimp only [den_next]
          rw [map_add, map_mul, sft_residue_highestGenerator, zero_mul, add_zero]
          exact hx
        have hFlatGNext : ∀ᶠ x in 𝓝 (0 : MPt), ∀ i : K5Chart, ∀ q : K5Dir,
            residue (N + 1) (next.graph i x q) = ft2FlatScalar i x q :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hGraph_n.2.2.1)) fun x hx i q =>
            hGraph_n.2.2.2.2.2.2.2.1 i x hx q
        have hNorm4Next : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a₁ b₁ : Bool,
            next.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
              algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hGraph_n.2.2.1)) fun x hx =>
            hNorm4_n x hx
        let O0 : Sec5StepOutput N := ⟨next1, R_next, zeroLift, trial1, T, before1, K⟩
        have hR' : Sec5StepTrialReadout C O0 :=
          ⟨hT_sr, fun _ _ => rfl, hTrialSchoutenZero,
            Filter.Eventually.of_forall fun q a₁ b₁ => hT_sym q.1 q.2 a₁ b₁, hTrialFlat⟩
        have h4' : Sec5StepCorrectedAtlasCore P a p C (ft3FillTrialCurvature O0) := by
          dsimp only [Sec5StepCorrectedAtlasCore, ft3FillTrialCurvature, O0]
          rw [hT_raw]
          exact hS4_core
        have h5' : Sec5StepBeforeConstantCore C O0 :=
          ⟨hK_reb.1, fun _ _ => ⟨subset_rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, hK_def,
            hDenPre0, hGradPre⟩
        have hCorrNext : IsCorrectedSourceStage (a.label p) (a.input p) next1 R_next := by
          refine ⟨hRn_sr, ⟨hRn_sr.2.2.1, hDNext0Trunc, hRn_def⟩, hRn_strictTr2.1.1, hRn_strictAff2.1.1,
            hDenNext0, ?_, ?_⟩
          · intro x hx b c
            rw [hRn_pr] at hx
            rw [hRn_raw]
            exact hRic_next x hx b c
          · intro r' a₁ j
            rw [hRn_raw]
            exact hRec_next r' a₁ j
        have hMkNext : IsSec5ReadoutMarked (N + 1) R_next :=
          ⟨Filter.Eventually.of_forall fun q a₁ b₁ => hRn_sym q.1 q.2 a₁ b₁, fun a₁ b₁ => by
            rw [hRn_raw]
            exact hGram_next a₁ b₁⟩
        have h6' : Sec5StepConstantCorrectionCore a p O0 := by
          refine ⟨hCorrNext, fun x => ?_, hMkNext⟩
          show den_next x = den_pre x + highestGenerator N * algebraMap ℂ _
            (((if N = 0 then a.label p else 0) -
              ampTaylorCoeff (fun ε => generationEinsteinTrace (K.lift.rawMetric ε) 0) (N + 1)) /
              12 * metricPair FixedTangent.metric x x)
          rw [hK_raw]
        have h3' : Sec5StepTrialCurvatureCore (ft3FillTrialCurvature O0) :=
          C_5_ft14_base_stage_v1.2.2.2.2.2.2 hSch hR'
        obtain ⟨h1c, hRc, h3c, h4c, h5c, h6c⟩ :=
          C_5_ft14_base_stage_v1.2.2.2.2.2.1 (O := ft3FillTrialCurvature O0) hRep_next hR' h3' h4' h5' h6'
        obtain ⟨hFullStep, hFullMk⟩ :=
          C_5_ft14_base_stage_v1.2.2.2.2.1 h1c hRc h3c h4c h5c h6c
        let Ofin : Sec5StepOutput N :=
          ft3FillStoredFields C (ft3FillOpticalClass (ft3FillTrialCurvature O0))
        have hStrictNext2 : IsStrictCorrectedSourceStageV2 (a.label p) (a.input p) Ofin.next Ofin.nextReadout :=
          ⟨hCorrNext, hRn_strictMult2, hRn_strictTr2, hRn_strictAff2⟩
        have hStrictMult_K2 : IsStrictSourceContactMultiplierV2 Ofin.beforeConstant Ofin.beforeConstantReadout :=
          hStrictMult_K
        exact ⟨Ofin, fun _ =>
          ⟨hFullStep, ⟨hT_an, hK_reb.2, hStrictMult_K2, fun _ => rfl, fun _ _ => rfl⟩,
            hFlatPtNext, hFlatDenNext, hFlatGNext, hNorm4Next, hRn_an, hFullMk, hStrictNext2⟩⟩
      · exact ⟨sec5JunkOutput N, fun h => absurd h hp⟩
    choose O hO using hex
    exact ⟨O, fun p hp => ⟨(hO p hp).1, (hO p hp).2.1⟩, fun p hp => (hO p hp).2.2⟩
  obtain ⟨E, hE, hSupp, hJ, hOut⟩ :=
    C_5_ft14_base_stage_v1.2.2.2.1 P hP a J Q hBase hInd
  refine ⟨E, ⟨hE, fun p hp N => ?_⟩, ?_, fun p hp N => (hJ N p hp).2.2.2.2.2.1, hSupp⟩
  · obtain ⟨O, ⟨_, _, hStrictK2, hChEq, hOvEq⟩, hOn, -, -, -, -, hOb, hObr⟩ := hOut p hp N
    refine ⟨(hJ N p hp).2.2.2.2.2.2, ?_, ?_, ?_⟩
    · rwa [← hOb, ← hObr]
    · intro i; rw [← hOb, ← hOn]; exact hChEq i
    · intro i j; rw [← hOb, ← hOn]; exact hOvEq i j
  · intro p hp N
    obtain ⟨O, ⟨hAnT, hAnK, _⟩, -, -, -, hOt, hOtr, hOb, hObr⟩ := hOut p hp N
    refine ⟨(hJ N p hp).2.2.2.2.1, ?_, ?_⟩
    · rwa [← hOt, ← hOtr]
    · rwa [← hOb, ← hObr]

/-- Conditional assembly of `FNCTranscriptSupplyStrictAV2` from step supplies on a presentation `P`. -/
private theorem strict_fncTranscriptSupplyStrictAV2_of_step_parts [SupplyHyp T_5_4_strict_v2_flat_base_v1] [SupplyHyp T_5_7_strict_contact_multiplier_v1] [SupplyHyp T_5_4_strict_step_tractor_affine_v2] [SupplyHyp T_5_ft14_base_stage_v1] [SupplyHyp T_5_ft14_light_stage_readout_v1] [SupplyHyp T_5_ft14_step_jet_calculus_v1] [SupplyHyp T_5_ft14_step_moser_graph_v1] [SupplyHyp T_5_ft14_step_tractor_affine_v1] [SupplyHyp T_5_ft14_trial_schouten_zero_v1] [SupplyHyp T_5_ft3_trial_schouten_v1] [SupplyHyp T_5_ft5_nine_density_v1] [SupplyHyp T_5_ideal_calculus] [SupplyHyp T_5_jet_coeff_basic] [SupplyHyp T_5_jet_lift] [SupplyHyp T_6_jet_trunc_lift] [SupplyHyp T_6_jet_trunc_residue] [SupplyHyp T_6_jet_trunc_truncate] [SupplyHyp T_holo_osgood]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (hCoch : IsFixedSec5CochainOperations P)
    (R_guard : ℝ)
    (hParts : ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      FT14StepS1Supply P R_guard a ∧ FT14StepS4Supply P R_guard a ∧
      FT14StepS5Supply P R_guard a ∧ FT14StepS6MetricSupply P R_guard a) :
    FNCTranscriptSupplyStrictAV2 := by
  refine ⟨P, hP, hCoch, fun k a ha => ?_⟩
  obtain ⟨h1, h4, h5, h6⟩ := hParts k a ha
  obtain ⟨E, hE, hAn, hMk, -⟩ :=
    strict_ft14_transcript_exists_of_step_parts_v2 P hP R_guard a h1 h4 h5 h6
  exact ⟨E, hE, hAn, hMk⟩

/-- Unconditional V2 strict §5 transcript supply `FNCTranscriptSupplyStrictAV2` on
`ft14MainPresentation` at `R_guard = 3`, closing all audit findings on M1 and M2 end-to-end. -/
private theorem strict_fnc_transcript_supply_strict_a_v2 [SupplyHyp T_5_4_strict_v2_flat_base_v1] [SupplyHyp T_5_7_strict_contact_multiplier_v1] [SupplyHyp T_5_4_strict_step_tractor_affine_v2] [SupplyHyp T_5_ft14_base_stage_v1] [SupplyHyp T_5_ft14_fixed_presentation_v1] [SupplyHyp T_5_ft14_light_stage_readout_v1] [SupplyHyp T_5_ft14_step_jet_calculus_v1] [SupplyHyp T_5_ft14_step_moser_graph_v1] [SupplyHyp T_5_ft14_step_s1_unconditional_v1] [SupplyHyp T_5_ft14_step_s4_unconditional_v1] [SupplyHyp T_5_ft14_step_s5_unconditional_v1] [SupplyHyp T_5_ft14_step_s6_unconditional_v1] [SupplyHyp T_5_ft14_step_tractor_affine_v1] [SupplyHyp T_5_ft14_trial_schouten_zero_v1] [SupplyHyp T_5_ft3_trial_schouten_v1] [SupplyHyp T_5_ft5_nine_density_v1] [SupplyHyp T_5_ideal_calculus] [SupplyHyp T_5_jet_coeff_basic] [SupplyHyp T_5_jet_lift] [SupplyHyp T_6_jet_trunc_lift] [SupplyHyp T_6_jet_trunc_residue] [SupplyHyp T_6_jet_trunc_truncate] [SupplyHyp T_holo_osgood] : FNCTranscriptSupplyStrictAV2 := by
  rcases C_5_ft14_fixed_presentation_v1 with ⟨_, _, _, _, _, _, _, _, _, hGen, hFix, _⟩
  exact strict_fncTranscriptSupplyStrictAV2_of_step_parts ft14MainPresentation hGen hFix 3 fun k a ha =>
    ⟨C_5_ft14_step_s1_unconditional_v1.2 a ha,
     C_5_ft14_step_s4_unconditional_v1 a ha,
     C_5_ft14_step_s5_unconditional_v1.2.2 a,
     C_5_ft14_step_s6_unconditional_v1.2 a ha⟩



@[expose] public section

theorem S_5_fnc_transcript_supply_strict_a_v2_v1
    (h_1 : T_5_4_strict_v2_flat_base_v1)
    (h_2 : T_5_7_strict_contact_multiplier_v1)
    (h_3 : T_5_4_strict_step_tractor_affine_v2)
    (h_4 : T_5_ft14_base_stage_v1)
    (h_5 : T_5_ft14_fixed_presentation_v1)
    (h_6 : T_5_ft14_light_stage_readout_v1)
    (h_7 : T_5_ft14_step_jet_calculus_v1)
    (h_8 : T_5_ft14_step_moser_graph_v1)
    (h_9 : T_5_ft14_step_s1_unconditional_v1)
    (h_10 : T_5_ft14_step_s4_unconditional_v1)
    (h_11 : T_5_ft14_step_s5_unconditional_v1)
    (h_12 : T_5_ft14_step_s6_unconditional_v1)
    (h_13 : T_5_ft14_step_tractor_affine_v1)
    (h_14 : T_5_ft14_trial_schouten_zero_v1)
    (h_15 : T_5_ft3_trial_schouten_v1)
    (h_16 : T_5_ft5_nine_density_v1)
    (h_17 : T_5_ideal_calculus)
    (h_18 : T_5_jet_coeff_basic)
    (h_19 : T_5_jet_lift)
    (h_20 : T_6_jet_trunc_lift)
    (h_21 : T_6_jet_trunc_residue)
    (h_22 : T_6_jet_trunc_truncate)
    (h_23 : T_holo_osgood) :
    T_5_fnc_transcript_supply_strict_a_v2 := by
  have : SupplyHyp T_5_4_strict_v2_flat_base_v1 := ⟨h_1⟩
  have : SupplyHyp T_5_7_strict_contact_multiplier_v1 := ⟨h_2⟩
  have : SupplyHyp T_5_4_strict_step_tractor_affine_v2 := ⟨h_3⟩
  have : SupplyHyp T_5_ft14_base_stage_v1 := ⟨h_4⟩
  have : SupplyHyp T_5_ft14_fixed_presentation_v1 := ⟨h_5⟩
  have : SupplyHyp T_5_ft14_light_stage_readout_v1 := ⟨h_6⟩
  have : SupplyHyp T_5_ft14_step_jet_calculus_v1 := ⟨h_7⟩
  have : SupplyHyp T_5_ft14_step_moser_graph_v1 := ⟨h_8⟩
  have : SupplyHyp T_5_ft14_step_s1_unconditional_v1 := ⟨h_9⟩
  have : SupplyHyp T_5_ft14_step_s4_unconditional_v1 := ⟨h_10⟩
  have : SupplyHyp T_5_ft14_step_s5_unconditional_v1 := ⟨h_11⟩
  have : SupplyHyp T_5_ft14_step_s6_unconditional_v1 := ⟨h_12⟩
  have : SupplyHyp T_5_ft14_step_tractor_affine_v1 := ⟨h_13⟩
  have : SupplyHyp T_5_ft14_trial_schouten_zero_v1 := ⟨h_14⟩
  have : SupplyHyp T_5_ft3_trial_schouten_v1 := ⟨h_15⟩
  have : SupplyHyp T_5_ft5_nine_density_v1 := ⟨h_16⟩
  have : SupplyHyp T_5_ideal_calculus := ⟨h_17⟩
  have : SupplyHyp T_5_jet_coeff_basic := ⟨h_18⟩
  have : SupplyHyp T_5_jet_lift := ⟨h_19⟩
  have : SupplyHyp T_6_jet_trunc_lift := ⟨h_20⟩
  have : SupplyHyp T_6_jet_trunc_residue := ⟨h_21⟩
  have : SupplyHyp T_6_jet_trunc_truncate := ⟨h_22⟩
  have : SupplyHyp T_holo_osgood := ⟨h_23⟩
  exact strict_fnc_transcript_supply_strict_a_v2

end

end ProjectiveTwistorEinsteinGerms.Cards

end
