module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_moser_graph_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_family_holo_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_contact
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_generated_stage_null_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_lifted_correction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_normalized_trial_all_graph_laws_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_scalar_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_point_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_cech_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_moser_trial_scalar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_normalized_scalar_graph_primitive
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_inner
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Proof of `T_5_9_family_moser_graph_v1` (Block I-A, Card A4)

Constructs the family-uniform Moser scalar graph extension and whole-sky eikonal vanishing on a
precompact open parameter neighborhood `V' ⊆ closure V' ⊆ V`:
1. Uniform `(p, x)`-holomorphicity of `finiteTrialScalarResidual` on
   `(V ×ˢ ball 0 r_pt_0) ×ˢ p1p1Overlap R_hi σ τ`;
2. Global 4-corner-normalized Čech primitive via `T_5_normalized_scalar_graph_primitive` over
   `E := GenerationParam k × MPt`, giving jointly `(p, x, q)`-holomorphic `f'`;
3. Joint `(p, ε, x)`-analyticity of `trialMetricOfGraph` and its inverse `G` on
   `V' ×ˢ (ball 0 η_m ×ˢ ball 0 r_pt)` via Card A2 clause (8), combined with fiberwise
   `T_5_moser_generated_stage_null_sky_v1` and the identity theorem on `ball (0 : MPt) r_pt`
   to achieve a `p`-uniform spatial eikonal radius `r_pt`;
4. Paired-tube shrinking and cutoff graph assembly satisfying `IsFamilyUniformGraphData`.
-/

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter Set
open scoped Topology BigOperators Classical

private class P59MGCtx : Prop where
  f_hHolo : T_5_9_family_holo_tools_v1
  f_hCoc : T_5_flat_charts_cocycle
  f_hCon : T_5_flat_charts_contact
  f_hJetC : T_5_ft14_step_jet_calculus_v1
  f_hIdCalc : T_5_ideal_calculus
  f_hJBasic : T_5_jet_coeff_basic
  f_hJLift : T_5_jet_lift
  f_hNullSky : T_5_moser_generated_stage_null_sky_v1
  f_hLiftCorr : T_5_moser_lifted_correction_v1
  f_hAllLaws : T_5_moser_normalized_trial_all_graph_laws_v1
  f_hScalFam : T_5_moser_scalar_family_v1
  f_hPtRest : T_5_moser_trial_point_restriction_v1
  f_hTriCech : T_5_moser_trial_scalar_cech_v1
  f_hTriScal : T_5_moser_trial_scalar_v1
  f_hNormPrim : T_5_normalized_scalar_graph_primitive
  f_hAmp : T_6_amp_coeff_spatial_deriv
  f_hJTrunc : T_6_jet_coeff_trunc_formula
  f_hCompIn : T_6_jet_multivariate_comp_inner
  f_hCompLift : T_6_jet_multivariate_comp_lift
  f_hCompVec : T_6_jet_multivariate_comp_vec
  f_hTruncLift : T_6_jet_trunc_lift
  f_hTruncRes : T_6_jet_trunc_residue
  f_hOsg : T_holo_osgood

private abbrev hHolo [h : P59MGCtx] : T_5_9_family_holo_tools_v1 := h.f_hHolo
private abbrev hCoc [h : P59MGCtx] : T_5_flat_charts_cocycle := h.f_hCoc
private abbrev hCon [h : P59MGCtx] : T_5_flat_charts_contact := h.f_hCon
private abbrev hJetC [h : P59MGCtx] : T_5_ft14_step_jet_calculus_v1 := h.f_hJetC
private abbrev hIdCalc [h : P59MGCtx] : T_5_ideal_calculus := h.f_hIdCalc
private abbrev hJBasic [h : P59MGCtx] : T_5_jet_coeff_basic := h.f_hJBasic
private abbrev hJLift [h : P59MGCtx] : T_5_jet_lift := h.f_hJLift
private abbrev hNullSky [h : P59MGCtx] : T_5_moser_generated_stage_null_sky_v1 := h.f_hNullSky
private abbrev hLiftCorr [h : P59MGCtx] : T_5_moser_lifted_correction_v1 := h.f_hLiftCorr
private abbrev hAllLaws [h : P59MGCtx] : T_5_moser_normalized_trial_all_graph_laws_v1 := h.f_hAllLaws
private abbrev hScalFam [h : P59MGCtx] : T_5_moser_scalar_family_v1 := h.f_hScalFam
private abbrev hPtRest [h : P59MGCtx] : T_5_moser_trial_point_restriction_v1 := h.f_hPtRest
private abbrev hTriCech [h : P59MGCtx] : T_5_moser_trial_scalar_cech_v1 := h.f_hTriCech
private abbrev hTriScal [h : P59MGCtx] : T_5_moser_trial_scalar_v1 := h.f_hTriScal
private abbrev hNormPrim [h : P59MGCtx] : T_5_normalized_scalar_graph_primitive := h.f_hNormPrim
private abbrev hAmp [h : P59MGCtx] : T_6_amp_coeff_spatial_deriv := h.f_hAmp
private abbrev hJTrunc [h : P59MGCtx] : T_6_jet_coeff_trunc_formula := h.f_hJTrunc
private abbrev hCompIn [h : P59MGCtx] : T_6_jet_multivariate_comp_inner := h.f_hCompIn
private abbrev hCompLift [h : P59MGCtx] : T_6_jet_multivariate_comp_lift := h.f_hCompLift
private abbrev hCompVec [h : P59MGCtx] : T_6_jet_multivariate_comp_vec := h.f_hCompVec
private abbrev hTruncLift [h : P59MGCtx] : T_6_jet_trunc_lift := h.f_hTruncLift
private abbrev hTruncRes [h : P59MGCtx] : T_6_jet_trunc_residue := h.f_hTruncRes
private abbrev hOsg [h : P59MGCtx] : T_holo_osgood := h.f_hOsg

/-! ## Section 1: Basic tube, direction, and jet helpers -/

private theorem p59_mg_k5Transition_2 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 2 = if i.2 = j.2 then z 2 else (z 2)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem p59_mg_k5Transition_4 (i j : K5Chart) (z : P9Pt) :
    k5Transition i j z 4 = if i.1 = j.1 then z 4 else (z 4)⁻¹ := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> rfl

private theorem p59_mg_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  have hlt : ∀ (d : Fin 5) (c : ℝ), IsOpen {x : P9Pt | ‖x d‖ < c} := fun d c =>
    isOpen_lt (continuous_apply d).norm continuous_const
  exact (hlt 0 δ).inter ((hlt 1 δ).inter ((hlt 3 δ).inter ((hlt 2 R).inter (hlt 4 R))))

private theorem p59_mg_isOpen_k5Overlap (i j : K5Chart) : IsOpen (k5Overlap i j) := by
  have hne : ∀ (P : Prop) (d : Fin 5), IsOpen {x : P9Pt | P → x d ≠ 0} := fun P d => by
    by_cases h : P
    · simpa [h] using isOpen_ne.preimage (continuous_apply d)
    · simp [h]
  exact (hne (i.1 ≠ j.1) 4).inter (hne (i.2 ≠ j.2) 2)

private theorem p59_mg_isOpen_supplementTubeOverlap [P59MGCtx]
    (δ R : ℝ) (i j : K5Chart) : IsOpen (supplementTubeOverlap δ R i j) := by
  have hcont : ContinuousOn (k5Transition i j) (k5Overlap i j) := fun z hz =>
    (hCon.1 i j z hz).1.continuousAt.continuousWithinAt
  have hpre : IsOpen (k5Overlap i j ∩ k5Transition i j ⁻¹' k5Tube δ R) :=
    hcont.isOpen_inter_preimage (p59_mg_isOpen_k5Overlap i j) (p59_mg_isOpen_k5Tube δ R)
  have heq : supplementTubeOverlap δ R i j =
      k5Tube δ R ∩ (k5Overlap i j ∩ k5Transition i j ⁻¹' k5Tube δ R) := by
    ext z; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩
  rw [heq]; exact (p59_mg_isOpen_k5Tube δ R).inter hpre

private theorem p59_mg_tube_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂) :
    k5Tube δ₁ r₁ ⊆ k5Tube δ₂ r₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hr, hz.2.2.2.2.trans_le hr⟩

private theorem p59_mg_overlap_sub {δ₁ δ₂ r₁ r₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hr : r₁ ≤ r₂)
    (i j : K5Chart) :
    supplementTubeOverlap δ₁ r₁ i j ⊆ supplementTubeOverlap δ₂ r₂ i j := fun _ hz =>
  ⟨p59_mg_tube_sub hδ hr hz.1, hz.2.1, p59_mg_tube_sub hδ hr hz.2.2⟩

private theorem p59_mg_annulus_of_overlap {δ r : ℝ} (hr : 1 < r) (i j : K5Chart) {z : P9Pt}
    (hz : z ∈ supplementTubeOverlap δ r i j) :
    (i.2 ≠ j.2 → r⁻¹ < ‖z 2‖) ∧ (i.1 ≠ j.1 → r⁻¹ < ‖z 4‖) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  refine ⟨fun h2 => ?_, fun h1 => ?_⟩
  · have hinv : ‖(z 2)⁻¹‖ < r := by
      have h := hz.2.2.2.2.2.1; rw [p59_mg_k5Transition_2] at h; simpa [h2] using h
    have hz2 : 0 < ‖z 2‖ := norm_pos_iff.mpr (hz.2.1.2 h2)
    rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz2] at hinv
    rw [inv_eq_one_div, div_lt_iff₀ hr0]; linarith
  · have hinv : ‖(z 4)⁻¹‖ < r := by
      have h := hz.2.2.2.2.2.2; rw [p59_mg_k5Transition_4] at h; simpa [h1] using h
    have hz4 : 0 < ‖z 4‖ := norm_pos_iff.mpr (hz.2.1.1 h1)
    rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz4] at hinv
    rw [inv_eq_one_div, div_lt_iff₀ hr0]; linarith

private theorem p59_mg_dirDomain_eq_ball {R : ℝ} (hR : 0 < R) :
    finiteScalarDirectionDomain R = ball (0 : K5Dir) R := by
  ext q
  simp only [finiteScalarDirectionDomain, Set.mem_ofPred_eq, mem_ball_zero_iff,
    pi_norm_lt_iff hR, Fin.forall_fin_two]

private theorem p59_mg_jetLift_eq_sum [P59MGCtx] (M : ℕ) (a : JetAlgebra M) (ε : ℂ) :
    jetLift M a ε = ∑ l ∈ Finset.range (M + 1), jetCoeff M a l * ε ^ l := by
  refine Polynomial.eval_eq_sum_range' (p := coefficientPolynomial M a) (n := M + 1)
    (Nat.lt_add_one_iff.mpr ?_) ε
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  exact fun k hk => (hJBasic M).2.2.1 a k hk

private theorem p59_mg_residue_restriction (N : ℕ) (a : JetAlgebra (N + 1)) :
    residue N (restriction N a) = residue (N + 1) a := by
  induction a using AdjoinRoot.induction_on with
  | ih p =>
    change residue N (truncate (Nat.le_succ N) (AdjoinRoot.mk (vanishingPolynomial (N + 1)) p)) =
      residue (N + 1) (AdjoinRoot.mk (vanishingPolynomial (N + 1)) p)
    rw [truncate_mk, residue_mk, residue_mk]

private theorem p59_mg_jetCoeffLift_algebraMap [P59MGCtx]
    (N : ℕ) (c : ℂ) :
    jetCoeffLift N (algebraMap ℂ (JetAlgebra N) c) = algebraMap ℂ (JetAlgebra (N + 1)) c := by
  apply (hJBasic (N + 1)).2.2.2.2.2
  intro k _
  rw [(hJLift N).2.1, (hJBasic N).2.2.2.1, (hJBasic (N + 1)).2.2.2.1]

private theorem p59_mg_jetCoeff_all_diff [P59MGCtx]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {M : ℕ} {U : Set E}
    {f : E → JetAlgebra M} (hf : ∀ l ≤ M, DifferentiableOn ℂ (fun x => jetCoeff M (f x) l) U) :
    JetHolomorphicOn M f U := by
  intro l
  by_cases hl : l ≤ M
  · exact hf l hl
  · exact (differentiableOn_const (0 : ℂ)).congr fun x _ => (hJBasic M).2.2.1 (f x) l (not_le.mp hl)

private theorem p59_mg_polyLift_analyticAt [P59MGCtx]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {M : ℕ} (f : E → JetAlgebra M)
    (hf : JetHolomorphicOn M f U) {z : E} (hz : z ∈ U) :
    AnalyticAt ℂ (fun p : ℂ × E => jetLift M (f p.2) p.1) (0, z) := by
  have e : (fun p : ℂ × E => jetLift M (f p.2) p.1) =
      fun p => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f p.2) l * p.1 ^ l :=
    funext fun p => p59_mg_jetLift_eq_sum M (f p.2) p.1
  rw [e]
  refine Finset.analyticAt_fun_sum (f := fun l (p : ℂ × E) => jetCoeff M (f p.2) l * p.1 ^ l)
    (Finset.range (M + 1)) fun l _ => ?_
  have hc : AnalyticAt ℂ (fun w : E => jetCoeff M (f w) l) z :=
    hOsg E U (fun w => jetCoeff M (f w) l) hU (hf l) z hz
  exact (AnalyticAt.comp (g := fun w : E => jetCoeff M (f w) l) (f := Prod.snd) hc
    analyticAt_snd).fun_mul (analyticAt_fst.pow l)

private theorem p59_mg_shrink_finiteContactStage [P59MGCtx] {M : ℕ} {S : GenerationStage M}
    {δ r δ' r' : ℝ} (hδ' : 0 < δ') (hδ_le : δ' ≤ δ) (hr' : 1 < r') (hr_le : r' ≤ r)
    (hch : S.chart = fun _ => k5Tube δ r) (hov : S.overlap = supplementTubeOverlap δ r)
    (hfin : IsFiniteContactStage S)
    (hflat : ∀ i j, ∀ z ∈ S.overlap i j, (fun q => residue M (S.point i j z q)) = k5Transition i j z)
    (g' : K5Chart → MPt → K5Dir → JetAlgebra M) :
    IsFiniteContactStage
      { S with chart := fun _ => k5Tube δ' r', overlap := supplementTubeOverlap δ' r', graph := g' } := by
  have hch_sub : ∀ i, k5Tube δ' r' ⊆ S.chart i := fun i => by
    rw [hch]; exact p59_mg_tube_sub hδ_le hr_le
  have hov_sub : ∀ i j, supplementTubeOverlap δ' r' i j ⊆ S.overlap i j := fun i j => by
    rw [hov]; exact p59_mg_overlap_sub hδ_le hr_le i j
  refine ⟨⟨δ', r', hδ', hr', fun _ => Subset.rfl⟩,
    fun i j => ⟨p59_mg_isOpen_supplementTubeOverlap δ' r' i j, fun _ hz => hz.1⟩,
    fun i => ⟨?_, fun z hz q => (hfin.2.2.1 i).2 z (hch_sub i hz) q⟩,
    fun i j z hz _ hkov htr => ⟨hz, hkov, htr⟩,
    fun i j q m => (hfin.2.2.2.2.1 i j q m).mono (hov_sub i j),
    fun i j z hz => ?_,
    fun i j l z hz hjl => ?_⟩
  · ext z
    have hid := hCoc.1 i z
    exact ⟨fun h => h.1, fun h => ⟨h, hid.1, hid.2.1.symm ▸ h⟩⟩
  · have hres := hflat i j z (hov_sub i j hz)
    have hback := hCoc.2.1 i j z hz.2.1
    refine ⟨?_, (hfin.2.2.2.2.2.1 i j z (hov_sub i j hz)).2⟩
    rw [hres]; exact ⟨hz.2.2, hback.1, hback.2.symm ▸ hz.1⟩
  · have hres := hflat i j z (hov_sub i j hz)
    rw [hres] at hjl
    have hcoc := hCoc.2.2.1 i j l z hz.2.1 hjl.2.1
    refine ⟨⟨hz.1, hcoc.1, hcoc.2.1 ▸ hjl.2.2⟩, ?_⟩
    have hjl_old : (fun q => residue M (S.point i j z q)) ∈ S.overlap j l := by
      rw [hres]; exact hov_sub j l hjl
    exact (hfin.2.2.2.2.2.2 i j l z (hov_sub i j hz) hjl_old).2

private theorem p59_mg_ft2FlatScalar_jet (i : K5Chart) (x : MPt) (q : K5Dir) :
    k5Jet1 (ft2FlatScalar i x) q =
      ![x (p1Hat i.2, p1Hat i.1) + q 1 * x (p1Hat i.2, p1Other i.1),
        x (p1Other i.2, p1Hat i.1) + q 1 * x (p1Other i.2, p1Other i.1), q 0,
        -(x (p1Hat i.2, p1Other i.1) + q 0 * x (p1Other i.2, p1Other i.1)), q 1] := by
  let a := x (p1Hat i.2, p1Hat i.1)
  let b := x (p1Other i.2, p1Hat i.1)
  let c := x (p1Hat i.2, p1Other i.1)
  let d := x (p1Other i.2, p1Other i.1)
  let π₀ := (ContinuousLinearMap.proj 0 : K5Dir →L[ℂ] ℂ)
  let π₁ := (ContinuousLinearMap.proj 1 : K5Dir →L[ℂ] ℂ)
  have h := (((hasFDerivAt_const (𝕜 := ℂ) a q).add (π₀.hasFDerivAt.mul_const b)).add
    (π₁.hasFDerivAt.mul_const c)).add ((π₀.hasFDerivAt.mul π₁.hasFDerivAt).mul_const d)
  unfold k5Jet1
  have eqd : fderiv ℂ (ft2FlatScalar i x) q = _ := h.fderiv
  rw [eqd]
  funext l
  fin_cases l <;> simp [ft2FlatScalar, π₀, π₁, b, c, d] <;> ring

private theorem p59_mg_ft2_change (i j : K5Chart) (x : MPt) (q : K5Dir)
    (valid : k5Jet1 (ft2FlatScalar i x) q ∈ k5Overlap i j) :
    k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) =
      k5Jet1 (ft2FlatScalar j x) ![if i.2 = j.2 then q 0 else (q 0)⁻¹,
        if i.1 = j.1 then q 1 else (q 1)⁻¹] := by
  obtain ⟨i1, i2⟩ := i; obtain ⟨j1, j2⟩ := j; obtain ⟨h₁, h₀⟩ := valid
  rw [p59_mg_ft2FlatScalar_jet, p59_mg_ft2FlatScalar_jet]
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
    simp_all [k5Jet1, k5Transition, k5FlipPi, k5FlipKappa, p1Hat, p1Other]
  all_goals repeat' apply And.intro
  all_goals field_simp [*]
  all_goals ring

private theorem p59_mg_flatJet_in_tubeOverlap {δ_C R_C R_hi η : ℝ}
    (hR_hi : 1 < R_hi) (hR_lt : R_hi < R_C) (_hη : 0 < η) (hbd : (1 + R_hi) * η < δ_C)
    {x : MPt} (hx : x ∈ ball (0 : MPt) η) (σ τ : P1P1Chart) {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap R_hi σ τ) :
    k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ supplementTubeOverlap δ_C R_C σ.swap τ.swap := by
  have hR_hi0 : 0 < R_hi := zero_lt_one.trans hR_hi
  have hx_entry : ∀ u : Index, ‖x u‖ < η := fun u =>
    (norm_le_pi_norm x u).trans_lt (mem_ball_zero_iff.mp hx)
  have hjet_in : ∀ (m : K5Chart) (q : K5Dir), ‖q 0‖ < R_hi → ‖q 1‖ < R_hi →
      k5Jet1 (ft2FlatScalar m x) q ∈ k5Tube δ_C R_C := by
    intro m q hq0 hq1
    rw [p59_mg_ft2FlatScalar_jet]
    have hb0 : ‖x (p1Hat m.2, p1Hat m.1) + q 1 * x (p1Hat m.2, p1Other m.1)‖ < δ_C := by
      calc ‖x (p1Hat m.2, p1Hat m.1) + q 1 * x (p1Hat m.2, p1Other m.1)‖
          ≤ ‖x (p1Hat m.2, p1Hat m.1)‖ + ‖q 1 * x (p1Hat m.2, p1Other m.1)‖ := norm_add_le _ _
        _ = ‖x (p1Hat m.2, p1Hat m.1)‖ + ‖q 1‖ * ‖x (p1Hat m.2, p1Other m.1)‖ := by rw [norm_mul]
        _ < η + R_hi * η := add_lt_add (hx_entry _)
              (mul_lt_mul' hq1.le (hx_entry _) (norm_nonneg _) hR_hi0)
        _ = (1 + R_hi) * η := by ring
        _ < δ_C := hbd
    have hb1 : ‖x (p1Other m.2, p1Hat m.1) + q 1 * x (p1Other m.2, p1Other m.1)‖ < δ_C := by
      calc ‖x (p1Other m.2, p1Hat m.1) + q 1 * x (p1Other m.2, p1Other m.1)‖
          ≤ ‖x (p1Other m.2, p1Hat m.1)‖ + ‖q 1 * x (p1Other m.2, p1Other m.1)‖ := norm_add_le _ _
        _ = ‖x (p1Other m.2, p1Hat m.1)‖ + ‖q 1‖ * ‖x (p1Other m.2, p1Other m.1)‖ := by rw [norm_mul]
        _ < η + R_hi * η := add_lt_add (hx_entry _)
              (mul_lt_mul' hq1.le (hx_entry _) (norm_nonneg _) hR_hi0)
        _ = (1 + R_hi) * η := by ring
        _ < δ_C := hbd
    have hb3 : ‖-(x (p1Hat m.2, p1Other m.1) + q 0 * x (p1Other m.2, p1Other m.1))‖ < δ_C := by
      rw [norm_neg]
      calc ‖x (p1Hat m.2, p1Other m.1) + q 0 * x (p1Other m.2, p1Other m.1)‖
          ≤ ‖x (p1Hat m.2, p1Other m.1)‖ + ‖q 0 * x (p1Other m.2, p1Other m.1)‖ := norm_add_le _ _
        _ = ‖x (p1Hat m.2, p1Other m.1)‖ + ‖q 0‖ * ‖x (p1Other m.2, p1Other m.1)‖ := by rw [norm_mul]
        _ < η + R_hi * η := add_lt_add (hx_entry _)
              (mul_lt_mul' hq0.le (hx_entry _) (norm_nonneg _) hR_hi0)
        _ = (1 + R_hi) * η := by ring
        _ < δ_C := hbd
    exact ⟨hb0, hb1, hb3, hq0.trans hR_lt, hq1.trans hR_lt⟩
  have hkov : k5Jet1 (ft2FlatScalar σ.swap x) ![p.1, p.2] ∈ k5Overlap σ.swap τ.swap := by
    have hpos : 0 < R_hi⁻¹ := inv_pos.mpr hR_hi0
    exact ⟨fun h1 => norm_pos_iff.mp (hpos.trans (hp.2.2 h1)),
      fun h2 => norm_pos_iff.mp (hpos.trans (hp.1.2 h2))⟩
  have hq0' : ‖if σ.swap.2 = τ.swap.2 then p.1 else p.1⁻¹‖ < R_hi := by
    split_ifs with h
    · exact hp.1.1
    · have hgt : R_hi⁻¹ < ‖p.1‖ := hp.1.2 h
      have hp1_pos : 0 < ‖p.1‖ := (inv_pos.mpr hR_hi0).trans hgt
      rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp1_pos]
      have := mul_lt_mul_of_pos_right hgt hR_hi0
      rw [inv_mul_cancel₀ hR_hi0.ne'] at this; linarith
  have hq1' : ‖if σ.swap.1 = τ.swap.1 then p.2 else p.2⁻¹‖ < R_hi := by
    split_ifs with h
    · exact hp.2.1
    · have hgt : R_hi⁻¹ < ‖p.2‖ := hp.2.2 h
      have hp2_pos : 0 < ‖p.2‖ := (inv_pos.mpr hR_hi0).trans hgt
      rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp2_pos]
      have := mul_lt_mul_of_pos_right hgt hR_hi0
      rw [inv_mul_cancel₀ hR_hi0.ne'] at this; linarith
  refine ⟨hjet_in σ.swap ![p.1, p.2] hp.1.1 hp.2.1, hkov, ?_⟩
  rw [p59_mg_ft2_change σ.swap τ.swap x ![p.1, p.2] hkov]
  exact hjet_in τ.swap _ hq0' hq1'

/-! ## Section 2: Lower-stage five-coordinate law and normalized scalar family -/

private theorem p59_mg_lower_four {N : ℕ} (C_prev : GenerationStage N) (x : MPt)
    (h4 : ∀ a₁ b₁ : Bool,
      C_prev.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) :
    finiteScalarFourEvaluation (C_prev.graph (false, false) x) =
      fun o => algebraMap ℂ (JetAlgebra N) (x o) := by
  have h00 : C_prev.graph (false, false) x ![0, 0] = algebraMap ℂ (JetAlgebra N) (x (0, 0)) := by
    simpa [ft2FlatScalar, p1Hat, p1Other] using h4 false false
  have h10 : C_prev.graph (false, false) x ![1, 0] =
      algebraMap ℂ (JetAlgebra N) (x (0, 0) + x (1, 0)) := by
    simpa [ft2FlatScalar, p1Hat, p1Other] using h4 true false
  have h01 : C_prev.graph (false, false) x ![0, 1] =
      algebraMap ℂ (JetAlgebra N) (x (0, 0) + x (0, 1)) := by
    simpa [ft2FlatScalar, p1Hat, p1Other] using h4 false true
  have h11 : C_prev.graph (false, false) x ![1, 1] =
      algebraMap ℂ (JetAlgebra N) (x (0, 0) + x (1, 0) + x (0, 1) + x (1, 1)) := by
    simpa [ft2FlatScalar, p1Hat, p1Other] using h4 true true
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · change C_prev.graph (false, false) x ![0, 0] = algebraMap ℂ (JetAlgebra N) (x (0, 0))
    exact h00
  · change C_prev.graph (false, false) x ![0, 1] - C_prev.graph (false, false) x ![0, 0] =
      algebraMap ℂ (JetAlgebra N) (x (0, 1))
    rw [h01, h00, ← map_sub]; congr 1; ring
  · change C_prev.graph (false, false) x ![1, 0] - C_prev.graph (false, false) x ![0, 0] =
      algebraMap ℂ (JetAlgebra N) (x (1, 0))
    rw [h10, h00, ← map_sub]; congr 1; ring
  · change C_prev.graph (false, false) x ![1, 1] - C_prev.graph (false, false) x ![1, 0] -
        C_prev.graph (false, false) x ![0, 1] + C_prev.graph (false, false) x ![0, 0] =
      algebraMap ℂ (JetAlgebra N) (x (1, 1))
    rw [h11, h10, h01, h00, ← map_sub, ← map_sub, ← map_add]; congr 1; ring

private theorem p59_mg_partial_analyticAt {F : ℂ × K5Dir → ℂ} {p : ℂ × K5Dir}
    (hF : AnalyticAt ℂ F p) (v : K5Dir) :
    AnalyticAt ℂ (fun u : ℂ × K5Dir => fderiv ℂ (fun q => F (u.1, q)) u.2 v) p := by
  have hfull : AnalyticAt ℂ (fun u : ℂ × K5Dir => fderiv ℂ F u ((0 : ℂ), v)) p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), v)).analyticAt _).comp
      (f := fun u => fderiv ℂ F u) hF.fderiv
  refine hfull.congr ?_
  filter_upwards [hF.eventually_analyticAt] with u hu
  have hc : HasFDerivAt (fun q : K5Dir => F (u.1, q))
      ((fderiv ℂ F u).comp (ContinuousLinearMap.inr ℂ ℂ K5Dir)) u.2 :=
    hu.differentiableAt.hasFDerivAt.comp u.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2)
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

private theorem p59_mg_k5Jet1_analyticAt {F : ℂ × K5Dir → ℂ} {p : ℂ × K5Dir}
    (hF : AnalyticAt ℂ F p) :
    AnalyticAt ℂ (fun u : ℂ × K5Dir => k5Jet1 (fun q => F (u.1, q)) u.2) p := by
  have hq : ∀ l : Fin 2, AnalyticAt ℂ (fun u : ℂ × K5Dir => u.2 l) p :=
    fun l => (analyticAt_pi_iff.mp analyticAt_snd) l
  have hd0 := p59_mg_partial_analyticAt hF (Pi.single 0 1)
  have hd1 := p59_mg_partial_analyticAt hF (Pi.single 1 1)
  refine analyticAt_pi_iff.mpr fun m => ?_
  fin_cases m
  · exact hF.fun_sub ((hq 0).fun_mul hd0)
  · exact hd0
  · exact hq 0
  · exact hd1.fun_neg
  · exact hq 1

private theorem p59_mg_k5Jet1_trunc_congr [P59MGCtx] (N : ℕ) {F G : ℂ × K5Dir → ℂ} {q₀ : K5Dir}
    (hF : AnalyticAt ℂ F (0, q₀)) (hG : AnalyticAt ℂ G (0, q₀))
    (hEq : ∀ᶠ q in 𝓝 q₀, jetTrunc N (fun ε => F (ε, q)) = jetTrunc N (fun ε => G (ε, q))) :
    ∀ᶠ q in 𝓝 q₀,
      jetTruncVec N (fun ε => k5Jet1 (fun u => F (ε, u)) q) =
        jetTruncVec N (fun ε => k5Jet1 (fun u => G (ε, u)) q) := by
  obtain ⟨r₁, hr₁, hbF⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  obtain ⟨r₂, hr₂, hbG⟩ := Metric.mem_nhds_iff.mp hG.eventually_analyticAt
  obtain ⟨r₃, hr₃, hbEq⟩ := Metric.mem_nhds_iff.mp hEq
  let r := min (min r₁ r₂) r₃
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) hr₃
  have hOnF : AnalyticOnNhd ℂ F (ball (0 : ℂ) r ×ˢ ball q₀ r) := fun p hp => hbF (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hp.1).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      ((Metric.mem_ball.mp hp.2).trans_le ((min_le_left _ _).trans (min_le_left _ _))))
  have hOnG : AnalyticOnNhd ℂ G (ball (0 : ℂ) r ×ˢ ball q₀ r) := fun p hp => hbG (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_ball.mp hp.1).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      ((Metric.mem_ball.mp hp.2).trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have hCF := hAmp K5Dir (ball q₀ r) r F isOpen_ball hr hOnF
  have hCG := hAmp K5Dir (ball q₀ r) r G isOpen_ball hr hOnG
  refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun q hq => ?_
  have hEq_q : jetTrunc N (fun ε => F (ε, q)) = jetTrunc N (fun ε => G (ε, q)) :=
    hbEq (ball_subset_ball (min_le_right _ _) hq)
  have hder_eq : ∀ v : K5Dir,
      jetTrunc N (fun ε => fderiv ℂ (fun u => F (ε, u)) q v) =
        jetTrunc N (fun ε => fderiv ℂ (fun u => G (ε, u)) q v) := by
    intro v
    apply (hJBasic N).2.2.2.2.2
    intro k hk
    rw [hJTrunc, hJTrunc]; simp only [hk, ↓reduceIte]
    have hF1 : (fun ε => fderiv ℂ (fun u => F (ε, u)) q v) =
        fun ε => iteratedFDeriv ℂ 1 (fun u => F (ε, u)) q ![v] :=
      funext fun ε => (iteratedFDeriv_one_apply (𝕜 := ℂ) (f := fun u => F (ε, u)) (x := q) ![v]).symm
    have hG1 : (fun ε => fderiv ℂ (fun u => G (ε, u)) q v) =
        fun ε => iteratedFDeriv ℂ 1 (fun u => G (ε, u)) q ![v] :=
      funext fun ε => (iteratedFDeriv_one_apply (𝕜 := ℂ) (f := fun u => G (ε, u)) (x := q) ![v]).symm
    rw [hF1, hG1, ← hCF.2 k 1 q hq ![v], ← hCG.2 k 1 q hq ![v]]
    have hcoeff_ev : (fun u => ampTaylorCoeff (fun ε => F (ε, u)) k) =ᶠ[𝓝 q]
        fun u => ampTaylorCoeff (fun ε => G (ε, u)) k := by
      filter_upwards [isOpen_ball.mem_nhds hq] with u hu
      have hju := congrArg (fun a => jetCoeff N a k) (hbEq (ball_subset_ball (min_le_right _ _) hu))
      rw [hJTrunc, hJTrunc] at hju
      simpa only [hk, ↓reduceIte] using hju
    rw [(hcoeff_ev.iteratedFDeriv ℂ 1).eq_of_nhds]
  have hFqA : AnalyticAt ℂ (fun ε => F (ε, q)) 0 :=
    (hOnF (0, q) ⟨mem_ball_self hr, hq⟩).comp (f := fun ε : ℂ => (ε, q))
      (analyticAt_id.prod analyticAt_const)
  have hGqA : AnalyticAt ℂ (fun ε => G (ε, q)) 0 :=
    (hOnG (0, q) ⟨mem_ball_self hr, hq⟩).comp (f := fun ε : ℂ => (ε, q))
      (analyticAt_id.prod analyticAt_const)
  have hFd0A : AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => F (ε, u)) q (Pi.single 0 1)) 0 :=
    (p59_mg_partial_analyticAt (hOnF (0, q) ⟨mem_ball_self hr, hq⟩) (Pi.single 0 1)).comp
      (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have hGd0A : AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => G (ε, u)) q (Pi.single 0 1)) 0 :=
    (p59_mg_partial_analyticAt (hOnG (0, q) ⟨mem_ball_self hr, hq⟩) (Pi.single 0 1)).comp
      (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have hFd1A : AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => F (ε, u)) q (Pi.single 1 1)) 0 :=
    (p59_mg_partial_analyticAt (hOnF (0, q) ⟨mem_ball_self hr, hq⟩) (Pi.single 1 1)).comp
      (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  have hGd1A : AnalyticAt ℂ (fun ε => fderiv ℂ (fun u => G (ε, u)) q (Pi.single 1 1)) 0 :=
    (p59_mg_partial_analyticAt (hOnG (0, q) ⟨mem_ball_self hr, hq⟩) (Pi.single 1 1)).comp
      (f := fun ε : ℂ => (ε, q)) (analyticAt_id.prod analyticAt_const)
  funext m
  fin_cases m
  · show jetTrunc N (fun ε => F (ε, q) - q 0 * fderiv ℂ (fun u => F (ε, u)) q (Pi.single 0 1)) =
      jetTrunc N (fun ε => G (ε, q) - q 0 * fderiv ℂ (fun u => G (ε, u)) q (Pi.single 0 1))
    rw [hJetC.1.2.2.2.2.2.2.2.2.1 N hFqA (analyticAt_const.fun_mul hFd0A),
      hJetC.1.2.2.2.2.2.2.2.2.1 N hGqA (analyticAt_const.fun_mul hGd0A),
      hJetC.1.2.2.2.2.2.2.1 N (f := fun _ => q 0) analyticAt_const hFd0A,
      hJetC.1.2.2.2.2.2.2.1 N (f := fun _ => q 0) analyticAt_const hGd0A,
      hEq_q, hder_eq (Pi.single 0 1)]
  · exact hder_eq (Pi.single 0 1)
  · rfl
  · show jetTrunc N (fun ε => -fderiv ℂ (fun u => F (ε, u)) q (Pi.single 1 1)) =
      jetTrunc N (fun ε => -fderiv ℂ (fun u => G (ε, u)) q (Pi.single 1 1))
    rw [hJetC.1.2.2.2.2.2.2.2.1 N hFd1A, hJetC.1.2.2.2.2.2.2.2.1 N hGd1A, hder_eq (Pi.single 1 1)]
  · rfl

private theorem p59_mg_lower_fiveCoord_and_action [P59MGCtx] {N : ℕ}
    (C_prev : GenerationStage N) (R_prev : SourceStageReadout)
    (hSR : IsSourceStageReadout C_prev R_prev) (hAn : IsAnalyticSourceReadout C_prev R_prev)
    (hfin : IsFiniteContactStage C_prev)
    (hFlatPt : ∀ i j, ∀ z ∈ C_prev.overlap i j,
      (fun q => residue N (C_prev.point i j z q)) = k5Transition i j z)
    {δ_C R_C R_hi η : ℝ} (hR_hi : 1 < R_hi) (hR_lt : R_hi < R_C)
    (hR_le : R_hi ≤ R_prev.directionRadius) (hη : 0 < η) (hη_le : η ≤ R_prev.pointRadius)
    (hbd : (1 + R_hi) * η < δ_C)
    (hov_C : ∀ i j, supplementTubeOverlap δ_C R_C i j ⊆ C_prev.overlap i j)
    {x : MPt} (hx : x ∈ ball (0 : MPt) η)
    (hFlatG : ∀ i : K5Chart, ∀ q : K5Dir, residue N (C_prev.graph i x q) = ft2FlatScalar i x q)
    (hhol_x : ∀ i : K5Chart, JetHolomorphicOn N (C_prev.graph i x) (ball (0 : K5Dir) R_hi))
    (σ τ : P1P1Chart) {p : ℂ × ℂ} (hp : p ∈ p1p1Overlap R_hi σ τ) :
    let F := finiteTrialScalarOfLower (fun i => C_prev.graph i x)
    jetTruncVec N (fun ε => finiteTrialScalarImage C_prev F σ.swap τ.swap (ε, trialDirection p)) =
      jetTruncVec N (fun ε => finiteTrialScalarTarget C_prev F σ.swap τ.swap (ε, trialDirection p)) ∧
    FiniteScalarFamilyActionAt C_prev (fun i => C_prev.graph i x) σ τ p := by
  intro F
  let i := σ.swap
  let j := τ.swap
  let q : K5Dir := ![p.1, p.2]
  have hR_hi0 : 0 < R_hi := zero_lt_one.trans hR_hi
  have hxR : x ∈ ball (0 : MPt) R_prev.pointRadius := ball_subset_ball hη_le hx
  have hq_norm : ‖q‖ < R_hi :=
    (pi_norm_lt_iff hR_hi0).2 fun l => by fin_cases l; exact hp.1.1; exact hp.2.1
  have hq_ball : q ∈ ball (0 : K5Dir) R_hi := mem_ball_zero_iff.2 hq_norm
  have hq_dir : q ∈ ball (0 : K5Dir) R_prev.directionRadius := ball_subset_ball hR_le hq_ball
  let G_lift : K5Chart → ℂ × K5Dir → ℂ := fun m v => R_prev.lift.graph v.1 m x v.2
  have hG_A : ∀ m, ∀ u ∈ ball (0 : K5Dir) R_hi, AnalyticAt ℂ (G_lift m) (0, u) := fun m u hu =>
    AnalyticAt.comp (g := fun v : ℂ × MPt × K5Dir => R_prev.lift.graph v.1 m v.2.1 v.2.2)
      (f := fun v : ℂ × K5Dir => (v.1, x, v.2))
      (hAn.1 m x hxR u (mem_ball_zero_iff.mp (ball_subset_ball hR_le hu)))
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
  have hF_A : ∀ m, ∀ u ∈ ball (0 : K5Dir) R_hi, AnalyticAt ℂ (F m) (0, u) := fun m u hu =>
    p59_mg_polyLift_analyticAt isOpen_ball (C_prev.graph m x) (hhol_x m) hu
  have hFG_trunc : ∀ m, ∀ u ∈ ball (0 : K5Dir) R_hi,
      jetTrunc N (fun ε => F m (ε, u)) = jetTrunc N (fun ε => G_lift m (ε, u)) := fun m u hu => by
    have hL : jetTrunc N (fun ε => F m (ε, u)) = C_prev.graph m x u :=
      hTruncLift N (C_prev.graph m x u)
    have hR : jetTrunc N (fun ε => G_lift m (ε, u)) = C_prev.graph m x u :=
      (hSR.2.2.1.1 m x hxR u (mem_ball_zero_iff.mp (ball_subset_ball hR_le hu))).symm
    exact hL.trans hR.symm
  have hF0_eq : ∀ m, (fun u => F m (0, u)) = ft2FlatScalar m x := fun m => funext fun u => by
    show jetLift N (C_prev.graph m x u) 0 = ft2FlatScalar m x u
    rw [hJetC.1.1, hFlatG m u]
  have hG0_ev : ∀ m, ∀ u ∈ ball (0 : K5Dir) R_hi,
      (fun u' => G_lift m (0, u')) =ᶠ[𝓝 u] ft2FlatScalar m x :=
    fun m u hu => Filter.eventually_of_mem (isOpen_ball.mem_nhds hu) fun u' hu' => by
      have hr := congrArg (residue N) (hFG_trunc m u' hu')
      rw [hTruncRes, hTruncRes] at hr
      exact hr.symm.trans (congrFun (hF0_eq m) u')
  have hz0_eq : k5Jet1 (fun u => G_lift i (0, u)) q = k5Jet1 (ft2FlatScalar i x) q := by
    unfold k5Jet1; rw [(hG0_ev i q hq_ball).self_of_nhds, (hG0_ev i q hq_ball).fderiv_eq]
  have hz0_ov : k5Jet1 (ft2FlatScalar i x) q ∈ C_prev.overlap i j :=
    hov_C i j (p59_mg_flatJet_in_tubeOverlap hR_hi hR_lt hη hbd hx σ τ hp)
  have hz0_ov_G : k5Jet1 (R_prev.lift.graph 0 i x) q ∈ C_prev.overlap i j := by
    change k5Jet1 (fun u => G_lift i (0, u)) q ∈ C_prev.overlap i j; rwa [hz0_eq]
  let φ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt :=
    fun ε a b w => match R_prev.lift.raw ε with | (_, _, ψ, _, _, _, _, _, _, _, _) => ψ a b w
  have hφ_A : AnalyticAt ℂ (fun v : ℂ × P9Pt => φ v.1 i j v.2) (0, k5Jet1 (ft2FlatScalar i x) q) :=
    analyticAt_pi_iff.mpr fun d => (hSR.2.2.2.2 i j _ hz0_ov d).1
  have hPt_A : AnalyticAt ℂ (fun v : ℂ × P9Pt => ft4PolyTransition C_prev.point v.1 i j v.2)
      (0, k5Jet1 (ft2FlatScalar i x) q) :=
    analyticAt_pi_iff.mpr fun d =>
      p59_mg_polyLift_analyticAt (hfin.2.1 i j).1 (fun w => C_prev.point i j w d)
        (hfin.2.2.2.2.1 i j d) hz0_ov
  have hPt_φ_trunc : ∀ᶠ w in 𝓝 (k5Jet1 (ft2FlatScalar i x) q),
      jetTruncVec N (fun ε => ft4PolyTransition C_prev.point ε i j w) =
        jetTruncVec N (fun ε => φ ε i j w) :=
    Filter.eventually_of_mem ((hfin.2.1 i j).1.mem_nhds hz0_ov) fun w hw => funext fun d =>
      (hTruncLift N (C_prev.point i j w d)).trans (hSR.2.2.2.2 i j w hw d).2
  let Xi : ℂ → P9Pt := fun ε => k5Jet1 (fun u => F i (ε, u)) q
  let Yi : ℂ → P9Pt := fun ε => k5Jet1 (fun u => G_lift i (ε, u)) q
  have hXi_A : AnalyticAt ℂ Xi 0 :=
    (p59_mg_k5Jet1_analyticAt (hF_A i q hq_ball)).comp (f := fun ε : ℂ => (ε, q))
      (analyticAt_id.prod analyticAt_const)
  have hYi_A : AnalyticAt ℂ Yi 0 :=
    (p59_mg_k5Jet1_analyticAt (hG_A i q hq_ball)).comp (f := fun ε : ℂ => (ε, q))
      (analyticAt_id.prod analyticAt_const)
  have hXi0 : Xi 0 = k5Jet1 (ft2FlatScalar i x) q := by
    show k5Jet1 (fun u => F i (0, u)) q = _; rw [hF0_eq i]
  have hXiYi : jetTruncVec N Xi = jetTruncVec N Yi :=
    (p59_mg_k5Jet1_trunc_congr N (hF_A i q hq_ball) (hG_A i q hq_ball)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hq_ball) (hFG_trunc i))).self_of_nhds
  have hImg_eq : jetTruncVec N (fun ε => finiteTrialScalarImage C_prev F i j (ε, q)) =
      jetTruncVec N (fun ε => φ ε i j (Yi ε)) := by
    refine hCompVec (Fin 5) (Fin 5) N
      (fun v => ft4PolyTransition C_prev.point v.1 i j v.2)
      (fun v => φ v.1 i j v.2) Xi Yi hXi_A hYi_A ?_ ?_ ?_ hXiYi
    · rw [hXi0]; exact hPt_A
    · rw [hXi0]; exact hφ_A
    · rw [hXi0]; exact hPt_φ_trunc
  have hRaw_eq : jetTruncVec N (fun ε => φ ε i j (Yi ε)) =
      jetTruncVec N (fun ε => k5Jet1 (fun u => G_lift j (ε, u)) ![φ ε i j (Yi ε) 2, φ ε i j (Yi ε) 4]) := by
    funext m
    change jetTrunc N (fun ε => φ ε i j (Yi ε) m) =
      jetTrunc N (fun ε => k5Jet1 (fun u => G_lift j (ε, u)) ![φ ε i j (Yi ε) 2, φ ε i j (Yi ε) 4] m)
    have h := hSR.2.2.1.2.2.1 i j x hxR q (mem_ball_zero_iff.mp hq_dir) hz0_ov_G m
    have hR : (fun ε => match R_prev.lift.raw ε with
          | (_, _, ψ, _, _, _, _, _, _, _, _) =>
            k5Jet1 (R_prev.lift.graph ε j x) (k5DirProj (ψ i j) (R_prev.lift.graph ε i x) q) m) =
        fun ε => k5Jet1 (fun u => G_lift j (ε, u)) ![φ ε i j (Yi ε) 2, φ ε i j (Yi ε) 4] m := by
      funext ε; dsimp only [φ, Yi, G_lift]
      rcases R_prev.lift.raw ε with ⟨_, _, ψ, _, _, _, _, _, _, _, _⟩; rfl
    rw [← hR]; exact h
  let Q_F : ℂ → K5Dir := fun ε => ![finiteTrialScalarImage C_prev F i j (ε, q) 2,
    finiteTrialScalarImage C_prev F i j (ε, q) 4]
  let Q_G : ℂ → K5Dir := fun ε => ![φ ε i j (Yi ε) 2, φ ε i j (Yi ε) 4]
  have hQF_A : AnalyticAt ℂ Q_F 0 := by
    have hImgA : AnalyticAt ℂ (fun ε => finiteTrialScalarImage C_prev F i j (ε, q)) 0 :=
      (hXi0 ▸ hPt_A).comp (f := fun ε => (ε, Xi ε)) (analyticAt_id.prod hXi_A)
    exact analyticAt_pi_iff.mpr fun l => by
      fin_cases l; exact (analyticAt_pi_iff.mp hImgA) 2; exact (analyticAt_pi_iff.mp hImgA) 4
  have hQG_A : AnalyticAt ℂ Q_G 0 := by
    have hPhiA : AnalyticAt ℂ (fun ε => φ ε i j (Yi ε)) 0 :=
      (hz0_eq ▸ hφ_A).comp (f := fun ε => (ε, Yi ε)) (analyticAt_id.prod hYi_A)
    exact analyticAt_pi_iff.mpr fun l => by
      fin_cases l; exact (analyticAt_pi_iff.mp hPhiA) 2; exact (analyticAt_pi_iff.mp hPhiA) 4
  have hQF_QG : jetTruncVec N Q_F = jetTruncVec N Q_G := by
    funext l; fin_cases l; exact congrFun hImg_eq 2; exact congrFun hImg_eq 4
  have hQF0_in : Q_F 0 ∈ ball (0 : K5Dir) R_hi := by
    have h0 : finiteTrialScalarImage C_prev F i j (0, q) =
        k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) := by
      funext d
      show jetLift N (C_prev.point i j (Xi 0) d) 0 = k5Transition i j (k5Jet1 (ft2FlatScalar i x) q) d
      rw [hXi0, hJetC.1.1]; exact congrFun (hFlatPt i j _ hz0_ov) d
    rw [mem_ball_zero_iff]
    refine (pi_norm_lt_iff hR_hi0).2 fun l => ?_
    have h2 : Q_F 0 0 = if i.2 = j.2 then p.1 else p.1⁻¹ := by
      show finiteTrialScalarImage C_prev F i j (0, q) 2 = _; rw [h0, p59_mg_k5Transition_2]; rfl
    have h4 : Q_F 0 1 = if i.1 = j.1 then p.2 else p.2⁻¹ := by
      show finiteTrialScalarImage C_prev F i j (0, q) 4 = _; rw [h0, p59_mg_k5Transition_4]; rfl
    fin_cases l
    · change ‖Q_F 0 0‖ < R_hi; rw [h2]; split_ifs with h
      · exact hp.1.1
      · have hgt : R_hi⁻¹ < ‖p.1‖ := hp.1.2 h
        have hp1_pos : 0 < ‖p.1‖ := (inv_pos.mpr hR_hi0).trans hgt
        rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp1_pos]
        have := mul_lt_mul_of_pos_right hgt hR_hi0
        rw [inv_mul_cancel₀ hR_hi0.ne'] at this; linarith
    · change ‖Q_F 0 1‖ < R_hi; rw [h4]; split_ifs with h
      · exact hp.2.1
      · have hgt : R_hi⁻¹ < ‖p.2‖ := hp.2.2 h
        have hp2_pos : 0 < ‖p.2‖ := (inv_pos.mpr hR_hi0).trans hgt
        rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp2_pos]
        have := mul_lt_mul_of_pos_right hgt hR_hi0
        rw [inv_mul_cancel₀ hR_hi0.ne'] at this; linarith
  have hTar_eq : jetTruncVec N (fun ε => finiteTrialScalarTarget C_prev F i j (ε, q)) =
      jetTruncVec N (fun ε => k5Jet1 (fun u => G_lift j (ε, u)) (Q_G ε)) :=
    hCompVec (Fin 2) (Fin 5) N
      (fun v => k5Jet1 (fun u => F j (v.1, u)) v.2)
      (fun v => k5Jet1 (fun u => G_lift j (v.1, u)) v.2) Q_F Q_G hQF_A hQG_A
      (p59_mg_k5Jet1_analyticAt (hF_A j (Q_F 0) hQF0_in))
      (p59_mg_k5Jet1_analyticAt (hG_A j (Q_F 0) hQF0_in))
      (p59_mg_k5Jet1_trunc_congr N (hF_A j (Q_F 0) hQF0_in) (hG_A j (Q_F 0) hQF0_in)
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hQF0_in) (hFG_trunc j)))
      hQF_QG
  have hFive : jetTruncVec N (fun ε => finiteTrialScalarImage C_prev F i j (ε, q)) =
      jetTruncVec N (fun ε => finiteTrialScalarTarget C_prev F i j (ε, q)) :=
    hImg_eq.trans (hRaw_eq.trans hTar_eq.symm)
  refine ⟨hFive, ?_, ?_⟩
  · have hZbody : stagePointJetBody N (finiteScalarFamilyGraphPoint (C_prev.graph i x) p) =
        k5Jet1 (ft2FlatScalar i x) q := by
      funext d; show residue N (jetTrunc N (fun ε => Xi ε d)) = _
      rw [hTruncRes, hXi0]
    rw [hZbody]; exact hz0_ov
  · let Z := finiteScalarFamilyGraphPoint (C_prev.graph i x) p
    let W := stagePointJetEval N (C_prev.point i j) Z
    have hW_eq : W = jetTruncVec N (fun ε => finiteTrialScalarImage C_prev F i j (ε, q)) := by
      funext d
      have hcomp := hCompLift (Fin 5) N
        (fun v : ℂ × P9Pt => ft4PolyTransition C_prev.point v.1 i j v.2 d) Xi hXi_A
        ((analyticAt_pi_iff.mp (hXi0 ▸ hPt_A)) d)
      change jetTrunc N (fun ε => jetLift N (C_prev.point i j (fun s => jetLift N (Z s) ε) d) ε) =
        jetTrunc N (fun ε => ft4PolyTransition C_prev.point ε i j (Xi ε) d)
      rw [hcomp]; congr 1; funext ε
      exact congrArg (fun a => jetLift N a ε)
        (hTruncLift N (C_prev.point i j (fun s => jetLift N (Z s) ε) d)).symm
    have hW_tar : W = jetTruncVec N (fun ε => finiteTrialScalarTarget C_prev F i j (ε, q)) :=
      hW_eq.trans hFive
    have hTarA : AnalyticAt ℂ (fun ε => finiteTrialScalarTarget C_prev F i j (ε, q)) 0 :=
      (p59_mg_k5Jet1_analyticAt (hF_A j (Q_F 0) hQF0_in)).comp (f := fun ε => (ε, Q_F ε))
        (analyticAt_id.prod hQF_A)
    have hW_rhs : W 0 + W 2 * W 1 = jetTrunc N (fun ε => F j (ε, Q_F ε)) := by
      rw [hW_tar]
      have h0A := (analyticAt_pi_iff.mp hTarA) 0
      have h1A := (analyticAt_pi_iff.mp hTarA) 1
      have h2A := (analyticAt_pi_iff.mp hTarA) 2
      show jetTrunc N (fun ε => finiteTrialScalarTarget C_prev F i j (ε, q) 0) +
          jetTrunc N (fun ε => finiteTrialScalarTarget C_prev F i j (ε, q) 2) *
          jetTrunc N (fun ε => finiteTrialScalarTarget C_prev F i j (ε, q) 1) = _
      rw [← hJetC.1.2.2.2.2.2.2.1 N h2A h1A,
        ← hJetC.1.2.2.2.2.2.1 N h0A (h2A.fun_mul h1A)]
      congr 1; funext ε
      change (F j (ε, Q_F ε) - Q_F ε 0 * fderiv ℂ (fun u => F j (ε, u)) (Q_F ε) (Pi.single 0 1)) +
        Q_F ε 0 * fderiv ℂ (fun u => F j (ε, u)) (Q_F ε) (Pi.single 0 1) = F j (ε, Q_F ε)
      exact sub_add_cancel _ _
    have hEval_lhs : finiteScalarEval (C_prev.graph j x) (W 2) (W 4) =
        jetTrunc N (fun ε => F j (ε, Q_F ε)) := by
      let Q_W : ℂ → K5Dir := fun ε => ![jetLift N (W 2) ε, jetLift N (W 4) ε]
      have hQW_A : AnalyticAt ℂ Q_W 0 := by
        refine analyticAt_pi_iff.mpr fun l => ?_
        fin_cases l
        · change AnalyticAt ℂ (fun ε => jetLift N (W 2) ε) 0
          have he : (fun ε => jetLift N (W 2) ε) =
              fun ε => ∑ m ∈ Finset.range (N + 1), jetCoeff N (W 2) m * ε ^ m :=
            funext (p59_mg_jetLift_eq_sum N (W 2))
          rw [he]; exact Finset.analyticAt_fun_sum _ fun m _ =>
            analyticAt_const.fun_mul (analyticAt_id.pow m)
        · change AnalyticAt ℂ (fun ε => jetLift N (W 4) ε) 0
          have he : (fun ε => jetLift N (W 4) ε) =
              fun ε => ∑ m ∈ Finset.range (N + 1), jetCoeff N (W 4) m * ε ^ m :=
            funext (p59_mg_jetLift_eq_sum N (W 4))
          rw [he]; exact Finset.analyticAt_fun_sum _ fun m _ =>
            analyticAt_const.fun_mul (analyticAt_id.pow m)
      have hQW_QF : jetTruncVec N Q_W = jetTruncVec N Q_F := by
        funext l; fin_cases l
        · exact (hTruncLift N (W 2)).trans (congrFun hW_eq 2)
        · exact (hTruncLift N (W 4)).trans (congrFun hW_eq 4)
      have hQ0_eq : Q_W 0 = Q_F 0 := by
        funext l
        have hc := congrArg (residue N) (congrFun hQW_QF l)
        change residue N (jetTrunc N (fun ε => Q_W ε l)) =
          residue N (jetTrunc N (fun ε => Q_F ε l)) at hc
        rw [hTruncRes, hTruncRes] at hc; exact hc
      exact hCompIn (Fin 2) N (F j) Q_W Q_F hQW_A hQF_A
        (hQ0_eq.symm ▸ hF_A j (Q_F 0) hQF0_in) hQW_QF
    exact hEval_lhs.trans hW_rhs.symm

/-! ## Section 3: Joint `(p, x, u)`-holomorphicity of the provisional Čech residual -/

private theorem p59_mg_chartLine_analytic (σ τ : P1P1Chart) (u : ℂ × ℂ) :
    AnalyticAt ℂ (p1p1Mult 1 1 σ τ) u := by
  have first : AnalyticAt ℂ (fun v : ℂ × ℂ => p1FactorMult 1 σ.1 τ.1 v.1) u := by
    by_cases eq : σ.1 = τ.1
    · simp only [p1FactorMult, ite_eq_left eq]; exact analyticAt_const
    · simp only [p1FactorMult, ite_eq_right eq, zpow_one]; exact analyticAt_fst
  have second : AnalyticAt ℂ (fun v : ℂ × ℂ => p1FactorMult 1 σ.2 τ.2 v.2) u := by
    by_cases eq : σ.2 = τ.2
    · simp only [p1FactorMult, ite_eq_left eq]; exact analyticAt_const
    · simp only [p1FactorMult, ite_eq_right eq, zpow_one]; exact analyticAt_snd
  exact first.fun_mul second

private theorem p59_mg_family_residual_hol [P59MGCtx] {k N : ℕ}
    {V : Set (GenerationParam k)} (hV : IsOpen V)
    {δ_c r_c r_pt_0 R_hi : ℝ} (_hr_pt_0 : 0 < r_pt_0) (hR_hi : 1 < R_hi)
    {f : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra N}
    {S_next : GenerationParam k → GenerationStage (N + 1)}
    (hf_diff : ∀ i, ∀ l ≤ N, DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir => jetCoeff N (f v.1 i v.2.1 v.2.2) l)
      (V ×ˢ (ball (0 : MPt) r_pt_0 ×ˢ ball (0 : K5Dir) R_hi)))
    (hNext_ov : ∀ p ∈ V, (S_next p).overlap = supplementTubeOverlap δ_c r_c)
    (hNext_flat : ∀ p ∈ V, ∀ i j z, z ∈ (S_next p).overlap i j →
      stagePointJetBody (N + 1) ((S_next p).point i j z) = k5Transition i j z)
    (hNext_ptDiff : ∀ i j q, ∀ l ≤ N + 1, DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => jetCoeff (N + 1) ((S_next v.1).point i j v.2 q) l)
      (V ×ˢ supplementTubeOverlap δ_c r_c i j))
    (hKeep : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ σ τ u, u ∈ p1p1Overlap R_hi σ τ →
      finiteTrialScalarGraph (finiteTrialScalarOfLower (fun l => f p l x)) σ.swap
        (0, trialDirection u) ∈ (S_next p).overlap σ.swap τ.swap) :
    IsP1P1Family1 (V ×ˢ ball (0 : MPt) r_pt_0) R_hi
      (fun σ τ (v : GenerationParam k × MPt) u =>
        finiteTrialScalarResidual N (S_next v.1)
          (finiteTrialScalarOfLower (fun l => f v.1 l v.2)) σ τ u) := by
  have hR_hi0 : 0 < R_hi := zero_lt_one.trans hR_hi
  let P_dom : Set (GenerationParam k × MPt) := V ×ˢ ball (0 : MPt) r_pt_0
  let U : Set ((GenerationParam k × MPt) × K5Dir) := P_dom ×ˢ ball (0 : K5Dir) R_hi
  have hU_open : IsOpen U := (hV.prod isOpen_ball).prod isOpen_ball
  let swapU : ((GenerationParam k × MPt) × K5Dir) → GenerationParam k × MPt × K5Dir :=
    fun w => (w.1.1, w.1.2, w.2)
  have hswap_diff : Differentiable ℂ swapU :=
    (differentiable_fst.comp differentiable_fst).prodMk
      ((differentiable_snd.comp differentiable_fst).prodMk differentiable_snd)
  have hf_poly : ∀ (i : K5Chart) (y : (GenerationParam k × MPt) × K5Dir), y ∈ U →
      AnalyticAt ℂ
        (fun w : ℂ × ((GenerationParam k × MPt) × K5Dir) =>
          jetLift N (f w.2.1.1 i w.2.1.2 w.2.2) w.1) (0, y) := by
    intro i y hy
    have hsum : (fun w : ℂ × ((GenerationParam k × MPt) × K5Dir) =>
          jetLift N (f w.2.1.1 i w.2.1.2 w.2.2) w.1) =
        fun w => ∑ l ∈ Finset.range (N + 1), jetCoeff N (f w.2.1.1 i w.2.1.2 w.2.2) l * w.1 ^ l :=
      funext fun w => p59_mg_jetLift_eq_sum N _ w.1
    rw [hsum]
    refine Finset.analyticAt_fun_sum _ fun l hl => ?_
    have hl_le : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hd : DifferentiableOn ℂ
        (fun z : (GenerationParam k × MPt) × K5Dir => jetCoeff N (f z.1.1 i z.1.2 z.2) l) U :=
      (hf_diff i l hl_le).comp hswap_diff.differentiableOn fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩
    have ha := hOsg ((GenerationParam k × MPt) × K5Dir) U _ hU_open hd y hy
    exact (AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × ((GenerationParam k × MPt) × K5Dir) → _))
      ha analyticAt_snd rfl).fun_mul (analyticAt_fst.pow l)
  have hG_an : ∀ (i : K5Chart) (y : (GenerationParam k × MPt) × K5Dir), y ∈ U →
      AnalyticAt ℂ
        (fun w : ℂ × ((GenerationParam k × MPt) × K5Dir) =>
          k5Jet1 (fun q => jetLift N (f w.2.1.1 i w.2.1.2 q) w.1) w.2.2) (0, y) := by
    intro i y hy
    have af := hf_poly i y hy
    have hq_an : ∀ l : Fin 2, AnalyticAt ℂ
        (fun w : ℂ × ((GenerationParam k × MPt) × K5Dir) => w.2.2 l) (0, y) := fun l =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) l).analyticAt _).comp
        (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd)
    have hder : ∀ l : Fin 2, AnalyticAt ℂ
        (fun w : ℂ × ((GenerationParam k × MPt) × K5Dir) =>
          fderiv ℂ (fun q => jetLift N (f w.2.1.1 i w.2.1.2 q) w.1) w.2.2 (Pi.single l 1)) (0, y) := by
      intro l
      let dir : ℂ × ((GenerationParam k × MPt) × K5Dir) := (0, ((0, 0), Pi.single l 1))
      have ha := ((ContinuousLinearMap.apply ℂ ℂ dir).analyticAt _).comp af.fderiv
      refine ha.congr ?_
      filter_upwards [af.eventually_analyticAt] with w aw
      have emb := (hasFDerivAt_const (𝕜 := ℂ) w.1 w.2.2).prodMk
        ((hasFDerivAt_const (𝕜 := ℂ) w.2.1 w.2.2).prodMk (hasFDerivAt_id (𝕜 := ℂ) w.2.2))
      have read := (aw.differentiableAt.hasFDerivAt.comp w.2.2 emb).fderiv
      exact (congrArg (fun B : K5Dir →L[ℂ] ℂ => B (Pi.single l 1)) read).symm
    refine analyticAt_pi_iff.mpr fun d => ?_
    fin_cases d
    · exact af.fun_sub ((hq_an 0).fun_mul (hder 0))
    · exact hder 0
    · exact hq_an 0
    · exact (hder 1).fun_neg
    · exact hq_an 1
  have hPt_an : ∀ (i j : K5Chart) (p : GenerationParam k) (z : P9Pt),
      p ∈ V → z ∈ supplementTubeOverlap δ_c r_c i j →
      AnalyticAt ℂ
        (fun w : ℂ × (GenerationParam k × P9Pt) =>
          fun d => jetLift (N + 1) ((S_next w.2.1).point i j w.2.2 d) w.1) (0, (p, z)) := by
    intro i j p z hp hz
    refine analyticAt_pi_iff.mpr fun d => ?_
    have hsum : (fun w : ℂ × (GenerationParam k × P9Pt) =>
          jetLift (N + 1) ((S_next w.2.1).point i j w.2.2 d) w.1) =
        fun w => ∑ l ∈ Finset.range (N + 2),
          jetCoeff (N + 1) ((S_next w.2.1).point i j w.2.2 d) l * w.1 ^ l :=
      funext fun w => p59_mg_jetLift_eq_sum (N + 1) _ w.1
    rw [hsum]
    refine Finset.analyticAt_fun_sum _ fun l hl => ?_
    have hl_le : l ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have ha := hOsg (GenerationParam k × P9Pt) (V ×ˢ supplementTubeOverlap δ_c r_c i j) _
      (hV.prod (p59_mg_isOpen_supplementTubeOverlap δ_c r_c i j))
      (hNext_ptDiff i j d l hl_le) (p, z) ⟨hp, hz⟩
    exact (AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × (GenerationParam k × P9Pt) → _))
      ha analyticAt_snd rfl).fun_mul (analyticAt_fst.pow l)
  intro σ τ t ht
  let p := t.1.1
  let x := t.1.2
  let u := t.2
  let q := trialDirection u
  let i := σ.swap
  let j := τ.swap
  have hq_mem : q ∈ ball (0 : K5Dir) R_hi := by
    rw [← p59_mg_dirDomain_eq_ball hR_hi0]; exact hScalFam.2.2.1 ht.2
  have hmem : ((p, x), q) ∈ U := ⟨ht.1, hq_mem⟩
  have hret : finiteTrialScalarGraph (finiteTrialScalarOfLower (fun l => f p l x)) i (0, q) ∈
      (S_next p).overlap i j := hKeep p ht.1.1 x ht.1.2 σ τ u ht.2
  have hret_tube : finiteTrialScalarGraph (finiteTrialScalarOfLower (fun l => f p l x)) i (0, q) ∈
      supplementTubeOverlap δ_c r_c i j := by rwa [hNext_ov p ht.1.1] at hret
  let G_fn : ℂ × ((GenerationParam k × MPt) × K5Dir) → P9Pt :=
    fun w => k5Jet1 (fun q' => jetLift N (f w.2.1.1 i w.2.1.2 q') w.1) w.2.2
  have haG : AnalyticAt ℂ G_fn (0, ((p, x), q)) := hG_an i ((p, x), q) hmem
  have haPt := hPt_an i j p (G_fn (0, ((p, x), q))) ht.1.1 hret_tube
  let Img : ℂ × ((GenerationParam k × MPt) × K5Dir) → P9Pt :=
    fun w => finiteTrialScalarImage (S_next w.2.1.1)
      (finiteTrialScalarOfLower (fun l => f w.2.1.1 l w.2.1.2)) i j (w.1, w.2.2)
  have haImg : AnalyticAt ℂ Img (0, ((p, x), q)) := by
    have hmapA : AnalyticAt ℂ
        (fun w : ℂ × ((GenerationParam k × MPt) × K5Dir) => (w.1, (w.2.1.1, G_fn w)))
        (0, ((p, x), q)) :=
      analyticAt_fst.prod
        ((AnalyticAt.comp_of_eq (f := fun w : ℂ × ((GenerationParam k × MPt) × K5Dir) => w.2.1)
          analyticAt_fst (AnalyticAt.comp_of_eq (f := Prod.snd) analyticAt_fst analyticAt_snd rfl) rfl).prod haG)
    exact AnalyticAt.comp_of_eq haPt hmapA rfl
  have href := hTriScal.2.2.2.2.2.2.2.2.2.1 (S_next p)
    (finiteTrialScalarOfLower (fun l => f p l x)) R_hi hR_hi (hNext_flat p ht.1.1) σ τ u ht.2 hret
  have hdest : ((p, x), k5GraphQ (Img (0, ((p, x), q)))) ∈ U := by
    refine ⟨ht.1, ?_⟩
    rw [← p59_mg_dirDomain_eq_ball hR_hi0]; exact href.2.2
  let Def : ℂ × ((GenerationParam k × MPt) × K5Dir) → ℂ :=
    fun w => finiteTrialScalarDefect (S_next w.2.1.1)
      (finiteTrialScalarOfLower (fun l => f w.2.1.1 l w.2.1.2)) i j (w.1, w.2.2)
  have haDef : AnalyticAt ℂ Def (0, ((p, x), q)) := by
    have haQ : AnalyticAt ℂ (fun w => k5GraphQ (Img w)) (0, ((p, x), q)) := hTriScal.1 haImg
    have hains : AnalyticAt ℂ
        (fun w : ℂ × ((GenerationParam k × MPt) × K5Dir) => (w.1, (w.2.1, k5GraphQ (Img w))))
        (0, ((p, x), q)) :=
      analyticAt_fst.prod ((analyticAt_fst.comp analyticAt_snd).prod haQ)
    have htar : AnalyticAt ℂ
        (fun w : ℂ × ((GenerationParam k × MPt) × K5Dir) =>
          jetLift N (f w.2.1.1 j w.2.1.2 (k5GraphQ (Img w))) w.1) (0, ((p, x), q)) :=
      AnalyticAt.comp_of_eq (hf_poly j ((p, x), k5GraphQ (Img (0, ((p, x), q)))) hdest) hains rfl
    have hl := analyticAt_pi_iff.mp haImg
    exact ((hl 0).fun_add ((hl 2).fun_mul (hl 1))).fun_sub htar
  have hread : AnalyticAt ℂ
      (fun y : (GenerationParam k × MPt) × K5Dir => ampTaylorCoeff (fun ε => Def (ε, y)) (N + 1))
      ((p, x), q) := hTriCech.2.1 (N + 1) Def ((p, x), q) haDef
  have haDir : AnalyticAt ℂ trialDirection u := analyticAt_pi_iff.mpr fun d => by
    fin_cases d; exact analyticAt_fst; exact analyticAt_snd
  let ins : (GenerationParam k × MPt) × (ℂ × ℂ) → (GenerationParam k × MPt) × K5Dir :=
    fun w => (w.1, trialDirection w.2)
  have hains : AnalyticAt ℂ ins t :=
    analyticAt_fst.prod (haDir.comp (f := Prod.snd) analyticAt_snd)
  have hline : AnalyticAt ℂ
      (fun w : (GenerationParam k × MPt) × (ℂ × ℂ) => p1p1Mult 1 1 σ τ w.2) t :=
    (p59_mg_chartLine_analytic σ τ u).comp (f := Prod.snd) analyticAt_snd
  exact (hline.fun_mul (hread.comp (f := ins) hains)).differentiableAt.differentiableWithinAt

/-! ## Section 4: Cutoff, chart fit, and eikonal identity-theorem helpers -/

private theorem p59_mg_grid_norm_le_one (j : Fin 9) :
    ‖(![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] : K5Dir)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun m => by
    fin_cases j <;> fin_cases m <;> norm_num [nineDirectionGrid]

private theorem p59_mg_cutoff_eq_of_mem {M : ℕ} (r : ℝ)
    (f' : K5Chart → MPt → K5Dir → JetAlgebra M) (i : K5Chart) (x : MPt) {q : K5Dir}
    (hq : q ∈ ball (0 : K5Dir) r) :
    ft14MoserCutoffGraph r f' i x q = f' i x q := by
  simp only [ft14MoserCutoffGraph, hq, ite_true]

private theorem p59_mg_cutoff_k5Jet1_eq {M : ℕ} (r : ℝ)
    (f' : K5Chart → MPt → K5Dir → JetAlgebra M) (ε : ℂ) (i : K5Chart) (x : MPt) {q : K5Dir}
    (hq : q ∈ ball (0 : K5Dir) r) :
    k5Jet1 (ft4GraphLift (ft14MoserCutoffGraph r f') ε i x) q =
      k5Jet1 (ft4GraphLift f' ε i x) q := by
  have hev : ft4GraphLift (ft14MoserCutoffGraph r f') ε i x =ᶠ[𝓝 q] ft4GraphLift f' ε i x :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun u hu => by
      show jetLift M (ft14MoserCutoffGraph r f' i x u) ε = jetLift M (f' i x u) ε
      rw [p59_mg_cutoff_eq_of_mem r f' i x hu]
  unfold k5Jet1
  rw [hev.self_of_nhds, Filter.EventuallyEq.fderiv_eq (𝕜 := ℂ) hev]

private theorem p59_mg_cutoff_trialMetric_eq {M : ℕ} {r : ℝ} (hr : 1 < r)
    (f' : K5Chart → MPt → K5Dir → JetAlgebra M) (ε : ℂ) (y : MPt) :
    trialMetricOfGraph (fun e => ft4GraphLift (ft14MoserCutoffGraph r f') e (false, false)) ε y =
      trialMetricOfGraph (fun e => ft4GraphLift f' e (false, false)) ε y := by
  have hcov : ∀ j : Fin 9,
      nineGraphCovectors (ft4GraphLift (ft14MoserCutoffGraph r f') ε (false, false)) y j =
        nineGraphCovectors (ft4GraphLift f' ε (false, false)) y j := by
    intro j
    have hqj : (![(nineDirectionGrid (K := ℂ) j).1,
        (nineDirectionGrid (K := ℂ) j).2] : K5Dir) ∈ ball (0 : K5Dir) r :=
      mem_ball_zero_iff.2 ((p59_mg_grid_norm_le_one j).trans_lt hr)
    have hfun : (fun x' => ft4GraphLift (ft14MoserCutoffGraph r f') ε (false, false) x'
        ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2]) =
        fun x' => ft4GraphLift f' ε (false, false) x'
          ![(nineDirectionGrid (K := ℂ) j).1, (nineDirectionGrid (K := ℂ) j).2] :=
      funext fun x' => by
        show jetLift M (ft14MoserCutoffGraph r f' (false, false) x' _) ε =
          jetLift M (f' (false, false) x' _) ε
        rw [p59_mg_cutoff_eq_of_mem r f' (false, false) x' hqj]
    funext a
    show fderiv ℂ (fun x' => ft4GraphLift (ft14MoserCutoffGraph r f') ε (false, false) x' _) y
        (Pi.single a 1) =
      fderiv ℂ (fun x' => ft4GraphLift f' ε (false, false) x' _) y (Pi.single a 1)
    rw [hfun]
  unfold trialMetricOfGraph trialNineDirectionCoefficients trialNineDirectionSystem
  simp_rw [hcov]

private theorem p59_mg_k5Jet1_continuous [P59MGCtx] {M : ℕ}
    (f' : K5Chart → MPt → K5Dir → JetAlgebra M) {d r : ℝ} (i : K5Chart) {x : MPt} {q : K5Dir}
    (hx : x ∈ ball (0 : MPt) d) (hq : q ∈ ball (0 : K5Dir) r)
    (hhol : JetHolomorphicOn M (fun u : MPt × K5Dir => f' i u.1 u.2)
      (ball (0 : MPt) d ×ˢ ball (0 : K5Dir) r)) :
    Continuous fun ε : ℂ => k5Jet1 (ft4GraphLift f' ε i x) q := by
  have hd_l : ∀ l : ℕ, DifferentiableAt ℂ (fun u : K5Dir => jetCoeff M (f' i x u) l) q := by
    intro l
    have h1 : DifferentiableAt ℂ (fun p : MPt × K5Dir => jetCoeff M (f' i p.1 p.2) l) (x, q) :=
      (hhol l).differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds (Set.mk_mem_prod hx hq))
    exact DifferentiableAt.comp
      (g := fun p : MPt × K5Dir => jetCoeff M (f' i p.1 p.2) l)
      (f := fun u : K5Dir => (x, u)) q h1 ((differentiableAt_const x).prodMk differentiableAt_id)
  have hfd_eq : ∀ (ε : ℂ) (v : K5Dir),
      fderiv ℂ (ft4GraphLift f' ε i x) q v =
        ∑ l ∈ Finset.range (M + 1), fderiv ℂ (fun u : K5Dir => jetCoeff M (f' i x u) l) q v *
          ε ^ l := by
    intro ε v
    have hsum : HasFDerivAt (fun u : K5Dir => ∑ l ∈ Finset.range (M + 1),
          jetCoeff M (f' i x u) l * ε ^ l)
        (∑ l ∈ Finset.range (M + 1),
          (fderiv ℂ (fun u : K5Dir => jetCoeff M (f' i x u) l) q).smulRight (ε ^ l) |>.comp
            (ContinuousLinearMap.id ℂ K5Dir)) q := by
      refine HasFDerivAt.fun_sum fun l _ => ?_
      have h1 := ((hd_l l).hasFDerivAt.mul_const (ε ^ l))
      convert h1 using 1; ext w; simp [mul_comm]
    have hfun : ft4GraphLift f' ε i x =
        fun u => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f' i x u) l * ε ^ l :=
      funext fun u => p59_mg_jetLift_eq_sum M (f' i x u) ε
    rw [hfun, hsum.fderiv]; simp [mul_comm]
  have hval_cont : Continuous fun ε : ℂ => ft4GraphLift f' ε i x q := by
    have hfun : (fun ε : ℂ => ft4GraphLift f' ε i x q) =
        fun ε => ∑ l ∈ Finset.range (M + 1), jetCoeff M (f' i x q) l * ε ^ l :=
      funext fun ε => p59_mg_jetLift_eq_sum M (f' i x q) ε
    rw [hfun]; exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_pow l)
  have hder_cont : ∀ v : K5Dir, Continuous fun ε : ℂ => fderiv ℂ (ft4GraphLift f' ε i x) q v := by
    intro v; simp_rw [hfd_eq _ v]
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_pow l)
  refine continuous_pi fun m => ?_
  fin_cases m
  · exact hval_cont.sub (continuous_const.mul (hder_cont (Pi.single 0 1)))
  · exact hder_cont (Pi.single 0 1)
  · exact continuous_const
  · exact (hder_cont (Pi.single 1 1)).neg
  · exact continuous_const

private theorem p59_mg_sign_norm (i : K5Chart) : ‖ft2Sign i‖ = 1 := by
  unfold ft2Sign; split_ifs <;> simp

private theorem p59_mg_rayBase_norm_le {δ R' : ℝ} (hδ : 0 < δ) (hR' : 0 ≤ R')
    (i : K5Chart) {z : P9Pt} (hz : z ∈ k5Tube δ R') :
    ‖ft2RayBase i z‖ ≤ (1 + R') * δ := by
  obtain ⟨h0, h1, h3, -, h4⟩ := hz
  have hbound : 0 ≤ (1 + R') * δ := by positivity
  refine (pi_norm_le_iff_of_nonneg hbound).2 fun u => ?_
  have hc0 : ‖z 0 + z 4 * z 3‖ ≤ (1 + R') * δ := by
    calc ‖z 0 + z 4 * z 3‖ ≤ ‖z 0‖ + ‖z 4 * z 3‖ := norm_add_le _ _
      _ = ‖z 0‖ + ‖z 4‖ * ‖z 3‖ := by rw [norm_mul]
      _ ≤ δ + R' * δ := add_le_add h0.le (mul_le_mul h4.le h3.le (norm_nonneg _) hR')
      _ = (1 + R') * δ := by ring
  have hc1 : ‖z 1‖ ≤ (1 + R') * δ := by nlinarith
  have hc2 : ‖-z 3‖ ≤ (1 + R') * δ := by rw [norm_neg]; nlinarith
  have hc3 : ‖(0 : ℂ)‖ ≤ (1 + R') * δ := by rw [norm_zero]; exact hbound
  unfold ft2RayBase ft2Coord; split_ifs <;> assumption

private theorem p59_mg_rayDir_norm_le {δ R' : ℝ} (hR' : 1 ≤ R')
    (i : K5Chart) {z : P9Pt} (hz : z ∈ k5Tube δ R') :
    ‖ft2RayDir i z‖ ≤ R' ^ 2 := by
  obtain ⟨-, -, -, h2, h4⟩ := hz
  have hR'0 : 0 ≤ R' := by linarith
  have hbound : 0 ≤ R' ^ 2 := by positivity
  unfold ft2RayDir; rw [norm_smul, p59_mg_sign_norm, one_mul]
  refine (pi_norm_le_iff_of_nonneg hbound).2 fun u => ?_
  have hc0 : ‖z 2 * z 4‖ ≤ R' ^ 2 := by
    rw [norm_mul, sq]; exact mul_le_mul h2.le h4.le (norm_nonneg _) hR'0
  have hc1 : ‖-z 4‖ ≤ R' ^ 2 := by rw [norm_neg]; nlinarith
  have hc2 : ‖-z 2‖ ≤ R' ^ 2 := by rw [norm_neg]; nlinarith
  have hc3 : ‖(1 : ℂ)‖ ≤ R' ^ 2 := by rw [norm_one]; nlinarith
  unfold ft2Coord; split_ifs <;> assumption

private theorem p59_mg_eqOn_ball_of_eventuallyEq {r : ℝ} (hr : 0 < r) {f g : MPt → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : MPt) r))
    (hg : AnalyticOnNhd ℂ g (ball (0 : MPt) r))
    (hev : f =ᶠ[𝓝 (0 : MPt)] g) :
    ∀ x ∈ ball (0 : MPt) r, f x = g x :=
  hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball (0 : MPt) r).isPreconnected
    (mem_ball_self hr) hev

private theorem p59_mg_eikonal_uniform
    [P59MGCtx]
    {k N : ℕ} {P : GenerationPresentation}
    {V V' : Set (GenerationParam k)} {r_pt_0 r_pt r_dir : ℝ}
    {S_next : GenerationParam k → GenerationStage (N + 1)}
    {f' : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra (N + 1)}
    (hP : IsP59RepairPresentation P)
    (hV_open : IsOpen V) (hV' : IsOpen V') (hVc : IsCompact (closure V')) (hV'sub : closure V' ⊆ V)
    (hr_pt_pos : 0 < r_pt) (hr_pt_lt_0 : r_pt < r_pt_0) (hr_dir1 : 1 < r_dir)
    (hNext_fin : ∀ p ∈ V, IsFiniteContactStage (S_next p))
    (hNext_ind : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (S_next p).overlap i j, ∀ q,
      (S_next p).point i j z q = generationPointFromLog (N + 1) ((S_next p).logCoeff i j) i j z q)
    (hNext_flat : ∀ p ∈ V, ∀ i j z, z ∈ (S_next p).overlap i j →
      stagePointJetBody (N + 1) ((S_next p).point i j z) = k5Transition i j z)
    (hholLogs : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ m < N + 1, ∀ y ∈ (S_next p).overlap j i,
      AnalyticAt ℂ ((S_next p).logCoeff i j (m + 1)) y)
    (hf'_diff : ∀ i, ∀ l ≤ N + 1, DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir => jetCoeff (N + 1) (f' v.1 i v.2.1 v.2.2) l)
      (V ×ˢ (ball (0 : MPt) r_pt_0 ×ˢ ball (0 : K5Dir) r_dir)))
    (hf'_flat : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ i q,
      residue (N + 1) (f' p i x q) = ft2FlatScalar i x q)
    (hf'_norm : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsNormalizedFiniteScalarFamilyOn (S_next p) (fun i => f' p i x) x r_dir)
    (hf'_allLaws : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      HasFiniteScalarGraphAction (S_next p) (fun i => f' p i x) r_dir) :
    ∀ p ∈ V', ∀ i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun u : MPt × K5Dir => ft4GraphLift (f' p) ε i u.1 u.2)
        (trialMetricOfGraph (fun e => ft4GraphLift (f' p) e (false, false)) ε y)⁻¹ y q) = 0 := by
  have hV'V : V' ⊆ V := subset_closure.trans hV'sub
  have hr_dir0 : 0 < r_dir := zero_lt_one.trans hr_dir1
  obtain ⟨η_m, hη_m_pos, _, hdet_m, hraw_an_m⟩ := hHolo.2.2.2.2.2.2.2
    hV_open hV' hVc hV'sub hr_pt_pos hr_pt_lt_0 hr_dir1 zero_lt_one
    (hf'_diff (false, false))
    (fun p hp x hx q => hf'_flat p hp x hx (false, false) q)
    (d := fun _ _ _ => (1 : ℂ))
    (analyticOnNhd_const (v := (1 : ℂ)))
    (fun _ _ _ _ => rfl)
  have hf'_hol_ball_p : ∀ p ∈ V', ∀ i, JetHolomorphicOn (N + 1)
      (fun u : MPt × K5Dir => f' p i u.1 u.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir) := by
    intro p hp i
    refine p59_mg_jetCoeff_all_diff fun l hl => ?_
    exact (hf'_diff i l hl).comp ((differentiable_const p).prodMk differentiable_id).differentiableOn
      fun u hu => ⟨hV'V hp, ball_subset_ball hr_pt_lt_0.le hu.1, hu.2⟩
  intro p hp
  let A_p : GenerationStage (N + 1) := { S_next p with graph := f' p }
  have hA_hol : ∀ i, JetHolomorphicOn (N + 1) (fun u : MPt × K5Dir => A_p.graph i u.1 u.2)
      (ball (0 : MPt) r_pt ×ˢ finiteScalarDirectionDomain r_dir) := by
    intro i; rw [p59_mg_dirDomain_eq_ball hr_dir0]; exact hf'_hol_ball_p p hp i
  obtain ⟨d_p, hd_p_pos, _, hnull_p⟩ := hNullSky P hP.1.2.2.1 A_p (hNext_fin p (hV'V hp))
    r_dir r_pt hr_dir1 hr_pt_pos (hNext_flat p (hV'V hp)) (hholLogs p (hV'V hp))
    (fun i j hij z hz => funext fun q => hNext_ind p (hV'V hp) i j hij z hz q)
    hA_hol (fun x hx =>
      let hn := hf'_norm p (hV'V hp) x (ball_subset_ball hr_pt_lt_0.le hx)
      ⟨hn.hol, fun σ τ u hu => hn.action σ τ u hu, hn.four⟩)
    (fun x hx => hf'_allLaws p (hV'V hp) x (ball_subset_ball hr_pt_lt_0.le hx))
  let fN : ℂ → MPt → K5Dir → ℂ := fun e => ft4GraphLift (f' p) e (false, false)
  have hG_an : ∀ a₁ b₁ : Index, AnalyticOnNhd ℂ
      (fun w : ℂ × MPt => (trialMetricOfGraph fN w.1 w.2)⁻¹ a₁ b₁)
      (ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) r_pt) := by
    intro a₁ b₁ w hw
    have hM_an : ∀ c d : Index, AnalyticAt ℂ
        (fun u : ℂ × MPt => trialMetricOfGraph fN u.1 u.2 c d) w := by
      intro c d
      have ha := AnalyticAt.comp_of_eq (f := fun u : ℂ × MPt => (p, u))
        (hraw_an_m c d (p, w) ⟨hp, hw⟩) (analyticAt_const.prod analyticAt_id) rfl
      refine ha.congr (Filter.Eventually.of_forall fun u => ?_)
      change ft5RawOfAux fN (fun _ _ => 1) u.1 u.2 c d = trialMetricOfGraph fN u.1 u.2 c d
      simp [ft5RawOfAux]
    have hM_det : (trialMetricOfGraph fN w.1 w.2).det ≠ 0 := by
      have hdet0 := (hdet_m p hp w.1 hw.1 w.2 hw.2).2.2
      change (trialUnpack (trialNineDirectionCoefficients fN (w.1, w.2)))⁻¹.det ≠ 0
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      exact inv_ne_zero hdet0
    exact AnalyticMatrixInverse.analyticAt_inverse_component
      (fun u : ℂ × MPt => trialMetricOfGraph fN u.1 u.2) hM_an hM_det a₁ b₁
  intro i y hy q hq
  let Eik : ℂ × MPt → ℂ := fun w => ft14LightStageEik
    (fun u : MPt × K5Dir => ft4GraphLift (f' p) w.1 i u.1 u.2)
    (trialMetricOfGraph fN w.1 w.2)⁻¹ w.2 q
  have hEik_an : AnalyticOnNhd ℂ Eik (ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) r_pt) := by
    have hf_an_w : AnalyticOnNhd ℂ
        (fun w : ℂ × MPt => ft4GraphLift (f' p) w.1 i w.2 q)
        (ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) r_pt) := by
      intro w hw
      have hsum : (fun u : ℂ × MPt => ft4GraphLift (f' p) u.1 i u.2 q) =
          fun u => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (f' p i u.2 q) l * u.1 ^ l :=
        funext fun u => p59_mg_jetLift_eq_sum (N + 1) _ u.1
      rw [hsum]
      refine Finset.analyticAt_fun_sum _ fun l _ => ?_
      have hd : DifferentiableOn ℂ (fun x' : MPt => jetCoeff (N + 1) (f' p i x' q) l)
          (ball (0 : MPt) r_pt) :=
        (hf'_hol_ball_p p hp i l).comp (differentiable_id.prodMk (differentiable_const q)).differentiableOn
          fun x' hx' => ⟨hx', hq⟩
      have ha := hOsg MPt (ball (0 : MPt) r_pt) _ isOpen_ball hd w.2 hw.2
      exact (AnalyticAt.comp_of_eq (f := (Prod.snd : ℂ × MPt → MPt)) ha analyticAt_snd rfl).fun_mul
        (analyticAt_fst.pow l)
    have hfd_an : ∀ a₁ : Index, AnalyticOnNhd ℂ
        (fun w : ℂ × MPt => fderiv ℂ (fun y' : MPt => ft4GraphLift (f' p) w.1 i y' q) w.2
          (Pi.single a₁ 1))
        (ball (0 : ℂ) η_m ×ˢ ball (0 : MPt) r_pt) := by
      intro a₁ w hw
      have hfull := hf_an_w w hw
      have hdir : AnalyticAt ℂ
          (fun u : ℂ × MPt => fderiv ℂ (fun v : ℂ × MPt => ft4GraphLift (f' p) v.1 i v.2 q) u
            ((0 : ℂ), Pi.single a₁ 1)) w :=
        ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (Pi.single a₁ 1 : MPt))).analyticAt _).comp
          hfull.fderiv
      refine hdir.congr ?_
      filter_upwards [hfull.eventually_analyticAt] with u hu
      have hc : HasFDerivAt (fun y' : MPt => ft4GraphLift (f' p) u.1 i y' q)
          ((fderiv ℂ (fun v : ℂ × MPt => ft4GraphLift (f' p) v.1 i v.2 q) u).comp
            (ContinuousLinearMap.inr ℂ ℂ MPt)) u.2 :=
        HasFDerivAt.comp (g := fun v : ℂ × MPt => ft4GraphLift (f' p) v.1 i v.2 q)
          (f := fun y' : MPt => (u.1, y')) u.2 hu.differentiableAt.hasFDerivAt
          (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2)
      rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    intro w hw
    refine Finset.analyticAt_fun_sum _ fun a₁ _ => (hfd_an a₁ w hw).fun_mul ?_
    exact Finset.analyticAt_fun_sum _ fun b₁ _ => (hG_an a₁ b₁ w hw).fun_mul (hfd_an b₁ w hw)
  have hcoeff_an := (hAmp MPt (ball (0 : MPt) r_pt) η_m Eik isOpen_ball hη_m_pos hEik_an).1
  have hq_norm : ‖q‖ < r_dir := mem_ball_zero_iff.1 hq
  have hp_dom : (q 0, q 1) ∈ p1p1ChartDomain r_dir :=
    ⟨⟨(norm_le_pi_norm q 0).trans_lt hq_norm, False.elim⟩,
     ⟨(norm_le_pi_norm q 1).trans_lt hq_norm, False.elim⟩⟩
  have hq_eta : (![q 0, q 1] : K5Dir) = q := by funext l; fin_cases l <;> rfl
  have heik_eq_null : ∀ y' ∈ ball (0 : MPt) r_pt,
      jetTrunc (N + 1) (fun ε => Eik (ε, y')) =
        nativeSkyQuadratic (N + 1)
          (fun σ z => jetLift (N + 1) (A_p.graph σ.swap z.2.1 z.2.2) z.1)
          (fun e x => (trialMetricOfGraph fN e x)⁻¹) y' i.swap (q 0, q 1) := by
    intro y' hy'
    congr 1; funext ε
    have hdiff_u : DifferentiableAt ℂ
        (fun u : MPt × K5Dir => ft4GraphLift (f' p) ε i u.1 u.2) (y', q) := by
      have hsum : (fun u : MPt × K5Dir => ft4GraphLift (f' p) ε i u.1 u.2) =
          fun u => ∑ l ∈ Finset.range (N + 2), jetCoeff (N + 1) (f' p i u.1 u.2) l * ε ^ l :=
        funext fun u => p59_mg_jetLift_eq_sum (N + 1) _ ε
      rw [hsum]
      exact DifferentiableAt.fun_sum fun l _ =>
        ((hf'_hol_ball_p p hp i l).differentiableAt
          ((isOpen_ball.prod isOpen_ball).mem_nhds (Set.mk_mem_prod hy' hq))).mul_const (ε ^ l)
    have hfd_a : ∀ a₁ : Index,
        fderiv ℂ (fun x' : MPt => ft4GraphLift (f' p) ε i x' q) y' (Pi.single a₁ 1) =
          fderiv ℂ (fun u : MPt × K5Dir => ft4GraphLift (f' p) ε i u.1 u.2) (y', q)
            (Pi.single a₁ 1, 0) := by
      intro a₁
      have hcomp : HasFDerivAt (fun x' : MPt => ft4GraphLift (f' p) ε i x' q)
          ((fderiv ℂ (fun u : MPt × K5Dir => ft4GraphLift (f' p) ε i u.1 u.2) (y', q)).comp
            (ContinuousLinearMap.inl ℂ MPt K5Dir)) y' :=
        HasFDerivAt.comp (g := fun u : MPt × K5Dir => ft4GraphLift (f' p) ε i u.1 u.2)
          (f := fun x' : MPt => (x', q)) y' hdiff_u.hasFDerivAt
          (hasFDerivAt_prodMk_left (𝕜 := ℂ) y' q)
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    unfold Eik ft14LightStageEik trialSkyEnergy trialSkyCovector Matrix.mulVec
    simp only [dotProduct, hq_eta, Prod.swap_swap]
    simp_rw [hfd_a]; rfl
  apply (hJBasic (N + 1)).2.2.2.2.2
  intro l hl
  have hzero_c : jetCoeff (N + 1) (0 : JetAlgebra (N + 1)) l = 0 := by
    rw [← map_zero (algebraMap ℂ (JetAlgebra (N + 1))), (hJBasic (N + 1)).2.2.2.1]
    split_ifs <;> rfl
  rw [hJTrunc, hzero_c]; simp only [hl, ↓reduceIte]
  have hzero_ball : (fun y' : MPt => ampTaylorCoeff (fun ε => Eik (ε, y')) l) =ᶠ[𝓝 (0 : MPt)]
      fun _ => (0 : ℂ) := by
    filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds
      ⟨mem_ball_self hd_p_pos, mem_ball_self hr_pt_pos⟩] with y' hy'
    have h0 := congrArg (fun a => jetCoeff (N + 1) a l)
      ((heik_eq_null y' hy'.2).trans (hnull_p y' hy'.1 i.swap (q 0, q 1) hp_dom))
    rw [hJTrunc, hzero_c] at h0
    simpa only [hl, ↓reduceIte] using h0
  exact p59_mg_eqOn_ball_of_eventuallyEq hr_pt_pos (hcoeff_an l) analyticOnNhd_const hzero_ball y hy

private theorem p59_mg_cutoff_stage
    [P59MGCtx]
    {k N : ℕ} {P : GenerationPresentation}
    {V V' : Set (GenerationParam k)} {δ_c r_c rPt r_pt_0 r_pt r_dir : ℝ}
    {S_prev_graph : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra N}
    {S_next : GenerationParam k → GenerationStage (N + 1)}
    {f' : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra (N + 1)}
    (hV'V : V' ⊆ V)
    (hδc_pos : 0 < δ_c) (hr_dir1 : 1 < r_dir) (hr_dir_le_rc : r_dir ≤ r_c)
    (hr_pt_pos : 0 < r_pt) (hr_pt_lt_0 : r_pt < r_pt_0) (hr_pt_le : r_pt ≤ rPt)
    (hNext_dom : ∀ p ∈ V, (S_next p).chart = (fun _ => k5Tube δ_c r_c) ∧
      (S_next p).overlap = supplementTubeOverlap δ_c r_c)
    (hNext_fin : ∀ p ∈ V, IsFiniteContactStage (S_next p))
    (hNext_ind : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (S_next p).overlap i j, ∀ q,
      (S_next p).point i j z q = generationPointFromLog (N + 1) ((S_next p).logCoeff i j) i j z q)
    (hNext_cg : ∀ p ∈ V, ∀ i j m, (S_next p).logCoeff i j m ∈ k5CubicGauge ((S_next p).overlap j i))
    (hNext_flatPt : ∀ p ∈ V, ∀ i j, ∀ z ∈ (S_next p).overlap i j,
      (fun q => residue (N + 1) ((S_next p).point i j z q)) = k5Transition i j z)
    (hNext_logDiff : ∀ i j, ∀ m ≤ N + 1, DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => (S_next v.1).logCoeff i j m v.2)
      (V ×ˢ supplementTubeOverlap δ_c r_c j i))
    (hNext_ptDiff : ∀ i j q, ∀ l ≤ N + 1, DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => jetCoeff (N + 1) ((S_next v.1).point i j v.2 q) l)
      (V ×ˢ supplementTubeOverlap δ_c r_c i j))
    (hf'_diff : ∀ i, ∀ l ≤ N + 1, DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir => jetCoeff (N + 1) (f' v.1 i v.2.1 v.2.2) l)
      (V ×ˢ (ball (0 : MPt) r_pt_0 ×ˢ ball (0 : K5Dir) r_dir)))
    (hf'_rest : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ i q,
      restriction N (f' p i x q) = S_prev_graph p i x q)
    (hf'_flat : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ i q,
      residue (N + 1) (f' p i x q) = ft2FlatScalar i x q)
    (hf'_four_flat : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ a₁ b₁ : Bool,
      f' p (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (hf'_norm : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsNormalizedFiniteScalarFamilyOn (S_next p) (fun i => f' p i x) x r_dir)
    (hf'_allLaws : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      HasFiniteScalarGraphAction (S_next p) (fun i => f' p i x) r_dir)
    (heik_f' : ∀ p ∈ V', ∀ i, ∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun u : MPt × K5Dir => ft4GraphLift (f' p) ε i u.1 u.2)
        (trialMetricOfGraph (fun e => ft4GraphLift (f' p) e (false, false)) ε y)⁻¹ y q) = 0) :
    ∃ (δ' r' : ℝ)
      (g_fin : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra (N + 1))
      (r_pt' r_dir' ρ₀ : ℝ),
      0 < δ' ∧ δ' ≤ δ_c ∧ 1 < r' ∧ r' ≤ r_c ∧ r_pt' ≤ rPt ∧ r_dir' = r' ∧
      let S' : GenerationParam k → GenerationStage (N + 1) := fun p =>
        { S_next p with
          chart := fun _ => k5Tube δ' r'
          overlap := supplementTubeOverlap δ' r'
          graph := g_fin p }
      IsFamilyUniformGraphData P V' δ' r' r_pt' r_dir' ρ₀ S' ∧
      ∀ p ∈ V', ∀ x ∈ Metric.ball (0 : MPt) r_pt', ∀ i : K5Chart, ∀ q ∈ Metric.ball (0 : K5Dir) r_dir',
        restriction N (g_fin p i x q) = S_prev_graph p i x q := by
  have hr_dir0 : 0 < r_dir := zero_lt_one.trans hr_dir1
  have hf'_hol_ball_p : ∀ p ∈ V', ∀ i, JetHolomorphicOn (N + 1)
      (fun u : MPt × K5Dir => f' p i u.1 u.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir) := by
    intro p hp i
    refine p59_mg_jetCoeff_all_diff fun l hl => ?_
    exact (hf'_diff i l hl).comp ((differentiable_const p).prodMk differentiable_id).differentiableOn
      fun u hu => ⟨hV'V hp, ball_subset_ball hr_pt_lt_0.le hu.1, hu.2⟩
  let K_fit : ℝ := 1 + r_dir + 2 * (2 + r_dir) * r_dir ^ 2
  have hK_fit_pos : 0 < K_fit := by dsimp [K_fit]; positivity
  let δ' : ℝ := min δ_c (r_pt / (2 * K_fit))
  have hδ'_pos : 0 < δ' := lt_min hδc_pos (by positivity)
  have hδ'_le : δ' ≤ δ_c := min_le_left _ _
  let ρ₀ : ℝ := (2 + r_dir) * δ'
  have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  have hfit_ineq : (1 + r_dir) * δ' + 2 * ρ₀ * r_dir ^ 2 < r_pt := by
    have hle : δ' ≤ r_pt / (2 * K_fit) := min_le_right _ _
    have h1 : K_fit * δ' ≤ r_pt / 2 := by
      calc K_fit * δ' ≤ K_fit * (r_pt / (2 * K_fit)) := mul_le_mul_of_nonneg_left hle hK_fit_pos.le
        _ = r_pt / 2 := by field_simp [hK_fit_pos.ne']
    have h2 : (1 + r_dir) * δ' + 2 * ρ₀ * r_dir ^ 2 = K_fit * δ' := by dsimp [ρ₀, K_fit]; ring
    linarith
  let g_fin : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra (N + 1) :=
    fun p => ft14MoserCutoffGraph r_dir (f' p)
  let S' : GenerationParam k → GenerationStage (N + 1) := fun p =>
    { S_next p with
      chart := fun _ => k5Tube δ' r_dir
      overlap := supplementTubeOverlap δ' r_dir
      graph := g_fin p }
  have hS'_ov_sub : ∀ p ∈ V', ∀ i j, (S' p).overlap i j ⊆ (S_next p).overlap i j := by
    intro p hp i j
    show supplementTubeOverlap δ' r_dir i j ⊆ (S_next p).overlap i j
    rw [(hNext_dom p (hV'V hp)).2]
    exact p59_mg_overlap_sub hδ'_le hr_dir_le_rc i j
  have hS'_fin : ∀ p ∈ V', IsFiniteContactStage (S' p) := fun p hp =>
    p59_mg_shrink_finiteContactStage hδ'_pos hδ'_le hr_dir1 hr_dir_le_rc
      (hNext_dom p (hV'V hp)).1 (hNext_dom p (hV'V hp)).2 (hNext_fin p (hV'V hp))
      (hNext_flatPt p (hV'V hp)) (g_fin p)
  have hS'_contact : IsFamilyUniformContactData P V' δ' r_dir S' := by
    refine ⟨hδ'_pos, hr_dir1, fun _ _ => ⟨rfl, rfl⟩, hS'_fin,
      fun p hp i j hij z hz q => hNext_ind p (hV'V hp) i j hij z (hS'_ov_sub p hp i j hz) q,
      fun p hp i j m => ?_,
      fun p hp i j z hz => hNext_flatPt p (hV'V hp) i j z (hS'_ov_sub p hp i j hz),
      fun i j m hm => (hNext_logDiff i j m hm).mono
        (Set.prod_mono hV'V (p59_mg_overlap_sub hδ'_le hr_dir_le_rc j i)),
      fun i j q l hl => (hNext_ptDiff i j q l hl).mono
        (Set.prod_mono hV'V (p59_mg_overlap_sub hδ'_le hr_dir_le_rc i j))⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hrestrict, _⟩ :=
      hIdCalc 5 k5NormalIdx ((S_next p).overlap j i) ((hNext_fin p (hV'V hp)).2.1 j i).1
    exact hrestrict 3 _ _ ((hS'_fin p hp).2.1 j i).1 (hS'_ov_sub p hp j i)
      (hNext_cg p (hV'V hp) i j m)
  refine ⟨δ', r_dir, g_fin, r_pt, r_dir, ρ₀, hδ'_pos, hδ'_le, hr_dir1, hr_dir_le_rc, hr_pt_le, rfl,
    ⟨hS'_contact, hr_pt_pos, hr_dir1, hρ₀_pos, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    refine ⟨hS'_fin p hp,
      fun i j hij z hz q => hNext_ind p (hV'V hp) i j hij z (hS'_ov_sub p hp i j hz) q,
      hr_pt_pos, hr_dir1, ?_, fun i j z hz => p59_mg_annulus_of_overlap hr_dir1 i j hz,
      ?_, ?_, ?_, ?_⟩
    · intro x hx σ τ u hu m
      let i := σ.swap; let j := τ.swap; let q : K5Dir := ![u.1, u.2]
      have hq_norm : ‖q‖ < r_dir :=
        (pi_norm_lt_iff hr_dir0).2 fun l => by fin_cases l; exact hu.1.1; exact hu.2.1
      have hq_ball : q ∈ ball (0 : K5Dir) r_dir := mem_ball_zero_iff.2 hq_norm
      have hLHS : (fun ε => ft4PolyTransition (S' p).point ε i j
            (k5Jet1 (ft4GraphLift (g_fin p) ε i x) q) m) =
          fun ε => ft4PolyTransition (S_next p).point ε i j
            (k5Jet1 (ft4GraphLift (f' p) ε i x) q) m :=
        funext fun ε => by rw [p59_mg_cutoff_k5Jet1_eq r_dir (f' p) ε i x hq_ball]
      have hqtar_eq : ∀ ε, k5DirProj (ft4PolyTransition (S' p).point ε i j)
            (ft4GraphLift (g_fin p) ε i x) q =
          k5DirProj (ft4PolyTransition (S_next p).point ε i j)
            (ft4GraphLift (f' p) ε i x) q := fun ε => by
        unfold k5DirProj; rw [p59_mg_cutoff_k5Jet1_eq r_dir (f' p) ε i x hq_ball]
      let z0 : P9Pt := k5Jet1 (ft4GraphLift (f' p) 0 i x) q
      have hz0_ov : z0 ∈ (S_next p).overlap i j := by
        have hact := ((hf'_norm p (hV'V hp) x (ball_subset_ball hr_pt_lt_0.le hx)).action σ τ u hu).1
        have hbody : stagePointJetBody (N + 1) (finiteScalarFamilyGraphPoint (f' p i x) u) = z0 := by
          funext l; exact hTruncRes (N + 1) _
        rwa [hbody] at hact
      have hφ0 : ft4PolyTransition (S_next p).point 0 i j z0 = k5Transition i j z0 := by
        funext d; change jetLift (N + 1) ((S_next p).point i j z0 d) 0 = _
        rw [hJetC.1.1]; exact congrFun (hNext_flatPt p (hV'V hp) i j z0 hz0_ov) d
      have hqtar0 : k5DirProj (ft4PolyTransition (S_next p).point 0 i j)
          (ft4GraphLift (f' p) 0 i x) q ∈ ball (0 : K5Dir) r_dir := by
        rw [mem_ball_zero_iff]
        refine (pi_norm_lt_iff hr_dir0).2 fun l => ?_
        have hdp : k5DirProj (ft4PolyTransition (S_next p).point 0 i j)
            (ft4GraphLift (f' p) 0 i x) q = ![k5Transition i j z0 2, k5Transition i j z0 4] := by
          unfold k5DirProj; rw [hφ0]
        rw [hdp]
        fin_cases l
        · rw [p59_mg_k5Transition_2]; split_ifs with h2
          · exact hu.1.1
          · have hgt : r_dir⁻¹ < ‖u.1‖ := hu.1.2 h2
            have hp1_pos : 0 < ‖u.1‖ := (inv_pos.mpr hr_dir0).trans hgt
            show ‖(u.1)⁻¹‖ < r_dir; rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp1_pos]
            have := mul_lt_mul_of_pos_right hgt hr_dir0
            rw [inv_mul_cancel₀ hr_dir0.ne'] at this; linarith
        · rw [p59_mg_k5Transition_4]; split_ifs with h4
          · exact hu.2.1
          · have hgt : r_dir⁻¹ < ‖u.2‖ := hu.2.2 h4
            have hp2_pos : 0 < ‖u.2‖ := (inv_pos.mpr hr_dir0).trans hgt
            show ‖(u.2)⁻¹‖ < r_dir; rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hp2_pos]
            have := mul_lt_mul_of_pos_right hgt hr_dir0
            rw [inv_mul_cancel₀ hr_dir0.ne'] at this; linarith
      have hcont_jet : Continuous fun ε : ℂ => k5Jet1 (ft4GraphLift (f' p) ε i x) q :=
        p59_mg_k5Jet1_continuous (f' p) i hx hq_ball (hf'_hol_ball_p p hp i)
      have hcont_pt : ∀ s : Fin 5, ContinuousAt
          (fun v : ℂ × P9Pt => ft4PolyTransition (S_next p).point v.1 i j v.2 s) (0, z0) := fun s =>
        (p59_mg_polyLift_analyticAt ((hNext_fin p (hV'V hp)).2.1 i j).1
          (fun w => (S_next p).point i j w s)
          ((hNext_fin p (hV'V hp)).2.2.2.2.1 i j s) hz0_ov).continuousAt
      have hpair : ContinuousAt (fun ε : ℂ => (ε, k5Jet1 (ft4GraphLift (f' p) ε i x) q)) 0 :=
        continuousAt_id.prodMk hcont_jet.continuousAt
      have hcont_qtar : ContinuousAt
          (fun ε : ℂ => k5DirProj (ft4PolyTransition (S_next p).point ε i j)
            (ft4GraphLift (f' p) ε i x) q) 0 := by
        refine continuousAt_pi.2 fun l => ?_
        fin_cases l
        · exact ContinuousAt.comp
            (g := fun v : ℂ × P9Pt => ft4PolyTransition (S_next p).point v.1 i j v.2 2)
            (f := fun ε : ℂ => (ε, k5Jet1 (ft4GraphLift (f' p) ε i x) q)) (hcont_pt 2) hpair
        · exact ContinuousAt.comp
            (g := fun v : ℂ × P9Pt => ft4PolyTransition (S_next p).point v.1 i j v.2 4)
            (f := fun ε : ℂ => (ε, k5Jet1 (ft4GraphLift (f' p) ε i x) q)) (hcont_pt 4) hpair
      have hev_tar : ∀ᶠ ε in 𝓝 (0 : ℂ),
          k5DirProj (ft4PolyTransition (S_next p).point ε i j)
            (ft4GraphLift (f' p) ε i x) q ∈ ball (0 : K5Dir) r_dir :=
        hcont_qtar.eventually (isOpen_ball.mem_nhds hqtar0)
      have hRHS : jetTrunc (N + 1) (fun ε => k5Jet1 (ft4GraphLift (g_fin p) ε j x)
            (k5DirProj (ft4PolyTransition (S' p).point ε i j) (ft4GraphLift (g_fin p) ε i x) q) m) =
          jetTrunc (N + 1) (fun ε => k5Jet1 (ft4GraphLift (f' p) ε j x)
            (k5DirProj (ft4PolyTransition (S_next p).point ε i j) (ft4GraphLift (f' p) ε i x) q) m) :=
        hJetC.1.2.1 (N + 1) (hev_tar.mono fun ε hε => by
          dsimp only; rw [hqtar_eq ε, p59_mg_cutoff_k5Jet1_eq r_dir (f' p) ε j x hε])
      rw [hLHS, hRHS]
      exact congrFun (hf'_allLaws p (hV'V hp) x (ball_subset_ball hr_pt_lt_0.le hx) σ τ u hu) m
    · intro i l
      exact (hf'_hol_ball_p p hp i l).congr fun u hu => by
        show jetCoeff (N + 1) (ft14MoserCutoffGraph r_dir (f' p) i u.1 u.2) l = _
        rw [p59_mg_cutoff_eq_of_mem r_dir (f' p) i u.1 hu.2]
    · intro i y hy q
      dsimp only [S', g_fin, ft14MoserCutoffGraph]
      split_ifs with hq
      · exact hf'_flat p (hV'V hp) y (ball_subset_ball hr_pt_lt_0.le hy) i q
      · simpa using (residue (N + 1)).commutes (ft2FlatScalar i y q)
    · intro i y hy q hq
      have heq_eik : (fun ε => ft14LightStageEik
            (fun u : MPt × K5Dir => ft4GraphLift (g_fin p) ε i u.1 u.2)
            (trialMetricOfGraph (fun e => ft4GraphLift (g_fin p) e (false, false)) ε y)⁻¹ y q) =
          fun ε => ft14LightStageEik
            (fun u : MPt × K5Dir => ft4GraphLift (f' p) ε i u.1 u.2)
            (trialMetricOfGraph (fun e => ft4GraphLift (f' p) e (false, false)) ε y)⁻¹ y q := by
        funext ε
        rw [p59_mg_cutoff_trialMetric_eq hr_dir1 (f' p) ε y]
        have hslice : (fun y' : MPt => ft4GraphLift (g_fin p) ε i y' q) =
            fun y' : MPt => ft4GraphLift (f' p) ε i y' q :=
          funext fun y' => by
            show jetLift (N + 1) (ft14MoserCutoffGraph r_dir (f' p) i y' q) ε = _
            rw [p59_mg_cutoff_eq_of_mem r_dir (f' p) i y' hq]; rfl
        unfold ft14LightStageEik; simp_rw [hslice]
      rw [heq_eik]; exact heik_f' p hp i y hy q hq
    · refine ⟨hρ₀_pos, fun i z hz => ?_, fun i j z hz => ?_⟩
      · refine ⟨hz.2.2.2.1, hz.2.2.2.2, ?_⟩
        have hb := p59_mg_rayBase_norm_le hδ'_pos hr_dir0.le i hz
        have hdir_le := p59_mg_rayDir_norm_le hr_dir1.le i hz
        have hmul : 2 * ρ₀ * ‖ft2RayDir i z‖ ≤ 2 * ρ₀ * r_dir ^ 2 :=
          mul_le_mul_of_nonneg_left hdir_le (by positivity)
        linarith
      · have hwt : k5Transition i j z ∈ k5Tube δ' r_dir := hz.2.2
        have hhit_eq : ft2HitTime i j z =
            ft2Sign i * ft2RayBase j (k5Transition i j z) (p1Other i.2, p1Other i.1) := by
          unfold ft2HitTime ft2RayPoint; simp only [zero_smul, add_zero]
        rw [hhit_eq, norm_mul, p59_mg_sign_norm, one_mul]
        have hle := (norm_le_pi_norm (ft2RayBase j (k5Transition i j z))
          (p1Other i.2, p1Other i.1)).trans (p59_mg_rayBase_norm_le hδ'_pos hr_dir0.le j hwt)
        have hlt : (1 + r_dir) * δ' < ρ₀ := by dsimp [ρ₀]; nlinarith
        exact hle.trans_lt hlt
  · intro p hp x hx a₁ b₁
    have hq_in : (![if a₁ then (1 : ℂ) else 0, if b₁ then (1 : ℂ) else 0] : K5Dir) ∈
        ball (0 : K5Dir) r_dir := by
      rw [mem_ball_zero_iff]
      refine (pi_norm_lt_iff hr_dir0).2 fun m => ?_
      fin_cases m <;> cases a₁ <;> cases b₁ <;> simp [hr_dir1, hr_dir0]
    change ft14MoserCutoffGraph r_dir (f' p) (false, false) x _ = _
    rw [p59_mg_cutoff_eq_of_mem r_dir (f' p) (false, false) x hq_in]
    exact hf'_four_flat p (hV'V hp) x (ball_subset_ball hr_pt_lt_0.le hx) a₁ b₁
  · intro i l hl
    exact ((hf'_diff i l hl).mono (Set.prod_mono hV'V
      (Set.prod_mono (ball_subset_ball hr_pt_lt_0.le) Subset.rfl))).congr fun v hv => by
        show jetCoeff (N + 1) (ft14MoserCutoffGraph r_dir (f' v.1) i v.2.1 v.2.2) l = _
        rw [p59_mg_cutoff_eq_of_mem r_dir (f' v.1) i v.2.1 hv.2.2]
  · intro p hp x hx i q hq
    change restriction N (ft14MoserCutoffGraph r_dir (f' p) i x q) = _
    rw [p59_mg_cutoff_eq_of_mem r_dir (f' p) i x hq]
    exact hf'_rest p (hV'V hp) x (ball_subset_ball hr_pt_lt_0.le hx) i q

/-! ## Section 5: Main family-uniform Moser graph theorem -/

private theorem p59_mg_fprime_diff
    [P59MGCtx]
    {k N : ℕ} {V : Set (GenerationParam k)} {rPt rDir r_pt_0 r_dir : ℝ}
    {S_prev_graph : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra N}
    {g : P1P1Chart → (GenerationParam k × MPt) → ℂ × ℂ → ℂ}
    (hr_pt_0_le : r_pt_0 ≤ rPt) (hr_dir_pos : 0 < r_dir) (hr_dir_le : r_dir ≤ rDir)
    (hGraphDiff_prev : ∀ i, ∀ l ≤ N, DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir => jetCoeff N (S_prev_graph v.1 i v.2.1 v.2.2) l)
      (V ×ˢ (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir)))
    (hg_fam0 : IsP1P1Family0 (V ×ˢ ball (0 : MPt) r_pt_0) r_dir g)
    (i : K5Chart) (l : ℕ) (_hl : l ≤ N + 1) :
    DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir =>
        jetCoeff (N + 1) (finiteScalarCorrectHighest (fun j => S_prev_graph v.1 j v.2.1)
          (fun σ => g σ (v.1, v.2.1)) i v.2.2) l)
      (V ×ˢ (ball (0 : MPt) r_pt_0 ×ˢ ball (0 : K5Dir) r_dir)) := by
  let Uf : Set (GenerationParam k × MPt × K5Dir) :=
    V ×ˢ (ball (0 : MPt) r_pt_0 ×ˢ ball (0 : K5Dir) r_dir)
  have hOld : JetHolomorphicOn N
      (fun v : GenerationParam k × MPt × K5Dir => S_prev_graph v.1 i v.2.1 v.2.2) Uf :=
    p59_mg_jetCoeff_all_diff fun m hm => (hGraphDiff_prev i m hm).mono
      (Set.prod_mono Subset.rfl (Set.prod_mono (ball_subset_ball hr_pt_0_le)
        (ball_subset_ball hr_dir_le)))
  have hLifted := (hJLift N).2.2.2.2.2.2 (GenerationParam k × MPt × K5Dir) Uf
    (fun v => S_prev_graph v.1 i v.2.1 v.2.2) hOld l
  let A : GenerationParam k × MPt × K5Dir → (GenerationParam k × MPt) × (ℂ × ℂ) :=
    fun v => ((v.1, v.2.1), (v.2.2 0, v.2.2 1))
  have hv2 : Differentiable ℂ (fun v : GenerationParam k × MPt × K5Dir => v.2) := differentiable_snd
  have hv22 : Differentiable ℂ (fun v : GenerationParam k × MPt × K5Dir => v.2.2) :=
    differentiable_snd.comp hv2
  have hA_diff : Differentiable ℂ A :=
    (differentiable_fst.prodMk (differentiable_fst.comp hv2)).prodMk
      (((differentiable_apply 0 : Differentiable ℂ (fun q : K5Dir => q 0)).comp hv22).prodMk
        ((differentiable_apply 1 : Differentiable ℂ (fun q : K5Dir => q 1)).comp hv22))
  have hA_maps : MapsTo A Uf ((V ×ˢ ball (0 : MPt) r_pt_0) ×ˢ p1p1ChartDomain r_dir) := by
    intro v hv
    have hq : v.2.2 ∈ finiteScalarDirectionDomain r_dir := by
      rw [p59_mg_dirDomain_eq_ball hr_dir_pos]; exact hv.2.2
    exact ⟨⟨hv.1, hv.2.1⟩, ⟨⟨hq.1, False.elim⟩, ⟨hq.2, False.elim⟩⟩⟩
  have hg_comp : DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir => g i.swap (v.1, v.2.1) (v.2.2 0, v.2.2 1)) Uf :=
    (hg_fam0 i.swap).comp hA_diff.differentiableOn hA_maps
  have hcoeff : (fun v : GenerationParam k × MPt × K5Dir =>
        jetCoeff (N + 1) (finiteScalarCorrectHighest (fun j => S_prev_graph v.1 j v.2.1)
          (fun σ => g σ (v.1, v.2.1)) i v.2.2) l) =
      fun v => jetCoeff (N + 1) (jetCoeffLift N (S_prev_graph v.1 i v.2.1 v.2.2)) l +
        g i.swap (v.1, v.2.1) (v.2.2 0, v.2.2 1) * jetCoeff (N + 1) (highestGenerator N) l := by
    funext v; simp only [finiteScalarCorrectHighest, (hJBasic (N + 1)).1, (hJBasic (N + 1)).2.1]
  rw [hcoeff]; exact hLifted.add (hg_comp.mul (differentiableOn_const _))

private theorem p59_mg_trial_cocycle
    [P59MGCtx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V : Set (GenerationParam k)} {δ R rPt rDir η δ_c r_c R_hi r_pt_0 : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {S_next : GenerationParam k → GenerationStage (N + 1)}
    (hP : IsP59RepairPresentation P)
    (hPrev : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev)
    (hNext : IsFamilyUniformContactData P V δ_c r_c S_next)
    (hδc_le : δ_c ≤ δ) (hrc_le : r_c ≤ R)
    (hR_hi1 : 1 < R_hi) (hR_hi_lt_dir : R_hi < rDir) (hR_hi_lt_rc : R_hi < r_c)
    (hr_pt_0_pos : 0 < r_pt_0) (hr_pt_0_le : r_pt_0 ≤ rPt) (hr_pt_0_bd : (1 + R_hi) * r_pt_0 < δ_c)
    (hLogs : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (S_next p).overlap j i, ∀ t ≤ N,
      (S_next p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z) :
    (∀ p ∈ V, ∀ i j z, z ∈ (S_next p).overlap i j →
      stagePointJetBody (N + 1) ((S_next p).point i j z) = k5Transition i j z) ∧
    (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ σ τ u, u ∈ p1p1Overlap R_hi σ τ →
      finiteTrialScalarGraph (finiteTrialScalarOfLower (fun l => (S_prev p).1.graph l x))
        σ.swap (0, trialDirection u) ∈ (S_next p).overlap σ.swap τ.swap) ∧
    (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsNormalizedFiniteScalarFamilyOn (S_prev p).1 (fun l => (S_prev p).1.graph l x) x R_hi) ∧
    (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsFiniteTrialScalarOn N (S_next p)
        (finiteTrialScalarOfLower (fun l => (S_prev p).1.graph l x)) R_hi ∧
      IsP1P1Cocycle1 1 1 R_hi (fun σ τ => finiteTrialScalarResidual N (S_next p)
        (finiteTrialScalarOfLower (fun l => (S_prev p).1.graph l x)) σ τ)) := by
  rcases hPrev with ⟨_, _, _, _, _, _, _, _, hInv_all, hRad_all,
    hTube_all, _, _, hGraphFlat, hGraph4, _, _, hGraphDiff_prev, _, _, _⟩
  rcases hNext with ⟨_, _, hNext_dom, hNext_fin, hNext_ind, _, _, _, _⟩
  have hR_hi0 : 0 < R_hi := zero_lt_one.trans hR_hi1
  have hov_nest : ∀ p ∈ V, ∀ i j, (S_next p).overlap i j ⊆ (S_prev p).1.overlap i j := by
    intro p hp i j; rw [(hNext_dom p hp).2]
    exact (p59_mg_overlap_sub hδc_le hrc_le i j).trans ((hTube_all p hp).2 i j)
  have hPtRest_all : ∀ p ∈ V,
      (∀ i j z, z ∈ (S_next p).overlap i j → ∀ d,
        restriction N ((S_next p).point i j z d) = (S_prev p).1.point i j z d) ∧
      (∀ i j z, z ∈ (S_next p).overlap i j →
        stagePointJetBody (N + 1) ((S_next p).point i j z) = k5Transition i j z) := by
    intro p hp; have hInv := (hInv_all p hp).1
    exact hPtRest.2.2 N P (S_prev p).1 (S_next p) hInv.1.2.1 (hNext_fin p hp)
      hP.1.2.2.1 (hov_nest p hp)
      (fun i j hij z hz => funext fun q => hNext_ind p hp i j hij z hz q)
      (fun i j hij z hz => funext fun q => hInv.1.2.2.1 i j hij z hz q)
      (hLogs p hp) (fun i j z hz => hInv.2.1 i j z hz)
  have hhol_prev_x : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ i : K5Chart,
      JetHolomorphicOn N ((S_prev p).1.graph i x) (ball (0 : K5Dir) R_hi) := by
    intro p hp x hx i
    refine p59_mg_jetCoeff_all_diff fun l hl => ?_
    have hcomp : Differentiable ℂ (fun q : K5Dir => (p, x, q)) :=
      (differentiable_const p).prodMk ((differentiable_const x).prodMk differentiable_id)
    exact (hGraphDiff_prev i l hl).comp hcomp.differentiableOn fun q hq =>
      ⟨hp, ball_subset_ball hr_pt_0_le hx, ball_subset_ball hR_hi_lt_dir.le hq⟩
  have hKeep : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ σ τ u, u ∈ p1p1Overlap R_hi σ τ →
      finiteTrialScalarGraph (finiteTrialScalarOfLower (fun l => (S_prev p).1.graph l x))
        σ.swap (0, trialDirection u) ∈ (S_next p).overlap σ.swap τ.swap := by
    intro p hp x hx σ τ u hu
    have hF0 : (fun q => finiteTrialScalarOfLower (fun l => (S_prev p).1.graph l x) σ.swap (0, q)) =
        ft2FlatScalar σ.swap x := funext fun q => by
      show jetLift N ((S_prev p).1.graph σ.swap x q) 0 = ft2FlatScalar σ.swap x q
      rw [hJetC.1.1, hGraphFlat p hp x (ball_subset_ball hr_pt_0_le hx) σ.swap q]
    change k5Jet1 (fun q => finiteTrialScalarOfLower (fun l => (S_prev p).1.graph l x) σ.swap (0, q))
      ![u.1, u.2] ∈ (S_next p).overlap σ.swap τ.swap
    rw [hF0, (hNext_dom p hp).2]
    exact p59_mg_flatJet_in_tubeOverlap hR_hi1 hR_hi_lt_rc hr_pt_0_pos hr_pt_0_bd hx σ τ hu
  have hFive_prev : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ σ τ u, u ∈ p1p1Overlap R_hi σ τ →
      let F := finiteTrialScalarOfLower (fun l => (S_prev p).1.graph l x)
      jetTruncVec N (fun ε => finiteTrialScalarImage (S_prev p).1 F σ.swap τ.swap (ε, trialDirection u)) =
        jetTruncVec N (fun ε => finiteTrialScalarTarget (S_prev p).1 F σ.swap τ.swap (ε, trialDirection u)) ∧
      FiniteScalarFamilyActionAt (S_prev p).1 (fun l => (S_prev p).1.graph l x) σ τ u := by
    intro p hp x hx σ τ u hu; have hInv := (hInv_all p hp).1
    exact p59_mg_lower_fiveCoord_and_action (S_prev p).1 (S_prev p).2
      hInv.1.1.1 hInv.2.2.2.2.2.1 hInv.1.2.1 hInv.2.1
      hR_hi1 hR_hi_lt_rc (hR_hi_lt_dir.le.trans (hRad_all p hp).2) hr_pt_0_pos
      (hr_pt_0_le.trans (hRad_all p hp).1) hr_pt_0_bd
      (fun i j => (p59_mg_overlap_sub hδc_le hrc_le i j).trans ((hTube_all p hp).2 i j))
      hx (hGraphFlat p hp x (ball_subset_ball hr_pt_0_le hx)) (hhol_prev_x p hp x hx) σ τ hu
  have hNorm_prev : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsNormalizedFiniteScalarFamilyOn (S_prev p).1 (fun l => (S_prev p).1.graph l x) x R_hi := by
    intro p hp x hx
    refine ⟨fun i => ?_, fun σ τ u hu => (hFive_prev p hp x hx σ τ u hu).2,
      p59_mg_lower_four (S_prev p).1 x (hGraph4 p hp x (ball_subset_ball hr_pt_0_le hx))⟩
    rw [p59_mg_dirDomain_eq_ball hR_hi0]; exact hhol_prev_x p hp x hx i
  refine ⟨fun p hp => (hPtRest_all p hp).2, hKeep, hNorm_prev, fun p hp x hx => ?_⟩
  have hInv := (hInv_all p hp).1
  have htr := hTriScal.2.2.2.2.2.2.2.2.2.2.2.2.2 N (S_next p) (S_prev p).1
    (hNext_fin p hp) hInv.1.2.1 (hov_nest p hp) (hPtRest_all p hp).1 (hPtRest_all p hp).2
    (fun l => (S_prev p).1.graph l x) R_hi hR_hi1 (hNorm_prev p hp x hx).hol
    (hKeep p hp x hx) (fun σ τ u hu => (hFive_prev p hp x hx σ τ u hu).1)
  exact ⟨htr, (hTriCech.2.2.2.1 N (S_next p) (hNext_fin p hp) _ R_hi hR_hi1 htr
    (hPtRest_all p hp).2).2⟩

private def p59MgCorr {k N : ℕ}
    (f : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra N)
    (g : P1P1Chart → (GenerationParam k × MPt) → ℂ × ℂ → ℂ) :
    GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra (N + 1) :=
  fun p i x q => finiteScalarCorrectHighest (fun l => f p l x) (fun σ => g σ (p, x)) i q

private theorem p59_mg_fprime_norm_laws
    [P59MGCtx]
    {k N : ℕ} {P : GenerationPresentation} {V : Set (GenerationParam k)}
    {R_hi r_dir r_pt_0 : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {S_next : GenerationParam k → GenerationStage (N + 1)}
    {g : P1P1Chart → (GenerationParam k × MPt) → ℂ × ℂ → ℂ}
    (hP : IsP59RepairPresentation P)
    (hR_hi1 : 1 < R_hi) (hr_dir1 : 1 < r_dir) (hr_dir_lt_hi : r_dir < R_hi)
    (hNext_fin : ∀ p ∈ V, IsFiniteContactStage (S_next p))
    (hNext_ind : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (S_next p).overlap i j, ∀ q,
      (S_next p).point i j z q = generationPointFromLog (N + 1) ((S_next p).logCoeff i j) i j z q)
    (hNext_flat : ∀ p ∈ V, ∀ i j z, z ∈ (S_next p).overlap i j →
      stagePointJetBody (N + 1) ((S_next p).point i j z) = k5Transition i j z)
    (hholLogs : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ m < N + 1, ∀ y ∈ (S_next p).overlap j i,
      AnalyticAt ℂ ((S_next p).logCoeff i j (m + 1)) y)
    (hNorm_prev : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsNormalizedFiniteScalarFamilyOn (S_prev p).1 (fun l => (S_prev p).1.graph l x) x R_hi)
    (hTrial_all : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsFiniteTrialScalarOn N (S_next p)
        (finiteTrialScalarOfLower (fun l => (S_prev p).1.graph l x)) R_hi)
    (hg_fam0 : IsP1P1Family0 (V ×ˢ ball (0 : MPt) r_pt_0) r_dir g)
    (hg_eq : ∀ v ∈ V ×ˢ ball (0 : MPt) r_pt_0, ∀ σ τ u, u ∈ p1p1Overlap r_dir σ τ →
      finiteTrialScalarResidual N (S_next v.1)
        (finiteTrialScalarOfLower (fun l => (S_prev v.1).1.graph l v.2)) σ τ u =
        p1p1CechDelta0 1 1 (fun α => g α v) σ τ u)
    (hg_zero : ∀ v ∈ V ×ˢ ball (0 : MPt) r_pt_0, ∀ a₁ b₁ : Bool,
      g (false, false) v (if a₁ then 1 else 0, if b₁ then 1 else 0) = 0) :
    (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsNormalizedFiniteScalarFamilyOn (S_next p)
        (fun i => p59MgCorr (fun p => (S_prev p).1.graph) g p i x) x r_dir) ∧
    (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      HasFiniteScalarGraphAction (S_next p)
        (fun i => p59MgCorr (fun p => (S_prev p).1.graph) g p i x) r_dir) := by
  have hf'_norm : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsNormalizedFiniteScalarFamilyOn (S_next p)
        (fun i => p59MgCorr (fun p => (S_prev p).1.graph) g p i x) x r_dir := by
    intro p hp x hx
    have hloc : IsP1P1Cochain0 r_dir (fun σ => g σ (p, x)) := fun σ =>
      (hg_fam0 σ).comp ((differentiable_const (p, x)).prodMk differentiable_id).differentiableOn
        (fun _ hu => ⟨⟨hp, hx⟩, hu⟩)
    refine ⟨fun i => hLiftCorr.2.2.2.1 _ _ hr_dir_lt_hi.le (hNorm_prev p hp x hx).hol hloc i,
      fun σ τ u hu => ?_,
      hLiftCorr.2.2.2.2.2.1 _ _ x (hNorm_prev p hp x hx).four (hg_zero (p, x) ⟨hp, hx⟩)⟩
    have hwide := hLiftCorr.2.1 hr_dir1 hr_dir_lt_hi hu
    have hedge := hLiftCorr.2.2.2.2.2.2.1 (S_next p) (hNext_fin p hp)
      (fun l => (S_prev p).1.graph l x) R_hi hR_hi1 (hTrial_all p hp x hx)
      (hNext_flat p hp) σ τ u hwide
    exact hLiftCorr.2.2.2.2.2.2.2 (S_next p) (hNext_fin p hp)
      (fun l => (S_prev p).1.graph l x) (fun σ => g σ (p, x)) r_dir R_hi hr_dir1
      hr_dir_lt_hi.le (hNorm_prev p hp x hx).hol hloc (hNext_flat p hp) σ τ u hu hedge
      (hg_eq (p, x) ⟨hp, hx⟩ σ τ u hu)
  refine ⟨hf'_norm, fun p hp x hx σ τ u hu => ?_⟩
  apply hAllLaws (S_next p) (hNext_fin p hp) P hP.1.2.2.1 (hNext_flat p hp)
    (hholLogs p hp) (fun i j hij z hz => funext fun q => hNext_ind p hp i j hij z hz q)
    (fun i => p59MgCorr (fun p => (S_prev p).1.graph) g p i x) x r_dir hr_dir1
    (hf'_norm p hp x hx) σ τ (trialDirection u)
  simpa [trialDirection] using hu

private theorem p59_mg_solve_primitive
    [P59MGCtx]
    {k N : ℕ} {V : Set (GenerationParam k)} {rPt rDir δ_c r_c R_hi r_dir r_pt_0 : ℝ}
    {f : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra N}
    {S_next : GenerationParam k → GenerationStage (N + 1)}
    (hV_open : IsOpen V) (hr_pt_0_pos : 0 < r_pt_0) (hr_pt_0_le : r_pt_0 ≤ rPt)
    (hR_hi1 : 1 < R_hi) (hR_hi_lt_dir : R_hi < rDir) (hr_dir1 : 1 < r_dir) (hr_dir_lt_hi : r_dir < R_hi)
    (hGraphDiff_prev : ∀ i, ∀ l ≤ N, DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir => jetCoeff N (f v.1 i v.2.1 v.2.2) l)
      (V ×ˢ (ball (0 : MPt) rPt ×ˢ ball (0 : K5Dir) rDir)))
    (hNext_ov : ∀ p ∈ V, (S_next p).overlap = supplementTubeOverlap δ_c r_c)
    (hNext_flat : ∀ p ∈ V, ∀ i j z, z ∈ (S_next p).overlap i j →
      stagePointJetBody (N + 1) ((S_next p).point i j z) = k5Transition i j z)
    (hNext_ptDiff : ∀ i j q, ∀ l ≤ N + 1, DifferentiableOn ℂ
      (fun v : GenerationParam k × P9Pt => jetCoeff (N + 1) ((S_next v.1).point i j v.2 q) l)
      (V ×ˢ supplementTubeOverlap δ_c r_c i j))
    (hKeep : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ σ τ u, u ∈ p1p1Overlap R_hi σ τ →
      finiteTrialScalarGraph (finiteTrialScalarOfLower (fun l => f p l x))
        σ.swap (0, trialDirection u) ∈ (S_next p).overlap σ.swap τ.swap)
    (hTrial_coc : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
      IsP1P1Cocycle1 1 1 R_hi (fun σ τ => finiteTrialScalarResidual N (S_next p)
        (finiteTrialScalarOfLower (fun l => f p l x)) σ τ)) :
    ∃ g : P1P1Chart → (GenerationParam k × MPt) → ℂ × ℂ → ℂ,
      IsP1P1Family0 (V ×ˢ ball (0 : MPt) r_pt_0) r_dir g ∧
      (∀ v ∈ V ×ˢ ball (0 : MPt) r_pt_0, ∀ σ τ, ∀ u ∈ p1p1Overlap r_dir σ τ,
        finiteTrialScalarResidual N (S_next v.1)
          (finiteTrialScalarOfLower (fun l => f v.1 l v.2)) σ τ u =
        p1p1CechDelta0 1 1 (fun i => g i v) σ τ u) ∧
      ∀ v ∈ V ×ˢ ball (0 : MPt) r_pt_0, ∀ a₁ b₁ : Bool,
        g (false, false) v (if a₁ then 1 else 0, if b₁ then 1 else 0) = 0 := by
  have hFam1 : IsP1P1Family1 (V ×ˢ ball (0 : MPt) r_pt_0) R_hi
      (fun σ τ (v : GenerationParam k × MPt) u =>
        finiteTrialScalarResidual N (S_next v.1)
          (finiteTrialScalarOfLower (fun l => f v.1 l v.2)) σ τ u) :=
    p59_mg_family_residual_hol (f := f) hV_open hr_pt_0_pos hR_hi1
      (fun i l hl => (hGraphDiff_prev i l hl).mono
        (Set.prod_mono Subset.rfl (Set.prod_mono (ball_subset_ball hr_pt_0_le)
          (ball_subset_ball hR_hi_lt_dir.le))))
      hNext_ov hNext_flat hNext_ptDiff hKeep
  obtain ⟨g, h1, h2, h3⟩ := hNormPrim (E := GenerationParam k × MPt)
    (V ×ˢ ball (0 : MPt) r_pt_0) (hV_open.prod isOpen_ball) R_hi r_dir
    hr_dir1 hr_dir_lt_hi _ hFam1 (fun v hv => hTrial_coc v.1 hv.1 v.2 hv.2)
  exact ⟨g, h1, h2, h3⟩

private theorem p59_mg_fprime_rest_flat4
    [P59MGCtx]
    {k N : ℕ} {V : Set (GenerationParam k)} {rPt r_pt_0 : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {g : P1P1Chart → (GenerationParam k × MPt) → ℂ × ℂ → ℂ}
    (hr_pt_0_le : r_pt_0 ≤ rPt)
    (hGraphFlat : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) rPt, ∀ i q,
      residue N ((S_prev p).1.graph i x q) = ft2FlatScalar i x q)
    (hGraph4 : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) rPt, ∀ a₁ b₁ : Bool,
      (S_prev p).1.graph (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0]))
    (hg_zero : ∀ v ∈ V ×ˢ ball (0 : MPt) r_pt_0, ∀ a₁ b₁ : Bool,
      g (false, false) v (if a₁ then 1 else 0, if b₁ then 1 else 0) = 0) :
    (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ i q,
      restriction N (p59MgCorr (fun p => (S_prev p).1.graph) g p i x q) = (S_prev p).1.graph i x q) ∧
    (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ i q,
      residue (N + 1) (p59MgCorr (fun p => (S_prev p).1.graph) g p i x q) = ft2FlatScalar i x q) ∧
    (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ a₁ b₁ : Bool,
      p59MgCorr (fun p => (S_prev p).1.graph) g p (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
        algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) := by
  have hf'_rest : ∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ i q,
      restriction N (p59MgCorr (fun p => (S_prev p).1.graph) g p i x q) = (S_prev p).1.graph i x q :=
    fun _ _ _ _ i q => hLiftCorr.2.2.1 _ _ i q
  refine ⟨hf'_rest, fun p hp x hx i q => ?_, fun p hp x hx a₁ b₁ => ?_⟩
  · rw [← p59_mg_residue_restriction N, hf'_rest p hp x hx i q]
    exact hGraphFlat p hp x (ball_subset_ball hr_pt_0_le hx) i q
  · have hlift := hLiftCorr.2.2.2.2.1 (fun l => (S_prev p).1.graph l x) (fun σ => g σ (p, x))
      (hg_zero (p, x) ⟨hp, hx⟩) a₁ b₁
    dsimp only [p59MgCorr]
    rw [hlift, hGraph4 p hp x (ball_subset_ball hr_pt_0_le hx) a₁ b₁, p59_mg_jetCoeffLift_algebraMap]

private theorem p59_mg_holLogs_of_contact
    [P59MGCtx]
    {k N : ℕ} {P : GenerationPresentation} {V : Set (GenerationParam k)} {δ_c r_c : ℝ}
    {S_next : GenerationParam k → GenerationStage (N + 1)}
    (hNext : IsFamilyUniformContactData P V δ_c r_c S_next) :
    ∀ p ∈ V, ∀ i j, P.independent i j → ∀ m < N + 1, ∀ y ∈ (S_next p).overlap j i,
      AnalyticAt ℂ ((S_next p).logCoeff i j (m + 1)) y := by
  intro p hp i j _ m _ y hy
  obtain ⟨hzero, hdown, _⟩ := hIdCalc 5 k5NormalIdx ((S_next p).overlap j i)
    ((hNext.2.2.2.1 p hp).2.1 j i).1
  exact (hzero _).1 (hdown 0 _ (hdown 1 _ (hdown 2 _ (hNext.2.2.2.2.2.1 p hp i j (m + 1))))) y hy

private theorem p59_mg_build_fprime
    [P59MGCtx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V : Set (GenerationParam k)} {δ R rPt rDir η δ_c r_c R_hi r_dir r_pt_0 : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {S_next : GenerationParam k → GenerationStage (N + 1)}
    (hP : IsP59RepairPresentation P)
    (hPrev : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev)
    (hNext : IsFamilyUniformContactData P V δ_c r_c S_next)
    (hδc_le : δ_c ≤ δ) (hrc_le : r_c ≤ R)
    (hR_hi1 : 1 < R_hi) (hR_hi_lt_dir : R_hi < rDir) (hR_hi_lt_rc : R_hi < r_c)
    (hr_dir1 : 1 < r_dir) (hr_dir_lt_hi : r_dir < R_hi)
    (hr_pt_0_pos : 0 < r_pt_0) (hr_pt_0_le : r_pt_0 ≤ rPt) (hr_pt_0_bd : (1 + R_hi) * r_pt_0 < δ_c)
    (hLogs : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (S_next p).overlap j i, ∀ t ≤ N,
      (S_next p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z) :
    ∃ f' : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra (N + 1),
      (∀ p ∈ V, ∀ i j z, z ∈ (S_next p).overlap i j →
        stagePointJetBody (N + 1) ((S_next p).point i j z) = k5Transition i j z) ∧
      (∀ p ∈ V, ∀ i j, P.independent i j → ∀ m < N + 1, ∀ y ∈ (S_next p).overlap j i,
        AnalyticAt ℂ ((S_next p).logCoeff i j (m + 1)) y) ∧
      (∀ i, ∀ l ≤ N + 1, DifferentiableOn ℂ
        (fun v : GenerationParam k × MPt × K5Dir => jetCoeff (N + 1) (f' v.1 i v.2.1 v.2.2) l)
        (V ×ˢ (ball (0 : MPt) r_pt_0 ×ˢ ball (0 : K5Dir) r_dir))) ∧
      (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ i q, restriction N (f' p i x q) = (S_prev p).1.graph i x q) ∧
      (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ i q, residue (N + 1) (f' p i x q) = ft2FlatScalar i x q) ∧
      (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0, ∀ a₁ b₁ : Bool,
        f' p (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0] =
          algebraMap ℂ _ (ft2FlatScalar (false, false) x ![if a₁ then 1 else 0, if b₁ then 1 else 0])) ∧
      (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
        IsNormalizedFiniteScalarFamilyOn (S_next p) (fun i => f' p i x) x r_dir) ∧
      (∀ p ∈ V, ∀ x ∈ ball (0 : MPt) r_pt_0,
        HasFiniteScalarGraphAction (S_next p) (fun i => f' p i x) r_dir) := by
  obtain ⟨hNext_flat, hKeep, hNorm_prev, hTrial_all⟩ :=
    p59_mg_trial_cocycle hP hPrev hNext hδc_le hrc_le hR_hi1 hR_hi_lt_dir hR_hi_lt_rc
      hr_pt_0_pos hr_pt_0_le hr_pt_0_bd hLogs
  have hV_open : IsOpen V := hPrev.1
  have hGraphFlat := hPrev.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGraph4 := hPrev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGraphDiff_prev := hPrev.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨g, hg_fam0, hg_eq, hg_zero⟩ :=
    p59_mg_solve_primitive (f := fun p => (S_prev p).1.graph)
      hV_open hr_pt_0_pos hr_pt_0_le hR_hi1 hR_hi_lt_dir hr_dir1 hr_dir_lt_hi
      hGraphDiff_prev (fun p hp => (hNext.2.2.1 p hp).2)
      hNext_flat hNext.2.2.2.2.2.2.2.2 hKeep (fun p hp x hx => (hTrial_all p hp x hx).2)
  have hholLogs := p59_mg_holLogs_of_contact hNext
  obtain ⟨hf'_norm, hf'_laws⟩ := p59_mg_fprime_norm_laws hP hR_hi1 hr_dir1 hr_dir_lt_hi
    hNext.2.2.2.1 hNext.2.2.2.2.1 hNext_flat hholLogs hNorm_prev
    (fun p hp x hx => (hTrial_all p hp x hx).1) hg_fam0 hg_eq hg_zero
  obtain ⟨hf'_rest, hf'_flat, hf'_4⟩ :=
    p59_mg_fprime_rest_flat4 hr_pt_0_le hGraphFlat hGraph4 hg_zero
  have hf'_diff : ∀ i, ∀ l ≤ N + 1, DifferentiableOn ℂ
      (fun v : GenerationParam k × MPt × K5Dir =>
        jetCoeff (N + 1) (p59MgCorr (fun p => (S_prev p).1.graph) g v.1 i v.2.1 v.2.2) l)
      (V ×ˢ (ball (0 : MPt) r_pt_0 ×ˢ ball (0 : K5Dir) r_dir)) :=
    p59_mg_fprime_diff (S_prev_graph := fun p => (S_prev p).1.graph)
      hr_pt_0_le (zero_lt_one.trans hr_dir1) (hr_dir_lt_hi.trans hR_hi_lt_dir).le
      hGraphDiff_prev hg_fam0
  exact ⟨p59MgCorr (fun p => (S_prev p).1.graph) g,
    hNext_flat, hholLogs, hf'_diff, hf'_rest, hf'_flat, hf'_4, hf'_norm, hf'_laws⟩

private theorem p59_family_moser_graph
    [P59MGCtx]
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η δ_c r_c : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {S_next : GenerationParam k → GenerationStage (N + 1)}
    (hP : IsP59RepairPresentation P)
    (hV' : IsOpen V') (hVc : IsCompact (closure V')) (hV'sub : closure V' ⊆ V)
    (hPrev : IsFamilyUniformStageData P a V δ R rPt rDir η S_prev)
    (hNext : IsFamilyUniformContactData P V δ_c r_c S_next)
    (hδc_le : δ_c ≤ δ) (hrc_le : r_c ≤ R)
    (hLogs : ∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (S_next p).overlap j i, ∀ t ≤ N,
      (S_next p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z) :
    ∃ (δ' r' : ℝ)
      (g_fin : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra (N + 1))
      (r_pt r_dir ρ₀ : ℝ),
      0 < δ' ∧ δ' ≤ δ_c ∧ 1 < r' ∧ r' ≤ r_c ∧ r_pt ≤ rPt ∧ r_dir = r' ∧
      let S' : GenerationParam k → GenerationStage (N + 1) := fun p =>
        { S_next p with
          chart := fun _ => k5Tube δ' r'
          overlap := supplementTubeOverlap δ' r'
          graph := g_fin p }
      IsFamilyUniformGraphData P V' δ' r' r_pt r_dir ρ₀ S' ∧
      ∀ p ∈ V', ∀ x ∈ Metric.ball (0 : MPt) r_pt, ∀ i : K5Chart, ∀ q ∈ Metric.ball (0 : K5Dir) r_dir,
        restriction N (g_fin p i x q) = (S_prev p).1.graph i x q := by
  have hV_open : IsOpen V := hPrev.1
  have hrPt_pos : 0 < rPt := hPrev.2.2.2.2.2.1
  have hrDir1 : 1 < rDir := hPrev.2.2.2.2.2.2.1
  have hδc_pos : 0 < δ_c := hNext.1
  have hrc1 : 1 < r_c := hNext.2.1
  have hV'V : V' ⊆ V := subset_closure.trans hV'sub
  let R_max : ℝ := min rDir r_c
  have hR_max : 1 < R_max := lt_min hrDir1 hrc1
  let R_hi : ℝ := (1 + R_max) / 2
  have hR_hi1 : 1 < R_hi := by dsimp [R_hi]; linarith
  have hR_hi_lt_max : R_hi < R_max := by dsimp [R_hi]; linarith
  have hR_hi_lt_dir : R_hi < rDir := hR_hi_lt_max.trans_le (min_le_left _ _)
  have hR_hi_lt_rc : R_hi < r_c := hR_hi_lt_max.trans_le (min_le_right _ _)
  let r_dir : ℝ := (1 + R_hi) / 2
  have hr_dir1 : 1 < r_dir := by dsimp [r_dir]; linarith
  have hr_dir_lt_hi : r_dir < R_hi := by dsimp [r_dir]; linarith
  have hr_dir_le_rc : r_dir ≤ r_c := (hr_dir_lt_hi.trans hR_hi_lt_rc).le
  let r_pt_0 : ℝ := min rPt (δ_c / (2 * (1 + R_hi)))
  have hr_pt_0_pos : 0 < r_pt_0 := lt_min hrPt_pos (by positivity)
  have hr_pt_0_le : r_pt_0 ≤ rPt := min_le_left _ _
  have hr_pt_0_bd : (1 + R_hi) * r_pt_0 < δ_c := by
    have hle : r_pt_0 ≤ δ_c / (2 * (1 + R_hi)) := min_le_right _ _
    have hpos : 0 < 1 + R_hi := by linarith
    have h1 : (1 + R_hi) * r_pt_0 ≤ δ_c / 2 := by
      calc (1 + R_hi) * r_pt_0 ≤ (1 + R_hi) * (δ_c / (2 * (1 + R_hi))) :=
            mul_le_mul_of_nonneg_left hle hpos.le
        _ = δ_c / 2 := by field_simp [hpos.ne']
    linarith
  let r_pt : ℝ := r_pt_0 / 2
  have hr_pt_pos : 0 < r_pt := by dsimp [r_pt]; linarith
  have hr_pt_lt_0 : r_pt < r_pt_0 := by dsimp [r_pt]; linarith
  have hr_pt_le : r_pt ≤ rPt := hr_pt_lt_0.le.trans hr_pt_0_le
  obtain ⟨f', hNext_flat, hholLogs, hf'_diff, hf'_rest, hf'_flat, hf'_four_flat, hf'_norm, hf'_allLaws⟩ :=
    p59_mg_build_fprime hP hPrev hNext hδc_le hrc_le hR_hi1 hR_hi_lt_dir hR_hi_lt_rc
      hr_dir1 hr_dir_lt_hi hr_pt_0_pos hr_pt_0_le hr_pt_0_bd hLogs
  rcases hNext with ⟨_, _, hNext_dom, hNext_fin, hNext_ind, hNext_cg, hNext_flatPt, hNext_logDiff, hNext_ptDiff⟩
  have heik_f' := p59_mg_eikonal_uniform hP hV_open hV' hVc hV'sub hr_pt_pos hr_pt_lt_0 hr_dir1
    hNext_fin hNext_ind hNext_flat hholLogs hf'_diff hf'_flat hf'_norm hf'_allLaws
  exact p59_mg_cutoff_stage hV'V hδc_pos hr_dir1 hr_dir_le_rc hr_pt_pos hr_pt_lt_0 hr_pt_le
    hNext_dom hNext_fin hNext_ind hNext_cg hNext_flatPt hNext_logDiff hNext_ptDiff
    hf'_diff hf'_rest hf'_flat hf'_four_flat hf'_norm hf'_allLaws heik_f'

@[expose] public section

theorem S_5_9_family_moser_graph_v1_v1
    (h_holo : T_5_9_family_holo_tools_v1)
    (h_coc : T_5_flat_charts_cocycle)
    (h_con : T_5_flat_charts_contact)
    (h_jetc : T_5_ft14_step_jet_calculus_v1)
    (h_idcalc : T_5_ideal_calculus)
    (h_jbasic : T_5_jet_coeff_basic)
    (h_jlift : T_5_jet_lift)
    (h_nullsky : T_5_moser_generated_stage_null_sky_v1)
    (h_liftcorr : T_5_moser_lifted_correction_v1)
    (h_alllaws : T_5_moser_normalized_trial_all_graph_laws_v1)
    (h_scalfam : T_5_moser_scalar_family_v1)
    (h_ptrest : T_5_moser_trial_point_restriction_v1)
    (h_tricech : T_5_moser_trial_scalar_cech_v1)
    (h_triscal : T_5_moser_trial_scalar_v1)
    (h_normprim : T_5_normalized_scalar_graph_primitive)
    (h_amp : T_6_amp_coeff_spatial_deriv)
    (h_jtrunc : T_6_jet_coeff_trunc_formula)
    (h_compin : T_6_jet_multivariate_comp_inner)
    (h_complift : T_6_jet_multivariate_comp_lift)
    (h_compvec : T_6_jet_multivariate_comp_vec)
    (h_trunclift : T_6_jet_trunc_lift)
    (h_truncres : T_6_jet_trunc_residue)
    (h_osg : T_holo_osgood) :
    T_5_9_family_moser_graph_v1 := by
  have : P59MGCtx := ⟨h_holo, h_coc, h_con, h_jetc, h_idcalc, h_jbasic, h_jlift, h_nullsky, h_liftcorr, h_alllaws, h_scalfam, h_ptrest, h_tricech, h_triscal, h_normprim, h_amp, h_jtrunc, h_compin, h_complift, h_compvec, h_trunclift, h_truncres, h_osg⟩
  intro k N P a V V' δ R rPt rDir η δ_c r_c S_prev S_next hP hV' hVc hV'sub
    hPrev hNext hδc_le hrc_le hLogs
  exact p59_family_moser_graph hP hV' hVc hV'sub hPrev hNext hδc_le hrc_le hLogs

end

end ProjectiveTwistorEinsteinGerms.Cards

end
