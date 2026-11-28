module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stored_tuple_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_stage_prefix_determination_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_formal_metric_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_moser_graph_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normalizer_ray_optics_prefix_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_normal_ideal_jet_calculus_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ideal_calculus
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_coeff_records_determine_formal_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Formal.OriginalCoefficientAlgebra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualTaylorGerm
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Proof of Proposition 5.9 Block I-D Core Card D4 (`T_5_9_stored_tuple_prefix_determination_v1`)

Thin assembly combining:
- `D3` (`T_5_9_stage_prefix_determination_v1`) for `StageTransverseJetEqV2 N d`,
- `T_6_3_launch_joint_finite_metric_from_storage` for joint analyticity of `L₁.metric, L₂.metric` at `(0, 0)`,
- `FormalOriginalCoefficientAlgebra` + `T_a_4_coeff_records_determine_formal_metric` + `ActualTaylorGerm`
  to prove `∀ᶠ x in 𝓝 (0 : Point), L_k.metric 0 x = FixedTangent.metric` from `IsFiniteGenerationMetric`,
- `D4a` (`T_5_9_formal_metric_prefix_v1`) for `SpatialJetEqAtMarkV2` of `L₁.metric, L₂.metric`,
- `D4b` (`T_5_9_normalizer_moser_graph_prefix_v1`) and `D4c` (`T_5_9_normalizer_ray_optics_prefix_v1`)
  for all 15 `StoredRayComponent` families of `Y₁, Y₂`, and
- open-slice transfer through `F₁.jointCore N s ∩ F₂.jointCore N s` to `F₁.X N 0` and `F₂.X N 0`.

Zero Cartan `W` or nonlinear Einstein solver dependencies.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor PlaneWaves CoordinateFields Amplitude Metric Set Filter FiniteCurvature
open FormalNormalMetric FormalMetricCurvature FormalOrderedCovariantJets FormalParallelRicci
open FormalOriginalCompletedCurvature FormalOriginalCoefficientAlgebra
open scoped Topology BigOperators Matrix

/-! ## Section 1: Flat `ε = 0` metric germ from `IsFiniteGenerationMetric` -/

private theorem d4_residue_eq_jetCoeff_zero (N : ℕ) (a : JetAlgebra N) :
    residue N a = jetCoeff N a 0 := by
  conv_lhs => rw [← coefficientPolynomial_represents N a]
  rw [residue_mk, ← Polynomial.coeff_zero_eq_eval_zero]; rfl

private theorem d4_residue_jetTrunc (hTrunc : T_6_jet_coeff_trunc_formula)
    (N : ℕ) (f : ℂ → ℂ) : residue N (jetTrunc N f) = f 0 := by
  rw [d4_residue_eq_jetCoeff_zero, hTrunc N f 0]
  simp [ampTaylorCoeff]

private abbrev d4Eta : FormalNormalMetric.Metric ℂ := Matrix.of (eta (R := ℂ))

private theorem d4_eta_isMarkedMetric : IsMarkedMetric d4Eta := by
  refine ⟨eta_symmetric, ?_⟩
  funext i j
  simp [d4Eta, RingHom.mapMatrix_apply, eta]

private theorem d4_eta_christoffelLower_zero (i j k : Index) :
    christoffelLower d4Eta i j k = 0 := by
  simp [christoffelLower, d4Eta, eta, MvPowerSeries.pderiv_C]

private theorem d4_eta_christoffel_zero (i j k : Index) :
    christoffel d4Eta i j k = 0 := by
  simp [christoffel, d4_eta_christoffelLower_zero]

private theorem d4_eta_geodesicNormal : GeodesicNormal d4Eta := by
  intro i
  change quadraticContract (christoffel d4Eta i) = 0
  have h0 : christoffel d4Eta i = fun _ _ => 0 := by
    funext j k; exact d4_eta_christoffel_zero i j k
  rw [h0]
  simp [quadraticContract]

private theorem d4_eta_curvature_zero (a b c e : Index) :
    FormalMetricCurvature.curvature d4Eta a b c e = 0 := by
  simp [FormalMetricCurvature.curvature, d4_eta_christoffel_zero]

private theorem d4_eta_ricci_zero (b c : Index) :
    ricci d4Eta b c = MvPowerSeries.C (0 : ℂ) * d4Eta b c := by
  simp [ricci, d4_eta_curvature_zero]

private theorem d4_eta_curvatureJet_zero (r : ℕ) (v : FormalOrderedTensorSlots.Slots r → Index) :
    curvatureJet d4Eta r v = 0 := by
  induction r with
  | zero =>
    change fullCurvature d4Eta v = 0
    simp [fullCurvature, d4_eta_curvature_zero]
  | succ r ih =>
    simp only [curvatureJet] at ih ⊢
    rw [jet_succ, step_apply]
    simp [ih, d4_eta_christoffel_zero]

private theorem d4_eta_freeRecords :
    FreeRecordsOver d4Eta (0 : ℂ) (fun _ => (0, 0)) := by
  intro r p
  unfold recordOver coefficientMapOver atOrderJetOver originRawOver
  simp only [d4_eta_curvatureJet_zero, map_zero, mul_zero, Finset.sum_const_zero, zero_mul, sub_zero]
  rcases p with ⟨t, k⟩
  match t with
  | 0 => simp [originalAssignment]
  | 1 => simp [originalAssignment]

/-- From `IsFiniteGenerationMetric N Λ a G`, `matrixTaylor` reading of `g`, and joint analyticity
of `g` at `(0, 0)`, the `ε = 0` metric slice agrees with `FixedTangent.metric` near `0`. -/
private theorem d4_metric_zero_eq_flat
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hA4 : T_a_4_coeff_records_determine_formal_metric)
    (N : ℕ) (Λ : ℂ) (a : OriginalInputRep)
    (g : ℂ → MetricField) (G : FormalNormalMetric.Metric (JetAlgebra N))
    (hG : IsFiniteGenerationMetric N Λ a G)
    (hg : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (0, 0))
    (hRead : ∀ i j d, ∃ H : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (g ε) h) ∧
      MvPowerSeries.coeff d (G i j) = jetTrunc N (fun ε => MvPowerSeries.coeff d (H ε i j))) :
    ∀ᶠ x in 𝓝 (0 : Point), g 0 x = FixedTangent.metric := by
  let ΛJ : JetAlgebra N := generationFormalLambda N Λ
  let U : FreeLists (JetAlgebra N) := fun r =>
    ((mixedRecordLinearEquiv (JetAlgebra N) (r + 4) r).symm
        (fun p => recordOver G ΛJ r (0, p)),
      (mixedRecordLinearEquiv (JetAlgebra N) r (r + 4)).symm
        (fun p => recordOver G ΛJ r (1, (p.2, p.1))))
  have hU : FreeRecordsOver G ΛJ U := by
    rintro r ⟨t, k⟩
    match t with
    | 0 => simp [U, originalAssignment, mixedComponent_inverse]
    | 1 => simp [U, originalAssignment, mixedComponent_inverse]
  have hCG : HasCompletedCurvature G U ΛJ := (hA4 (JetAlgebra N) U ΛJ).2 G hG.1 hG.2.1 hG.2.2.1 hU
  have hCeta : HasCompletedCurvature d4Eta (fun _ => (0, 0)) (0 : ℂ) :=
    (hA4 ℂ (fun _ => (0, 0)) 0).2 d4Eta d4_eta_isMarkedMetric d4_eta_geodesicNormal
      d4_eta_ricci_zero d4_eta_freeRecords
  have hres_param : residue N (parameter N) = 0 := residue_parameter N
  have hres_ΛJ : residue N ΛJ = 0 := by
    simp only [ΛJ, generationFormalLambda, map_mul, hres_param, zero_mul]
  have hnat := proposition_4_1_and_A_4_formal_coefficient_algebra_naturality
    (residue N) (AlgHom.id ℂ ℂ) U ΛJ
  have hmapU : mapFreeLists (residue N) U = fun _ => (0, 0) := by
    funext r
    apply Prod.ext
    · apply Spinor.mixedComponent_ext (R := ℂ); intro i j
      have h1 := hnat.1.2.2.1 (.inr ⟨r, (0, (i, j))⟩)
      have h2 : originalAssignment U ΛJ (.inr ⟨r, (0, (i, j))⟩) =
          parameter N * algebraMap ℂ _
            (originalAssignment (fun d => (generationPlus a d, generationMinus a d)) Λ (.inr ⟨r, (0, (i, j))⟩)) := by
        rw [← hU r (0, (i, j)), hG.2.2.2 r (0, (i, j))]
      rw [h2, map_mul, hres_param, zero_mul] at h1
      simp only [originalAssignment, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1
      rw [map_zero]; exact h1.symm
    · apply Spinor.mixedComponent_ext (R := ℂ); intro i j
      have h1 := hnat.1.2.2.1 (.inr ⟨r, (1, (j, i))⟩)
      have h2 : originalAssignment U ΛJ (.inr ⟨r, (1, (j, i))⟩) =
          parameter N * algebraMap ℂ _
            (originalAssignment (fun d => (generationPlus a d, generationMinus a d)) Λ (.inr ⟨r, (1, (j, i))⟩)) := by
        rw [← hU r (1, (j, i)), hG.2.2.2 r (1, (j, i))]
      rw [h2, map_mul, hres_param, zero_mul] at h1
      have h10 : ((1 : Fin 2) != 0) = true := by decide
      simp only [originalAssignment, h10, ↓reduceIte] at h1
      rw [map_zero]; exact h1.symm
  have hmapG : FormalMetricNaturality.mapMetric (residue N) G = d4Eta := by
    refine (hnat.2.2.1.2.2 G hG.1 hG.2.1 hCG).2.2.2 d4Eta
      d4_eta_isMarkedMetric d4_eta_geodesicNormal ?_
    rw [hmapU, hres_ΛJ]
    exact hCeta
  have hg0_an : ∀ i j, AnalyticAt ℂ (fun x : Point => g 0 x i j) 0 := fun i j =>
    (hg i j).comp (analyticAt_const.prod analyticAt_id)
  have htay_eq : ActualMarkedMetricTaylor.matrixTaylor (g 0) hg0_an =
      ActualMarkedMetricTaylor.matrixTaylor (fun _ : Point => FixedTangent.metric)
        (fun _ _ => analyticAt_const) := by
    rw [ActualMarkedMetricTaylor.matrixTaylor_constant]
    funext i j
    apply MvPowerSeries.ext; intro d
    obtain ⟨H, hHev, hHeq⟩ := hRead i j d
    obtain ⟨h0, hH0⟩ := hHev.self_of_nhds
    have h1 := congrArg (residue N) hHeq
    rw [d4_residue_jetTrunc hTrunc, hH0] at h1
    have h2 : residue N (MvPowerSeries.coeff d (G i j)) =
        MvPowerSeries.coeff d (FormalMetricNaturality.mapMetric (residue N) G i j) := by
      simp [FormalMetricNaturality.mapMetric_apply, FormalMetricNaturality.mapSeries]
    rw [h2, hmapG] at h1
    have h3 : ActualMarkedMetricTaylor.matrixTaylor (g 0) hg0_an i j =
        ActualMarkedMetricTaylor.matrixTaylor (g 0) h0 i j :=
      ActualSpinTaylor.taylor_germ_eq _ _ (hg0_an i j) (h0 i j) Filter.EventuallyEq.rfl
    rw [h3, ← h1]
    rfl
  exact ActualTaylorGerm.matrix_eventuallyEq (g 0) (fun _ => FixedTangent.metric)
    hg0_an (fun _ _ => analyticAt_const) htay_eq

/-! ## Section 2: Open-slice & compact-sky tube transfer helpers -/

private theorem d4_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_norm.comp (continuous_apply (0 : Fin 5))) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_apply (1 : Fin 5))) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply (3 : Fin 5))) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))))

private theorem d4_k5Tube_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hz =>
  ⟨lt_of_lt_of_le hz.1 hδ, lt_of_lt_of_le hz.2.1 hδ, lt_of_lt_of_le hz.2.2.1 hδ,
   lt_of_lt_of_le hz.2.2.2.1 hR, lt_of_lt_of_le hz.2.2.2.2 hR⟩

/-- Any open neighborhood `W` of the compact model sky `{z | CompactModelSky z}` contains
a uniform tube `k5Tube δ' R'` with `0 < δ' ≤ δ` and `1 < R' ≤ R`. -/
private theorem d4_exists_tube_sub_open_of_compactModelSky
    {W : Set P9Pt} (hW : IsOpen W) (hSky : {z | CompactModelSky z} ⊆ W)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R) :
    ∃ δ' R' : ℝ, 0 < δ' ∧ 1 < R' ∧ δ' ≤ δ ∧ R' ≤ R ∧ k5Tube δ' R' ⊆ W := by
  let K : Set P9Pt := {z | CompactModelSky z}
  have hK_closed : IsClosed K := by
    have heq : K = {z : P9Pt | z 0 = 0} ∩ ({z : P9Pt | z 1 = 0} ∩ ({z : P9Pt | z 3 = 0} ∩
        ({z : P9Pt | ‖z 2‖ ≤ 1} ∩ {z : P9Pt | ‖z 4‖ ≤ 1}))) := by
      ext z; simp [K, CompactModelSky, k5Sky, and_assoc]
    rw [heq]
    exact (isClosed_eq (continuous_apply (0 : Fin 5)) continuous_const).inter
      ((isClosed_eq (continuous_apply (1 : Fin 5)) continuous_const).inter
        ((isClosed_eq (continuous_apply (3 : Fin 5)) continuous_const).inter
          ((isClosed_le (continuous_norm.comp (continuous_apply (2 : Fin 5))) continuous_const).inter
            (isClosed_le (continuous_norm.comp (continuous_apply (4 : Fin 5))) continuous_const))))
  have hK_comp : IsCompact K := by
    refine (isCompact_closedBall (0 : P9Pt) 1).of_isClosed_subset hK_closed fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; fin_cases k
    · simp [hz.1.1]
    · simp [hz.1.2.1]
    · exact hz.2.1
    · simp [hz.1.2.2]
    · exact hz.2.2
  have hloc : ∀ z ∈ K, ∃ ρ > (0 : ℝ), ball z ρ ⊆ W := fun z hz =>
    Metric.isOpen_iff.mp hW z (hSky hz)
  classical
  choose ρ hρ hρ_sub using hloc
  obtain ⟨t, -, ht⟩ := hK_comp.elim_nhds_subcover
    (fun z => if hz : z ∈ K then ball z (ρ z hz / 2) else ∅)
    (fun z hz => by simp only [hz, ↓reduceDIte]; exact Metric.ball_mem_nhds z (half_pos (hρ z hz)))
  have htE : t.Nonempty := by
    by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; subst he
    have h0K : (0 : P9Pt) ∈ K := ⟨⟨rfl, rfl, rfl⟩, by simp, by simp⟩
    have := ht h0K; simp at this
  let η : ℝ := t.inf' htE (fun z => if hz : z ∈ K then ρ z hz / 2 else 1)
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr fun z _ => by
    by_cases hz : z ∈ K
    · simp only [hz, ↓reduceDIte]; exact half_pos (hρ z hz)
    · simp only [hz, ↓reduceDIte]; exact zero_lt_one
  let δ' : ℝ := min δ η
  let R' : ℝ := min R (1 + η)
  refine ⟨δ', R', lt_min hδ hη, lt_min hR (by linarith), min_le_left _ _, min_le_left _ _, fun w hw => ?_⟩
  let clip : ℂ → ℂ := fun c => if ‖c‖ ≤ 1 then c else ((‖c‖ : ℂ)⁻¹ * c)
  have hclip : ∀ c : ℂ, ‖c‖ < 1 + η → ‖clip c‖ ≤ 1 ∧ ‖c - clip c‖ < η := by
    intro c hc
    by_cases h1 : ‖c‖ ≤ 1
    · refine ⟨?_, ?_⟩ <;> simp [clip, h1, hη]
    · push Not at h1
      have hpos : 0 < ‖c‖ := lt_trans zero_lt_one h1
      simp only [clip, not_le.mpr h1, ↓reduceIte]
      have hnc : ‖(‖c‖ : ℂ)⁻¹ * c‖ = 1 := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
      have hdiff : c - (‖c‖ : ℂ)⁻¹ * c = ((1 - ‖c‖⁻¹ : ℝ) : ℂ) * c := by
        push_cast; ring
      have hnd : ‖c - (‖c‖ : ℂ)⁻¹ * c‖ = ‖c‖ - 1 := by
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
          have : ‖c‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1; linarith)]
        have hne : ‖c‖ ≠ 0 := ne_of_gt hpos
        field_simp
      exact ⟨le_of_eq hnc, by rw [hnd]; linarith⟩
  let w' : P9Pt := ![0, 0, clip (w 2), 0, clip (w 4)]
  have hw2 : ‖w 2‖ < 1 + η := lt_of_lt_of_le hw.2.2.2.1 (min_le_right _ _)
  have hw4 : ‖w 4‖ < 1 + η := lt_of_lt_of_le hw.2.2.2.2 (min_le_right _ _)
  have hw'K : w' ∈ K := ⟨⟨rfl, rfl, rfl⟩, (hclip (w 2) hw2).1, (hclip (w 4) hw4).1⟩
  have hdist_ww' : dist w w' < η := by
    rw [dist_eq_norm, pi_norm_lt_iff hη]
    intro k; fin_cases k
    · simpa [w'] using lt_of_lt_of_le hw.1 (min_le_right _ _)
    · simpa [w'] using lt_of_lt_of_le hw.2.1 (min_le_right _ _)
    · simpa [w'] using (hclip (w 2) hw2).2
    · simpa [w'] using lt_of_lt_of_le hw.2.2.1 (min_le_right _ _)
    · simpa [w'] using (hclip (w 4) hw4).2
  obtain ⟨z0, hz0t, hz0m⟩ := Set.mem_iUnion₂.mp (ht hw'K)
  by_cases hz0K : z0 ∈ K
  · simp only [hz0K, ↓reduceDIte] at hz0m
    have hle : η ≤ ρ z0 hz0K / 2 := by
      simpa only [hz0K, ↓reduceDIte] using
        Finset.inf'_le (f := fun z => if hz : z ∈ K then ρ z hz / 2 else 1) hz0t
    have hdwz : dist w z0 < ρ z0 hz0K := by
      calc dist w z0 ≤ dist w w' + dist w' z0 := dist_triangle w w' z0
        _ < η + ρ z0 hz0K / 2 := add_lt_add hdist_ww' (Metric.mem_ball.mp hz0m)
        _ ≤ ρ z0 hz0K / 2 + ρ z0 hz0K / 2 := by linarith
        _ = ρ z0 hz0K := add_halves _
    exact hρ_sub z0 hz0K (Metric.mem_ball.mpr hdwz)
  · simp only [hz0K, ↓reduceDIte] at hz0m
    exact False.elim hz0m

private theorem d4_transfer_contact_tube
    (hId : T_5_ideal_calculus)
    {N d : ℕ} {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {W : Set P9Pt} (hW : IsOpen W) (hSky : {z | CompactModelSky z} ⊆ W)
    {f₁ f₂ g₁ g₂ : P9Pt → JetAlgebra N}
    (hf : ContactNormalJetEq N d (k5Tube δ R) f₁ f₂)
    (heq : ∀ z ∈ W, g₁ z = f₁ z ∧ g₂ z = f₂ z) :
    ∃ δ' R' : ℝ, 0 < δ' ∧ 1 < R' ∧ ContactNormalJetEq N d (k5Tube δ' R') g₁ g₂ := by
  obtain ⟨δ', R', hδ', h1R', hδle, hRle, hSubW⟩ :=
    d4_exists_tube_sub_open_of_compactModelSky hW hSky hδ hR
  refine ⟨δ', R', hδ', h1R', fun l hl => ?_⟩
  have hres := (hId 5 k5NormalIdx (k5Tube δ R) (d4_isOpen_k5Tube δ R)).2.2.2.2.2.2.2.2.2.2.1
    (d + 1) _ (k5Tube δ' R') (d4_isOpen_k5Tube δ' R') (d4_k5Tube_mono hδle hRle) (hf l hl)
  exact (hId 5 k5NormalIdx (k5Tube δ' R') (d4_isOpen_k5Tube δ' R')).2.2.2.2.2.2.2.2.2.1
    (d + 1) _ _ hres fun z hz => by
      have hzW := heq z (hSubW hz)
      rw [hzW.1, hzW.2]

private theorem d4_transfer_contact_overlap
    (hId : T_5_ideal_calculus)
    {N d : ℕ} {i j : K5Chart} {U W : Set P9Pt}
    (hU : IsOpen U) (hSkyU : {z | CompactModelSkyOverlap i j z} ⊆ U)
    (hW : IsOpen W) (hSkyW : {z | CompactModelSkyOverlap i j z} ⊆ W)
    {f₁ f₂ g₁ g₂ : P9Pt → JetAlgebra N}
    (hf : ContactNormalJetEq N d U f₁ f₂)
    (heq : ∀ z ∈ W, g₁ z = f₁ z ∧ g₂ z = f₂ z) :
    ∃ U' : Set P9Pt, IsOpen U' ∧ {z | CompactModelSkyOverlap i j z} ⊆ U' ∧
      ContactNormalJetEq N d U' g₁ g₂ := by
  refine ⟨U ∩ W, hU.inter hW, fun z hz => ⟨hSkyU hz, hSkyW hz⟩, fun l hl => ?_⟩
  have hres := (hId 5 k5NormalIdx U hU).2.2.2.2.2.2.2.2.2.2.1
    (d + 1) _ (U ∩ W) (hU.inter hW) Set.inter_subset_left (hf l hl)
  exact (hId 5 k5NormalIdx (U ∩ W) (hU.inter hW)).2.2.2.2.2.2.2.2.2.1
    (d + 1) _ _ hres fun z hz => by
      have hzW := heq z hz.2
      rw [hzW.1, hzW.2]

private theorem d4_transfer_spatial_jet
    {N d : ℕ} {f₁ f₂ g₁ g₂ : MPt → JetAlgebra N}
    (hf : SpatialJetEqAtMarkV2 N d f₁ f₂)
    (heq₁ : g₁ =ᶠ[𝓝 (0 : MPt)] f₁) (heq₂ : g₂ =ᶠ[𝓝 (0 : MPt)] f₂) :
    SpatialJetEqAtMarkV2 N d g₁ g₂ := by
  refine ⟨fun l hl => ⟨(hf.1 l hl).1.congr (heq₁.mono fun x hx => by dsimp only; rw [hx]),
      (hf.1 l hl).2.congr (heq₂.mono fun x hx => by dsimp only; rw [hx])⟩, fun l hl m hm => ?_⟩
  have e1 : (fun x => jetCoeff N (g₁ x) l) =ᶠ[𝓝 (0 : MPt)] (fun x => jetCoeff N (f₁ x) l) :=
    heq₁.mono fun x hx => by dsimp only; rw [hx]
  have e2 : (fun x => jetCoeff N (g₂ x) l) =ᶠ[𝓝 (0 : MPt)] (fun x => jetCoeff N (f₂ x) l) :=
    heq₂.mono fun x hx => by dsimp only; rw [hx]
  rw [(e1.iteratedFDeriv ℂ m).eq_of_nhds, (e2.iteratedFDeriv ℂ m).eq_of_nhds]
  exact hf.2 l hl m hm

/-! ## Section 3: Final Assembly (`S_5_9_stored_tuple_prefix_determination_v1_v1`) -/

theorem S_5_9_stored_tuple_prefix_determination_v1_v1
    (hD3 : T_5_9_stage_prefix_determination_v1)
    (hD4a : T_5_9_formal_metric_prefix_v1)
    (hD4b : T_5_9_normalizer_moser_graph_prefix_v1)
    (hD4c : T_5_9_normalizer_ray_optics_prefix_v1)
    (hCalc : T_5_9_normal_ideal_jet_calculus_v1)
    (hId : T_5_ideal_calculus)
    (hTrunc : T_6_jet_coeff_trunc_formula)
    (hA4 : T_a_4_coeff_records_determine_formal_metric)
    (hJoint : T_6_3_launch_joint_finite_metric_from_storage) :
    T_5_9_stored_tuple_prefix_determination_v1 := by
  intro P hP N d
  obtain ⟨D_ro, hRO⟩ := hD4c N d
  let d' : ℕ := max d D_ro
  obtain ⟨D_mg, hMG⟩ := hD4b N d'
  let D_met : ℕ := max D_mg D_ro
  obtain ⟨R_st, hSt⟩ := hD3 P hP N d
  refine ⟨max R_st D_met, fun Λ a₁ a₂ ha₁ ha₂ hAgree E₁ E₂ hE₁ hE₂ F₁ F₂ hF₁ hF₂ => ?_⟩
  have hStage : StageTransverseJetEqV2 N d (E₁.stage N 0) (E₂.stage N 0) :=
    hSt Λ a₁ a₂ ha₁ ha₂ (fun r hr => hAgree r (le_trans hr (le_max_left _ _))) E₁ E₂ hE₁ hE₂
  refine ⟨hStage, ?_⟩
  -- Unpack `IsFullFiniteSourceNormalizationV2` at `(N, p = 0)`
  have hp1 : (0 : GenerationParam 0) ∈ F₁.nearby := hF₁.1.2.1 rfl
  have hp2 : (0 : GenerationParam 0) ∈ F₂.nearby := hF₂.1.2.1 rfl
  obtain ⟨hDom₁, hFM₁, L₁, A₁, norm₁, Y₁, _, _, _, hTrans₁, _, _, hCen₁, hAn₁, hEv₁, hRead₁, hX₁⟩ :=
    hF₁.2.2 N 0 hp1
  obtain ⟨hDom₂, hFM₂, L₂, A₂, norm₂, Y₂, _, _, _, hTrans₂, _, _, hCen₂, hAn₂, hEv₂, hRead₂, hX₂⟩ :=
    hF₂.2.2 N 0 hp2
  have hLT₁ : IsLaunchFiniteMetricTransport N P Λ (F₁.domain N 0) L₁ A₁ :=
    ⟨hTrans₁.1, hTrans₁.2.1, hTrans₁.2.2.1⟩
  have hLT₂ : IsLaunchFiniteMetricTransport N P Λ (F₂.domain N 0) L₂ A₂ :=
    ⟨hTrans₂.1, hTrans₂.2.1, hTrans₂.2.2.1⟩
  have hMetAn₁ : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × Point => L₁.metric u.1 u.2 a b) (0, 0) :=
    hJoint P hP.1 Y₁ norm₁ hDom₁ hLT₁ hCen₁ hAn₁
      (hEv₁.mono fun ε h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
  have hMetAn₂ : ∀ a b : Index, AnalyticAt ℂ (fun u : ℂ × Point => L₂.metric u.1 u.2 a b) (0, 0) :=
    hJoint P hP.1 Y₂ norm₂ hDom₂ hLT₂ hCen₂ hAn₂
      (hEv₂.mono fun ε h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩)
  have hMetFlat : ∀ᶠ x in 𝓝 (0 : Point), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric :=
    (d4_metric_zero_eq_flat hTrunc hA4 N Λ a₁ L₁.metric (F₁.formalMetric N 0) hFM₁ hMetAn₁ hRead₁).and
      (d4_metric_zero_eq_flat hTrunc hA4 N Λ a₂ L₂.metric (F₂.formalMetric N 0) hFM₂ hMetAn₂ hRead₂)
  have hFormEq : ∀ i j (e : Index →₀ ℕ), e.degree ≤ D_met →
      MvPowerSeries.coeff e (F₁.formalMetric N 0 i j) = MvPowerSeries.coeff e (F₂.formalMetric N 0 i j) :=
    fun i j e he => hD4a.1 N D_met Λ a₁ a₂ (F₁.formalMetric N 0) (F₂.formalMetric N 0) hFM₁ hFM₂
      (fun r hr => hAgree r (le_trans hr (le_max_right _ _))) i j e (le_trans he (Nat.le_add_right _ 2))
  have hMetJet : ∀ a b : Index, SpatialJetEqAtMarkV2 N D_met
      (fun x => jetTrunc N (fun ε => L₁.metric ε x a b))
      (fun x => jetTrunc N (fun ε => L₂.metric ε x a b)) :=
    hD4a.2 N D_met L₁.metric L₂.metric (F₁.formalMetric N 0) (F₂.formalMetric N 0)
      hMetAn₁ hMetAn₂ hRead₁ hRead₂ hFormEq
  -- Apply D4b at order `(N, d')`
  obtain ⟨⟨δ_m, R_m, hδ_m, h1R_m, hTube_m, hMosF, hMosMul⟩, hMosInv, hContOv,
      ⟨rε_g, rPt_g, R'_g, hrε_g, hrPt_g, h1R'_g, hrPt_g_le, hR'_g_le, hGrId, hGrSp⟩,
      hEvalSp, hDenSp⟩ :=
    hMG P hP.1 Λ (F₁.domain N 0) (F₂.domain N 0) L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂
      (fun a b => ⟨hMetAn₁ a b, hMetAn₂ a b⟩) hMetFlat
      (fun a b => ⟨(hMetJet a b).1, fun l hl m hm => (hMetJet a b).2 l hl m (le_trans hm (le_max_left _ _))⟩)
  -- Apply D4c at order `(N, d)` using the `(N, D_ro)` slices of D4b outputs
  obtain ⟨⟨δ_c, R_c, hδ_c, h1R_c, hCauchyJet⟩, hOvRayJet, hAffJet⟩ :=
    hRO P hP.1 Λ (F₁.domain N 0) (F₂.domain N 0) L₁ L₂ A₁ A₂ norm₁ norm₂ Y₁ Y₂
      hDom₁ hDom₂ hLT₁ hLT₂ hCen₁ hCen₂ hAn₁ hAn₂ hEv₁ hEv₂
      (fun a b => ⟨hMetAn₁ a b, hMetAn₂ a b⟩) hMetFlat
      (fun a b => ⟨(hMetJet a b).1, fun l hl m hm => (hMetJet a b).2 l hl m (le_trans hm (le_max_right _ _))⟩)
      ⟨δ_m, R_m, hδ_m, h1R_m, hTube_m, fun i q l hl =>
        hCalc.2.2.2.2.1 5 k5NormalIdx (k5Tube δ_m R_m) (d4_isOpen_k5Tube δ_m R_m) (n := d' + 1) _
          (Nat.add_le_add_right (le_max_right d D_ro) 1) (hMosF i q l hl)⟩
      (fun i j => by
        obtain ⟨U, hUO, hSkyU, hUNorm, hContJ, _⟩ := hContOv i j
        exact ⟨U, hUO, hSkyU, hUNorm, fun q l hl =>
          hCalc.2.2.2.2.1 5 k5NormalIdx U hUO (n := d' + 1) _
            (Nat.add_le_add_right (le_max_right d D_ro) 1) (hContJ q l hl)⟩)
      ⟨rε_g, rPt_g, R'_g, hrε_g, hrPt_g, h1R'_g, hrPt_g_le, hR'_g_le, fun i l hl => by
        let U₆ : Set (Fin 6 → ℂ) :=
          {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g) ∧ ‖w 4‖ < R'_g ∧ ‖w 5‖ < R'_g}
        have hU6O : IsOpen U₆ := by
          have h1 : IsOpen {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g} := by
            rw [show {w : Fin 6 → ℂ | ∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_g} =
                ⋂ k : Fin 4, {w | ‖w (Fin.castAdd 2 k)‖ < rPt_g} by ext; simp]
            exact isOpen_iInter_of_finite fun k => isOpen_lt (continuous_norm.comp (continuous_apply _)) continuous_const
          exact h1.inter ((isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const).inter
            (isOpen_lt (continuous_norm.comp (continuous_apply 5)) continuous_const))
        exact ⟨hCalc.2.2.2.2.1 6 {0, 1, 2, 3} U₆ hU6O (n := d' + 1) _
            (Nat.add_le_add_right (le_max_right d D_ro) 1) (hGrId i l hl).1,
          fun q' => hCalc.2.2.2.2.1 6 {0, 1, 2, 3} U₆ hU6O (n := d' + 1) _
            (Nat.add_le_add_right (le_max_right d D_ro) 1) ((hGrId i l hl).2.2 q')⟩⟩
      (fun inv q => ⟨(hEvalSp inv q).1, fun l hl m hm => (hEvalSp inv q).2 l hl m (le_trans hm (le_max_right d D_ro))⟩)
      (fun inv => ⟨(hDenSp inv).1, fun l hl m hm => (hDenSp inv).2 l hl m (le_trans hm (le_max_right d D_ro))⟩)
  -- Open joint-core slice at `p = 0`: for every `s`, `F_k.X N 0 s = jetTrunc N (Y_k · s)` on open `W_s ⊇ StoredSkyCore s`
  have hSlice : ∀ (s : StoredRayComponent),
      ∃ W : Set (StoredRayArgument s),
        IsOpen W ∧ StoredSkyCore s ⊆ W ∧
        ∀ x ∈ W, F₁.X N 0 s x = jetTrunc N (fun ε => Y₁ ε s x) ∧
          F₂.X N 0 s x = jetTrunc N (fun ε => Y₂ ε s x) := by
    intro s
    let W : Set (StoredRayArgument s) :=
      {x | ((0 : GenerationParam 0), x) ∈ F₁.jointCore N s ∧ ((0 : GenerationParam 0), x) ∈ F₂.jointCore N s}
    have hWO : IsOpen W :=
      ((hF₁.2.1 N s).1.preimage (continuous_const.prodMk continuous_id)).inter
        ((hF₂.2.1 N s).1.preimage (continuous_const.prodMk continuous_id))
    refine ⟨W, hWO, fun x hx => ⟨(hF₁.2.1 N s).2.1 ⟨hp1, hx⟩, (hF₂.2.1 N s).2.1 ⟨hp2, hx⟩⟩,
      fun x hx => ⟨hX₁ s x ((hF₁.2.1 N s).2.2 _ hx.1).2, hX₂ s x ((hF₂.2.1 N s).2.2 _ hx.2).2⟩⟩
  -- Dispatch all 15 `StoredRayComponent` cases!
  intro s
  cases s with
  | moser i inv q =>
    cases inv
    · obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.moser i false q)
      exact d4_transfer_contact_tube hId hδ_m h1R_m hWO hSkyW
        (fun l hl => hCalc.2.2.2.2.1 5 k5NormalIdx (k5Tube δ_m R_m) (d4_isOpen_k5Tube δ_m R_m) (n := d' + 1) _
          (Nat.add_le_add_right (le_max_left d D_ro) 1) (hMosF i q l hl)) hEqW
    · obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.moser i true q)
      dsimp only [StoredRayArgument, StoredSkyCore] at W hWO hSkyW hEqW
      intro l hl z hz
      have hM := hMosInv i q l hl z hz
      have he1 : (fun w : P9Pt => jetCoeff N (F₁.X N 0 (.moser i true q) w) l) =ᶠ[𝓝 z]
          (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) w)) l) :=
        Filter.Eventually.mono (hWO.mem_nhds (hSkyW hz)) fun w hw => by dsimp only; rw [(hEqW w hw).1]
      have he2 : (fun w : P9Pt => jetCoeff N (F₂.X N 0 (.moser i true q) w) l) =ᶠ[𝓝 z]
          (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) w)) l) :=
        Filter.Eventually.mono (hWO.mem_nhds (hSkyW hz)) fun w hw => by dsimp only; rw [(hEqW w hw).2]
      refine ⟨hM.1.congr he1.symm, hM.2.1.congr he2.symm, fun m hm => ?_⟩
      rw [(he1.iteratedFDeriv ℂ m).eq_of_nhds, (he2.iteratedFDeriv ℂ m).eq_of_nhds]
      exact hM.2.2 m (le_trans hm (le_max_left d D_ro))
  | moserMultiplier i inv =>
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.moserMultiplier i inv)
    exact d4_transfer_contact_tube hId hδ_m h1R_m hWO hSkyW
      (fun l hl => hCalc.2.2.2.2.1 5 k5NormalIdx (k5Tube δ_m R_m) (d4_isOpen_k5Tube δ_m R_m) (n := d' + 1) _
        (Nat.add_le_add_right (le_max_left d D_ro) 1) (hMosMul i inv l hl)) hEqW
  | contact i j q =>
    obtain ⟨U, hUO, hSkyU, _, hContJ, _⟩ := hContOv i j
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.contact i j q)
    exact d4_transfer_contact_overlap hId hUO hSkyU hWO hSkyW
      (fun l hl => hCalc.2.2.2.2.1 5 k5NormalIdx U hUO (n := d' + 1) _
        (Nat.add_le_add_right (le_max_left d D_ro) 1) (hContJ q l hl)) hEqW
  | multiplier i j inv =>
    obtain ⟨U, hUO, hSkyU, _, _, hMulJ⟩ := hContOv i j
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.multiplier i j inv)
    exact d4_transfer_contact_overlap hId hUO hSkyU hWO hSkyW
      (fun l hl => hCalc.2.2.2.2.1 5 k5NormalIdx U hUO (n := d' + 1) _
        (Nat.add_le_add_right (le_max_left d D_ro) 1) (hMulJ inv l hl)) hEqW
  | graph i =>
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.graph i)
    intro q hq
    have hmem : ((0 : MPt), q) ∈ W := hSkyW ⟨rfl, hq⟩
    have hev : ∀ᶠ x : MPt in 𝓝 (0 : MPt), (x, q) ∈ W :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hWO.mem_nhds hmem)
    exact d4_transfer_spatial_jet
      ⟨(hGrSp i q hq).1.1, fun l hl m hm => (hGrSp i q hq).1.2 l hl m (le_trans hm (le_max_left d D_ro))⟩
      (hev.mono fun x hx => (hEqW (x, q) hx).1) (hev.mono fun x hx => (hEqW (x, q) hx).2)
  | graphBeforeEvaluation i =>
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.graphBeforeEvaluation i)
    intro q hq
    have hmem : ((0 : MPt), q) ∈ W := hSkyW ⟨rfl, hq⟩
    have hev : ∀ᶠ x : MPt in 𝓝 (0 : MPt), (x, q) ∈ W :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hWO.mem_nhds hmem)
    exact d4_transfer_spatial_jet
      ⟨(hGrSp i q hq).2.1.1, fun l hl m hm => (hGrSp i q hq).2.1.2 l hl m (le_trans hm (le_max_left d D_ro))⟩
      (hev.mono fun x hx => (hEqW (x, q) hx).1) (hev.mono fun x hx => (hEqW (x, q) hx).2)
  | graphDirectionInverse i q' =>
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.graphDirectionInverse i q')
    intro q hq
    have hmem : ((0 : MPt), q) ∈ W := hSkyW ⟨rfl, hq⟩
    have hev : ∀ᶠ x : MPt in 𝓝 (0 : MPt), (x, q) ∈ W :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hWO.mem_nhds hmem)
    exact d4_transfer_spatial_jet
      ⟨((hGrSp i q hq).2.2 q').1, fun l hl m hm => ((hGrSp i q hq).2.2 q').2 l hl m (le_trans hm (le_max_left d D_ro))⟩
      (hev.mono fun x hx => (hEqW (x, q) hx).1) (hev.mono fun x hx => (hEqW (x, q) hx).2)
  | evaluation inv q =>
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.evaluation inv q)
    have hev : ∀ᶠ x : MPt in 𝓝 (0 : MPt), x ∈ W := hWO.mem_nhds (hSkyW rfl)
    exact d4_transfer_spatial_jet
      ⟨(hEvalSp inv q).1, fun l hl m hm => (hEvalSp inv q).2 l hl m (le_trans hm (le_max_left d D_ro))⟩
      (hev.mono fun x hx => (hEqW x hx).1) (hev.mono fun x hx => (hEqW x hx).2)
  | density inv =>
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.density inv)
    have hev : ∀ᶠ x : MPt in 𝓝 (0 : MPt), x ∈ W := hWO.mem_nhds (hSkyW rfl)
    exact d4_transfer_spatial_jet
      ⟨(hDenSp inv).1, fun l hl m hm => (hDenSp inv).2 l hl m (le_trans hm (le_max_left d D_ro))⟩
      (hev.mono fun x hx => (hEqW x hx).1) (hev.mono fun x hx => (hEqW x hx).2)
  | cauchy i q =>
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.cauchy i q)
    exact d4_transfer_contact_tube hId hδ_c h1R_c hWO hSkyW (hCauchyJet i q) hEqW
  | hit i j q =>
    obtain ⟨U, hUO, hSkyU, hHitJ, _, _⟩ := hOvRayJet i j
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.hit i j q)
    exact d4_transfer_contact_overlap hId hUO hSkyU hWO hSkyW (hHitJ q) hEqW
  | hitTime i j =>
    obtain ⟨U, hUO, hSkyU, _, hTimeJ, _⟩ := hOvRayJet i j
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.hitTime i j)
    exact d4_transfer_contact_overlap hId hUO hSkyU hWO hSkyW hTimeJ hEqW
  | optical i j inv a b =>
    obtain ⟨U, hUO, hSkyU, _, _, hOptJ⟩ := hOvRayJet i j
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.optical i j inv a b)
    exact d4_transfer_contact_overlap hId hUO hSkyU hWO hSkyW (hOptJ inv a b) hEqW
  | affine i j q =>
    obtain ⟨W, hWO, hSkyW, hEqW⟩ := hSlice (.affine i j q)
    dsimp only [StoredRayArgument, StoredSkyCore] at W hWO hSkyW hEqW
    intro l hl z hz
    have hA := hAffJet i j q l hl z hz
    have hmem : (z, (0 : ℂ)) ∈ W := hSkyW ⟨hz, rfl⟩
    have he1 : (fun u : P9Pt × ℂ => jetCoeff N (F₁.X N 0 (.affine i j q) u) l) =ᶠ[𝓝 (z, (0 : ℂ))]
        (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) :=
      Filter.Eventually.mono (hWO.mem_nhds hmem) fun u hu => by dsimp only; rw [(hEqW u hu).1]
    have he2 : (fun u : P9Pt × ℂ => jetCoeff N (F₂.X N 0 (.affine i j q) u) l) =ᶠ[𝓝 (z, (0 : ℂ))]
        (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) :=
      Filter.Eventually.mono (hWO.mem_nhds hmem) fun u hu => by dsimp only; rw [(hEqW u hu).2]
    refine ⟨hA.1.congr he1.symm, hA.2.1.congr he2.symm, fun m hm => ?_⟩
    rw [(he1.iteratedFDeriv ℂ m).eq_of_nhds, (he2.iteratedFDeriv ℂ m).eq_of_nhds]
    exact hA.2.2 m hm

end ProjectiveTwistorEinsteinGerms.Cards

end
